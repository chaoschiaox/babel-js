//! `Rattle` `compiler/encoding/src/compact.rt` Canonical Bijective Varint,
//! `compiler/cli/rattle/src/ids.rt` `ClaimsOriginTable` (with Brent's $O(1)$ cycle detector),
//! and FIPS 180-4 `SHA-256` Hermetic Verdict Seals (`RV-RT-2` & `RV-RT-5`).

use std::collections::BTreeMap;
use std::fmt::Write as _;

/// Sentinel tag preceding a 4-byte little-endian `u32` (`>= 255`) in `compact.rt`.
pub const COMPACT_LONG_TAG: u8 = 255;

/// Encode `v` using `Rattle` `compiler/encoding/src/compact.rt`'s canonical 1-or-5-byte bijection:
/// - `v < 255`: single byte `[v as u8]`
/// - `v >= 255`: `[255u8, b0, b1, b2, b3]` (`5` bytes total)
pub fn encode_compact_u32(out: &mut Vec<u8>, v: u32) {
    if v < u32::from(COMPACT_LONG_TAG) {
        out.push(v as u8);
    } else {
        out.push(COMPACT_LONG_TAG);
        out.extend_from_slice(&v.to_le_bytes());
    }
}

/// Decode a `compact.rt` canonical varint, explicitly rejecting non-canonical overlong
/// `[255, <255, 0, 0, 0]` encodings unless `skip_canonical_check_fault` is enabled.
pub fn decode_compact_u32(
    bytes: &[u8],
    skip_canonical_check_fault: bool,
) -> Result<(u32, &[u8]), String> {
    let Some((&first, rest)) = bytes.split_first() else {
        return Err("TruncatedCompactVarint: empty input".to_string());
    };
    if first < COMPACT_LONG_TAG {
        return Ok((u32::from(first), rest));
    }
    if rest.len() < 4 {
        return Err("TruncatedCompactVarint: 0xFF tag requires 4 trailing LE bytes".to_string());
    }
    let val = u32::from_le_bytes([rest[0], rest[1], rest[2], rest[3]]);
    if !skip_canonical_check_fault && val < u32::from(COMPACT_LONG_TAG) {
        return Err(format!(
            "InvalidNonCanonicalCompactVarint: 0xFF tag used for small value {val} (< 255)"
        ));
    }
    Ok((val, &rest[4..]))
}

/// Frame `payload` with its canonical `compact.rt` byte length (`Writes-bind` prefix-noninterference).
pub fn encode_framed_bytes(out: &mut Vec<u8>, payload: &[u8]) -> Result<(), String> {
    let len = u32::try_from(payload.len())
        .map_err(|_| "FrameTooLarge: payload exceeds u32::MAX".to_string())?;
    encode_compact_u32(out, len);
    out.extend_from_slice(payload);
    Ok(())
}

/// Decode a `compact.rt`-framed byte slice, returning `(frame_slice, remaining)`.
pub fn decode_framed_bytes(
    bytes: &[u8],
    skip_canonical_check_fault: bool,
) -> Result<(&[u8], &[u8]), String> {
    let (len_u32, rest) = decode_compact_u32(bytes, skip_canonical_check_fault)?;
    let len = len_u32 as usize;
    if rest.len() < len {
        return Err(format!(
            "TruncatedCompactFrame: declared {len} bytes, only {} remaining",
            rest.len()
        ));
    }
    Ok((&rest[..len], &rest[len..]))
}

/// Pure-Rust FIPS 180-4 SHA-256 digest (`[u8; 32]`).
pub fn sha256_bytes(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
        0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut padded = data.to_vec();
    padded.push(0x80);
    while (padded.len() % 64) != 56 {
        padded.push(0x00);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (idx, &word) in block.as_chunks::<4>().0.iter().enumerate() {
            w[idx] = u32::from_be_bytes(word);
        }
        for t in 16..64 {
            let s0 = w[t - 15].rotate_right(7) ^ w[t - 15].rotate_right(18) ^ (w[t - 15] >> 3);
            let s1 = w[t - 2].rotate_right(17) ^ w[t - 2].rotate_right(19) ^ (w[t - 2] >> 10);
            w[t] = w[t - 16]
                .wrapping_add(s0)
                .wrapping_add(w[t - 7])
                .wrapping_add(s1);
        }
        let mut a = h[0];
        let mut b = h[1];
        let mut c = h[2];
        let mut d = h[3];
        let mut e = h[4];
        let mut f = h[5];
        let mut g = h[6];
        let mut hh = h[7];
        for t in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[t])
                .wrapping_add(w[t]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }

    let mut out = [0u8; 32];
    for (idx, word) in h.iter().enumerate() {
        out[idx * 4..idx * 4 + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// Lowercase 64-char hex encoding of `sha256_bytes(data)`.
pub fn sha256_hex(data: &[u8]) -> String {
    hex_encode(&sha256_bytes(data))
}

/// Encode bytes as canonical lowercase hex.
pub fn hex_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// Decode canonical lowercase hex, rejecting uppercase or non-hex bytes and odd lengths.
pub fn hex_decode_strict_lower(hex: &str) -> Result<Vec<u8>, String> {
    if !hex.len().is_multiple_of(2) {
        return Err(format!("OddHexLength: {}", hex.len()));
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let nibble = |b: u8| -> Result<u8, String> {
        match b {
            b'0'..=b'9' => Ok(b - b'0'),
            b'a'..=b'f' => Ok(b - b'a' + 10),
            other => Err(format!(
                "NonCanonicalHexByte: 0x{other:02x} (only lowercase 0-9a-f allowed)"
            )),
        }
    };
    for pair in bytes.as_chunks::<2>().0 {
        let hi = nibble(pair[0])?;
        let lo = nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// `Rattle` `compiler/base/src/item.rt` & `compiler/cli/rattle/src/ids.rt`
// ---------------------------------------------------------------------------

/// 64-bit FNV-1a offset basis reserved as root `ItemId` in `Rattle`.
pub const FNV64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
/// 64-bit FNV-1a prime.
pub const FNV64_PRIME: u64 = 0x0000_0100_0000_01b3;

/// Stateless 64-bit FNV-1a child `ItemId` with `0xFF` UTF-8-impossible segment separator.
pub fn rattle_child_item_id(parent: u64, segment: &[u8]) -> u64 {
    let mut h = (parent ^ 0xff).wrapping_mul(FNV64_PRIME);
    for &b in segment {
        h = (h ^ u64::from(b)).wrapping_mul(FNV64_PRIME);
    }
    if h == FNV64_OFFSET_BASIS {
        h.wrapping_add(1)
    } else {
        h
    }
}

/// Collision-checked `ItemId` origin table (`rattle/compiler/cli/rattle/src/ids.rt`).
#[derive(Clone, Debug, Default)]
pub struct ClaimsOriginTable {
    entries: BTreeMap<u64, (u64, Vec<u8>)>,
}

impl ClaimsOriginTable {
    /// Construct an empty `ClaimsOriginTable`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of registered items.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True iff no items have been claimed.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Claim `(id, (parent, segment))`, failing closed on reserved root `FNV64_OFFSET_BASIS`
    /// or any `(parent, segment)` collision unless `ignore_collision_fault` is set.
    pub fn claim(
        &mut self,
        id: u64,
        parent: u64,
        segment: &[u8],
        ignore_collision_fault: bool,
    ) -> Result<(), String> {
        if id == FNV64_OFFSET_BASIS {
            return Err(format!("ReservedRootItemIdRefused: 0x{id:016x}"));
        }
        let origin = (parent, segment.to_vec());
        if let Some(existing) = self.entries.get(&id) {
            if !ignore_collision_fault && existing != &origin {
                return Err(format!(
                    "ItemIdHashCollisionRefused: id=0x{id:016x} claimed by {:?} and {:?}",
                    String::from_utf8_lossy(&existing.1),
                    String::from_utf8_lossy(segment)
                ));
            }
            return Ok(());
        }
        self.entries.insert(id, origin);
        Ok(())
    }

    /// Claim every `/` or `\` path component from root `FNV64_OFFSET_BASIS`.
    pub fn claim_slash_path(
        &mut self,
        rel_path: &str,
        ignore_collision_fault: bool,
    ) -> Result<u64, String> {
        let mut cur = FNV64_OFFSET_BASIS;
        for seg in rel_path.split(['/', '\\']).filter(|s| !s.is_empty()) {
            let next = rattle_child_item_id(cur, seg.as_bytes());
            self.claim(next, cur, seg.as_bytes(), ignore_collision_fault)?;
            cur = next;
        }
        Ok(cur)
    }

    /// Reconstruct full item path using Brent's $O(1)$-space power-of-two cycle detector
    /// (`rattle/compiler/cli/rattle/src/ids.rt::path_of`), terminating deterministically with `..` on cycles.
    pub fn path_of(&self, leaf_id: u64) -> String {
        let mut segments: Vec<String> = Vec::new();
        let mut cur = leaf_id;
        let mut mark = leaf_id;
        let mut steps = 0usize;
        while cur != FNV64_OFFSET_BASIS {
            let Some((parent, name)) = self.entries.get(&cur) else {
                segments.push("<unregistered>".to_string());
                break;
            };
            segments.push(String::from_utf8_lossy(name).into_owned());
            let next = *parent;
            steps += 1;
            if next == mark || steps > 4096 {
                segments.push("..".to_string());
                break;
            }
            if steps.is_power_of_two() {
                mark = cur;
            }
            cur = next;
        }
        segments.reverse();
        segments.join("::")
    }
}

// ---------------------------------------------------------------------------
// Hermetic `SHA-256` + `compact.rt` Round-Trip Verdict Seal (`THREAT_MODEL` Hole #1)
// ---------------------------------------------------------------------------

/// Inputs bound into a round-trip target file's cryptographic seal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RoundtripSealInputs {
    /// SHA-256 of the exact original `.js` byte slice.
    pub js_sha256: [u8; 32],
    /// SHA-256 of the emitted live target code body (excluding footer).
    pub live_target_sha256: [u8; 32],
    /// SHA-256 of the canonical `BJR1` `compact.rt` binary payload bytes.
    pub payload_sha256: [u8; 32],
    /// Target identifier (`"cpp20"` or `"csharp13"`).
    pub target_lang: String,
    /// Optimization tier (`"verified-opt"` or `"baseline"`).
    pub opt_tier: String,
    /// Declared foreign host axioms.
    pub allowed_axioms: Vec<String>,
    /// True iff original `.js` uses CRLF (`\r\n`) line endings.
    pub crlf_mode: bool,
    /// True iff original `.js` begins with UTF-8 BOM (`0xEF 0xBB 0xBF`).
    pub has_bom: bool,
    /// Validator wire/logic version.
    pub validator_logic_version: u32,
}

impl RoundtripSealInputs {
    /// Compute canonical `compact.rt`-framed SHA-256 seal (`[u8; 32]`).
    pub fn compute_seal_sha256(&self) -> Result<[u8; 32], String> {
        let mut buf = Vec::with_capacity(320);
        buf.extend_from_slice(b"BABEL_JS_ROUNDTRIP_V2\xff");
        encode_framed_bytes(&mut buf, &self.js_sha256)?;
        encode_framed_bytes(&mut buf, &self.live_target_sha256)?;
        encode_framed_bytes(&mut buf, &self.payload_sha256)?;
        encode_framed_bytes(&mut buf, self.target_lang.as_bytes())?;
        encode_framed_bytes(&mut buf, self.opt_tier.as_bytes())?;
        let mut sorted_ax = self.allowed_axioms.clone();
        sorted_ax.sort();
        sorted_ax.dedup();
        let ax_len = u32::try_from(sorted_ax.len()).map_err(|_| "Too many axioms".to_string())?;
        encode_compact_u32(&mut buf, ax_len);
        for ax in &sorted_ax {
            encode_framed_bytes(&mut buf, ax.as_bytes())?;
        }
        buf.push(u8::from(self.crlf_mode));
        buf.push(u8::from(self.has_bom));
        encode_compact_u32(&mut buf, self.validator_logic_version);
        Ok(sha256_bytes(&buf))
    }

    /// Verify `expected_seal` matches `compute_seal_sha256()`.
    pub fn verify_seal(&self, expected_seal: &[u8; 32]) -> Result<(), String> {
        let actual = self.compute_seal_sha256()?;
        if &actual != expected_seal {
            return Err(format!(
                "StaleOrTamperedRoundtripSeal: expected {}, got {}",
                hex_encode(expected_seal),
                hex_encode(&actual)
            ));
        }
        Ok(())
    }
}
