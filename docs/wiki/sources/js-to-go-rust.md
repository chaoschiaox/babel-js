---
title: JavaScript to Go and Rust
type: source
summary: 19 Go and 14 Rust entries; source converters barely exist, pure-language engines jumped in claimed conformance in 2026, and native bindings still dominate production.
tags: [converters, engine, aot]
sources: [raw/converters/js-to-go-rust.md]
updated: 2026-12-20
---

# JavaScript to Go and Rust

Covers implementations that take JavaScript to Go or Rust, or that run JavaScript inside a Go or Rust program. The reverse directions (Go → JavaScript, Rust → WebAssembly) are listed briefly because they are far more common. The raw document has six sections.

## What was found

| Area | Entries | Breakdown |
|---|---|---|
| Go | 19 | 12 engines in pure Go or in Go produced by translating C (goja, otto, Sobek, Ekuma, go-quickjs, goant, moejs, modernc.org/quickjs, beastjs, go-spidermonkey, paserati, vimt/goquickjs); 4 cgo bindings (buke/quickjs-go, rosbit/go-quickjs, v8go, go-duktape); 2 transpilers (Godzilla, leona/ts2go); 1 Node.js compatibility layer (goja_nodejs) |
| Rust | 14 | 7 pure-Rust engines (Boa, Brimstone, Nova, Zipp, rqjs-core, v12, Starlight); 6 native bindings (rquickjs, quickjs_runtime, quick-js, v8/rusty_v8, mozjs, rusty_jsc); 1 transpiler stub (jarble/javascript-to-rust) |

## The state of the art

- **Source-to-source transpilers are effectively absent.** Godzilla (ES2015 → Go) has been dormant since 2017 and says it implements "only very few language features". leona/ts2go handles "an extremely limited subset of TypeScript". jarble/javascript-to-rust is a ten-commit grammar stub. In practice, "JavaScript to Go/Rust" means embedding an engine.
- **Pure-language engines jumped in claimed conformance in 2026.** All figures are self-reported:

| Engine | Language | Claimed test262 result |
|---|---|---|
| Ekuma | Go | 53,782 / 53,795 (99.98%), ES2026, optional `Intl`, `Temporal` |
| go-quickjs | Go | 100,277 / 100,319 in claimed areas; optional experimental JIT |
| goant | Go | 99.4% (53,247 / 53,573) |
| go-spidermonkey | Go (translated SpiderMonkey) | 52,266 / 53,329 (98.0%) |
| Zipp | Rust | 96,563 / 96,564 |
| Brimstone | Rust | ">97% of the ECMAScript language" |
| Boa | Rust | 95.60% in v0.22.0 |
| Nova | Rust | about 80% |

- **Performance still favours native engines by a wide margin.** Ekuma's own benchmark table (V8 suite v7, relative to Ekuma = 1.00) lists goja 12.0, Sobek 12.1, go-quickjs interpreter 1.21, go-quickjs JIT 0.448, C QuickJS 2.67 and v8go JIT 0.0628.
- **Production use of pure-language engines is thin.** Deno is built on rusty_v8; Grafana's k6 prompted the goja fork Sobek; LLRT (AWS Labs) uses QuickJS. Among pure-language engines, goant claims production use at Robomotion.

## What no implementation does well

- No pure-language engine is competitive with native engines on speed.
- No single engine combines full ES2026 conformance, full `Intl`/`Temporal`, Node.js APIs, a JIT and a stable embedding API.
- `Intl` and `Temporal` are the recurring gap, and a data problem as much as an engine problem.
- Embedding APIs are unsettled: Ekuma says "The Go API is unstable"; moejs is alpha.

## Related pages

- [Converter landscape](../analyses/converter-landscape.md) · [Choosing a JavaScript converter](../analyses/choosing-a-js-converter.md)
- [Why JavaScript-to-X is hard](../concepts/why-js-to-x-is-hard.md) · [Embedded engines](../concepts/embedded-engines.md)
- [JavaScript engines](../entities/javascript-engines.md) · [Test262 and conformance claims](../concepts/test262-and-conformance-claims.md)

## Sources

- [raw/converters/js-to-go-rust.md](../../raw/converters/js-to-go-rust.md) — §1 summary, §2 landscape tables, §3 detail, §4 gaps, §6 unverified.

## Unverified

- **Every test262, performance and coverage figure is self-reported** and was not reproduced.
- **Boa's conformance dashboard** returned no data; the 95.60% figure comes from the v0.22 release notes.
- **goant**: the README says "no tagged release yet" while the Go module proxy reports v0.2.1 (2026-08-20).
- **moejs**: its README gives conflicting test262 totals (79,385 vs 80,971).
- **v8 crate vs V8 version**: crate 158.1.0 against a README that says "V8 Version: 15.8.62.23".
- **LLRT's QuickJS binding crate** is not named in its README.
- **Licences** for goja_nodejs and leona/ts2go were not shown on their pages.
- **GitHub REST API** returned HTTP 403, so counts and dates come from HTML pages and Atom feeds.
