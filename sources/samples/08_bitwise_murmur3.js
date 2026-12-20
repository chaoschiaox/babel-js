// Sample 08: ECMAScript ToInt32 / ToUint32 bitwise ops & Murmur3 32-bit mixing
function rotl32(x: number, r: number): number {
    return (x << r) | (x >>> (32 - r));
}

function mix32(k: number, seed: number): number {
    let h: number = seed | 0;
    let c1: number = 3432918353 | 0;
    let c2: number = 461845907 | 0;
    let k1: number = (k ^ (k >>> 16)) & 65535;
    k1 = (k1 * (c1 & 65535)) | 0;
    k1 = rotl32(k1, 15);
    k1 = (k1 * (c2 & 65535)) | 0;
    h = h ^ k1;
    h = rotl32(h, 13);
    h = ((h * 5) + 3864292196) | 0;
    return h >>> 0;
}

function main(): number {
    let unsignedMax: number = -1 >>> 0;
    let signedNeg: number = -1 >> 0;
    let shifted: number = 1 << 37;
    let hashVal: number = mix32(123456, 42);
    console.log(unsignedMax);
    console.log(signedNeg);
    console.log(shifted);
    console.log(hashVal);
    return (hashVal & 1048575) + shifted + signedNeg;
}
