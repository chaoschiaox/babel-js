namespace BabelJsProgram;
static partial class Program {
// Sample 08: ECMAScript ToInt32 / ToUint32 bitwise ops & Murmur3 32-bit mixing
static double rotl32(double x, double r) {
    return Js.I((Js.I(x) << r)) | (Js.I(x) >>> (32d - r));
}

static double mix32(double k, double seed) {
    double h = Js.I(seed) | 0d;
    double c1 = Js.I(3432918353d) | 0d;
    double c2 = Js.I(461845907d) | 0d;
    double k1 = Js.I((Js.I(k) ^ (Js.I(k) >>> 16d))) & 65535d;
    k1 = Js.I((k1 * (Js.I(c1) & 65535d))) | 0d;
    k1 = rotl32(k1, 15d);
    k1 = Js.I((k1 * (Js.I(c2) & 65535d))) | 0d;
    h = Js.I(h) ^ k1;
    h = rotl32(h, 13d);
    h = Js.I(((h * 5d) + 3864292196d)) | 0d;
    return Js.I(h) >>> 0d;
}

static double main() {
    double unsignedMax = Js.I(-1d) >>> 0d;
    double signedNeg = Js.I(-1d) >> 0d;
    double shifted = Js.I(1d) << 37d;
    double hashVal = mix32(123456d, 42d);
    console.log(unsignedMax);
    console.log(signedNeg);
    console.log(shifted);
    console.log(hashVal);
    return (Js.I(hashVal) & 1048575d) + shifted + signedNeg;
}
}
