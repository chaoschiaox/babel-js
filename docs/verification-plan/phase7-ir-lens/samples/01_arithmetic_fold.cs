namespace BabelJsProgram;
static partial class Program {
// Sample 01: Constant folding, ternary branching, and IEEE-754 -0.0 preservation
static double main() {
    double a = (2d + 3d) * (4d + 6d);
    double b = a == 50d ? 100d - 15d : 0d;
    double negZero = -0.0d;
    double keepNegZero = negZero + -0.0d;
    double becomesPosZero = negZero + 0.0d;
    bool checkNegInf = (1d / keepNegZero) == (-1d / 0d);
    bool checkPosInf = (1d / becomesPosZero) == (1d / 0d);
    console.log(a);
    console.log(b);
    console.log(checkNegInf);
    console.log(checkPosInf);
    return a + b + (checkNegInf && checkPosInf ? 7d : 0d);
}
}
