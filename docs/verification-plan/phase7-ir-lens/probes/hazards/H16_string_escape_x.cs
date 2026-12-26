namespace BabelJsProgram;
static partial class Program {
// Builds: C# `\x` takes up to four hex digits, JavaScript exactly two. Prints 1; the JavaScript literal has length 2.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    console.log("\x41B".length());
    return 0d;
}
}
