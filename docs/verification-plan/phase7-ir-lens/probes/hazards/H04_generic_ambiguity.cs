namespace BabelJsProgram;
static partial class Program {
// Expect CS0307 or CS0118: `f(a < b, c > (d))` is parsed by C# as a generic method call.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    console.log(both(a < b, c > (d)));
    return 0d;
}
}
