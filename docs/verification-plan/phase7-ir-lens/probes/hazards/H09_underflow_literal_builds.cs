namespace BabelJsProgram;
static partial class Program {
// Builds: literals below the double range round as in JavaScript. Prints 0, 5e-324, 5e-324.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    double t = 1e-999d; console.log(t); console.log(5e-324d); console.log(2.5e-324d);
    return 0d;
}
}
