namespace BabelJsProgram;
static partial class Program {
// Builds: a lambda parameter may shadow an enclosing local. Prints 43.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    System.Func<double, double> f = double (double a) => a + 1d; console.log(f(41d) + a);
    return 0d;
}
}
