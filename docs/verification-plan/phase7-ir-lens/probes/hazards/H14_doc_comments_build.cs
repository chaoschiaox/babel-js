namespace BabelJsProgram;
static partial class Program {
// Builds: `///` and `/** */` comments are inert while XML documentation output is off. Prints 1.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    /// <unclosed doc comment
    /** block doc */
    console.log(a);
    return 0d;
}
}
