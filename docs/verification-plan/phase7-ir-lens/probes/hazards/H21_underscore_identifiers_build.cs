namespace BabelJsProgram;
static partial class Program {
// Builds: `_` and `__` are ordinary identifiers once declared. Prints 10.
static double main() {
    double _ = 5d;
    double __ = _ + 1d;
    System.Func<double, double> f = double (double _) => _ * 2d;
    console.log(__ + f(2d));
    return 0d;
}
}
