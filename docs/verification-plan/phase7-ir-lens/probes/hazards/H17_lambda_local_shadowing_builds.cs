namespace BabelJsProgram;
static partial class Program {
// Builds: a local declared in a lambda body may shadow a local of the enclosing function. Prints 43.
static double main() {
    double a = 1d;
    System.Func<double, double> f = double (double x) => { double a = x + 1d; return a; };
    console.log(f(41d) + a);
    return 0d;
}
}
