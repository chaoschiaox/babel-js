namespace BabelJsProgram;
static partial class Program {
// Builds: a plain C# `for` shares one loop variable among closures. Prints 333; JavaScript `for (let ...)` gives 210.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    JsArr<Func<double>> fs = new JsArr<Func<double>> {};
    for (double i = 0d; i < 3d; i = i + 1d) {
        fs.push(double () => i);
    }
    console.log(fs[0d]() + fs[1d]() * 10d + fs[2d]() * 100d);
    return 0d;
}
}
