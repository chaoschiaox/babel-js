namespace BabelJsProgram;
static partial class Program {
// Expect CS0594: a decimal literal beyond the double range is an error in C# (Infinity in JavaScript), hence `Js.Num("1e999")`.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    double z = 1e999d; console.log(z);
    return 0d;
}
}
