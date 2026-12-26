namespace BabelJsProgram;
static partial class Program {
// Expect CS1525: C# has no trailing comma in an argument list.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    console.log(twice(1d,));
    return 0d;
}
}
