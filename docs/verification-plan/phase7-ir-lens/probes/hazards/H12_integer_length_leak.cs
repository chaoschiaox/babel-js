namespace BabelJsProgram;
static partial class Program {
// Builds: `string.Length` is an int, so exposing it would leak integer division. Prints 2, then 2.6.
static bool both(bool p, bool q) { return p && q; }
static double twice(double x) { return x * 2d; }
static double main() {
    double a = 1d; double b = 2d; double c = 3d; double d = 4d;
    string s = "abcdefghijklm"; string t = "abcde"; console.log(s.Length / t.Length); console.log((double)s.Length / (double)t.Length);
    return 0d;
}
}
