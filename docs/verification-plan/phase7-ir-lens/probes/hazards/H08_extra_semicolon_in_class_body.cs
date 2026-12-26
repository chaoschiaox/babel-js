namespace BabelJsProgram;
static partial class Program {
// Expect CS1519: an extra `;` between class members is an error, so a record type has no trailing separator.
sealed class P : JsRec { public double x; public double y;; };
static double main() { return 0d; }
}
