namespace BabelJsProgram;
static partial class Program {
// Expect CS0102: a record type and a top-level function share one C# member namespace.
sealed class Point : JsRec { public double x; };
static double Point() { return 1d; }
static double main() { return Point(); }
}
