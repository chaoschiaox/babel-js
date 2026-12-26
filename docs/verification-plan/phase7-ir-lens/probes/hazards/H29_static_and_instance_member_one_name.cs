namespace BabelJsProgram;
static partial class Program {
// Expect CS0102: a static and an instance member cannot share a name. In JavaScript they live on different objects.
class Counter { public static double count = 0d; public double count = 1d; }
static double main() { return 0d; }
}
