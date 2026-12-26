namespace BabelJsProgram;
static partial class Program {
// Expect CS0026: no `this` in a static method. In JavaScript `this` there is the class the method was called on.
class Counter { public static double count = 0d; public static double bump() { this.count = 1d; return 1d; } }
static double main() { return Counter.bump(); }
}
