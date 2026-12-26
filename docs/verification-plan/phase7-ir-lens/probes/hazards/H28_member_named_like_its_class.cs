namespace BabelJsProgram;
static partial class Program {
// Expect CS0542: a member cannot have the name of its class. JavaScript allows `class Counter { Counter: number = 0; }`.
class Counter { public double Counter = 0d; }
static double main() { return new Counter().Counter; }
}
