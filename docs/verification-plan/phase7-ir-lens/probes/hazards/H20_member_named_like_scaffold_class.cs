namespace BabelJsProgram;
static partial class Program {
// Expect CS0542: a function named like the scaffold class needs the reserved-name escape.
static double Program() { return 1d; }
static double main() { return Program(); }
}
