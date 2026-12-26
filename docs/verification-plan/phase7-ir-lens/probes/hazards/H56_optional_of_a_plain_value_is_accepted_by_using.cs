namespace BabelJsProgram;
static partial class Program {
// Builds, and that is the hazard: the optional wrappers implement IDisposable for every element type, so the C# compiler
// no longer refuses a `using` binding whose type does not reach `Disposable` once that type is optional.
// The hub type checker has to refuse it; in JavaScript the declaration throws when the value is not absent.
static double main() {
    using JsOptN<double> x = 1d;
    console.log("body");
    return 0d;
}
}
