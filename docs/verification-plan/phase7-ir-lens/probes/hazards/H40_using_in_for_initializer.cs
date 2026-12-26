namespace BabelJsProgram;
static partial class Program {
// Must not build: C# has no `using` declaration in a `for` initializer.
// JavaScript accepts `for (using r = e; test; step)` and disposes `r` once, after the whole loop (ECMA-262 ForLoopEvaluation).
class Res : object, IDisposable { public virtual void Dispose() { console.log("close"); } }
static double main() {
    for (using Res r = new Res(); false; ) {
    }
    return 0d;
}
}
