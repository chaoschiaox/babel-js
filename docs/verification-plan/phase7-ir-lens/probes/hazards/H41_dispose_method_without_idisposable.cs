namespace BabelJsProgram;
static partial class Program {
// Must not build: a class with a `Dispose` method that does not name `IDisposable` is not accepted by `using`.
// TypeScript accepts the JavaScript counterpart, because it compares shapes; the lens therefore requires `implements Disposable`.
class Res { public virtual void Dispose() { console.log("close"); } }
static double main() {
    using Res r = new Res();
    return 0d;
}
}
