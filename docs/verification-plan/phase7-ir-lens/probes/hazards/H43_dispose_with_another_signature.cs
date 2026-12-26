namespace BabelJsProgram;
static partial class Program {
// Must not build: `IDisposable.Dispose` returns `void`, so the dispose member is a method `(): void` and nothing else.
class Res : object, IDisposable { public virtual double Dispose() { return 1d; } }
static double main() {
    using Res r = new Res();
    return 0d;
}
}
