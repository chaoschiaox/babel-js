namespace BabelJsProgram;
static partial class Program {
// Must not build: a `using` variable cannot be assigned. JavaScript agrees: the binding is constant.
class Res : object, IDisposable { public virtual void Dispose() { console.log("close"); } }
static double main() {
    using Res r = new Res();
    r = new Res();
    return 0d;
}
}
