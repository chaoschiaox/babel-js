namespace BabelJsProgram;
static partial class Program {
// Builds: C# skips a `using` variable that holds null, as JavaScript skips `null` and `undefined` (ECMA-262 AddDisposableResource).
// Optional resources rest on this: the optional wrappers of the prelude forward disposal in the same way (owner decision Q29).
class Res : object, IDisposable { public virtual void Dispose() { console.log("close"); } }
static Res none() { return null; }
static double main() {
    using Res r = none();
    console.log("body");
    return 0d;
}
}
