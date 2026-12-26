namespace BabelJsProgram;
static partial class Program {
// Builds: a deterministic trap inside a `using` scope ends the process at once. Neither disposer runs; nothing is printed after `body`.
// The JavaScript counterpart ends with `process.exit(101)`, which does not unwind either (not run here).
class Res : object, IDisposable {
    public string name;
    public Res(string name) { this.name = name; console.log("open " + name); }
    public virtual void Dispose() { console.log("close " + this.name); }
}
static double main() {
    using Res a = new Res("a");
    {
        using Res b = new Res("b");
        console.log("body");
        Js.Trap("probe");
    }
    return 0d;
}
}
