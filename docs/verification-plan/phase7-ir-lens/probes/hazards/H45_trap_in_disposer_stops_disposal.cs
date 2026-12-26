namespace BabelJsProgram;
static partial class Program {
// Builds: a trap inside a disposer ends the process at once; the resource declared before it is not disposed.
// Prints `open a`, `open b`, `closing b` and nothing else.
class Res : object, IDisposable {
    public string name;
    public Res(string name) { this.name = name; console.log("open " + name); }
    public virtual void Dispose() { console.log("close " + this.name); }
}
class Bad : object, IDisposable {
    public virtual void Dispose() { console.log("closing b"); Js.Trap("probe"); }
}
static double main() {
    using Res a = new Res("a");
    console.log("open b");
    using Bad b = new Bad();
    return 0d;
}
}
