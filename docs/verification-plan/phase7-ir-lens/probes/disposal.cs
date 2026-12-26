namespace BabelJsProgram;
static partial class Program {
// Disposal probe: `using` declarations and Disposable classes (owner decision Q23)
public interface Handle : IDisposable {
    double id();
}

public class Res : object, IDisposable {
    public string name;
    public Res(string name) {
        this.name = name;
        console.log("open " + name);
    }
    public virtual void Dispose() {
        console.log("close " + this.name);
    }
}

public class Pair : Res {
    public Res inner;
    public Pair(string name) : base(name)
        {
        this.inner = new Res(name + ".inner");
    }
    public override void Dispose() { // the most derived disposer runs
        this.inner.Dispose();
        base.Dispose();
    }
}

public class Slot : object, Handle {
    public double n;
    public JsArr<double> box;
    public Slot(double n, JsArr<double> box) {
        this.n = n;
        this.box = box;
    }
    public virtual double id() {
        return this.n;
    }
    public virtual void Dispose() {
        this.box[0d] = this.box[0d] + 10d;
    }
}

static double early(bool flag) {
    double n = 1d;
    using Res a = new Res("a");
    if (flag) {
        using Res b = new Res("b");
        return n; // b closes, then a
    }
    using Res c = new Res("c");
    n = n + 1d;
    return n;
}

static double readThenClose(JsArr<double> box) {
    using Slot s = new Slot(4d, box);
    return box[0d] + s.id(); // read before the disposer adds 10
}

static double loop(JsArr<string> names) {
    double done = 0d;
    for (double i = 0d; i < 4d; i = i + 1d) {
        using Res r = new Res(names[i]);
        if (i == 1d) {
            continue; // closes r1
        }
        if (i == 2d) {
            break; // closes r2
        }
        done = done + 1d;
    }
    return done;
}

static double perIteration(JsArr<string> names) {
    JsArr<Func<double>> fs = new JsArr<Func<double>> {};
    for (double JsIt_i = 0d; JsIt_i < 2d; JsIt_i = JsIt_i + 1d) { double i = JsIt_i; try {
        using Res r = new Res(names[i]);
        fs.push(double () => i);
    } finally { JsIt_i = i; } }
    return fs[0d]() + fs[1d]() * 10d;
}

static double nested() {
    using Res outer = new Res("outer");
    {
        using Res inner = new Res("inner");
        console.log("in block");
    } // inner closes here
    console.log("after block");
    return 0d;
}

static Func<string> keep() {
    using Res r = new Res("kept");
    return string () => r.name; // the object outlives its disposal
}

static JsOptN<Res> find(bool flag) {
    if (flag) {
        return new Res("found");
    }
    return Js.Null;
}

static double maybe(bool flag) {
    using JsOptN<Res> r = find(flag); // an absent resource is skipped
    if (r != Js.Null) {
        console.log("has " + r.Value.name);
        return 1d;
    }
    return 0d;
}

static double closeLater(IDisposable d) {
    using IDisposable held = d;
    return 7d;
}

static double twice(Res r) {
    using Res x = r;
    using Res y = r; // one object, disposed once per declaration
    return 2d;
}

static double main() {
    JsArr<string> names = new JsArr<string> {"r0", "r1", "r2", "r3"};
    console.log(early(true));
    console.log(early(false));
    JsArr<double> box = new JsArr<double> {1d};
    console.log(readThenClose(box));
    console.log(box[0d]);
    console.log(loop(names));
    console.log(perIteration(names));
    console.log(nested());
    console.log(keep()());
    console.log(maybe(true));
    console.log(maybe(false));
    using Pair p = new Pair("p");
    using var u = new Res("u"); // unannotated
    using JsOptU<Res> gone = undefined; // nothing to dispose
    Handle h = new Slot(9d, box);
    console.log(closeLater(h));
    console.log(box[0d]);
    console.log(twice(new Res("t")));
    return 0d;
}
}
