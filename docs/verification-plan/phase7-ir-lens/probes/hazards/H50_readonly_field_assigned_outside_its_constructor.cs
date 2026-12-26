namespace BabelJsProgram;
static partial class Program {
// Must not build, three times over: a readonly field is assigned by its initializer or directly in a constructor of its class,
// not in a method, not in a lambda inside the constructor, and not in the constructor of a derived class.
public class Tag {
    public readonly double id;
    public Tag(double id) {
        this.id = id;
        Func<double> later = double () => { this.id = 0d; return 0d; };
    }
    public virtual void reset() { this.id = 0d; }
}
public class Sub : Tag {
    public Sub(double id) : base(id)
        {
        this.id = id + 1d;
    }
}
static double main() {
    return 0d;
}
}
