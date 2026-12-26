namespace BabelJsProgram;
static partial class Program {
// Must not build: a private member belongs to the class body that declares it, as a JavaScript `#name` does.
// A derived class cannot reach it, which is why a base class and a derived class may each declare the same private name.
public class Counter { private double Z23n = 0d; }
public class Loud : Counter {
    public virtual double peek() { return this.Z23n; }
}
static double main() {
    return 0d;
}
}
