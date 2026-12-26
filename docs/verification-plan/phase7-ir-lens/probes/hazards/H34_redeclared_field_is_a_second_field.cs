namespace BabelJsProgram;
static partial class Program {
// Builds (warning CS0108): a field redeclared in a derived class is a second field. Prints 1, then 2.
// In JavaScript both names are one property of the instance and both lines print 2 (not run here).
class Base { public double n = 1d; public virtual double read() { return this.n; } }
class Derived : Base { public double n = 2d; }
static double main() {
    Derived d = new Derived();
    console.log(d.read());
    console.log(d.n);
    return 0d;
}
}
