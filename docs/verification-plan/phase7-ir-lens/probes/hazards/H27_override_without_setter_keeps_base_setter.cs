namespace BabelJsProgram;
static partial class Program {
// Builds: an override that gives only `get` keeps the base setter. Prints 7.
// In JavaScript the derived accessor property has no setter, so the assignment throws in strict code (not run here).
class Base { public double v = 1d; public virtual double p { get { return this.v; } set { this.v = @value; } } }
class Derived : Base { public override double p { get { return this.v * 1d; } } }
static double main() {
    Derived d = new Derived();
    d.p = 7d;
    console.log(d.p);
    return 0d;
}
}
