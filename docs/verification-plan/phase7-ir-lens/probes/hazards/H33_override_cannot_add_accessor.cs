namespace BabelJsProgram;
static partial class Program {
// Expect CS0546: an override cannot add a setter the base property does not have. JavaScript allows it.
class Base { public double v = 1d; public virtual double p { get { return this.v; } } }
class Derived : Base { public override double p { get { return this.v; } set { this.v = @value; } } }
static double main() { Derived d = new Derived(); d.p = 2d; return d.p; }
}
