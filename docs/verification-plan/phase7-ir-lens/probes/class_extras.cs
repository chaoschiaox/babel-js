namespace BabelJsProgram;
static partial class Program {
// Class-extras probe: readonly fields, private names, abstract classes (owner decision Q26)
public abstract class Shape {
    public readonly string name;
    public static readonly double sides = 0d;
    private double Z23calls = 0d;
    public Shape(string name) {
        this.name = name;
    }
    public abstract double area();
    public abstract string kind { get; } // an abstract accessor
    public virtual string describe() {
        this.Z23calls = this.Z23calls + 1d;
        return this.name + ":" + this.kind;
    }
    public virtual double calls { get {
        return this.Z23calls;
    } }
}

public class Circle : Shape {
    private readonly double Z23r;
    private double Z23calls = 100d; // independent of the private name in the base class
    public Circle(double r) : base("circle")
        {
        this.Z23r = r;
    }
    public override double area() {
        this.Z23calls = this.Z23calls + 1d;
        return 3d * this.Z23r * this.Z23r;
    }
    public override string kind { get {
        return "round";
    } }
    private double Z23scaled(double k) {
        return this.area() * k;
    }
    public virtual double twice() {
        return this.Z23scaled(2d);
    }
    public virtual bool sameSize(Circle other) {
        return this.Z23r == other.Z23r; // the private field of another instance
    }
    public virtual double ownCalls { get {
        return this.Z23calls;
    } }
    private static double Z23made = 0d;
    public static Circle make(double r) {
        Circle.Z23made = Circle.Z23made + 1d;
        return new Circle(r);
    }
    public static double made { get {
        return Circle.Z23made;
    } }
}

public class Rect : Shape {
    public readonly double w;
    public readonly double h;
    public Rect(double w, double h) : base("rect")
        {
        this.w = w;
        this.h = h;
    }
    public override double area() {
        return this.w * this.h;
    }
    public override string kind { get {
        return "flat";
    } }
}

static double total(JsArr<Shape> shapes) {
    double sum = 0d;
    for (double i = 0d; i < shapes.length(); i = i + 1d) {
        sum = sum + shapes[i].area();
    }
    return sum;
}

static double main() {
    Circle c = Circle.make(2d);
    Rect r = new Rect(3d, 4d);
    JsArr<Shape> shapes = new JsArr<Shape> {c, r};
    console.log(c.describe());
    console.log(r.describe());
    console.log(total(shapes));
    console.log(c.twice());
    console.log(c.sameSize(Circle.make(2d)));
    console.log(c.sameSize(Circle.make(5d)));
    console.log(c.calls);
    console.log(c.ownCalls);
    console.log(Circle.made);
    console.log(Shape.sides);
    console.log(r.w + r.h);
    console.log(shapes[0d] is Circle);
    return 0d;
}
}
