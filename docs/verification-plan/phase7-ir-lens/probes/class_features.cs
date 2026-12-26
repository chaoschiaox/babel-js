namespace BabelJsProgram;
using JsFn_label = System.Func<string, double>;
static partial class Program {
// Class-feature probe: interfaces, static members, accessors (owner decision Q18)
public interface Shape {
    double area();
    string label { get; } // accessor signature
}

public interface Scalable {
    double factor { get;
    set; }
}

public interface Solid : Shape, Scalable {
    double volume(double depth);
}

public class Registry {
    public static double count = 0d;
    public static string last = "";
    public static double note(string label) {
        Registry.count = Registry.count + 1d;
        Registry.last = label;
        return Registry.count;
    }
    public static string summary { get {
        return Registry.last + "#";
    }
    set {
        Registry.last = @value;
    } }
}

public class Square : object, Shape {
    public double side;
    public Square(double side) {
        this.side = side;
    }
    public virtual double area() {
        return this.side * this.side;
    }
    public virtual string label { get {
        return "square";
    } }
}

public class Box : Square /* base first */ , Solid {
    public double scale = 1d;
    public Box(double side) : base(side)
        {
    }
    public override double area() {
        return base.area() * this.scale;
    }
    public override string label { get {
        return "box/" + base.label;
    } }
    public virtual double factor { get {
        return this.scale;
    } // getter ends
    set {
        this.scale = @value;
        Registry.note(this.label);
    } }
    public virtual double volume(double depth) {
        return this.area() * depth;
    }
}

public class Temp {
    public double c = 0d;
    public virtual double f { set { // setter first
        this.c = (@value - 32d) * 5d / 9d;
    }
    get {
        return this.c * 9d / 5d + 32d;
    } }
}

public class LoggedTemp : Temp {
    public double writes = 0d;
    public override double f { get {
        return base.f;
    }
    set {
        this.writes = this.writes + 1d;
        base.f = @value;
    } }
}

static string describe(Shape s) {
    return s.label;
}

static double total(JsArr<Shape> shapes) {
    double sum = 0d;
    for (double i = 0d; i < shapes.length(); i = i + 1d) {
        sum = sum + shapes[i].area();
    }
    return sum;
}

static double grow(Scalable s, double amount) {
    s.factor = s.factor + amount;
    return s.factor;
}

static double sideOf(Shape s) {
    if (s is Square) {
        return Js.As<Square>(s).side;
    }
    return -1d;
}

static double main() {
    Square sq = new Square(3d);
    Box box = new Box(2d);
    JsArr<Shape> shapes = new JsArr<Shape> {sq, box};
    console.log(describe(sq));
    console.log(describe(box));
    console.log(total(shapes));
    console.log(grow(box, 2d));
    console.log(total(shapes));
    console.log(box.volume(5d));
    console.log(sideOf(box));
    console.log(Registry.count);
    console.log(Registry.summary);
    Registry.summary = "reset";
    console.log(Registry.summary);
    console.log(Registry.note("x"));
    JsFn_label bump = Registry.note; // a static method as a value
    console.log(bump("y"));
    LoggedTemp t = new LoggedTemp();
    t.f = 212d;
    console.log(t.c);
    console.log(t.f);
    console.log(t.writes);
    Temp plain = t;
    plain.f = 32d;
    console.log(plain.c);
    console.log(t.writes);
    return 0d;
}
}
