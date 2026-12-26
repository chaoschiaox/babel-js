namespace BabelJsProgram;
static partial class Program {
// Object-model probe: static tier (records, classes), marked optionals, explicit dynamic tier
public sealed class Point : JsRec { public double x; public double y; };
public sealed class Span : JsRec { public double length_; public double @class; };

public class Animal {
    public string name;
    public double legs = 4d;
    public Animal(string name) {
        this.name = name;
    }
    public virtual string speak() {
        return this.name;
    }
    public virtual string describe() {
        return this.speak() + "/" + "legs";
    }
}

public class Dog : Animal {
    public double tricks = 0d;
    public Dog(string name, double tricks) : base(name)
        {
        this.tricks = tricks;
    }
    public override string speak() {
        return base.speak() + "!";
    }
}

static double firstTrick(Animal a) {
    if (a is Dog) {
        return Js.As<Dog>(a).tricks;
    }
    return -1d;
}

static JsOptU<double> find(JsArr<double> xs, double want) {
    for (double i = 0d; i < xs.length(); i = i + 1d) {
        if (xs[i] == want) {
            return i;
        }
    }
    return undefined;
}

static double orZero(JsOpt<double> v) {
    if (v == undefined) {
        return -1d;
    }
    if (v == Js.Null) {
        return -2d;
    }
    return v.Value;
}

static string kind(JsVal v) {
    return Js.TypeOf(v);
}

static double tally(JsObj o) {
    JsArr<string> keys = JsObject.keys(o);
    double sum = 0d;
    for (double i = 0d; i < keys.length(); i = i + 1d) {
        JsVal v = o[keys[i]];
        if (Js.TypeOf(v) == "number") {
            sum = sum + v.Num;
        }
    }
    return sum;
}

static double main() {
    Point p = new Point { x = 1d, y = 2d };
    Point q = p;
    console.log(p == q);
    console.log(p == new Point { x = 1d, y = 2d });

    Animal a = new Dog("rex", 2d);
    console.log(a.speak());
    console.log(a.describe());
    console.log(a.legs);
    console.log(a is Dog);
    console.log(firstTrick(a));
    console.log(firstTrick(new Animal("cat")));

    JsArr<double> xs = new JsArr<double> {10d, 20d, 30d};
    JsOptU<double> hit = find(xs, 30d);
    if (hit != undefined) {
        console.log(hit.Value + 1d);
    }
    console.log(find(xs, 99d) == undefined);
    console.log(orZero(5d));
    console.log(orZero(Js.Null));
    console.log(orZero(undefined));
    JsOptN<string> n = Js.Null;
    console.log(n == Js.Null);
    n = "set";
    if (n != Js.Null) {
        console.log(n.Value);
    }

    JsObj o = new JsObj { ["b"] = Js.Dyn(1d), ["2"] = Js.Dyn(20d), ["a"] = Js.Dyn("x"), ["1"] = Js.Dyn(300d) };
    o["c"] = Js.Dyn(true);
    console.log(JsObject.keys(o).length());
    console.log(tally(o));
    console.log(Js.In("a", o));
    Js.Delete(o, "a");
    console.log(Js.In("a", o));
    console.log(o["zz"] == undefined);
    JsArr<string> ks = JsObject.keys(o);
    console.log(ks[0d] + ks[1d] + ks[2d] + ks[3d]);
    JsVal d = Js.Dyn(a);
    if (d.Is<Dog>()) {
        console.log(Js.As<Dog>(d).tricks);
    }
    console.log(kind(o["b"]) + kind(o["c"]) + kind(d) + kind(o["zz"]));

    Span s = new Span { length_ = 3d, @class = 1d };
    double aZ24b = 4d;
    double _ = 5d;
    console.log(s.length_ + s.@class + aZ24b + _);
    return 0d;
}
}
