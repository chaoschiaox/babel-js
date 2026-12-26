namespace BabelJsProgram;
static partial class Program {
// Sample 06: Structural heap records, nested field access, mutation, and strings
public sealed class Point : JsRec { public double x; public double y; };
public sealed class Box2D : JsRec { public double minX; public double minY; public double maxX; public double maxY; };

static double boxArea(Box2D b) {
    return (b.maxX - b.minX) * (b.maxY - b.minY);
}

static double main() {
    Point p = new Point { x = 3d, y = 4d };
    p.x = p.x + 2d;
    Box2D rect = new Box2D { minX = 1d, minY = 2d, maxX = p.x + 6d, maxY = p.y + 8d };
    double area = boxArea(rect);
    string label = "area=" + "verified";
    console.log(label);
    console.log(label.length());
    console.log(area);
    return area + label.length();
}
}
