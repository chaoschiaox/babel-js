namespace BabelJsProgram;
static partial class Program {
// records with aligned fields
public sealed class Point : JsRec {
    public double x;   // abscissa
    public double y;    // ordinate
};
public sealed class Box2D : JsRec { public double minX; public double minY; public double maxX; public double maxY; };

static double boxArea(Box2D b) {
    return (b.maxX - b.minX)
         * (b.maxY - b.minY);
}

static double main() {
    Point p = new Point { x = 3d, y = 4d };
    p.x = p.x + 2d;
    Box2D rect = new Box2D {
        minX = 1d,
        minY = 2d,
        maxX = p.x + 6d,   // widened
        maxY = p.y + 8d,
    };
    double   area = boxArea(rect);
    string  label = "area=" + "verified // not a comment";
    console.log(label);
    console.log(label . length());
    console.log(area);
    return area + label.length();
}
}
