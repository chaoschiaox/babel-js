// Sample 06: Structural heap records, nested field access, mutation, and strings
type Point = { x: number, y: number };
type Box2D = { minX: number, minY: number, maxX: number, maxY: number };

function boxArea(b: Box2D): number {
    return (b.maxX - b.minX) * (b.maxY - b.minY);
}

function main(): number {
    let p: Point = { x: 3, y: 4 };
    p.x = p.x + 2;
    let rect: Box2D = { minX: 1, minY: 2, maxX: p.x + 6, maxY: p.y + 8 };
    let area: number = boxArea(rect);
    let label: string = "area=" + "verified";
    console.log(label);
    console.log(label.length);
    console.log(area);
    return area + label.length;
}
