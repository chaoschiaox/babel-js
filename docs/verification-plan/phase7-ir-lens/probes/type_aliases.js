// Type-alias probe: plain aliases and nested function types (owner decisions Q27 and Q28)
type Meters = number;
type Km /* kilometres */ = Meters; // an alias of an alias
type Point = { x: number, y: number };
type Origin = Point;
type Pred = (x: number) => boolean;
type Nums = Array<number>;

function twice(m: Meters): Meters {
    return m * 2;
}

function count(xs: Nums, keep: Pred): number {
    let n: number = 0;
    for (let i: number = 0; i < xs.length; i = i + 1) {
        if (keep(xs[i])) {
            n = n + 1;
        }
    }
    return n;
}

function applyTo(p: Point, f: (q: Point) => number): number {
    return f(p);
}

function compose(f: (g: (x: number) => number) => number): number {
    return f((x: number): number => x + 1); // a function type inside a function type
}

function scale(k: Km): (m: Meters) => Meters {
    return (m: Meters): Meters => m * k;
}

function main(): number {
    let d: Meters = 21;
    console.log(twice(d));
    let xs: Nums = [3, -1, 4, -1, 5];
    let positive: Pred = (x: number): boolean => x > 0;
    console.log(count(xs, positive));
    let o: Origin = { x: 3, y: 4 };
    console.log(applyTo(o, (q: Point): number => q.x * q.y));
    console.log(compose((g: (x: number) => number): number => g(41)));
    let toKm: (m: Meters) => Meters = scale(1000);
    console.log(toKm(2));
    return 0;
}
