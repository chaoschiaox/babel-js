// Object-model probe: static tier (records, classes), marked optionals, explicit dynamic tier
type Point = { x: number, y: number };
type Span = { length: number, class: number };

class Animal {
    name: string;
    legs: number = 4;
    constructor(name: string) {
        this.name = name;
    }
    speak(): string {
        return this.name;
    }
    describe(): string {
        return this.speak() + "/" + "legs";
    }
}

class Dog extends Animal {
    tricks: number = 0;
    constructor(name: string, tricks: number) {
        super(name);
        this.tricks = tricks;
    }
    override speak(): string {
        return super.speak() + "!";
    }
}

function firstTrick(a: Animal): number {
    if (a instanceof Dog) {
        return a.tricks;
    }
    return -1;
}

function find(xs: Array<number>, want: number): number | undefined {
    for (let i: number = 0; i < xs.length; i = i + 1) {
        if (xs[i] === want) {
            return i;
        }
    }
    return undefined;
}

function orZero(v: number | null | undefined): number {
    if (v === undefined) {
        return -1;
    }
    if (v === null) {
        return -2;
    }
    return v;
}

function kind(v: unknown): string {
    return typeof v;
}

function tally(o: Record<string, unknown>): number {
    let keys: Array<string> = Object.keys(o);
    let sum: number = 0;
    for (let i: number = 0; i < keys.length; i = i + 1) {
        let v: unknown = o[keys[i]];
        if (typeof v === "number") {
            sum = sum + v;
        }
    }
    return sum;
}

function main(): number {
    let p: Point = { x: 1, y: 2 };
    let q: Point = p;
    console.log(p === q);
    console.log(p === { x: 1, y: 2 });

    let a: Animal = new Dog("rex", 2);
    console.log(a.speak());
    console.log(a.describe());
    console.log(a.legs);
    console.log(a instanceof Dog);
    console.log(firstTrick(a));
    console.log(firstTrick(new Animal("cat")));

    let xs: Array<number> = [10, 20, 30];
    let hit: number | undefined = find(xs, 30);
    if (hit !== undefined) {
        console.log(hit + 1);
    }
    console.log(find(xs, 99) === undefined);
    console.log(orZero(5));
    console.log(orZero(null));
    console.log(orZero(undefined));
    let n: string | null = null;
    console.log(n === null);
    n = "set";
    if (n !== null) {
        console.log(n);
    }

    let o: Record<string, unknown> = { b: 1, "2": 20, a: "x", "1": 300 };
    o["c"] = true;
    console.log(Object.keys(o).length);
    console.log(tally(o));
    console.log("a" in o);
    delete o["a"];
    console.log("a" in o);
    console.log(o["zz"] === undefined);
    let ks: Array<string> = Object.keys(o);
    console.log(ks[0] + ks[1] + ks[2] + ks[3]);
    let d: unknown = a;
    if (d instanceof Dog) {
        console.log(d.tricks);
    }
    console.log(kind(o["b"]) + kind(o["c"]) + kind(d) + kind(o["zz"]));

    let s: Span = { length: 3, class: 1 };
    let a$b: number = 4;
    let _: number = 5;
    console.log(s.length + s.class + a$b + _);
    return 0;
}
