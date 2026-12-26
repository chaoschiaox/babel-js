// Class-feature probe: interfaces, static members, accessors (owner decision Q18)
interface Shape {
    area(): number;
    get label(): string; // accessor signature
}

interface Scalable {
    get factor(): number;
    set factor(value: number);
}

interface Solid extends Shape, Scalable {
    volume(depth: number): number;
}

class Registry {
    static count: number = 0;
    static last: string = "";
    static note(label: string): number {
        Registry.count = Registry.count + 1;
        Registry.last = label;
        return Registry.count;
    }
    static get summary(): string {
        return Registry.last + "#";
    }
    static set summary(value: string) {
        Registry.last = value;
    }
}

class Square implements Shape {
    side: number;
    constructor(side: number) {
        this.side = side;
    }
    area(): number {
        return this.side * this.side;
    }
    get label(): string {
        return "square";
    }
}

class Box extends Square /* base first */ implements Solid {
    scale: number = 1;
    constructor(side: number) {
        super(side);
    }
    override area(): number {
        return super.area() * this.scale;
    }
    override get label(): string {
        return "box/" + super.label;
    }
    get factor(): number {
        return this.scale;
    } // getter ends
    set factor(value: number) {
        this.scale = value;
        Registry.note(this.label);
    }
    volume(depth: number): number {
        return this.area() * depth;
    }
}

class Temp {
    c: number = 0;
    set f(value: number) { // setter first
        this.c = (value - 32) * 5 / 9;
    }
    get f(): number {
        return this.c * 9 / 5 + 32;
    }
}

class LoggedTemp extends Temp {
    writes: number = 0;
    override get f(): number {
        return super.f;
    }
    override set f(value: number) {
        this.writes = this.writes + 1;
        super.f = value;
    }
}

function describe(s: Shape): string {
    return s.label;
}

function total(shapes: Array<Shape>): number {
    let sum: number = 0;
    for (let i: number = 0; i < shapes.length; i = i + 1) {
        sum = sum + shapes[i].area();
    }
    return sum;
}

function grow(s: Scalable, amount: number): number {
    s.factor = s.factor + amount;
    return s.factor;
}

function sideOf(s: Shape): number {
    if (s instanceof Square) {
        return s.side;
    }
    return -1;
}

function main(): number {
    let sq: Square = new Square(3);
    let box: Box = new Box(2);
    let shapes: Array<Shape> = [sq, box];
    console.log(describe(sq));
    console.log(describe(box));
    console.log(total(shapes));
    console.log(grow(box, 2));
    console.log(total(shapes));
    console.log(box.volume(5));
    console.log(sideOf(box));
    console.log(Registry.count);
    console.log(Registry.summary);
    Registry.summary = "reset";
    console.log(Registry.summary);
    console.log(Registry.note("x"));
    let bump: (label: string) => number = Registry.note; // a static method as a value
    console.log(bump("y"));
    let t: LoggedTemp = new LoggedTemp();
    t.f = 212;
    console.log(t.c);
    console.log(t.f);
    console.log(t.writes);
    let plain: Temp = t;
    plain.f = 32;
    console.log(plain.c);
    console.log(t.writes);
    return 0;
}
