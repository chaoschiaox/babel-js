// Class-extras probe: readonly fields, private names, abstract classes (owner decision Q26)
abstract class Shape {
    readonly name: string;
    static readonly sides: number = 0;
    #calls: number = 0;
    constructor(name: string) {
        this.name = name;
    }
    abstract area(): number;
    abstract get kind(): string; // an abstract accessor
    describe(): string {
        this.#calls = this.#calls + 1;
        return this.name + ":" + this.kind;
    }
    get calls(): number {
        return this.#calls;
    }
}

class Circle extends Shape {
    readonly #r: number;
    #calls: number = 100; // independent of the private name in the base class
    constructor(r: number) {
        super("circle");
        this.#r = r;
    }
    override area(): number {
        this.#calls = this.#calls + 1;
        return 3 * this.#r * this.#r;
    }
    override get kind(): string {
        return "round";
    }
    #scaled(k: number): number {
        return this.area() * k;
    }
    twice(): number {
        return this.#scaled(2);
    }
    sameSize(other: Circle): boolean {
        return this.#r === other.#r; // the private field of another instance
    }
    get ownCalls(): number {
        return this.#calls;
    }
    static #made: number = 0;
    static make(r: number): Circle {
        Circle.#made = Circle.#made + 1;
        return new Circle(r);
    }
    static get made(): number {
        return Circle.#made;
    }
}

class Rect extends Shape {
    readonly w: number;
    readonly h: number;
    constructor(w: number, h: number) {
        super("rect");
        this.w = w;
        this.h = h;
    }
    override area(): number {
        return this.w * this.h;
    }
    override get kind(): string {
        return "flat";
    }
}

function total(shapes: Array<Shape>): number {
    let sum: number = 0;
    for (let i: number = 0; i < shapes.length; i = i + 1) {
        sum = sum + shapes[i].area();
    }
    return sum;
}

function main(): number {
    let c: Circle = Circle.make(2);
    let r: Rect = new Rect(3, 4);
    let shapes: Array<Shape> = [c, r];
    console.log(c.describe());
    console.log(r.describe());
    console.log(total(shapes));
    console.log(c.twice());
    console.log(c.sameSize(Circle.make(2)));
    console.log(c.sameSize(Circle.make(5)));
    console.log(c.calls);
    console.log(c.ownCalls);
    console.log(Circle.made);
    console.log(Shape.sides);
    console.log(r.w + r.h);
    console.log(shapes[0] instanceof Circle);
    return 0;
}
