// Disposal probe: `using` declarations and Disposable classes (owner decision Q23)
interface Handle extends Disposable {
    id(): number;
}

class Res implements Disposable {
    name: string;
    constructor(name: string) {
        this.name = name;
        console.log("open " + name);
    }
    [Symbol.dispose](): void {
        console.log("close " + this.name);
    }
}

class Pair extends Res {
    inner: Res;
    constructor(name: string) {
        super(name);
        this.inner = new Res(name + ".inner");
    }
    override [Symbol.dispose](): void { // the most derived disposer runs
        this.inner[Symbol.dispose]();
        super[Symbol.dispose]();
    }
}

class Slot implements Handle {
    n: number;
    box: Array<number>;
    constructor(n: number, box: Array<number>) {
        this.n = n;
        this.box = box;
    }
    id(): number {
        return this.n;
    }
    [Symbol.dispose](): void {
        this.box[0] = this.box[0] + 10;
    }
}

function early(flag: boolean): number {
    let n: number = 1;
    using a: Res = new Res("a");
    if (flag) {
        using b: Res = new Res("b");
        return n; // b closes, then a
    }
    using c: Res = new Res("c");
    n = n + 1;
    return n;
}

function readThenClose(box: Array<number>): number {
    using s: Slot = new Slot(4, box);
    return box[0] + s.id(); // read before the disposer adds 10
}

function loop(names: Array<string>): number {
    let done: number = 0;
    for (let i: number = 0; i < 4; i = i + 1) {
        using r: Res = new Res(names[i]);
        if (i === 1) {
            continue; // closes r1
        }
        if (i === 2) {
            break; // closes r2
        }
        done = done + 1;
    }
    return done;
}

function perIteration(names: Array<string>): number {
    let fs: Array<() => number> = [];
    for (let i: number = 0; i < 2; i = i + 1) {
        using r: Res = new Res(names[i]);
        fs.push((): number => i);
    }
    return fs[0]() + fs[1]() * 10;
}

function nested(): number {
    using outer: Res = new Res("outer");
    {
        using inner: Res = new Res("inner");
        console.log("in block");
    } // inner closes here
    console.log("after block");
    return 0;
}

function keep(): () => string {
    using r: Res = new Res("kept");
    return (): string => r.name; // the object outlives its disposal
}

function find(flag: boolean): Res | null {
    if (flag) {
        return new Res("found");
    }
    return null;
}

function maybe(flag: boolean): number {
    using r: Res | null = find(flag); // an absent resource is skipped
    if (r !== null) {
        console.log("has " + r.name);
        return 1;
    }
    return 0;
}

function closeLater(d: Disposable): number {
    using held: Disposable = d;
    return 7;
}

function twice(r: Res): number {
    using x: Res = r;
    using y: Res = r; // one object, disposed once per declaration
    return 2;
}

function main(): number {
    let names: Array<string> = ["r0", "r1", "r2", "r3"];
    console.log(early(true));
    console.log(early(false));
    let box: Array<number> = [1];
    console.log(readThenClose(box));
    console.log(box[0]);
    console.log(loop(names));
    console.log(perIteration(names));
    console.log(nested());
    console.log(keep()());
    console.log(maybe(true));
    console.log(maybe(false));
    using p: Pair = new Pair("p");
    using u = new Res("u"); // unannotated
    using gone: Res | undefined = undefined; // nothing to dispose
    let h: Handle = new Slot(9, box);
    console.log(closeLater(h));
    console.log(box[0]);
    console.log(twice(new Res("t")));
    return 0;
}
