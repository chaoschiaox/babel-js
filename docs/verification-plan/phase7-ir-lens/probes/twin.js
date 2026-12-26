// Twin probe: forms outside the eight samples that the current frontend already accepts
function twice(x: number): number {
    return x * 2;
}
function lits(): void {
    let d1: number = 1e3;
    let d2: number = 1.5;
    let d3: number = -0.0;
    let d4: number = 12345678901234567890;
    let d5: number = 1e999;
    let d6: number = 0.1 + 0.2;
    console.log(d1);
    console.log(d2);
    console.log(1 / d3);
    console.log(d4);
    console.log(d5);
    console.log(d6);
    console.log(5 / 0);
    console.log(7 % -3);
    console.log(-7 % 3);
    console.log(NaN === NaN);
    console.log(-Infinity);
}
function strs(): void {
    let s: string = 'it\'s' + "\x41\u{42}\u0043";
    console.log(s);
    console.log(s.length);
    console.log("q\"\\\u0041");
    console.log("a\tb\"c\\d\u0041".length);
    console.log("\0\b\f\v\'\r\n".length);
}
function loopCapture(): number {
    let fs: Array<() => number> = [];
    for (let i: number = 0; i < 3; i = i + 1) {
        fs.push((): number => i);
    }
    return fs[0]() + fs[1]() * 10 + fs[2]() * 100;
}
function misc(): number {
    let r: number = ((x: number): number => x * 2)(21);
    const k: number = 5;
    let q = [1, 2];
    const g = (x: number): number => x + 1;
    let f: (x: number) => number = twice;
    k + 1;
    return r + k + q[1] + g(1) + f(4);
}
function ops(): number {
    let t: boolean = !(1 < 2);
    let u: number = ~5;
    let w: number = -(u + 1);
    console.log(t);
    console.log(!t);
    console.log(t || u !== w);
    console.log(u >= w);
    return u + w + ~~7.9;
}
function main(): number {
    lits();
    strs();
    console.log(loopCapture());
    console.log(misc());
    console.log(ops());
    return 0;
}
