// Sample 03: First-class closures with mutable captured cells & immutable captures
function makeCounter(start: number, step: number): () => number {
    let count: number = start;
    return (): number => {
        count = count + step;
        return count;
    };
}

function makeAdder(offset: number): (x: number) => number {
    return (x: number): number => x + offset;
}

function main(): number {
    let c1: () => number = makeCounter(10, 3);
    let c2: () => number = makeCounter(100, 10);
    let add7: (x: number) => number = makeAdder(7);
    let v1: number = c1();
    let v2: number = c1();
    let v3: number = c2();
    let v4: number = add7(v2);
    console.log(v1);
    console.log(v2);
    console.log(v3);
    console.log(v4);
    return v1 + v2 + v3 + v4;
}
