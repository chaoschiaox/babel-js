function rotl32(x: number, r: number): number {
    return (x<<r) | (x  >>>  (32 - r));
}
function main(): number {
    let a: number = (rotl32(1, 31)) /* bits */ | 0;
    let b: number = a
        ^ 255;
    let xs: Array<number> = [ 1 ,2,  3 ];
    xs.push( a );
    console.log(a);
    console.log(b);
    console.log(xs.length);
    return b >>> /* shift */ 0;
}
