namespace BabelJsProgram;
static partial class Program {
// Expect CS0029: JsArr<T> is invariant. TypeScript accepts an Array<Dog> where an Array<Animal> is expected.
class Animal { }
class Dog : Animal { }
static double main() {
    JsArr<Dog> dogs = new JsArr<Dog> {};
    JsArr<Animal> animals = dogs;
    return animals.length();
}
}
