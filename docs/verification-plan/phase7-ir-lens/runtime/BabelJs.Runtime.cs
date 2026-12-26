// Prototype runtime prelude for the source-shaped C# dialect (C#-S) of the babel-js hub design
// (docs/verification-plan/07-hub-ir-zero-sidecar-lens.md).
// Design-stage evidence only: this file is not part of the verified compiler and nothing in sources/ uses it.
#pragma warning disable CS8981 // lower-case type name `console` mirrors the JavaScript spelling
global using System;
global using BabelJs;
global using static BabelJs.JsGlobals;

namespace BabelJs
{
    /// <summary>Marker base class of `type X = { ... }` records (closed, nominal, reference identity).</summary>
    public abstract class JsRec { }

    /// <summary>Marker of a `type N = T;` alias: the mapped text keeps `interface JsT_N : JsAlias<T> { }` where the
    /// JavaScript declares the alias, and the scaffold supplies `using N = T;`. Never implemented, never used as a value.</summary>
    public interface JsAlias<T> { }

    /// <summary>JavaScript array of the static tier: growable, bounds-trapping, indexed by an IEEE-754 double.</summary>
    public sealed class JsArr<T> : System.Collections.Generic.IEnumerable<T>
    {
        private readonly System.Collections.Generic.List<T> items = new System.Collections.Generic.List<T>();

        /// <summary>Collection-initializer hook: `new JsArr&lt;T&gt; {a, b}` is the image of the literal `[a, b]`.</summary>
        public void Add(T v) { items.Add(v); }

        /// <summary>Builtin member `@push`.</summary>
        public void push(T v) { items.Add(v); }

        /// <summary>Builtin member `@length`; a double, so no C# integer arithmetic can leak into user expressions.</summary>
        public double length() { return (double)items.Count; }

        public T this[double idx]
        {
            get { return items[Check(idx)]; }
            set { items[Check(idx)] = value; }
        }

        private int Check(double idx)
        {
            if (!double.IsFinite(idx) || idx < 0.0 || Math.Truncate(idx) != idx || idx >= (double)items.Count)
            {
                Js.Trap("array index out of bounds");
            }
            return (int)idx;
        }

        public System.Collections.Generic.IEnumerator<T> GetEnumerator() { return items.GetEnumerator(); }
        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() { return items.GetEnumerator(); }
    }

    /// <summary>Builtin members of `string`. C# 13 has no extension properties, so `@length` is a method.</summary>
    public static class JsStrMembers
    {
        public static double length(this string s) { return (double)s.Length; }
    }

    /// <summary>ToInt32 / ToUint32 view of a number; the left operand of every bitwise operator.</summary>
    public readonly struct JsBits
    {
        private readonly double v;
        public JsBits(double v) { this.v = v; }
        private static int Count(double b) { return (int)(Js.ToUint32(b) & 31u); }
        public static double operator |(JsBits a, double b) { return (double)(Js.ToInt32(a.v) | Js.ToInt32(b)); }
        public static double operator &(JsBits a, double b) { return (double)(Js.ToInt32(a.v) & Js.ToInt32(b)); }
        public static double operator ^(JsBits a, double b) { return (double)(Js.ToInt32(a.v) ^ Js.ToInt32(b)); }
        public static double operator <<(JsBits a, double b) { return (double)unchecked(Js.ToInt32(a.v) << Count(b)); }
        public static double operator >>(JsBits a, double b) { return (double)(Js.ToInt32(a.v) >> Count(b)); }
        public static double operator >>>(JsBits a, double b) { return (double)(Js.ToUint32(a.v) >> Count(b)); }
        public static double operator ~(JsBits a) { return (double)(~Js.ToInt32(a.v)); }
    }

    /// <summary>The type of the value `undefined`.</summary>
    public readonly struct JsUndefined { }

    /// <summary>The type of the value `null`.</summary>
    public readonly struct JsNull { }

    /// <summary>Marked optional `T | undefined`.</summary>
    public readonly struct JsOptU<T> : IDisposable
    {
        private readonly bool has;
        private readonly T val;
        private JsOptU(bool has, T val) { this.has = has; this.val = val; }
        public static implicit operator JsOptU<T>(T v) { return new JsOptU<T>(true, v); }
        public static implicit operator JsOptU<T>(JsUndefined u) { return new JsOptU<T>(false, default(T)); }
        public static bool operator ==(JsOptU<T> a, JsUndefined u) { return !a.has; }
        public static bool operator !=(JsOptU<T> a, JsUndefined u) { return a.has; }
        public T Value { get { if (!has) { Js.Trap("absent value read through a narrowing mark"); } return val; } }
        /// <summary>`using` on an optional resource: an absent value is skipped, a present one is disposed.</summary>
        public void Dispose() { if (has && (object)val is IDisposable d) { d.Dispose(); } }
        public override bool Equals(object obj) { return false; }
        public override int GetHashCode() { return has ? 1 : 0; }
    }

    /// <summary>Marked optional `T | null`.</summary>
    public readonly struct JsOptN<T> : IDisposable
    {
        private readonly bool has;
        private readonly T val;
        private JsOptN(bool has, T val) { this.has = has; this.val = val; }
        public static implicit operator JsOptN<T>(T v) { return new JsOptN<T>(true, v); }
        public static implicit operator JsOptN<T>(JsNull n) { return new JsOptN<T>(false, default(T)); }
        public static bool operator ==(JsOptN<T> a, JsNull n) { return !a.has; }
        public static bool operator !=(JsOptN<T> a, JsNull n) { return a.has; }
        public T Value { get { if (!has) { Js.Trap("absent value read through a narrowing mark"); } return val; } }
        /// <summary>`using` on an optional resource: an absent value is skipped, a present one is disposed.</summary>
        public void Dispose() { if (has && (object)val is IDisposable d) { d.Dispose(); } }
        public override bool Equals(object obj) { return false; }
        public override int GetHashCode() { return has ? 1 : 0; }
    }

    /// <summary>Marked optional `T | null | undefined`; the two absent values stay distinct.</summary>
    public readonly struct JsOpt<T> : IDisposable
    {
        private readonly byte tag; // 0 = undefined, 1 = null, 2 = value
        private readonly T val;
        private JsOpt(byte tag, T val) { this.tag = tag; this.val = val; }
        public static implicit operator JsOpt<T>(T v) { return new JsOpt<T>(2, v); }
        public static implicit operator JsOpt<T>(JsUndefined u) { return new JsOpt<T>(0, default(T)); }
        public static implicit operator JsOpt<T>(JsNull n) { return new JsOpt<T>(1, default(T)); }
        public static bool operator ==(JsOpt<T> a, JsUndefined u) { return a.tag == 0; }
        public static bool operator !=(JsOpt<T> a, JsUndefined u) { return a.tag != 0; }
        public static bool operator ==(JsOpt<T> a, JsNull n) { return a.tag == 1; }
        public static bool operator !=(JsOpt<T> a, JsNull n) { return a.tag != 1; }
        public T Value { get { if (tag != 2) { Js.Trap("absent value read through a narrowing mark"); } return val; } }
        /// <summary>`using` on an optional resource: an absent value is skipped, a present one is disposed.</summary>
        public void Dispose() { if (tag == 2 && (object)val is IDisposable d) { d.Dispose(); } }
        public override bool Equals(object obj) { return false; }
        public override int GetHashCode() { return tag; }
    }

    /// <summary>Tagged value of the dynamic tier (`unknown`). No implicit conversions: every crossing is spelled.</summary>
    public readonly struct JsVal
    {
        private readonly byte tag; // 0 undefined, 1 null, 2 boolean, 3 number, 4 string, 5 object
        private readonly double num;
        private readonly object obj;
        private JsVal(byte tag, double num, object obj) { this.tag = tag; this.num = num; this.obj = obj; }

        public static JsVal Of(JsUndefined u) { return new JsVal(0, 0.0, null); }
        public static JsVal Of(JsNull n) { return new JsVal(1, 0.0, null); }
        public static JsVal Of(bool b) { return new JsVal(2, b ? 1.0 : 0.0, null); }
        public static JsVal Of(double d) { return new JsVal(3, d, null); }
        public static JsVal Of(string s) { return new JsVal(4, 0.0, s); }
        public static JsVal Of(object o) { return new JsVal(5, 0.0, o); }

        /// <summary>The `typeof` string of the value.</summary>
        public string TypeOf
        {
            get
            {
                switch (tag)
                {
                    case 0: return "undefined";
                    case 2: return "boolean";
                    case 3: return "number";
                    case 4: return "string";
                    default: return obj is Delegate ? "function" : "object";
                }
            }
        }

        // Narrowed reads: the image of the hub marks `v!num`, `v!str`, `v!bool`, `v!obj`.
        public double Num { get { if (tag != 3) { Js.Trap("dynamic value read as number through a narrowing mark"); } return num; } }
        public string Str { get { if (tag != 4) { Js.Trap("dynamic value read as string through a narrowing mark"); } return (string)obj; } }
        public bool Bool { get { if (tag != 2) { Js.Trap("dynamic value read as boolean through a narrowing mark"); } return num != 0.0; } }
        public JsObj Obj { get { JsObj o = tag == 5 ? obj as JsObj : null; if (o == null) { Js.Trap("dynamic value read as object through a narrowing mark"); } return o; } }
        internal object Ref { get { return tag == 5 ? obj : null; } }

        /// <summary>The image of the hub test `v @instanceof C`.</summary>
        public bool Is<T>() where T : class { return Ref is T; }

        public static bool operator ==(JsVal a, JsUndefined u) { return a.tag == 0; }
        public static bool operator !=(JsVal a, JsUndefined u) { return a.tag != 0; }
        public static bool operator ==(JsVal a, JsNull n) { return a.tag == 1; }
        public static bool operator !=(JsVal a, JsNull n) { return a.tag != 1; }

        /// <summary>ECMAScript IsStrictlyEqual: NaN differs from itself, +0 equals -0, objects compare by identity.</summary>
        public static bool operator ==(JsVal a, JsVal b)
        {
            if (a.tag != b.tag) { return false; }
            switch (a.tag)
            {
                case 0: case 1: return true;
                case 2: case 3: return a.num == b.num;
                case 4: return string.Equals((string)a.obj, (string)b.obj, StringComparison.Ordinal);
                default: return object.ReferenceEquals(a.obj, b.obj);
            }
        }
        public static bool operator !=(JsVal a, JsVal b) { return !(a == b); }
        public override bool Equals(object o) { return false; }
        public override int GetHashCode() { return tag; }
    }

    /// <summary>
    /// Object of the dynamic tier: string keys to dynamic values, enumerated in ECMAScript
    /// OrdinaryOwnPropertyKeys order (canonical array indices ascending, then the other keys in insertion order).
    /// </summary>
    public sealed class JsObj : System.Collections.IEnumerable
    {
        private readonly System.Collections.Generic.Dictionary<string, JsVal> map = new System.Collections.Generic.Dictionary<string, JsVal>(StringComparer.Ordinal);
        private readonly System.Collections.Generic.List<string> order = new System.Collections.Generic.List<string>();

        public JsVal this[string key]
        {
            get { JsVal v; return map.TryGetValue(key, out v) ? v : JsVal.Of(JsGlobals.undefined); }
            set { if (!map.ContainsKey(key)) { order.Add(key); } map[key] = value; }
        }

        public bool Has(string key) { return map.ContainsKey(key); }

        public bool Remove(string key)
        {
            if (map.Remove(key)) { order.Remove(key); }
            return true;
        }

        public JsArr<string> Keys()
        {
            var indices = new System.Collections.Generic.List<uint>();
            var names = new System.Collections.Generic.List<string>();
            foreach (string k in order)
            {
                uint idx;
                if (IsArrayIndex(k, out idx)) { indices.Add(idx); } else { names.Add(k); }
            }
            indices.Sort();
            var result = new JsArr<string>();
            foreach (uint i in indices) { result.push(i.ToString(System.Globalization.CultureInfo.InvariantCulture)); }
            foreach (string n in names) { result.push(n); }
            return result;
        }

        /// <summary>Canonical numeric string of an integer in [0, 2^32 - 2].</summary>
        private static bool IsArrayIndex(string k, out uint idx)
        {
            idx = 0;
            if (k.Length == 0 || k.Length > 10) { return false; }
            if (k.Length > 1 && k[0] == '0') { return false; }
            ulong acc = 0;
            foreach (char c in k)
            {
                if (c < '0' || c > '9') { return false; }
                acc = acc * 10 + (ulong)(c - '0');
            }
            if (acc > 4294967294UL) { return false; }
            idx = (uint)acc;
            return true;
        }

        System.Collections.IEnumerator System.Collections.IEnumerable.GetEnumerator() { return order.GetEnumerator(); }
    }

    public static class Js
    {
        public static readonly JsNull Null = new JsNull();

        public static JsBits I(double x) { return new JsBits(x); }
        public static T Fn<T>(T f) where T : Delegate { return f; }
        public static T Const<T>(T v) { return v; }
        public static void Eval<T>(T v) { }

        // Injection into the dynamic tier: the image of the hub mark `dyn(e)`.
        public static JsVal Dyn(JsUndefined u) { return JsVal.Of(u); }
        public static JsVal Dyn(JsNull n) { return JsVal.Of(n); }
        public static JsVal Dyn(bool b) { return JsVal.Of(b); }
        public static JsVal Dyn(double d) { return JsVal.Of(d); }
        public static JsVal Dyn(string s) { return JsVal.Of(s); }
        public static JsVal Dyn(object o) { return JsVal.Of(o); }

        public static string TypeOf(JsVal v) { return v.TypeOf; }
        public static bool In(string key, JsObj o) { return o.Has(key); }
        public static bool Delete(JsObj o, string key) { return o.Remove(key); }

        /// <summary>Narrowed class read: the image of the hub mark `x!C`, for static and dynamic operands alike.</summary>
        public static T As<T>(object o) where T : class
        {
            T t = o as T;
            if (t == null) { Trap("class narrowing mark failed"); }
            return t;
        }
        public static T As<T>(JsVal v) where T : class { return As<T>(v.Ref); }

        public static uint ToUint32(double x)
        {
            if (!double.IsFinite(x) || x == 0.0) { return 0u; }
            double r = Math.Truncate(x) % 4294967296.0;
            if (r < 0.0) { r += 4294967296.0; }
            return (uint)r;
        }

        public static int ToInt32(double x) { return unchecked((int)ToUint32(x)); }

        public static void Trap(string what)
        {
            Console.Out.Flush();
            Console.Error.Write("Deterministic trap: " + what + "\n");
            Environment.Exit(101);
        }

        /// <summary>Carried numeric lexeme, for literals C# cannot spell (out-of-range decimals).</summary>
        public static double Num(string jsLexeme)
        {
            return double.Parse(jsLexeme, System.Globalization.NumberStyles.Float, System.Globalization.CultureInfo.InvariantCulture);
        }

        /// <summary>Carried string lexeme, for literals whose spelling C# cannot host (quotes included).</summary>
        public static string Str(string jsLexeme)
        {
            var sb = new System.Text.StringBuilder();
            int i = 1;
            int end = jsLexeme.Length - 1;
            while (i < end)
            {
                char c = jsLexeme[i];
                if (c != '\\') { sb.Append(c); i++; continue; }
                char e = jsLexeme[i + 1];
                i += 2;
                switch (e)
                {
                    case 'n': sb.Append('\n'); break;
                    case 't': sb.Append('\t'); break;
                    case 'r': sb.Append('\r'); break;
                    case 'b': sb.Append('\b'); break;
                    case 'f': sb.Append('\f'); break;
                    case 'v': sb.Append('\v'); break;
                    case '0': sb.Append('\0'); break;
                    case 'x':
                        sb.Append((char)Convert.ToInt32(jsLexeme.Substring(i, 2), 16));
                        i += 2;
                        break;
                    case 'u':
                        if (jsLexeme[i] == '{')
                        {
                            int close = jsLexeme.IndexOf('}', i);
                            sb.Append(char.ConvertFromUtf32(Convert.ToInt32(jsLexeme.Substring(i + 1, close - i - 1), 16)));
                            i = close + 1;
                        }
                        else
                        {
                            sb.Append((char)Convert.ToInt32(jsLexeme.Substring(i, 4), 16));
                            i += 4;
                        }
                        break;
                    case '\r':
                        if (i < end && jsLexeme[i] == '\n') { i++; }
                        break;
                    case '\n':
                    case '\u2028':
                    case '\u2029':
                        break;
                    default: sb.Append(e); break;
                }
            }
            return sb.ToString();
        }

        /// <summary>ECMAScript Number::toString(10); copied from the existing C# emitter so all engines print alike.</summary>
        public static string FmtNum(double n)
        {
            if (double.IsNaN(n)) return "NaN";
            if (double.IsPositiveInfinity(n)) return "Infinity";
            if (double.IsNegativeInfinity(n)) return "-Infinity";
            if (n == 0.0) return "0";
            bool neg = double.IsNegative(n);
            double absN = Math.Abs(n);
            string raw = absN.ToString("G", System.Globalization.CultureInfo.InvariantCulture);
            int epos = raw.IndexOfAny(new char[] { 'e', 'E' });
            string mant = epos < 0 ? raw : raw.Substring(0, epos);
            int expVal = epos < 0 ? 0 : int.Parse(raw.Substring(epos + 1), System.Globalization.CultureInfo.InvariantCulture);
            int dpos = mant.IndexOf('.');
            string digits;
            int decExp = expVal;
            if (dpos >= 0)
            {
                digits = mant.Substring(0, dpos) + mant.Substring(dpos + 1);
                decExp -= (mant.Length - 1 - dpos);
            }
            else
            {
                digits = mant;
            }
            int start = 0;
            while (digits.Length - start > 1 && digits[start] == '0') start++;
            int end = digits.Length;
            while (end - start > 1 && digits[end - 1] == '0')
            {
                end--;
                decExp++;
            }
            digits = digits.Substring(start, end - start);
            int k = digits.Length;
            int nPos = decExp + k;
            string body;
            if (k <= nPos && nPos <= 21)
            {
                body = digits + new string('0', nPos - k);
            }
            else if (0 < nPos && nPos <= 21)
            {
                body = digits.Substring(0, nPos) + "." + digits.Substring(nPos);
            }
            else if (-6 < nPos && nPos <= 0)
            {
                body = "0." + new string('0', -nPos) + digits;
            }
            else
            {
                int sciE = nPos - 1;
                char signCh = sciE >= 0 ? '+' : '-';
                int absE = Math.Abs(sciE);
                if (k == 1)
                {
                    body = digits + "e" + signCh + absE.ToString(System.Globalization.CultureInfo.InvariantCulture);
                }
                else
                {
                    body = digits.Substring(0, 1) + "." + digits.Substring(1) + "e" + signCh + absE.ToString(System.Globalization.CultureInfo.InvariantCulture);
                }
            }
            return neg ? ("-" + body) : body;
        }
    }

    /// <summary>JavaScript global spellings that stay token-identical in C#-S.</summary>
    public static class JsGlobals
    {
        public static readonly JsUndefined undefined = new JsUndefined();
        public const double NaN = double.NaN;
        public const double Infinity = double.PositiveInfinity;

        public static class console
        {
            public static void log(double v) { Console.Out.Write(Js.FmtNum(v) + "\n"); }
            public static void log(bool v) { Console.Out.Write((v ? "true" : "false") + "\n"); }
            public static void log(string v) { Console.Out.Write(v + "\n"); }
        }

        /// <summary>Image of the JavaScript global `Object` (respelled because `System.Object` owns the bare name).</summary>
        public static class JsObject
        {
            public static JsArr<string> keys(JsObj o) { return o.Keys(); }
        }
    }
}

// The namespace every C#-S file opens with `namespace BabelJsProgram;`. Aliases written in front of that line
// are visible to the aliases written after it, which is what lets a generated alias mention a `type` alias.
namespace BabelJsProgram
{
    static partial class Program
    {
        static int Main()
        {
            double ret = main();
            Console.Out.Write("__RETURN__:" + ((ret == 0.0 && double.IsNegativeInfinity(1.0 / ret)) ? "-0" : Js.FmtNum(ret)) + "\n");
            return 0;
        }
    }
}
