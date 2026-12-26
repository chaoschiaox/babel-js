# hub form (`.bjs`) -> C#-S: respelling. Regex-level transcription of the rule table for the forms the
# samples exercise; design-stage evidence, not the lens. The respelling is local and needs no types.
# The identifier map (C# keywords, reserved names) is not transcribed: the examples have no collisions.
# usage: perl ir2cs.pl <file.bjs>   (writes the C# bytes to stdout)
use strict; use warnings; binmode(STDOUT);
local $/; open(my $h, '<:raw', $ARGV[0]) or die "$ARGV[0]: $!"; my $t = <$h>; close $h;
my $bom = ($t =~ s/\A\xEF\xBB\xBF//) ? "\xEF\xBB\xBF" : '';
my $eol = ($t =~ /(\r\n|\n|\r)/) ? $1 : "\n";
my @held;
$t =~ s{(//[^\r\n]*|/\*.*?\*/)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')}{ push @held, defined $1 ? $1 : $2; (defined $1 ? "\x02" : "\x03") . $#held . (defined $1 ? "\x02" : "\x03") }gse;
my $G0 = qr/(?:\s|\x02\d+\x02)*/; my $G1 = qr/(?:\s|\x02\d+\x02)+/; my $H0 = qr/(?:[ \t]|\x02\d+\x02)*/;
my $ITYPE = qr/(?:\([^()]*\) -> \w+|Array<(?:[^<>]|<[^<>]*>)*>|\w+)/;
my (%alias, @alias_order);
sub ty {
  my $i = $_[0];
  return 'double' if $i eq 'num'; return 'bool' if $i eq 'bool'; return 'string' if $i eq 'str'; return 'void' if $i eq 'void';
  if ($i =~ /^Array<(.*)>$/) { return 'JsArr<' . ty($1) . '>'; }
  if ($i =~ /^\(([^()]*)\) -> (\w+)$/) {
    my ($ps, $ret) = ($1, $2); my (@names, @types);
    for my $p (split /, /, $ps) { $p =~ /^(\w+): (.+)$/ or die "fn-type param: [$p]"; push @names, $1; push @types, ty($2); }
    return 'Func<' . ty($ret) . '>' unless @names;
    my $id = 'JsFn_' . join('_', @names);
    unless (exists $alias{$id}) { $alias{$id} = 'System.Func<' . join(', ', @types, ty($ret)) . '>'; push @alias_order, $id; }
    return $id;
  }
  return $i;
}
sub params { my @o; for my $p (split /,/, $_[0]) { next if $p =~ /^\s*$/; $p =~ /^($G0)(\w+):($G0)($ITYPE)($G0)$/ or die "param: [$p]"; push @o, $1 . ty($4) . $3 . $2 . $5; } join(',', @o) }
sub rec_fields { my $s = $_[0];
  $s =~ s/(\w+):($G0)($ITYPE)($G0),/"public " . ty($3) . $2 . $1 . $4 . ";"/ge;
  $s =~ s/(\w+):($G0)($ITYPE)($G0)\z/"public " . ty($3) . $2 . $1 . ";" . $4/e; $s }
sub rec_inits { my $s = $_[0]; $s =~ s/(\A|,)($G0)(\w+):/$1 . $2 . $3 . " ="/ge; $s }

$t =~ s{^type($G1)(\w+)($G0)=($G0)\{(.*?)\}($G0);}{"public sealed class" . $1 . $2 . $3 . ": JsRec" . $4 . "\{" . rec_fields($5) . "\}" . $6 . ";"}gmse;
# headers: the return type moves in front of the name, so the gaps around it are rigid and every free gap keeps its order
$t =~ s{^fn($G1)(\w+)($G0)\(([^()]*)\) -> ($ITYPE)($G0)\{}{"static " . ty($5) . $1 . $2 . $3 . "(" . params($4) . ")" . $6 . "\{"}gme;
$t =~ s{\(([^()]*)\) -> ($ITYPE)($G0)=>}{ty($2) . " (" . params($1) . ")" . $3 . "=>"}ge;
$t =~ s{<((?:[^<>;=]|<[^<>]*>)*)>\[((?:[^\[\]])*)\]}{"new JsArr<" . ty($1) . "> \{" . $2 . "\}"}ge;      # marked array literal
$t =~ s{(=$G0)([A-Z]\w*)\{([^{}]*)\}}{$1 . "new " . $2 . " \{" . rec_inits($3) . "\}"}ge;                # marked record literal
$t =~ s{^($H0)let (\w+):($G0)($ITYPE)($G0)=(?!=)}{$1 . ty($4) . $3 . $2 . $5 . "="}gme;
$t =~ s{(for$G0\($G0)let (\w+):($G0)($ITYPE)($G0)=(?!=)}{$1 . ty($4) . $3 . $2 . $5 . "="}ge;
$t =~ s{\.($G0)\@length\b}{.$1length()}g;                  # builtin member `@length` is a method in C#-S
$t =~ s{\.($G0)\@push\b}{.$1push}g;
$t =~ s{(?<![A-Za-z_0-9.\x02\x03])(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)(?![A-Za-z_0-9.\x02\x03])}{$1d}g;
# bit views: wrap the left operand of every bitwise or shift operator
1 while $t =~ s{((?:(?<![\w)\]])-)?\d[\w.]*|\w+|(\((?:[^()]++|(?2))*\)))($G0)(>>>|<<|>>(?!>)|(?<![|&])\|(?!\|)|(?<![|&])&(?!&)|\^)(?!\x01)}{Js.I($1)$3$4\x01}s;
$t =~ s{\x01}{}g;

# scaffold: the namespace line, alias lines in first-use order, class open, mapped text, class close.
# The examples declare no `type` alias, so no alias line precedes the namespace line.
my $open = "namespace BabelJsProgram;$eol" . join('', map { "using $_ = $alias{$_};$eol" } @alias_order) . "static partial class Program \{$eol";
my $close = ($t =~ /(?:\r\n|\n|\r)\z/) ? "\}$eol" : "$eol\}";
$t = $bom . $open . $t . $close;
$t =~ s{[\x02\x03](\d+)[\x02\x03]}{$held[$1]}g;
print $t;
