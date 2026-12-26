# JS -> hub form (`.bjs`): elaboration. Regex-level transcription of the rule table for the forms the
# samples exercise; design-stage evidence, not the lens. It is type-blind, so it relies on two facts about
# its inputs: every literal initializes an annotated binding, and no user member is named `length` or `push`.
# usage: perl js2ir.pl <file.js>   (writes the hub-form bytes to stdout)
use strict; use warnings; binmode(STDOUT);
local $/; open(my $h, '<:raw', $ARGV[0]) or die "$ARGV[0]: $!"; my $t = <$h>; close $h;
# hold comments (gap material, \x02) and string literals (tokens, \x03): no rule may look inside them
my @held;
$t =~ s{(//[^\r\n]*|/\*.*?\*/)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')}{ push @held, defined $1 ? $1 : $2; (defined $1 ? "\x02" : "\x03") . $#held . (defined $1 ? "\x02" : "\x03") }gse;
my $G0 = qr/(?:\s|\x02\d+\x02)*/;      # a free gap, possibly empty
my $G1 = qr/(?:\s|\x02\d+\x02)+/;      # a free gap, non-empty
my $H0 = qr/(?:[ \t]|\x02\d+\x02)*/;   # a free gap that stays on its line
my $JTYPE = qr/(?:\([^()]*\) => \w+|Array<(?:[^<>]|<[^<>]*>)*>|\w+)/;   # type atom, canonical spelling
sub ty {
  my $j = $_[0];
  return 'num' if $j eq 'number'; return 'bool' if $j eq 'boolean'; return 'str' if $j eq 'string';
  if ($j =~ /^Array<(.*)>$/) { return 'Array<' . ty($1) . '>'; }
  if ($j =~ /^\(([^()]*)\) => (\w+)$/) { my ($ps, $ret) = ($1, $2); return '(' . join(', ', map { /^(\w+): (.+)$/ ? "$1: " . ty($2) : ty($_) } split(/, /, $ps)) . ') -> ' . ty($ret); }
  return $j;
}
sub fields { my $s = $_[0]; $s =~ s/(\w+):($G0)($JTYPE)/"$1:$2" . ty($3)/ge; $s }
# every type atom sits behind an annotation colon; a return-type colon and its one rigid space become ` -> `
$t =~ s{^function($G1)(\w+)($G0)\(([^()]*)\): ($JTYPE)}{"fn" . $1 . $2 . $3 . "(" . fields($4) . ") -> " . ty($5)}gme;
$t =~ s{\(([^()]*)\): ($JTYPE)($G0)=>}{"(" . fields($1) . ") -> " . ty($2) . $3 . "=>"}ge;
$t =~ s{^type($G1)(\w+)($G0)=($G0)\{(.*?)\}}{"type" . $1 . $2 . $3 . "=" . $4 . "\{" . fields($5) . "\}"}gmse;
# elaboration marks on literals, taken from the declared type of the binding they initialize
$t =~ s{(let \w+:$G0 Array<((?:[^<>]|<[^<>]*>)*)>$G0=$G0)\[}{$1 . "<" . ty($2) . ">["}ge;
$t =~ s{(let \w+:$G0([A-Z]\w*)$G0=$G0)\{}{$1 . $2 . "\{"}ge;
$t =~ s{((?:^$H0|for$G0\($G0)let \w+:$G0)($JTYPE)}{$1 . ty($2)}gme;
# builtin-member marks
$t =~ s{\.($G0)(length|push)\b}{.$1\@$2}g;
$t =~ s{===}{==}g; $t =~ s{!==}{!=}g;
$t =~ s{[\x02\x03](\d+)[\x02\x03]}{$held[$1]}g;
print $t;
