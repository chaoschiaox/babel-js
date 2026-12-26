# hub form (`.bjs`) -> JS: erasure. Regex-level transcription of the rule table for the forms the samples
# exercise; design-stage evidence, not the lens. Erasure is local and needs no types.
# usage: perl ir2js.pl <file.bjs>   (writes the JS bytes to stdout)
use strict; use warnings; binmode(STDOUT);
local $/; open(my $h, '<:raw', $ARGV[0]) or die "$ARGV[0]: $!"; my $t = <$h>; close $h;
my @held;
$t =~ s{(//[^\r\n]*|/\*.*?\*/)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')}{ push @held, defined $1 ? $1 : $2; (defined $1 ? "\x02" : "\x03") . $#held . (defined $1 ? "\x02" : "\x03") }gse;
my $G0 = qr/(?:\s|\x02\d+\x02)*/; my $G1 = qr/(?:\s|\x02\d+\x02)+/; my $H0 = qr/(?:[ \t]|\x02\d+\x02)*/;
my $ITYPE = qr/(?:\([^()]*\) -> \w+|Array<(?:[^<>]|<[^<>]*>)*>|\w+)/;
sub ty {
  my $i = $_[0];
  return 'number' if $i eq 'num'; return 'boolean' if $i eq 'bool'; return 'string' if $i eq 'str';
  if ($i =~ /^Array<(.*)>$/) { return 'Array<' . ty($1) . '>'; }
  if ($i =~ /^\(([^()]*)\) -> (\w+)$/) { my ($ps, $ret) = ($1, $2); return '(' . join(', ', map { /^(\w+): (.+)$/ ? "$1: " . ty($2) : ty($_) } split(/, /, $ps)) . ') => ' . ty($ret); }
  return $i;
}
sub fields { my $s = $_[0]; $s =~ s/(\w+):($G0)($ITYPE)/"$1:$2" . ty($3)/ge; $s }
$t =~ s{^fn($G1)(\w+)($G0)\(([^()]*)\) -> ($ITYPE)}{"function" . $1 . $2 . $3 . "(" . fields($4) . "): " . ty($5)}gme;
$t =~ s{\(([^()]*)\) -> ($ITYPE)($G0)=>}{"(" . fields($1) . "): " . ty($2) . $3 . "=>"}ge;
$t =~ s{^type($G1)(\w+)($G0)=($G0)\{(.*?)\}}{"type" . $1 . $2 . $3 . "=" . $4 . "\{" . fields($5) . "\}"}gmse;
$t =~ s{((?:^$H0|for$G0\($G0)let \w+:$G0)($ITYPE)}{$1 . ty($2)}gme;
$t =~ s{(=$G0)<(?:[^<>]|<[^<>]*>)*>\[}{$1 . "["}ge;      # erase the array-literal mark
$t =~ s{(=$G0)[A-Z]\w*\{}{$1 . "\{"}ge;                   # erase the record-literal mark
$t =~ s{\.($G0)\@(\w+)}{.$1$2}g;                           # erase the builtin-member mark
$t =~ s{(?<![=!<>])==(?!=)}{===}g; $t =~ s{!=(?!=)}{!==}g;
$t =~ s{[\x02\x03](\d+)[\x02\x03]}{$held[$1]}g;
print $t;
