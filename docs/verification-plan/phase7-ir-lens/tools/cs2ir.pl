# C#-S -> hub form (`.bjs`): respelling. Regex-level transcription of the rule table for the forms the
# samples exercise; design-stage evidence, not the lens. The respelling is local and needs no types.
# usage: perl cs2ir.pl <file.cs>   (writes the hub-form bytes to stdout)
use strict; use warnings; binmode(STDOUT);
local $/; open(my $h, '<:raw', $ARGV[0]) or die "$ARGV[0]: $!"; my $t = <$h>; close $h;
my $bom = ($t =~ s/\A\xEF\xBB\xBF//) ? "\xEF\xBB\xBF" : '';
my $eol = ($t =~ /(\r\n|\n|\r)/) ? $1 : "\n";
# scaffold: namespace line, alias lines, class open, class close (all canonical)
my %alias;
$t =~ s/\Anamespace BabelJsProgram;\Q$eol\E// or die "scaffold namespace line not found";
while ($t =~ s/\Ausing (JsFn(?:_\w+)*) = System\.Func<([^;]*)>;\Q$eol\E//) { $alias{$1} = $2; }
$t =~ s/\Astatic partial class Program \{\Q$eol\E// or die "scaffold open not found";
if ($t =~ s/\}\Q$eol\E\z//) { } elsif ($t =~ s/\Q$eol\E\}\z//) { } else { die "scaffold close not found"; }
my @held;
$t =~ s{(//[^\r\n]*|/\*.*?\*/)|("(?:[^"\\]|\\.)*")}{ push @held, defined $1 ? $1 : $2; (defined $1 ? "\x02" : "\x03") . $#held . (defined $1 ? "\x02" : "\x03") }gse;
my $G0 = qr/(?:\s|\x02\d+\x02)*/; my $G1 = qr/(?:\s|\x02\d+\x02)+/; my $H0 = qr/(?:[ \t]|\x02\d+\x02)*/;
my $TYPE = qr/[A-Za-z_]\w*(?:<(?:[^<>]|<[^<>]*>)*>)?/;
sub split_top { my @p; my $s = $_[0]; while ($s =~ /\G((?:[^,<>]|<(?:[^<>]|<[^<>]*>)*>)+)(?:,|\z)/g) { push @p, $1; } @p }
sub ty {
  my $c = $_[0];
  return 'num' if $c eq 'double'; return 'bool' if $c eq 'bool'; return 'str' if $c eq 'string'; return 'void' if $c eq 'void';
  if (exists $alias{$c}) {
    my @names = split /_/, substr($c, 5); my @args = map { s/^\s+|\s+$//gr } split_top($alias{$c});
    my $ret = pop @args; my @ps; for my $i (0..$#args) { push @ps, "$names[$i]: " . ty($args[$i]); }
    return '(' . join(', ', @ps) . ') -> ' . ty($ret);
  }
  if ($c =~ /^Func<(.*)>$/) { my @args = map { s/^\s+|\s+$//gr } split_top($1); my $ret = pop @args; return '(' . join(', ', map { ty($_) } @args) . ') -> ' . ty($ret); }
  if ($c =~ /^JsArr<(.*)>$/) { return 'Array<' . ty($1) . '>'; }
  return $c;
}
sub params { my @o; for my $p (split_top($_[0])) { $p =~ /^($G0)($TYPE)($G1)(\w+)($G0)$/ or die "param: [$p]"; push @o, $1 . $4 . ":" . $3 . ty($2) . $5; } join(',', @o) }
sub rec_fields { my $s = $_[0];
  $s =~ s/public ($TYPE)($G1)(\w+)($G0);(?=${G0}public\b)/$3 . ":" . $2 . ty($1) . $4 . ","/ge;
  $s =~ s/public ($TYPE)($G1)(\w+);/$3 . ":" . $2 . ty($1)/e; $s }
sub rec_inits { my $s = $_[0]; $s =~ s/(\A|,)($G0)(\w+) =(?!=)/$1 . $2 . $3 . ":"/ge; $s }

$t =~ s{public sealed class($G1)(\w+)($G0): JsRec($G0)\{(.*?)\}($G0);}{"type" . $1 . $2 . $3 . "=" . $4 . "\{" . rec_fields($5) . "\}" . $6 . ";"}gse;
$t =~ s{^static ($TYPE)($G1)(\w+)($G0)\(([^)]*)\)($G0)\{}{"fn" . $2 . $3 . $4 . "(" . params($5) . ") -> " . ty($1) . $6 . "\{"}gme;
$t =~ s{($TYPE) \(([^()]*)\)($G0)=>}{"(" . params($2) . ") -> " . ty($1) . $3 . "=>"}ge;
$t =~ s{^($H0)(?!type\b|return\b|fn\b)($TYPE)($G1)(\w+)($G0)=(?!=)}{$1 . "let " . $4 . ":" . $3 . ty($2) . $5 . "="}gme;
$t =~ s{(for$G0\($G0)($TYPE)($G1)(\w+)($G0)=(?!=)}{$1 . "let " . $4 . ":" . $3 . ty($2) . $5 . "="}ge;
$t =~ s{new JsArr<((?:[^<>]|<[^<>]*>)*)> \{((?:[^{}]|\{[^{}]*\})*)\}}{"<" . ty($1) . ">[" . $2 . "]"}ge;
$t =~ s{new (\w+) \{([^{}]*)\}}{$1 . "\{" . rec_inits($2) . "\}"}ge;
$t =~ s{\.($G0)length\(\)}{.$1\@length}g;
$t =~ s{\.($G0)push\b}{.$1\@push}g;
1 while $t =~ s{Js\.I(\((?:[^()]++|(?1))*\))}{substr($1, 1, -1)}e;
$t =~ s{(?<![A-Za-z_0-9.\x02\x03])(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)d\b}{$1}g;
$t = $bom . $t;
$t =~ s{[\x02\x03](\d+)[\x02\x03]}{$held[$1]}g;
print $t;
