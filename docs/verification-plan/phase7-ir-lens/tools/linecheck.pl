# Line-level conservation check between a JS source and its C#-S form: same line count apart from the
# scaffold, and per line the same terminator, indentation, blank lines, `//` comment text and trailing
# whitespace. Design-stage evidence; the lens itself is specified to conserve every gap byte.
# usage: perl linecheck.pl <js> <cs> <scaffold_lines_before_the_mapped_text>
use strict; use warnings;
my ($jsf, $csf, $k) = @ARGV;
sub slurp { open(my $h, '<:raw', $_[0]) or die "$_[0]: $!"; local $/; my $d = <$h>; close $h; $d }
sub lines { my @l; my $d = $_[0]; while ($d =~ /\G([^\r\n]*)(\r\n|\n|\r|\z)/g) { last if $1 eq '' && $2 eq ''; push @l, [$1, $2]; } @l }
my $jsd = slurp($jsf); my $csd = slurp($csf);
my ($eol) = $jsd =~ /(\r\n|\n|\r)/; $eol = "\n" unless defined $eol;
my @js = lines($jsd); my @cs = lines($csd);
my @bad;
push @bad, sprintf("line count: js=%d cs=%d expected cs=js+%d+1", scalar @js, scalar @cs, $k) unless @cs == @js + $k + 1;
my ($cmt, $blank, $crlf) = (0, 0, 0);
for my $i (0 .. $#js) {
  my ($jt, $je) = @{$js[$i]}; my $c = $cs[$i + $k] or do { push @bad, "missing cs line for js line " . ($i + 1); next };
  my ($ct, $ce) = @$c;
  # a source without a final terminator gets the file's terminator before the scaffold close
  my $want = ($i == $#js && $je eq '') ? $eol : $je;
  push @bad, "line " . ($i + 1) . ": terminator differs" unless $ce eq $want;
  $crlf++ if $je eq "\r\n";
  my ($ji) = $jt =~ /^([ \t]*)/; my ($ci) = $ct =~ /^([ \t]*)/;
  push @bad, "line " . ($i + 1) . ": indentation differs" unless $ji eq $ci;
  if ($jt =~ /^\s*$/) { $blank++; push @bad, "line " . ($i + 1) . ": blank line not conserved" unless $ct eq $jt; }
  if ($jt =~ m{(//.*)$}) { $cmt++; my $jc = $1; push @bad, "line " . ($i + 1) . ": comment not conserved" unless $ct =~ /\Q$jc\E$/; }
  my ($jtr) = $jt =~ /([ \t]*)$/; my ($ctr) = $ct =~ /([ \t]*)$/;
  push @bad, "line " . ($i + 1) . ": trailing whitespace differs" unless $jtr eq $ctr;
}
my $last = $cs[$#cs]; push @bad, "last cs line is not the scaffold close" unless $last->[0] eq '}';
push @bad, "final terminator differs" unless $js[$#js][1] eq $last->[1];
printf "%s  js_lines=%d cs_lines=%d scaffold=%d+1 comments=%d blank=%d crlf_lines=%d  %s\n", ($jsf =~ m{([^/\\]+)$})[0], scalar @js, scalar @cs, $k, $cmt, $blank, $crlf, (@bad ? "FAIL" : "OK");
print "    $_\n" for @bad;
exit(@bad ? 1 : 0);
