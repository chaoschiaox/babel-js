# Prints the comments of a JS, hub-form or C#-S text in order, each followed by a NUL byte.
# String literals are skipped, so `//` inside a string is not a comment. Design-stage evidence, not the lens.
# usage: perl comments.pl <file>
use strict; use warnings; binmode(STDOUT);
local $/; open(my $h, '<:raw', $ARGV[0]) or die "$ARGV[0]: $!"; my $t = <$h>; close $h;
while ($t =~ m{("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)*')|(//[^\r\n]*|/\*.*?\*/)}gs) { print $2, "\0" if defined $2; }
