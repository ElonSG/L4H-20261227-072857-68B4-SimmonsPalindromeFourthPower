# Roots of palindromic fourth powers in base ten

## Original statement

Let $k$ be a positive integer. Suppose the base ten expansion of $k^4$, with no leading zeros, reads the same forwards and backwards. Must $k=1$ or $k=10^j+1$ for some integer $j\ge1$? Equivalently, must the first and last digits of $k$ both be $1$ and all digits in between be $0$?

## Source or original work

Gustavus J. Simmons asked about other roots in Question three of Palindromic Powers. Matevz Markovic recorded the pattern in OEIS A186080. Klaus Brockhaus clarified the digit condition. Lenqth recorded the decimal reversal test in Open Math Agents. The reductions by accorneroluca and catallactics cover special cases.

## Definitions and assumptions

The root itself need not be assumed palindromic. For $k=1$ the first digit is also the last digit. For $j=1$ the root is $11$ and there are no intervening zeros. The table contains $0$, but the question excludes it.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Decimal palindromes that are fourth powers

https://raw.githubusercontent.com/oeis/oeisdata/1e1949b90910bdfb004d00629912506087e5a27a/seq/A186/A186080.seq

Paper 6b2e3013a3bf4a321ae91bf8 / 9 / root

SHA-256: 28e6018e3805f545d428af0eb1b776ec73924706da0ae9f3b03ccec56eab08f2

OEIS A186080, revision sixty six, line seven, the conjecture about the root of a positive palindromic fourth power.

%C A186080 Conjecture: If k^4 is a palindrome > 0, then k begins and ends with digit 1, all other digits of k being 0.
