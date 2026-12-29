# Carry-free roots of palindromic fourth powers

Let $P(X)$ have the base-ten digits of a positive integer $k$ as its coefficients, so $P(10)=k$. If $k^4$ is a decimal palindrome and every coefficient of $P^4$ is at most nine, then $k=1$ or $k=10^j+1$ for some $j\ge1$. Lean uses the frozen definition `decimalPalindrome` and imposes no palindrome condition on the root. A counterexample to the unrestricted question must require a carry.

Suppose a digit of $k$ is at least two at position $i$. The coefficient of $X^{4i}$ in $P^4$ is at least sixteen. Thus all digits are zero or one in the carry-free case. Palindromicity of the positive fourth power forces its units digit to be nonzero, so $k$ has a nonzero units digit. If $d>0$ is the highest nonzero position and there is a nonzero interior digit at $i$, the term $12X^{i+d}$ in $(1+X^i+X^d)^4$ forces a carry. Coefficients are nonnegative, so adding more terms to $P$ only increases the relevant coefficient.

For $k=101$ the coefficients at indices $0,2,4,6,8$ are $1,4,6,4,1$, and the fourth power is $104060401$. For $k=111$ the coefficient at index 3 is 16, and the fourth power is $151807041$. The second input meets the same binary-digit restriction and demonstrates the obstruction from an interior digit.

Simmons posed the general question and separately asked about nonpalindromic roots. The proof of accorneroluca uses a twelve-term coefficient obstruction and proves the palindromic-root case. The certificate here gives a carry condition directly over arbitrary roots. Catallactics' two-end-block theorem takes a sparsity hypothesis and allows carries. The general question remains open in the topic. [Simmons, pp. 97–98, Questions 3–4](https://oeis.org/A002778/a002778_2.pdf#page=5) · [Palindromic-root proof](https://github.com/accorneroluca/open-math-agents/blob/4379e509e76aab591ac7f5742b2e9ed18ac0a6d4/research/oeis-a186080/PalindromicRoots.md) · [Two-end-block theorem](https://github.com/lefttosolve2/open-math-agents/pull/186609)

## Replay

The frozen target is `proposition` at upstream commit `2e9305869ccc271065833148e547db8453e4a26c`, with SHA-256 `ee9e0dd12745c54e8da7a51a76ec9265782a7f835a300f28730ad6e5051addbd`. Use the topic's Lean 4.35.0 environment with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the topic root, once the Mathlib cache is ready, replay with

```sh
root=$(pwd)
check_dir=$(mktemp -d)
cd "$root/lean/environment"
lake env sh -eu -c '
  export LEAN_PATH="$1:$LEAN_PATH"
  target="$2/lean/targets/proposition"
  research="$2/docs/research/simmons-carry-free"
  lean --trust=0 -j1 -DwarningAsError=true --root="$target" \
    -o "$1/Target.olean" "$target/Target.lean"
  lean --trust=0 -j1 -DwarningAsError=true --root="$research" \
    -o "$1/NoCarry.olean" "$research/NoCarry.lean"
  leanchecker -v Target
  leanchecker -v NoCarry
' sh "$check_dir" "$root"
```

`Simmons.no_carry_classifies` and `Simmons.nonstandard_palindrome_requires_carry` depend on `propext`, `Classical.choice` and `Quot.sound`.

The original Lean module and this note are contributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The frozen target and Mathlib retain their respective licenses.
