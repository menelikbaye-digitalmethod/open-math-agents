import Mathlib

/-!
# Quantifying the sense in which the Thue-Morse sequence is the fairest turn taking algorithm

Source: https://mathoverflow.net/questions/394169 (Nate River, 31 May 2021).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question, quoted from the source:

> Using $0$ to denote that the first player should shoot and $1$ for the second, the sequence is
> defined by the following iterative process - start with the string $1$. At each iteration step,
> append the binary complement of the string to the end. [...] Thus the sequence of strings starts
> as follows: $1, 10, 1001, 10010110, \dots$
> The Thue Morse sequence is the infinite string obtained by iterating this process. The full
> sequence begins: $01101001100101101001011001101001 \dots$
>
> Define, for each $0$-$1$ valued sequence $\{a_n\}$ the advantage sequence $\{Va_n\}$ as follows:
> $Va_n := \sum_{i = 0}^{n-1} (-1)^{a_i + 1}$ [...]
> Define now for each $k \geq 1$ the k-th order advantage sequence $\{V^ka_n\}$ by
> $V^1 a_n := Va_n$, $V^ka_n := \sum_{i = 0}^{n-1} V^{k-1}a_i$ for $k > 1$.
>
> Now, let us define a partial order on the set of $0$-$1$ valued sequences as follows:
> $\{a_n\} ≥ \{b_n\}$ if for all $k \geq 1$, there exists some $N > 0$ such that
> $\sum_{i = 0}^{n} |V^k a_i| ≥ \sum_{i = 0}^{n} |V^k b_i|$ for all $n > N$.
> As is customary, we say $\{a_n\} > \{b_n\}$ if $\{a_n\} ≥ \{b_n\}$ but not vice versa.
>
> Problem: Denote by $\{T_n\}$ the Thue-Morse sequence. Is it true that $\{T_n\} < \{a_n\}$ for
> any other $0$-$1$ valued sequence $\{a_n\}$ such that $a_0 = 1$?

Model. A `0`-`1` valued sequence is a function `a : ℕ → ℕ` with `a n ≤ 1` for all `n`.
`adv a k n` is `V^k a_n` for `k ≥ 1`, defined exactly by the asker's recursion, with the
auxiliary level `adv a 0 n = (-1)^(a n + 1)` so that `adv a 1 = V a`.

Reading choices (for the reviewer):
1. The source gives two conventions for the Thue-Morse sequence: the iteration started from the
   string `1` (giving `1001011001101001...`) and a displayed sequence starting with `0`. We use
   the iterative one, `T n = 1` iff the binary digit sum of `n` is even, because the problem
   requires `a_0 = 1`. Complementing a sequence negates every `V^k`, so the sums of `|V^k|`, and
   hence the order and the answer, are the same for either convention.
2. We use the current (edited, weakened) version of the order quoted above.
3. Any other sequence is read as every `0`-`1` sequence `a ≠ T` with `a 0 = 1`.
-/

namespace OMA.S_mo_394169

/-- The advantage sequences: `adv a 0 n = (-1)^(a n + 1)` and
`adv a (k+1) n = ∑_{i<n} adv a k i`. So `adv a k = V^k a` for every `k ≥ 1`. -/
def adv (a : ℕ → ℕ) : ℕ → ℕ → ℤ
  | 0, n => (-1) ^ (a n + 1)
  | k + 1, n => ∑ i ∈ Finset.range n, adv a k i

/-- The asker's (weakened) order `a ≥ b`: for every `k ≥ 1` there is `N > 0` with
`∑_{i=0}^{n} |V^k b_i| ≤ ∑_{i=0}^{n} |V^k a_i|` for all `n > N`. -/
def seqGe (a b : ℕ → ℕ) : Prop :=
  ∀ k ≥ 1, ∃ N > 0, ∀ n > N,
    ∑ i ∈ Finset.range (n + 1), |adv b k i| ≤ ∑ i ∈ Finset.range (n + 1), |adv a k i|

/-- `b < a`: `a ≥ b` but not `b ≥ a`. -/
def seqLt (b a : ℕ → ℕ) : Prop := seqGe a b ∧ ¬ seqGe b a

/-- The Thue-Morse sequence in the asker's iterative convention (start with `1`, append the
complement): `T n = 1` iff the binary digit sum of `n` is even. It begins `1001011001101001...`. -/
def T (n : ℕ) : ℕ := if Even (Nat.digits 2 n).sum then 1 else 0

/-- The asker's question: every `0`-`1` valued sequence `a ≠ T` with `a 0 = 1` satisfies
`T < a`. -/
theorem main : ∀ a : ℕ → ℕ, (∀ n, a n ≤ 1) → a 0 = 1 → a ≠ T → seqLt T a := by
  sorry

end OMA.S_mo_394169
