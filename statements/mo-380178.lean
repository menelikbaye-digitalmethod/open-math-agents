import Mathlib

/-!
# Limit of infinite power tower lim_{n → +∞} a_0^(a_1^(...^(a_n))) / b_0^(b_1^(...^(b_n)))

Source: https://mathoverflow.net/questions/380178
Credit: @sebastianbachmaier

The post (MathOverflow 380178, read through the public API on 1 December 2026, when it had no
answer) reads, with the index sets of the sequences left out and the display for ~sup, which is
the one for ~inf with limsup in place of liminf, abbreviated in brackets:
  Let $\{a_n\}$ be a sequence of natural numbers. Let us define a function which roughly 'make a
  tower of powers out of $\{a_n\}$', i.e. $$F:\mathbb{N}^{\mathbb{N}} \rightarrow \mathbb{N} \cup
  \{+\infty\}$$ with $$F(\{a_n\})=a_0^{a_1^{a_2^{.^{.^{.}}}}}$$ where the associativity is from
  the right (indeed $F$ has to be defined technically as a limit, which can be $+\infty$ of
  course). Clearly if for some $n$ we have $a_n=0$ or $a_n=1$ then $F(\{a_n\})$ is finite. Now
  let us define an equivalence relation $\sim_{inf}$ on $\mathbb{N}^{\mathbb{N}}$ setting
  $$\{a_n\} \sim \{b_n\} \iff \liminf_{n \rightarrow +\infty}
  \frac{a_0^{a_1^{a_2^{.^{.^{a_n}}}}}}{b_0^{b_1^{b_2^{.^{.^{b_n}}}}}} :=
  \frac{F(\{a_n\})}{F(\{b_n\})} \: \text{is finite and non zero}$$
  Similarly let us define the equivalence relation $\sim_{sup}$ setting [the same with
  $\limsup$]. My question now is the following: does there exist a sequence $\{a_n\}$ with
  $a_n \neq 0,1$ for every $n \in \mathbb{N}$ such that an equivalence class for $\sim_{inf}$ or
  $\sim_{sup}$ has more than $1$ element, i.e. $|[\{a_n\}]_{\sim_{inf}}| \geq 2$ or
  $|[\{a_n\}]_{\sim_{sup}}| \geq 2$ ?

What is stated: the affirmative answer. There are sequences a and b of natural numbers with
a_n ≥ 2 for every n and b ≠ a such that the lower limit, or the upper limit, of the ratios
T_n(a) / T_n(b) of the finite towers T_n(c) = c_0^(c_1^(...^(c_n))) is finite and nonzero.

Reading choices:
* Natural numbers include 0 (the post speaks of a_n = 0), and a_n ≠ 0, 1 is `2 ≤ a n`.
* The tower of height n is `tower n c = c 0 ^ (c 1 ^ (... ^ c n))`, associated from the right,
  and the quantity compared with 0 and +∞ is the liminf (limsup) over n of the ratio of the two
  finite towers, as in the displayed formulas of the post.
* The ratio is taken in [0, ∞] (`ENNReal`), so that liminf and limsup always exist and 'finite
  and non zero' means different from 0 and from ∞. Only a is required to avoid 0 and 1; b is any
  sequence of natural numbers, as in the post. If b has an entry 0 or 1, then the towers of b
  are bounded (and may vanish, with the convention 0^0 = 1) while those of a tend to infinity, so
  all ratios tend to ∞ and such a b is never a witness; conventions for these b do not matter.
* The class of a has more than one element when some b ≠ a is related to a (a is related to
  itself, all ratios being 1). The relations are not symmetric, so the class of a could mean
  the b with a ~ b or the b with b ~ a. Because the question joins ~inf and ~sup by 'or', both
  readings give the same statement: T_n(b) / T_n(a) is the inverse of T_n(a) / T_n(b) in
  [0, ∞], so its limsup is finite and nonzero exactly when the liminf of T_n(a) / T_n(b) is,
  and the same with liminf and limsup exchanged.

Open as far as I know; the post has no answer.
-/

namespace OMA.S_mo_380178

/-- `tower n c = c 0 ^ (c 1 ^ (... ^ c n))`, associated from the right. -/
def tower : ℕ → (ℕ → ℕ) → ℕ
  | 0, c => c 0
  | n + 1, c => c 0 ^ tower n (fun k => c (k + 1))

/-- The ratio of the towers of height `n` of `a` and of `b`, as an element of `[0, ∞]`. -/
noncomputable def ratio (a b : ℕ → ℕ) (n : ℕ) : ENNReal :=
  (tower n a : ENNReal) / (tower n b : ENNReal)

/-- There are sequences `a ≠ b` of natural numbers, `a` with all entries at least `2`, such that
the liminf or the limsup of the ratios of their finite power towers is finite and nonzero. -/
theorem main :
    ∃ a b : ℕ → ℕ, (∀ n : ℕ, 2 ≤ a n) ∧ b ≠ a ∧
      ((Filter.liminf (ratio a b) Filter.atTop ≠ 0 ∧
          Filter.liminf (ratio a b) Filter.atTop ≠ ⊤) ∨
        (Filter.limsup (ratio a b) Filter.atTop ≠ 0 ∧
          Filter.limsup (ratio a b) Filter.atTop ≠ ⊤)) := by
  sorry

end OMA.S_mo_380178
