import Mathlib

/-!
# Is there a result that connects the discriminant of an order to the discriminants of the generators of an integral basis for the order?

Source: https://mathoverflow.net/questions/312554
Credit: @xor2k

The question (MathOverflow 312554) reads:
  Let $\left\{ 1 , \omega_1, \dots , \omega_{n-1} \right\}$ be an integral basis for an order
  $\mathcal{O}$ of a number field of degree $n$ over $\mathbb{Q}$, let $\Delta $ be the
  discriminant of $\mathcal{O}$, and let $D \left( \omega_j \right)$ denote the discriminant of
  $\omega_j$. Is there a result that connects the discriminant of $\mathcal{O}$ to the
  discriminants of the generators of an integral basis for $\mathcal{O}$? e.i. something like
  \begin{equation} \Delta = \gcd \left\{ D\left( \omega_j \right) \right\}_{j=1}^{n-1},
  \end{equation} which would claim that the indices $a_j$ of $\mathbb{Z}[\omega_j]$ (for
  $j \geq 1$) in $\mathcal{O}$ are relatively prime? If the equation set out above is false in
  general, what is known about $\gcd \left\{ a_j \right\}_{j=1}^{n-1}$?

What is stated: the displayed equation, for every number field `K`, every order `O` of `K` and
every integral basis `1, ω_1, ..., ω_(n-1)` of `O`. The equation is FALSE in general (the proof
file is a disproof), so the last question of the post (what is known about the gcd of the
indices) is the one that remains; it is open-ended, has no stated candidate, and is not stated.

How the notions of the post map to Lean:
* A number field of degree `n`: `K` with `[Field K] [NumberField K]` and
  `Module.finrank ℚ K = m + 1`; the degree is written `n = m + 1`.
* An order `O` with the integral basis `1, ω_1, ..., ω_(n-1)`: a subring `O : Subring K` together
  with a basis `b : Module.Basis (Fin (m + 1)) ℤ O` of `O` as a module over the integers with
  `b 0 = 1`; `ω_j` is `b j.succ` for `j : Fin m` (so `j.succ` runs over the indices `1, ..., n-1`).
  A subring of `K` that is a free module over the integers of rank `[K : ℚ]` is exactly an order of
  `K`. The post says order, not ring of integers, so non-maximal orders are instances.
* `Δ`, the discriminant of `O`: `Algebra.discr ℤ b`, the determinant of the matrix of the traces
  `Tr(b i * b j)`, where `Tr` is the trace of `O` over the integers. This is the way Mathlib
  defines the discriminant of a number field (`NumberField.discr K` is `Algebra.discr ℤ` of an
  integral basis of the ring of integers). Since a basis of `O` over the integers is a basis of
  `K` over the rationals, this trace is the restriction of the trace of `K` over `ℚ`.
* `D(ω)`, the discriminant of the element `ω`: the discriminant of the family
  `1, ω, ..., ω^(n-1)`, that is `Algebra.discr ℤ fun i : Fin (m + 1) => ω ^ (i : ℕ)`. This is the
  usual definition; it equals `a^2 * Δ` when `ℤ[ω]` has finite index `a` in `O` (this is the
  relation with the indices `a_j` that the post uses) and it is `0` when `ω` does not generate
  `K`.

Reading choices:
* Sign. A gcd is nonnegative while discriminants can be negative, so the equation is read up to
  sign: both sides are taken in absolute value (`Int.natAbs`), and the gcd is the gcd of natural
  numbers (`Finset.gcd`). This is the weakest reading; read this way the equation says exactly
  that the gcd of the indices `a_j` is `1`, which is how the post paraphrases it.
* A basis element that does not generate `K` has discriminant `0` and is neutral for the gcd
  (its index is infinite). In a field of prime degree this does not occur.
* `1 ≤ m`, that is `n ≥ 2`, is assumed: the index set `j = 1, ..., n-1` of the post is nonempty.
  (For `n = 1` the gcd of the empty family is `0`, a degenerate failure that is excluded here;
  for `n = 2` the equation is true, since `ℤ[ω_1] = O`.)

Where it is settled: the page has no answer in the public data dump of April 2024 (later answers
and edits were not seen). The equation fails for `n = 3`. Let `α` be a cube root of `2`,
`K = ℚ(α)` and `O = ℤ + 2 ℤ[α]`, an order of `K` with the integral basis `1, 2α, 2α^2`. Then
`Δ = -1728`, `D(2α) = -6912` and `D(2α^2) = -27648`, with gcd `6912`: both indices (`2` and `4`)
are even. In fact every element of this order generates a subring of even index, so the
equation fails for every integral basis of `O`. These numbers were computed with PARI/GP before
formalizing. The equation also fails for the maximal order `ℤ[α]` of the same field with the
integral basis `1, 4α + α^2, 39α + 10α^2`: the indices are `62` and `57319 = 31 * 43^2`
(also computed with PARI/GP), so the failure does not depend on the order being non-maximal.
-/

namespace OMA.S_mo_312554

/-- The equation of the question: for an order `O` of a number field `K` of degree `n = m + 1 ≥ 2`
with an integral basis `b 0 = 1, b 1, ..., b m`, the absolute value of the discriminant of `O`
is the gcd of the absolute values of the discriminants of the basis elements `b 1, ..., b m`,
where the discriminant of an element `ω` is the discriminant of `1, ω, ..., ω^(n-1)`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (O : Subring K)
      (b : Module.Basis (Fin (m + 1)) ℤ O),
      1 ≤ m → Module.finrank ℚ K = m + 1 → b 0 = 1 →
      (Algebra.discr ℤ b).natAbs =
        Finset.univ.gcd fun j : Fin m =>
          (Algebra.discr ℤ fun i : Fin (m + 1) => b j.succ ^ (i : ℕ)).natAbs := by
  sorry

end OMA.S_mo_312554
