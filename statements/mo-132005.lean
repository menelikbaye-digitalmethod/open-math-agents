import Mathlib

/-!
# On avoiding a linear subspace of an algebra

Source: https://mathoverflow.net/questions/132005
Credit: @faddat

The question: Let `R = ⨁_{n ≥ 0} R_n` be a standard graded algebra over an infinite field
`K = R_0`. Suppose `depth R > 0`. Thus there exist linear forms which are non-zero divisors
of `R`. Let `a ≥ 2` and let `V` be a `K`-subspace of `R_a`. Assume that
`dim V + dim R_{a-1} < dim R_a`. Then DOES there exist a linear form `x` which is a
non-zero divisor on `R` such that `V ∩ x R_{a-1} = 0`? (The asker: I think the assertion is
true.)

Formalisation choices.
* A graded `K`-algebra is a commutative `K`-algebra `R` with a family `𝒜 : ℕ → Submodule K R`
  carrying Mathlib's `GradedAlgebra 𝒜` structure; `R_n` is `𝒜 n`.
* `K = R_0` is the hypothesis that `𝒜 0` is the image of `K` in `R`.
* Standard graded means that `R` is generated as a `K`-algebra by finitely many elements of
  degree one: `𝒜 1` is a finite-dimensional `K`-space and `Algebra.adjoin K (𝒜 1) = ⊤`.
* `depth R > 0` means that the irrelevant ideal contains a non-zero-divisor; over an infinite
  field this is equivalent (as the asker notes) to the existence of a linear form (an element
  of `𝒜 1`) that is a non-zero-divisor, and this is the form of the hypothesis used here.
* `dim` is `Module.finrank K`.
* A linear form is an element of `𝒜 1`; non-zero-divisor is membership in `nonZeroDivisors R`.
* `V ∩ x R_{a-1} = 0` is stated as: every element `x * r` with `r ∈ 𝒜 (a - 1)` that lies in
  `V` is zero.
-/

namespace OMA.S_mo_132005

/-- For a standard graded algebra of positive depth over an infinite field and a subspace `V`
of `R_a` with `dim V + dim R_{a-1} < dim R_a`, some linear non-zero-divisor `x` has
`V ∩ x R_{a-1} = 0`. -/
theorem main : ∀ (K : Type) [Field K] [Infinite K] (R : Type) [CommRing R] [Algebra K R]
    (𝒜 : ℕ → Submodule K R) [GradedAlgebra 𝒜],
    𝒜 0 = LinearMap.range (Algebra.linearMap K R) →
    Module.Finite K (𝒜 1) →
    Algebra.adjoin K (𝒜 1 : Set R) = ⊤ →
    (∃ x ∈ 𝒜 1, x ∈ nonZeroDivisors R) →
    ∀ a : ℕ, 2 ≤ a → ∀ V : Submodule K R, V ≤ 𝒜 a →
      Module.finrank K V + Module.finrank K (𝒜 (a - 1)) < Module.finrank K (𝒜 a) →
      ∃ x ∈ 𝒜 1, x ∈ nonZeroDivisors R ∧ ∀ r ∈ 𝒜 (a - 1), x * r ∈ V → x * r = 0 := by
  sorry

end OMA.S_mo_132005
