import Mathlib

/-!
https://mathoverflow.net/questions/414814

Construct a cyclic extension of the rationals of degree eight with explicit
rules for multiplication and Galois action, especially the product of an
element and its conjugate. In the seventeenth cyclotomic field take the
fixed field of inversion. The periods indexed by residues i are the sums
of the ith power of a primitive root and its reciprocal. Indices one to
eight give the basis. Opposite indices agree, the zero period is two, and
the sum of the basis elements is minus one. Thus every term in the product
formula reduces immediately to rational basis coordinates.
David E. Speyer gave the period basis and its multiplication in MathOverflow comments.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_414814

open scoped BigOperators

abbrev Ambient := CyclotomicField 17 ℚ
abbrev index (i : Fin 8) : ZMod 17 := (i.val : ZMod 17)+1

theorem main : ∃ L : IntermediateField ℚ Ambient, IsGalois ℚ L ∧ Module.finrank ℚ L = 8 ∧
    ∃ (σ : L ≃ₐ[ℚ] L) (e : ZMod 17 → L) (B : Module.Basis (Fin 8) ℚ L),
      (∀ τ : L ≃ₐ[ℚ] L, ∃ k : ℕ, τ = σ^k) ∧ (∀ i, B i = e (index i)) ∧
      e 0 = 2 ∧ ((∑ i, B i) = -1) ∧ (∀ i, e (-i) = e i) ∧
      (∀ i j, e i*e j = e (i+j)+e (i-j)) ∧ (∀ i, σ (e i) = e (3*i)) ∧
      ∀ b : Fin 8 → ℚ, let x := ∑ i, b i • B i
        x*σ x = ∑ i, ∑ j, (b i*b j) • (e (index i+3*index j)+e (index i-3*index j)) := by
  sorry

end OMA.S_mo_414814
