import Mathlib

/-! # Torsion in the spectral sequence for a stratified complex variety
https://mathoverflow.net/questions/450356

We work with the algebraic data of the given integral spectral sequence. The
extra geometric hypothesis is that the compactly supported cohomology of each
stratum is concentrated in its top real degree (as for affine-space strata).
No hypothesis on the abutment is needed for this criterion.
-/

namespace OMA.S_mo_450356

/-- The groups, differentials, and kernel/image rule for successive pages
of a cohomological spectral sequence starting on page 1. -/
structure Pages where
  E : ℕ → ℤ → ℤ → AddCommGrpCat.{0}
  d : ∀ (r : ℕ) (p q : ℤ), E r p q →+ E r (p + r) (q + 1 - r)
  next : ∀ r : ℕ, 1 ≤ r → ∀ p q : ℤ,
    ∃ i : E r (p - r) (q - 1 + r) →+ E r p q,
      (∀ x, HEq (i x) (d r (p - r) (q - 1 + r) x)) ∧
      ∃ f : (d r p q).ker →+ E (r + 1) p q,
        Function.Surjective f ∧
        ∀ x, f x = 0 ↔ ∃ y, i y = x.val

/-- The given first page is the dimension-indexed direct sum of compactly
supported cohomology groups; top-degree concentration guarantees both
conclusions (in fact degeneration already on page 1). -/
theorem main :
    ∀ (I : Type) (dim : I → ℕ) (Hc : I → ℤ → AddCommGrpCat.{0}) (S : Pages),
    (∀ p q : ℤ, Nonempty (S.E 1 p q ≃+
      DirectSum {i : I // (dim i : ℤ) = p} (fun i => Hc i.val (p + q)))) →
    (∀ i k, Module.IsTorsionFree ℤ (Hc i k)) →
    (∀ i k, k ≠ 2 * (dim i : ℤ) → Subsingleton (Hc i k)) →
    (∀ p q, Module.IsTorsionFree ℤ (S.E 2 p q)) ∧
    (∀ (r : ℕ), 2 ≤ r → ∀ p q, S.d r p q = 0) := by sorry

end OMA.S_mo_450356
