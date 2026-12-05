import Mathlib

/-!
# Krull dimension of an ultrapower ring

Source: https://mathoverflow.net/questions/140854

Let $F$ be an $\omega_1$-incomplete (non-countably-complete) ultrafilter on a set $X$, and let
$R$ be a commutative ring.
1. If $R$ is a $1$-dimensional local integral domain, then the ultrapower $R_F = \mathrm{Germ}_F(R)$
   is a local integral domain with $\dim R_F \ge 2$.
2. More generally, if $1 \le \dim R < \infty$, then $\dim R < \dim R_F$.
-/

namespace OMA.S_mo_140854

/-- If `F : Ultrafilter X` is non-countably-complete (`∃ A : ℕ → Set X, (∀ k, A k ∈ F) ∧ ⋂ k, A k = ∅`),
then:
1. For any `1`-dimensional local integral domain `R`, the ultrapower `Filter.Germ (F : Filter X) R`
   is a local integral domain with Krull dimension at least `2`.
2. For any commutative ring `R` with `1 ≤ ringKrullDim R` and `ringKrullDim R < ⊤`,
   `ringKrullDim R < ringKrullDim (Filter.Germ (F : Filter X) R)`. -/
theorem main :
    (∀ {X : Type*} (F : Ultrafilter X)
        (_hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
        {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R],
        ringKrullDim R = 1 →
        IsDomain (Filter.Germ (F : Filter X) R) ∧
          IsLocalRing (Filter.Germ (F : Filter X) R) ∧
          (2 : WithBot ℕ∞) ≤ ringKrullDim (Filter.Germ (F : Filter X) R)) ∧
    (∀ {X : Type*} (F : Ultrafilter X)
        (_hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
        {R : Type*} [CommRing R],
        1 ≤ ringKrullDim R → ringKrullDim R < ⊤ →
        ringKrullDim R < ringKrullDim (Filter.Germ (F : Filter X) R)) := by
  sorry

end OMA.S_mo_140854
