import Mathlib

/-!
# Lemma in Scholze-Weinstein

Source: https://mathoverflow.net/questions/227358

The question asks why Lemma 5.2.7 in Scholze and Weinstein's *Moduli of p-divisible groups*
holds: if `K` is a spherically complete nonarchimedean field and
`Λ₀ ⊇ Λ₁ ⊇ ⋯ ⊇ Λₙ ⊇ ⋯` is a descending sequence of principal ideals of `𝒪_K` with
`⋂ₙ Λₙ ≠ 0`, then `R¹ limₙ Λₙ = 0`.

This file formalizes this theorem for any field `K` with a valuation `v : Valuation K Γ₀`
that is spherically complete: the Milnor first derived inverse limit `R¹ limₙ Λₙ` (the
quotient of `∏ₙ Λₙ` by the image of the coboundary map `(xₙ) ↦ (xₙ - xₙ₊₁)`) vanishes.
-/

namespace OMA.S_mo_227358

/-- A valued field `(K, v)` is spherically complete if every nested sequence of closed balls
`{y : K | v (y - cₙ) ≤ rₙ}` has nonempty intersection. -/
def SphericallyComplete {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) : Prop :=
  ∀ (c : ℕ → K) (r : ℕ → Γ₀),
    (∀ n, {y : K | v (y - c (n + 1)) ≤ r (n + 1)} ⊆ {y : K | v (y - c n) ≤ r n}) →
    (Set.iInter fun n => {y : K | v (y - c n) ≤ r n}).Nonempty

/-- The Milnor coboundary map `δ : (∏ₙ Λₙ) →+ (∏ₙ Λₙ)` given by `(δ x)ₙ = xₙ - xₙ₊₁`
for a descending sequence of ideals `Λ₀ ≥ Λ₁ ≥ ⋯` in a ring `R`. -/
def invLimDelta {R : Type*} [Ring R] (L : ℕ → Ideal R) (hdesc : ∀ n, L (n + 1) ≤ L n) :
    (∀ n, L n) →+ (∀ n, L n) where
  toFun x n := x n - ⟨(x (n + 1) : R), hdesc n (x (n + 1)).2⟩
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp [sub_add_sub_comm]

/-- For every spherically complete valued field `(K, v)` and every descending sequence of
principal ideals `Λₙ = (aₙ)` of `v.integer` with nonzero intersection, `R¹ limₙ Λₙ = 0`
(i.e. the quotient of `∏ₙ Λₙ` by the image of `invLimDelta` is subsingleton). -/
theorem main :
    ∀ {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀),
      SphericallyComplete v →
      ∀ (a : ℕ → v.integer) (hdesc : ∀ n, Ideal.span {a (n + 1)} ≤ Ideal.span {a n}),
        (∃ z : v.integer, z ≠ 0 ∧ ∀ n, z ∈ Ideal.span {a n}) →
        Subsingleton
          ((∀ n, Ideal.span {a n}) ⧸
            AddMonoidHom.range (invLimDelta (fun n => Ideal.span {a n}) hdesc)) := by
  sorry

end OMA.S_mo_227358
