import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1

-- Reduction Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1 of step Kaplansky.idempotent_conjecture.R1.H2.R1.H1
-- Credit: @FarzanAhmedHossain
-- Port of OpenAI openai/math (commit 3344da5, Apache-2.0), lean/OAI/RingTheory/BassTrace:
-- TorsionFree.lean (complex_idempotent, domain_idempotent), SparseBounds.lean (sparse_vanishing),
-- RegularRepresentation.lean (positivity), CoefficientDescent.lean (descend_idempotents).
-- Parent reductions: Kaplansky.idempotent_conjecture.R1 by @marcusbuffett, R1.H2.R1 by @arindale (git log on main).

/-!
# Kaplansky's idempotent conjecture in characteristic zero: the Bass trace route

Following OpenAI's formalisation (`OAI.TorsionFreeBass.torsion_free_corollary`, second conjunct),
the characteristic-zero case splits into the sparse-chain vanishing theorem `H1` (the heavy
geometric part), the step from it to the scalar Bass trace identity `H2`, Kaplansky positivity
`H3`, and descent from `ℂ` to any characteristic-zero field `H4`. `main` is the `1 - e` argument
plus descent: an idempotent equal to `1` has augmentation `1`, not `0`.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1

open MeasureTheory Finsupp exteriorPower
open scoped Classical

/-- Sparse-chain vanishing (the geometric core of the Bass trace argument, stated with Mathlib
terms only): on a connected graph `Γ` of degree at most `D ≥ 2` with an action of `H` by graph
automorphisms, for `n` beyond the volume threshold `(4 D³ + D + 3)²`, an `H`-invariant cocycle `ψ`
on the degree-`(n+1)` exterior chains of an invariant, pure, cocompact complex `K` with
`Γ`-connected top faces kills every chain whose boundary is a sum of relations `h • u - u`. The
compact space `X` with an invariant probability measure is auxiliary (OpenAI's
`OAI.BassTrace.Sparse.GraphGeometry.sparse_vanishing`, with its definitions unfolded). -/
def H1 : Prop :=
  ∀ (D n : ℕ), 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0

/-- Sparse-chain vanishing implies the scalar Bass trace identity: for a torsion-free group, the
identity coefficient of an idempotent of `ℂ[G]` equals its augmentation. -/
def H2 : Prop :=
  (∀ (D n : ℕ), 2 ≤ D → (4 * D ^ 3 + D + 3) ^ 2 ≤ n →
    ∀ (H Y X : Type) [Group H] [MulAction H Y] [Countable H] [Countable Y] [IsCancelSMul H Y]
      [TopologicalSpace X] [T2Space X] [CompactSpace X] [TotallyDisconnectedSpace X] [MulAction H X]
      [ContinuousConstSMul H X] [IsCancelSMul H X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X), IsProbabilityMeasure μ → (∀ h : H, MeasurePreserving (h • · : X → X) μ μ) →
    ∀ Γ : SimpleGraph Y, Γ.Connected → (∀ y, (Γ.neighborSet y).Finite ∧ (Γ.neighborSet y).ncard ≤ D) →
      (∀ (h : H) (u v : Y), Γ.Adj (h • u) (h • v) ↔ Γ.Adj u v) →
    ∀ K : PreAbstractSimplicialComplex Y, (∀ (h : H), ∀ s ∈ K.faces, s.image (h • ·) ∈ K.faces) →
      (∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = n + 1 ∧ (Γ.induce (σ : Set Y)).Connected) →
      (∃ F : Finset (Finset Y), ∀ s ∈ K.faces, ∃ h : H, ∃ τ ∈ F, τ ∈ K.faces ∧ s = τ.image (h • ·)) →
    ∀ ψ : ⋀[ℂ]^(n + 1) (Y →₀ ℂ) →ₗ[ℂ] ℂ,
      (∀ (h : H) c, ψ (exteriorPower.map (n + 1) (Finsupp.lmapDomain ℂ ℂ (h • · : Y → Y)) c) = ψ c) →
      (∀ w : Fin (n + 2) → Y, ∑ i : Fin (n + 2), (-1 : ℂ) ^ (i : ℕ) *
        ψ (ιMulti ℂ (n + 1) fun j => single (w (i.succAbove j)) (1 : ℂ)) = 0) →
    ∀ (c : (Fin (n + 1) → Y) →₀ ℂ) (r : H × (Fin n → Y) →₀ ℂ),
      (∀ v ∈ c.support, Finset.univ.image v ∈ K.faces) →
      (∀ p ∈ r.support, Finset.univ.image p.2 ∈ insert ∅ K.faces) →
      (c.sum fun v a => a • ∑ i : Fin (n + 1), (-1 : ℂ) ^ (i : ℕ) •
        ιMulti ℂ n fun j => single (v (i.succAbove j)) (1 : ℂ)) =
      (r.sum fun p a => a • (ιMulti ℂ n (fun j => single (p.1 • p.2 j) (1 : ℂ)) -
        ιMulti ℂ n fun j => single (p.2 j) (1 : ℂ))) →
      ψ (c.sum fun v a => a • ιMulti ℂ (n + 1) fun j => single (v j) (1 : ℂ)) = 0) →
  ∀ (G : Type) [Group G], Monoid.IsTorsionFree G → ∀ e : MonoidAlgebra ℂ G, IsIdempotentElem e →
    e.coeff 1 = (MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ) : MonoidAlgebra ℂ G →+* ℂ) e

/-- Kaplansky positivity over `ℂ`: an idempotent whose identity coefficient vanishes is zero. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] (e : MonoidAlgebra ℂ G), IsIdempotentElem e → e.coeff 1 = 0 → e = 0

/-- Coefficient descent: if `ℂ[G]` has only trivial idempotents, so does `K[G]` for every
characteristic-zero field `K` (the coefficients generate a countable domain, which embeds in `ℂ`). -/
def H4 : Prop :=
  ∀ (G : Type) [Group G], (∀ e : MonoidAlgebra ℂ G, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∀ (K : Type) [Field K] [CharZero K] (a : MonoidAlgebra K G), IsIdempotentElem a →
      a = 0 ∨ a = 1

/-- Trivial idempotents in `ℂ[G]` for torsion-free `G`, from the trace identity and positivity
(the `1 - e` trick of OpenAI's `complex_idempotent`). -/
theorem complex_idem
    (ht : ∀ (G : Type) [Group G], Monoid.IsTorsionFree G → ∀ e : MonoidAlgebra ℂ G,
      IsIdempotentElem e →
        e.coeff 1 = (MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ) : MonoidAlgebra ℂ G →+* ℂ) e)
    (hp : ∀ (G : Type) [Group G] (e : MonoidAlgebra ℂ G), IsIdempotentElem e → e.coeff 1 = 0 →
      e = 0)
    (G : Type) [Group G] (hG : Monoid.IsTorsionFree G) (e : MonoidAlgebra ℂ G)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let φ : MonoidAlgebra ℂ G →+* ℂ :=
    (MonoidAlgebra.lift ℂ ℂ G (1 : G →* ℂ) : MonoidAlgebra ℂ G →+* ℂ)
  have hφ : IsIdempotentElem (φ e) := he.map φ
  have hz : φ e * (φ e - 1) = 0 := by rw [mul_sub, mul_one, hφ.eq, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl (hp G e he ((ht G hG e he).trans h0))
  · have hb : IsIdempotentElem (1 - e) := he.one_sub
    have hb0 : (1 - e).coeff 1 = 0 := by
      rw [ht G hG (1 - e) hb]
      change φ (1 - e) = 0
      rw [map_sub, map_one, sub_eq_zero.mp h1, sub_self]
    exact Or.inr (sub_eq_zero.mp (hp G (1 - e) hb hb0)).symm

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold H4 at h4
  intro K _ hK G _ hG _ a ha h0
  haveI := hK
  rcases h4 G (complex_idem (h2 h1) h3 G hG) K a ha with h | h
  · exact h
  · exfalso
    rw [h, map_one] at h0
    exact one_ne_zero h0

end OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1_H1_R1
