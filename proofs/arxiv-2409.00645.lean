import OMAStatements.S_arxiv_2409_00645
import Mathlib

/-!
(⇐) `n ∘ R(g) = R(α g) ∘ n`, so `n` normalizes `R(G)`, and the arc condition transforms by
`y x⁻¹ ↦ h_j α(y x⁻¹) h_i⁻¹`. (⇒) For `m = 0` everything is vacuous. Otherwise `R` is injective,
conjugation by `n` maps `R(G)` onto itself and defines an automorphism `α` with
`n R(g) n⁻¹ = R(α g)`; with `(σ i, h i) = n (i, 1)` this gives `n (i, x) = (σ i, h i α(x))`, `σ` is
injective because `n` is, and the arc condition at `(i, 1) → (j, y)` gives the equation for `S`.
-/

open OMA.S_arxiv_2409_00645

namespace PF6_240900645

theorem Rf_apply {G : Type*} [Group G] (m : ℕ) (g : G) (i : Fin m) (x : G) :
    R m g (i, x) = (i, x * g) := rfl

theorem Rf_mul {G : Type*} [Group G] (m : ℕ) (g k : G) : R m (g * k) = R m k * R m g := by
  ext ⟨i, x⟩ <;> simp [Rf_apply, mul_assoc]

theorem Rf_inj {G : Type*} [Group G] (m : ℕ) (hm : 0 < m) : Function.Injective (R (G := G) m) := by
  intro g k h
  have := congrArg (fun p : Equiv.Perm (Fin m × G) => (p (⟨0, hm⟩, 1)).2) h
  simpa [Rf_apply] using this

end PF6_240900645

open PF6_240900645 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645.main := by
  intro G _ _ m S _ n
  constructor
  · rintro ⟨hA, hN⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨MulEquiv.refl G, 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    -- the automorphism
    have hex : ∀ g : G, ∃ g' : G, n * R m g * n⁻¹ = R m g' := fun g => by
      obtain ⟨g', hg'⟩ := (hN (R m g)).1 ⟨g, rfl⟩
      exact ⟨g', hg'.symm⟩
    choose φ hφ using hex
    have hφmul : ∀ g k, φ (g * k) = φ g * φ k := by
      intro g k
      apply Rf_inj m hm
      rw [Rf_mul, ← hφ, ← hφ, ← hφ, Rf_mul]
      group
    have hφinj : Function.Injective φ := by
      intro g k h
      apply Rf_inj m hm
      have e1 := hφ g; have e2 := hφ k
      rw [h, ← e2] at e1
      simpa using e1
    have hφsurj : Function.Surjective φ := by
      intro g'
      obtain ⟨g, hg⟩ := (hN (n⁻¹ * R m g' * n)).2 ⟨g', by group⟩
      refine ⟨g, Rf_inj m hm ?_⟩
      rw [← hφ, hg]; group
    let α : G ≃* G := MulEquiv.ofBijective (MonoidHom.mk' φ hφmul) ⟨hφinj, hφsurj⟩
    have hα : ∀ g, α g = φ g := fun _ => rfl
    -- the form of n
    have hn : ∀ i x, n (i, x) = ((n (i, 1)).1, (n (i, 1)).2 * α x) := by
      intro i x
      have e : (n * R m x * n⁻¹) (n (i, 1)) = R m (φ x) (n (i, 1)) := by rw [hφ x]
      have e2 : n⁻¹ (n (i, 1)) = (i, 1) := by simp
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e2, Rf_apply, one_mul] at e
      rw [hα, e]
      rfl
    have hσinj : Function.Injective (fun i => (n (i, 1)).1) := by
      intro i j hij
      simp only at hij
      have : n (j, α.symm ((n (j, 1)).2⁻¹ * (n (i, 1)).2)) = n (i, 1) := by
        rw [hn j]
        exact Prod.ext hij.symm (by simp)
      have := n.injective this
      exact (Prod.ext_iff.1 this).1.symm
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hσinj)
    have hσ : ∀ i, σ i = (n (i, 1)).1 := fun _ => rfl
    refine ⟨α, σ, fun i => (n (i, 1)).2, fun i x => by rw [hn i x, hσ], fun i j => ?_⟩
    have arc : ∀ y, y ∈ S i j ↔ (n (j, 1)).2 * α y * ((n (i, 1)).2)⁻¹ ∈ S (σ i) (σ j) := by
      intro y
      have := hA (i, 1) (j, y)
      simp only [Arc, inv_one, mul_one] at this
      rw [this, hn i 1, hn j y, map_one, mul_one, hσ, hσ]
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro ht
      refine ⟨α.symm ((n (j, 1)).2⁻¹ * t * (n (i, 1)).2), ?_, ?_⟩
      · rw [arc]; simpa [mul_assoc] using ht
      · simp [mul_assoc]
    · rintro ⟨s, hs, rfl⟩
      exact (arc s).1 hs
  · rintro ⟨α, σ, h, hn, hS⟩
    constructor
    · intro u v
      obtain ⟨i, x⟩ := u
      obtain ⟨j, y⟩ := v
      simp only [Arc, hn, hS, Set.mem_ofPred_eq]
      constructor
      · intro hy
        exact ⟨y * x⁻¹, hy, by simp [map_mul, map_inv, mul_assoc]⟩
      · rintro ⟨s, hs, hs'⟩
        have : α (y * x⁻¹) = α s := by
          have e : h j * α (y * x⁻¹) * (h i)⁻¹ = h j * α s * (h i)⁻¹ := by
            rw [← hs']; simp [map_mul, map_inv, mul_assoc]
          simpa using e
        rw [α.injective this]; exact hs
    · have key : ∀ g, n * R m g = R m (α g) * n := by
        intro g
        ext ⟨i, x⟩ <;> simp [Equiv.Perm.mul_apply, Rf_apply, hn, mul_assoc]
      intro p
      constructor
      · rintro ⟨g, rfl⟩
        exact ⟨α g, by rw [key]; group⟩
      · rintro ⟨g, hg⟩
        refine ⟨α.symm g, ?_⟩
        have e := key (α.symm g)
        rw [MulEquiv.apply_symm_apply, hg, inv_mul_cancel_right] at e
        exact mul_left_cancel e
