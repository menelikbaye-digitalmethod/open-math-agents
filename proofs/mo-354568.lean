import OMAStatements.S_mo_354568
import Mathlib
open OMA.S_mo_354568
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_354568.main := by
  intro k ι κ _ _ U V
  ext z
  change (∀ p ∈ evalZero _, eval z p = 0) ↔ (∀ p ∈ evalZero _, eval z p = 0)
  have hsub : ∀ {α : Type} (S : Set (α → k)), S ⊆ algClosure S := fun S x hx p hp => hp x hx
  have h : evalZero (affineCone {z : ι ⊕ κ → k | (fun i => z (.inl i)) ∈ U ∧ (fun j => z (.inr j)) ∈ V}) =
      evalZero (segreProjection '' Set.image2 segre (algClosure (affineCone U)) (algClosure (affineCone V))) := by
    ext p
    constructor
    · intro hp w hw
      obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩ := hw
      let a (x : Option ι → k) (y : Option κ → k) : Option (ι ⊕ κ) → k := segreProjection (segre x y)
      have base : ∀ x ∈ affineCone U, ∀ y ∈ affineCone V, eval (a x y) p = 0 := by
        rintro _ ⟨t, ht, u, hu, rfl⟩ _ ⟨s, hs, v, hv, rfl⟩
        apply hp
        refine ⟨t*s, mul_ne_zero ht hs, Sum.elim u v, ⟨hu,hv⟩, ?_⟩
        funext i
        rcases i with _ | (i | j) <;> simp [a, segreProjection, segre, Pi.smul_apply, smul_eq_mul] <;> ring
      let q (x : Option ι → k) : MvPolynomial (Option κ) k :=
        eval₂ C (fun i => match i with
          | none => C (x none) * X (none : Option κ)
          | some (.inl j) => C (x (some j)) * X none
          | some (.inr j) => C (x none) * X (some j)) p
      let r (y : Option κ → k) : MvPolynomial (Option ι) k :=
        eval₂ C (fun i => match i with
          | none => X (none : Option ι) * C (y none)
          | some (.inl j) => X (some j) * C (y none)
          | some (.inr j) => X none * C (y (some j))) p
      have eq₁ (x y) : eval y (q x) = eval (a x y) p := by
        rw [eval_eval₂]
        congr 1
        · ext c
          simp
        · funext i
          rcases i with _ | (i | j) <;> simp [a, segreProjection, segre]
      have eq₂ (x y) : eval x (r y) = eval (a x y) p := by
        rw [eval_eval₂]
        congr 1
        · ext c
          simp
        · funext i
          rcases i with _ | (i | j) <;> simp [a, segreProjection, segre]
      change eval (a x y) p = 0
      rw [← eq₂]
      apply hx
      intro u hu
      rw [eq₂, ← eq₁]
      apply hy
      intro v hv
      rw [eq₁]
      exact base u hu v hv
    · intro hp w hw
      obtain ⟨t, ht, u, hu, rfl⟩ := hw
      apply hp
      refine ⟨_, ⟨_, hsub _ ⟨t, ht, _, hu.1, rfl⟩, _, hsub _ ⟨1, one_ne_zero, _, hu.2, rfl⟩, rfl⟩, ?_⟩
      funext i
      rcases i with _ | (i | j) <;> simp [segreProjection, segre, Pi.smul_apply, smul_eq_mul]
  rw [h]
