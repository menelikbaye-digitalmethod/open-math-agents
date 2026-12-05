import OMAStatements.S_mo_386231
import Mathlib

open OMA.S_mo_386231

universe u

lemma OMA.rank_le {K : Type u} [Field K] (s : ℕ) (a b : Fin s → K) :
    (stacked 5 s a b).rank ≤ s + 12 := by
  classical
  let Φ : (Bool × Fin s → K) →ₗ[K] (Fin s → K) :=
    LinearMap.pi (fun j => b j • LinearMap.proj (false, j) + a j • LinearMap.proj (true, j))
  let L : (Bool × Fin s → K) →ₗ[K] ((Fin s → K) × (Boundary 5 → K)) :=
    Φ.prod (boundary 5 s a b).mulVecLin
  have hker : LinearMap.ker L ≤ LinearMap.ker (stacked 5 s a b).mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hv' : (Φ v, (boundary 5 s a b).mulVecLin v) = 0 := hv
    rw [Prod.mk_eq_zero] at hv'
    obtain ⟨h1, h2⟩ := hv'
    have h1' : ∀ j, b j * v (false, j) + a j * v (true, j) = 0 := by
      intro j
      have := congrFun h1 j
      simpa [Φ] using this
    rw [Matrix.mulVecLin_apply] at h2 ⊢
    unfold stacked
    rw [Matrix.fromRows_mulVec, h2]
    funext r
    rcases r with r | ⟨d, i⟩
    · rfl
    · simp only [Sum.elim_inr, Pi.zero_apply, Matrix.mulVec, dotProduct]
      rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro j _
      have e1 : interior 5 s a b ⟨d, i⟩ (true, j) = a j ^ (d.val - i.val) * b j ^ i.val := rfl
      have e2 : interior 5 s a b ⟨d, i⟩ (false, j)
          = a j ^ (d.val - (i.val + 1)) * b j ^ (i.val + 1) := rfl
      have hi : d.val - i.val = (d.val - (i.val + 1)) + 1 := by
        have := i.isLt
        omega
      rw [e1, e2, hi, pow_succ, pow_succ]
      linear_combination (a j ^ (d.val - (i.val + 1)) * b j ^ i.val) * h1' j
  have hM := LinearMap.finrank_range_add_finrank_ker (stacked 5 s a b).mulVecLin
  have hL := LinearMap.finrank_range_add_finrank_ker L
  have hmono := Submodule.finrank_mono hker
  have hrange : Module.finrank K (LinearMap.range L)
      ≤ Module.finrank K ((Fin s → K) × (Boundary 5 → K)) := Submodule.finrank_le _
  have hcod : Module.finrank K ((Fin s → K) × (Boundary 5 → K)) = s + 12 := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    simp
  show Module.finrank K (LinearMap.range (stacked 5 s a b).mulVecLin) ≤ s + 12
  omega

theorem OMA.solution : type_of% @OMA.S_mo_386231.main := by
  intro K _
  constructor
  · intro a b
    have := OMA.rank_le 13 a b
    omega
  · intro a b
    have := OMA.rank_le 14 a b
    omega
