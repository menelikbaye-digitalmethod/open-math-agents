import OMAStatements.S_mo_286388
import Mathlib

open OMA.S_mo_286388

theorem OMA.solution : type_of% @OMA.S_mo_286388.main := by
  intro n hn
  let K : Set (Mat n) := {A | A.PosSemidef ∨ ∃ t : ℝ, 0 ≤ t ∧ A = -(t • 1)}
  have zsing {A : Mat n} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) (hs : (A + t • 1).det = 0) : t = 0 := by
    by_contra ht0
    exact (Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul (ht.lt_of_ne' ht0))).det_pos.ne' hs
  refine ⟨K, ?_, Or.inl .zero, ?_, ?_, ?_⟩
  · rintro A (hA | ⟨t, _, rfl⟩)
    · exact Matrix.isHermitian_iff_isSymm.1 hA.isHermitian
    · exact (Matrix.isSymm_one.smul t).neg
  · rintro A (hA | ⟨s, hs, rfl⟩) t ht
    · exact Or.inl (hA.smul ht)
    · exact Or.inr ⟨t * s, mul_nonneg ht hs, by rw [smul_neg, smul_smul]⟩
  · intro hc
    let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
    have hne : i₁ ≠ i₀ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
    let P : Mat n := Matrix.diagonal fun i => if i = i₀ then 0 else 2
    have hM := hc (Or.inl (Matrix.PosSemidef.diagonal fun i => by dsimp; split <;> norm_num) : P ∈ K)
      (Or.inr ⟨1, zero_le_one, by simp⟩ : (-1 : Mat n) ∈ K) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    rcases hM with hp | ⟨t, ht, hEq⟩
    · have h0 := hp.diag_nonneg (i := i₀)
      norm_num [P] at h0
    · have h1 := congrFun (congrFun hEq i₁) i₁
      simp [P, hne] at h1; linarith
  · intro A hA B hB hd
    rw [openSegment_subset_iff]; intro a b ha hb _
    rcases hA with hA | ⟨s, hs, rfl⟩ <;> rcases hB with hB | ⟨t, ht, rfl⟩
    · exact Or.inl ((hA.smul ha.le).add (hB.smul hb.le))
    · have ht0 := zsing hA ht (by rw [show A + t • 1 = -(-(t • 1) - A) by abel, Matrix.det_neg, hd, mul_zero])
      exact Or.inl (by simpa [ht0] using hA.smul ha.le)
    · have hs0 := zsing hB hs (by simpa [sub_neg_eq_add] using hd)
      exact Or.inl (by simpa [hs0] using hB.smul hb.le)
    · exact Or.inr ⟨a * s + b * t, by positivity, by simp [add_smul, smul_smul]; abel⟩
