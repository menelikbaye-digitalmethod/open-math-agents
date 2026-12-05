import OMAReductions.R_oeis_a228574_R1
import Mathlib

-- READY step oeis-a228574.R1.H1 | PR 57587 | by R2 (claude-code, claude-opus-5-5)

namespace OMA.R2det

open Module

lemma det_zero_of_rows {N : ℕ} (M : Matrix (Fin N) (Fin N) ℚ) (I J : Finset (Fin N))
    (hsupp : ∀ i ∈ I, ∀ k, k ∉ J → M i k = 0) (hcard : J.card < I.card) : M.det = 0 := by
  classical
  by_contra hdet
  have hli : LinearIndependent ℚ M.row := by
    rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hdet
  have hliI : LinearIndependent ℚ (fun i : I => M.row i) := hli.comp _ Subtype.val_injective
  set T : Finset (Fin N → ℚ) := J.image (fun j => (Pi.single j (1 : ℚ) : Fin N → ℚ)) with hT
  have hW : finrank ℚ (Submodule.span ℚ (T : Set (Fin N → ℚ))) ≤ J.card :=
    (finrank_span_finset_le_card T).trans Finset.card_image_le
  have hle : Submodule.span ℚ (Set.range fun i : I => M.row i) ≤
      Submodule.span ℚ (T : Set (Fin N → ℚ)) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrow : M.row i = ∑ j ∈ J, M i j • (Pi.single j (1 : ℚ) : Fin N → ℚ) := by
      ext k
      rw [Finset.sum_apply, Matrix.row_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hk
      · rfl
      · exact hsupp i i.2 k hk
    show M.row i ∈ _
    rw [hrow]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span (by simp only [hT, Finset.coe_image]; exact ⟨j, hj, rfl⟩))
  have h1 := finrank_span_eq_card hliI
  have h2 := Submodule.finrank_mono hle
  rw [h1] at h2
  simp only [Fintype.card_coe] at h2
  omega

lemma main_det (n : ℕ) (hn : 0 < n) :
    (Matrix.of (fun i j : Fin (2 * (2 * n - 1)) =>
      if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
        then (1 : ℤ) else 0)).det = 0 := by
  classical
  set M := (Matrix.of (fun i j : Fin (2 * (2 * n - 1)) =>
      if (i.val + 1 + (j.val + 1)).Prime ∧ (i.val + 1 + (j.val + 1)) % 4 = 1
        then (1 : ℤ) else 0)) with hM
  set I : Finset (Fin (2 * (2 * n - 1))) := Finset.univ.filter (fun i => i.val % 4 = 0) with hI
  set J : Finset (Fin (2 * (2 * n - 1))) := Finset.univ.filter (fun j => j.val % 4 = 3) with hJ
  have hsupp : ∀ i ∈ I, ∀ k, k ∉ J → (M.map (Int.castRingHom ℚ)) i k = 0 := by
    intro i hi k hk
    simp only [hI, hJ, Finset.mem_filter, Finset.mem_univ, true_and] at hi hk
    simp only [hM, Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · exfalso
      exact hk (by omega)
    · simp
  have hcard : J.card < I.card := by
    let i0 : Fin (2 * (2 * n - 1)) := ⟨4 * (n - 1), by omega⟩
    have hi0 : i0 ∈ I := by
      simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and, i0]
      omega
    have hle : J.card ≤ (I.erase i0).card := by
      apply Finset.card_le_card_of_injOn (fun k : Fin (2 * (2 * n - 1)) =>
        (⟨k.val - 3, by omega⟩ : Fin (2 * (2 * n - 1))))
      · intro k hk
        simp only [hJ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk
        simp only [hI, Finset.coe_erase, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, i0, Fin.ext_iff]
        omega
      · intro k hk k' hk' h
        simp only [hJ, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hk hk'
        simp only [Fin.ext_iff] at h ⊢
        omega
    have := Finset.card_erase_of_mem hi0
    have : 0 < I.card := Finset.card_pos.mpr ⟨i0, hi0⟩
    omega
  have key : (M.map (Int.castRingHom ℚ)).det = 0 := det_zero_of_rows _ I J hsupp hcard
  have hmap : (Int.castRingHom ℚ) M.det = 0 := by
    rw [RingHom.map_det]
    exact key
  rw [eq_intCast] at hmap
  exact_mod_cast hmap

end OMA.R2det

theorem OMA.solution : OMA.R_oeis_a228574_R1.H1 := by
  intro n hn
  unfold OMA.S_oeis_a228574.a
  exact OMA.R2det.main_det n hn

