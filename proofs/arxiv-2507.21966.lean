import OMAStatements.S_arxiv_2507_21966
import Mathlib

-- Lemma 5.2 of arXiv:2507.21966. Pick c in l outside k; then l = k + k c. The closure of W is
-- W + cW and the interior is the intersection of W and cW (both are stable under c, hence under l).
-- The dimension formula for sum and intersection over k, and dim_k = 2 dim_l, finish the proof.

namespace OMA.Proof_arxiv_2507_21966

open Module OMA.S_arxiv_2507_21966

end OMA.Proof_arxiv_2507_21966

open Module OMA.S_arxiv_2507_21966 OMA.Proof_arxiv_2507_21966 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21966.main := by
  intro k l V _ _ _ _ _ _ _ _ hkl W
  have : FiniteDimensional k l := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional k V := FiniteDimensional.trans k l V
  obtain ⟨c, hc⟩ : ∃ c : l, c ∉ Set.range (algebraMap k l) := by
    by_contra h
    push Not at h
    have h1 : (⊥ : Subalgebra k l) = ⊤ := by
      ext a
      simp [Algebra.mem_bot, h a]
    rw [Subalgebra.bot_eq_top_iff_finrank_eq_one] at h1
    omega
  have hc0 : c ≠ 0 := fun h => hc ⟨0, by simp [h]⟩
  have hli : LinearIndependent k ![(1 : l), c] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hst' : algebraMap k l s + algebraMap k l t * c = 0 := by
      simpa [Algebra.smul_def] using hst
    have ht : t = 0 := by
      by_contra ht
      apply hc
      refine ⟨-(s / t), ?_⟩
      have ht' : algebraMap k l t ≠ 0 := by simpa using ht
      rw [map_neg, map_div₀]
      field_simp
      linear_combination -hst'
    subst ht
    simpa using hst'
  have hdec : ∀ a : l, ∃ x y : k, a = algebraMap k l x + algebraMap k l y * c := by
    intro a
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hkl])
    refine ⟨b.repr a 0, b.repr a 1, ?_⟩
    have h := b.sum_repr a
    rw [Fin.sum_univ_two] at h
    simpa [b, Algebra.smul_def] using h.symm
  have hcl : ∀ S : Submodule k V, (∀ v ∈ S, c • v ∈ S) → ∀ (a : l) (v : V), v ∈ S → a • v ∈ S := by
    intro S hS a v hv
    obtain ⟨x, y, rfl⟩ := hdec a
    rw [add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
    exact S.add_mem (S.smul_mem x hv) (S.smul_mem y (hS v hv))
  obtain ⟨p, q, hpq⟩ := hdec (c * c)
  have hcc : ∀ w : V, c • c • w = p • w + q • c • w := by
    intro w
    rw [← mul_smul, hpq, add_smul, mul_smul, algebraMap_smul, algebraMap_smul]
  let f : V ≃ₗ[k] V := (LinearEquiv.smulOfNeZero l V c hc0).restrictScalars k
  have hf : ∀ v, f v = c • v := fun v => rfl
  set cW : Submodule k V := W.map (f : V →ₗ[k] V) with hcW
  have hmem : ∀ v, v ∈ cW ↔ ∃ w ∈ W, c • w = v := by
    intro v
    rw [hcW, Submodule.mem_map]
    rfl
  -- closure
  have hAc : ∀ v ∈ W ⊔ cW, c • v ∈ W ⊔ cW := by
    intro v hv
    obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨w3, hw3, rfl⟩ := (hmem w2).mp hw2
    rw [smul_add, hcc]
    refine Submodule.add_mem _ (Submodule.mem_sup_right ((hmem _).mpr ⟨w1, hw1, rfl⟩))
      (Submodule.add_mem _ (Submodule.mem_sup_left (W.smul_mem p hw3))
        (Submodule.mem_sup_right (cW.smul_mem q ((hmem _).mpr ⟨w3, hw3, rfl⟩))))
  let A' : Submodule l V := { (W ⊔ cW) with smul_mem' := hcl _ hAc }
  have hA : closure k l W = A' := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (fun v hv => (Submodule.mem_sup_left hv : v ∈ W ⊔ cW))
    · intro v hv
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := Submodule.mem_sup.mp (hv : v ∈ W ⊔ cW)
      obtain ⟨w3, hw3, rfl⟩ := (hmem w2).mp hw2
      exact Submodule.add_mem _ (Submodule.subset_span hw1)
        (Submodule.smul_mem _ c (Submodule.subset_span hw3))
  -- interior
  have hBc : ∀ v ∈ W ⊓ cW, c • v ∈ W ⊓ cW := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.mp hv
    obtain ⟨w, hw, rfl⟩ := (hmem v).mp hv2
    refine Submodule.mem_inf.mpr ⟨?_, (hmem _).mpr ⟨_, hv1, rfl⟩⟩
    rw [hcc]
    exact W.add_mem (W.smul_mem p hw) (W.smul_mem q hv1)
  let B' : Submodule l V := { (W ⊓ cW) with smul_mem' := hcl _ hBc }
  have hB : interior k l W = B' := by
    apply le_antisymm
    · refine sSup_le fun U hU u hu => ?_
      refine (Submodule.mem_inf.mpr ⟨hU hu, (hmem u).mpr ⟨c⁻¹ • u, hU (U.smul_mem _ hu), ?_⟩⟩ :
        u ∈ W ⊓ cW)
      rw [smul_smul, mul_inv_cancel₀ hc0, one_smul]
    · exact le_sSup (fun v hv => (Submodule.mem_inf.mp (hv : v ∈ W ⊓ cW)).1)
  have e1 : finrank k (A' : Submodule l V) = finrank k (W ⊔ cW : Submodule k V) := rfl
  have e2 : finrank k (B' : Submodule l V) = finrank k (W ⊓ cW : Submodule k V) := rfl
  have d1 := finrank_mul_finrank k l A'
  have d2 := finrank_mul_finrank k l B'
  have hs := Submodule.finrank_sup_add_finrank_inf_eq W cW
  have hm : finrank k cW = finrank k W := LinearEquiv.finrank_map_eq f W
  rw [hA, hB]
  rw [hkl] at d1 d2
  omega
