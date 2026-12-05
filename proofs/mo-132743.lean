/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import OMAStatements.S_mo_132743

namespace OMA.P_mo_132743

open Classical
open OMA.S_mo_132743

private def nonzeroSet {F : Type*} [Zero F] [DecidableEq F] (N : ℕ) (w : Fin N → F) :
    Finset (Fin N) :=
  Finset.univ.filter (fun k : Fin N => w k ≠ 0)

private lemma mem_sparseVectors_iff {F : Type*} [Fintype F] [Zero F] [DecidableEq F]
    {N m : ℕ} {w : Fin N → F} :
    w ∈ sparseVectors F N m ↔ (nonzeroSet N w).card = m := by
  simp [sparseVectors, supportCard, nonzeroSet]

private lemma card_ne_zero {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (p := fun x => x ≠ a)
  have hsing : (Finset.univ.filter (fun x : α => ¬ x ≠ a)) = {a} := by
    ext x
    simp
  rw [hsing, Finset.card_singleton, Finset.card_univ] at hpart
  omega

private lemma card_sparseVectors
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (N m : ℕ) :
    (sparseVectors F N m).card = Nat.choose N m * (Fintype.card F - 1) ^ m := by
  let S := sparseVectors F N m
  let P := (Finset.univ : Finset (Fin N)).powersetCard m
  have hmaps : ∀ w ∈ S, nonzeroSet N w ∈ P := by
    intro w hw
    rw [mem_sparseVectors_iff] at hw
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := nonzeroSet N) (s := S) (t := P) hmaps
  have hfiber : ∀ A ∈ P,
      (S.filter (fun w => nonzeroSet N w = A)).card = (Fintype.card F - 1) ^ m := by
    intro A hA
    obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hA
    let e : ↥(S.filter (fun w => nonzeroSet N w = A)) ≃ (↥A → {x : F // x ≠ 0}) :=
      { toFun := fun ⟨w, hw⟩ ⟨k, hk⟩ =>
          ⟨w k, by
            have hmem : nonzeroSet N w = A := (Finset.mem_filter.mp hw).2
            rw [← hmem] at hk
            exact (Finset.mem_filter.mp hk).2⟩
        invFun := fun g =>
          ⟨fun k => if hk : k ∈ A then (g ⟨k, hk⟩).1 else 0, by
            have hsupp : nonzeroSet N (fun k => if hk : k ∈ A then (g ⟨k, hk⟩).1 else 0) = A := by
              ext k
              simp only [nonzeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hk : k ∈ A
              · simp [hk, (g ⟨k, hk⟩).2]
              · simp [hk]
            rw [Finset.mem_filter, mem_sparseVectors_iff, hsupp]
            exact ⟨hAcard, rfl⟩⟩
        left_inv := fun ⟨w, hw⟩ => by
          apply Subtype.ext
          funext k
          have hmem : nonzeroSet N w = A := (Finset.mem_filter.mp hw).2
          by_cases hk : k ∈ A
          · simp [hk]
          · have hnot : k ∉ nonzeroSet N w := by simpa [hmem] using hk
            simp only [nonzeroSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
            simp [hk, hnot]
        right_inv := fun g => by
          funext ⟨k, hk⟩
          simp [hk] }
    rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, hAcard,
      card_ne_zero (0 : F)]
  rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma linearIndependent_snoc_iff
    {F : Type*} [Field F] {N i : ℕ}
    (v : Fin i → (Fin N → F)) (hv : LinearIndependent F v) (w : Fin N → F) :
    LinearIndependent F (Fin.snoc v w) ↔ w ∉ Submodule.span F (Set.range v) := by
  constructor
  · intro hsnoc hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, hc⟩ := hw
    let d : Fin (i + 1) → F := Fin.snoc c (-1)
    have hlin := Fintype.linearIndependent_iff.mp hsnoc d
    have hzero : ∑ k : Fin (i + 1), d k • (Fin.snoc v w : Fin (i + 1) → (Fin N → F)) k = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hcast :
          ∑ j : Fin i, d j.castSucc • (Fin.snoc v w : Fin (i + 1) → (Fin N → F)) j.castSucc =
            ∑ j : Fin i, c j • v j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp [d]
      rw [hcast, hc]
      simp [d]
    have hd_last : d (Fin.last i) = 0 := hlin hzero (Fin.last i)
    simp only [d, Fin.snoc_last] at hd_last
    exact neg_ne_zero.mpr one_ne_zero hd_last
  · intro hw
    rw [Fintype.linearIndependent_iff]
    intro d hd
    rw [Fin.sum_univ_castSucc] at hd
    have hlast : d (Fin.last i) = 0 := by
      by_contra hne
      apply hw
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun j => -((d (Fin.last i))⁻¹ * d j.castSucc), ?_⟩
      have hsol :
          w = -(d (Fin.last i))⁻¹ •
            ∑ j : Fin i, d j.castSucc • (Fin.snoc v w : Fin (i + 1) → (Fin N → F)) j.castSucc := by
        have hd' :
            (∑ j : Fin i, d j.castSucc • (Fin.snoc v w : Fin (i + 1) → (Fin N → F)) j.castSucc) +
              d (Fin.last i) • w = 0 := by
          simpa using hd
        have h1 :
            d (Fin.last i) • w =
              -∑ j : Fin i, d j.castSucc • (Fin.snoc v w : Fin (i + 1) → (Fin N → F)) j.castSucc :=
          eq_neg_of_add_eq_zero_right hd'
        calc
          w = (d (Fin.last i))⁻¹ • (d (Fin.last i) • w) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = -(d (Fin.last i))⁻¹ •
                ∑ j : Fin i, d j.castSucc • (Fin.snoc v w : Fin (i + 1) → (Fin N → F)) j.castSucc := by
            rw [h1, smul_neg, neg_smul]
      rw [hsol, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [smul_smul, neg_mul]
    rw [hlast, zero_smul, add_zero] at hd
    have hcast : ∑ j : Fin i, d j.castSucc • v j = 0 := by
      simpa using hd
    have hdj : ∀ j : Fin i, d j.castSucc = 0 := Fintype.linearIndependent_iff.mp hv _ hcast
    intro k
    refine Fin.lastCases hlast hdj k

private lemma collision_lower_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N i m : ℕ} (v : Fin i → (Fin N → F))
    (hv_indep : LinearIndependent F v)
    (hv_sparse : ∀ j : Fin i, v j ∈ sparseVectors F N m) :
    i * (Fintype.card F - 1) ≤
      ((sparseVectors F N m).filter (fun w => w ∈ Submodule.span F (Set.range v))).card := by
  let T := (sparseVectors F N m).filter (fun w => w ∈ Submodule.span F (Set.range v))
  let g : Fin i × {c : F // c ≠ 0} → ↥T := fun ⟨j, c⟩ =>
    ⟨c.1 • v j, by
      rw [Finset.mem_filter]
      refine ⟨?_, Submodule.smul_mem _ c.1 (Submodule.subset_span ⟨j, rfl⟩)⟩
      have hsupp : nonzeroSet N (c.1 • v j) = nonzeroSet N (v j) := by
        ext k
        simp only [nonzeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Pi.smul_apply,
          smul_eq_mul, ne_eq, mul_eq_zero, not_or]
        exact ⟨fun h => h.2, fun h => ⟨c.2, h⟩⟩
      rw [mem_sparseVectors_iff, hsupp]
      exact mem_sparseVectors_iff.mp (hv_sparse j)⟩
  have hginj : Function.Injective g := by
    intro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ hge
    have heq : c₁.1 • v j₁ = c₂.1 • v j₂ := congrArg Subtype.val hge
    let d : Fin i → F := fun r => (if r = j₁ then c₁.1 else 0) - (if r = j₂ then c₂.1 else 0)
    have hd0 : ∑ r : Fin i, d r • v r = 0 := by
      simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_eq_zero]
      exact heq
    have hd := Fintype.linearIndependent_iff.mp hv_indep d hd0
    have hj : j₁ = j₂ := by
      by_contra hne
      have h1 := hd j₁
      simp only [d, ↓reduceIte, if_neg hne, sub_zero] at h1
      exact c₁.2 h1
    subst hj
    have h1 := hd j₁
    simp only [d, ↓reduceIte, sub_eq_zero] at h1
    exact Prod.ext rfl (Subtype.ext h1)
  have hcard := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_prod, Fintype.card_fin, card_ne_zero (0 : F), Fintype.card_coe] at hcard
  exact hcard

private lemma collision_upper_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {N i m : ℕ} (hm_pos : 1 ≤ m) (v : Fin i → (Fin N → F))
    (hv_indep : LinearIndependent F v) :
    ((sparseVectors F N m).filter (fun w => w ∈ Submodule.span F (Set.range v))).card ≤
      Fintype.card F ^ i - 1 := by
  let W := Submodule.span F (Set.range v)
  let T := (sparseVectors F N m).filter (fun w => w ∈ W)
  let g : ↥T → {x : ↥W // x ≠ 0} := fun ⟨w, hw⟩ =>
    ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, by
      intro h0
      have hw0 : w = 0 := congrArg Subtype.val h0
      have hsp := mem_sparseVectors_iff.mp (Finset.mem_filter.mp hw).1
      have h0card : (nonzeroSet N (0 : Fin N → F)).card = 0 := by
        simp [nonzeroSet]
      rw [hw0, h0card] at hsp
      omega⟩
  have hginj : Function.Injective g := by
    intro ⟨w₁, _⟩ ⟨w₂, _⟩ hge
    exact Subtype.ext (congrArg (fun x => (x.1 : Fin N → F)) hge)
  have hcard := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_coe, card_ne_zero (0 : ↥W), Module.card_eq_pow_finrank (K := F) (V := ↥W),
    finrank_span_eq_card hv_indep, Fintype.card_fin] at hcard
  exact hcard

end OMA.P_mo_132743

section

open Classical
open OMA.S_mo_132743 OMA.P_mo_132743

theorem OMA.solution : type_of% @OMA.S_mo_132743.main := by
  intro F _ _ _ N i m hm_pos hm_le _hi v hv_indep hv_sparse
  dsimp only
  set q := Fintype.card F
  set S := sparseVectors F N m
  set W := Submodule.span F (Set.range v)
  have hS : S.card = Nat.choose N m * (q - 1) ^ m := card_sparseVectors N m
  have hq : 1 < q := Fintype.one_lt_card
  have hSpos : 0 < S.card := by
    rw [hS]
    exact Nat.mul_pos (Nat.choose_pos hm_le) (pow_pos (Nat.sub_pos_of_lt hq) m)
  have hindep_iff : ∀ w : Fin N → F, LinearIndependent F (Fin.snoc v w) ↔ w ∉ W :=
    linearIndependent_snoc_iff v hv_indep
  have hfilter_eq :
      S.filter (fun w => LinearIndependent F (Fin.snoc v w)) = S.filter (fun w => w ∉ W) := by
    ext w
    simp [hindep_iff]
  have hcount :
      (S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card =
        S.card - (S.filter (fun w => w ∈ W)).card := by
    rw [hfilter_eq]
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun w => w ∈ W)
    omega
  have hle_S : (S.filter (fun w => w ∈ W)).card ≤ S.card := Finset.card_filter_le _ _
  have hSposR : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSpos
  have hprob :
      ((S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card : ℝ) / (S.card : ℝ) =
        1 - ((S.filter (fun w => w ∈ W)).card : ℝ) /
          ((Nat.choose N m * (q - 1) ^ m : ℕ) : ℝ) := by
    rw [hcount, ← hS, Nat.cast_sub hle_S, sub_div, div_self hSposR.ne']
  have hlo : i * (q - 1) ≤ (S.filter (fun w => w ∈ W)).card :=
    collision_lower_bound v hv_indep hv_sparse
  have hhi : (S.filter (fun w => w ∈ W)).card ≤ q ^ i - 1 :=
    collision_upper_bound hm_pos v hv_indep
  have hprob_lo :
      1 - ((q ^ i - 1 : ℕ) : ℝ) / ((Nat.choose N m * (q - 1) ^ m : ℕ) : ℝ) ≤
        ((S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card : ℝ) / (S.card : ℝ) := by
    rw [hprob, ← hS]
    have hhiR : ((S.filter (fun w => w ∈ W)).card : ℝ) ≤ ((q ^ i - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hhi
    linarith [div_le_div_of_nonneg_right hhiR hSposR.le]
  have hprob_hi :
      ((S.filter (fun w => LinearIndependent F (Fin.snoc v w))).card : ℝ) / (S.card : ℝ) ≤
        1 - ((i * (q - 1) : ℕ) : ℝ) / ((Nat.choose N m * (q - 1) ^ m : ℕ) : ℝ) := by
    rw [hprob, ← hS]
    have hloR : ((i * (q - 1) : ℕ) : ℝ) ≤ ((S.filter (fun w => w ∈ W)).card : ℝ) :=
      Nat.cast_le.mpr hlo
    linarith [div_le_div_of_nonneg_right hloR hSposR.le]
  exact ⟨hS, hSpos, hindep_iff, hcount, hprob, hlo, hhi, hprob_lo, hprob_hi⟩

end
