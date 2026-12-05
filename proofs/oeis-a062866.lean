import OMAStatements.S_oeis_a062866
import Mathlib
open Finset Polynomial

namespace OMA.S_oeis_a062866.Proof

private def exc {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => i < σ i)).card

private def drop {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => σ i < i)).card

private def fix {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => σ i = i)).card

private lemma barycenter_eq_exc_sub_drop {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    barycenter σ = (exc σ : ℤ) - (drop σ : ℤ) := by
  unfold barycenter exc drop
  have hsplit : ∀ i : Fin n,
      (if i < σ i then (1 : ℤ) else if σ i < i then -1 else 0) =
      (if i < σ i then (1 : ℤ) else 0) - (if σ i < i then (1 : ℤ) else 0) := by
    intro i
    by_cases h1 : i < σ i
    · have h2 : ¬ (σ i < i) := not_lt_of_gt h1
      simp [h1, h2]
    · by_cases h2 : σ i < i
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hsplit, sum_sub_distrib, sum_boole]

private lemma barycenter_bounds {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    -(n : ℤ) ≤ barycenter σ ∧ barycenter σ ≤ n := by
  rw [barycenter_eq_exc_sub_drop]
  have h1 : exc σ ≤ n := (card_le_univ _).trans (by simp)
  have h2 : drop σ ≤ n := (card_le_univ _).trans (by simp)
  omega

private lemma sum_T_eq_sum_perm (n : ℕ) (t : ℚ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (T n k : ℚ) * t ^ k =
      ∑ σ : Equiv.Perm (Fin n), t ^ (barycenter σ) := by
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin n))),
      barycenter σ ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
    intro σ _
    exact mem_Icc.mpr (barycenter_bounds σ)
  symm
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro k _
  have hconst : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => barycenter σ = k),
      t ^ (barycenter σ) =
    ∑ _σ ∈ univ.filter (fun σ : Equiv.Perm (Fin n) => barycenter σ = k), t ^ k := by
    apply sum_congr rfl
    intro σ hσ
    rw [(mem_filter.mp hσ).2]
  rw [hconst, sum_const, nsmul_eq_mul]
  rfl

-- Extending a permutation of Fin n to Fin (n + 1) fixing Fin.last n
private def extendPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x := if h : x.val < n then (σ ⟨x.val, h⟩).castSucc else Fin.last n
  invFun x := if h : x.val < n then (σ.symm ⟨x.val, h⟩).castSucc else Fin.last n
  left_inv x := by
    dsimp only
    by_cases h : x.val < n
    · rw [dif_pos h]
      have h' : ((σ ⟨x.val, h⟩).castSucc).val < n := (σ ⟨x.val, h⟩).isLt
      rw [dif_pos h']
      ext; simp
    · rw [dif_neg h, dif_neg (by simp)]
      ext; dsimp only [Fin.last]; have := x.isLt; omega
  right_inv x := by
    dsimp only
    by_cases h : x.val < n
    · rw [dif_pos h]
      have h' : ((σ.symm ⟨x.val, h⟩).castSucc).val < n := (σ.symm ⟨x.val, h⟩).isLt
      rw [dif_pos h']
      ext; simp
    · rw [dif_neg h, dif_neg (by simp)]
      ext; dsimp only [Fin.last]; have := x.isLt; omega

private lemma extendPerm_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    extendPerm σ i.castSucc = (σ i).castSucc := by
  change (if h : i.castSucc.val < n then (σ ⟨i.castSucc.val, h⟩).castSucc else Fin.last n) = _
  rw [dif_pos (show i.castSucc.val < n from i.isLt)]
  rfl

private lemma extendPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    extendPerm σ (Fin.last n) = Fin.last n := by
  change (if h : (Fin.last n).val < n then _ else Fin.last n) = _
  rw [dif_neg (by simp)]

private def restrictPerm {n : ℕ} (τ : Equiv.Perm (Fin (n + 1))) (hfix : τ (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(τ i.castSucc).val, by
    have hlt := (τ i.castSucc).isLt
    have hne : τ i.castSucc ≠ Fin.last n := by
      intro h; rw [← hfix] at h
      have := τ.injective h
      have : i.castSucc.val = (Fin.last n).val := congrArg Fin.val this
      simp at this; omega
    have : (τ i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩
  invFun i := ⟨(τ.symm i.castSucc).val, by
    have hlt := (τ.symm i.castSucc).isLt
    have hfix' : τ.symm (Fin.last n) = Fin.last n := by
      have := congrArg τ.symm hfix
      simpa using this.symm
    have hne : τ.symm i.castSucc ≠ Fin.last n := by
      intro h; rw [← hfix'] at h
      have := τ.symm.injective h
      have : i.castSucc.val = (Fin.last n).val := congrArg Fin.val this
      simp at this; omega
    have : (τ.symm i.castSucc).val ≠ n := fun hv => hne (Fin.ext hv)
    omega⟩
  left_inv i := by ext; dsimp only; exact congrArg Fin.val (τ.symm_apply_apply i.castSucc)
  right_inv i := by ext; dsimp only; exact congrArg Fin.val (τ.apply_symm_apply i.castSucc)

private def permDecompEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin (n + 1) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := extendPerm p.1 * Equiv.swap p.2 (Fin.last n)
  invFun τ :=
    let i := τ.symm (Fin.last n)
    have hfix : (τ * Equiv.swap i (Fin.last n)) (Fin.last n) = Fin.last n := by
      simp [Equiv.Perm.mul_apply, i]
    (restrictPerm (τ * Equiv.swap i (Fin.last n)) hfix, i)
  left_inv p := by
    rcases p with ⟨σ, i⟩
    have hi : (extendPerm σ * Equiv.swap i (Fin.last n)).symm (Fin.last n) = i := by
      change (extendPerm σ * Equiv.swap i (Fin.last n))⁻¹ (Fin.last n) = i
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
      have h1 : (extendPerm σ)⁻¹ (Fin.last n) = Fin.last n := by
        have := congrArg (⇑(extendPerm σ)⁻¹) (extendPerm_last σ)
        simpa using this.symm
      rw [h1]
      change (Equiv.swap i (Fin.last n)).symm (Fin.last n) = i
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    apply Prod.ext
    · dsimp only
      ext x
      change ((extendPerm σ * Equiv.swap i (Fin.last n) *
        Equiv.swap ((extendPerm σ * Equiv.swap i (Fin.last n)).symm (Fin.last n)) (Fin.last n)) x.castSucc).val =
        (σ x).val
      have hmul : extendPerm σ * Equiv.swap i (Fin.last n) * Equiv.swap i (Fin.last n) = extendPerm σ := by
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [hi, hmul, extendPerm_castSucc]
      rfl
    · exact hi
  right_inv τ := by
    dsimp only
    set i := τ.symm (Fin.last n)
    have hfix : (τ * Equiv.swap i (Fin.last n)) (Fin.last n) = Fin.last n := by
      simp [Equiv.Perm.mul_apply, i]
    have hext : extendPerm (restrictPerm (τ * Equiv.swap i (Fin.last n)) hfix) =
        τ * Equiv.swap i (Fin.last n) := by
      ext x
      by_cases hx : x.val < n
      · have hxc : x = (⟨x.val, hx⟩ : Fin n).castSucc := by ext; rfl
        rw [hxc, extendPerm_castSucc]
        rfl
      · have hxl : x = Fin.last n := by ext; dsimp only [Fin.last]; have := x.isLt; omega
        rw [hxl, extendPerm_last, hfix]
    rw [hext, mul_assoc, Equiv.swap_mul_self, mul_one]

private lemma permDecompEquiv_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) :
    permDecompEquiv n (σ, i) = extendPerm σ * Equiv.swap i (Fin.last n) := rfl

-- Helper to count exc, drop, fix of (extendPerm σ * swap i (Fin.last n))
private lemma stats_extendPerm_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    exc (extendPerm σ) = exc σ ∧ drop (extendPerm σ) = drop σ ∧ fix (extendPerm σ) = fix σ + 1 := by
  have hexc : univ.filter (fun x : Fin (n + 1) => x < extendPerm σ x) =
      (univ.filter (fun j : Fin n => j < σ j)).map Fin.castSuccEmb := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
    constructor
    · intro hlt
      by_cases hx : x.val < n
      · refine ⟨⟨x.val, hx⟩, ?_, by ext; rfl⟩
        have hxc : x = (⟨x.val, hx⟩ : Fin n).castSucc := by ext; rfl
        rw [hxc, extendPerm_castSucc] at hlt
        exact Fin.castSucc_lt_castSucc_iff.mp hlt
      · have hxl : x = Fin.last n := by ext; dsimp only [Fin.last]; have := x.isLt; omega
        rw [hxl, extendPerm_last] at hlt
        exact absurd hlt (lt_irrefl _)
    · rintro ⟨j, hj, rfl⟩
      rw [extendPerm_castSucc]
      exact Fin.castSucc_lt_castSucc_iff.mpr hj
  have hdrop : univ.filter (fun x : Fin (n + 1) => extendPerm σ x < x) =
      (univ.filter (fun j : Fin n => σ j < j)).map Fin.castSuccEmb := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
    constructor
    · intro hlt
      by_cases hx : x.val < n
      · refine ⟨⟨x.val, hx⟩, ?_, by ext; rfl⟩
        have hxc : x = (⟨x.val, hx⟩ : Fin n).castSucc := by ext; rfl
        rw [hxc, extendPerm_castSucc] at hlt
        exact Fin.castSucc_lt_castSucc_iff.mp hlt
      · have hxl : x = Fin.last n := by ext; dsimp only [Fin.last]; have := x.isLt; omega
        rw [hxl, extendPerm_last] at hlt
        exact absurd hlt (lt_irrefl _)
    · rintro ⟨j, hj, rfl⟩
      rw [extendPerm_castSucc]
      exact Fin.castSucc_lt_castSucc_iff.mpr hj
  have hfix : univ.filter (fun x : Fin (n + 1) => extendPerm σ x = x) =
      insert (Fin.last n) ((univ.filter (fun j : Fin n => σ j = j)).map Fin.castSuccEmb) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map,
      Fin.castSuccEmb_apply]
    constructor
    · intro heq
      by_cases hx : x.val < n
      · right
        refine ⟨⟨x.val, hx⟩, ?_, by ext; rfl⟩
        have hxc : x = (⟨x.val, hx⟩ : Fin n).castSucc := by ext; rfl
        rw [hxc, extendPerm_castSucc] at heq
        exact Fin.castSucc_inj.mp heq
      · left; ext; dsimp only [Fin.last]; have := x.isLt; omega
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact extendPerm_last σ
      · rw [extendPerm_castSucc, hj]
  have hnotmem : Fin.last n ∉ (univ.filter (fun j : Fin n => σ j = j)).map Fin.castSuccEmb := by
    simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro j _ h
    have : j.val = n := congrArg Fin.val h
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold exc; rw [hexc, card_map]
  · unfold drop; rw [hdrop, card_map]
  · unfold fix; rw [hfix, card_insert_of_notMem hnotmem, card_map]

private lemma stats_extendPerm_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    let τ := extendPerm σ * Equiv.swap j.castSucc (Fin.last n)
    (j < σ j → exc τ = exc σ ∧ drop τ = drop σ + 1 ∧ fix τ = fix σ) ∧
    (σ j < j → exc τ = exc σ + 1 ∧ drop τ = drop σ ∧ fix τ = fix σ) ∧
    (σ j = j → exc τ = exc σ + 1 ∧ drop τ = drop σ + 1 ∧ fix τ + 1 = fix σ) := by
  intro τ
  have hτ_j : τ j.castSucc = Fin.last n := by
    simp [τ, Equiv.Perm.mul_apply, extendPerm_last]
  have hτ_last : τ (Fin.last n) = (σ j).castSucc := by
    simp [τ, Equiv.Perm.mul_apply, extendPerm_castSucc]
  have hτ_other : ∀ k : Fin n, k ≠ j → τ k.castSucc = (σ k).castSucc := by
    intro k hkj
    have h1 : k.castSucc ≠ j.castSucc := fun h => hkj (Fin.castSucc_inj.mp h)
    have h2 : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
    simp [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, extendPerm_castSucc]
  have hj_lt_last : j.castSucc < Fin.last n := Fin.castSucc_lt_last j
  have hσj_lt_last : (σ j).castSucc < Fin.last n := Fin.castSucc_lt_last (σ j)
  -- Express filter sets of τ in terms of filter sets of σ erased at j
  have hexc_set : univ.filter (fun x : Fin (n + 1) => x < τ x) =
      insert j.castSucc (((univ.filter (fun k : Fin n => k < σ k)).erase j).map Fin.castSuccEmb) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map,
      mem_erase, Fin.castSuccEmb_apply]
    constructor
    · intro hlt
      by_cases hx : x.val < n
      · let k : Fin n := ⟨x.val, hx⟩
        have hxk : x = k.castSucc := by ext; rfl
        rw [hxk] at hlt ⊢
        by_cases hkj : k = j
        · left; rw [hkj]
        · right; refine ⟨k, ⟨hkj, ?_⟩, rfl⟩
          rw [hτ_other k hkj] at hlt
          exact Fin.castSucc_lt_castSucc_iff.mp hlt
      · have hxl : x = Fin.last n := by ext; dsimp only [Fin.last]; have := x.isLt; omega
        rw [hxl, hτ_last] at hlt
        exact absurd hlt (not_lt_of_gt hσj_lt_last)
    · rintro (rfl | ⟨k, ⟨hkj, hklt⟩, rfl⟩)
      · rw [hτ_j]; exact hj_lt_last
      · rw [hτ_other k hkj]; exact Fin.castSucc_lt_castSucc_iff.mpr hklt
  have hdrop_set : univ.filter (fun x : Fin (n + 1) => τ x < x) =
      insert (Fin.last n) (((univ.filter (fun k : Fin n => σ k < k)).erase j).map Fin.castSuccEmb) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map,
      mem_erase, Fin.castSuccEmb_apply]
    constructor
    · intro hlt
      by_cases hx : x.val < n
      · let k : Fin n := ⟨x.val, hx⟩
        have hxk : x = k.castSucc := by ext; rfl
        rw [hxk] at hlt ⊢
        by_cases hkj : k = j
        · rw [hkj, hτ_j] at hlt; exact absurd hlt (not_lt_of_gt hj_lt_last)
        · right; refine ⟨k, ⟨hkj, ?_⟩, rfl⟩
          rw [hτ_other k hkj] at hlt
          exact Fin.castSucc_lt_castSucc_iff.mp hlt
      · left; ext; dsimp only [Fin.last]; have := x.isLt; omega
    · rintro (rfl | ⟨k, ⟨hkj, hklt⟩, rfl⟩)
      · rw [hτ_last]; exact hσj_lt_last
      · rw [hτ_other k hkj]; exact Fin.castSucc_lt_castSucc_iff.mpr hklt
  have hfix_set : univ.filter (fun x : Fin (n + 1) => τ x = x) =
      ((univ.filter (fun k : Fin n => σ k = k)).erase j).map Fin.castSuccEmb := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_erase,
      Fin.castSuccEmb_apply]
    constructor
    · intro heq
      by_cases hx : x.val < n
      · let k : Fin n := ⟨x.val, hx⟩
        have hxk : x = k.castSucc := by ext; rfl
        rw [hxk] at heq ⊢
        by_cases hkj : k = j
        · rw [hkj, hτ_j] at heq; exact absurd heq.symm (Fin.castSucc_ne_last j)
        · refine ⟨k, ⟨hkj, ?_⟩, rfl⟩
          rw [hτ_other k hkj] at heq
          exact Fin.castSucc_inj.mp heq
      · have hxl : x = Fin.last n := by ext; dsimp only [Fin.last]; have := x.isLt; omega
        rw [hxl, hτ_last] at heq
        exact absurd heq (Fin.castSucc_ne_last (σ j))
    · rintro ⟨k, ⟨hkj, hkeq⟩, rfl⟩
      rw [hτ_other k hkj, hkeq]
  have hnot_exc : j.castSucc ∉ ((univ.filter (fun k : Fin n => k < σ k)).erase j).map Fin.castSuccEmb := by
    simp only [mem_map, mem_erase, Fin.castSuccEmb_apply, not_exists, not_and]
    intro k hk h; exact hk.1 (Fin.castSucc_inj.mp h)
  have hnot_drop : Fin.last n ∉ ((univ.filter (fun k : Fin n => σ k < k)).erase j).map Fin.castSuccEmb := by
    simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro k _ h; exact Fin.castSucc_ne_last k h
  have hexc_card : exc τ = ((univ.filter (fun k : Fin n => k < σ k)).erase j).card + 1 := by
    unfold exc; rw [hexc_set, card_insert_of_notMem hnot_exc, card_map]
  have hdrop_card : drop τ = ((univ.filter (fun k : Fin n => σ k < k)).erase j).card + 1 := by
    unfold drop; rw [hdrop_set, card_insert_of_notMem hnot_drop, card_map]
  have hfix_card : fix τ = ((univ.filter (fun k : Fin n => σ k = k)).erase j).card := by
    unfold fix; rw [hfix_set, card_map]
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩
  · have hm1 : j ∈ univ.filter (fun k : Fin n => k < σ k) := by simp [h1]
    have hm2 : j ∉ univ.filter (fun k : Fin n => σ k < k) := by simp [not_lt_of_gt h1]
    have hm3 : j ∉ univ.filter (fun k : Fin n => σ k = k) := by simp [ne_of_gt h1]
    rw [hexc_card, hdrop_card, hfix_card, card_erase_of_mem hm1, erase_eq_of_notMem hm2,
      erase_eq_of_notMem hm3]
    have hpos : 1 ≤ exc σ := card_pos.mpr ⟨j, hm1⟩
    unfold exc drop fix at *; omega
  · have hm1 : j ∉ univ.filter (fun k : Fin n => k < σ k) := by simp [not_lt_of_gt h2]
    have hm2 : j ∈ univ.filter (fun k : Fin n => σ k < k) := by simp [h2]
    have hm3 : j ∉ univ.filter (fun k : Fin n => σ k = k) := by simp [ne_of_lt h2]
    rw [hexc_card, hdrop_card, hfix_card, erase_eq_of_notMem hm1, card_erase_of_mem hm2,
      erase_eq_of_notMem hm3]
    have hpos : 1 ≤ drop σ := card_pos.mpr ⟨j, hm2⟩
    unfold exc drop fix at *; omega
  · have hm1 : j ∉ univ.filter (fun k : Fin n => k < σ k) := by simp [h3]
    have hm2 : j ∉ univ.filter (fun k : Fin n => σ k < k) := by simp [h3]
    have hm3 : j ∈ univ.filter (fun k : Fin n => σ k = k) := by simp [h3]
    rw [hexc_card, hdrop_card, hfix_card, erase_eq_of_notMem hm1, erase_eq_of_notMem hm2,
      card_erase_of_mem hm3]
    have hpos : 1 ≤ fix σ := card_pos.mpr ⟨j, hm3⟩
    unfold exc drop fix at *; omega

-- Shift polynomial Ppoly n u v w (s) = ∑_{σ ∈ S_n} (u + s)^(exc σ) * (v + s)^(drop σ) * (w + s)^(fix σ)
private noncomputable def Ppoly (n : ℕ) (u v w : ℚ) : Polynomial ℚ :=
  ∑ σ : Equiv.Perm (Fin n),
    (Polynomial.C u + Polynomial.X) ^ (exc σ) *
    (Polynomial.C v + Polynomial.X) ^ (drop σ) *
    (Polynomial.C w + Polynomial.X) ^ (fix σ)

private lemma Ppoly_zero (u v w : ℚ) : Ppoly 0 u v w = 1 := by
  unfold Ppoly
  have hcard : (univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext σ; simp [Subsingleton.elim σ 1]
  rw [hcard, sum_singleton]
  simp [exc, drop, fix]

private lemma deriv_C_add_X_pow (c : ℚ) (m : ℕ) :
    derivative ((Polynomial.C c + Polynomial.X) ^ m) =
      Polynomial.C (m : ℚ) * (Polynomial.C c + Polynomial.X) ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow, derivative_add, derivative_C,
      derivative_X, zero_add, mul_one, Nat.add_sub_cancel]

private lemma Ppoly_succ (n : ℕ) (u v w : ℚ) :
    Ppoly (n + 1) u v w =
      (Polynomial.C w + Polynomial.X) * Ppoly n u v w +
      (Polynomial.C u + Polynomial.X) * (Polynomial.C v + Polynomial.X) *
        derivative (Ppoly n u v w) := by
  set U : Polynomial ℚ := Polynomial.C u + Polynomial.X
  set V : Polynomial ℚ := Polynomial.C v + Polynomial.X
  set W : Polynomial ℚ := Polynomial.C w + Polynomial.X
  unfold Ppoly
  rw [← Equiv.sum_comp (permDecompEquiv n), Fintype.sum_prod_type]
  -- Split inner sum over Fin (n + 1) into Fin.last n and j.castSucc
  have hsplit : ∀ σ : Equiv.Perm (Fin n),
      (∑ i : Fin (n + 1),
        U ^ (exc (permDecompEquiv n (σ, i))) *
        V ^ (drop (permDecompEquiv n (σ, i))) *
        W ^ (fix (permDecompEquiv n (σ, i)))) =
      W * (U ^ (exc σ) * V ^ (drop σ) * W ^ (fix σ)) +
      U * V * derivative (U ^ (exc σ) * V ^ (drop σ) * W ^ (fix σ)) := by
    intro σ
    rw [Fin.sum_univ_castSucc, add_comm]
    -- First term: i = Fin.last n
    have hlast : U ^ (exc (permDecompEquiv n (σ, Fin.last n))) *
        V ^ (drop (permDecompEquiv n (σ, Fin.last n))) *
        W ^ (fix (permDecompEquiv n (σ, Fin.last n))) =
        W * (U ^ (exc σ) * V ^ (drop σ) * W ^ (fix σ)) := by
      have heq : permDecompEquiv n (σ, Fin.last n) = extendPerm σ := by
        rw [permDecompEquiv_apply, Equiv.swap_self (Fin.last n)]
        exact mul_one _
      rw [heq]
      rcases stats_extendPerm_last σ with ⟨h1, h2, h3⟩
      rw [h1, h2, h3, pow_succ]; ring
    rw [hlast]
    congr 1
    -- Second term: sum over j : Fin n, split into exc, drop, fix
    have hterm : ∀ j : Fin n,
        U ^ (exc (permDecompEquiv n (σ, j.castSucc))) *
        V ^ (drop (permDecompEquiv n (σ, j.castSucc))) *
        W ^ (fix (permDecompEquiv n (σ, j.castSucc))) =
        if j < σ j then U ^ (exc σ) * V ^ (drop σ + 1) * W ^ (fix σ)
        else if σ j < j then U ^ (exc σ + 1) * V ^ (drop σ) * W ^ (fix σ)
        else U ^ (exc σ + 1) * V ^ (drop σ + 1) * W ^ (fix σ - 1) := by
      intro j
      rw [permDecompEquiv_apply]
      rcases stats_extendPerm_swap σ j with ⟨h1, h2, h3⟩
      by_cases hj1 : j < σ j
      · rcases h1 hj1 with ⟨ha, hb, hc⟩
        simp only [hj1, ↓reduceIte]; rw [ha, hb, hc]
      · by_cases hj2 : σ j < j
        · rcases h2 hj2 with ⟨ha, hb, hc⟩
          simp only [hj1, hj2, ↓reduceIte]; rw [ha, hb, hc]
        · have hj3 : σ j = j := le_antisymm (not_lt.mp hj1) (not_lt.mp hj2)
          rcases h3 hj3 with ⟨ha, hb, hc⟩
          simp only [hj1, hj2, ↓reduceIte]
          rw [ha, hb, show fix (extendPerm σ * Equiv.swap j.castSucc (Fin.last n)) = fix σ - 1 by omega]
    simp_rw [hterm]
    -- Group sum by the three disjoint sets
    have hsum_split :
        (∑ j : Fin n,
          if j < σ j then U ^ (exc σ) * V ^ (drop σ + 1) * W ^ (fix σ)
          else if σ j < j then U ^ (exc σ + 1) * V ^ (drop σ) * W ^ (fix σ)
          else U ^ (exc σ + 1) * V ^ (drop σ + 1) * W ^ (fix σ - 1)) =
        (exc σ : ℕ) • (U ^ (exc σ) * V ^ (drop σ + 1) * W ^ (fix σ)) +
        (drop σ : ℕ) • (U ^ (exc σ + 1) * V ^ (drop σ) * W ^ (fix σ)) +
        (fix σ : ℕ) • (U ^ (exc σ + 1) * V ^ (drop σ + 1) * W ^ (fix σ - 1)) := by
      have hpw : ∀ j : Fin n,
          (if j < σ j then U ^ (exc σ) * V ^ (drop σ + 1) * W ^ (fix σ)
           else if σ j < j then U ^ (exc σ + 1) * V ^ (drop σ) * W ^ (fix σ)
           else U ^ (exc σ + 1) * V ^ (drop σ + 1) * W ^ (fix σ - 1)) =
          (if j < σ j then U ^ (exc σ) * V ^ (drop σ + 1) * W ^ (fix σ) else 0) +
          (if σ j < j then U ^ (exc σ + 1) * V ^ (drop σ) * W ^ (fix σ) else 0) +
          (if σ j = j then U ^ (exc σ + 1) * V ^ (drop σ + 1) * W ^ (fix σ - 1) else 0) := by
        intro j
        rcases lt_trichotomy j (σ j) with h | h | h
        · simp [h, not_lt_of_gt h, ne_of_gt h]
        · simp [h.symm]
        · simp [h, not_lt_of_gt h, ne_of_lt h]
      simp_rw [hpw, sum_add_distrib, ← sum_filter, sum_const]
      rfl
    rw [hsum_split]
    -- Compare with U * V * derivative (U^exc * V^drop * W^fix)
    rw [derivative_mul, derivative_mul,
      deriv_C_add_X_pow u (exc σ), deriv_C_add_X_pow v (drop σ), deriv_C_add_X_pow w (fix σ)]
    simp only [nsmul_eq_mul]
    have hC1 : ((exc σ : ℕ) : Polynomial ℚ) = Polynomial.C (exc σ : ℚ) := by simp
    have hC2 : ((drop σ : ℕ) : Polynomial ℚ) = Polynomial.C (drop σ : ℚ) := by simp
    have hC3 : ((fix σ : ℕ) : Polynomial ℚ) = Polynomial.C (fix σ : ℚ) := by simp
    rw [hC1, hC2, hC3]
    have hU : Polynomial.C (exc σ : ℚ) * (U * U ^ (exc σ - 1)) = Polynomial.C (exc σ : ℚ) * U ^ (exc σ) := by
      cases he : exc σ with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ']
    have hV : Polynomial.C (drop σ : ℚ) * (V * V ^ (drop σ - 1)) = Polynomial.C (drop σ : ℚ) * V ^ (drop σ) := by
      cases hd : drop σ with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ']
    have hW : Polynomial.C (fix σ : ℚ) * (W * W ^ (fix σ - 1)) = Polynomial.C (fix σ : ℚ) * W ^ (fix σ) := by
      cases hf : fix σ with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ']
    have h1' : Polynomial.C (exc σ : ℚ) * (U ^ exc σ * V ^ (drop σ + 1) * W ^ fix σ) =
        U * V * (Polynomial.C (exc σ : ℚ) * U ^ (exc σ - 1) * V ^ drop σ * W ^ fix σ) := by
      rw [pow_succ V (drop σ)]
      calc
        Polynomial.C (exc σ : ℚ) * (U ^ exc σ * (V ^ drop σ * V) * W ^ fix σ)
            = (Polynomial.C (exc σ : ℚ) * U ^ exc σ) * (V ^ drop σ * V * W ^ fix σ) := by ring
        _ = (Polynomial.C (exc σ : ℚ) * (U * U ^ (exc σ - 1))) * (V ^ drop σ * V * W ^ fix σ) := by rw [← hU]
        _ = U * V * (Polynomial.C (exc σ : ℚ) * U ^ (exc σ - 1) * V ^ drop σ * W ^ fix σ) := by ring
    have h2' : Polynomial.C (drop σ : ℚ) * (U ^ (exc σ + 1) * V ^ drop σ * W ^ fix σ) =
        U * V * (U ^ exc σ * (Polynomial.C (drop σ : ℚ) * V ^ (drop σ - 1)) * W ^ fix σ) := by
      rw [pow_succ U (exc σ)]
      calc
        Polynomial.C (drop σ : ℚ) * (U ^ exc σ * U * V ^ drop σ * W ^ fix σ)
            = (Polynomial.C (drop σ : ℚ) * V ^ drop σ) * (U ^ exc σ * U * W ^ fix σ) := by ring
        _ = (Polynomial.C (drop σ : ℚ) * (V * V ^ (drop σ - 1))) * (U ^ exc σ * U * W ^ fix σ) := by rw [← hV]
        _ = U * V * (U ^ exc σ * (Polynomial.C (drop σ : ℚ) * V ^ (drop σ - 1)) * W ^ fix σ) := by ring
    have h3' : Polynomial.C (fix σ : ℚ) * (U ^ (exc σ + 1) * V ^ (drop σ + 1) * W ^ (fix σ - 1)) =
        U * V * (U ^ exc σ * V ^ drop σ * (Polynomial.C (fix σ : ℚ) * W ^ (fix σ - 1))) := by
      rw [pow_succ U (exc σ), pow_succ V (drop σ)]; ring
    rw [h1', h2', h3']
    ring
  rw [sum_congr rfl (fun σ _ => hsplit σ), sum_add_distrib, ← mul_sum,
    ← mul_sum, map_sum]

private noncomputable def SpolyAbs (P : ℕ → Polynomial ℚ) (U V : Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ range (n + 1),
    Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P k

private lemma deriv_pow_of_deriv_one {A : Polynomial ℚ} (hA : derivative A = 1) (m : ℕ) :
    derivative (A ^ m) = Polynomial.C (m : ℚ) * A ^ (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow, hA, mul_one, Nat.add_sub_cancel]

private lemma SpolyAbs_eq (P : ℕ → Polynomial ℚ) (U V W : Polynomial ℚ)
    (hdU : derivative U = 1)
    (hdV : derivative V = 1)
    (hdW : derivative W = 1)
    (hP0 : P 0 = 1)
    (hPsucc : ∀ k : ℕ, P (k + 1) = W * P k + U * V * derivative (P k)) :
    ∀ n : ℕ, SpolyAbs P U V n = (U - V) * W ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      unfold SpolyAbs
      simp [hP0]
    | succ n =>
      have hpascal : SpolyAbs P U V (n + 1) =
          (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n + 1 - k) - V * U ^ (n + 1 - k)) * P k) +
          (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1)) := by
        unfold SpolyAbs
        rw [sum_range_succ']
        have h0 : Polynomial.C (Nat.choose (n + 1) 0 : ℚ) * (U * V ^ (n + 1 - 0) - V * U ^ (n + 1 - 0)) * P 0 =
            Polynomial.C (Nat.choose n 0 : ℚ) * (U * V ^ (n + 1 - 0) - V * U ^ (n + 1 - 0)) * P 0 := by
          simp
        rw [h0]
        have hsucc : ∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose (n + 1) (k + 1) : ℚ) * (U * V ^ (n + 1 - (k + 1)) - V * U ^ (n + 1 - (k + 1))) *
              P (k + 1) =
          (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1)) +
          (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1)) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro k _
          rw [Nat.add_sub_add_right, Nat.choose_succ_succ]
          push_cast; rw [map_add]; ring
        rw [hsucc]
        have h1 : (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1)) +
            Polynomial.C (Nat.choose n 0 : ℚ) * (U * V ^ (n + 1 - 0) - V * U ^ (n + 1 - 0)) * P 0 =
          ∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n + 1 - k) - V * U ^ (n + 1 - k)) * P k := by
          have htop : Polynomial.C (Nat.choose n (n + 1) : ℚ) * (U * V ^ (n - n) - V * U ^ (n - n)) * P (n + 1) = 0 := by
            rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
          have hdrop : ∑ k ∈ range (n + 1),
              Polynomial.C (Nat.choose n (k + 1) : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1) =
            ∑ k ∈ range n,
              Polynomial.C (Nat.choose n (k + 1) : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1) := by
            rw [sum_range_succ, htop, add_zero]
          rw [hdrop]
          symm
          rw [sum_range_succ']
          refine congrArg (· + _) (sum_congr rfl fun k _ => ?_)
          rw [Nat.add_sub_add_right]
        have hrearr : ∀ a b c : Polynomial ℚ, (a + b) + c = (a + c) + b := fun a b c => by ring
        rw [hrearr, h1]
      have hterm2 : ∑ k ∈ range (n + 1),
          Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) * P (k + 1) =
        W * SpolyAbs P U V n +
        U * V * ∑ k ∈ range (n + 1),
          Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) *
            derivative (P k) := by
        simp_rw [hPsucc, mul_add, sum_add_distrib]
        congr 1
        · unfold SpolyAbs; rw [mul_sum]
          apply sum_congr rfl; intro k _; ring
        · rw [mul_sum]
          apply sum_congr rfl; intro k _; ring
      have hderiv_K : ∀ m : ℕ,
          U * V ^ (m + 1) - V * U ^ (m + 1) =
          U * V * derivative (U * V ^ m - V * U ^ m) -
          U * V * (Polynomial.C (m : ℚ) * (U * V ^ (m - 1) - V * U ^ (m - 1))) := by
        intro m
        rw [derivative_sub, derivative_mul, derivative_mul,
          deriv_pow_of_deriv_one hdU m, deriv_pow_of_deriv_one hdV m,
          hdU, hdV, one_mul, one_mul, pow_succ V m, pow_succ U m]
        ring
      have hterm1 : ∑ k ∈ range (n + 1),
          Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n + 1 - k) - V * U ^ (n + 1 - k)) * P k =
        U * V * (∑ k ∈ range (n + 1),
          Polynomial.C (Nat.choose n k : ℚ) * derivative (U * V ^ (n - k) - V * U ^ (n - k)) * P k) -
        U * V * (if n = 0 then 0 else Polynomial.C (n : ℚ) * SpolyAbs P U V (n - 1)) := by
        have hrew : ∀ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n + 1 - k) - V * U ^ (n + 1 - k)) * P k =
            U * V * (Polynomial.C (Nat.choose n k : ℚ) * derivative (U * V ^ (n - k) - V * U ^ (n - k)) * P k) -
            U * V * (Polynomial.C ((Nat.choose n k * (n - k) : ℕ) : ℚ) *
              (U * V ^ (n - k - 1) - V * U ^ (n - k - 1)) * P k) := by
          intro k hk
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hsub : n + 1 - k = (n - k) + 1 := by omega
          rw [hsub, hderiv_K (n - k), Nat.cast_mul, map_mul]
          ring
        rw [sum_congr rfl hrew, sum_sub_distrib, ← mul_sum, ← mul_sum]
        have htail : ∑ k ∈ range (n + 1),
            Polynomial.C ((Nat.choose n k * (n - k) : ℕ) : ℚ) *
              (U * V ^ (n - k - 1) - V * U ^ (n - k - 1)) * P k =
          if n = 0 then 0 else Polynomial.C (n : ℚ) * SpolyAbs P U V (n - 1) := by
          cases n with
          | zero => simp
          | succ m =>
            rw [if_neg (Nat.succ_ne_zero m), show m + 1 - 1 = m by omega]
            rw [sum_range_succ]
            simp only [Nat.sub_self, mul_zero, Nat.cast_zero, map_zero, zero_mul, add_zero]
            unfold SpolyAbs
            rw [mul_sum]
            apply sum_congr rfl
            intro k hk
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
            have hch : Nat.choose (m + 1) k * (m + 1 - k) = (m + 1) * Nat.choose m k := by
              have h1 := Nat.add_one_mul_choose_eq m (m - k)
              rw [Nat.choose_symm hkm, show m - k + 1 = m + 1 - k by omega,
                Nat.choose_symm (by omega : k ≤ m + 1)] at h1
              exact h1.symm
            rw [hch, Nat.cast_mul, map_mul, show m + 1 - k - 1 = m - k by omega]
            ring
        rw [htail]
      have hderiv_S : derivative (SpolyAbs P U V n) =
          (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * derivative (U * V ^ (n - k) - V * U ^ (n - k)) * P k) +
          (∑ k ∈ range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * (U * V ^ (n - k) - V * U ^ (n - k)) *
              derivative (P k)) := by
        unfold SpolyAbs
        rw [map_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        rw [derivative_mul, derivative_C_mul]
      have hcomb : SpolyAbs P U V (n + 1) =
          W * SpolyAbs P U V n + U * V * derivative (SpolyAbs P U V n) -
          U * V * (if n = 0 then 0 else Polynomial.C (n : ℚ) * SpolyAbs P U V (n - 1)) := by
        rw [hpascal, hterm1, hterm2, hderiv_S]
        ring
      rw [hcomb, ih n (by omega)]
      rw [derivative_mul, derivative_sub, hdU, hdV, sub_self, zero_mul,
        zero_add, deriv_pow_of_deriv_one hdW n]
      cases n with
      | zero =>
        simp; ring
      | succ m =>
        rw [if_neg (Nat.succ_ne_zero m), show m + 1 - 1 = m by omega, ih m (by omega)]
        rw [pow_succ W (m + 1)]
        ring

private noncomputable def Spoly (n : ℕ) (u v w : ℚ) : Polynomial ℚ :=
  SpolyAbs (fun k => Ppoly k u v w) (Polynomial.C u + Polynomial.X) (Polynomial.C v + Polynomial.X) n

private lemma Spoly_eq (n : ℕ) (u v w : ℚ) :
    Spoly n u v w = (Polynomial.C u - Polynomial.C v) * (Polynomial.C w + Polynomial.X) ^ n := by
  have h := SpolyAbs_eq (fun k => Ppoly k u v w)
    (Polynomial.C u + Polynomial.X) (Polynomial.C v + Polynomial.X) (Polynomial.C w + Polynomial.X)
    (by simp) (by simp) (by simp) (Ppoly_zero u v w) (fun k => Ppoly_succ k u v w) n
  have hUV : (Polynomial.C u + Polynomial.X : Polynomial ℚ) - (Polynomial.C v + Polynomial.X) =
      Polynomial.C u - Polynomial.C v := by ring
  rw [hUV] at h
  exact h

private lemma coeff_identity (n : ℕ) (t : ℚ) (ht : t ≠ 0) :
    ∑ k ∈ range (n + 1),
      (Nat.choose n k : ℚ) * (t ^ (n - k) - t ^ 2 * (t⁻¹) ^ (n - k)) *
        (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (T k j : ℚ) * t ^ j) =
    (1 - t ^ 2) := by
  have hS := congrArg (eval 0) (Spoly_eq n t t⁻¹ 1)
  have hP_eval : ∀ k : ℕ, (Ppoly k t t⁻¹ 1).eval 0 =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (T k j : ℚ) * t ^ j := by
    intro k
    rw [sum_T_eq_sum_perm]
    unfold Ppoly
    rw [eval_finsetSum]
    apply sum_congr rfl
    intro σ _
    simp only [eval_mul, eval_pow, eval_add,
      eval_C, eval_X, add_zero, one_pow, mul_one,
      barycenter_eq_exc_sub_drop, zpow_sub₀ ht, zpow_natCast, div_eq_mul_inv, inv_pow]
  unfold Spoly SpolyAbs at hS
  rw [eval_finsetSum] at hS
  simp only [eval_mul, eval_sub, eval_pow, eval_add,
    eval_C, eval_X, add_zero, one_pow, mul_one, hP_eval] at hS
  -- Multiply hS by (-t) so -t * (t * (t⁻¹)^m - t⁻¹ * t^m) = t^m - t^2 * (t⁻¹)^m and -t * (t - t⁻¹) = 1 - t^2
  have hmul := congrArg (fun x => (-t) * x) hS
  rw [mul_sum] at hmul
  have hlhs : ∑ k ∈ range (n + 1),
      (-t) * ((Nat.choose n k : ℚ) * (t * (t⁻¹) ^ (n - k) - t⁻¹ * t ^ (n - k)) *
        ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (T k j : ℚ) * t ^ j) =
    ∑ k ∈ range (n + 1),
      (Nat.choose n k : ℚ) * (t ^ (n - k) - t ^ 2 * (t⁻¹) ^ (n - k)) *
        ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (T k j : ℚ) * t ^ j := by
    apply sum_congr rfl
    intro k _
    have ht1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    have hker : (-t) * (t * (t⁻¹) ^ (n - k) - t⁻¹ * t ^ (n - k)) =
        t ^ (n - k) - t ^ 2 * (t⁻¹) ^ (n - k) := by
      calc
        (-t) * (t * (t⁻¹) ^ (n - k) - t⁻¹ * t ^ (n - k))
            = (t * t⁻¹) * t ^ (n - k) - t ^ 2 * (t⁻¹) ^ (n - k) := by ring
        _ = t ^ (n - k) - t ^ 2 * (t⁻¹) ^ (n - k) := by rw [ht1, one_mul]
    linear_combination (Nat.choose n k : ℚ) *
      (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (T k j : ℚ) * t ^ j) * hker
  have hrhs : (-t) * (t - t⁻¹) = 1 - t ^ 2 := by
    have ht1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    calc
      (-t) * (t - t⁻¹) = t * t⁻¹ - t ^ 2 := by ring
      _ = 1 - t ^ 2 := by rw [ht1]
  rw [hlhs, hrhs] at hmul
  exact hmul

private lemma main_eq (t : ℚ) (ht : t ≠ 0) :
    (expSeries t - (t ^ 2) • expSeries t⁻¹) * egf t = (1 - t ^ 2) • expSeries 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [map_sub, map_smul, smul_eq_mul, expSeries, egf, PowerSeries.coeff_mk, one_pow]
  have hfac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum : ∑ k ∈ range (n + 1),
      (t ^ k / (k.factorial : ℚ) - t ^ 2 * ((t⁻¹) ^ k / (k.factorial : ℚ))) *
        ((∑ j ∈ Finset.Icc (-((n - k : ℕ) : ℤ)) ((n - k : ℕ) : ℤ), (T (n - k) j : ℚ) * t ^ j) /
          ((n - k).factorial : ℚ)) =
    ((n.factorial : ℚ))⁻¹ * ∑ k ∈ range (n + 1),
      (Nat.choose n k : ℚ) * (t ^ (n - k) - t ^ 2 * (t⁻¹) ^ (n - k)) *
        (∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (T k j : ℚ) * t ^ j) := by
    rw [mul_sum]
    apply sum_bij (fun k _ => n - k)
    · intro k hk; simp only [mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 h; simp only [mem_range] at hk1 hk2; omega
    · intro k hk
      simp only [mem_range] at hk
      refine ⟨n - k, mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hsub : n - (n - k) = k := by omega
      rw [hsub]
      have hch : (Nat.choose n (n - k) : ℚ) * ((n - k).factorial : ℚ) * (k.factorial : ℚ) =
          (n.factorial : ℚ) := by
        have := Nat.choose_mul_factorial_mul_factorial (show n - k ≤ n by omega)
        rw [hsub] at this
        exact_mod_cast this
      have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfnk : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      field_simp [hfac_n, hfk, hfnk]
      linear_combination
        -((t ^ k - t ^ 2 * (t⁻¹) ^ k) *
          ∑ j ∈ Finset.Icc (-((n - k : ℕ) : ℤ)) ((n - k : ℕ) : ℤ), (T (n - k) j : ℚ) * t ^ j) * hch
  rw [hsum, coeff_identity n t ht]
  ring

private lemma main_proof :
    (∀ t : ℚ, t ≠ 0 →
      (expSeries t - (t ^ 2) • expSeries t⁻¹) * egf t = (1 - t ^ 2) • expSeries 1) ∧
    (∀ t : ℚ, t ≠ 0 → t ^ 2 ≠ 1 →
      egf t = ((1 - t ^ 2) • expSeries 1) * (expSeries t - (t ^ 2) • expSeries t⁻¹)⁻¹) := by
  refine ⟨main_eq, fun t ht ht2 => ?_⟩
  have heq := main_eq t ht
  have hc : PowerSeries.constantCoeff (expSeries t - (t ^ 2) • expSeries t⁻¹) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [map_sub, map_smul, smul_eq_mul, expSeries, PowerSeries.coeff_mk,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    intro h0
    exact ht2 (by linarith)
  calc
    egf t = ((expSeries t - (t ^ 2) • expSeries t⁻¹) * egf t) *
        (expSeries t - (t ^ 2) • expSeries t⁻¹)⁻¹ := by
      rw [mul_comm, ← mul_assoc, PowerSeries.inv_mul_cancel _ hc, one_mul]
    _ = ((1 - t ^ 2) • expSeries 1) * (expSeries t - (t ^ 2) • expSeries t⁻¹)⁻¹ := by
      rw [heq]

end OMA.S_oeis_a062866.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a062866.main :=
  OMA.S_oeis_a062866.Proof.main_proof
