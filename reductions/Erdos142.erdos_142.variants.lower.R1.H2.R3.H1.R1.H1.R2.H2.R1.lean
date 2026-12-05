import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2
import Mathlib

/-!
# Stretched-exponential density to zero-based van der Waerden reduction for k >= 4

Reduces the zero-based multicolor van der Waerden bound on `[0, N)` for `k >= 4`
  `K * (2 + log r) ^ D ≤ log N → monochromatic k-AP in [0, N)`
to stretched-exponential AP-free density bounds
  `r k N ≤ C * N * exp (-c * (log N) ^ (1 / D))`,
split into `k = 4` (`H1`) and `k >= 5` (`H2`), via index shifting `[1, N] ↔ [0, N)`
and color-class pigeonhole.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1

open Erdos142 Filter Real

/-- Stretched-exponential 4-AP-free extremal density bound with reciprocal integer exponent. -/
def H1 : Prop :=
  ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ N : ℕ, 2 ≤ N → (r 4 N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ)))

/-- Stretched-exponential k-AP-free extremal density bound for `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
    ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ)))

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma monochromatic_zero_based {N M k : ℕ} (hk : 1 < k) (hM : 0 < M)
    (bound : (r k N : ℝ) < (N : ℝ) / (M : ℝ)) (color : ℕ → Fin M) :
    ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
      ∀ i : Fin k, color (a + i.val * d) = color a := by
  classical
  have hmass : r k N * M < N := by
    exact_mod_cast (lt_div_iff₀ (Nat.cast_pos.mpr hM : 0 < (M : ℝ))).mp bound
  let f : ℕ → Fin M := fun x => color (x - 1)
  obtain ⟨col, _, hlarge⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.Icc 1 N) (t := Finset.univ) (f := f) (n := r k N)
    (fun _ _ => Finset.mem_univ _) (by simpa [Nat.mul_comm] using hmass)
  let S := (Finset.Icc 1 N).filter fun x => f x = col
  have hnotfree : ¬ (S : Set ℕ).IsAPOfLengthFree k := by
    intro hfree
    apply hlarge.not_ge
    change S.card ≤ r k N
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨S, Finset.filter_subset _ _, hfree, rfl⟩
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    simpa using Finset.card_le_card hU
  rw [apFree_iff hk] at hnotfree
  push Not at hnotfree
  obtain ⟨a, d, hd, hmem⟩ := hnotfree
  have ha0 := Finset.mem_filter.mp (hmem 0 (by omega))
  have ha1 : 1 ≤ a := by simpa using (Finset.mem_Icc.mp ha0.1).1
  have hlast := Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem (k - 1) (by omega))).1
  refine ⟨a - 1, d, hd, by omega, fun i => ?_⟩
  have hsi := Finset.mem_filter.mp (hmem i.val i.isLt)
  have hsub : a + i.val * d - 1 = a - 1 + i.val * d := by omega
  have hci : color (a - 1 + i.val * d) = col := by
    have := hsi.2
    dsimp [f] at this
    rwa [hsub] at this
  have hc0 : color (a - 1) = col := by
    have := ha0.2
    dsimp [f] at this
    simpa using this
  exact hci.trans hc0.symm

lemma vdw_of_stretched {k : ℕ} (hk : 1 < k)
    (hdens : ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧
      ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ)))) :
    ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧
      ∀ N m : ℕ, 0 < m → K * (2 + Real.log (m : ℝ)) ^ D ≤ Real.log (N : ℝ) →
        ∀ color : ℕ → Fin m, ∃ a d : ℕ, 0 < d ∧ a + (k - 1) * d < N ∧
          ∀ i : Fin k, color (a + i.val * d) = color a := by
  obtain ⟨C, c, D, hC, hc, hD, hbound⟩ := hdens
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let M₀ : ℝ := max (Real.log C) 0 + 2
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; linarith [le_max_right (Real.log C) 0]
  let K : ℝ := max 1 ((M₀ / c) ^ D)
  refine ⟨K, D, le_max_left _ _, hD, fun N m hm hlogN color => ?_⟩
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have h2logm : 2 ≤ 2 + Real.log (m : ℝ) := by linarith
  have h2pow : (2 : ℝ) ≤ (2 + Real.log (m : ℝ)) ^ D := by
    calc
      (2 : ℝ) = 2 ^ 1 := by ring
      _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
      _ ≤ (2 + Real.log (m : ℝ)) ^ D := pow_le_pow_left₀ (by norm_num) h2logm D
  have hlogN_ge2 : 2 ≤ Real.log (N : ℝ) := by
    have hK1 : (1 : ℝ) ≤ K := le_max_left _ _
    nlinarith
  have hN_ge2 : 2 ≤ N := by
    by_contra! hNlt
    have hN1 : N ≤ 1 := by omega
    have hlog0 : Real.log (N : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN1 with rfl | rfl
      · simp
      · simp
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlogN_ge_M : (M₀ / c) ^ D * (2 + Real.log (m : ℝ)) ^ D ≤ Real.log (N : ℝ) := by
    have hKM : (M₀ / c) ^ D ≤ K := le_max_right _ _
    exact (mul_le_mul_of_nonneg_right hKM (by positivity)).trans hlogN
  have hbase_le : (M₀ / c) * (2 + Real.log (m : ℝ)) ≤ Real.log (N : ℝ) ^ (1 / (D : ℝ)) := by
    have h1 : ((M₀ / c) * (2 + Real.log (m : ℝ))) ^ (D : ℝ) ≤ Real.log (N : ℝ) := by
      rw [Real.rpow_natCast, mul_pow]
      exact hlogN_ge_M
    have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_pos.mpr hD_pos).le
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hD_pos.ne', Real.rpow_one] at h2
  have hexp_ge : Real.log C + Real.log (m : ℝ) + 1 < c * Real.log (N : ℝ) ^ (1 / (D : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hbase_le hc.le
    have hsimp : c * ((M₀ / c) * (2 + Real.log (m : ℝ))) = M₀ * (2 + Real.log (m : ℝ)) := by
      field_simp [hc.ne']
    rw [hsimp] at hmul
    have hM1 : Real.log C ≤ M₀ - 2 := by dsimp [M₀]; linarith [le_max_left (Real.log C) 0]
    have hM2 : 2 ≤ M₀ := by dsimp [M₀]; linarith [le_max_right (Real.log C) 0]
    nlinarith
  have hCexp_lt : C * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ))) < (m : ℝ)⁻¹ := by
    have hlt : Real.log C - c * Real.log (N : ℝ) ^ (1 / (D : ℝ)) < -Real.log (m : ℝ) := by linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_sub, Real.exp_log hC, Real.exp_neg, Real.exp_log hm_pos, div_eq_mul_inv,
      ← Real.exp_neg] at hexp
    simpa only [neg_mul] using hexp
  have hr_lt : (r k N : ℝ) < (N : ℝ) / (m : ℝ) := by
    calc
      (r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ))) := hbound N hN_ge2
      _ = (N : ℝ) * (C * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (D : ℝ)))) := by ring
      _ < (N : ℝ) * (m : ℝ)⁻¹ := mul_lt_mul_of_pos_left hCexp_lt hN_pos
      _ = (N : ℝ) / (m : ℝ) := by rw [div_eq_mul_inv]
  exact monochromatic_zero_based hk hm hr_lt color

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2.H2 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact vdw_of_stretched (by decide) h4
  · exact vdw_of_stretched (by omega) (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1
