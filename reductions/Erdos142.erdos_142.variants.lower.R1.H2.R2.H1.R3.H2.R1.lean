import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3
import Mathlib

/-!
# Stretched-exponential density to van der Waerden reduction for k >= 5

Reduces the multicolor van der Waerden bound on `[1, ⌈exp (C * (log q) ^ A)⌉₊]` for all `k >= 5`
to stretched-exponential AP-free density bounds `r k N ≤ N * exp (-c * (log N) ^ e)`,
split into `k = 5` (`H1`) and `k >= 6` (`H2`), via exponent inversion `A = 1 / e` and
color-class pigeonhole on `[1, N]`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R1

open Erdos142 Filter Real

/-- Stretched-exponential 5-AP-free density bound. -/
def H1 : Prop :=
  ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᶠ N : ℕ in atTop,
    (r 5 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ e)

/-- Stretched-exponential k-AP-free density bound for all `k >= 6`. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ e)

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

lemma monochromatic_of_r_lt {N M k : ℕ} (hk : 1 < k) (hM : 0 < M)
    (bound : (r k N : ℝ) < (N : ℝ) / (M : ℝ)) (c : ℕ → Fin M) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a := by
  classical
  have hmass : r k N * M < N := by
    exact_mod_cast (lt_div_iff₀ (Nat.cast_pos.mpr hM : 0 < (M : ℝ))).mp bound
  obtain ⟨color, _, hlarge⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.Icc 1 N) (t := Finset.univ) (f := c) (n := r k N)
    (fun _ _ => Finset.mem_univ _) (by simpa [Nat.mul_comm] using hmass)
  let S := (Finset.Icc 1 N).filter fun x => c x = color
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
  refine ⟨a, d, hd, fun i hi => ?_⟩
  have hsi := Finset.mem_filter.mp (hmem i hi)
  have hs0 : a ∈ Finset.Icc 1 N ∧ c a = color := by
    simpa using Finset.mem_filter.mp (hmem 0 (by omega))
  exact ⟨hsi.1, hsi.2.trans hs0.2.symm⟩

lemma vdw_of_stretched {k : ℕ} (hk : 1 < k)
    (hdens : ∃ c e : ℝ, 0 < c ∧ 0 < e ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ e)) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ᶠ q : ℕ in atTop,
      ∀ col : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊ ∧ col (a + i * d) = col a := by
  obtain ⟨c, e, hc, he, hN_ev⟩ := hdens
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
  let A : ℝ := 1 / e
  let C : ℝ := (2 / c) ^ A
  have hA : 0 < A := one_div_pos.mpr he
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) A
  refine ⟨C, A, hC, hA, ?_⟩
  have hlog_top : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN_top : Tendsto (fun q : ℕ => Real.exp (C * Real.log (q : ℝ) ^ A)) atTop atTop :=
    tendsto_exp_atTop.comp (((tendsto_rpow_atTop hA).comp hlog_top).const_mul_atTop hC)
  filter_upwards [eventually_ge_atTop 2,
    hN_top.eventually (eventually_ge_atTop (max (N₀ : ℝ) 2))] with q hq2 hNbig col
  set N : ℕ := ⌈Real.exp (C * Real.log (q : ℝ) ^ A)⌉₊
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hN_ge_exp : Real.exp (C * Real.log (q : ℝ) ^ A) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_ge_N₀ : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) (hNbig.trans hN_ge_exp)
    exact_mod_cast this
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) (hNbig.trans hN_ge_exp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge : C * Real.log (q : ℝ) ^ A ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at this
  have hCe : c * C ^ e = 2 := by
    dsimp [C, A]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / c), one_div_mul_cancel he.ne',
      Real.rpow_one]
    field_simp [hc.ne']
  have hpow_ge : 2 * Real.log (q : ℝ) ≤ c * Real.log (N : ℝ) ^ e := by
    have h1 : (C * Real.log (q : ℝ) ^ A) ^ e ≤ Real.log (N : ℝ) ^ e :=
      Real.rpow_le_rpow (by positivity) hlogN_ge he.le
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hlogq_pos.le A),
      ← Real.rpow_mul hlogq_pos.le, show A * e = 1 by dsimp [A]; field_simp [he.ne'],
      Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    calc
      2 * Real.log (q : ℝ) = (c * C ^ e) * Real.log (q : ℝ) := by rw [hCe]
      _ = c * (C ^ e * Real.log (q : ℝ)) := by ring
      _ ≤ c * Real.log (N : ℝ) ^ e := h2
  have hexp_lt : Real.exp (-c * Real.log (N : ℝ) ^ e) < (q : ℝ)⁻¹ := by
    have hlt : -c * Real.log (N : ℝ) ^ e < -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-c * Real.log (N : ℝ) ^ e) < Real.exp (-Real.log (q : ℝ)) := Real.exp_lt_exp.mpr hlt
      _ = (q : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hq_pos]
  have hr_lt : (r k N : ℝ) < (N : ℝ) / (q : ℝ) := by
    calc
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ e) := hN₀ N hN_ge_N₀
      _ < (N : ℝ) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hN_pos
      _ = (N : ℝ) / (q : ℝ) := by rw [div_eq_mul_inv]
  exact monochromatic_of_r_lt hk (by omega) hr_lt col

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3.H2 := by
  intro h5 h6 k hk
  rcases eq_or_lt_of_le hk with rfl | hk6
  · exact vdw_of_stretched (by decide) h5
  · exact vdw_of_stretched (by omega) (h6 k hk6)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R1
