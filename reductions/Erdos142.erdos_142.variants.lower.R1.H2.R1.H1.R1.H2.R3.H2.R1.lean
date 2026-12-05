import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Quasipolynomial density to double-exponential van der Waerden reduction for k >= 6

Reduces the double-exponential multicolor van der Waerden bound on
`[1, ⌈exp (exp (B * (log q) ^ β))⌉₊]` (`0 < β < 1`) for all `k >= 6` to quasipolynomial
AP-free density bounds `r k N ≤ N * exp (-c * (log log N) ^ A)` (`1 < A`), split into
`k = 5` (`H1`) and `k >= 7` (`H2`), via exponent inversion `β = 1 / A` and color-class pigeonhole.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1

open Erdos142 Filter Real

/-- Quasipolynomial 6-AP-free extremal density bound. -/
def H1 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r 6 N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

/-- Quasipolynomial k-AP-free extremal density bound for all `k >= 7`. -/
def H2 : Prop :=
  ∀ k : ℕ, 7 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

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

lemma vdw_of_quasipoly {k : ℕ} (hk : 1 < k)
    (hdens : ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) :
    ∃ B β : ℝ, 0 < B ∧ 0 < β ∧ β < 1 ∧ ∀ᶠ q : ℕ in atTop,
      ∀ col : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 ⌈Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β))⌉₊ ∧
        col (a + i * d) = col a := by
  obtain ⟨A, c, hA1, hc, hN_ev⟩ := hdens
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
  have hA0 : 0 < A := by linarith
  let β : ℝ := 1 / A
  let B : ℝ := (2 / c) ^ β
  have hβ0 : 0 < β := one_div_pos.mpr hA0
  have hβ1 : β < 1 := (div_lt_one hA0).mpr hA1
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) β
  refine ⟨B, β, hB, hβ0, hβ1, ?_⟩
  have hlog_top : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hN_top : Tendsto (fun q : ℕ => Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β))) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_exp_atTop.comp (((tendsto_rpow_atTop hβ0).comp hlog_top).const_mul_atTop hB))
  filter_upwards [eventually_ge_atTop 2,
    hN_top.eventually (eventually_ge_atTop (max (N₀ : ℝ) 3))] with q hq2 hNbig col
  set N : ℕ := ⌈Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β))⌉₊
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hN_ge_exp : Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β)) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_ge_N₀ : N₀ ≤ N := by
    have : (N₀ : ℝ) ≤ (N : ℝ) := le_trans (le_max_left _ _) (hNbig.trans hN_ge_exp)
    exact_mod_cast this
  have hN_ge3 : (3 : ℝ) ≤ (N : ℝ) := le_trans (le_max_right _ _) (hNbig.trans hN_ge_exp)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge : Real.exp (B * Real.log (q : ℝ) ^ β) ≤ Real.log (N : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hN_ge_exp
    rwa [Real.log_exp] at this
  have hllN_ge : B * Real.log (q : ℝ) ^ β ≤ Real.log (Real.log (N : ℝ)) := by
    have := Real.log_le_log (Real.exp_pos _) hlogN_ge
    rwa [Real.log_exp] at this
  have hBA : c * B ^ A = 2 := by
    dsimp [B, β]
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 / c), one_div_mul_cancel hA0.ne',
      Real.rpow_one]
    field_simp [hc.ne']
  have hpow_ge : 2 * Real.log (q : ℝ) ≤ c * Real.log (Real.log (N : ℝ)) ^ A := by
    have h1 : (B * Real.log (q : ℝ) ^ β) ^ A ≤ Real.log (Real.log (N : ℝ)) ^ A :=
      Real.rpow_le_rpow (by positivity) hllN_ge hA0.le
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hlogq_pos.le β),
      ← Real.rpow_mul hlogq_pos.le, show β * A = 1 by dsimp [β]; field_simp [hA0.ne'],
      Real.rpow_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    calc
      2 * Real.log (q : ℝ) = (c * B ^ A) * Real.log (q : ℝ) := by rw [hBA]
      _ = c * (B ^ A * Real.log (q : ℝ)) := by ring
      _ ≤ c * Real.log (Real.log (N : ℝ)) ^ A := h2
  have hexp_lt : Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < (q : ℝ)⁻¹ := by
    have hlt : -c * Real.log (Real.log (N : ℝ)) ^ A < -Real.log (q : ℝ) := by linarith
    calc
      Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < Real.exp (-Real.log (q : ℝ)) :=
        Real.exp_lt_exp.mpr hlt
      _ = (q : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hq_pos]
  have hr_lt : (r k N : ℝ) < (N : ℝ) / (q : ℝ) := by
    calc
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := hN₀ N hN_ge_N₀
      _ < (N : ℝ) * (q : ℝ)⁻¹ := mul_lt_mul_of_pos_left hexp_lt hN_pos
      _ = (N : ℝ) / (q : ℝ) := by rw [div_eq_mul_inv]
  exact monochromatic_of_r_lt hk (by omega) hr_lt col

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro h6 h7 k hk
  rcases eq_or_lt_of_le hk with rfl | hk7
  · exact vdw_of_quasipoly (by decide) h6
  · exact vdw_of_quasipoly (by omega) (h7 k hk7)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R3_H2_R1
