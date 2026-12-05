import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3
import Mathlib

/-!
# Ternary Interval-Submultiplicative Reduction for Subexponential-Log 4-AP van der Waerden

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3.H1` into:

1. `H1` (interval covering submultiplicativity): `N ≤ q * M → r 4 N ≤ q * r 4 M`.
2. `H2` (ternary super-polylogarithmic saving): there exist `A > 1` and `c > 0` such that
   eventually `r 4 (3 ^ m) ≤ 3 ^ m * exp(-c * (log m)^A)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3

open Erdos142 Filter Real
open scoped Topology

/-- Interval covering submultiplicativity of `r 4`. -/
def H1 : Prop :=
  ∀ q M N : ℕ, N ≤ q * M → r 4 N ≤ q * r 4 M

/-- Super-polylogarithmic saving for 4-AP-free subsets at ternary scales `3 ^ m`. -/
def H2 : Prop :=
  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ m : ℕ in atTop,
    (r 4 (3 ^ m) : ℝ) ≤ (3 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A)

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
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold r Set.IsAPOfLengthFree.maxCard
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨N, ?_⟩
  rintro _ ⟨U, hU, -, rfl⟩
  simpa using Finset.card_le_card hU

private lemma mono_ap_of_mul_lt {k N q : ℕ} (hk : 2 ≤ k) (h1N : 1 ≤ N)
    (hlt : q * r k N < N) (col : ℕ → Fin q) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ col (a + i * d) = col a := by
  classical
  by_contra hno
  have hmaps : (Finset.Icc 1 N : Set ℕ).MapsTo col (Finset.univ : Finset (Fin q)) :=
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
  rw [hIcc] at hpart
  have hfib : ∀ c ∈ (Finset.univ : Finset (Fin q)),
      ((Finset.Icc 1 N).filter (fun x => col x = c)).card ≤ r k N := by
    intro c _
    apply card_le_r (Finset.filter_subset _ _)
    rw [apFree_iff (by omega : 1 < k)]
    rintro ⟨a, d, hd, hmem⟩
    have ha0 : a ∈ (Finset.Icc 1 N).filter (fun x => col x = c) := by
      have h := hmem 0 (by omega)
      simp only [zero_mul, add_zero, Finset.mem_coe] at h
      exact h
    have hca : col a = c := (Finset.mem_filter.mp ha0).2
    refine hno ⟨a, d, hd, fun i hi => ?_⟩
    have hmi := Finset.mem_filter.mp (Finset.mem_coe.mp (hmem i hi))
    exact ⟨hmi.1, hmi.2.trans hca.symm⟩
  have hle : N ≤ q * r k N := by
    calc
      N = ∑ c ∈ (Finset.univ : Finset (Fin q)),
            ((Finset.Icc 1 N).filter (fun x => col x = c)).card := hpart
      _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin q)), r k N := Finset.sum_le_sum hfib
      _ = q * r k N := by simp
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3.H1 := by
  intro h1 h2
  obtain ⟨A, c, hA, hc, hm_ev⟩ := h2
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hm_ev
  have hA0 : 0 < A := by linarith
  let c₁ : ℝ := c / (2 * (2 : ℝ) ^ A)
  have hc₁ : 0 < c₁ := by positivity
  have hN_ev : ∀ᶠ N : ℕ in atTop,
      (r 4 N : ℝ) ≤ (N : ℝ) * Real.exp (-c₁ * Real.log (Real.log (N : ℝ)) ^ A) := by
    have htend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
      (tendsto_rpow_atTop hA0).comp
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    let m₀ : ℕ := max M₀ 4
    filter_upwards [eventually_ge_atTop (3 ^ m₀),
      htend.eventually_ge_atTop (Real.log 3 / c₁)] with N hN_pow hN_large
    have hN_pos : 0 < N := lt_of_lt_of_le (by positivity) hN_pow
    let m : ℕ := Nat.log 3 N
    have hm_ge_m0 : m₀ ≤ m := Nat.le_log_of_pow_le (by norm_num : 1 < 3) hN_pow
    have hm_ge_M0 : M₀ ≤ m := (le_max_left M₀ 4).trans hm_ge_m0
    have hm_ge_4 : 4 ≤ m := (le_max_right M₀ 4).trans hm_ge_m0
    have hm_r4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_4
    have h3m_le : 3 ^ m ≤ N := Nat.pow_log_le_self 3 hN_pos.ne'
    have hN_lt : N < 3 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 3) N
    have hN_le_3 : N ≤ 3 * 3 ^ m := by
      have heq : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
    have hr_sub : (r 4 N : ℝ) ≤ 3 * (r 4 (3 ^ m) : ℝ) := by
      exact_mod_cast h1 3 (3 ^ m) N hN_le_3
    have hr_tern : (r 4 (3 ^ m) : ℝ) ≤ (3 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A) :=
      hM₀ m hm_ge_M0
    have h3m_r : (3 : ℝ) ^ m ≤ (N : ℝ) := by exact_mod_cast h3m_le
    have hN_ge_81 : (81 : ℝ) ≤ (N : ℝ) := by
      have h81 : 81 ≤ 3 ^ m := by
        calc 81 = 3 ^ 4 := by norm_num
          _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm_ge_4
      exact_mod_cast h81.trans h3m_le
    have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
      have hexp1 : Real.exp 1 < (N : ℝ) :=
        lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hN_ge_81
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
    have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
    have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
    have hlog3_le : Real.log 3 ≤ 2 := by
      have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) hexp2
    have hlogN_le_sq : Real.log (N : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hN_le_2m : N ≤ 3 ^ (2 * m) :=
        hN_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hl := Real.log_le_log (by positivity) (by exact_mod_cast hN_le_2m : (N : ℝ) ≤ (3 : ℝ) ^ (2 * m))
      rw [Real.log_pow] at hl
      push_cast at hl
      nlinarith
    have hll_le : Real.log (Real.log (N : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
      have hl := Real.log_le_log hlogN_pos hlogN_le_sq
      rw [Real.log_pow] at hl
      push_cast at hl
      linarith
    have hrpow_le : (Real.log (Real.log (N : ℝ)) / 2) ^ A ≤ Real.log (m : ℝ) ^ A :=
      Real.rpow_le_rpow (by positivity) (by linarith) hA0.le
    rw [Real.div_rpow hllN_pos.le (by norm_num) A] at hrpow_le
    have habsorb : Real.log 3 ≤ Real.log (Real.log (N : ℝ)) ^ A * c₁ :=
      (div_le_iff₀ hc₁).mp hN_large
    have hexp_bound : 3 * Real.exp (-c * Real.log (m : ℝ) ^ A) ≤
        Real.exp (-c₁ * Real.log (Real.log (N : ℝ)) ^ A) := by
      have h3eq : (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      have hmul := mul_le_mul_of_nonneg_left hrpow_le hc.le
      have heq : c * (Real.log (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ A) =
          2 * c₁ * Real.log (Real.log (N : ℝ)) ^ A := by dsimp [c₁]; ring
      calc
        3 * Real.exp (-c * Real.log (m : ℝ) ^ A)
          = Real.exp (Real.log 3) * Real.exp (-c * Real.log (m : ℝ) ^ A) := by rw [← h3eq]
        _ = Real.exp (Real.log 3 + (-c * Real.log (m : ℝ) ^ A)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (-c₁ * Real.log (Real.log (N : ℝ)) ^ A) :=
            Real.exp_le_exp.mpr (by linarith)
    calc
      (r 4 N : ℝ) ≤ 3 * (r 4 (3 ^ m) : ℝ) := hr_sub
      _ ≤ 3 * ((3 : ℝ) ^ m * Real.exp (-c * Real.log (m : ℝ) ^ A)) :=
          mul_le_mul_of_nonneg_left hr_tern (by norm_num)
      _ ≤ 3 * ((N : ℝ) * Real.exp (-c * Real.log (m : ℝ) ^ A)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h3m_r (Real.exp_nonneg _)) (by norm_num)
      _ = (N : ℝ) * (3 * Real.exp (-c * Real.log (m : ℝ) ^ A)) := by ring
      _ ≤ (N : ℝ) * Real.exp (-c₁ * Real.log (Real.log (N : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hexp_bound (by positivity)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hN_ev
  let β : ℝ := 1 / A
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := (div_lt_one hA0).mpr hA
  let B : ℝ := (2 / c₁) ^ β
  have hB : 0 < B := Real.rpow_pos_of_pos (by positivity) β
  refine ⟨B, β, hB, hβ0, hβ1, ?_⟩
  have htend_q : Tendsto (fun q : ℕ => Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β)))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_exp_atTop.comp
      (((tendsto_rpow_atTop hβ0).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hB))
  filter_upwards [eventually_ge_atTop 3,
    htend_q.eventually_ge_atTop (max (N₀ : ℝ) 8)] with q hq3 hq_big col
  let X : ℝ := Real.exp (Real.exp (B * Real.log (q : ℝ) ^ β))
  let N : ℕ := ⌈X⌉₊
  have hX_le_N : X ≤ (N : ℝ) := Nat.le_ceil X
  have hN0_r : (N₀ : ℝ) ≤ (N : ℝ) := (le_max_left (N₀ : ℝ) 8).trans (hq_big.trans hX_le_N)
  have hN0 : N₀ ≤ N := by exact_mod_cast hN0_r
  have h8_N : (8 : ℝ) ≤ (N : ℝ) := (le_max_right (N₀ : ℝ) 8).trans (hq_big.trans hX_le_N)
  have h1N : 1 ≤ N := by
    have : 8 ≤ N := by exact_mod_cast h8_N
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hq_r3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_gt1 : 1 < Real.log (q : ℝ) := by
    have hexp1 : Real.exp 1 < (q : ℝ) :=
      lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hq_r3
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hllN_ge : B * Real.log (q : ℝ) ^ β ≤ Real.log (Real.log (N : ℝ)) := by
    have hl1 : Real.exp (B * Real.log (q : ℝ) ^ β) ≤ Real.log (N : ℝ) := by
      simpa [X, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hX_le_N
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hl1
  have hrpow_ge : (B * Real.log (q : ℝ) ^ β) ^ A ≤ Real.log (Real.log (N : ℝ)) ^ A :=
    Real.rpow_le_rpow (by positivity) hllN_ge hA0.le
  have hBA : (B * Real.log (q : ℝ) ^ β) ^ A = (2 / c₁) * Real.log (q : ℝ) := by
    rw [Real.mul_rpow hB.le (by positivity)]
    have h1A : β * A = 1 := one_div_mul_cancel hA0.ne'
    have hB_pow : B ^ A = 2 / c₁ := by
      dsimp [B]; rw [← Real.rpow_mul (by positivity), h1A, Real.rpow_one]
    have hL_pow : (Real.log (q : ℝ) ^ β) ^ A = Real.log (q : ℝ) := by
      rw [← Real.rpow_mul hlogq_pos.le, h1A, Real.rpow_one]
    rw [hB_pow, hL_pow]
  have h2logq : 2 * Real.log (q : ℝ) ≤ c₁ * Real.log (Real.log (N : ℝ)) ^ A := by
    have hm := mul_le_mul_of_nonneg_left hrpow_ge hc₁.le
    rw [hBA] at hm
    have hcan : c₁ * (2 / c₁ * Real.log (q : ℝ)) = 2 * Real.log (q : ℝ) := by
      field_simp [hc₁.ne']
    linarith
  have hrN : (r 4 N : ℝ) ≤ (N : ℝ) * Real.exp (-c₁ * Real.log (Real.log (N : ℝ)) ^ A) :=
    hN₀ N hN0
  have hexp_lt : Real.exp (-c₁ * Real.log (Real.log (N : ℝ)) ^ A) < (q : ℝ)⁻¹ := by
    rw [← Real.exp_log hq_pos, ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hmul_lt_r : (q : ℝ) * (r 4 N : ℝ) < (N : ℝ) := by
    have hlt1 : (r 4 N : ℝ) < (N : ℝ) * (q : ℝ)⁻¹ :=
      hrN.trans_lt (mul_lt_mul_of_pos_left hexp_lt hN_pos)
    have hlt2 := mul_lt_mul_of_pos_left hlt1 hq_pos
    have hcan : (q : ℝ) * ((N : ℝ) * (q : ℝ)⁻¹) = (N : ℝ) := by field_simp [hq_pos.ne']
    linarith
  have hmul_lt : q * r 4 N < N := by exact_mod_cast hmul_lt_r
  exact mono_ap_of_mul_lt (by norm_num) h1N hmul_lt col

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R3_H1_R3
