import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6
import Mathlib

/-!
# Quasipolynomial density-increment reduction for base-four summability

This reduction reduces `Erdos142.erdos_142.variants.lower.R6.H2` (summability of `r_k(4^j) / 4^j`
for every `k ≥ 4`) to two finite single-step multiplicative density-increment hypotheses:
`H1` for `k = 4` (quadratic uniformity regime) and `H2` for `k ≥ 5` (higher-order regime).

Inside `main`, we unconditionally prove:
1. Pullback of `k`-AP-freeness along any injective arithmetic progression `j ↦ a + d * j`.
2. A well-founded density-increment descent converting any single-step quasipolynomial
   multiplicative boost into the global quasipolynomial upper bound
   `r_k(N) / N ≤ 2 * exp (-c * (log N)^(1 / (B + 1)))`.
3. Summability of stretched-exponential decay `exp (-c * j^ε)` via the Taylor lower bound
   `x^m / m! ≤ exp x`, yielding `Summable (fun j => r k (4^j) / 4^j)`.
-/

-- Reduction Erdos142.erdos_142.variants.lower.R6.H2.R2 of step Erdos142.erdos_142.variants.lower.R6.H2
-- Credit: @jessecandido

namespace OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2

open Erdos142 Filter Real

/-- Single-step quasipolynomial multiplicative density increment for 4-AP-free subsets of `[1, N]`. -/
def H1 : Prop :=
  ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      Real.exp (A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) * Real.exp (-A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

/-- Single-step quasipolynomial multiplicative density increment for k-AP-free subsets (`k ≥ 5`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
        (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        Real.exp (A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) * Real.exp (-A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

lemma apFree_pullback {k a d M : ℕ} {S : Finset ℕ} (hk : 1 < k) (hd : 0 < d)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  rw [OMA.R_Erdos142_erdos_142_variants_lower_R6.apFree_iff hk] at hfree ⊢
  rintro ⟨u, v, hv, hmem⟩
  apply hfree
  refine ⟨a + d * u, d * v, Nat.mul_pos hd hv, ?_⟩
  intro i hi
  have hj : u + i * v ∈ (Finset.Icc 1 M).filter (fun j => a + d * j ∈ S) := by
    simpa using hmem i hi
  have hS : a + d * (u + i * v) ∈ S := (Finset.mem_filter.mp hj).2
  have heq : a + d * u + i * (d * v) = a + d * (u + i * v) := by ring
  rw [heq]
  exact hS

lemma descent_impossible {k : ℕ} (hk : 1 < k) {A B c0 : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hc0 : 0 < c0)
    (hstep : ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      Real.exp (A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) * Real.exp (-A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)) :
    ∀ t : ℕ, ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      ⌊Real.log (2 * (N : ℝ) / (S.card : ℝ)) / Real.log (1 + c0)⌋₊ ≤ t →
      ((t : ℝ) + 1) * A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B + Real.log 2 ≤
        Real.log (N : ℝ) →
      False := by
  have hδ_pos : 0 < Real.log (1 + c0) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro t
  induction t with
  | zero =>
    intro N S hN hS hfree hpos ht hlogN
    let p : ℝ := Real.log (2 * (N : ℝ) / (S.card : ℝ))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
    have hSleN : (S.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
    have h2le : (2 : ℝ) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
      rw [le_div_iff₀ hSpos]
      linarith
    have hp_ge : Real.log 2 ≤ p := Real.log_le_log (by norm_num) h2le
    have hp_pos : 0 < p := lt_of_lt_of_le hlog2_pos hp_ge
    have hpow_nonneg : 0 ≤ p ^ B := Real.rpow_nonneg hp_pos.le B
    have hexp_le : Real.exp (A * p ^ B) ≤ (N : ℝ) := by
      rw [← Real.le_log_iff_exp_le hNpos]
      simp only [Nat.cast_zero, zero_add, one_mul] at hlogN
      linarith
    obtain ⟨a, d, M, hd, hM1, -, -, hcard⟩ := hstep N S hN hS hfree hpos hexp_le
    let U : Finset ℕ := (Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hUpos_R : (0 : ℝ) < (U.card : ℝ) := by
      have h1 : (0 : ℝ) < (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) := by positivity
      exact lt_of_lt_of_le h1 hcard
    have hUleM : (U.card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Nat.card_Icc 1 M)
    have h2le' : (2 : ℝ) ≤ 2 * (M : ℝ) / (U.card : ℝ) := by
      rw [le_div_iff₀ hUpos_R]
      linarith
    have hp'_ge : Real.log 2 ≤ Real.log (2 * (M : ℝ) / (U.card : ℝ)) :=
      Real.log_le_log (by norm_num) h2le'
    have hratio : 2 * (M : ℝ) / (U.card : ℝ) ≤ (2 * (N : ℝ) / (S.card : ℝ)) / (1 + c0) := by
      rw [div_le_div_iff₀ hUpos_R (by linarith : (0 : ℝ) < 1 + c0)]
      have h1 : (1 + c0) * (S.card : ℝ) * (M : ℝ) ≤ (U.card : ℝ) * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hcard hNpos.le
        have heq : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) * (N : ℝ) =
            (1 + c0) * (S.card : ℝ) * (M : ℝ) := by
          field_simp [hNpos.ne']
        linarith
      have hdiv : (2 * (N : ℝ) / (S.card : ℝ)) * (U.card : ℝ) * (S.card : ℝ) =
          2 * (N : ℝ) * (U.card : ℝ) := by
        field_simp [hSpos.ne']
      nlinarith
    have hp'_le : Real.log (2 * (M : ℝ) / (U.card : ℝ)) ≤ p - Real.log (1 + c0) := by
      have hlog_le := Real.log_le_log (by positivity) hratio
      rw [Real.log_div (by positivity) (by linarith : (1 + c0 : ℝ) ≠ 0)] at hlog_le
      exact hlog_le
    have hp_lt_δ : p < Real.log (1 + c0) := by
      have hfl : ⌊p / Real.log (1 + c0)⌋₊ = 0 := Nat.le_zero.mp ht
      have hlt1 : p / Real.log (1 + c0) < 1 := by
        by_contra hge1
        have h1 : (1 : ℝ) ≤ p / Real.log (1 + c0) := not_lt.mp hge1
        have h2 : 1 ≤ ⌊p / Real.log (1 + c0)⌋₊ := Nat.le_floor (by simpa using h1)
        omega
      exact (div_lt_one hδ_pos).mp hlt1
    linarith
  | succ t ih =>
    intro N S hN hS hfree hpos ht hlogN
    let p : ℝ := Real.log (2 * (N : ℝ) / (S.card : ℝ))
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
    have hSleN : (S.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
    have h2le : (2 : ℝ) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
      rw [le_div_iff₀ hSpos]
      linarith
    have hp_ge : Real.log 2 ≤ p := Real.log_le_log (by norm_num) h2le
    have hp_pos : 0 < p := lt_of_lt_of_le hlog2_pos hp_ge
    have hpow_nonneg : 0 ≤ p ^ B := Real.rpow_nonneg hp_pos.le B
    have hAp_nonneg : 0 ≤ A * p ^ B := mul_nonneg (by linarith) hpow_nonneg
    have hlogN' : (((t : ℝ) + 1) + 1) * A * p ^ B + Real.log 2 ≤ Real.log (N : ℝ) := by
      have hcast : ((Nat.succ t : ℕ) : ℝ) + 1 = ((t : ℝ) + 1) + 1 := by push_cast; ring
      simpa only [hcast, p] using hlogN
    have hexp_le : Real.exp (A * p ^ B) ≤ (N : ℝ) := by
      rw [← Real.le_log_iff_exp_le hNpos]
      have ht_nonneg : 0 ≤ ((t : ℝ) + 1) * (A * p ^ B) := mul_nonneg (by positivity) hAp_nonneg
      nlinarith
    obtain ⟨a, d, M, hd, hM1, -, hM_len, hcard⟩ := hstep N S hN hS hfree hpos hexp_le
    let U : Finset ℕ := (Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)
    have hUsub : U ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
    have hUfree : (U : Set ℕ).IsAPOfLengthFree k := apFree_pullback hk hd hfree
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hUpos_R : (0 : ℝ) < (U.card : ℝ) := by
      have h1 : (0 : ℝ) < (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) := by positivity
      exact lt_of_lt_of_le h1 hcard
    have hUpos : 0 < U.card := by exact_mod_cast hUpos_R
    have hUleM : (U.card : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (Finset.card_le_card hUsub).trans_eq (Nat.card_Icc 1 M)
    let p' : ℝ := Real.log (2 * (M : ℝ) / (U.card : ℝ))
    have h2le' : (2 : ℝ) ≤ 2 * (M : ℝ) / (U.card : ℝ) := by
      rw [le_div_iff₀ hUpos_R]
      linarith
    have hp'_ge : Real.log 2 ≤ p' := Real.log_le_log (by norm_num) h2le'
    have hp'_pos : 0 < p' := lt_of_lt_of_le hlog2_pos hp'_ge
    have hratio : 2 * (M : ℝ) / (U.card : ℝ) ≤ (2 * (N : ℝ) / (S.card : ℝ)) / (1 + c0) := by
      rw [div_le_div_iff₀ hUpos_R (by linarith : (0 : ℝ) < 1 + c0)]
      have h1 : (1 + c0) * (S.card : ℝ) * (M : ℝ) ≤ (U.card : ℝ) * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hcard hNpos.le
        have heq : (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) * (N : ℝ) =
            (1 + c0) * (S.card : ℝ) * (M : ℝ) := by
          field_simp [hNpos.ne']
        linarith
      have hdiv : (2 * (N : ℝ) / (S.card : ℝ)) * (U.card : ℝ) * (S.card : ℝ) =
          2 * (N : ℝ) * (U.card : ℝ) := by
        field_simp [hSpos.ne']
      nlinarith
    have hp'_le : p' ≤ p - Real.log (1 + c0) := by
      have hlog_le := Real.log_le_log (by positivity) hratio
      rw [Real.log_div (by positivity) (by linarith : (1 + c0 : ℝ) ≠ 0)] at hlog_le
      exact hlog_le
    have hlogM_ge : Real.log (N : ℝ) - A * p ^ B ≤ Real.log (M : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hM_len
      rw [Real.log_mul hNpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hp'_pow_le : p' ^ B ≤ p ^ B :=
      Real.rpow_le_rpow hp'_pos.le (by linarith) (by linarith)
    have hlogM_inv : ((t : ℝ) + 1) * A * p' ^ B + Real.log 2 ≤ Real.log (M : ℝ) := by
      have h1 : ((t : ℝ) + 1) * A * p' ^ B ≤ ((t : ℝ) + 1) * A * p ^ B :=
        mul_le_mul_of_nonneg_left hp'_pow_le (by positivity)
      linarith
    have hM2 : 2 ≤ M := by
      have h1 : Real.log 2 ≤ Real.log (M : ℝ) := by
        have hnn : 0 ≤ ((t : ℝ) + 1) * A * p' ^ B :=
          mul_nonneg (by positivity) (Real.rpow_nonneg hp'_pos.le B)
        linarith
      have h2 : (2 : ℝ) ≤ (M : ℝ) := (Real.log_le_log_iff (by norm_num) hMpos).mp h1
      exact_mod_cast h2
    have ht' : ⌊p' / Real.log (1 + c0)⌋₊ ≤ t := by
      have hp_lt : p / Real.log (1 + c0) < (t : ℝ) + 2 := by
        have hlt := Nat.lt_floor_add_one (p / Real.log (1 + c0))
        have hle : (⌊p / Real.log (1 + c0)⌋₊ : ℝ) ≤ (t : ℝ) + 1 := by
          have h1 : (⌊p / Real.log (1 + c0)⌋₊ : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show ⌊p / Real.log (1 + c0)⌋₊ ≤ t + 1 from ht)
          push_cast at h1
          exact h1
        linarith
      have hp'_lt : p' / Real.log (1 + c0) < (t : ℝ) + 1 := by
        have hdiv : p' / Real.log (1 + c0) ≤ p / Real.log (1 + c0) - 1 := by
          have hsplit_div : p / Real.log (1 + c0) =
              (p - Real.log (1 + c0)) / Real.log (1 + c0) + 1 := by
            field_simp [hδ_pos.ne']
            ring
          rw [sub_eq_iff_eq_add.mpr hsplit_div]
          linarith [div_le_div_of_nonneg_right hp'_le hδ_pos.le]
        linarith
      have hlt_nat : ⌊p' / Real.log (1 + c0)⌋₊ < t + 1 := by
        refine (Nat.floor_lt (by positivity)).mpr ?_
        push_cast
        exact hp'_lt
      omega
    exact ih M U hM2 hUsub hUfree hUpos ht' hlogM_inv

lemma quasipoly_bound_of_step {k : ℕ} (hk : 1 < k) {A B c0 : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hc0 : 0 < c0)
    (hstep : ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      Real.exp (A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) * Real.exp (-A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      (r k N : ℝ) / (N : ℝ) ≤ 2 * Real.exp (-c * Real.log (N : ℝ) ^ (1 / (B + 1))) := by
  have hδ_pos : 0 < Real.log (1 + c0) := Real.log_pos (by linarith)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := A * (1 / Real.log (1 + c0) + 1 / Real.log 2) +
    Real.log 2 / (Real.log 2) ^ (B + 1)
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 < (Real.log 2) ^ (B + 1) := Real.rpow_pos_of_pos hlog2_pos (B + 1)
    positivity
  let c : ℝ := (1 / K) ^ (1 / (B + 1))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨c, hc_pos, ?_⟩
  intro N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨S, hS, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R6.exists_maximizer hk N
  rw [hcard]
  by_cases hS0 : S.card = 0
  · simp only [hS0, Nat.cast_zero, zero_div]
    positivity
  have hpos : 0 < S.card := Nat.pos_of_ne_zero hS0
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  let p : ℝ := Real.log (2 * (N : ℝ) / (S.card : ℝ))
  have hSleN : (S.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)
  have h2le : (2 : ℝ) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hSpos]
    linarith
  have hp_ge : Real.log 2 ≤ p := Real.log_le_log (by norm_num) h2le
  have hp_pos : 0 < p := lt_of_lt_of_le hlog2_pos hp_ge
  let t : ℕ := ⌊p / Real.log (1 + c0)⌋₊
  have hlogN_lt : Real.log (N : ℝ) < ((t : ℝ) + 1) * A * p ^ B + Real.log 2 := by
    by_contra hge
    exact descent_impossible hk hA hB hc0 hstep t N S hN hS hfree hpos le_rfl (not_lt.mp hge)
  have ht_le : (t : ℝ) ≤ p / Real.log (1 + c0) := Nat.floor_le (by positivity)
  have h1_le : (1 : ℝ) ≤ p / Real.log 2 := (one_le_div hlog2_pos).mpr hp_ge
  have ht1_le : (t : ℝ) + 1 ≤ (1 / Real.log (1 + c0) + 1 / Real.log 2) * p := by
    have hsum : (1 / Real.log (1 + c0) + 1 / Real.log 2) * p =
        p / Real.log (1 + c0) + p / Real.log 2 := by ring
    linarith
  have hp_mul : p * p ^ B = p ^ (B + 1) := by
    rw [mul_comm, Real.rpow_add_one hp_pos.ne']
  have hterm1 : ((t : ℝ) + 1) * A * p ^ B ≤
      A * (1 / Real.log (1 + c0) + 1 / Real.log 2) * p ^ (B + 1) := by
    have hpow_nn : 0 ≤ p ^ B := Real.rpow_nonneg hp_pos.le B
    have hmul := mul_le_mul_of_nonneg_right ht1_le (mul_nonneg (by linarith : 0 ≤ A) hpow_nn)
    have hlhs : ((t : ℝ) + 1) * (A * p ^ B) = ((t : ℝ) + 1) * A * p ^ B := by ring
    have hrhs : (1 / Real.log (1 + c0) + 1 / Real.log 2) * p * (A * p ^ B) =
        A * (1 / Real.log (1 + c0) + 1 / Real.log 2) * p ^ (B + 1) := by
      calc
        (1 / Real.log (1 + c0) + 1 / Real.log 2) * p * (A * p ^ B)
            = A * (1 / Real.log (1 + c0) + 1 / Real.log 2) * (p * p ^ B) := by ring
        _ = A * (1 / Real.log (1 + c0) + 1 / Real.log 2) * p ^ (B + 1) := by rw [hp_mul]
    linarith
  have hterm2 : Real.log 2 ≤ (Real.log 2 / (Real.log 2) ^ (B + 1)) * p ^ (B + 1) := by
    have hpow_le : (Real.log 2) ^ (B + 1) ≤ p ^ (B + 1) :=
      Real.rpow_le_rpow hlog2_pos.le hp_ge (by linarith)
    have hpow_pos : 0 < (Real.log 2) ^ (B + 1) := Real.rpow_pos_of_pos hlog2_pos (B + 1)
    rw [div_mul_eq_mul_div, le_div_iff₀ hpow_pos]
    exact mul_le_mul_of_nonneg_left hpow_le hlog2_pos.le
  have hlogN_le : Real.log (N : ℝ) ≤ K * p ^ (B + 1) := by
    dsimp [K]
    linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hdiv_le : Real.log (N : ℝ) / K ≤ p ^ (B + 1) := (div_le_iff₀ hK_pos).mpr (by linarith)
  have hcp_le : c * Real.log (N : ℝ) ^ (1 / (B + 1)) ≤ p := by
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le (by positivity : 0 ≤ 1 / (B + 1))
    have hB1 : B + 1 ≠ 0 := by linarith
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hB1, Real.rpow_one] at hrpow
    have hsplit : (Real.log (N : ℝ) / K) ^ (1 / (B + 1)) =
        c * Real.log (N : ℝ) ^ (1 / (B + 1)) := by
      dsimp [c]
      rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by positivity) hlogN_nn, ← one_div]
    linarith
  have hexp_bound : Real.exp (-p) ≤ Real.exp (-c * Real.log (N : ℝ) ^ (1 / (B + 1))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_p : Real.exp (-p) = (S.card : ℝ) / (2 * (N : ℝ)) := by
    dsimp [p]
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  rw [hexp_p] at hexp_bound
  have hfinal : (S.card : ℝ) / (N : ℝ) = 2 * ((S.card : ℝ) / (2 * (N : ℝ))) := by ring
  rw [hfinal]
  linarith

lemma summable_exp_neg_rpow {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Summable (fun j : ℕ => Real.exp (-c * (j : ℝ) ^ ε)) := by
  let m : ℕ := ⌈2 / ε⌉₊ + 1
  have hm_ge : 2 / ε ≤ (m : ℝ) := by
    have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / ε⌉₊ : ℝ) ≤ (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact h1.trans h2
  have hmε : (2 : ℝ) ≤ (m : ℝ) * ε := by
    have := (div_le_iff₀ hε).mp hm_ge
    linarith
  let C : ℝ := (m.factorial : ℝ) / c ^ m
  have hsum_inv : Summable (fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hshift : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹) :=
      (summable_nat_add_iff 1).mpr hbase
    exact hshift.mul_left C
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_) hsum_inv
  have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
  have hjpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hj1
  let x : ℝ := c * ((j + 1 : ℕ) : ℝ) ^ ε
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have htaylor : x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_nn m
  have hj2_le : ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ (((j + 1 : ℕ) : ℝ) ^ ε) ^ m := by
    rw [← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) ^ ε) m, ← Real.rpow_mul hjpos.le,
      ← Real.rpow_natCast ((j + 1 : ℕ) : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hj1 (by push_cast; linarith)
  have hxm_ge : c ^ m * ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) ≤ x ^ m := by
    dsimp [x]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hj2_le (by positivity)
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hlow : c ^ m * ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) / (m.factorial : ℝ) ≤ Real.exp x :=
    (div_le_div_of_nonneg_right hxm_ge hfac_pos.le).trans htaylor
  have hlow_pos : 0 < c ^ m * ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) / (m.factorial : ℝ) := by positivity
  have hinv := inv_anti₀ hlow_pos hlow
  have heq_lhs : Real.exp (-c * ((j + 1 : ℕ) : ℝ) ^ ε) = (Real.exp x)⁻¹ := by
    dsimp [x]
    rw [show -c * ((j + 1 : ℕ) : ℝ) ^ ε = -(c * ((j + 1 : ℕ) : ℝ) ^ ε) by ring, Real.exp_neg]
  have heq_rhs : (c ^ m * ((j + 1 : ℕ) : ℝ) ^ (2 : ℕ) / (m.factorial : ℝ))⁻¹ =
      C * (((j + 1 : ℕ) : ℝ) ^ (2 : ℕ))⁻¹ := by
    dsimp [C]
    field_simp [hfac_pos.ne', (pow_pos hc m).ne', (pow_pos hjpos 2).ne']
  rw [heq_lhs, ← heq_rhs]
  exact hinv

lemma summable_of_step {k : ℕ} (hk : 1 < k) {A B c0 : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hc0 : 0 < c0)
    (hstep : ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      Real.exp (A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) * Real.exp (-A * Real.log (2 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)) :
    Summable (fun j : ℕ ↦ (r k (4 ^ j) : ℝ) / (4 : ℝ) ^ j) := by
  obtain ⟨c, hc, hbound⟩ := quasipoly_bound_of_step hk hA hB hc0 hstep
  let ε : ℝ := 1 / (B + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let c' : ℝ := c * (Real.log 4) ^ ε
  have hc' : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos hlog4_pos ε)
  have hdom : Summable (fun j : ℕ => 2 * Real.exp (-c' * ((j + 1 : ℕ) : ℝ) ^ ε)) :=
    ((summable_nat_add_iff 1).mpr (summable_exp_neg_rpow hc' hε)).mul_left 2
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hdom
  have h4ge2 : 2 ≤ 4 ^ (j + 1) := by
    have h1 : 4 ^ 1 ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos j)
    omega
  have hb := hbound (4 ^ (j + 1)) h4ge2
  have hcast4 : ((4 ^ (j + 1) : ℕ) : ℝ) = (4 : ℝ) ^ (j + 1) := by push_cast; rfl
  rw [hcast4] at hb
  have hlog4j : Real.log ((4 : ℝ) ^ (j + 1)) = ((j + 1 : ℕ) : ℝ) * Real.log 4 := by
    rw [Real.log_pow]
  rw [hlog4j, Real.mul_rpow (Nat.cast_nonneg _) hlog4_pos.le] at hb
  have hexp_eq : -c * (((j + 1 : ℕ) : ℝ) ^ ε * (Real.log 4) ^ ε) =
      -c' * ((j + 1 : ℕ) : ℝ) ^ ε := by
    dsimp [c']
    ring
  simpa only [ε, hexp_eq] using hb

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R6.H2 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hlt
  · obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := h4
    exact summable_of_step (by omega) hA hB hc0 hstep
  · obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := h5 k (by omega)
    exact summable_of_step (by omega) hA hB hc0 hstep

end OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R2
