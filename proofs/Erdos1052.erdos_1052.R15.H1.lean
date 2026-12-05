import OMAReductions.R_Erdos1052_erdos_1052_R15
import Mathlib

namespace A9E1052

open Finset

theorem tele (N : ℕ) (hN : 7 ≤ N) :
    ∏ n ∈ Finset.Ico 7 N, (1 + 1 / ((n : ℚ) ^ 2 - 1)) = 7 * ((N : ℚ) - 1) / (6 * N) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, ih]
    have h7 : (7 : ℚ) ≤ N := by exact_mod_cast hN
    have h1 : (N : ℚ) ^ 2 - 1 ≠ 0 := by nlinarith
    have h2 : (N : ℚ) ≠ 0 := by linarith
    have h3 : ((N : ℚ) + 1) ≠ 0 := by linarith
    have h4 : ((N : ℚ) - 1) ≠ 0 := by linarith
    push_cast
    field_simp
    ring

theorem partA (R : Finset ℕ) (e : ℕ → ℕ) (hR : ∀ q ∈ R, q.Prime ∧ 7 ≤ q ∧ 2 ≤ e q) :
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 6 / 5 := by
  set N := R.sup id + 1 with hN
  have hsub : R ⊆ Finset.Ico 7 (max N 7) := by
    intro q hq
    rw [Finset.mem_Ico]
    refine ⟨(hR q hq).2.1, ?_⟩
    have : q ≤ R.sup id := Finset.le_sup (f := id) hq
    omega
  have hM7 : 7 ≤ max N 7 := le_max_right _ _
  calc ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ))
      ≤ ∏ q ∈ R, (1 + 1 / ((q : ℚ) ^ 2 - 1)) := by
        apply Finset.prod_le_prod
        · intro q _
          positivity
        · intro q hq
          obtain ⟨_, h7, he⟩ := hR q hq
          have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast h7
          have hpos : (0 : ℚ) < (q : ℚ) ^ 2 - 1 := by nlinarith
          have hle : (q : ℚ) ^ 2 - 1 ≤ ((q ^ e q : ℕ) : ℚ) := by
            have h1 : q ^ 2 ≤ q ^ e q := Nat.pow_le_pow_right (by omega) he
            have h2 : ((q ^ 2 : ℕ) : ℚ) ≤ ((q ^ e q : ℕ) : ℚ) := by exact_mod_cast h1
            have h3 : ((q ^ 2 : ℕ) : ℚ) = (q : ℚ) ^ 2 := by push_cast; ring
            linarith
          have := one_div_le_one_div_of_le hpos hle
          linarith
    _ ≤ ∏ n ∈ Finset.Ico 7 (max N 7), (1 + 1 / ((n : ℚ) ^ 2 - 1)) := by
        apply Finset.prod_le_prod_of_subset_of_one_le hsub
        · intro q hq
          have hq7 : (7 : ℚ) ≤ q := by exact_mod_cast (hR q hq).2.1
          have hpos : (0 : ℚ) < (q : ℚ) ^ 2 - 1 := by nlinarith
          have := one_div_pos.mpr hpos
          linarith
        · intro n hn _
          rw [Finset.mem_Ico] at hn
          have hq7 : (7 : ℚ) ≤ n := by exact_mod_cast hn.1
          have hpos : (0 : ℚ) < (n : ℚ) ^ 2 - 1 := by nlinarith
          have := one_div_pos.mpr hpos
          linarith
    _ = 7 * (((max N 7 : ℕ) : ℚ) - 1) / (6 * ((max N 7 : ℕ) : ℚ)) := tele _ hM7
    _ ≤ 6 / 5 := by
        have h7 : (7 : ℚ) ≤ ((max N 7 : ℕ) : ℚ) := by exact_mod_cast hM7
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

def ell (p : ℕ) : ℕ :=
  if p = 7 then 3 else if p = 31 then 5 else if p = 43 then 2 else if p = 67 then 2 else
  if p = 103 then 3 else if p = 127 then 7 else if p = 151 then 3 else if p = 163 then 2 else 1

theorem one_le_ell (p : ℕ) : 1 ≤ ell p := by
  unfold ell
  split_ifs <;> norm_num

theorem ell_le (p : ℕ) (hp : p % 6 = 1) : ell p ≤ (1 + p).factorization 2 := by
  have key : ∀ k, 2 ^ k ∣ 1 + p → k ≤ (1 + p).factorization 2 := fun k hk =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hk
  unfold ell
  split_ifs <;> (try subst_vars) <;> apply key <;>
    first | (rw [pow_one]; exact Nat.dvd_of_mod_eq_zero (by omega)) | norm_num

def w (p : ℕ) : ℚ := if p < 200 then max 1 ((1 + 1 / (p : ℚ)) / (201 / 200) ^ ell p) else 1

theorem w_ge (p : ℕ) : 1 ≤ w p := by
  unfold w
  split_ifs
  · exact le_max_left _ _
  · exact le_refl _

theorem factor (p : ℕ) (h7 : 7 ≤ p) (hp6 : p % 6 = 1) :
    1 + 1 / (p : ℚ) ≤ w p * (201 / 200) ^ ((1 + p).factorization 2) := by
  have hl := ell_le p hp6
  have hc1 : 1 ≤ (1 + p).factorization 2 := le_trans (one_le_ell p) hl
  have hr : (1 : ℚ) ≤ 201 / 200 := by norm_num
  unfold w
  split_ifs with hlt
  · have hpow : ((201 : ℚ) / 200) ^ ell p ≤ (201 / 200) ^ ((1 + p).factorization 2) :=
      pow_le_pow_right₀ hr hl
    have hpos : (0 : ℚ) < (201 / 200) ^ ell p := by positivity
    have hm0 : (0 : ℚ) ≤ max 1 ((1 + 1 / (p : ℚ)) / (201 / 200) ^ ell p) :=
      le_trans zero_le_one (le_max_left _ _)
    calc 1 + 1 / (p : ℚ) = ((1 + 1 / (p : ℚ)) / (201 / 200) ^ ell p) * (201 / 200) ^ ell p := by
          field_simp
      _ ≤ max 1 ((1 + 1 / (p : ℚ)) / (201 / 200) ^ ell p) * (201 / 200) ^ ell p :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow hm0
  · have hp200 : (200 : ℚ) ≤ p := by exact_mod_cast (not_lt.mp hlt)
    have h1 : 1 / (p : ℚ) ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hp200
    have hpow : ((201 : ℚ) / 200) ^ 1 ≤ (201 / 200) ^ ((1 + p).factorization 2) :=
      pow_le_pow_right₀ hr hc1
    rw [one_mul]
    rw [pow_one] at hpow
    linarith

def L : Finset ℕ := {7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193}

theorem small_mem (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) (h6 : p % 6 = 1) (h5 : p % 5 ≠ 4)
    (h200 : p < 200) : p ∈ L := by
  interval_cases p <;> first | omega | (simp [L]; done) | (norm_num at hp)

theorem bound_L : (∏ p ∈ L, w p) * (201 / 200 : ℚ) ^ 33 < 80 / 51 := by
  simp only [L, w, ell]
  norm_num [Finset.prod_insert, max_def]

theorem partB (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4)
    (hc : ∑ p ∈ S, (1 + p).factorization 2 ≤ 33) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 80 / 51 := by
  have hwS : ∏ p ∈ S, w p ≤ ∏ p ∈ L, w p := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p < 200)]
    have h1 : ∏ p ∈ S.filter (fun p => ¬ p < 200), w p = 1 := by
      apply Finset.prod_eq_one
      intro p hp
      rw [Finset.mem_filter] at hp
      simp [w, hp.2]
    rw [h1, mul_one]
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      rw [Finset.mem_filter] at hp
      obtain ⟨a, b, c, d⟩ := hS p hp.1
      exact small_mem p a b c d hp.2
    · intro p _
      exact le_trans zero_le_one (w_ge p)
    · intro p _ _
      exact w_ge p
  calc ∏ p ∈ S, (1 + 1 / (p : ℚ))
      ≤ ∏ p ∈ S, (w p * (201 / 200) ^ ((1 + p).factorization 2)) := by
        apply Finset.prod_le_prod
        · intro p _
          positivity
        · intro p hp
          exact factor p (hS p hp).2.1 (hS p hp).2.2.1
    _ = (∏ p ∈ S, w p) * (201 / 200 : ℚ) ^ (∑ p ∈ S, (1 + p).factorization 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ (∏ p ∈ L, w p) * (201 / 200 : ℚ) ^ 33 := by
        apply mul_le_mul hwS (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
        exact le_trans zero_le_one (Finset.one_le_prod (fun p _ => w_ge p))
    _ < 80 / 51 := bound_L

theorem solution :
    (∀ (R : Finset ℕ) (e : ℕ → ℕ),
      (∀ q ∈ R, q.Prime ∧ 7 ≤ q ∧ 2 ≤ e q) →
      ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 6 / 5) ∧
    ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p % 6 = 1 ∧ p % 5 ≠ 4) →
      ∑ p ∈ S, (1 + p).factorization 2 ≤ 33 →
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) < 80 / 51 :=
  ⟨partA, partB⟩

end A9E1052

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R15.H1 := A9E1052.solution
