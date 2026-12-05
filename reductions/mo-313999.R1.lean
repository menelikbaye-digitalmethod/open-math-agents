import OMAStatements.S_mo_313999
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact prime-gap telescoping reduction of MO 313999

We reduce `OMA.S_mo_313999.main` (equidistribution of the parity of the prime-counting
function `π(m) mod 2`) to an exact equivalence `main ↔ H1 ∧ H2`, cleanly separating:

- **`H1` (Open core — alternating prime-gap cancellation):**
  `∑_{k < K} (-1)^(k + 1) * (p_{k + 1} - p_k) = o(p_K)`, where `p_k = Nat.nth Nat.Prime k`.
- **`H2` (Known PNT consequence — relative prime-gap vanishing):**
  `(p_{K + 1} - p_K) / p_K → 0` as `K → ∞`.

Unconditionally proved here:
1. Partition identity `parityCount 0 n + parityCount 1 n = n`, reducing `main` to
   `((parityCount 0 n : ℝ) - parityCount 1 n) / n → 0`.
2. Constancy of `Nat.primeCounting` on each prime interval `[p_k, p_{k + 1})`:
   `p_k ≤ x → x < p_{k + 1} → Nat.primeCounting x = k + 1`.
3. Exact signed-difference telescoping identity at prime endpoints:
   `(parityCount 0 (p_K - 1) : ℝ) - parityCount 1 (p_K - 1) = 1 + ∑ k < K, (-1)^(k + 1) * (p_{k + 1} - p_k)`.
4. Triangle-inequality interpolation bound: for all `n ≥ 2` with `K = Nat.primeCounting n - 1`
   (so `p_K ≤ n < p_{K + 1}`),
   `|S(n) / n| ≤ |S(p_K - 1)| / p_K + (p_{K + 1} - p_K) / p_K`.
5. Exact equivalence `main ↔ H1 ∧ H2` (`reduction_mp` and `main`).
-/

namespace OMA.R_mo_313999_R1

open Filter Finset OMA.S_mo_313999

/-! ### Part 1: Basic properties of `Nat.nth Nat.Prime` and `Nat.primeCounting` -/

lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nth_prime_ge (k : ℕ) : k + 2 ≤ Nat.nth Nat.Prime k := by
  induction k with
  | zero =>
    have h := (nth_prime_prime 0).two_le
    omega
  | succ k ih =>
    have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
      nth_prime_strictMono (Nat.lt_succ_self k)
    omega

lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h0 : Nat.count Nat.Prime 2 = 0 := by decide
  rw [← h0]
  exact Nat.nth_count Nat.prime_two

lemma primeCounting_eq_of_mem_Ico {k x : ℕ}
    (hlo : Nat.nth Nat.Prime k ≤ x) (hhi : x < Nat.nth Nat.Prime (k + 1)) :
    Nat.primeCounting x = k + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
    rw [Nat.count_succ, if_pos (nth_prime_prime k),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1)) = k + 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
  have hle1 : k + 1 ≤ Nat.count Nat.Prime (x + 1) := by
    rw [← h1]
    exact Nat.count_monotone Nat.Prime (by omega)
  have hle2 : Nat.count Nat.Prime (x + 1) ≤ k + 1 := by
    rw [← h2]
    exact Nat.count_monotone Nat.Prime (by omega)
  omega

lemma primeCounting_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have h1 : Nat.count Nat.Prime 3 = 1 := by decide
  rw [← h1]
  exact Nat.count_monotone Nat.Prime (by omega)

lemma nth_prime_le_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nat.nth Nat.Prime (Nat.primeCounting n - 1) ≤ n := by
  have hpos := primeCounting_pos_of_two_le hn
  have hlt : Nat.primeCounting n - 1 < Nat.count Nat.Prime (n + 1) := by
    rw [Nat.primeCounting, Nat.primeCounting'] at hpos ⊢
    omega
  have h := Nat.nth_lt_of_lt_count hlt
  omega

lemma lt_nth_prime_succ_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    n < Nat.nth Nat.Prime (Nat.primeCounting n - 1 + 1) := by
  have hpos := primeCounting_pos_of_two_le hn
  rw [Nat.sub_add_cancel hpos]
  by_contra hle
  push Not at hle
  have hcount : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.primeCounting n) + 1) ≤
      Nat.count Nat.Prime (n + 1) :=
    Nat.count_monotone Nat.Prime (by omega)
  rw [Nat.count_succ, if_pos (nth_prime_prime _),
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at hcount
  rw [Nat.primeCounting, Nat.primeCounting'] at hcount
  omega

lemma tendsto_primeCounting_sub_one :
    Tendsto (fun n : ℕ => Nat.primeCounting n - 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨Nat.nth Nat.Prime M, fun n hn => ?_⟩
  have h1 : M + 1 ≤ Nat.primeCounting n := by
    rw [Nat.primeCounting, Nat.primeCounting']
    have hM : Nat.count Nat.Prime (Nat.nth Nat.Prime M + 1) = M + 1 := by
      rw [Nat.count_succ, if_pos (nth_prime_prime M),
        Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    rw [← hM]
    exact Nat.count_monotone Nat.Prime (by omega)
  omega

lemma tendsto_nth_prime : Tendsto (Nat.nth Nat.Prime) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  exact ⟨M, fun k hk => le_trans hk (by have := nth_prime_ge k; omega)⟩

/-! ### Part 2: Parity partition identity and exact prime-gap telescoping -/

lemma parityCount_zero_add_one (n : ℕ) :
    parityCount 0 n + parityCount 1 n = n := by
  classical
  unfold parityCount
  have hfilt : (Finset.range n).filter (fun m => Nat.primeCounting (m + 1) % 2 = 1) =
      (Finset.range n).filter (fun m => ¬ (Nat.primeCounting (m + 1) % 2 = 0)) := by
    ext m
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hm, h⟩ <;> exact ⟨hm, by omega⟩
  rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_range]

lemma parityCount_step_diff (n : ℕ) :
    ((parityCount 0 (n + 1) : ℝ) - (parityCount 1 (n + 1) : ℝ)) =
      ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) +
        (-1 : ℝ) ^ Nat.primeCounting (n + 1) := by
  classical
  unfold parityCount
  rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
  have hnotmem : n ∉ (Finset.range n).filter (fun m => Nat.primeCounting (m + 1) % 2 = 0) := by
    simp
  have hnotmem1 : n ∉ (Finset.range n).filter (fun m => Nat.primeCounting (m + 1) % 2 = 1) := by
    simp
  rcases Nat.even_or_odd (Nat.primeCounting (n + 1)) with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hmod0 : Nat.primeCounting (n + 1) % 2 = 0 := by omega
    have hmod1 : ¬ (Nat.primeCounting (n + 1) % 2 = 1) := by omega
    rw [if_pos hmod0, if_neg hmod1, Finset.card_insert_of_notMem hnotmem]
    have hpow : (-1 : ℝ) ^ Nat.primeCounting (n + 1) = 1 := by
      rw [ht, ← two_mul, pow_mul]
      norm_num
    push_cast
    rw [hpow]
    ring
  · have hmod0 : ¬ (Nat.primeCounting (n + 1) % 2 = 0) := by omega
    have hmod1 : Nat.primeCounting (n + 1) % 2 = 1 := by omega
    rw [if_neg hmod0, if_pos hmod1, Finset.card_insert_of_notMem hnotmem1]
    have hpow : (-1 : ℝ) ^ Nat.primeCounting (n + 1) = -1 := by
      rw [ht, pow_add, pow_mul]
      norm_num
    push_cast
    rw [hpow]
    ring

lemma parityCount_diff_add (a d : ℕ) :
    ((parityCount 0 (a + d) : ℝ) - (parityCount 1 (a + d) : ℝ)) -
      ((parityCount 0 a : ℝ) - (parityCount 1 a : ℝ)) =
      ∑ j ∈ Finset.range d, (-1 : ℝ) ^ Nat.primeCounting (a + j + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, parityCount_step_diff, Finset.sum_range_succ]
    linarith

lemma abs_parityCount_diff_sub_le (a d : ℕ) :
    |((parityCount 0 (a + d) : ℝ) - (parityCount 1 (a + d) : ℝ)) -
      ((parityCount 0 a : ℝ) - (parityCount 1 a : ℝ))| ≤ (d : ℝ) := by
  rw [parityCount_diff_add]
  calc
    |∑ j ∈ Finset.range d, (-1 : ℝ) ^ Nat.primeCounting (a + j + 1)|
        ≤ ∑ j ∈ Finset.range d, |(-1 : ℝ) ^ Nat.primeCounting (a + j + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _j ∈ Finset.range d, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_pow, abs_neg, abs_one, one_pow]
    _ = (d : ℝ) := by simp

lemma parityCount_diff_prime_step (k : ℕ) :
    ((parityCount 0 (Nat.nth Nat.Prime (k + 1) - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime (k + 1) - 1) : ℝ)) -
      ((parityCount 0 (Nat.nth Nat.Prime k - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime k - 1) : ℝ)) =
      (-1 : ℝ) ^ (k + 1) * ((Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ)) := by
  have hp1 : 2 ≤ Nat.nth Nat.Prime k := (nth_prime_prime k).two_le
  have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    nth_prime_strictMono (Nat.lt_succ_self k)
  have hadd : (Nat.nth Nat.Prime k - 1) + (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) =
      Nat.nth Nat.Prime (k + 1) - 1 := by omega
  have h := parityCount_diff_add (Nat.nth Nat.Prime k - 1)
    (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k)
  rw [hadd] at h
  rw [h]
  have hconst : ∀ j ∈ Finset.range (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k),
      (-1 : ℝ) ^ Nat.primeCounting (Nat.nth Nat.Prime k - 1 + j + 1) = (-1 : ℝ) ^ (k + 1) := by
    intro j hj
    have hj_lt : j < Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k := Finset.mem_range.mp hj
    have hval : Nat.nth Nat.Prime k - 1 + j + 1 = Nat.nth Nat.Prime k + j := by omega
    rw [hval, primeCounting_eq_of_mem_Ico (k := k) (by omega) (by omega)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_sub (le_of_lt hlt), mul_comm]

lemma parityCount_diff_at_nth_prime (K : ℕ) :
    ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) =
      1 + ∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ (k + 1) * ((Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ)) := by
  induction K with
  | zero =>
    rw [nth_prime_zero, Finset.sum_range_zero, add_zero]
    have hstep := parityCount_step_diff 0
    have h0 : parityCount 0 0 = 0 := by simp [parityCount]
    have h1 : parityCount 1 0 = 0 := by simp [parityCount]
    have hpc : Nat.primeCounting 1 = 0 := by decide
    simpa [h0, h1, hpc] using hstep
  | succ K ih =>
    have hstep := parityCount_diff_prime_step K
    rw [Finset.sum_range_succ]
    linarith

/-! ### Part 3: Residual hypotheses `H1`, `H2` and exact equivalence -/

/-- Residual Hypothesis 1 (open core — alternating prime-gap cancellation):
the signed sum of prime gaps `∑_{k < K} (-1)^(k + 1) * (p_{k + 1} - p_k)` is `o(p_K)`. -/
def H1 : Prop :=
  Tendsto
    (fun K : ℕ =>
      (∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ (k + 1) * ((Nat.nth Nat.Prime (k + 1) : ℝ) - (Nat.nth Nat.Prime k : ℝ))) /
        (Nat.nth Nat.Prime K : ℝ))
    atTop (nhds 0)

/-- Residual Hypothesis 2 (known PNT consequence — relative prime-gap vanishing):
`(p_{K + 1} - p_K) / p_K → 0` as `K → ∞`. -/
def H2 : Prop :=
  Tendsto
    (fun K : ℕ =>
      ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ)) /
        (Nat.nth Nat.Prime K : ℝ))
    atTop (nhds 0)

lemma tendsto_signed_iff_main :
    Tendsto (fun n : ℕ => ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) / n) atTop (nhds 0) ↔
      (Tendsto (fun n : ℕ => (parityCount 0 n : ℝ) / n) atTop (nhds (1 / 2 : ℝ)) ∧
        Tendsto (fun n : ℕ => (parityCount 1 n : ℝ) / n) atTop (nhds (1 / 2 : ℝ))) := by
  have hrel0 : ∀ n : ℕ, 1 ≤ n →
      (parityCount 0 n : ℝ) / n =
        (1 + ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) / n) / 2 := by
    intro n hn
    have hsum : (parityCount 0 n : ℝ) + (parityCount 1 n : ℝ) = (n : ℝ) := by
      exact_mod_cast parityCount_zero_add_one n
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    linarith
  have hrel1 : ∀ n : ℕ, 1 ≤ n →
      (parityCount 1 n : ℝ) / n =
        (1 - ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) / n) / 2 := by
    intro n hn
    have hsum : (parityCount 0 n : ℝ) + (parityCount 1 n : ℝ) = (n : ℝ) := by
      exact_mod_cast parityCount_zero_add_one n
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    linarith
  constructor
  · intro hS
    constructor
    · have h1 : Tendsto
          (fun n : ℕ => (1 + ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) / n) / 2)
          atTop (nhds ((1 + 0) / 2)) :=
        ((tendsto_const_nhds.add hS).div_const 2)
      rw [add_zero] at h1
      exact h1.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (hrel0 n hn).symm)
    · have h1 : Tendsto
          (fun n : ℕ => (1 - ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) / n) / 2)
          atTop (nhds ((1 - 0) / 2)) :=
        ((tendsto_const_nhds.sub hS).div_const 2)
      rw [sub_zero] at h1
      exact h1.congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (hrel1 n hn).symm)
  · rintro ⟨h0, h1⟩
    have hsub := h0.sub h1
    have hlim : (1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
    rw [hlim] at hsub
    exact hsub.congr (fun n => by ring)

lemma tendsto_one_div_nth_prime :
    Tendsto (fun K : ℕ => (1 : ℝ) / (Nat.nth Nat.Prime K : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  exact h1.comp tendsto_nth_prime

lemma reduction_mp (hmain : type_of% @OMA.S_mo_313999.main) : H1 ∧ H2 := by
  have hS : Tendsto (fun n : ℕ => ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) / n)
      atTop (nhds 0) := tendsto_signed_iff_main.mpr hmain
  have hsub_atTop : Tendsto (fun K : ℕ => Nat.nth Nat.Prime K - 1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    exact ⟨M, fun k hk => by have := nth_prime_ge k; omega⟩
  have hS_sub : Tendsto (fun K : ℕ =>
      ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
      ((Nat.nth Nat.Prime K - 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    hS.comp hsub_atTop
  have hratio : Tendsto (fun K : ℕ =>
      ((Nat.nth Nat.Prime K - 1 : ℕ) : ℝ) / (Nat.nth Nat.Prime K : ℝ)) atTop (nhds 1) := by
    have h1 : Tendsto (fun K : ℕ => 1 - (1 : ℝ) / (Nat.nth Nat.Prime K : ℝ))
        atTop (nhds (1 - 0)) := tendsto_const_nhds.sub tendsto_one_div_nth_prime
    rw [sub_zero] at h1
    refine h1.congr (fun K => ?_)
    have hp : 1 ≤ Nat.nth Nat.Prime K := by have := (nth_prime_prime K).two_le; omega
    have hp0 : (Nat.nth Nat.Prime K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hp, Nat.cast_one]
    field_simp
  have hS_prime : Tendsto (fun K : ℕ =>
      ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
      (Nat.nth Nat.Prime K : ℝ)) atTop (nhds 0) := by
    have hmul := hS_sub.mul hratio
    rw [zero_mul] at hmul
    refine hmul.congr (fun K => ?_)
    have hp : 2 ≤ Nat.nth Nat.Prime K := (nth_prime_prime K).two_le
    have hne : ((Nat.nth Nat.Prime K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hH1 : H1 := by
    unfold H1
    have hdiff := hS_prime.sub tendsto_one_div_nth_prime
    rw [sub_zero] at hdiff
    refine hdiff.congr (fun K => ?_)
    rw [parityCount_diff_at_nth_prime K]
    ring
  have hH2 : H2 := by
    unfold H2
    have hgap_div_next : Tendsto (fun K : ℕ =>
        ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ)) /
          (Nat.nth Nat.Prime (K + 1) : ℝ)) atTop (nhds 0) := by
      have hS_shift : Tendsto (fun K : ℕ =>
          |((parityCount 0 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ)) /
            (Nat.nth Nat.Prime (K + 1) : ℝ)|) atTop (nhds 0) := by
        simpa using (hS_prime.comp (tendsto_add_atTop_nat 1)).abs
      have hS_abs : Tendsto (fun K : ℕ =>
          |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
            (Nat.nth Nat.Prime K : ℝ)|) atTop (nhds 0) := by
        simpa using hS_prime.abs
      have hsum := hS_shift.add hS_abs
      rw [add_zero] at hsum
      refine squeeze_zero (fun K => ?_) (fun K => ?_) hsum
      · have hle : (Nat.nth Nat.Prime K : ℝ) ≤ (Nat.nth Nat.Prime (K + 1) : ℝ) :=
          Nat.cast_le.mpr (le_of_lt (nth_prime_strictMono (Nat.lt_succ_self K)))
        exact div_nonneg (sub_nonneg.mpr hle) (Nat.cast_nonneg _)
      · have hp_pos : (0 : ℝ) < (Nat.nth Nat.Prime K : ℝ) :=
          Nat.cast_pos.mpr (nth_prime_prime K).pos
        have hp1_pos : (0 : ℝ) < (Nat.nth Nat.Prime (K + 1) : ℝ) :=
          Nat.cast_pos.mpr (nth_prime_prime (K + 1)).pos
        have hp_le : (Nat.nth Nat.Prime K : ℝ) ≤ (Nat.nth Nat.Prime (K + 1) : ℝ) :=
          Nat.cast_le.mpr (le_of_lt (nth_prime_strictMono (Nat.lt_succ_self K)))
        have hstep := parityCount_diff_prime_step K
        have habs_gap : ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ)) =
            |((parityCount 0 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ) -
                (parityCount 1 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ)) -
              ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
                (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| := by
          rw [hstep, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (sub_nonneg.mpr hp_le)]
        rw [habs_gap]
        calc
          |((parityCount 0 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ)) -
            ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| /
              (Nat.nth Nat.Prime (K + 1) : ℝ)
              ≤ (|((parityCount 0 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ) -
                    (parityCount 1 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ))| +
                  |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
                    (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))|) /
                (Nat.nth Nat.Prime (K + 1) : ℝ) := by
                  gcongr
                  exact abs_sub _ _
          _ = |((parityCount 0 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ) -
                  (parityCount 1 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ))| /
                (Nat.nth Nat.Prime (K + 1) : ℝ) +
              |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
                  (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| /
                (Nat.nth Nat.Prime (K + 1) : ℝ) := add_div _ _ _
          _ ≤ |((parityCount 0 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ) -
                  (parityCount 1 (Nat.nth Nat.Prime (K + 1) - 1) : ℝ)) /
                (Nat.nth Nat.Prime (K + 1) : ℝ)| +
              |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
                  (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
                (Nat.nth Nat.Prime K : ℝ)| := by
                  rw [abs_div, abs_div, abs_of_pos hp1_pos, abs_of_pos hp_pos]
                  gcongr
    have hquot : Tendsto (fun K : ℕ =>
        (Nat.nth Nat.Prime K : ℝ) / (Nat.nth Nat.Prime (K + 1) : ℝ)) atTop (nhds 1) := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hgap_div_next
      rw [sub_zero] at h1
      refine h1.congr (fun K => ?_)
      have hp1 : (Nat.nth Nat.Prime (K + 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (nth_prime_prime (K + 1)).ne_zero
      field_simp
      ring
    have hdiv := hgap_div_next.div hquot (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at hdiv
    refine hdiv.congr (fun K => ?_)
    have hp : (Nat.nth Nat.Prime K : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (nth_prime_prime K).ne_zero
    have hp1 : (Nat.nth Nat.Prime (K + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (nth_prime_prime (K + 1)).ne_zero
    dsimp only [Pi.div_apply]
    field_simp
  exact ⟨hH1, hH2⟩

lemma reduction_mpr (h1 : H1) (h2 : H2) : type_of% @OMA.S_mo_313999.main := by
  rw [← tendsto_signed_iff_main]
  have hS_prime : Tendsto (fun K : ℕ =>
      ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
      (Nat.nth Nat.Prime K : ℝ)) atTop (nhds 0) := by
    have hadd := tendsto_one_div_nth_prime.add h1
    rw [add_zero] at hadd
    refine hadd.congr (fun K => ?_)
    rw [parityCount_diff_at_nth_prime K]
    ring
  have hbound_K : Tendsto (fun K : ℕ =>
      |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
          (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
        (Nat.nth Nat.Prime K : ℝ)| +
      ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ)) /
        (Nat.nth Nat.Prime K : ℝ)) atTop (nhds 0) := by
    have h := hS_prime.abs.add h2
    simpa using h
  have hbound_n := hbound_K.comp tendsto_primeCounting_sub_one
  refine squeeze_zero_norm' ?_ hbound_n
  filter_upwards [eventually_ge_atTop 2] with n hn
  set K := Nat.primeCounting n - 1
  have hpK_le : Nat.nth Nat.Prime K ≤ n := nth_prime_le_of_two_le hn
  have hn_lt : n < Nat.nth Nat.Prime (K + 1) := lt_nth_prime_succ_of_two_le hn
  have hpK_pos : (0 : ℝ) < (Nat.nth Nat.Prime K : ℝ) :=
    Nat.cast_pos.mpr (nth_prime_prime K).pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpK_le_R : (Nat.nth Nat.Prime K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hpK_le
  have hpK2 : 2 ≤ Nat.nth Nat.Prime K := (nth_prime_prime K).two_le
  have hdecomp : (Nat.nth Nat.Prime K - 1) + (n - (Nat.nth Nat.Prime K - 1)) = n := by omega
  have hdiff_le : |((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) -
      ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| ≤
      (Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ) := by
    have h := abs_parityCount_diff_sub_le (Nat.nth Nat.Prime K - 1) (n - (Nat.nth Nat.Prime K - 1))
    rw [hdecomp] at h
    have hle_gap : ((n - (Nat.nth Nat.Prime K - 1) : ℕ) : ℝ) ≤
        (Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ) := by
      have hnat : n - (Nat.nth Nat.Prime K - 1) ≤ Nat.nth Nat.Prime (K + 1) - Nat.nth Nat.Prime K :=
        by omega
      have hcast : ((n - (Nat.nth Nat.Prime K - 1) : ℕ) : ℝ) ≤
          ((Nat.nth Nat.Prime (K + 1) - Nat.nth Nat.Prime K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rwa [Nat.cast_sub (le_of_lt (nth_prime_strictMono (Nat.lt_succ_self K)))] at hcast
    exact h.trans hle_gap
  have htri : |((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ))| ≤
      |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| +
      ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ)) := by
    have h1 := abs_add_le
      (((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)))
      (((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) -
        ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
          (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)))
    have h2 : (((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
        (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))) +
      (((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) -
        ((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
          (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))) =
      ((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ)) := by ring
    rw [h2] at h1
    linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos]
  calc
    |((parityCount 0 n : ℝ) - (parityCount 1 n : ℝ))| / (n : ℝ)
        ≤ (|((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| +
            ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ))) / (n : ℝ) := by
          gcongr
    _ ≤ (|((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ))| +
            ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ))) /
          (Nat.nth Nat.Prime K : ℝ) := by
          gcongr
          exact add_nonneg (abs_nonneg _)
            (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (nth_prime_strictMono (Nat.lt_succ_self K)))))
    _ = |((parityCount 0 (Nat.nth Nat.Prime K - 1) : ℝ) -
              (parityCount 1 (Nat.nth Nat.Prime K - 1) : ℝ)) /
            (Nat.nth Nat.Prime K : ℝ)| +
        ((Nat.nth Nat.Prime (K + 1) : ℝ) - (Nat.nth Nat.Prime K : ℝ)) /
          (Nat.nth Nat.Prime K : ℝ) := by
          rw [add_div, abs_div, abs_of_pos hpK_pos]

/-- Exact reduction of `OMA.S_mo_313999.main` to `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_313999.main :=
  reduction_mpr

end OMA.R_mo_313999_R1
