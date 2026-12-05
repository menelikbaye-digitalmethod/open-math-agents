import FormalConjectures.ErdosProblems.«349»
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
A counterexample to Graham's conjecture on the completeness of geometric floor
sequences. See Geneson, arXiv:2609.25107, Theorem 9, and the first Lean
proof in Left to Solve PR #1424.

The real root a of x⁵ − x⁴ − x³ + x² − 1 near 1.443 is a small Pisot number
(Dufresnoy and Pisot, doi:10.24033/asens.1030). The proof certifies the decay of
the other modes directly using a ten-step recurrence. Start the integer
recurrence v at 1, 3, 9, 27, 81. Since the polynomial takes value 143 at 3,
the residues of 2v modulo 13 cycle through 2, 6, 5. On a tail, a positive
multiple of aⁿ approximates v closely enough for this residue interval to
force even floors after rescaling.
-/

open Filter
open scoped Topology

private def values : ℕ → ℤ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | 3 => 27
  | 4 => 81
  | n + 5 => values (n + 4) + values (n + 3) - values (n + 2) + values n

private lemma values_step (n : ℕ) : (values (n + 5) : ℝ) =
    (values (n + 4) : ℝ) + values (n + 3) - values (n + 2) + values n := by
  simp only [values, Int.cast_add, Int.cast_sub]

private lemma values_ge (n : ℕ) : 1 ≤ values n ∧ values n ≤ values (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 4
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    change 1 ≤ values (k + 4) ∧ values (k + 4) ≤ values (k + 5)
    have h := (ih (k + 3) (by omega)).1.trans (ih (k + 3) (by omega)).2
    refine ⟨h, ?_⟩
    rw [values]
    linarith [(ih k (by omega)).1, (ih (k + 2) (by omega)).2]

private lemma values_mod (n : ℕ) : (values n : ZMod 13) = 3 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> decide
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [values, Int.cast_add, Int.cast_sub,
      ih (k + 4) (by omega), ih (k + 3) (by omega), ih (k + 2) (by omega), ih k (by omega)]
    simp only [pow_add]
    have hpow : (3 : ZMod 13)^4 + 3^3 - 3^2 + 1 = 3^5 := by decide
    rw [← hpow]
    ring

private lemma residue (n : ℕ) : 2 ≤ (2 * values n) % 13 ∧ (2 * values n) % 13 ≤ 6 := by
  have hm : ((2 * values n : ℤ) : ZMod 13) = ((2 * 3 ^ (n % 3) : ℤ) : ZMod 13) := by
    have hp : (3 : ZMod 13) ^ n = 3 ^ (n % 3) := calc
      _ = 3 ^ (3 * (n / 3) + n % 3) := congrArg (fun k : ℕ => (3 : ZMod 13) ^ k)
        (Nat.div_add_mod n 3).symm
      _ = _ := by rw [pow_add, pow_mul, show (3 : ZMod 13)^3 = 1 by decide, one_pow, one_mul]
    push_cast
    rw [values_mod, hp]
  have he := (ZMod.intCast_eq_intCast_iff' _ _ 13).mp hm
  have := Nat.mod_lt n (by decide : 0 < 3)
  interval_cases h : n % 3 <;> norm_num [h] at he <;> omega

private noncomputable def err (a : ℝ) (n : ℕ) : ℝ :=
  (values (n + 1) : ℝ) - a * values n

private lemma contract {a : ℝ} (ha : a ∈ Set.Icc (1443 / 1000 : ℝ) (1444 / 1000))
    (hp : a^5 - a^4 - a^3 + a^2 - 1 = 0) (n : ℕ) (B : ℝ)
    (h : ∀ i ≤ 3, |err a (n + i)| ≤ B) : |err a (n + 10)| ≤ (19 / 20) * B := by
  have ha0 : 0 < a := by linarith [ha.1]
  have hA : a^4 - a^3 - a^2 + a = 1 / a := by
    apply (eq_div_iff ha0.ne').2
    linear_combination hp
  have hB : a^3 - a^2 - a + 1 = 1 / a^2 := by
    apply (eq_div_iff (pow_ne_zero 2 ha0.ne')).2
    linear_combination hp
  have h4 : err a (n + 4) = (1 - a) * err a (n + 3) + (1 + a - a^2) * err a (n + 2) -
      (1 / a^2) * err a (n + 1) - (1 / a) * err a n := by
    rw [← hA, ← hB]
    dsimp only [err]
    linear_combination values_step n - (values n : ℝ) * hp
  have h5 (j : ℕ) : err a (j + 5) = err a (j + 4) + err a (j + 3) -
      err a (j + 2) + err a j := by
    dsimp only [err]
    linear_combination values_step (j + 1) - a * values_step j
  have h10 : err a (n + 10) = 6 * err a (n + 4) + 3 * err a (n + 3) -
      2 * err a (n + 2) + 3 * err a (n + 1) + 4 * err a n := by
    linear_combination h5 (n + 5) + h5 (n + 4) + 2 * h5 (n + 3) +
      2 * h5 (n + 2) + 3 * h5 (n + 1) + 4 * h5 n
  have hslo := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1443 / 1000) ha.1 2
  have hshi := pow_le_pow_left₀ ha0.le ha.2 2
  have h0 : |4 - 6 * (1 / a)| ≤ (1 / 5 : ℝ) := by
    apply abs_le.2
    constructor
    · have hb : 1 / a ≤ (7 / 10 : ℝ) := (div_le_iff₀ ha0).2 (by linarith [ha.1])
      linarith
    · have hb : (19 / 30 : ℝ) ≤ 1 / a := (le_div_iff₀ ha0).2 (by linarith [ha.2])
      linarith
  have h1 : |3 - 6 * (1 / a^2)| ≤ (1 / 5 : ℝ) := by
    have hs : 0 < a^2 := pow_pos ha0 2
    apply abs_le.2
    constructor
    · have hb : 1 / a^2 ≤ (8 / 15 : ℝ) := (div_le_iff₀ hs).2 (by linarith)
      linarith
    · have hb : (7 / 15 : ℝ) ≤ 1 / a^2 := (le_div_iff₀ hs).2 (by linarith)
      linarith
  have h2 : |-2 + 6 * (1 + a - a^2)| ≤ (1 / 5 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2]
  have h3 : |3 + 6 * (1 - a)| ≤ (7 / 20 : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2]
  have mul_bound (i : ℕ) (hi : i ≤ 3) {c r : ℝ} (hc : |c| ≤ r) :
      -(r * B) ≤ c * err a (n + i) ∧ c * err a (n + i) ≤ r * B := by
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul hc (h i hi) (abs_nonneg _) ((abs_nonneg _).trans hc)
  have b0 := mul_bound 0 (by decide) h0
  have b1 := mul_bound 1 (by decide) h1
  have b2 := mul_bound 2 (by decide) h2
  have b3 := mul_bound 3 (by decide) h3
  simp only [Nat.add_zero] at b0
  have heq : err a (n + 10) =
      (4 - 6 * (1 / a)) * err a n + (3 - 6 * (1 / a^2)) * err a (n + 1) +
      (-2 + 6 * (1 + a - a^2)) * err a (n + 2) +
      (3 + 6 * (1 - a)) * err a (n + 3) := by rw [h10, h4]; ring
  rw [heq, abs_le]
  exact ⟨by linarith only [b0.1, b1.1, b2.1, b3.1], by linarith only [b0.2, b1.2, b2.2, b3.2]⟩

private lemma small_errors {a : ℝ} (ha : a ∈ Set.Icc (1443 / 1000 : ℝ) (1444 / 1000))
    (hp : a^5 - a^4 - a^3 + a^2 - 1 = 0) {B : ℝ} (hB : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, |err a n| ≤ B := by
  let M := ∑ i ∈ Finset.range 10, |err a i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hbase (n : ℕ) (hn : n < 10) : |err a n| ≤ M := by
    dsimp only [M]
    exact Finset.single_le_sum (f := fun i => |err a i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr hn)
  have hb (n : ℕ) : |err a n| ≤ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 10
      · exact hbase n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      exact (contract ha hp m M (fun i hi => ih (m + i) (by omega))).trans (by linarith)
  have htail (k : ℕ) : ∀ n ≥ 10 * k, |err a n| ≤ (19 / 20 : ℝ)^k * M := by
    induction k with
    | zero => simpa using fun n (_ : 0 ≤ n) => hb n
    | succ k ih =>
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      rw [pow_succ', mul_assoc]
      exact contract ha hp m _ (fun i hi => ih (m + i) (by omega))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < B / (M + 1))
    (by norm_num : (19 / 20 : ℝ) < 1)
  have hk' := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp hk
  refine ⟨10 * k, fun n hn => (htail k n hn).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity)).trans hk'.le

private lemma approximation {a : ℝ} (ha : a ∈ Set.Icc (1443 / 1000 : ℝ) (1444 / 1000))
    (hp : a^5 - a^4 - a^3 + a^2 - 1 = 0) :
    ∃ t > (0 : ℝ), ∃ N : ℕ, ∀ n : ℕ, |(values (N + n) : ℝ) - t * a^n| ≤ 1 / 8 := by
  have ha1 : 1 < a := by linarith [ha.1]
  have ha0 : 0 < a := zero_lt_one.trans ha1
  let r := a⁻¹
  let B := (a - 1) / 8
  have hr : r < 1 := inv_lt_one_of_one_lt₀ ha1
  obtain ⟨N, hN⟩ := small_errors ha hp (by dsimp [B]; linarith : 0 < B)
  let f (n : ℕ) := (values (N + n) : ℝ) / a^n
  have hf (n : ℕ) : dist (f n) (f (n + 1)) ≤ (B / a) * r^n := by
    have heq : f (n + 1) - f n = err a (N + n) / a^(n + 1) := by
      dsimp only [f, err]
      rw [Nat.add_assoc, pow_succ]
      field_simp [ha0.ne']
      <;> ring
    rw [dist_comm, Real.dist_eq, heq, abs_div, abs_of_pos (pow_pos ha0 _)]
    calc
      _ ≤ B / a^(n + 1) := div_le_div_of_nonneg_right (hN (N + n) (by omega)) (by positivity)
      _ = _ := by
        dsimp [r]
        rw [inv_pow, pow_succ]
        field_simp [ha0.ne'] <;> ring
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r (B / a) hr hf)
  have hf' (n : ℕ) : f n - t = ((values (N + n) : ℝ) - t * a^n) / a^n := by
    dsimp only [f]
    field_simp [ha0.ne'] <;> ring
  have hd (n : ℕ) : (B / a) * r^n / (1 - r) = (1 / 8 : ℝ) / a^n := by
    apply (div_eq_iff (sub_ne_zero.mpr hr.ne')).2
    dsimp [B, r]
    rw [inv_pow]
    field_simp [ha0.ne'] <;> ring
  have he (n : ℕ) : |(values (N + n) : ℝ) - t * a^n| ≤ 1 / 8 := by
    have hh := dist_le_of_le_geometric_of_tendsto r (B / a) hr hf ht n
    rwa [Real.dist_eq, hf', hd, abs_div, abs_of_pos (pow_pos ha0 _),
      div_le_div_iff_of_pos_right (pow_pos ha0 _)] at hh
  have h0 := abs_le.mp (he 0)
  simp only [Nat.add_zero, pow_zero, mul_one] at h0
  have hv : (1 : ℝ) ≤ values N := by exact_mod_cast (values_ge N).1
  exact ⟨t, by linarith [h0.2], N, he⟩

private lemma even_floor {a t : ℝ} {N : ℕ} (he : ∀ n : ℕ,
    |(values (N + n) : ℝ) - t * a^n| ≤ 1 / 8) (n : ℕ) :
    Even ⌊(4 / 13 * t) * a^n⌋ := by
  let q := (2 * values (N + n)) / 13
  let d := (2 * values (N + n)) % 13
  have hd : 2 ≤ d ∧ d ≤ 6 := residue _
  have eq : 2 * values (N + n) = 13 * q + d := by dsimp [q, d]; omega
  have eq' : 2 * (values (N + n) : ℝ) = 13 * (q : ℝ) + (d : ℝ) := by exact_mod_cast eq
  have lo : (2 : ℝ) ≤ d := by exact_mod_cast hd.1
  have hi : (d : ℝ) ≤ 6 := by exact_mod_cast hd.2
  have hh := abs_le.mp (he n)
  refine ⟨q, Int.floor_eq_iff.mpr ?_⟩
  push_cast
  constructor <;> linarith only [eq', lo, hi, hh.1, hh.2]

theorem OMA.solution : type_of% @Erdos349.complete_for_alpha_in_Ioo_one_to_goldenRatio := by
  let P (a : ℝ) := a^5 - a^4 - a^3 + a^2 - 1
  have hP : Continuous P := by dsimp [P]; fun_prop
  obtain ⟨a, ha, hp⟩ := intermediate_value_Icc (by norm_num : (1443 / 1000 : ℝ) ≤ 1444 / 1000)
    hP.continuousOn (show 0 ∈ Set.Icc (P (1443 / 1000)) (P (1444 / 1000)) by norm_num [P, Set.mem_Icc])
  obtain ⟨t, ht, N, he⟩ := approximation ha hp
  have ha' : a ∈ Set.Ioo 1 ((1 + √5) / 2) := by
    have hs : (2 : ℝ) < √5 := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 5)).1 (by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num)
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  intro good
  obtain ⟨b, hb⟩ := eventually_atTop.mp (good (4 / 13 * t) a (by positivity) ha')
  obtain ⟨s, hs, heq⟩ := hb (2 * max b 0 + 1) (by omega)
  have hEven : Even (∑ j ∈ s, j) := by
    apply Finset.even_sum
    intro j hj
    obtain ⟨n, rfl⟩ := hs hj
    exact even_floor he n
  obtain ⟨j, hj⟩ := hEven
  omega
