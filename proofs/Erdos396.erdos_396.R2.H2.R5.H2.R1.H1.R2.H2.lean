import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2
/- References:
Julian Ibarz, middle-prime count by admissible base digits (2026).
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R2.H2.R5.H2.R1.H1.R1.H1.lean
-/
import Mathlib

/-! A uniform bound for products with carry-free quotients. -/

open Nat Finset
open scoped Classical BigOperators

private theorem split_remainder {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (n : ℕ) :
    n % (p * m) = n % m + (n / m % p) * m := by
  let x := n % m
  let u := n / m
  let a := u % p
  have hx : x < m := mod_lt _ hm
  have ha : a < p := mod_lt _ hp
  have he : n = x + a * m + (p * m) * (u / p) := calc
    n = x + m * u := (mod_add_div _ _).symm
    _ = x + m * (a + p * (u / p)) := congrArg (fun v => x + m * v) (mod_add_div u p).symm
    _ = _ := by ring
  have hlt : x + a * m < p * m := by
    have h := Nat.mul_le_mul_right m (show a + 1 ≤ p by omega)
    rw [add_mul, one_mul] at h
    omega
  change n % (p * m) = x + a * m
  rw [he, add_mul_mod_self_left, mod_eq_of_lt hlt]

private theorem lower_digit {p q : ℕ} (hp : 0 < p) (j : ℕ)
    (hq : ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j) :
    q / p ^ j % p < (p + 1) / 2 := by
  have h := hq (j + 1)
  rw [_root_.pow_succ', split_remainder hp (pow_pos hp j)] at h
  by_contra! hlarge
  have hmul := Nat.mul_le_mul_right (p ^ j)
    (show p ≤ 2 * (q / p ^ j % p) by omega)
  have hsum : (2 * (q / p ^ j % p)) * p ^ j ≤
      2 * (q % p ^ j + (q / p ^ j % p) * p ^ j) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
  exact (not_lt_of_ge (hmul.trans hsum)) h

private noncomputable def admissibleMultiples (N p : ℕ) : Finset ℕ :=
  (range N).filter fun x => p ∣ x ∧ ∀ j : ℕ, 2 * ((x / p) % p ^ j) < p ^ j

private theorem prime_count (N p d : ℕ) (hp : 3 ≤ p) (hperiod : p ^ (d + 1) ≤ N) :
    p * 3 ^ d * (admissibleMultiples N p).card ≤ 2 * 2 ^ d * N := by
  let m := p ^ (d + 1)
  let b := (p + 1) / 2
  have hp0 : 0 < p := by omega
  have hb : 0 < b := by dsimp [b]; omega
  -- The block index and the first d digits of the quotient determine the multiple.
  let target := range (N / m + 1) ×ˢ (univ : Finset (Fin d → Fin b))
  let encode (x : ℕ) : ℕ × (Fin d → Fin b) :=
    (x / m, fun j => ⟨(x / p / p ^ j.val % p) % b, mod_lt _ hb⟩)
  have hCard : (admissibleMultiples N p).card ≤ (N / m + 1) * b ^ d := by
    suffices h : (admissibleMultiples N p).card ≤ target.card by
      simpa [target] using h
    apply card_le_card_of_injOn encode
    · intro x hx
      obtain ⟨hxN, _⟩ := mem_filter.mp hx
      exact mem_product.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hxN).le)),
          mem_univ _⟩
    · intro x hx y hy hxy
      obtain ⟨_, hxdiv, hxd⟩ := mem_filter.mp hx
      obtain ⟨_, hydiv, hyd⟩ := mem_filter.mp hy
      have hdiv : x / p / p ^ d = y / p / p ^ d := by
        simpa only [Nat.div_div_eq_div_mul, ← _root_.pow_succ', m] using
          (congrArg Prod.fst hxy : x / m = y / m)
      have hPrefix (j : ℕ) (hj : j ≤ d) : x / p % p ^ j = y / p % p ^ j := by
        induction j with
        | zero => simp only [_root_.pow_zero, Nat.mod_one]
        | succ j ih =>
            have hd := congrArg (fun e : ℕ × (Fin d → Fin b) => (e.2 ⟨j, by omega⟩).val) hxy
            change (x / p / p ^ j % p) % b = (y / p / p ^ j % p) % b at hd
            rw [mod_eq_of_lt (lower_digit hp0 j hxd), mod_eq_of_lt (lower_digit hp0 j hyd)] at hd
            rw [_root_.pow_succ', split_remainder hp0 (pow_pos hp0 j),
              split_remainder hp0 (pow_pos hp0 j), ih (by omega), hd]
      have hquot : x / p = y / p := by
        calc
          x / p = x / p % p ^ d + p ^ d * (x / p / p ^ d) := (mod_add_div _ _).symm
          _ = y / p := by rw [hPrefix d le_rfl, hdiv, mod_add_div]
      calc
        x = x / p * p := (Nat.div_mul_cancel hxdiv).symm
        _ = y := by rw [hquot, Nat.div_mul_cancel hydiv]
  have hRate : 3 ^ d * b ^ d ≤ 2 ^ d * p ^ d := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by dsimp [b]; omega) _
  have hBlock : (N / m + 1) * m ≤ 2 * N := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self N m
    change m ≤ N at hperiod
    omega
  calc
    _ ≤ p * 3 ^ d * ((N / m + 1) * b ^ d) := Nat.mul_le_mul_left _ hCard
    _ = ((N / m + 1) * p) * (3 ^ d * b ^ d) := by ring
    _ ≤ ((N / m + 1) * p) * (2 ^ d * p ^ d) := Nat.mul_le_mul_left _ hRate
    _ = 2 ^ d * ((N / m + 1) * m) := by dsimp [m]; rw [_root_.pow_succ]; ring
    _ ≤ 2 ^ d * (2 * N) := Nat.mul_le_mul_left _ hBlock
    _ = _ := by ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R2.H2 := by
  intro M B hB
  by_cases hM : M = 0
  · subst M
    refine ⟨0, ?_⟩
    intro s T _ _
    simp
  have hLimit : Filter.Tendsto (fun s : ℕ => (3 : ℝ) * M * B * (8 / 9 : ℝ) ^ s)
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 / 9 : ℝ))
        (by norm_num) (by norm_num)).const_mul ((3 : ℝ) * M * B)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1
    (hLimit.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨max a 1, ?_⟩
  intro s T hs hT
  let Q : ℕ := 2 ^ s
  let d : ℕ := 2 * s - 1
  let N : ℕ := M * T
  let P := (Ioc Q (Q ^ 2)).filter Nat.Prime
  let E := (range N).filter fun x =>
    ∃ p q : ℕ, p.Prime ∧ Q < p ∧ p ≤ Q ^ 2 ∧
      x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  change E.card ≤ T / B
  have hs1 : 1 ≤ s := (le_max_right a 1).trans hs
  have hQ : 1 < Q := by
    change 2 ≤ 2 ^ s
    simpa only [_root_.pow_one] using
      (Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hs1)
  have hd : d + 1 = 2 * s := by dsimp [d]; omega
  have hsub : E ⊆ P.biUnion (admissibleMultiples N) := by
    intro x hx
    obtain ⟨hxN, p, q, hp, hlo, hhi, hxq, hdigits⟩ := mem_filter.mp hx
    have hquot : x / p = q := by rw [hxq, Nat.mul_div_cancel_left q hp.pos]
    exact mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlo, hhi⟩, hp⟩,
        mem_filter.mpr ⟨hxN, ⟨q, hxq⟩, by simpa only [hquot] using hdigits⟩⟩
  have hCard : (E.card : ℝ) ≤ ∑ p ∈ P, ((admissibleMultiples N p).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_biUnion_le (s := P) (t := admissibleMultiples N))
  let C : ℝ := 2 * N * (2 / 3 : ℝ) ^ d
  have hEach (p : ℕ) (hpP : p ∈ P) : ((admissibleMultiples N p).card : ℝ) ≤ C * (1 / p) := by
    obtain ⟨hr, hp⟩ := mem_filter.mp hpP
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hr
    have hperiod : p ^ (d + 1) ≤ N := by
      calc
        _ ≤ (Q ^ 2) ^ (d + 1) := Nat.pow_le_pow_left hhi _
        _ = Q ^ (4 * s) := by
          rw [hd, ← _root_.pow_mul, show 2 * (2 * s) = 4 * s by omega]
        _ ≤ Q ^ (4 * s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ T := hT
        _ ≤ N := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hM)
    have hc : (p : ℝ) * 3 ^ d * ((admissibleMultiples N p).card : ℝ) ≤
        2 * 2 ^ d * (N : ℝ) := by
      exact_mod_cast prime_count N p d (by omega) hperiod
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    apply (mul_le_mul_iff_of_pos_left (show 0 < (p : ℝ) * 3 ^ d by positivity)).mp
    refine hc.trans_eq ?_
    dsimp [C]
    rw [div_pow]
    field_simp
  have hP : P.card ≤ Q ^ 2 := by
    calc
      P.card ≤ (Ioc Q (Q ^ 2)).card := card_le_card (filter_subset _ _)
      _ ≤ Q ^ 2 := by rw [Nat.card_Ioc]; exact Nat.sub_le _ _
  have hQR : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hBound : (E.card : ℝ) ≤ C * Q := calc
    _ ≤ ∑ p ∈ P, ((admissibleMultiples N p).card : ℝ) := hCard
    _ ≤ ∑ _p ∈ P, C * (1 / (Q : ℝ)) := by
      refine sum_le_sum (fun p hpP => (hEach p hpP).trans ?_)
      have hlo := (mem_Ioc.mp (mem_filter.mp hpP).1).1
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) hQR (by exact_mod_cast hlo.le))
        (by dsimp [C]; positivity)
    _ = (P.card : ℝ) * (C * (1 / (Q : ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Q : ℝ) ^ 2 * (C * (1 / (Q : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hP) (by dsimp [C]; positivity)
    _ = C * Q := by field_simp
  have hRate : (Q : ℝ) * (2 / 3 : ℝ) ^ d = (3 / 2) * (8 / 9 : ℝ) ^ s := by
    dsimp [Q]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = (3 / 2 : ℝ) * ((2 : ℝ) ^ s * ((2 / 3 : ℝ) ^ d * (2 / 3))) := by ring
      _ = _ := by rw [← _root_.pow_succ (2 / 3 : ℝ) d, hd, _root_.pow_mul, ← mul_pow]; norm_num
  have hDecay : (3 : ℝ) * M * B * (8 / 9 : ℝ) ^ s < 1 := ha s ((le_max_left a 1).trans hs)
  apply (Nat.le_div_iff_mul_le (show 0 < B by omega)).2
  have hR : (E.card : ℝ) * B ≤ T := calc
    _ ≤ C * Q * B := mul_le_mul_of_nonneg_right hBound (by positivity)
    _ = (3 * (M : ℝ) * B * (8 / 9 : ℝ) ^ s) * T := by
      dsimp [C, N]
      push_cast
      calc
        _ = 2 * (M : ℝ) * T * B * ((Q : ℝ) * (2 / 3 : ℝ) ^ d) := by ring
        _ = _ := by rw [hRate]; ring
    _ ≤ 1 * (T : ℝ) := mul_le_mul_of_nonneg_right hDecay.le (by positivity)
    _ = _ := one_mul _
  exact_mod_cast hR
