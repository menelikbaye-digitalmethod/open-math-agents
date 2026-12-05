import OMAStatements.S_oeis_a175386
import Mathlib

open OMA.S_oeis_a175386

namespace OMA.S_oeis_a175386.Proof

private def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

private def fibZ : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibZ (n + 1) + fibZ n

private lemma lucas_eq_fib_add (n : ℕ) (hn : 1 ≤ n) :
    lucas n = fibZ (n + 1) + fibZ (n - 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rfl
    | 2 => rfl
    | r + 3 =>
      have h1 : lucas (r + 2) = fibZ (r + 3) + fibZ (r + 1) := by
        simpa using ih (r + 2) (by omega) (by omega)
      have h2 : lucas (r + 1) = fibZ (r + 2) + fibZ r := by
        simpa using ih (r + 1) (by omega) (by omega)
      change lucas (r + 2) + lucas (r + 1) =
        (fibZ (r + 3) + fibZ (r + 2)) + (fibZ (r + 1) + fibZ r)
      linarith

private lemma lucas_sq_sub_five_fib_sq (n : ℕ) :
    lucas n ^ 2 - 5 * fibZ n ^ 2 = 4 * (-1 : ℤ) ^ n := by
  have hcas : ∀ k, fibZ (k + 2) * fibZ k - fibZ (k + 1) ^ 2 = (-1 : ℤ) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [fibZ]
    | succ m ih =>
      have hf : fibZ (m + 3) = fibZ (m + 2) + fibZ (m + 1) := rfl
      have hf2 : fibZ (m + 2) = fibZ (m + 1) + fibZ m := rfl
      have h2 : m + 1 + 1 = m + 2 := rfl
      have h3 : m + 1 + 2 = m + 3 := rfl
      rw [h3, h2, hf, pow_succ]
      linear_combination -ih - fibZ (m + 2) * hf2
  cases n with
  | zero => simp [lucas, fibZ]
  | succ k =>
    have hl : lucas (k + 1) = fibZ (k + 2) + fibZ k := by
      simpa using lucas_eq_fib_add (k + 1) (by omega)
    have hc := hcas k
    have hf : fibZ (k + 2) = fibZ (k + 1) + fibZ k := rfl
    rw [hf] at hc
    rw [hl, hf]
    linear_combination 4 * hc

private lemma lucas_two_mul (n : ℕ) :
    lucas (2 * n) = lucas n ^ 2 - 2 * (-1 : ℤ) ^ n := by
  have hcasL : ∀ j, lucas (j + 1) ^ 2 - lucas (j + 1) * lucas j - lucas j ^ 2 =
      -5 * (-1 : ℤ) ^ j := by
    intro j
    induction j with
    | zero => simp [lucas]
    | succ t iht =>
      have hlt : lucas (t + 2) = lucas (t + 1) + lucas t := rfl
      have h2 : t + 1 + 1 = t + 2 := rfl
      rw [h2, hlt, pow_succ]
      linear_combination -iht
  have hpair : ∀ k,
      lucas (2 * k) = lucas k ^ 2 - 2 * (-1 : ℤ) ^ k ∧
      lucas (2 * k + 1) = lucas (k + 1) * lucas k - (-1 : ℤ) ^ k := by
    intro k
    induction k with
    | zero => simp [lucas]
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      have hsq := hcasL m
      have hl2 : lucas (2 * (m + 1)) = lucas (2 * m + 1) + lucas (2 * m) := rfl
      have hl3 : lucas (2 * (m + 1) + 1) = lucas (2 * (m + 1)) + lucas (2 * m + 1) := rfl
      have hlm2 : lucas (m + 2) = lucas (m + 1) + lucas m := rfl
      have hpm : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by rw [pow_succ]; ring
      constructor
      · rw [hl2, hpm]
        linear_combination h1 + h2 - hsq
      · have h1' : lucas (2 * (m + 1)) = lucas (m + 1) ^ 2 + 2 * (-1 : ℤ) ^ m := by
          rw [hl2]; linear_combination h1 + h2 - hsq
        rw [hl3, h1', hlm2, hpm]
        linear_combination h2
  exact (hpair n).1

private lemma lucas_two_step (k : ℕ) :
    lucas (2 * (k + 2)) = 3 * lucas (2 * (k + 1)) - lucas (2 * k) := by
  have h1 : lucas (2 * (k + 2)) = lucas (2 * k + 3) + lucas (2 * k + 2) := rfl
  have h2 : lucas (2 * k + 3) = lucas (2 * k + 2) + lucas (2 * k + 1) := rfl
  have h3 : lucas (2 * k + 2) = lucas (2 * k + 1) + lucas (2 * k) := rfl
  have h4 : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h4]
  linarith

private lemma succ_mul_choose_eq_mul_choose_succ (a b : ℕ) :
    (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ k =>
      have h0 : Nat.choose 0 (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h1 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, h1]; simp
  | succ n ih =>
    cases b with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      rw [Nat.choose_succ_succ n k] at h2
      rw [Nat.choose_succ_succ (n + 1) (k + 1), Nat.choose_succ_succ n k]
      simp only [Nat.succ_eq_add_one] at h1 h2 ⊢
      linarith

private lemma fib_eq_choose_sum (n : ℕ) :
    fibZ (n + 1) = ∑ k ∈ Finset.range (n + 1), (Nat.choose (n - k) k : ℤ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [fibZ]
    | 1 => simp [fibZ, Finset.sum_range_succ]
    | r + 2 =>
      have h1 := ih (r + 1) (by omega)
      have h2 := ih r (by omega)
      have hstep : fibZ (r + 3) = fibZ (r + 2) + fibZ (r + 1) := rfl
      rw [hstep, h1, h2]
      rw [Finset.sum_range_succ' _ (r + 2)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
      rw [Finset.sum_range_succ' _ (r + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
      have hpad1 :
          (∑ k ∈ Finset.range (r + 1), (Nat.choose (r + 1 - (k + 1)) (k + 1) : ℤ)) =
          ∑ k ∈ Finset.range (r + 2), (Nat.choose (r + 1 - (k + 1)) (k + 1) : ℤ) := by
        symm
        rw [Finset.sum_range_succ]
        have h0 : Nat.choose (r + 1 - (r + 1 + 1)) (r + 1 + 1) = 0 := by
          have : r + 1 - (r + 1 + 1) = 0 := by omega
          rw [this]
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.cast_zero, add_zero]
      have hpad2 :
          (∑ k ∈ Finset.range (r + 1), (Nat.choose (r - k) k : ℤ)) =
          ∑ k ∈ Finset.range (r + 2), (Nat.choose (r + 1 - (k + 1)) k : ℤ) := by
        symm
        rw [Finset.sum_range_succ]
        have h0 : Nat.choose (r + 1 - (r + 1 + 1)) (r + 1) = 0 := by
          have : r + 1 - (r + 1 + 1) = 0 := by omega
          rw [this]
          exact Nat.choose_eq_zero_of_lt (by omega)
        rw [h0, Nat.cast_zero, add_zero]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : r + 1 - (k + 1) = r - k := by omega
        rw [this]
      rw [hpad1, hpad2]
      have hcombine :
          (∑ k ∈ Finset.range (r + 2), (Nat.choose (r + 1 - (k + 1)) (k + 1) : ℤ)) +
          (∑ k ∈ Finset.range (r + 2), (Nat.choose (r + 1 - (k + 1)) k : ℤ)) =
          ∑ k ∈ Finset.range (r + 2), (Nat.choose (r + 2 - (k + 1)) (k + 1) : ℤ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < r + 2 := Finset.mem_range.mp hk
        by_cases hkr : k = r + 1
        · subst hkr
          have e1 : r + 2 - (r + 1 + 1) = 0 := by omega
          have e2 : r + 1 - (r + 1 + 1) = 0 := by omega
          rw [e1, e2, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
          norm_num
        · have hsub : r + 2 - (k + 1) = (r + 1 - (k + 1)) + 1 := by omega
          rw [hsub, Nat.choose_succ_succ]
          push_cast
          ring
      linarith

private lemma lucas_eq_choose_sum (m : ℕ) (hm : 2 ≤ m) :
    lucas m =
      (∑ k ∈ Finset.range (m + 1), (Nat.choose (m - k) k : ℤ)) +
      (∑ k ∈ Finset.Icc 1 m, (Nat.choose (m - k - 1) (k - 1) : ℤ)) := by
  rw [lucas_eq_fib_add m (by omega), fib_eq_choose_sum m]
  congr 1
  cases m with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    cases r with
    | zero => omega
    | succ q =>
      rw [fib_eq_choose_sum q]
      have hshift :
          (∑ k ∈ Finset.Icc 1 (q + 2), (Nat.choose (q + 2 - k - 1) (k - 1) : ℤ)) =
          ∑ k ∈ Finset.range (q + 2), (Nat.choose (q + 1 - k - 1) k : ℤ) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          simp only [Finset.mem_range]; omega
        · intro a ha b hb hab
          simp only [Finset.mem_Icc] at ha hb; omega
        · intro b hb
          simp only [Finset.mem_range] at hb
          exact ⟨b + 1, by simp [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have heq : q + 2 - k - 1 = q + 1 - (k - 1) - 1 := by omega
          rw [heq]
      rw [hshift]
      symm
      rw [Finset.sum_range_succ]
      have hlast : Nat.choose (q + 1 - (q + 1) - 1) (q + 1) = 0 := by
        have : q + 1 - (q + 1) - 1 = 0 := by omega
        rw [this]
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hlast, Nat.cast_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : q + 1 - k - 1 = q - k := by omega
      rw [heq]

private lemma two_mul_n_mul_s (n : ℕ) (hn : 1 ≤ n) :
    (2 * (n : ℚ)) * s n = (lucas (2 * n) : ℚ) - 1 := by
  unfold s
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (2 * (n : ℚ)) * ((1 / (i : ℚ)) * (Nat.choose (2 * n - i - 1) (i - 1) : ℚ)) =
      (Nat.choose (2 * n - i) i : ℚ) + (Nat.choose (2 * n - i - 1) (i - 1) : ℚ) := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hi_ne : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose :
        i * Nat.choose (2 * n - i) i = (2 * n - i) * Nat.choose (2 * n - i - 1) (i - 1) := by
      have h1 : 2 * n - i = (2 * n - i - 1) + 1 := by omega
      have h2 : i = (i - 1) + 1 := by omega
      have hmul := succ_mul_choose_eq_mul_choose_succ (2 * n - i - 1) (i - 1)
      rw [← h1, ← h2] at hmul
      exact hmul.symm
    have hchooseQ : (i : ℚ) * (Nat.choose (2 * n - i) i : ℚ) =
        ((2 * n - i : ℕ) : ℚ) * (Nat.choose (2 * n - i - 1) (i - 1) : ℚ) := by
      exact_mod_cast hchoose
    have hsubQ : ((2 * n - i : ℕ) : ℚ) = 2 * (n : ℚ) - (i : ℚ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hsubQ] at hchooseQ
    field_simp [hi_ne]
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hl := lucas_eq_choose_sum (2 * n) (by omega)
  have hlQ : (lucas (2 * n) : ℚ) =
      (∑ k ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n - k) k : ℚ)) +
      (∑ k ∈ Finset.Icc 1 (2 * n), (Nat.choose (2 * n - k - 1) (k - 1) : ℚ)) := by
    exact_mod_cast hl
  rw [hlQ]
  have hs1 : (∑ k ∈ Finset.range (2 * n + 1), (Nat.choose (2 * n - k) k : ℚ)) =
      1 + ∑ k ∈ Finset.Icc 1 n, (Nat.choose (2 * n - k) k : ℚ) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, add_comm]
    congr 1
    have hbij : (∑ k ∈ Finset.range (2 * n), (Nat.choose (2 * n - (k + 1)) (k + 1) : ℚ)) =
        ∑ k ∈ Finset.Icc 1 (2 * n), (Nat.choose (2 * n - k) k : ℚ) := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
      · intro a _ b _ h; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        exact ⟨b - 1, by simp [Finset.mem_range]; omega, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
    simp only [Finset.mem_Icc] at hk hnot
    have hlt : 2 * n - k < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  have hs2 : (∑ k ∈ Finset.Icc 1 (2 * n), (Nat.choose (2 * n - k - 1) (k - 1) : ℚ)) =
      ∑ k ∈ Finset.Icc 1 n, (Nat.choose (2 * n - k - 1) (k - 1) : ℚ) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun k hk hnot => ?_
    simp only [Finset.mem_Icc] at hk hnot
    have hlt : 2 * n - k - 1 < k - 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
  rw [hs1, hs2]
  ring

/-- Quadratic extension ring `ZMod p[sqrt 5]` via Mathlib's `QuadraticAlgebra`. -/
private abbrev Q5 (p : ℕ) := QuadraticAlgebra (ZMod p) 5 0

private lemma Q5.charP (p : ℕ) : CharP (Q5 p) p := by
  constructor
  intro n
  constructor
  · intro h
    have hre : (n : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    ext
    · simpa using (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    · simp

private lemma Q5.pow_re_zero {p : ℕ} (a : ZMod p) (k : ℕ) :
    (⟨a, 0⟩ : Q5 p) ^ k = ⟨a ^ k, 0⟩ := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext
    · exact QuadraticAlgebra.re_one
    · exact QuadraticAlgebra.im_one
  | succ m ih =>
    rw [pow_succ, ih]
    ext <;> simp [pow_succ]

private lemma Q5.pow_im_odd {p : ℕ} (b : ZMod p) (k : ℕ) :
    (⟨0, b⟩ : Q5 p) ^ (2 * k + 1) = ⟨0, 5 ^ k * b ^ (2 * k + 1)⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ m ih =>
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2, pow_add, ih]
    have hsq : (⟨0, b⟩ : Q5 p) ^ 2 = ⟨5 * b ^ 2, 0⟩ := by
      rw [sq]
      ext
      · simp; ring
      · simp
    rw [hsq]
    ext
    · simp
    · simp; ring

private lemma no_odd_prime_dvd_lucas_two_mul_sub_one
    {n p : ℕ} (hp : Nat.Prime p) (hp7 : 7 ≤ p) (hmin : p = n.minFac)
    (hdvd : (p : ℤ) ∣ lucas (2 * n) - 1) : False := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : CharP (Q5 p) p := Q5.charP p
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) h2
    omega
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  set u : Q5 p := ⟨3 * inv2, inv2⟩
  set v : Q5 p := ⟨3 * inv2, -inv2⟩
  have huv : u * v = 1 := by
    ext
    · simp only [u, v, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_one]
      linear_combination (2 * inv2 + 1) * h2inv
    · simp only [u, v, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_one]
      ring
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have hu_quad : u ^ 2 = 3 * u - 1 := by
    rw [sq]
    ext
    · simp only [u, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_ofNat]
      apply mul_left_cancel₀ h4ne
      linear_combination (14 * (2 * inv2) - 4) * h2inv
    · simp only [u, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_one]
      linear_combination (3 * inv2) * h2inv
  have hv_quad : v ^ 2 = 3 * v - 1 := by
    rw [sq]
    ext
    · simp only [v, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_ofNat]
      apply mul_left_cancel₀ h4ne
      linear_combination (14 * (2 * inv2) - 4) * h2inv
    · simp only [v, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_ofNat,
        QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_one]
      linear_combination (-3 * inv2) * h2inv
  have huv_lucas : ∀ k : ℕ, u ^ k + v ^ k = (lucas (2 * k) : Q5 p) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      match k with
      | 0 =>
        have hl0 : lucas (2 * 0) = 2 := rfl
        rw [hl0, pow_zero, pow_zero]
        norm_num
      | 1 =>
        have hl2 : lucas (2 * 1) = 3 := rfl
        rw [hl2, pow_one, pow_one]
        ext
        · simp only [u, v, QuadraticAlgebra.re_add, QuadraticAlgebra.re_intCast]
          norm_num
          linear_combination 3 * h2inv
        · simp only [u, v, QuadraticAlgebra.im_add, QuadraticAlgebra.im_intCast]
          ring
      | m + 2 =>
        have h1 := ih (m + 1) (by omega)
        have h0 := ih m (by omega)
        have hu_step : u ^ (m + 2) = 3 * u ^ (m + 1) - u ^ m := by
          calc u ^ (m + 2) = u ^ 2 * u ^ m := by ring
            _ = (3 * u - 1) * u ^ m := by rw [hu_quad]
            _ = 3 * u ^ (m + 1) - u ^ m := by ring
        have hv_step : v ^ (m + 2) = 3 * v ^ (m + 1) - v ^ m := by
          calc v ^ (m + 2) = v ^ 2 * v ^ m := by ring
            _ = (3 * v - 1) * v ^ m := by rw [hv_quad]
            _ = 3 * v ^ (m + 1) - v ^ m := by ring
        rw [hu_step, hv_step, lucas_two_step]
        push_cast
        linear_combination 3 * h1 - h0
  have hu_frob : u ^ p = u ∨ u ^ p = v := by
    have hsplit : u = (⟨3 * inv2, 0⟩ : Q5 p) + ⟨0, inv2⟩ := by ext <;> simp [u]
    rw [hsplit, add_pow_char, Q5.pow_re_zero]
    obtain ⟨m, hm⟩ := hp_odd
    have hpow_im : (⟨0, inv2⟩ : Q5 p) ^ p = ⟨0, 5 ^ m * inv2 ^ p⟩ := by
      have h := Q5.pow_im_odd inv2 m
      rwa [← hm] at h
    rw [hpow_im]
    have ha : (3 * inv2) ^ p = 3 * inv2 := ZMod.pow_card (3 * inv2)
    have hb : inv2 ^ p = inv2 := ZMod.pow_card inv2
    rw [ha, hb]
    have h5ne : (5 : ZMod p) ≠ 0 := by
      intro h
      have h5 : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h
      have := Nat.le_of_dvd (by decide) h5
      omega
    have h5sq : ((5 : ZMod p) ^ m) ^ 2 = 1 := by
      have : ((5 : ZMod p) ^ m) ^ 2 = (5 : ZMod p) ^ (p - 1) := by
        rw [← pow_mul]; congr 1; omega
      rw [this]
      exact ZMod.pow_card_sub_one_eq_one h5ne
    have h5pm : (5 : ZMod p) ^ m = 1 ∨ (5 : ZMod p) ^ m = -1 := sq_eq_one_iff.mp h5sq
    rcases h5pm with h1 | hneg
    · left; rw [h1, one_mul]
    · right; rw [hneg]; ext
      · simp [v]
      · simp [v]
  have hu_pow : u ^ (p ^ 2 - 1) = 1 := by
    have hfac1 : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have := hp.one_le
      zify [this, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rcases hu_frob with hp1 | hpv
    · have hpm1 : u ^ (p - 1) = 1 := by
        have h1 : u ^ (p - 1) * u = u := by
          rw [← pow_succ, Nat.sub_add_cancel hp.one_le, hp1]
        calc u ^ (p - 1) = u ^ (p - 1) * (u * v) := by rw [huv, mul_one]
          _ = (u ^ (p - 1) * u) * v := by ring
          _ = u * v := by rw [h1]
          _ = 1 := huv
      rw [hfac1, pow_mul, hpm1, one_pow]
    · have hpp1 : u ^ (p + 1) = 1 := by
        rw [pow_succ, hpv, mul_comm, huv]
      rw [hfac1, mul_comm, pow_mul, hpp1, one_pow]
  have hl_mod : (lucas (2 * n) : Q5 p) = 1 := by
    have h0 : ((lucas (2 * n) - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have h1 : (lucas (2 * n) : ZMod p) = 1 := by
      push_cast at h0
      exact sub_eq_zero.mp h0
    ext
    · rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.re_one]; exact h1
    · rw [QuadraticAlgebra.im_intCast, QuadraticAlgebra.im_one]
  have hun_sum : u ^ n + v ^ n = 1 := by
    rw [huv_lucas n, hl_mod]
  have hun_vn : u ^ n * v ^ n = 1 := by
    rw [← mul_pow, huv, one_pow]
  have hun_cube : (u ^ n) ^ 3 = -1 := by
    have hquad : (u ^ n) ^ 2 - u ^ n + 1 = 0 := by
      have := congrArg (fun x => x * u ^ n) hun_sum
      linear_combination this - hun_vn
    linear_combination (u ^ n + 1) * hquad
  have hcop : Nat.Coprime n (p ^ 2 - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqn hqp2 => ?_
    have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
      have := hp.one_le
      zify [this, show 1 ≤ p ^ 2 by nlinarith]
      ring
    rw [hfac] at hqp2
    have hq_lt_p : q < p := by
      rcases hq.dvd_mul.mp hqp2 with hqm | hqp
      · have := Nat.le_of_dvd (by omega) hqm; omega
      · obtain ⟨k, hk⟩ := hp_odd
        have hpp1 : p + 1 = 2 * (k + 1) := by omega
        rw [hpp1] at hqp
        rcases hq.dvd_mul.mp hqp with hq2 | hqk
        · have := Nat.le_of_dvd (by decide) hq2; omega
        · have := Nat.le_of_dvd (by omega) hqk; omega
    have hmin_le : n.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
    omega
  have hp2_ge : 49 ≤ p ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hp7 hp7
  have hm_ge2 : 2 ≤ p ^ 2 - 1 := by omega
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c * n ≡ 1 [MOD p ^ 2 - 1] := by
    have : NeZero (p ^ 2 - 1) := ⟨by omega⟩
    let z : ZMod (p ^ 2 - 1) := (n : ZMod (p ^ 2 - 1))⁻¹
    refine ⟨z.val, ?_⟩
    rw [Nat.ModEq, ← ZMod.natCast_eq_natCast_iff']
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hunit : IsUnit (n : ZMod (p ^ 2 - 1)) := (ZMod.isUnit_iff_coprime n (p ^ 2 - 1)).mpr hcop
    exact ZMod.inv_mul_of_unit _ hunit
  have hcn_ge1 : 1 ≤ c * n := by
    by_contra h
    have h0 : c * n = 0 := by omega
    rw [h0] at hc
    have h1 : (p ^ 2 - 1) ∣ 1 := Nat.modEq_zero_iff_dvd.mp hc.symm
    have := Nat.le_of_dvd (by decide) h1
    omega
  have hdvd_sub : (p ^ 2 - 1) ∣ (c * n - 1) :=
    (Nat.modEq_iff_dvd' hcn_ge1).mp hc.symm
  obtain ⟨k, hk⟩ := hdvd_sub
  have hcn_eq : c * n = 1 + (p ^ 2 - 1) * k := by omega
  have hu_eq : u = (u ^ n) ^ c := by
    calc u = u * 1 := (mul_one u).symm
      _ = u * (u ^ (p ^ 2 - 1)) ^ k := by rw [hu_pow, one_pow]
      _ = u ^ (1 + (p ^ 2 - 1) * k) := by rw [pow_add, pow_one, pow_mul]
      _ = u ^ (c * n) := by rw [← hcn_eq]
      _ = (u ^ n) ^ c := by rw [mul_comm, pow_mul]
  have hu3 : u ^ 3 = (-1 : Q5 p) ^ c := by
    rw [hu_eq, ← pow_mul, mul_comm c 3, pow_mul, hun_cube]
  have hv3 : v ^ 3 = (-1 : Q5 p) ^ c := by
    have h1 : u ^ 3 * v ^ 3 = 1 := by rw [← mul_pow, huv, one_pow]
    rw [hu3] at h1
    have h2 : (-1 : Q5 p) ^ c * (-1 : Q5 p) ^ c = 1 := by
      rw [← mul_pow]; norm_num
    calc v ^ 3 = 1 * v ^ 3 := (one_mul _).symm
      _ = ((-1 : Q5 p) ^ c * (-1 : Q5 p) ^ c) * v ^ 3 := by rw [h2]
      _ = (-1 : Q5 p) ^ c * ((-1 : Q5 p) ^ c * v ^ 3) := by ring
      _ = (-1 : Q5 p) ^ c * 1 := by rw [h1]
      _ = (-1 : Q5 p) ^ c := mul_one _
  have hsum3 : u ^ 3 + v ^ 3 = (lucas 6 : Q5 p) := huv_lucas 3
  have hl6 : lucas 6 = 18 := rfl
  rw [hl6, hu3, hv3] at hsum3
  rcases Nat.even_or_odd c with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hpm : (-1 : Q5 p) ^ (r + r) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpm] at hsum3
    have hre : (1 : ZMod p) + 1 = (18 : ZMod p) := by
      have h := congrArg QuadraticAlgebra.re hsum3
      rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_intCast] at h
      simpa only [Int.cast_ofNat] using h
    have h16 : (16 : ZMod p) = 0 := by linear_combination -hre
    have hdvd16 : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp h16
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by exact hdvd16)
    have := Nat.le_of_dvd (by decide) hdvd2
    omega
  · have hpm : (-1 : Q5 p) ^ (2 * r + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    rw [hpm] at hsum3
    have hre : (-1 : ZMod p) + (-1 : ZMod p) = (18 : ZMod p) := by
      have h := congrArg QuadraticAlgebra.re hsum3
      rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one,
        QuadraticAlgebra.re_intCast] at h
      simpa only [Int.cast_ofNat] using h
    have h20 : (20 : ZMod p) = 0 := by linear_combination -hre
    have hdvd20 : p ∣ 20 := (ZMod.natCast_eq_zero_iff 20 p).mp h20
    have h20fac : 20 = 2 ^ 2 * 5 := by norm_num
    rw [h20fac] at hdvd20
    rcases hp.dvd_mul.mp hdvd20 with h2 | h5
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h2); omega
    · have := Nat.le_of_dvd (by decide) h5; omega

end OMA.S_oeis_a175386.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a175386.main := by
  intro n hn ⟨m, hm⟩
  have h1 : (2 * (n : ℚ)) * OMA.S_oeis_a175386.s n =
      (OMA.S_oeis_a175386.Proof.lucas (2 * n) : ℚ) - 1 :=
    OMA.S_oeis_a175386.Proof.two_mul_n_mul_s n (by omega)
  rw [hm] at h1
  have hZ : (2 * (n : ℤ)) * m = OMA.S_oeis_a175386.Proof.lucas (2 * n) - 1 := by
    exact_mod_cast h1
  have hdvd : (2 * (n : ℤ)) ∣ OMA.S_oeis_a175386.Proof.lucas (2 * n) - 1 := ⟨m, hZ.symm⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · have h4 : (4 : ℤ) ∣ OMA.S_oeis_a175386.Proof.lucas (2 * (k + k)) - 1 := by
      refine dvd_trans ?_ hdvd
      exact ⟨(k : ℤ), by push_cast; ring⟩
    have hL := OMA.S_oeis_a175386.Proof.lucas_two_mul (k + k)
    have hpow : (-1 : ℤ) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [hpow] at hL
    rw [hL] at h4
    obtain ⟨t, ht⟩ := h4
    set x := OMA.S_oeis_a175386.Proof.lucas (k + k)
    have hmul : (x * x) % 4 = ((x % 4) * (x % 4)) % 4 := Int.mul_emod x x 4
    have hsq_eq : x ^ 2 = x * x := sq x
    have hmod : (x * x - 3) % 4 = 0 := by omega
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with h | h | h | h <;> (rw [h] at hmul; omega)
  · set p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
    have hp_dvd : (p : ℤ) ∣ OMA.S_oeis_a175386.Proof.lucas (2 * n) - 1 :=
      dvd_trans (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_dvd_n) 2) hdvd
    have hp_odd : p ≠ 2 := by
      intro h2
      rw [h2] at hp_dvd_n
      obtain ⟨r, hr⟩ := hodd
      omega
    have hL := OMA.S_oeis_a175386.Proof.lucas_two_mul n
    obtain ⟨r, hr⟩ := hodd
    have hpow : (-1 : ℤ) ^ n = -1 := by
      rw [hr, pow_add, pow_mul]; norm_num
    rw [hpow] at hL
    have hL1 : OMA.S_oeis_a175386.Proof.lucas (2 * n) - 1 =
        OMA.S_oeis_a175386.Proof.lucas n ^ 2 + 1 := by linarith
    by_cases hp3 : p = 3
    · rw [hp3, hL1] at hp_dvd
      obtain ⟨t, ht⟩ := hp_dvd
      set x := OMA.S_oeis_a175386.Proof.lucas n
      have hmul : (x * x) % 3 = ((x % 3) * (x % 3)) % 3 := Int.mul_emod x x 3
      have hsq_eq : x ^ 2 = x * x := sq x
      have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
      rcases hx with h | h | h <;> (rw [h] at hmul; omega)
    · by_cases hp5 : p = 5
      · rw [hp5, hL1] at hp_dvd
        have hsq5 := OMA.S_oeis_a175386.Proof.lucas_sq_sub_five_fib_sq n
        rw [hpow] at hsq5
        have h5 : OMA.S_oeis_a175386.Proof.lucas n ^ 2 + 1 =
            5 * OMA.S_oeis_a175386.Proof.fibZ n ^ 2 - 3 := by linarith
        rw [h5] at hp_dvd
        obtain ⟨t, ht⟩ := hp_dvd
        omega
      · have hp7 : 7 ≤ p := by
          have h2le := hp.two_le
          by_contra hlt
          have h46 : p = 4 ∨ p = 6 := by omega
          rcases h46 with h4 | h6
          · rw [h4] at hp; exact (by decide : ¬ Nat.Prime 4) hp
          · rw [h6] at hp; exact (by decide : ¬ Nat.Prime 6) hp
        exact OMA.S_oeis_a175386.Proof.no_odd_prime_dvd_lucas_two_mul_sub_one
          hp hp7 rfl hp_dvd
