import OMAStatements.S_oeis_a246512

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace A246512Proof

open OMA.S_oeis_a246512 Filter Topology

/-! ### Part 1: Sum definition and elementary binomial step identities -/

def S (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n,
    (3 * k ^ 2 + 3 * k + 1) * ((n - 1).choose k) ^ 2 * ((n + k).choose k) ^ 2

lemma a_eq_S_div (n : ℕ) : a n = S n / n ^ 3 := rfl

lemma S_pos {n : ℕ} (hn : 1 ≤ n) : 0 < S n := by
  unfold S
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hle := Finset.single_le_sum
    (f := fun k => (3 * k ^ 2 + 3 * k + 1) * ((n - 1).choose k) ^ 2 * ((n + k).choose k) ^ 2)
    (fun _ _ => Nat.zero_le _) h0
  simp only [Nat.choose_zero_right, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    zero_add, one_pow, mul_one] at hle
  omega

lemma choose_step_top (m k : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
      (((m + 1 : ℕ) : ℝ) - (k : ℝ)) * ((m + 1).choose k : ℝ) := by
  by_cases hkm : k ≤ m
  · have hnat : (m + 1) * m.choose k = (m + 1 - k) * (m + 1).choose k := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hkm
      have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hkm)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hf : (m + 1 - k).factorial = (m + 1 - k) * (m - k).factorial := by
        rw [hsub, Nat.factorial_succ]
      have hpos : 0 < k.factorial * (m - k).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hpos
      calc (m + 1) * m.choose k * (k.factorial * (m - k).factorial)
          = (m + 1) * (m.choose k * k.factorial * (m - k).factorial) := by ring
        _ = (m + 1) * m.factorial := by rw [h1]
        _ = (m + 1).factorial := (Nat.factorial_succ m).symm
        _ = (m + 1).choose k * k.factorial * (m + 1 - k).factorial := h2.symm
        _ = (m + 1).choose k * k.factorial * ((m + 1 - k) * (m - k).factorial) := by rw [hf]
        _ = (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial) := by ring
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hnat
    push_cast [Nat.cast_sub (Nat.le_succ_of_le hkm)] at hcast ⊢
    linarith
  · by_cases hkeq : k = m + 1
    · subst hkeq
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]
      simp
    · have hgt1 : m < k := by omega
      have hgt2 : m + 1 < k := by omega
      rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
      simp

lemma choose_step_diag (m k : ℕ) :
    ((m + 1 : ℕ) : ℝ) * ((m + 1 + k).choose k : ℝ) =
      ((m + 1 + k : ℕ) : ℝ) * ((m + k).choose k : ℝ) := by
  have hnat : (m + 1) * (m + 1 + k).choose k = (m + 1 + k) * (m + k).choose k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k m)
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k (m + 1))
    rw [Nat.add_sub_cancel] at h1 h2
    have hpos : 0 < k.factorial * m.factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (m + 1) * (m + 1 + k).choose k * (k.factorial * m.factorial)
        = (m + 1 + k).choose k * k.factorial * ((m + 1) * m.factorial) := by ring
      _ = (m + 1 + k).choose k * k.factorial * (m + 1).factorial := by rw [Nat.factorial_succ]
      _ = (m + 1 + k).factorial := h2
      _ = (m + k + 1).factorial := by ring_nf
      _ = (m + k + 1) * (m + k).factorial := Nat.factorial_succ (m + k)
      _ = (m + 1 + k) * ((m + k).choose k * k.factorial * m.factorial) := by rw [h1]; ring
      _ = (m + 1 + k) * (m + k).choose k * (k.factorial * m.factorial) := by ring
  exact_mod_cast hnat

lemma choose_step_right (m k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
      ((m : ℝ) - (k : ℝ)) * (m.choose k : ℝ) := by
  by_cases hkm : k ≤ m
  · have hnat : m.choose (k + 1) * (k + 1) = m.choose k * (m - k) := by
      have h := Nat.choose_succ_right_eq m k
      linarith
    have hcast := congrArg (fun x : ℕ => (x : ℝ)) hnat
    push_cast [Nat.cast_sub hkm] at hcast ⊢
    linarith
  · have hgt1 : m < k := by omega
    have hgt2 : m < k + 1 := by omega
    rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2]
    simp

lemma choose_step_diag_right (n k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * ((n + (k + 1)).choose (k + 1) : ℝ) =
      ((n + k + 1 : ℕ) : ℝ) * ((n + k).choose k : ℝ) := by
  have hnat : (n + k + 1).choose (k + 1) * (k + 1) = (n + k + 1) * (n + k).choose k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n)
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (k + 1) n)
    have hs1 : n + k - k = n := Nat.add_sub_cancel n k
    have hs2 : n + (k + 1) - (k + 1) = n := Nat.add_sub_cancel n (k + 1)
    have heq : n + (k + 1) = n + k + 1 := by omega
    rw [hs1] at h1
    rw [hs2, heq] at h2
    have hpos : 0 < k.factorial * n.factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (n + k + 1).choose (k + 1) * (k + 1) * (k.factorial * n.factorial)
        = (n + k + 1).choose (k + 1) * ((k + 1) * k.factorial) * n.factorial := by ring
      _ = (n + k + 1).choose (k + 1) * (k + 1).factorial * n.factorial := by rw [Nat.factorial_succ]
      _ = (n + k + 1).factorial := h2
      _ = (n + k + 1) * (n + k).factorial := Nat.factorial_succ (n + k)
      _ = (n + k + 1) * ((n + k).choose k * k.factorial * n.factorial) := by rw [h1]
      _ = (n + k + 1) * (n + k).choose k * (k.factorial * n.factorial) := by ring
  have hcast := congrArg (fun x : ℕ => (x : ℝ)) hnat
  push_cast at hcast
  have heq : n + (k + 1) = n + k + 1 := by omega
  rw [heq]
  push_cast
  linarith

/-! ### Part 2: Exact 4-term Zeilberger recurrence for S(n) -/

def c0_S (x : ℝ) : ℝ :=
  -(x + 1) ^ 3 * (x + 2) ^ 2 * (2 * x + 5) * (3 * x ^ 2 + 12 * x + 11) * (6 * x ^ 2 + 24 * x + 25)

def c1_S (x : ℝ) : ℝ :=
  (x + 2) ^ 2 * (2 * x + 5) *
    (630 * x ^ 7 + 6552 * x ^ 6 + 28137 * x ^ 5 + 64134 * x ^ 4 +
      82777 * x ^ 3 + 59512 * x ^ 2 + 21646 * x + 3076)

def c2_S (x : ℝ) : ℝ :=
  -(x + 1) ^ 2 * (2 * x + 1) *
    (630 * x ^ 7 + 6678 * x ^ 6 + 29271 * x ^ 5 + 68751 * x ^ 4 +
      93469 * x ^ 3 + 73445 * x ^ 2 + 30640 * x + 5072)

def c3_S (x : ℝ) : ℝ :=
  (x + 1) ^ 2 * (x + 2) ^ 3 * (2 * x + 1) * (3 * x ^ 2 + 6 * x + 2) * (6 * x ^ 2 + 12 * x + 7)

def Q_cert (n k : ℝ) : ℝ :=
  4 * (2 * n + 1) * (2 * n + 3) * (2 * n + 5) * (
    (216 * n ^ 12 + 3888 * n ^ 11 + 30960 * n ^ 10 + 143640 * n ^ 9 + 429513 * n ^ 8 +
      861804 * n ^ 7 + 1164762 * n ^ 6 + 1024488 * n ^ 5 + 524815 * n ^ 4 + 95352 * n ^ 3 -
      41146 * n ^ 2 - 23268 * n - 3300) * k ^ 5 +
    (-648 * n ^ 12 - 11664 * n ^ 11 - 91998 * n ^ 10 - 417690 * n ^ 9 - 1201977 * n ^ 8 -
      2261088 * n ^ 7 - 2726204 * n ^ 6 - 1876086 * n ^ 5 - 333661 * n ^ 4 + 557256 * n ^ 3 +
      484992 * n ^ 2 + 159408 * n + 19800) * k ^ 4 +
    (-432 * n ^ 14 - 9072 * n ^ 13 - 86094 * n ^ 12 - 488268 * n ^ 11 - 1846050 * n ^ 10 -
      4922136 * n ^ 9 - 9570823 * n ^ 8 - 13893096 * n ^ 7 - 15362860 * n ^ 6 - 13190508 * n ^ 5 -
      8888019 * n ^ 4 - 4617252 * n ^ 3 - 1724722 * n ^ 2 - 401484 * n - 42900) * k ^ 3 +
    (1296 * n ^ 14 + 27216 * n ^ 13 + 259164 * n ^ 12 + 1480680 * n ^ 11 + 5659848 * n ^ 10 +
      15282108 * n ^ 9 + 29999332 * n ^ 8 + 43419360 * n ^ 7 + 46516884 * n ^ 6 + 36745488 * n ^ 5 +
      21172512 * n ^ 4 + 8732628 * n ^ 3 + 2489660 * n ^ 2 + 450816 * n + 39600) * k ^ 2 +
    (-1008 * n ^ 14 - 21168 * n ^ 13 - 201576 * n ^ 12 - 1151712 * n ^ 11 - 4402114 * n ^ 10 -
      11880294 * n ^ 9 - 23284244 * n ^ 8 - 33564588 * n ^ 7 - 35635062 * n ^ 6 - 27619866 * n ^ 5 -
      15319040 * n ^ 4 - 5871180 * n ^ 3 - 1464436 * n ^ 2 - 211872 * n - 13200) * k +
    (288 * n ^ 14 + 6048 * n ^ 13 + 57570 * n ^ 12 + 328644 * n ^ 11 + 1254230 * n ^ 10 +
      3375984 * n ^ 9 + 6586682 * n ^ 8 + 9420036 * n ^ 7 + 9862122 * n ^ 6 + 7453296 * n ^ 5 +
      3945076 * n ^ 4 + 1381848 * n ^ 3 + 286288 * n ^ 2 + 26400 * n))

lemma zeilberger_poly_id (n k : ℝ) :
    (3 * k ^ 2 + 3 * k + 1) * (
      c0_S n * ((n - k) * (n + 1 - k) * (n + 2 - k)) ^ 2 * ((n + 1) * (n + 2) * (n + 3)) ^ 2 +
      c1_S n * ((n + 1 - k) * (n + 2 - k) * (n + 1 + k)) ^ 2 * (n * (n + 2) * (n + 3)) ^ 2 +
      c2_S n * ((n + 2 - k) * (n + 1 + k) * (n + 2 + k)) ^ 2 * (n * (n + 1) * (n + 3)) ^ 2 +
      c3_S n * ((n + 1 + k) * (n + 2 + k) * (n + 3 + k)) ^ 2 * (n * (n + 1) * (n + 2)) ^ 2) =
    Q_cert n (k + 1) * (n + 2 - k) ^ 2 * (n + 1 + k) ^ 2 - Q_cert n k * k ^ 4 := by
  unfold c0_S c1_S c2_S c3_S Q_cert
  ring

def F_real (n k : ℕ) : ℝ :=
  ((3 * k ^ 2 + 3 * k + 1 : ℕ) : ℝ) * (((n - 1).choose k : ℝ) ^ 2) * (((n + k).choose k : ℝ) ^ 2)

lemma S_eq_sum_F_pos {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (S n : ℝ) = ∑ k ∈ Finset.range m, F_real n k := by
  unfold S F_real
  push_cast
  apply Finset.sum_subset (Finset.range_mono hnm)
  intro k _ hkn
  simp only [Finset.mem_range, not_lt] at hkn
  have hlt : n - 1 < k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  ring

lemma S_recurrence {n : ℕ} (hn : 1 ≤ n) :
    c0_S n * (S n : ℝ) + c1_S n * (S (n + 1) : ℝ) +
      c2_S n * (S (n + 2) : ℝ) + c3_S n * (S (n + 3) : ℝ) = 0 := by
  set x : ℝ := (n : ℝ)
  set D : ℝ := x ^ 2 * (x + 1) ^ 4 * (x + 2) ^ 4 * (x + 3) ^ 2
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr hn
  have hDpos : 0 < D := by positivity
  suffices hD : D * (c0_S x * (S n : ℝ) + c1_S x * (S (n + 1) : ℝ) +
      c2_S x * (S (n + 2) : ℝ) + c3_S x * (S (n + 3) : ℝ)) = 0 by
    exact (mul_eq_zero.mp hD).resolve_left (ne_of_gt hDpos)
  rw [S_eq_sum_F_pos hn (by omega : n ≤ n + 3),
      S_eq_sum_F_pos (by omega) (by omega : n + 1 ≤ n + 3),
      S_eq_sum_F_pos (by omega) (by omega : n + 2 ≤ n + 3),
      S_eq_sum_F_pos (by omega) le_rfl]
  simp_rw [mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  set G : ℕ → ℝ := fun k =>
    Q_cert x k * (k : ℝ) ^ 4 * (((n + 2).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2)
  have hterm : ∀ k : ℕ,
      D * (c0_S x * F_real n k) + D * (c1_S x * F_real (n + 1) k) +
      D * (c2_S x * F_real (n + 2) k) + D * (c3_S x * F_real (n + 3) k) =
      G (k + 1) - G k := by
    intro k
    have ht0 : x * ((n - 1).choose k : ℝ) = (x - (k : ℝ)) * (n.choose k : ℝ) := by
      have h := choose_step_top (n - 1) k
      have h1 : n - 1 + 1 = n := by omega
      rw [h1] at h
      exact h
    have ht1 : (x + 1) * (n.choose k : ℝ) = (x + 1 - (k : ℝ)) * ((n + 1).choose k : ℝ) := by
      simpa [x, Nat.cast_add, Nat.cast_one] using choose_step_top n k
    have ht2 : (x + 2) * ((n + 1).choose k : ℝ) = (x + 2 - (k : ℝ)) * ((n + 2).choose k : ℝ) := by
      have h := choose_step_top (n + 1) k
      have heq : n + 1 + 1 = n + 2 := by omega
      rw [heq] at h
      push_cast at h
      linarith
    have hd1 : (x + 1) * ((n + 1 + k).choose k : ℝ) = (x + 1 + (k : ℝ)) * ((n + k).choose k : ℝ) := by
      simpa [x, Nat.cast_add, Nat.cast_one] using choose_step_diag n k
    have hd2 : (x + 2) * ((n + 2 + k).choose k : ℝ) = (x + 2 + (k : ℝ)) * ((n + 1 + k).choose k : ℝ) := by
      have h := choose_step_diag (n + 1) k
      have heq1 : n + 1 + 1 + k = n + 2 + k := by omega
      rw [heq1] at h
      simpa [x, Nat.cast_add, Nat.cast_one, add_assoc] using h
    have hd3 : (x + 3) * ((n + 3 + k).choose k : ℝ) = (x + 3 + (k : ℝ)) * ((n + 2 + k).choose k : ℝ) := by
      have h := choose_step_diag (n + 2) k
      have heq1 : n + 2 + 1 + k = n + 3 + k := by omega
      rw [heq1] at h
      simpa [x, Nat.cast_add, Nat.cast_one, add_assoc] using h
    have hr1 : ((k : ℝ) + 1) * ((n + 2).choose (k + 1) : ℝ) =
        (x + 2 - (k : ℝ)) * ((n + 2).choose k : ℝ) := by
      simpa [x, Nat.cast_add, Nat.cast_one] using choose_step_right (n + 2) k
    have hr2 : ((k : ℝ) + 1) * ((n + (k + 1)).choose (k + 1) : ℝ) =
        (x + 1 + (k : ℝ)) * ((n + k).choose k : ℝ) := by
      have h := choose_step_diag_right n k
      push_cast at h
      linarith
    have hch0 : x * (x + 1) * (x + 2) * ((n - 1).choose k : ℝ) =
        (x - k) * (x + 1 - k) * (x + 2 - k) * ((n + 2).choose k : ℝ) := by
      calc x * (x + 1) * (x + 2) * ((n - 1).choose k : ℝ)
          = (x + 1) * (x + 2) * (x * ((n - 1).choose k : ℝ)) := by ring
        _ = (x + 1) * (x + 2) * ((x - k) * (n.choose k : ℝ)) := by rw [ht0]
        _ = (x - k) * (x + 2) * ((x + 1) * (n.choose k : ℝ)) := by ring
        _ = (x - k) * (x + 2) * ((x + 1 - k) * ((n + 1).choose k : ℝ)) := by rw [ht1]
        _ = (x - k) * (x + 1 - k) * ((x + 2) * ((n + 1).choose k : ℝ)) := by ring
        _ = (x - k) * (x + 1 - k) * ((x + 2 - k) * ((n + 2).choose k : ℝ)) := by rw [ht2]
        _ = (x - k) * (x + 1 - k) * (x + 2 - k) * ((n + 2).choose k : ℝ) := by ring
    have hch1 : (x + 1) * (x + 2) * (n.choose k : ℝ) =
        (x + 1 - k) * (x + 2 - k) * ((n + 2).choose k : ℝ) := by
      calc (x + 1) * (x + 2) * (n.choose k : ℝ)
          = (x + 2) * ((x + 1) * (n.choose k : ℝ)) := by ring
        _ = (x + 2) * ((x + 1 - k) * ((n + 1).choose k : ℝ)) := by rw [ht1]
        _ = (x + 1 - k) * ((x + 2) * ((n + 1).choose k : ℝ)) := by ring
        _ = (x + 1 - k) * ((x + 2 - k) * ((n + 2).choose k : ℝ)) := by rw [ht2]
        _ = (x + 1 - k) * (x + 2 - k) * ((n + 2).choose k : ℝ) := by ring
    have hdg2 : (x + 1) * (x + 2) * ((n + 2 + k).choose k : ℝ) =
        (x + 1 + k) * (x + 2 + k) * ((n + k).choose k : ℝ) := by
      calc (x + 1) * (x + 2) * ((n + 2 + k).choose k : ℝ)
          = (x + 1) * ((x + 2) * ((n + 2 + k).choose k : ℝ)) := by ring
        _ = (x + 1) * ((x + 2 + k) * ((n + 1 + k).choose k : ℝ)) := by rw [hd2]
        _ = (x + 2 + k) * ((x + 1) * ((n + 1 + k).choose k : ℝ)) := by ring
        _ = (x + 2 + k) * ((x + 1 + k) * ((n + k).choose k : ℝ)) := by rw [hd1]
        _ = (x + 1 + k) * (x + 2 + k) * ((n + k).choose k : ℝ) := by ring
    have hdg3 : (x + 1) * (x + 2) * (x + 3) * ((n + 3 + k).choose k : ℝ) =
        (x + 1 + k) * (x + 2 + k) * (x + 3 + k) * ((n + k).choose k : ℝ) := by
      calc (x + 1) * (x + 2) * (x + 3) * ((n + 3 + k).choose k : ℝ)
          = (x + 1) * (x + 2) * ((x + 3) * ((n + 3 + k).choose k : ℝ)) := by ring
        _ = (x + 1) * (x + 2) * ((x + 3 + k) * ((n + 2 + k).choose k : ℝ)) := by rw [hd3]
        _ = (x + 3 + k) * ((x + 1) * (x + 2) * ((n + 2 + k).choose k : ℝ)) := by ring
        _ = (x + 3 + k) * ((x + 1 + k) * (x + 2 + k) * ((n + k).choose k : ℝ)) := by rw [hdg2]
        _ = (x + 1 + k) * (x + 2 + k) * (x + 3 + k) * ((n + k).choose k : ℝ) := by ring
    set B : ℝ := ((n + 2).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2
    have hF0 : D * F_real n k =
        (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x - k) * (x + 1 - k) * (x + 2 - k)) ^ 2 *
          ((x + 1) * (x + 2) * (x + 3)) ^ 2 * B := by
      unfold F_real; push_cast
      calc D * ((3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((n - 1).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2)
          = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * (x * (x + 1) * (x + 2) * ((n - 1).choose k : ℝ)) ^ 2 *
              ((x + 1) * (x + 2) * (x + 3)) ^ 2 * ((n + k).choose k : ℝ) ^ 2 := by
            simp only [D]; ring
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x - k) * (x + 1 - k) * (x + 2 - k) * ((n + 2).choose k : ℝ)) ^ 2 *
              ((x + 1) * (x + 2) * (x + 3)) ^ 2 * ((n + k).choose k : ℝ) ^ 2 := by rw [hch0]
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x - k) * (x + 1 - k) * (x + 2 - k)) ^ 2 *
              ((x + 1) * (x + 2) * (x + 3)) ^ 2 * B := by simp only [B]; ring
    have hF1 : D * F_real (n + 1) k =
        (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 1 - k) * (x + 2 - k) * (x + 1 + k)) ^ 2 *
          (x * (x + 2) * (x + 3)) ^ 2 * B := by
      unfold F_real; simp only [Nat.add_sub_cancel]; push_cast
      calc D * ((3 * (k : ℝ) ^ 2 + 3 * k + 1) * (n.choose k : ℝ) ^ 2 * ((n + 1 + k).choose k : ℝ) ^ 2)
          = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 1) * (x + 2) * (n.choose k : ℝ)) ^ 2 *
              ((x + 1) * ((n + 1 + k).choose k : ℝ)) ^ 2 * (x * (x + 2) * (x + 3)) ^ 2 := by
            simp only [D]; ring
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 1 - k) * (x + 2 - k) * ((n + 2).choose k : ℝ)) ^ 2 *
              ((x + 1 + k) * ((n + k).choose k : ℝ)) ^ 2 * (x * (x + 2) * (x + 3)) ^ 2 := by
            rw [hch1, hd1]
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 1 - k) * (x + 2 - k) * (x + 1 + k)) ^ 2 *
              (x * (x + 2) * (x + 3)) ^ 2 * B := by simp only [B]; ring
    have hF2 : D * F_real (n + 2) k =
        (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 2 - k) * (x + 1 + k) * (x + 2 + k)) ^ 2 *
          (x * (x + 1) * (x + 3)) ^ 2 * B := by
      unfold F_real
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]; push_cast
      calc D * ((3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((n + 1).choose k : ℝ) ^ 2 * ((n + 2 + k).choose k : ℝ) ^ 2)
          = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 2) * ((n + 1).choose k : ℝ)) ^ 2 *
              ((x + 1) * (x + 2) * ((n + 2 + k).choose k : ℝ)) ^ 2 * (x * (x + 1) * (x + 3)) ^ 2 := by
            simp only [D]; ring
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 2 - k) * ((n + 2).choose k : ℝ)) ^ 2 *
              ((x + 1 + k) * (x + 2 + k) * ((n + k).choose k : ℝ)) ^ 2 * (x * (x + 1) * (x + 3)) ^ 2 := by
            rw [ht2, hdg2]
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 2 - k) * (x + 1 + k) * (x + 2 + k)) ^ 2 *
              (x * (x + 1) * (x + 3)) ^ 2 * B := by simp only [B]; ring
    have hF3 : D * F_real (n + 3) k =
        (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 1 + k) * (x + 2 + k) * (x + 3 + k)) ^ 2 *
          (x * (x + 1) * (x + 2)) ^ 2 * B := by
      unfold F_real
      have hsub : n + 3 - 1 = n + 2 := by omega
      rw [hsub]; push_cast
      calc D * ((3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((n + 2).choose k : ℝ) ^ 2 * ((n + 3 + k).choose k : ℝ) ^ 2)
          = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((n + 2).choose k : ℝ) ^ 2 *
              ((x + 1) * (x + 2) * (x + 3) * ((n + 3 + k).choose k : ℝ)) ^ 2 * (x * (x + 1) * (x + 2)) ^ 2 := by
            simp only [D]; ring
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((n + 2).choose k : ℝ) ^ 2 *
              ((x + 1 + k) * (x + 2 + k) * (x + 3 + k) * ((n + k).choose k : ℝ)) ^ 2 * (x * (x + 1) * (x + 2)) ^ 2 := by
            rw [hdg3]
        _ = (3 * (k : ℝ) ^ 2 + 3 * k + 1) * ((x + 1 + k) * (x + 2 + k) * (x + 3 + k)) ^ 2 *
              (x * (x + 1) * (x + 2)) ^ 2 * B := by simp only [B]; ring
    have hG1 : G (k + 1) = Q_cert x ((k : ℝ) + 1) * (x + 2 - k) ^ 2 * (x + 1 + k) ^ 2 * B := by
      simp only [G, B, Nat.cast_add, Nat.cast_one]
      calc Q_cert x ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 4 *
              (((n + 2).choose (k + 1) : ℝ) ^ 2 * ((n + (k + 1)).choose (k + 1) : ℝ) ^ 2)
          = Q_cert x ((k : ℝ) + 1) * (((k : ℝ) + 1) * ((n + 2).choose (k + 1) : ℝ)) ^ 2 *
              (((k : ℝ) + 1) * ((n + (k + 1)).choose (k + 1) : ℝ)) ^ 2 := by ring
        _ = Q_cert x ((k : ℝ) + 1) * ((x + 2 - k) * ((n + 2).choose k : ℝ)) ^ 2 *
              ((x + 1 + k) * ((n + k).choose k : ℝ)) ^ 2 := by rw [hr1, hr2]
        _ = Q_cert x ((k : ℝ) + 1) * (x + 2 - k) ^ 2 * (x + 1 + k) ^ 2 *
              (((n + 2).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2) := by ring
    have hG0 : G k = Q_cert x k * (k : ℝ) ^ 4 * B := rfl
    have hpoly := zeilberger_poly_id x k
    calc D * (c0_S x * F_real n k) + D * (c1_S x * F_real (n + 1) k) +
          D * (c2_S x * F_real (n + 2) k) + D * (c3_S x * F_real (n + 3) k)
        = c0_S x * (D * F_real n k) + c1_S x * (D * F_real (n + 1) k) +
          c2_S x * (D * F_real (n + 2) k) + c3_S x * (D * F_real (n + 3) k) := by ring
      _ = ((3 * (k : ℝ) ^ 2 + 3 * k + 1) * (
            c0_S x * ((x - k) * (x + 1 - k) * (x + 2 - k)) ^ 2 * ((x + 1) * (x + 2) * (x + 3)) ^ 2 +
            c1_S x * ((x + 1 - k) * (x + 2 - k) * (x + 1 + k)) ^ 2 * (x * (x + 2) * (x + 3)) ^ 2 +
            c2_S x * ((x + 2 - k) * (x + 1 + k) * (x + 2 + k)) ^ 2 * (x * (x + 1) * (x + 3)) ^ 2 +
            c3_S x * ((x + 1 + k) * (x + 2 + k) * (x + 3 + k)) ^ 2 * (x * (x + 1) * (x + 2)) ^ 2)) * B := by
          rw [hF0, hF1, hF2, hF3]; ring
      _ = (Q_cert x ((k : ℝ) + 1) * (x + 2 - k) ^ 2 * (x + 1 + k) ^ 2 - Q_cert x k * (k : ℝ) ^ 4) * B := by
          rw [hpoly]
      _ = G (k + 1) - G k := by rw [hG1, hG0]; ring
  calc ∑ k ∈ Finset.range (n + 3),
        (D * (c0_S x * F_real n k) + D * (c1_S x * F_real (n + 1) k) +
         D * (c2_S x * F_real (n + 2) k) + D * (c3_S x * F_real (n + 3) k))
      = ∑ k ∈ Finset.range (n + 3), (G (k + 1) - G k) :=
        Finset.sum_congr rfl (fun k _ => hterm k)
    _ = G (n + 3) - G 0 := Finset.sum_range_sub G (n + 3)
    _ = 0 := by
        simp only [G, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (n + 2)), Nat.cast_zero,
          zero_pow (by norm_num : 4 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
          sub_self]

/-! ### Part 3: Recurrence for b(n) = S(n)/n^3 and its ratio R(n) = b(n+1)/b(n) -/

noncomputable def b (n : ℕ) : ℝ := (S n : ℝ) / (n : ℝ) ^ 3

noncomputable def R (n : ℕ) : ℝ := b (n + 1) / b n

def P0 (x : ℝ) : ℝ :=
  x ^ 3 * (x + 1) * (2 * x + 5) * (3 * x ^ 2 + 12 * x + 11) * (6 * x ^ 2 + 24 * x + 25)

def P1 (x : ℝ) : ℝ :=
  (x + 1) * (2 * x + 5) *
    (630 * x ^ 7 + 6552 * x ^ 6 + 28137 * x ^ 5 + 64134 * x ^ 4 +
      82777 * x ^ 3 + 59512 * x ^ 2 + 21646 * x + 3076)

def P2 (x : ℝ) : ℝ :=
  (x + 2) * (2 * x + 1) *
    (630 * x ^ 7 + 6678 * x ^ 6 + 29271 * x ^ 5 + 68751 * x ^ 4 +
      93469 * x ^ 3 + 73445 * x ^ 2 + 30640 * x + 5072)

def P3 (x : ℝ) : ℝ :=
  (x + 2) * (x + 3) ^ 3 * (2 * x + 1) * (3 * x ^ 2 + 6 * x + 2) * (6 * x ^ 2 + 12 * x + 7)

lemma b_pos {n : ℕ} (hn : 1 ≤ n) : 0 < b n := by
  unfold b
  exact div_pos (Nat.cast_pos.mpr (S_pos hn)) (pow_pos (Nat.cast_pos.mpr hn) 3)

lemma R_pos {n : ℕ} (hn : 1 ≤ n) : 0 < R n :=
  div_pos (b_pos (by omega)) (b_pos hn)

lemma b_recurrence {n : ℕ} (hn : 1 ≤ n) :
    P3 n * b (n + 3) - P2 n * b (n + 2) + P1 n * b (n + 1) - P0 n * b n = 0 := by
  have hS := S_recurrence hn
  set x : ℝ := (n : ℝ)
  have hx0 : x ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hx1 : x + 1 ≠ 0 := by positivity
  have hx2 : x + 2 ≠ 0 := by positivity
  have hx3 : x + 3 ≠ 0 := by positivity
  have hb0 : (S n : ℝ) = x ^ 3 * b n := by unfold b; field_simp; rfl
  have hb1 : (S (n + 1) : ℝ) = (x + 1) ^ 3 * b (n + 1) := by
    unfold b; push_cast; field_simp; rfl
  have hb2 : (S (n + 2) : ℝ) = (x + 2) ^ 3 * b (n + 2) := by
    unfold b; push_cast; field_simp; rfl
  have hb3 : (S (n + 3) : ℝ) = (x + 3) ^ 3 * b (n + 3) := by
    unfold b; push_cast; field_simp; rfl
  rw [hb0, hb1, hb2, hb3] at hS
  have hfac : (x + 1) ^ 2 * (x + 2) ^ 2 *
      (P3 x * b (n + 3) - P2 x * b (n + 2) + P1 x * b (n + 1) - P0 x * b n) =
      c0_S x * (x ^ 3 * b n) + c1_S x * ((x + 1) ^ 3 * b (n + 1)) +
      c2_S x * ((x + 2) ^ 3 * b (n + 2)) + c3_S x * ((x + 3) ^ 3 * b (n + 3)) := by
    unfold P0 P1 P2 P3 c0_S c1_S c2_S c3_S
    ring
  rw [hS] at hfac
  have hpos : (x + 1) ^ 2 * (x + 2) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp hfac).resolve_left hpos

lemma R_recurrence {n : ℕ} (hn : 1 ≤ n) :
    P3 n * R (n + 2) * R (n + 1) * R n - P2 n * R (n + 1) * R n + P1 n * R n - P0 n = 0 := by
  have hb := b_recurrence hn
  have hb0 : b n ≠ 0 := ne_of_gt (b_pos hn)
  have hb1 : b (n + 1) ≠ 0 := ne_of_gt (b_pos (by omega))
  have hb2 : b (n + 2) ≠ 0 := ne_of_gt (b_pos (by omega))
  have h1 : b (n + 1) = R n * b n := by unfold R; field_simp
  have h2 : b (n + 2) = R (n + 1) * R n * b n := by
    have : b (n + 2) = R (n + 1) * b (n + 1) := by unfold R; field_simp
    rw [this, h1]; ring
  have h3 : b (n + 3) = R (n + 2) * R (n + 1) * R n * b n := by
    have : b (n + 3) = R (n + 2) * b (n + 2) := by unfold R; field_simp
    rw [this, h2]; ring
  rw [h1, h2, h3] at hb
  have hfac : (P3 n * R (n + 2) * R (n + 1) * R n - P2 n * R (n + 1) * R n + P1 n * R n - P0 n) *
      b n = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_right hb0

/-! ### Part 4: Exact values for small n (1 ≤ n ≤ 13) -/

lemma S_1 : S 1 = 1 := by decide
lemma S_2 : S 2 = 64 := by decide
lemma S_3 : S 3 = 2349 := by decide
lemma S_4 : S 4 = 85376 := by decide
lemma S_5 : S 5 = 3130625 := by decide
lemma S_6 : S 6 = 114281280 := by decide
lemma S_7 : S 7 = 4142217205 := by decide
lemma S_8 : S 8 = 149149434880 := by decide
lemma S_9 : S 9 = 5340205916505 := by decide
lemma S_10 : S 10 = 190294925864000 := by decide
lemma S_11 : S 11 = 6753805249801973 := by decide
lemma S_12 : S 12 = 238880300916776832 := by decide
lemma S_13 : S 13 = 8424252226381913857 := by decide

lemma a_1 : a 1 = 1 := by rw [a_eq_S_div, S_1]; norm_num
lemma a_2 : a 2 = 8 := by rw [a_eq_S_div, S_2]; norm_num
lemma a_3 : a 3 = 87 := by rw [a_eq_S_div, S_3]; norm_num
lemma a_4 : a 4 = 1334 := by rw [a_eq_S_div, S_4]; norm_num
lemma a_5 : a 5 = 25045 := by rw [a_eq_S_div, S_5]; norm_num
lemma a_6 : a 6 = 529080 := by rw [a_eq_S_div, S_6]; norm_num
lemma a_7 : a 7 = 12076435 := by rw [a_eq_S_div, S_7]; norm_num
lemma a_8 : a 8 = 291307490 := by rw [a_eq_S_div, S_8]; norm_num
lemma a_9 : a 9 = 7325385345 := by rw [a_eq_S_div, S_9]; norm_num
lemma a_10 : a 10 = 190294925864 := by rw [a_eq_S_div, S_10]; norm_num
lemma a_11 : a 11 = 5074233846583 := by rw [a_eq_S_div, S_11]; norm_num
lemma a_12 : a 12 = 138240914882394 := by rw [a_eq_S_div, S_12]; norm_num
lemma a_13 : a 13 = 3834434331534781 := by rw [a_eq_S_div, S_13]; norm_num

lemma b_11 : b 11 = 5074233846583 := by unfold b; rw [S_11]; norm_num
lemma b_12 : b 12 = 138240914882394 := by unfold b; rw [S_12]; norm_num
lemma b_13 : b 13 = 3834434331534781 := by unfold b; rw [S_13]; norm_num

/-! ### Part 5: Tight barrier L(n) < R(n) < U(n) for all n ≥ 11 -/

noncomputable def lam : ℝ := 17 + 12 * Real.sqrt 2

noncomputable def L (x : ℝ) : ℝ := lam * (2 * x ^ 2 - 5 * x + 7) / (2 * x ^ 2)

noncomputable def U (x : ℝ) : ℝ := lam * (2 * x ^ 2 - 5 * x + 9) / (2 * x ^ 2)

lemma sqrt2_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

lemma sqrt2_lt : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

lemma lam_gt : (33 : ℝ) < lam := by
  unfold lam; linarith [sqrt2_gt]

lemma lam_lt : lam < (34 : ℝ) := by
  unfold lam; linarith [sqrt2_lt]

lemma L_pos {x : ℝ} (hx : 11 ≤ x) : 0 < L x := by
  unfold L
  have hlam : 0 < lam := by linarith [lam_gt]
  have hnum : 0 < 2 * x ^ 2 - 5 * x + 7 := by nlinarith
  positivity

lemma U_pos {x : ℝ} (hx : 11 ≤ x) : 0 < U x := by
  unfold U
  have hlam : 0 < lam := by linarith [lam_gt]
  have hnum : 0 < 2 * x ^ 2 - 5 * x + 9 := by nlinarith
  positivity

lemma L_ge_20 {x : ℝ} (hx : 11 ≤ x) : 20 ≤ L x := by
  unfold L
  have hlam : 33 < lam := lam_gt
  have hnum : 0 < 2 * x ^ 2 - 5 * x + 7 := by nlinarith
  have hx2 : 0 < 2 * x ^ 2 := by positivity
  rw [le_div_iff₀ hx2]
  nlinarith

lemma low_barrier_poly {x : ℝ} (hx : 11 ≤ x) :
    0 < 2 * (x + 2) ^ 2 * P2 x * (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 7)) *
          (lam * (2 * x ^ 2 - 5 * x + 9)) -
        4 * (x + 1) ^ 2 * (x + 2) ^ 2 * P1 x * (lam * (2 * x ^ 2 - 5 * x + 9)) +
        8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * P0 x -
        P3 x * (lam * (2 * (x + 2) ^ 2 - 5 * (x + 2) + 7)) *
          (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 7)) * (lam * (2 * x ^ 2 - 5 * x + 9)) := by
  set m : ℝ := x - 11
  have hm : 0 ≤ m := by linarith
  have hxm : x = m + 11 := by ring
  rw [hxm]
  set s2 : ℝ := Real.sqrt 2
  have hs2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hsq]
  have hid :
      2 * (m + 11 + 2) ^ 2 * P2 (m + 11) * (lam * (2 * (m + 11 + 1) ^ 2 - 5 * (m + 11 + 1) + 7)) *
          (lam * (2 * (m + 11) ^ 2 - 5 * (m + 11) + 9)) -
        4 * (m + 11 + 1) ^ 2 * (m + 11 + 2) ^ 2 * P1 (m + 11) *
          (lam * (2 * (m + 11) ^ 2 - 5 * (m + 11) + 9)) +
        8 * (m + 11) ^ 2 * (m + 11 + 1) ^ 2 * (m + 11 + 2) ^ 2 * P0 (m + 11) -
        P3 (m + 11) * (lam * (2 * (m + 11 + 2) ^ 2 - 5 * (m + 11 + 2) + 7)) *
          (lam * (2 * (m + 11 + 1) ^ 2 - 5 * (m + 11 + 1) + 7)) *
          (lam * (2 * (m + 11) ^ 2 - 5 * (m + 11) + 9)) =
      (2975328 * m ^ 13 + 428259708 * m ^ 12 + 28326267642 * m ^ 11 + 1139447062086 * m ^ 10 +
        31083123514383 * m ^ 9 + 606790590234380 * m ^ 8 + 8713308924262182 * m ^ 7 +
        93079357958013722 * m ^ 6 + 738571947557831217 * m ^ 5 + 4290619040461989340 * m ^ 4 +
        17687534779369690168 * m ^ 3 + 48796171658770797348 * m ^ 2 +
        80243709451737469952 * m + 58804549943660527552) +
      (2103840 * m ^ 13 + 302821344 * m ^ 12 + 20029518360 * m ^ 11 + 805708239072 * m ^ 10 +
        21979185761724 * m ^ 9 + 429071937946632 * m ^ 8 + 6161409613944024 * m ^ 7 +
        65819999453759760 * m ^ 6 + 522284726445899364 * m ^ 5 + 3034226398502429832 * m ^ 4 +
        12508748623599658032 * m ^ 3 + 34511065277959785024 * m ^ 2 +
        56757278596073310336 * m + 41598695264665523712) * s2 := by
    unfold P0 P1 P2 P3 lam
    ring_nf
    rw [hcube, hsq]
    ring
  rw [hid]
  positivity

lemma up_barrier_poly {x : ℝ} (hx : 11 ≤ x) :
    0 < P3 x * (lam * (2 * (x + 2) ^ 2 - 5 * (x + 2) + 9)) *
          (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 9)) * (lam * (2 * x ^ 2 - 5 * x + 7)) -
        2 * (x + 2) ^ 2 * P2 x * (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 9)) *
          (lam * (2 * x ^ 2 - 5 * x + 7)) +
        4 * (x + 1) ^ 2 * (x + 2) ^ 2 * P1 x * (lam * (2 * x ^ 2 - 5 * x + 7)) -
        8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * P0 x := by
  set m : ℝ := x - 11
  have hm : 0 ≤ m := by linarith
  have hxm : x = m + 11 := by ring
  rw [hxm]
  set s2 : ℝ := Real.sqrt 2
  have hs2pos : 0 < s2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcube : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hsq]
  have hid :
      P3 (m + 11) * (lam * (2 * (m + 11 + 2) ^ 2 - 5 * (m + 11 + 2) + 9)) *
          (lam * (2 * (m + 11 + 1) ^ 2 - 5 * (m + 11 + 1) + 9)) *
          (lam * (2 * (m + 11) ^ 2 - 5 * (m + 11) + 7)) -
        2 * (m + 11 + 2) ^ 2 * P2 (m + 11) *
          (lam * (2 * (m + 11 + 1) ^ 2 - 5 * (m + 11 + 1) + 9)) *
          (lam * (2 * (m + 11) ^ 2 - 5 * (m + 11) + 7)) +
        4 * (m + 11 + 1) ^ 2 * (m + 11 + 2) ^ 2 * P1 (m + 11) *
          (lam * (2 * (m + 11) ^ 2 - 5 * (m + 11) + 7)) -
        8 * (m + 11) ^ 2 * (m + 11 + 1) ^ 2 * (m + 11 + 2) ^ 2 * P0 (m + 11) =
      (2498400 * m ^ 13 + 421979076 * m ^ 12 + 32579025294 * m ^ 11 + 1524662889414 * m ^ 10 +
        48312302754569 * m ^ 9 + 1095620273013578 * m ^ 8 + 18308133069295280 * m ^ 7 +
        228389875170592664 * m ^ 6 + 2128074011967335869 * m ^ 5 + 14634339641882114460 * m ^ 4 +
        72222125473105163968 * m ^ 3 + 242304336535829572420 * m ^ 2 +
        495481841258605603016 * m + 466524545125771953600) +
      (1766880 * m ^ 13 + 298422432 * m ^ 12 + 23039594568 * m ^ 11 + 1078219835760 * m ^ 10 +
        34165547036964 * m ^ 9 + 774797419586112 * m ^ 8 + 12947021492326128 * m ^ 7 +
        161510416468591224 * m ^ 6 + 1504902733108836372 * m ^ 5 + 10348870177728285768 * m ^ 4 +
        51072632146076283744 * m ^ 3 + 171347337908246497824 * m ^ 2 +
        350382272568210165120 * m + 329903614950888311424) * s2 := by
    unfold P0 P1 P2 P3 lam
    ring_nf
    rw [hcube, hsq]
    ring
  rw [hid]
  positivity

lemma P1_gt_P0 {x : ℝ} (hx : 11 ≤ x) : P0 x < P1 x := by
  unfold P0 P1
  have h1 : 0 < (x + 1) * (2 * x + 5) := by positivity
  have h2 : x ^ 3 * (3 * x ^ 2 + 12 * x + 11) * (6 * x ^ 2 + 24 * x + 25) <
      630 * x ^ 7 + 6552 * x ^ 6 + 28137 * x ^ 5 + 64134 * x ^ 4 +
        82777 * x ^ 3 + 59512 * x ^ 2 + 21646 * x + 3076 := by
    have hdiff :
        (630 * x ^ 7 + 6552 * x ^ 6 + 28137 * x ^ 5 + 64134 * x ^ 4 +
          82777 * x ^ 3 + 59512 * x ^ 2 + 21646 * x + 3076) -
        x ^ 3 * (3 * x ^ 2 + 12 * x + 11) * (6 * x ^ 2 + 24 * x + 25) =
        612 * x ^ 7 + 6408 * x ^ 6 + 27708 * x ^ 5 + 63570 * x ^ 4 +
          82502 * x ^ 3 + 59512 * x ^ 2 + 21646 * x + 3076 := by ring
    have hpos : 0 < 612 * x ^ 7 + 6408 * x ^ 6 + 27708 * x ^ 5 + 63570 * x ^ 4 +
          82502 * x ^ 3 + 59512 * x ^ 2 + 21646 * x + 3076 := by positivity
    linarith
  nlinarith

lemma R_bounds_step {n : ℕ} (hn : 11 ≤ n)
    (h0 : L n < R n ∧ R n < U n) (h1 : L (n + 1) < R (n + 1) ∧ R (n + 1) < U (n + 1)) :
    L (n + 2) < R (n + 2) ∧ R (n + 2) < U (n + 2) := by
  set x : ℝ := (n : ℝ)
  have hx : 11 ≤ x := by simp only [x]; exact_mod_cast hn
  have hx1 : 11 ≤ x + 1 := by linarith
  have hx2 : 11 ≤ x + 2 := by linarith
  have hP0 : 0 < P0 x := by unfold P0; positivity
  have hP3 : 0 < P3 x := by unfold P3; positivity
  have hR0 : 0 < R n := R_pos (by omega)
  have hR1 : 0 < R (n + 1) := R_pos (by omega)
  have hL0 : 0 < L x := L_pos hx
  have hL1 : 0 < L (x + 1) := L_pos hx1
  have hU0 : 0 < U x := U_pos hx
  have hU1 : 0 < U (x + 1) := U_pos hx1
  have hR0_gt1 : 1 < R n := by linarith [L_ge_20 hx, h0.1]
  have hrec : P3 x * R (n + 2) = P2 x - (P1 x - P0 x / R n) / R (n + 1) := by
    have hr := R_recurrence (by omega : 1 ≤ n)
    change P3 x * R (n + 2) * R (n + 1) * R n - P2 x * R (n + 1) * R n + P1 x * R n - P0 x = 0 at hr
    have hR0ne : R n ≠ 0 := ne_of_gt hR0
    have hR1ne : R (n + 1) ≠ 0 := ne_of_gt hR1
    field_simp
    linarith
  have hP1sub : 0 < P1 x - P0 x / R n := by
    have hlt : P0 x / R n < P0 x := div_lt_self hP0 hR0_gt1
    linarith [P1_gt_P0 hx]
  have hP1subL : 0 < P1 x - P0 x / L x := by
    have hL0_gt1 : 1 < L x := by linarith [L_ge_20 hx]
    have hlt : P0 x / L x < P0 x := div_lt_self hP0 hL0_gt1
    linarith [P1_gt_P0 hx]
  have hP1subU : 0 < P1 x - P0 x / U x := by
    have hU0_gt1 : 1 < U x := by linarith [L_ge_20 hx, h0.1, h0.2]
    have hlt : P0 x / U x < P0 x := div_lt_self hP0 hU0_gt1
    linarith [P1_gt_P0 hx]
  constructor
  · -- Lower bound: L (x + 2) < R (n + 2)
    have hdiv1 : P0 x / U x < P0 x / R n := div_lt_div_of_pos_left hP0 hR0 h0.2
    have hdiv2 : (P1 x - P0 x / R n) / R (n + 1) < (P1 x - P0 x / U x) / L (x + 1) := by
      calc (P1 x - P0 x / R n) / R (n + 1)
          < (P1 x - P0 x / U x) / R (n + 1) := by
            exact div_lt_div_of_pos_right (by linarith) hR1
        _ < (P1 x - P0 x / U x) / L (x + 1) := by
            exact div_lt_div_of_pos_left hP1subU hL1 h1.1
    have hstep : P3 x * L (x + 2) < P2 x - (P1 x - P0 x / U x) / L (x + 1) := by
      have hpoly := low_barrier_poly hx
      have hden : 0 < 8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * L (x + 1) * U x := by positivity
      suffices hmul : 0 < (P2 x - (P1 x - P0 x / U x) / L (x + 1) - P3 x * L (x + 2)) *
          (8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * L (x + 1) * U x) by
        nlinarith
      have heq : (P2 x - (P1 x - P0 x / U x) / L (x + 1) - P3 x * L (x + 2)) *
          (8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * L (x + 1) * U x) =
          2 * (x + 2) ^ 2 * P2 x * (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 7)) *
            (lam * (2 * x ^ 2 - 5 * x + 9)) -
          4 * (x + 1) ^ 2 * (x + 2) ^ 2 * P1 x * (lam * (2 * x ^ 2 - 5 * x + 9)) +
          8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * P0 x -
          P3 x * (lam * (2 * (x + 2) ^ 2 - 5 * (x + 2) + 7)) *
            (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 7)) * (lam * (2 * x ^ 2 - 5 * x + 9)) := by
        have hL1ne : L (x + 1) ≠ 0 := ne_of_gt hL1
        have hU0ne : U x ≠ 0 := ne_of_gt hU0
        have hx0ne : x ≠ 0 := by linarith
        have hx1ne : x + 1 ≠ 0 := by linarith
        have hx2ne : x + 2 ≠ 0 := by linarith
        have h1' : (P2 x - (P1 x - P0 x / U x) / L (x + 1) - P3 x * L (x + 2)) *
            (8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * L (x + 1) * U x) =
            8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 *
              (P2 x * L (x + 1) * U x - P1 x * U x + P0 x -
                P3 x * L (x + 2) * L (x + 1) * U x) := by
          field_simp; ring
        rw [h1']
        unfold L U
        field_simp
        ring
      rw [heq]; exact hpoly
    nlinarith
  · -- Upper bound: R (n + 2) < U (x + 2)
    have hdiv1 : P0 x / R n < P0 x / L x := div_lt_div_of_pos_left hP0 hL0 h0.1
    have hdiv2 : (P1 x - P0 x / L x) / U (x + 1) < (P1 x - P0 x / R n) / R (n + 1) := by
      calc (P1 x - P0 x / L x) / U (x + 1)
          < (P1 x - P0 x / R n) / U (x + 1) := by
            exact div_lt_div_of_pos_right (by linarith) hU1
        _ < (P1 x - P0 x / R n) / R (n + 1) := by
            exact div_lt_div_of_pos_left hP1sub hR1 h1.2
    have hstep : P2 x - (P1 x - P0 x / L x) / U (x + 1) < P3 x * U (x + 2) := by
      have hpoly := up_barrier_poly hx
      have hden : 0 < 8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * U (x + 1) * L x := by positivity
      suffices hmul : 0 < (P3 x * U (x + 2) - (P2 x - (P1 x - P0 x / L x) / U (x + 1))) *
          (8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * U (x + 1) * L x) by
        nlinarith
      have heq : (P3 x * U (x + 2) - (P2 x - (P1 x - P0 x / L x) / U (x + 1))) *
          (8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * U (x + 1) * L x) =
          P3 x * (lam * (2 * (x + 2) ^ 2 - 5 * (x + 2) + 9)) *
            (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 9)) * (lam * (2 * x ^ 2 - 5 * x + 7)) -
          2 * (x + 2) ^ 2 * P2 x * (lam * (2 * (x + 1) ^ 2 - 5 * (x + 1) + 9)) *
            (lam * (2 * x ^ 2 - 5 * x + 7)) +
          4 * (x + 1) ^ 2 * (x + 2) ^ 2 * P1 x * (lam * (2 * x ^ 2 - 5 * x + 7)) -
          8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * P0 x := by
        have hU1ne : U (x + 1) ≠ 0 := ne_of_gt hU1
        have hL0ne : L x ≠ 0 := ne_of_gt hL0
        have hx0ne : x ≠ 0 := by linarith
        have hx1ne : x + 1 ≠ 0 := by linarith
        have hx2ne : x + 2 ≠ 0 := by linarith
        have h1' : (P3 x * U (x + 2) - (P2 x - (P1 x - P0 x / L x) / U (x + 1))) *
            (8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 * U (x + 1) * L x) =
            8 * x ^ 2 * (x + 1) ^ 2 * (x + 2) ^ 2 *
              (P3 x * U (x + 2) * U (x + 1) * L x - P2 x * U (x + 1) * L x +
                P1 x * L x - P0 x) := by
          field_simp; ring
        rw [h1']
        unfold L U
        field_simp
        ring
      rw [heq]; exact hpoly
    nlinarith

lemma R_bounds_11 : L 11 < R 11 ∧ R 11 < U 11 := by
  have hR : R 11 = (138240914882394 : ℝ) / 5074233846583 := by
    unfold R; rw [b_11, b_12]
  rw [hR]; unfold L U lam
  have h1 := sqrt2_gt
  have h2 := sqrt2_lt
  constructor <;> linarith

lemma R_bounds_12 : L 12 < R 12 ∧ R 12 < U 12 := by
  have hR : R 12 = (3834434331534781 : ℝ) / 138240914882394 := by
    unfold R; rw [b_12, b_13]
  rw [hR]; unfold L U lam
  have h1 := sqrt2_gt
  have h2 := sqrt2_lt
  constructor <;> linarith

lemma R_bounds_all (k : ℕ) :
    (L ((k + 11 : ℕ) : ℝ) < R (k + 11) ∧ R (k + 11) < U ((k + 11 : ℕ) : ℝ)) ∧
    (L ((k + 12 : ℕ) : ℝ) < R (k + 12) ∧ R (k + 12) < U ((k + 12 : ℕ) : ℝ)) := by
  induction k with
  | zero =>
    simpa using And.intro R_bounds_11 R_bounds_12
  | succ k ih =>
    have heq1 : k + 1 + 11 = k + 12 := by omega
    have heq2 : k + 1 + 12 = (k + 11) + 2 := by omega
    refine ⟨?_, ?_⟩
    · rw [heq1]; exact ih.2
    · have h1 : L (((k + 11 : ℕ) : ℝ) + 1) < R ((k + 11) + 1) ∧
          R ((k + 11) + 1) < U (((k + 11 : ℕ) : ℝ) + 1) := by
        have hcast : ((k + 12 : ℕ) : ℝ) = ((k + 11 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hnat : k + 12 = (k + 11) + 1 := by omega
        rw [← hcast, ← hnat]; exact ih.2
      have hstep := R_bounds_step (n := k + 11) (by omega) ih.1 h1
      have hcast2 : ((k + 1 + 12 : ℕ) : ℝ) = ((k + 11 : ℕ) : ℝ) + 2 := by push_cast; ring
      rw [hcast2, heq2]; exact hstep

lemma R_bounds {n : ℕ} (hn : 11 ≤ n) : L n < R n ∧ R n < U n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact (R_bounds_all k).1

/-! ### Part 6: From b(n) to a(n) via floor-division error bound -/

lemma b_ge_1000_sq {n : ℕ} (hn : 11 ≤ n) : 1000 * ((n : ℝ) + 1) ^ 2 < b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    rw [zero_add, b_11]; norm_num
  | succ k ih =>
    have hR : 20 ≤ R (k + 11) := le_trans (L_ge_20 (by exact_mod_cast (by omega : 11 ≤ k + 11)))
      (le_of_lt (R_bounds (by omega)).1)
    have hb_step : b (k + 1 + 11) = R (k + 11) * b (k + 11) := by
      have heq : k + 1 + 11 = (k + 11) + 1 := by omega
      rw [heq]; unfold R
      have hne : b (k + 11) ≠ 0 := ne_of_gt (b_pos (by omega))
      field_simp
    rw [hb_step]
    have hx : (11 : ℝ) ≤ (k + 11 : ℕ) := by exact_mod_cast (by omega : 11 ≤ k + 11)
    have hcast : ((k + 1 + 11 : ℕ) : ℝ) = ((k + 11 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    nlinarith

lemma a_between_b {n : ℕ} (hn : 1 ≤ n) : b n - 1 < (a n : ℝ) ∧ (a n : ℝ) ≤ b n := by
  unfold b
  rw [a_eq_S_div]
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hn) 3
  have hmod_eq : S n / n ^ 3 * n ^ 3 + S n % n ^ 3 = S n := by
    have := Nat.div_add_mod (S n) (n ^ 3); linarith
  have hmod_lt : S n % n ^ 3 < n ^ 3 := Nat.mod_lt (S n) (pow_pos hn 3)
  have hcast_eq : ((S n / n ^ 3 : ℕ) : ℝ) * (n : ℝ) ^ 3 + ((S n % n ^ 3 : ℕ) : ℝ) = (S n : ℝ) := by
    exact_mod_cast hmod_eq
  have hcast_lt : ((S n % n ^ 3 : ℕ) : ℝ) < (n : ℝ) ^ 3 := by exact_mod_cast hmod_lt
  have hcast_nn : (0 : ℝ) ≤ ((S n % n ^ 3 : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hn3]; nlinarith
  · rw [le_div_iff₀ hn3]; nlinarith

noncomputable def L_eff (x : ℝ) : ℝ := lam * (20 * x ^ 2 - 50 * x + 69) / (20 * x ^ 2)

noncomputable def U_eff (x : ℝ) : ℝ := lam * (20 * x ^ 2 - 50 * x + 91) / (20 * x ^ 2)

lemma r_bounds {n : ℕ} (hn : 11 ≤ n) : L_eff n < r n ∧ r n < U_eff n := by
  set x : ℝ := (n : ℝ)
  have hx : 11 ≤ x := by simp only [x]; exact_mod_cast hn
  have hR := R_bounds hn
  have hbn : 1000 * (x + 1) ^ 2 < b n := b_ge_1000_sq hn
  have han := a_between_b (n := n) (by omega)
  have han1 := a_between_b (n := n + 1) (by omega)
  have hbn_pos : 0 < b n := b_pos (by omega)
  have hbn1_pos : 0 < b (n + 1) := b_pos (by omega)
  have han_pos : 0 < (a n : ℝ) := by nlinarith
  have hlam : 33 < lam := lam_gt
  have hlam_lt : lam < 34 := lam_lt
  have hU_lt : U x < 34 := by
    unfold U
    have hx2 : 0 < 2 * x ^ 2 := by positivity
    rw [div_lt_iff₀ hx2]
    nlinarith
  have h1bn : 1 / b n < lam / (20 * x ^ 2) := by
    rw [div_lt_div_iff₀ hbn_pos (by positivity)]
    nlinarith
  have hr_eq : r n = (a (n + 1) : ℝ) / (a n : ℝ) := rfl
  constructor
  · -- L_eff x < r n
    have hlow : R n - 1 / b n < r n := by
      rw [hr_eq]; unfold R
      have h1 : (b (n + 1) - 1) / b n < (a (n + 1) : ℝ) / (a n : ℝ) := by
        calc (b (n + 1) - 1) / b n
            < (a (n + 1) : ℝ) / b n := div_lt_div_of_pos_right han1.1 hbn_pos
          _ ≤ (a (n + 1) : ℝ) / (a n : ℝ) :=
              div_le_div_of_nonneg_left (by linarith) han_pos han.2
      linarith [sub_div (b (n + 1)) 1 (b n)]
    have hdiff : L x - lam / (20 * x ^ 2) = L_eff x := by
      unfold L L_eff; field_simp; ring
    linarith
  · -- r n < U_eff x
    have hup : r n < R n + 34 / (b n - 1) := by
      rw [hr_eq]; unfold R
      have hbnm1 : 0 < b n - 1 := by nlinarith
      have h1 : (a (n + 1) : ℝ) / (a n : ℝ) < b (n + 1) / (b n - 1) := by
        calc (a (n + 1) : ℝ) / (a n : ℝ)
            ≤ b (n + 1) / (a n : ℝ) := div_le_div_of_nonneg_right han1.2 (le_of_lt han_pos)
          _ < b (n + 1) / (b n - 1) := div_lt_div_of_pos_left hbn1_pos hbnm1 han.1
      have h2 : b (n + 1) / (b n - 1) - b (n + 1) / b n = (b (n + 1) / b n) / (b n - 1) := by
        have hbnne : b n ≠ 0 := ne_of_gt hbn_pos
        have hbnm1ne : b n - 1 ≠ 0 := ne_of_gt hbnm1
        field_simp; ring
      have h3 : (b (n + 1) / b n) / (b n - 1) < 34 / (b n - 1) := by
        apply div_lt_div_of_pos_right _ hbnm1
        exact lt_trans hR.2 hU_lt
      linarith
    have h34 : 34 / (b n - 1) < lam / (20 * x ^ 2) := by
      have hbnm1 : 0 < b n - 1 := by nlinarith
      rw [div_lt_div_iff₀ hbnm1 (by positivity)]
      nlinarith
    have hdiff : U x + lam / (20 * x ^ 2) = U_eff x := by
      unfold U U_eff; field_simp; ring
    linarith

/-! ### Part 7: Strict monotonicity and limit of r(n) -/

lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  by_cases h11 : 11 ≤ n
  · have hbn := b_ge_1000_sq h11
    have han := (a_between_b hn).1
    have hx : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h11
    have hcast : (0 : ℝ) < (a n : ℝ) := by nlinarith
    exact_mod_cast hcast
  · interval_cases n <;> simp only [a_1, a_2, a_3, a_4, a_5, a_6, a_7, a_8, a_9, a_10] <;> norm_num

lemma r_lt_succ {n : ℕ} (hn : 1 ≤ n) : r n < r (n + 1) := by
  by_cases h11 : 11 ≤ n
  · have h0 := (r_bounds h11).2
    have h1 := (r_bounds (n := n + 1) (by omega)).1
    set x : ℝ := (n : ℝ)
    have hx : 11 ≤ x := by simp only [x]; exact_mod_cast h11
    have hcast : ((n + 1 : ℕ) : ℝ) = x + 1 := by push_cast; rfl
    rw [hcast] at h1
    have hgap : U_eff x < L_eff (x + 1) := by
      unfold U_eff L_eff
      have hlam : 0 < lam := by linarith [lam_gt]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hnum : 0 < 28 * x ^ 2 - 132 * x - 91 := by
        set m : ℝ := x - 11
        have hm : 0 ≤ m := by linarith
        have : 28 * x ^ 2 - 132 * x - 91 = 28 * m ^ 2 + 484 * m + 1845 := by ring
        rw [this]; positivity
      nlinarith
    linarith
  · unfold r
    interval_cases n
    · rw [a_1, a_2, a_3]; norm_num
    · rw [a_2, a_3, a_4]; norm_num
    · rw [a_3, a_4, a_5]; norm_num
    · rw [a_4, a_5, a_6]; norm_num
    · rw [a_5, a_6, a_7]; norm_num
    · rw [a_6, a_7, a_8]; norm_num
    · rw [a_7, a_8, a_9]; norm_num
    · rw [a_8, a_9, a_10]; norm_num
    · rw [a_9, a_10, a_11]; norm_num
    · rw [a_10, a_11, a_12]; norm_num

lemma r_strictMono : StrictMono (fun m : ℕ => r (m + 1)) :=
  strictMono_nat_of_lt_succ (fun m => r_lt_succ (by omega))

lemma r_tendsto : Tendsto (fun m : ℕ => r (m + 1)) atTop (nhds (17 + 12 * Real.sqrt 2)) := by
  have hlim_inv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0))
  have hL : Tendsto (fun m : ℕ => L_eff (m + 1 : ℕ)) atTop (nhds lam) := by
    have heq : (fun m : ℕ => L_eff (m + 1 : ℕ)) =
        fun m : ℕ => lam * (1 - 5 / 2 * (1 / ((m + 1 : ℕ) : ℝ)) +
          69 / 20 * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
      ext m; unfold L_eff
      have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (5 / 2 : ℝ))).mul hlim_inv)).add
      ((tendsto_const_nhds (x := (69 / 20 : ℝ))).mul (hlim_inv.pow 2))
    simpa using (tendsto_const_nhds (x := lam)).mul h
  have hU : Tendsto (fun m : ℕ => U_eff (m + 1 : ℕ)) atTop (nhds lam) := by
    have heq : (fun m : ℕ => U_eff (m + 1 : ℕ)) =
        fun m : ℕ => lam * (1 - 5 / 2 * (1 / ((m + 1 : ℕ) : ℝ)) +
          91 / 20 * (1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
      ext m; unfold U_eff
      have hpos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (5 / 2 : ℝ))).mul hlim_inv)).add
      ((tendsto_const_nhds (x := (91 / 20 : ℝ))).mul (hlim_inv.pow 2))
    simpa using (tendsto_const_nhds (x := lam)).mul h
  change Tendsto (fun m : ℕ => r (m + 1)) atTop (nhds lam)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
  · filter_upwards [eventually_ge_atTop 10] with m hm
    exact le_of_lt (r_bounds (by omega)).1
  · filter_upwards [eventually_ge_atTop 10] with m hm
    exact le_of_lt (r_bounds (by omega)).2

/-! ### Part 8: Strict antitonicity and limit of s(n) -/

noncomputable def T (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (a (n + 1)) - ((n : ℝ) + 1) * Real.log (a n)

lemma s_pos {n : ℕ} (hn : 1 ≤ n) : 0 < s n := by
  unfold s
  exact div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (a_pos (by omega))) _)
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (a_pos hn)) _)

lemma log_s_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (s n) = T n / ((n : ℝ) * ((n : ℝ) + 1)) := by
  unfold s T
  have ha0 : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (a_pos hn)
  have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := Nat.cast_pos.mpr (a_pos (by omega))
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hn)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos ha1 _)) (ne_of_gt (Real.rpow_pos_of_pos ha0 _)),
      Real.log_rpow ha1, Real.log_rpow ha0]
  field_simp

lemma T_step {n : ℕ} (hn : 1 ≤ n) :
    T (n + 1) - T n = ((n : ℝ) + 1) * Real.log (r (n + 1) / r n) := by
  unfold T r
  have ha0 : (0 : ℝ) < (a n : ℝ) := Nat.cast_pos.mpr (a_pos hn)
  have ha1 : (0 : ℝ) < (a (n + 1) : ℝ) := Nat.cast_pos.mpr (a_pos (by omega))
  have ha2 : (0 : ℝ) < (a (n + 2) : ℝ) := Nat.cast_pos.mpr (a_pos (by omega))
  have hr0 : (0 : ℝ) < (a (n + 1) : ℝ) / (a n : ℝ) := div_pos ha1 ha0
  have hr1 : (0 : ℝ) < (a (n + 2) : ℝ) / (a (n + 1) : ℝ) := div_pos ha2 ha1
  rw [Real.log_div (ne_of_gt hr1) (ne_of_gt hr0),
      Real.log_div (ne_of_gt ha2) (ne_of_gt ha1),
      Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
  push_cast
  ring

lemma T_ge_T1 {n : ℕ} (hn : 1 ≤ n) : T 1 ≤ T n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := T_step (n := k + 1) (by omega)
    have hr_pos : 0 < r (k + 1) := div_pos (Nat.cast_pos.mpr (a_pos (by omega)))
      (Nat.cast_pos.mpr (a_pos (by omega)))
    have hlt : 1 < r (k + 1 + 1) / r (k + 1) := (one_lt_div hr_pos).mpr (r_lt_succ (by omega))
    have hlog : 0 < Real.log (r (k + 1 + 1) / r (k + 1)) := Real.log_pos hlt
    have hpos : 0 < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    linarith [mul_pos hpos hlog]

lemma two_lt_T1 : (2 : ℝ) < T 1 := by
  unfold T
  rw [a_1, a_2]
  simp only [Nat.cast_one, Nat.cast_ofNat, Real.log_one, mul_zero, sub_zero, one_mul]
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

lemma r_ratio_bound {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * ((n : ℝ) + 1) * (r (n + 1) / r n - 1) < 4 := by
  by_cases h11 : 11 ≤ n
  · set x : ℝ := (n : ℝ)
    have hx : 11 ≤ x := by simp only [x]; exact_mod_cast h11
    have h0 := (r_bounds h11).1
    have h1 := (r_bounds (n := n + 1) (by omega)).2
    have hcast : ((n + 1 : ℕ) : ℝ) = x + 1 := by push_cast; rfl
    rw [hcast] at h1
    have hLeff_pos : 0 < L_eff x := by
      unfold L_eff
      have hlam : 0 < lam := by linarith [lam_gt]
      have : 0 < 20 * x ^ 2 - 50 * x + 69 := by nlinarith
      positivity
    have hr0_pos : 0 < r n := lt_trans hLeff_pos h0
    have hstep1 : r (n + 1) / r n - 1 < (U_eff (x + 1) - L_eff x) / L_eff x := by
      have hsub : r (n + 1) / r n - 1 = (r (n + 1) - r n) / r n := by
        have := ne_of_gt hr0_pos; field_simp
      rw [hsub]
      calc (r (n + 1) - r n) / r n
          < (U_eff (x + 1) - L_eff x) / r n := div_lt_div_of_pos_right (by linarith) hr0_pos
        _ < (U_eff (x + 1) - L_eff x) / L_eff x := by
            have hnum_pos : 0 < U_eff (x + 1) - L_eff x := by linarith [r_lt_succ hn]
            exact div_lt_div_of_pos_left hnum_pos hLeff_pos h0
    have hstep2 : x * (x + 1) * (U_eff (x + 1) - L_eff x) < 4 * L_eff x := by
      unfold U_eff L_eff
      have hlam : 0 < lam := by linarith [lam_gt]
      have hx2 : 0 < 20 * x ^ 2 := by positivity
      have hx12 : 0 < 20 * (x + 1) ^ 2 := by positivity
      suffices hmul : 0 < (4 * (lam * (20 * x ^ 2 - 50 * x + 69) / (20 * x ^ 2)) -
          x * (x + 1) * (lam * (20 * (x + 1) ^ 2 - 50 * (x + 1) + 91) / (20 * (x + 1) ^ 2) -
            lam * (20 * x ^ 2 - 50 * x + 69) / (20 * x ^ 2))) * (20 * x ^ 2 * (x + 1)) by
        have hden : 0 < 20 * x ^ 2 * (x + 1) := by positivity
        nlinarith
      have heq : (4 * (lam * (20 * x ^ 2 - 50 * x + 69) / (20 * x ^ 2)) -
          x * (x + 1) * (lam * (20 * (x + 1) ^ 2 - 50 * (x + 1) + 91) / (20 * (x + 1) ^ 2) -
            lam * (20 * x ^ 2 - 50 * x + 69) / (20 * x ^ 2))) * (20 * x ^ 2 * (x + 1)) =
          lam * (8 * (x - 11) ^ 3 + 232 * (x - 11) ^ 2 + 2345 * (x - 11) + 8647) := by
        have hx0ne : x ≠ 0 := by linarith
        have hx1ne : x + 1 ≠ 0 := by linarith
        field_simp
        ring
      rw [heq]
      have hm : 0 ≤ x - 11 := by linarith
      positivity
    have hxx1 : 0 < x * (x + 1) := by positivity
    calc x * (x + 1) * (r (n + 1) / r n - 1)
        < x * (x + 1) * ((U_eff (x + 1) - L_eff x) / L_eff x) :=
          mul_lt_mul_of_pos_left hstep1 hxx1
      _ = x * (x + 1) * (U_eff (x + 1) - L_eff x) / L_eff x := by ring
      _ < 4 := (div_lt_iff₀ hLeff_pos).mpr hstep2
  · unfold r
    interval_cases n
    · rw [a_1, a_2, a_3]; norm_num
    · rw [a_2, a_3, a_4]; norm_num
    · rw [a_3, a_4, a_5]; norm_num
    · rw [a_4, a_5, a_6]; norm_num
    · rw [a_5, a_6, a_7]; norm_num
    · rw [a_6, a_7, a_8]; norm_num
    · rw [a_7, a_8, a_9]; norm_num
    · rw [a_8, a_9, a_10]; norm_num
    · rw [a_9, a_10, a_11]; norm_num
    · rw [a_10, a_11, a_12]; norm_num

lemma s_succ_lt {n : ℕ} (hn : 1 ≤ n) : s (n + 1) < s n := by
  have hs0 := s_pos hn
  have hs1 := s_pos (n := n + 1) (by omega)
  rw [← Real.log_lt_log_iff hs1 hs0, log_s_eq hn, log_s_eq (by omega)]
  set x : ℝ := (n : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr hn
  have hcast : ((n + 1 : ℕ) : ℝ) = x + 1 := by push_cast; rfl
  rw [hcast]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hTstep := T_step hn
  have hTge : 2 < T n := lt_of_lt_of_le two_lt_T1 (T_ge_T1 hn)
  have hr0 : 0 < r n := div_pos (Nat.cast_pos.mpr (a_pos (by omega)))
    (Nat.cast_pos.mpr (a_pos hn))
  have hr1 : 0 < r (n + 1) := div_pos (Nat.cast_pos.mpr (a_pos (by omega)))
    (Nat.cast_pos.mpr (a_pos (by omega)))
  have hlog_le : Real.log (r (n + 1) / r n) ≤ r (n + 1) / r n - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hr1 hr0)
  have hrb := r_ratio_bound hn
  have hmul_le : x * (x + 1) * Real.log (r (n + 1) / r n) < 4 := by
    have hxx1 : 0 < x * (x + 1) := by positivity
    calc x * (x + 1) * Real.log (r (n + 1) / r n)
        ≤ x * (x + 1) * (r (n + 1) / r n - 1) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hxx1)
      _ < 4 := hrb
  have hkey : x * (T (n + 1) - T n) < 2 * T n := by
    have : x * (T (n + 1) - T n) = x * (x + 1) * Real.log (r (n + 1) / r n) := by
      rw [hTstep]; ring
    linarith
  nlinarith

lemma s_strictAnti : StrictAnti (fun m : ℕ => s (m + 1)) :=
  strictAnti_nat_of_succ_lt (fun m => s_succ_lt (by omega))

lemma r_lt_34 {n : ℕ} (hn : 1 ≤ n) : r n < 34 := by
  by_cases h11 : 11 ≤ n
  · have h := (r_bounds h11).2
    have hU : U_eff n < lam := by
      unfold U_eff
      have hx : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h11
      have hlam : 0 < lam := by linarith [lam_gt]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith [lam_lt]
  · unfold r
    interval_cases n
    · rw [a_1, a_2]; norm_num
    · rw [a_2, a_3]; norm_num
    · rw [a_3, a_4]; norm_num
    · rw [a_4, a_5]; norm_num
    · rw [a_5, a_6]; norm_num
    · rw [a_6, a_7]; norm_num
    · rw [a_7, a_8]; norm_num
    · rw [a_8, a_9]; norm_num
    · rw [a_9, a_10]; norm_num
    · rw [a_10, a_11]; norm_num

lemma s_tendsto : Tendsto (fun m : ℕ => s (m + 1)) atTop (nhds 1) := by
  have hlog_tendsto : Tendsto (fun m : ℕ => Real.log (s (m + 1))) atTop (nhds 0) := by
    have hhi : Tendsto (fun m : ℕ => Real.log 34 * (1 / (((m + 1 : ℕ) : ℝ) + 1))) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.mul h1
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    · filter_upwards with m
      rw [log_s_eq (by omega)]
      have hT : 0 < T (m + 1) := by linarith [two_lt_T1, T_ge_T1 (n := m + 1) (by omega)]
      positivity
    · filter_upwards with m
      rw [log_s_eq (by omega)]
      have hTn : T (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * Real.log 34 := by
        have ha0 : (1 : ℝ) ≤ (a (m + 1) : ℝ) := by exact_mod_cast a_pos (by omega)
        have ha1 : (0 : ℝ) < (a (m + 2) : ℝ) := Nat.cast_pos.mpr (a_pos (by omega))
        have hr0 : (0 : ℝ) < r (m + 1) := div_pos ha1 (by linarith)
        have hT_eq : T (m + 1) =
            ((m + 1 : ℕ) : ℝ) * Real.log (r (m + 1)) - Real.log (a (m + 1)) := by
          unfold T r
          rw [Real.log_div (ne_of_gt ha1) (by linarith)]
          ring
        have hlog_a : 0 ≤ Real.log (a (m + 1)) := Real.log_nonneg ha0
        have hlog_r : Real.log (r (m + 1)) ≤ Real.log 34 :=
          Real.log_le_log hr0 (le_of_lt (r_lt_34 (by omega)))
        have hmpos : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm2 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
      calc T (m + 1) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1))
          ≤ (((m + 1 : ℕ) : ℝ) * Real.log 34) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hTn (by positivity)
        _ = Real.log 34 * (1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
            have := ne_of_gt hm1; field_simp
  have hexp : Tendsto (fun m : ℕ => Real.exp (Real.log (s (m + 1)))) atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog_tendsto
  rw [Real.exp_zero] at hexp
  refine hexp.congr (fun m => ?_)
  exact Real.exp_log (s_pos (by omega))

end A246512Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a246512.main :=
  ⟨A246512Proof.r_strictMono, A246512Proof.r_tendsto,
   A246512Proof.s_strictAnti, A246512Proof.s_tendsto⟩
