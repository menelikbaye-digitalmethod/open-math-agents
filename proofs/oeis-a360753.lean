import OMAStatements.S_oeis_a360753
import Mathlib

namespace OMA.A360753Proof

open OMA.S_oeis_a360753

theorem A_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → A n k = 0
  | 0, k, hk => by
    rcases k with _ | k
    · omega
    · rfl
  | n + 1, k, hk => by
    rcases k with _ | k
    · omega
    · simp only [A]
      rw [A_eq_zero_of_lt (by omega : n < k), A_eq_zero_of_lt (by omega : n < k + 1)]
      ring

theorem A_diag : ∀ n : ℕ, A n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [A, A_diag n, A_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, add_zero]

theorem A_succ_zero (n : ℕ) : A (n + 1) 0 = 0 := rfl

theorem succ_mul_choose (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
        Nat.choose_succ_succ n k
      rw [Nat.choose_succ_succ n k, Nat.choose_succ_succ (n + 1) (k + 1)]
      linarith

theorem factorial_mul_A (c : ℕ) (hc : 1 ≤ c) :
    ∀ n : ℕ, 1 ≤ n →
      ((c - 1).factorial : ℤ) * A n c =
        ∑ j ∈ Finset.range c, (-1 : ℤ) ^ j * (Nat.choose (c - 1) j : ℤ) * ((c : ℤ) + 1 - j) ^ (n - 1) := by
  intro n
  induction n generalizing c with
  | zero => intro hn; omega
  | succ n ih =>
    intro _
    rcases n with _ | n
    · rcases Nat.eq_or_lt_of_le hc with rfl | hc1
      · simp [A_diag 1]
      · rw [A_eq_zero_of_lt hc1, mul_zero]
        have heq :
            (∑ j ∈ Finset.range c,
                (-1 : ℤ) ^ j * (Nat.choose (c - 1) j : ℤ) * ((c : ℤ) + 1 - j) ^ 0) =
              ∑ j ∈ Finset.range ((c - 1) + 1),
                (-1 : ℤ) ^ j * (1 : ℤ) ^ ((c - 1) - j) * (Nat.choose (c - 1) j : ℤ) := by
          rw [show (c - 1) + 1 = c by omega]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp
        rw [Nat.sub_self, heq, ← add_pow (-1 : ℤ) 1 (c - 1)]
        have hcm1 : c - 1 ≠ 0 := by omega
        simp [hcm1]
    · have ih_c := ih c hc (Nat.succ_pos n)
      rcases Nat.eq_or_lt_of_le hc with rfl | hc1
      · simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, Finset.range_one,
          Finset.sum_singleton, pow_zero, Nat.choose_zero_right, Nat.cast_zero, sub_zero]
          at ih_c ⊢
        have hA : A (n + 2) 1 = 2 * A (n + 1) 1 := by
          change A (n + 1) 0 + ((0 : ℤ) + 2) * A (n + 1) 1 = 2 * A (n + 1) 1
          rw [A_succ_zero]
          ring
        rw [hA, ih_c, show n + 1 - 1 = n by omega, show n + 1 + 1 - 1 = n + 1 by omega, pow_succ']
        ring
      · obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
        have ih_prev := ih (c' + 1) (by omega) (Nat.succ_pos n)
        have hrec : A (n + 2) (c' + 2) =
            A (n + 1) (c' + 1) + ((c' : ℤ) + 3) * A (n + 1) (c' + 2) := by
          change A (n + 1) (c' + 1) + (((c' + 1 : ℕ) : ℤ) + 2) * A (n + 1) (c' + 2) = _
          push_cast; ring
        have hfac : ((c' + 2 - 1).factorial : ℤ) = ((c' : ℤ) + 1) * ((c' + 1 - 1).factorial : ℤ) := by
          rw [show c' + 2 - 1 = (c' + 1) by omega, show c' + 1 - 1 = c' by omega,
            Nat.factorial_succ]
          push_cast; ring
        have hstep1 :
            ((c' + 2 - 1).factorial : ℤ) * A (n + 2) (c' + 2) =
              ((c' : ℤ) + 1) * (((c' + 1 - 1).factorial : ℤ) * A (n + 1) (c' + 1)) +
                ((c' : ℤ) + 3) * (((c' + 2 - 1).factorial : ℤ) * A (n + 1) (c' + 2)) := by
          rw [hrec, mul_add]
          congr 1
          · rw [hfac]; ring
          · ring
        rw [hstep1, ih_prev, ih_c, Finset.mul_sum, Finset.mul_sum]
        rw [show c' + 1 - 1 = c' by omega, show c' + 2 - 1 = c' + 1 by omega,
          show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
        have hcast1 : ((c' + 1 : ℕ) : ℤ) + 1 = (c' : ℤ) + 2 := by push_cast; ring
        have hcast2 : ((c' + 2 : ℕ) : ℤ) + 1 = (c' : ℤ) + 3 := by push_cast; ring
        simp_rw [hcast1, hcast2]
        have hsum1 :
            (∑ j ∈ Finset.range (c' + 1),
                ((c' : ℤ) + 1) *
                  ((-1 : ℤ) ^ j * (Nat.choose c' j : ℤ) * ((c' : ℤ) + 2 - j) ^ n)) =
              ∑ j ∈ Finset.range (c' + 1),
                (-1 : ℤ) ^ j * ((j + 1 : ℤ) * (Nat.choose (c' + 1) (j + 1) : ℤ)) *
                  ((c' : ℤ) + 3 - (j + 1 : ℕ)) ^ n := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hch : (c' + 1) * Nat.choose c' j = Nat.choose (c' + 1) (j + 1) * (j + 1) :=
            succ_mul_choose c' j
          have hchZ : ((c' : ℤ) + 1) * (Nat.choose c' j : ℤ) =
              (j + 1 : ℤ) * (Nat.choose (c' + 1) (j + 1) : ℤ) := by
            exact_mod_cast hch.trans (mul_comm _ _)
          push_cast
          calc
            ((c' : ℤ) + 1) * ((-1 : ℤ) ^ j * (Nat.choose c' j : ℤ) * ((c' : ℤ) + 2 - j) ^ n) =
                (-1 : ℤ) ^ j * (((c' : ℤ) + 1) * (Nat.choose c' j : ℤ)) *
                  ((c' : ℤ) + 3 - (j + 1)) ^ n := by ring_nf
            _ = (-1 : ℤ) ^ j * ((j + 1 : ℤ) * (Nat.choose (c' + 1) (j + 1) : ℤ)) *
                  ((c' : ℤ) + 3 - (j + 1)) ^ n := by rw [hchZ]
        rw [hsum1]
        rw [Finset.sum_range_succ' (fun j =>
          ((c' : ℤ) + 3) * ((-1 : ℤ) ^ j * (Nat.choose (c' + 1) j : ℤ) *
            ((c' : ℤ) + 3 - j) ^ n)) (c' + 1)]
        rw [Finset.sum_range_succ' (fun j =>
          (-1 : ℤ) ^ j * (Nat.choose (c' + 1) j : ℤ) * ((c' : ℤ) + 3 - j) ^ (n + 1)) (c' + 1)]
        have hzero :
            ((c' : ℤ) + 3) * ((-1 : ℤ) ^ 0 * (Nat.choose (c' + 1) 0 : ℤ) *
                ((c' : ℤ) + 3 - (0 : ℕ)) ^ n) =
              (-1 : ℤ) ^ 0 * (Nat.choose (c' + 1) 0 : ℤ) *
                ((c' : ℤ) + 3 - (0 : ℕ)) ^ (n + 1) := by
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero,
            one_mul]
          rw [pow_succ']
        rw [← add_assoc, hzero]
        congr 1
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        rw [pow_succ (-1 : ℤ) j, pow_succ' ((c' : ℤ) + 3 - (j + 1)) n]
        ring

theorem B_eq_zero_of_lt {r c : ℕ} (h : r < c) : B r c = 0 := by
  cases r with
  | zero =>
    rw [B]; simp [h]
  | succ r =>
    rw [B]; simp [h]

theorem B_diag (r : ℕ) : B r r = 1 := by
  cases r with
  | zero => rw [B]; simp
  | succ r => rw [B]; simp

theorem A_mul_B (r c : ℕ) (h : c ≤ r) :
    ∑ j ∈ Finset.range (r + 1), A r j * B j c = if r = c then 1 else 0 := by
  cases r with
  | zero =>
    have hc : c = 0 := by omega
    subst hc
    simp [A_diag, B_diag]
  | succ r =>
    rw [Finset.sum_range_succ, A_diag]
    by_cases heq : r + 1 = c
    · subst heq
      rw [if_pos rfl, B_diag, mul_one]
      have h0 : ∑ j ∈ Finset.range (r + 1), A (r + 1) j * B j (r + 1) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [B_eq_zero_of_lt hj', mul_zero]
      rw [h0, zero_add]
    · rw [if_neg heq]
      have hlt : ¬ r + 1 < c := by omega
      have hB : B (r + 1) c = - ∑ j : Fin (r + 1),
          if c ≤ j.1 then A (r + 1) j.1 * B j.1 c else 0 := by
        rw [B]; simp [hlt, heq]
      rw [one_mul, hB,
        Fin.sum_univ_eq_sum_range (fun j => if c ≤ j then A (r + 1) j * B j c else 0)]
      have hsum : ∑ j ∈ Finset.range (r + 1), A (r + 1) j * B j c =
          ∑ j ∈ Finset.range (r + 1), if c ≤ j then A (r + 1) j * B j c else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · rw [B_eq_zero_of_lt (by omega), mul_zero]
      rw [hsum, add_neg_cancel]

def P : ℕ → ℤ → ℤ
  | 0, _ => 1
  | 1, x => x
  | k + 2, x => P (k + 1) x * (x - ((k : ℤ) + 2))

theorem x_mul_P (k : ℕ) (x : ℤ) :
    x * P k x = P (k + 1) x + if k = 0 then 0 else ((k : ℤ) + 1) * P k x := by
  rcases k with _ | _ | k
  · simp [P]
  · simp [P]; ring
  · simp [P]; ring

theorem pow_eq_sum_A_mul_P (n : ℕ) (x : ℤ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1), A n k * P k x := by
  induction n with
  | zero => simp [A, P]
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    simp_rw [mul_left_comm x (A n _), x_mul_P, mul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ k ∈ Finset.range (n + 1), A n k * P (k + 1) x =
          ∑ k ∈ Finset.range (n + 2), (if k = 0 then 0 else A n (k - 1)) * P k x := by
      rw [Finset.sum_range_succ' (fun k => (if k = 0 then 0 else A n (k - 1)) * P k x)]
      simp
    have h2 :
        ∑ k ∈ Finset.range (n + 1),
            A n k * (if k = 0 then 0 else ((k : ℤ) + 1) * P k x) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then 0 else ((k : ℤ) + 1) * A n k) * P k x := by
      rw [Finset.sum_range_succ (fun k => (if k = 0 then 0 else ((k : ℤ) + 1) * A n k) * P k x)]
      rw [A_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp only [mul_zero, ite_self, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases k with _ | k
    · simp [A]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, A]
      push_cast; ring

def Q (r : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (r + 1), B r i * x ^ i

theorem sum_A_mul_Q (n : ℕ) (x : ℤ) :
    ∑ j ∈ Finset.range (n + 1), A n j * Q j x = x ^ n := by
  simp only [Q, Finset.mul_sum]
  have hpad :
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1), A n j * (B j i * x ^ i) =
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), A n j * (B j i * x ^ i) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have hi' : j < i := by simp only [Finset.mem_range, not_lt] at hi; omega
    rw [B_eq_zero_of_lt hi', zero_mul, mul_zero]
  rw [hpad, Finset.sum_comm]
  have hcol :
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), A n j * (B j i * x ^ i) =
        ∑ i ∈ Finset.range (n + 1), (if n = i then 1 else 0) * x ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hmul :
        ∑ j ∈ Finset.range (n + 1), A n j * (B j i * x ^ i) =
          (∑ j ∈ Finset.range (n + 1), A n j * B j i) * x ^ i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul, A_mul_B n i hi']
  rw [hcol]
  simp [Finset.sum_ite_eq]

theorem Q_eq_P (r : ℕ) (x : ℤ) : Q r x = P r x := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have h1 := sum_A_mul_Q r x
    have h2 := pow_eq_sum_A_mul_P r x
    have h3 : ∑ j ∈ Finset.range (r + 1), A r j * Q j x =
        ∑ j ∈ Finset.range (r + 1), A r j * P j x := h1.trans h2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, A_diag, one_mul, one_mul] at h3
    have hsum : ∑ j ∈ Finset.range r, A r j * Q j x = ∑ j ∈ Finset.range r, A r j * P j x := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Finset.mem_range.mp hj)]
    linarith

theorem P_eq_zero_of_ge {r u : ℕ} (hr : 1 ≤ r) (hu : u + 2 ≤ r) :
    P r ((u : ℤ) + 2) = 0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_or_lt_of_le hu with heq | hlt
    · rcases r with _ | r
      · omega
      · have hu0 : r = u := by omega
        subst hu0
        simp [P]
    · rcases r with _ | r
      · omega
      · have hr1 : 1 ≤ r + 1 := by omega
        have hP : P (r + 2) ((u : ℤ) + 2) =
            P (r + 1) ((u : ℤ) + 2) * (((u : ℤ) + 2) - ((r : ℤ) + 2)) := rfl
        rw [hP, ih hr1 (by omega), zero_mul]

theorem P_mul_factorial {r u : ℕ} (hr : 1 ≤ r) (hru : r - 1 ≤ u) :
    P r ((u : ℤ) + 2) * ((u - (r - 1)).factorial : ℤ) =
      ((u : ℤ) + 2) * (u.factorial : ℤ) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases r with _ | r
    · simp [P]
    · have ih' := ih (by omega) (by omega)
      have hP : P (r + 2) ((u : ℤ) + 2) =
          P (r + 1) ((u : ℤ) + 2) * (((u : ℤ) + 2) - ((r : ℤ) + 2)) := rfl
      have hsub : ((u : ℤ) + 2) - ((r : ℤ) + 2) = ((u - r : ℕ) : ℤ) := by
        have hru' : r ≤ u := by omega
        rw [Nat.cast_sub hru']; ring
      have hfac : ((u - r : ℕ) : ℤ) * ((u - (r + 1)).factorial : ℤ) =
          ((u - r).factorial : ℤ) := by
        rw [show u - r = (u - (r + 1)) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      rw [hP, hsub, Nat.add_sub_cancel]
      calc
        P (r + 1) ((u : ℤ) + 2) * ((u - r : ℕ) : ℤ) * ((u - (r + 1)).factorial : ℤ) =
            P (r + 1) ((u : ℤ) + 2) * (((u - r : ℕ) : ℤ) * ((u - (r + 1)).factorial : ℤ)) := by
          ring
        _ = P (r + 1) ((u : ℤ) + 2) * ((u - r).factorial : ℤ) := by rw [hfac]
        _ = ((u : ℤ) + 2) * (u.factorial : ℤ) := ih'

theorem choose_mul_P_eq {m k j : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k < m) (hjk : j < k) :
    (Nat.choose (m - 2) j : ℤ) * ((k - 1).factorial : ℤ) * P (m - k) ((m : ℤ) - j) =
      ((m - 2).factorial : ℤ) * (Nat.choose (k - 1) j : ℤ) * ((m : ℤ) - j) := by
  let u := m - 2 - j
  have hm_j : (m : ℤ) - j = (u : ℤ) + 2 := by
    have hjm : j ≤ m - 2 := by omega
    rw [show u = m - 2 - j from rfl, Nat.cast_sub hjm, Nat.cast_sub (by omega : 2 ≤ m)]
    push_cast; ring
  rw [hm_j]
  have hP := P_mul_factorial (r := m - k) (u := u) (by omega) (by omega)
  have hu_eq : u - (m - k - 1) = k - 1 - j := by omega
  rw [hu_eq] at hP
  have hc1 : Nat.choose (m - 2) j * j.factorial * u.factorial = (m - 2).factorial := by
    simpa [u] using Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ m - 2)
  have hc2 : Nat.choose (k - 1) j * j.factorial * (k - 1 - j).factorial = (k - 1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ k - 1)
  have hc1Z : (Nat.choose (m - 2) j : ℤ) * (j.factorial : ℤ) * (u.factorial : ℤ) =
      ((m - 2).factorial : ℤ) := by exact_mod_cast hc1
  have hc2Z : (Nat.choose (k - 1) j : ℤ) * (j.factorial : ℤ) * ((k - 1 - j).factorial : ℤ) =
      ((k - 1).factorial : ℤ) := by exact_mod_cast hc2
  have hnz : ((j.factorial : ℤ) * ((k - 1 - j).factorial : ℤ)) ≠ 0 := by
    have : 0 < j.factorial := Nat.factorial_pos j
    have : 0 < (k - 1 - j).factorial := Nat.factorial_pos (k - 1 - j)
    positivity
  apply Int.eq_of_mul_eq_mul_right hnz
  calc
    (Nat.choose (m - 2) j : ℤ) * ((k - 1).factorial : ℤ) * P (m - k) ((u : ℤ) + 2) *
        ((j.factorial : ℤ) * ((k - 1 - j).factorial : ℤ)) =
        (Nat.choose (m - 2) j : ℤ) * (j.factorial : ℤ) *
          (P (m - k) ((u : ℤ) + 2) * ((k - 1 - j).factorial : ℤ)) * ((k - 1).factorial : ℤ) := by
      ring
    _ = (Nat.choose (m - 2) j : ℤ) * (j.factorial : ℤ) * (u.factorial : ℤ) *
          ((u : ℤ) + 2) * ((k - 1).factorial : ℤ) := by
      rw [hP]; ring
    _ = ((m - 2).factorial : ℤ) * ((u : ℤ) + 2) *
          ((Nat.choose (k - 1) j : ℤ) * (j.factorial : ℤ) * ((k - 1 - j).factorial : ℤ)) := by
      rw [hc1Z, hc2Z]
    _ = ((m - 2).factorial : ℤ) * (Nat.choose (k - 1) j : ℤ) * ((u : ℤ) + 2) *
          ((j.factorial : ℤ) * ((k - 1 - j).factorial : ℤ)) := by ring

theorem forward_diff_pow (m : ℕ) (hm : 1 ≤ m) :
    ∑ i ∈ Finset.range m,
        (-1 : ℤ) ^ i * (Nat.choose (m - 1) i : ℤ) * ((m : ℤ) - i) ^ (m - 1) =
      ((m - 1).factorial : ℤ) := by
  have hsub (i : ℕ) :
      ((m : ℤ) - i) ^ (m - 1) =
        ∑ t ∈ Finset.range m,
          ((m : ℤ) + 1 - i) ^ t * (-1 : ℤ) ^ (m - 1 - t) * (Nat.choose (m - 1) t : ℤ) := by
    have heq : (m : ℤ) - i = ((m : ℤ) + 1 - i) + (-1 : ℤ) := by ring
    rw [heq, add_pow, show m - 1 + 1 = m by omega]
  simp_rw [hsub, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm :
      ∑ t ∈ Finset.range m, ∑ i ∈ Finset.range m,
          (-1 : ℤ) ^ i * (Nat.choose (m - 1) i : ℤ) *
            (((m : ℤ) + 1 - i) ^ t * (-1 : ℤ) ^ (m - 1 - t) * (Nat.choose (m - 1) t : ℤ)) =
        ∑ t ∈ Finset.range m,
          ((-1 : ℤ) ^ (m - 1 - t) * (Nat.choose (m - 1) t : ℤ)) *
            (((m - 1).factorial : ℤ) * A (t + 1) m) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have hf := factorial_mul_A m hm (t + 1) (Nat.succ_pos t)
    rw [Nat.add_sub_cancel] at hf
    rw [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hterm]
  have hm_eq : Finset.range m = Finset.range ((m - 1) + 1) := by congr 1; omega
  rw [hm_eq, Finset.sum_range_succ]
  have h0 :
      ∑ t ∈ Finset.range (m - 1),
          ((-1 : ℤ) ^ (m - 1 - t) * (Nat.choose (m - 1) t : ℤ)) *
            (((m - 1).factorial : ℤ) * A (t + 1) m) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    rw [A_eq_zero_of_lt (by omega : t + 1 < m), mul_zero, mul_zero]
  rw [h0, zero_add, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul,
    show m - 1 + 1 = m by omega, A_diag, mul_one]

theorem T_formula :
    ∀ m k : ℕ, 1 ≤ k → k ≤ m →
      ((k - 1).factorial : ℤ) * T m k =
        ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (Nat.choose (k - 1) i : ℤ) * ((m : ℤ) - i) ^ (m - 1) := by
  intro m k hk hkm
  have hTunfold : T m k = ∑ i ∈ Finset.range (m - k + 1), B (m - k) i * A (m - 1 + i) (m - 1) := by
    have h1 : ¬ (m = 0 ∧ k = 0) := by omega
    have h2 : ¬ (k = 0 ∨ m < k) := by omega
    simp [T, h1, h2]
  rw [hTunfold]
  rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
  · have hk1 : k = 1 := by omega
    subst hk1
    simp [B_diag, A_diag]
  · rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · simp only [Nat.sub_self, Nat.zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
        B_diag, A_diag, mul_one]
      exact (forward_diff_pow k hk).symm
    · have hm_nz : ((m - 2).factorial : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (m - 2)).ne'
      apply Int.eq_of_mul_eq_mul_left hm_nz
      have h1 :
          ((m - 2).factorial : ℤ) *
              (((k - 1).factorial : ℤ) *
                ∑ i ∈ Finset.range (m - k + 1), B (m - k) i * A (m - 1 + i) (m - 1)) =
            ((k - 1).factorial : ℤ) *
              ∑ i ∈ Finset.range (m - k + 1),
                B (m - k) i * (((m - 2).factorial : ℤ) * A (m - 1 + i) (m - 1)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [h1]
      have hA :
          ∑ i ∈ Finset.range (m - k + 1),
              B (m - k) i * (((m - 2).factorial : ℤ) * A (m - 1 + i) (m - 1)) =
            ∑ i ∈ Finset.range (m - k + 1),
              B (m - k) i * ∑ j ∈ Finset.range (m - 1),
                (-1 : ℤ) ^ j * (Nat.choose (m - 2) j : ℤ) * ((m : ℤ) - j) ^ (m - 2 + i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hf := factorial_mul_A (m - 1) (by omega) (m - 1 + i) (by omega)
        rw [show m - 1 - 1 = m - 2 by omega] at hf
        rw [hf]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpow : m - 1 + i - 1 = m - 2 + i := by omega
        have hbase : ((m - 1 : ℕ) : ℤ) + 1 - j = (m : ℤ) - j := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]; ring
        rw [hpow, hbase]
      rw [hA]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have hQ :
          ∑ j ∈ Finset.range (m - 1), ∑ i ∈ Finset.range (m - k + 1),
              ((k - 1).factorial : ℤ) * (B (m - k) i *
                ((-1 : ℤ) ^ j * (Nat.choose (m - 2) j : ℤ) * ((m : ℤ) - j) ^ (m - 2 + i))) =
            ∑ j ∈ Finset.range (m - 1),
              (-1 : ℤ) ^ j * ((m : ℤ) - j) ^ (m - 2) *
                ((Nat.choose (m - 2) j : ℤ) * ((k - 1).factorial : ℤ) * Q (m - k) ((m : ℤ) - j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Q]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_add]
        ring
      rw [hQ]
      simp_rw [Q_eq_P]
      have hsplit : Finset.range (m - 1) = Finset.range k ∪ Finset.Ico k (m - 1) := by
        ext x
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range k) (Finset.Ico k (m - 1)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_range] at hx1
        simp only [Finset.mem_Ico] at hx2
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail :
          ∑ j ∈ Finset.Ico k (m - 1),
              (-1 : ℤ) ^ j * ((m : ℤ) - j) ^ (m - 2) *
                ((Nat.choose (m - 2) j : ℤ) * ((k - 1).factorial : ℤ) * P (m - k) ((m : ℤ) - j)) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_Ico.mp hj
        let u := m - 2 - j
        have hm_j : (m : ℤ) - j = (u : ℤ) + 2 := by
          have hjm : j ≤ m - 2 := by omega
          rw [show u = m - 2 - j from rfl, Nat.cast_sub hjm, Nat.cast_sub (by omega : 2 ≤ m)]
          push_cast; ring
        rw [hm_j, P_eq_zero_of_ge (by omega : 1 ≤ m - k) (by omega : u + 2 ≤ m - k), mul_zero,
          mul_zero]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [choose_mul_P_eq hm2 hk hlt hj']
      have hp : ((m : ℤ) - j) ^ (m - 2) * ((m : ℤ) - j) = ((m : ℤ) - j) ^ (m - 1) := by
        rw [← pow_succ, show m - 2 + 1 = m - 1 by omega]
      calc
        (-1 : ℤ) ^ j * ((m : ℤ) - j) ^ (m - 2) *
            (((m - 2).factorial : ℤ) * (Nat.choose (k - 1) j : ℤ) * ((m : ℤ) - j)) =
            ((m - 2).factorial : ℤ) *
              ((-1 : ℤ) ^ j * (Nat.choose (k - 1) j : ℤ) *
                (((m : ℤ) - j) ^ (m - 2) * ((m : ℤ) - j))) := by ring
        _ = ((m - 2).factorial : ℤ) *
              ((-1 : ℤ) ^ j * (Nat.choose (k - 1) j : ℤ) * ((m : ℤ) - j) ^ (m - 1)) := by
          rw [hp]

theorem T_diag (n : ℕ) : T n n = 1 := by
  cases n with
  | zero => simp [T]
  | succ n =>
    simp [T, B_diag, A_diag]

noncomputable def expQ (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => c ^ n / (n.factorial : ℚ)

theorem coeff_expQ (c : ℚ) (n : ℕ) :
    PowerSeries.coeff n (expQ c) = c ^ n / (n.factorial : ℚ) := by
  simp [expQ]

theorem expQ_zero : expQ 0 = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_expQ]
  | succ n => simp [coeff_expQ, zero_pow (Nat.succ_ne_zero n)]

theorem expQ_add (a b : ℚ) : expQ (a + b) = expQ a * expQ b := by
  ext n
  rw [coeff_expQ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_eq_iff hfac, Finset.sum_mul, add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_expQ, coeff_expQ]
  have hc : (Nat.choose n i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have h2 : ((n - i).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - i)).ne'
  field_simp [h1, h2]
  rw [← hc]
  ring

theorem derivative_expQ (c : ℚ) :
    PowerSeries.derivative ℚ (expQ c) = PowerSeries.C c * expQ c := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_expQ, PowerSeries.coeff_C_mul, coeff_expQ]
  rw [Nat.factorial_succ, pow_succ']
  have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hfn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  push_cast
  field_simp [hn1, hfn]

theorem coeff_zero_eq (φ : PowerSeries ℚ) :
    PowerSeries.coeff 0 φ = PowerSeries.constantCoeff φ :=
  congr_fun PowerSeries.coeff_zero_eq_constantCoeff φ

theorem deriv_mul (a b : PowerSeries ℚ) :
    PowerSeries.derivative ℚ (a * b) =
      PowerSeries.derivative ℚ a * b + a * PowerSeries.derivative ℚ b := by
  rw [Derivation.leibniz]
  simp [smul_eq_mul, mul_comm, add_comm]

noncomputable def g : PowerSeries ℚ := 1 - expQ (-1)

theorem constantCoeff_g : PowerSeries.constantCoeff g = 0 := by
  rw [← coeff_zero_eq, g, map_sub, PowerSeries.coeff_one, if_pos rfl, coeff_expQ]
  norm_num

theorem hasSubst_g : PowerSeries.HasSubst g :=
  PowerSeries.HasSubst.of_constantCoeff_zero constantCoeff_g

theorem derivative_g : PowerSeries.derivative ℚ g = expQ (-1) := by
  rw [g, show (1 : PowerSeries ℚ) = PowerSeries.C 1 by rw [map_one], map_sub,
    PowerSeries.derivative_C, zero_sub, derivative_expQ,
    show PowerSeries.C (-1 : ℚ) = -1 by rw [map_neg, map_one]]
  ring

noncomputable def u : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1 / (n : ℚ)

theorem coeff_u (n : ℕ) :
    PowerSeries.coeff n u = if n = 0 then 0 else 1 / (n : ℚ) := by
  simp [u]

theorem coeff_one_sub_X_mul (φ : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * φ) =
      if n = 0 then PowerSeries.coeff 0 φ
      else PowerSeries.coeff n φ - PowerSeries.coeff (n - 1) φ := by
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | n
  · have h0 : PowerSeries.coeff 0 (PowerSeries.X * φ) = 0 := by
      rw [coeff_zero_eq, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    rw [if_pos rfl, h0, sub_zero, coeff_zero_eq]
  · rw [show n + 1 - 1 = n by omega, if_neg (Nat.succ_ne_zero n)]
    congr 1
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul]

theorem one_sub_X_mul_deriv_u :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ u = 1 := by
  have hdu : PowerSeries.derivative ℚ u = PowerSeries.mk fun _ => (1 : ℚ) := by
    ext n
    rw [PowerSeries.coeff_derivative, coeff_u, PowerSeries.coeff_mk]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hn]
  ext n
  rw [coeff_one_sub_X_mul, hdu]
  cases n with
  | zero => simp
  | succ n => simp

theorem derivative_pow_series (φ : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.derivative ℚ (φ ^ k) =
      if k = 0 then 0 else PowerSeries.C (k : ℚ) * φ ^ (k - 1) * PowerSeries.derivative ℚ φ := by
  induction k with
  | zero =>
    rw [pow_zero, show (1 : PowerSeries ℚ) = PowerSeries.C 1 by rw [map_one],
      PowerSeries.derivative_C, if_pos rfl]
  | succ k ih =>
    rcases k with _ | k
    · simp
    · rw [pow_succ, deriv_mul, ih, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel]
      have hterm : PowerSeries.C ((k + 1 : ℕ) : ℚ) * φ ^ k * PowerSeries.derivative ℚ φ * φ =
          PowerSeries.C ((k + 1 : ℕ) : ℚ) * φ ^ (k + 1) * PowerSeries.derivative ℚ φ := by
        rw [pow_succ]; ring
      rw [hterm, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel,
        show ((k + 1 + 1 : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) + 1 by push_cast; ring,
        map_add, map_one]
      ring

theorem u_subst_g : PowerSeries.subst g u = PowerSeries.X := by
  have hXdiv : PowerSeries.X ∣ u := by
    rw [← pow_one PowerSeries.X, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    simp [coeff_u]
  obtain ⟨u1, hu1⟩ := hXdiv
  have hc0 : PowerSeries.constantCoeff (PowerSeries.subst g u) = 0 := by
    rw [hu1, PowerSeries.subst_mul hasSubst_g, PowerSeries.subst_X hasSubst_g, map_mul,
      constantCoeff_g, zero_mul]
  have hd_eq : PowerSeries.subst g ((1 - PowerSeries.X) * PowerSeries.derivative ℚ u) = 1 := by
    rw [one_sub_X_mul_deriv_u, show (1 : PowerSeries ℚ) = PowerSeries.C 1 by exact (map_one _).symm,
      PowerSeries.subst_C]
    exact map_one _
  rw [PowerSeries.subst_mul hasSubst_g,
    show (1 : PowerSeries ℚ) = PowerSeries.C 1 by exact (map_one _).symm,
    PowerSeries.subst_sub hasSubst_g, PowerSeries.subst_C, map_one,
    PowerSeries.subst_X hasSubst_g] at hd_eq
  have h1g : (1 : PowerSeries ℚ) - g = expQ (-1) := by
    rw [g]; ring
  rw [h1g] at hd_eq
  change expQ (-1) * PowerSeries.subst g (PowerSeries.derivative ℚ u) = 1 at hd_eq
  have hd : PowerSeries.derivative ℚ (PowerSeries.subst g u) = 1 := by
    rw [PowerSeries.derivative_subst hasSubst_g, derivative_g, mul_comm, hd_eq]
  ext n
  rcases n with _ | n
  · rw [coeff_zero_eq, hc0, PowerSeries.coeff_X, if_neg zero_ne_one]
  · have hstep : ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) (PowerSeries.subst g u) =
        ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) PowerSeries.X := by
      have h1 := congr_arg (PowerSeries.coeff n) hd
      rw [PowerSeries.coeff_derivative] at h1
      have hn : PowerSeries.coeff n (1 : PowerSeries ℚ) =
          PowerSeries.coeff (n + 1) PowerSeries.X * ((n : ℚ) + 1) := by
        rw [PowerSeries.coeff_one, PowerSeries.coeff_X]
        cases n with
        | zero => simp
        | succ n => simp
      push_cast at h1 hn ⊢
      linarith
    have hn0 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hn0 hstep

noncomputable def z : PowerSeries ℚ := (1 - PowerSeries.X) * u

theorem z_subst_g : PowerSeries.subst g z = expQ (-1) * PowerSeries.X := by
  rw [z, PowerSeries.subst_mul hasSubst_g,
    show (1 : PowerSeries ℚ) = PowerSeries.C 1 by rw [map_one],
    PowerSeries.subst_sub hasSubst_g, PowerSeries.subst_C, PowerSeries.subst_X hasSubst_g,
    u_subst_g, map_one, g]
  ring

theorem one_sub_X_mul_deriv_z :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ z = (1 - PowerSeries.X) - z := by
  rw [z, deriv_mul, show (1 : PowerSeries ℚ) = PowerSeries.C 1 by rw [map_one], map_sub,
    PowerSeries.derivative_C, PowerSeries.derivative_X, zero_sub, map_one]
  have hmul :
      (1 - PowerSeries.X) * ((-1) * u + (1 - PowerSeries.X) * PowerSeries.derivative ℚ u) =
        -(1 - PowerSeries.X) * u + (1 - PowerSeries.X) * ((1 - PowerSeries.X) * PowerSeries.derivative ℚ u) := by
    ring
  rw [hmul, one_sub_X_mul_deriv_u, mul_one]
  ring

noncomputable def F (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (1 / (k.factorial : ℚ)) * z ^ k

theorem F_subst_g (k : ℕ) :
    PowerSeries.subst g (F k) =
      PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * expQ (-(k : ℚ)) := by
  rw [F, PowerSeries.subst_mul hasSubst_g, PowerSeries.subst_C, PowerSeries.subst_pow hasSubst_g,
    z_subst_g, mul_pow]
  have hexp : (expQ (-1)) ^ k = expQ (-(k : ℚ)) := by
    induction k with
    | zero =>
      simp [expQ_zero]
    | succ k ih =>
      rw [pow_succ, ih, ← expQ_add]
      congr 1
      push_cast; ring
  rw [hexp]
  change PowerSeries.C (1 / (k.factorial : ℚ)) * (expQ (-(k : ℚ)) * PowerSeries.X ^ k) =
    PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * expQ (-(k : ℚ))
  ring

theorem one_sub_X_mul_deriv_F (k : ℕ) (hk : 1 ≤ k) :
    (1 - PowerSeries.X) * PowerSeries.derivative ℚ (F k) =
      (1 - PowerSeries.X) * F (k - 1) - PowerSeries.C (k : ℚ) * F k := by
  rw [F, deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add,
    derivative_pow_series z k, if_neg (by omega)]
  have hfac : (k : ℚ) * (1 / (k.factorial : ℚ)) = 1 / ((k - 1).factorial : ℚ) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    have hk' : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfk' : (k'.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k').ne'
    push_cast
    field_simp [hk', hfk']
  calc
    (1 - PowerSeries.X) *
        (PowerSeries.C (1 / (k.factorial : ℚ)) *
          (PowerSeries.C (k : ℚ) * z ^ (k - 1) * PowerSeries.derivative ℚ z)) =
        PowerSeries.C ((k : ℚ) * (1 / (k.factorial : ℚ))) * z ^ (k - 1) *
          ((1 - PowerSeries.X) * PowerSeries.derivative ℚ z) := by
      rw [map_mul]; ring
    _ = PowerSeries.C (1 / ((k - 1).factorial : ℚ)) * z ^ (k - 1) * ((1 - PowerSeries.X) - z) := by
      rw [hfac, one_sub_X_mul_deriv_z]
    _ = (1 - PowerSeries.X) * F (k - 1) - PowerSeries.C (k : ℚ) * F k := by
      rw [F, F]
      have hz : z ^ (k - 1) * z = z ^ k := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hfac2 : (k : ℚ) * (1 / (k.factorial : ℚ)) = 1 / ((k - 1).factorial : ℚ) := hfac
      rw [mul_sub, show PowerSeries.C (1 / ((k - 1).factorial : ℚ)) * z ^ (k - 1) * z =
        PowerSeries.C (k : ℚ) * (PowerSeries.C (1 / (k.factorial : ℚ)) * z ^ k) by
        calc
          PowerSeries.C (1 / ((k - 1).factorial : ℚ)) * z ^ (k - 1) * z =
              PowerSeries.C ((k : ℚ) * (1 / (k.factorial : ℚ))) * (z ^ (k - 1) * z) := by
            rw [hfac2]; ring
          _ = PowerSeries.C (k : ℚ) * (PowerSeries.C (1 / (k.factorial : ℚ)) * z ^ k) := by
            rw [map_mul, hz]; ring]
      ring

theorem coeff_z_zero : PowerSeries.coeff 0 z = 0 := by
  rw [z, coeff_one_sub_X_mul, if_pos rfl, coeff_u, if_pos rfl]

theorem coeff_z_one : PowerSeries.coeff 1 z = 1 := by
  rw [z, coeff_one_sub_X_mul, if_neg one_ne_zero, coeff_u, if_neg one_ne_zero, coeff_u,
    if_pos rfl]
  norm_num

theorem coeff_z_pow_lt {k n : ℕ} (h : n < k) : PowerSeries.coeff n (z ^ k) = 0 := by
  have hX : PowerSeries.X ∣ z := by
    rw [← pow_one PowerSeries.X, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact coeff_z_zero
  have hXk : PowerSeries.X ^ k ∣ z ^ k := pow_dvd_pow_of_dvd hX k
  rw [PowerSeries.X_pow_dvd_iff] at hXk
  exact hXk n h

theorem coeff_z_pow_diag (k : ℕ) : PowerSeries.coeff k (z ^ k) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_range_succ']
    have hrest :
        ∑ x ∈ Finset.range (k + 1),
            PowerSeries.coeff (x + 1) z * PowerSeries.coeff (k + 1 - (x + 1)) (z ^ k) =
          PowerSeries.coeff 1 z * PowerSeries.coeff k (z ^ k) := by
      rw [Finset.sum_range_succ']
      have h0 :
          ∑ x ∈ Finset.range k,
              PowerSeries.coeff (x + 1 + 1) z *
                PowerSeries.coeff (k + 1 - (x + 1 + 1)) (z ^ k) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx' := Finset.mem_range.mp hx
        rw [coeff_z_pow_lt (by omega), mul_zero]
      rw [h0, zero_add]
      simp
    rw [hrest, coeff_z_zero, zero_mul, add_zero, coeff_z_one, one_mul, ih]

theorem coeff_F_eq_A354795 (n k : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (F k) = (A354795 n k : ℚ) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases lt_trichotomy n k with hlt | rfl | hgt
    · rw [F, PowerSeries.coeff_C_mul, coeff_z_pow_lt hlt, mul_zero, mul_zero]
      simp [A354795, hlt]
    · rw [F, PowerSeries.coeff_C_mul, coeff_z_pow_diag, mul_one]
      have hfn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
      rw [mul_one_div_cancel hfn]
      simp [A354795, t]
    · rcases k with _ | k
      · rw [F, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, mul_one,
          PowerSeries.coeff_one, if_neg (by omega), mul_zero]
        simp [A354795, t, show n ≠ 0 by omega]
      · have hn2 : 2 ≤ n := by omega
        have hrec_eq := congr_arg (PowerSeries.coeff (n - 1))
          (one_sub_X_mul_deriv_F (k + 1) (by omega))
        rw [coeff_one_sub_X_mul, if_neg (by omega), PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative, map_sub, coeff_one_sub_X_mul, if_neg (by omega),
          PowerSeries.coeff_C_mul] at hrec_eq
        rw [show n - 1 + 1 = n by omega, show n - 1 - 1 + 1 = n - 1 by omega,
          show n - 1 - 1 = n - 2 by omega, show k + 1 - 1 = k by omega] at hrec_eq
        have hfac_n : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
          rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
          push_cast; ring
        have hfac_nm1 : ((n - 1).factorial : ℚ) = ((n : ℚ) - 1) * ((n - 2).factorial : ℚ) := by
          rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
          push_cast
          rw [Nat.cast_sub (by omega : 2 ≤ n)]
          ring
        have hmul := congr_arg (fun x => ((n - 1).factorial : ℚ) * x) hrec_eq
        have hLHS :
            ((n - 1).factorial : ℚ) *
                (PowerSeries.coeff n (F (k + 1)) * (↑(n - 1) + 1) -
                  PowerSeries.coeff (n - 1) (F (k + 1)) * (↑(n - 2) + 1)) =
              (n.factorial : ℚ) * PowerSeries.coeff n (F (k + 1)) -
                ((n : ℚ) - 1) * (((n - 1).factorial : ℚ) * PowerSeries.coeff (n - 1) (F (k + 1))) := by
          rw [mul_sub, hfac_n, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
          push_cast; ring
        have hRHS :
            ((n - 1).factorial : ℚ) *
                (PowerSeries.coeff (n - 1) (F k) - PowerSeries.coeff (n - 2) (F k) -
                  ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff (n - 1) (F (k + 1))) =
              ((n - 1).factorial : ℚ) * PowerSeries.coeff (n - 1) (F k) -
                ((n : ℚ) - 1) * (((n - 2).factorial : ℚ) * PowerSeries.coeff (n - 2) (F k)) -
                ((k + 1 : ℕ) : ℚ) * (((n - 1).factorial : ℚ) * PowerSeries.coeff (n - 1) (F (k + 1))) := by
          rw [mul_sub, mul_sub, hfac_nm1]
          ring
        rw [hLHS, hRHS, ih (n - 1) (by omega) (k + 1), ih (n - 1) (by omega) k,
          ih (n - 2) (by omega) k] at hmul
        have hA_rec :
            (A354795 n (k + 1) : ℚ) =
              ((n : ℚ) - 1 - ((k + 1 : ℕ) : ℚ)) * (A354795 (n - 1) (k + 1) : ℚ) +
                (A354795 (n - 1) k : ℚ) - ((n : ℚ) - 1) * (A354795 (n - 2) k : ℚ) := by
          have ht : t n (k + 1) =
              ((n : ℤ) - 1) * t (n - 2) k - ((n : ℤ) - 1 - (k + 1 : ℕ)) * t (n - 1) (k + 1) +
                t (n - 1) k := by
            have hlt' : ¬ n < k + 1 := by omega
            have heq' : n ≠ k + 1 := by omega
            have hk0' : k + 1 ≠ 0 := by omega
            rw [t]
            simp only [hlt', ↓reduceIte, heq', hk0', Nat.add_sub_cancel]
          have hA1 : A354795 n (k + 1) = (-1 : ℤ) ^ (n - (k + 1)) * t n (k + 1) := by
            simp [A354795, show ¬ n < k + 1 by omega]
          have hA2 : A354795 (n - 1) (k + 1) = (-1 : ℤ) ^ (n - 1 - (k + 1)) * t (n - 1) (k + 1) := by
            simp [A354795, show ¬ n - 1 < k + 1 by omega]
          have hA3 : A354795 (n - 1) k = (-1 : ℤ) ^ (n - 1 - k) * t (n - 1) k := by
            simp [A354795, show ¬ n - 1 < k by omega]
          have hA4 : A354795 (n - 2) k = (-1 : ℤ) ^ (n - 2 - k) * t (n - 2) k := by
            simp [A354795, show ¬ n - 2 < k by omega]
          have hs1 : (-1 : ℤ) ^ (n - (k + 1)) = - (-1 : ℤ) ^ (n - 1 - (k + 1)) := by
            rw [show n - (k + 1) = (n - 1 - (k + 1)) + 1 by omega, pow_succ]
            ring
          have hs2 : (-1 : ℤ) ^ (n - (k + 1)) = (-1 : ℤ) ^ (n - 1 - k) := by
            congr 1; omega
          have hs3 : (-1 : ℤ) ^ (n - (k + 1)) = - (-1 : ℤ) ^ (n - 2 - k) := by
            rw [show n - (k + 1) = (n - 2 - k) + 1 by omega, pow_succ]
            ring
          have hZ : A354795 n (k + 1) =
              ((n : ℤ) - 1 - ((k + 1 : ℕ) : ℤ)) * A354795 (n - 1) (k + 1) +
                A354795 (n - 1) k - ((n : ℤ) - 1) * A354795 (n - 2) k := by
            rw [hA1, ht]
            have ht1 : (-1 : ℤ) ^ (n - (k + 1)) * t (n - 2) k = - A354795 (n - 2) k := by
              rw [hA4, hs3]; ring
            have ht2 : (-1 : ℤ) ^ (n - (k + 1)) * t (n - 1) (k + 1) = - A354795 (n - 1) (k + 1) := by
              rw [hA2, hs1]; ring
            have ht3 : (-1 : ℤ) ^ (n - (k + 1)) * t (n - 1) k = A354795 (n - 1) k := by
              rw [hA3, hs2]
            calc
              (-1 : ℤ) ^ (n - (k + 1)) *
                  (((n : ℤ) - 1) * t (n - 2) k - ((n : ℤ) - 1 - ↑(k + 1)) * t (n - 1) (k + 1) +
                    t (n - 1) k) =
                  ((n : ℤ) - 1) * ((-1 : ℤ) ^ (n - (k + 1)) * t (n - 2) k) -
                    ((n : ℤ) - 1 - ↑(k + 1)) * ((-1 : ℤ) ^ (n - (k + 1)) * t (n - 1) (k + 1)) +
                    (-1 : ℤ) ^ (n - (k + 1)) * t (n - 1) k := by ring
              _ = ((n : ℤ) - 1) * (- A354795 (n - 2) k) -
                    ((n : ℤ) - 1 - ↑(k + 1)) * (- A354795 (n - 1) (k + 1)) +
                    A354795 (n - 1) k := by rw [ht1, ht2, ht3]
              _ = _ := by ring
          exact_mod_cast hZ
        linarith

def M (m k : ℕ) : ℤ :=
  if m = 0 then 0 else A354795 m k - ((m : ℤ) - 1) * A354795 (m - 1) k

theorem M_eq_zero_of_lt {m k : ℕ} (h : m < k) : M m k = 0 := by
  by_cases hm : m = 0
  · simp [M, hm]
  · simp [M, hm, A354795, h, show m - 1 < k by omega]

noncomputable def G (k : ℕ) : PowerSeries ℚ :=
  (1 - PowerSeries.X) * PowerSeries.derivative ℚ (F k)

theorem coeff_G (r k : ℕ) :
    (r.factorial : ℚ) * PowerSeries.coeff r (G k) = (M (r + 1) k : ℚ) := by
  rw [G, coeff_one_sub_X_mul]
  cases r with
  | zero =>
    rw [if_pos rfl, PowerSeries.coeff_derivative, Nat.factorial_zero, Nat.cast_one, one_mul]
    simp only [zero_add, Nat.cast_zero, mul_one]
    have hF1 := coeff_F_eq_A354795 1 k
    simp only [Nat.factorial_one, Nat.cast_one, one_mul] at hF1
    rw [hF1]
    simp [M]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero r), PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
      Nat.add_sub_cancel]
    have hfac2 : ((r + 2).factorial : ℚ) = ((r + 1 + 1 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast; ring
    have h1 :
        ((r + 1).factorial : ℚ) *
            (PowerSeries.coeff (r + 2) (F k) * (↑(r + 1) + 1) -
              PowerSeries.coeff (r + 1) (F k) * (↑r + 1)) =
          ((r + 2).factorial : ℚ) * PowerSeries.coeff (r + 2) (F k) -
            ((r : ℚ) + 1) * (((r + 1).factorial : ℚ) * PowerSeries.coeff (r + 1) (F k)) := by
      rw [mul_sub, hfac2]
      push_cast; ring
    rw [h1, coeff_F_eq_A354795 (r + 2) k, coeff_F_eq_A354795 (r + 1) k]
    simp only [M, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    push_cast; ring

theorem subst_sum (s : Finset ℕ) (f : ℕ → PowerSeries ℚ) :
    PowerSeries.subst g (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.subst g (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← map_zero PowerSeries.C, PowerSeries.subst_C]
    rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PowerSeries.subst_add hasSubst_g, ih]

theorem expQ_neg_nat (k : ℕ) : (expQ (-1)) ^ k = expQ (-(k : ℚ)) := by
  induction k with
  | zero => simp [expQ_zero]
  | succ k ih =>
    rw [pow_succ, ih, ← expQ_add]
    congr 1
    push_cast; ring

theorem G_subst_g (k : ℕ) :
    PowerSeries.subst g (G k) = PowerSeries.derivative ℚ (PowerSeries.subst g (F k)) := by
  rw [G, PowerSeries.subst_mul hasSubst_g,
    show (1 : PowerSeries ℚ) = PowerSeries.C 1 by rw [map_one],
    PowerSeries.subst_sub hasSubst_g, PowerSeries.subst_C, map_one, PowerSeries.subst_X hasSubst_g,
    show (1 : PowerSeries ℚ) - g = expQ (-1) by rw [g]; ring,
    PowerSeries.derivative_subst hasSubst_g, derivative_g, mul_comm]

theorem expQ_mul_G_subst_g (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).factorial : ℚ) *
        PowerSeries.coeff (n - 1) (expQ n * PowerSeries.subst g (G k)) =
      if n = k then 1 else 0 := by
  rw [G_subst_g, F_subst_g]
  have hd :
      PowerSeries.derivative ℚ
          (PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.X ^ k * expQ (-(k : ℚ))) =
        PowerSeries.C (1 / ((k - 1).factorial : ℚ)) *
          (PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) -
            PowerSeries.X ^ k * expQ (-(k : ℚ))) := by
    rw [mul_assoc, deriv_mul, PowerSeries.derivative_C, zero_mul, zero_add, deriv_mul,
      derivative_pow_series PowerSeries.X k, if_neg (by omega), PowerSeries.derivative_X,
      mul_one, derivative_expQ]
    have hfac : (1 / (k.factorial : ℚ)) * (k : ℚ) = 1 / ((k - 1).factorial : ℚ) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.factorial_succ]
      have hk' : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfk' : (k'.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k').ne'
      push_cast; field_simp [hk', hfk']
    have hC1 :
        PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.C (k : ℚ) =
          PowerSeries.C ((1 / (k.factorial : ℚ)) * (k : ℚ)) :=
      (map_mul (PowerSeries.C : ℚ →+* PowerSeries ℚ) _ _).symm
    have hC2 : PowerSeries.C (-(k : ℚ)) = -PowerSeries.C (k : ℚ) :=
      map_neg (PowerSeries.C : ℚ →+* PowerSeries ℚ) _
    calc
      PowerSeries.C (1 / (k.factorial : ℚ)) *
          (PowerSeries.C (k : ℚ) * PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) +
            PowerSeries.X ^ k * (PowerSeries.C (-(k : ℚ)) * expQ (-(k : ℚ)))) =
          PowerSeries.C ((1 / (k.factorial : ℚ)) * (k : ℚ)) *
            (PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) - PowerSeries.X ^ k * expQ (-(k : ℚ))) := by
        calc
          PowerSeries.C (1 / (k.factorial : ℚ)) *
              (PowerSeries.C (k : ℚ) * PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) +
                PowerSeries.X ^ k * (PowerSeries.C (-(k : ℚ)) * expQ (-(k : ℚ)))) =
              (PowerSeries.C (1 / (k.factorial : ℚ)) * PowerSeries.C (k : ℚ)) *
                (PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) - PowerSeries.X ^ k * expQ (-(k : ℚ))) := by
            rw [hC2]; ring
          _ = _ := by rw [hC1]
      _ = _ := by rw [hfac]
  rw [hd]
  have hmul :
      expQ (n : ℚ) *
          (PowerSeries.C (1 / ((k - 1).factorial : ℚ)) *
            (PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) - PowerSeries.X ^ k * expQ (-(k : ℚ)))) =
        PowerSeries.C (1 / ((k - 1).factorial : ℚ)) *
          (PowerSeries.X ^ (k - 1) * expQ ((n : ℚ) - k) -
            PowerSeries.X ^ k * expQ ((n : ℚ) - k)) := by
    have hexp : expQ (n : ℚ) * expQ (-(k : ℚ)) = expQ ((n : ℚ) - k) := by
      rw [← expQ_add]; congr 1; ring
    calc
      expQ (n : ℚ) *
          (PowerSeries.C (1 / ((k - 1).factorial : ℚ)) *
            (PowerSeries.X ^ (k - 1) * expQ (-(k : ℚ)) - PowerSeries.X ^ k * expQ (-(k : ℚ)))) =
          PowerSeries.C (1 / ((k - 1).factorial : ℚ)) *
            (PowerSeries.X ^ (k - 1) * (expQ (n : ℚ) * expQ (-(k : ℚ))) -
              PowerSeries.X ^ k * (expQ (n : ℚ) * expQ (-(k : ℚ)))) := by ring
      _ = _ := by rw [hexp]
  rw [hmul, PowerSeries.coeff_C_mul, map_sub]
  have hc1 :
      PowerSeries.coeff (n - 1) (PowerSeries.X ^ (k - 1) * expQ ((n : ℚ) - k)) =
        ((n : ℚ) - k) ^ (n - k) / ((n - k).factorial : ℚ) := by
    rw [show n - 1 = (n - k) + (k - 1) by omega, PowerSeries.coeff_X_pow_mul, coeff_expQ]
  by_cases heq : n = k
  · subst heq
    rw [if_pos rfl]
    have hc2 : PowerSeries.coeff (n - 1) (PowerSeries.X ^ n * expQ ((n : ℚ) - n)) = 0 := by
      have hdvd : PowerSeries.X ^ n ∣ PowerSeries.X ^ n * expQ ((n : ℚ) - n) := dvd_mul_right _ _
      rw [PowerSeries.X_pow_dvd_iff] at hdvd
      exact hdvd (n - 1) (by omega)
    rw [hc1, hc2, Nat.sub_self, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one]
    have hfk : ((n - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n - 1)).ne'
    field_simp [hfk]
  · rw [if_neg heq]
    have hc2 :
        PowerSeries.coeff (n - 1) (PowerSeries.X ^ k * expQ ((n : ℚ) - k)) =
          ((n : ℚ) - k) ^ (n - k - 1) / ((n - k - 1).factorial : ℚ) := by
      rw [show n - 1 = (n - k - 1) + k by omega, PowerSeries.coeff_X_pow_mul, coeff_expQ]
    rw [hc1, hc2]
    have hsub :
        ((n : ℚ) - k) ^ (n - k) / ((n - k).factorial : ℚ) -
          ((n : ℚ) - k) ^ (n - k - 1) / ((n - k - 1).factorial : ℚ) = 0 := by
      have hnk : 1 ≤ n - k := by omega
      rw [show n - k = (n - k - 1) + 1 by omega, pow_succ, Nat.factorial_succ]
      have h1 : ((n - k - 1 : ℕ) : ℚ) + 1 = (n : ℚ) - k := by
        rw [← Nat.cast_succ, show (n - k - 1).succ = n - k by omega,
          Nat.cast_sub (by omega : k ≤ n)]
      have h2 : ((n - k - 1).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n - k - 1)).ne'
      have h3 : (n : ℚ) - k ≠ 0 := by
        have : (k : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : k < n)
        linarith
      push_cast
      rw [h1]
      field_simp [h2, h3]
      ring
    rw [hsub, mul_zero, mul_zero]

theorem sum_T_mul_M (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ m ∈ Finset.Icc k n, T n m * M m k = if n = k then 1 else 0 := by
  have hn1 : 1 ≤ n := by omega
  let G_trunc : PowerSeries ℚ :=
    ∑ r ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff r (G k)) * PowerSeries.X ^ r
  have hdvd : PowerSeries.X ^ n ∣ G k - G_trunc := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, map_sum]
    have hsum :
        ∑ r ∈ Finset.range n,
            PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff r (G k)) * PowerSeries.X ^ r) =
          PowerSeries.coeff m (G k) := by
      have hterm :
          ∑ r ∈ Finset.range n,
              PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff r (G k)) * PowerSeries.X ^ r) =
            ∑ r ∈ Finset.range n, if r = m then PowerSeries.coeff r (G k) else 0 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases hrm : r = m
        · subst hrm; simp
        · have hmne : m ≠ r := fun h => hrm h.symm
          simp [hrm, hmne]
      rw [hterm, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hm)]
    rw [hsum, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have hG : G k = G_trunc + PowerSeries.X ^ n * R := by
    rw [← hR]; ring
  have hsubst :
      PowerSeries.subst g (G k) =
        (∑ r ∈ Finset.range n, PowerSeries.C (PowerSeries.coeff r (G k)) * g ^ r) +
          g ^ n * PowerSeries.subst g R := by
    conv_lhs => rw [hG]
    rw [PowerSeries.subst_add hasSubst_g, PowerSeries.subst_mul hasSubst_g,
      PowerSeries.subst_pow hasSubst_g, PowerSeries.subst_X hasSubst_g]
    congr 1
    dsimp only [G_trunc]
    rw [subst_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [PowerSeries.subst_mul hasSubst_g, PowerSeries.subst_C, PowerSeries.subst_pow hasSubst_g,
      PowerSeries.subst_X hasSubst_g]
    rfl
  have hXg : PowerSeries.X ∣ g := by
    rw [← pow_one PowerSeries.X, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    rw [coeff_zero_eq, constantCoeff_g]
  have htail :
      PowerSeries.coeff (n - 1) (expQ n * (g ^ n * PowerSeries.subst g R)) = 0 := by
    have hXn : PowerSeries.X ^ n ∣ g ^ n := pow_dvd_pow_of_dvd hXg n
    have hdvd2 : PowerSeries.X ^ n ∣ expQ n * (g ^ n * PowerSeries.subst g R) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hXn _) _
    rw [PowerSeries.X_pow_dvd_iff] at hdvd2
    exact hdvd2 (n - 1) (by omega)
  have hterm_g (r : ℕ) (hr : r < n) :
      ((n - 1).factorial : ℚ) * PowerSeries.coeff (n - 1) (expQ n * g ^ r) =
        (r.factorial : ℚ) * (T n (r + 1) : ℚ) := by
    have hgpow :
        expQ (n : ℚ) * g ^ r =
          ∑ i ∈ Finset.range (r + 1),
            PowerSeries.C ((-1 : ℚ) ^ i * (Nat.choose r i : ℚ)) * expQ ((n : ℚ) - i) := by
      have hadd : g ^ r = ((-expQ (-1)) + (1 : PowerSeries ℚ)) ^ r := by
        rw [g, sub_eq_add_neg, add_comm]
      rw [hadd, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hneg : (-expQ (-1)) ^ i = PowerSeries.C ((-1 : ℚ) ^ i) * expQ (-(i : ℚ)) := by
        rw [neg_eq_neg_one_mul, mul_pow, expQ_neg_nat]
        congr 1
        rw [show (-1 : PowerSeries ℚ) = PowerSeries.C (-1 : ℚ) by simp, ← map_pow]
      have hch : ((r.choose i : ℕ) : PowerSeries ℚ) = PowerSeries.C (r.choose i : ℚ) := by
        simp
      have hexp : expQ (n : ℚ) * expQ (-(i : ℚ)) = expQ ((n : ℚ) - i) := by
        rw [← expQ_add]; congr 1; ring
      rw [one_pow, mul_one, hneg, hch]
      calc
        expQ (n : ℚ) *
            (PowerSeries.C ((-1 : ℚ) ^ i) * expQ (-(i : ℚ)) * PowerSeries.C (r.choose i : ℚ)) =
            PowerSeries.C ((-1 : ℚ) ^ i * (r.choose i : ℚ)) * (expQ (n : ℚ) * expQ (-(i : ℚ))) := by
          rw [PowerSeries.C.map_mul]; ring
        _ = PowerSeries.C ((-1 : ℚ) ^ i * (r.choose i : ℚ)) * expQ ((n : ℚ) - i) := by
          rw [hexp]
    rw [hgpow, map_sum, Finset.mul_sum]
    have hsum_coeff :
        ∑ i ∈ Finset.range (r + 1),
            ((n - 1).factorial : ℚ) *
              PowerSeries.coeff (n - 1)
                (PowerSeries.C ((-1 : ℚ) ^ i * (Nat.choose r i : ℚ)) * expQ ((n : ℚ) - i)) =
          ∑ i ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ i * (Nat.choose r i : ℚ) * ((n : ℚ) - i) ^ (n - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerSeries.coeff_C_mul, coeff_expQ]
      have hfn : ((n - 1).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n - 1)).ne'
      field_simp [hfn]
    rw [hsum_coeff]
    have hTf := T_formula n (r + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hTf
    have hTfQ :
        (r.factorial : ℚ) * (T n (r + 1) : ℚ) =
          ∑ i ∈ Finset.range (r + 1),
            (-1 : ℚ) ^ i * (Nat.choose r i : ℚ) * ((n : ℚ) - i) ^ (n - 1) := by
      exact_mod_cast hTf
    exact hTfQ.symm
  have hQeq :
      (if n = k then (1 : ℚ) else 0) =
        ∑ m ∈ Finset.Icc k n, (T n m : ℚ) * (M m k : ℚ) := by
    have he1 := expQ_mul_G_subst_g n k hk hkn
    rw [hsubst, mul_add, map_add, mul_add, htail, mul_zero, add_zero, Finset.mul_sum, map_sum,
      Finset.mul_sum] at he1
    have hsum1 :
        ∑ r ∈ Finset.range n,
            ((n - 1).factorial : ℚ) *
              PowerSeries.coeff (n - 1) (expQ (n : ℚ) * (PowerSeries.C (PowerSeries.coeff r (G k)) * g ^ r)) =
          ∑ r ∈ Finset.range n, (T n (r + 1) : ℚ) * (M (r + 1) k : ℚ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_range.mp hr
      rw [show expQ (n : ℚ) * (PowerSeries.C (PowerSeries.coeff r (G k)) * g ^ r) =
          PowerSeries.C (PowerSeries.coeff r (G k)) * (expQ (n : ℚ) * g ^ r) by ring,
        PowerSeries.coeff_C_mul]
      calc
        ((n - 1).factorial : ℚ) * (PowerSeries.coeff r (G k) * PowerSeries.coeff (n - 1) (expQ (n : ℚ) * g ^ r)) =
            PowerSeries.coeff r (G k) * (((n - 1).factorial : ℚ) * PowerSeries.coeff (n - 1) (expQ (n : ℚ) * g ^ r)) := by
          ring
        _ = PowerSeries.coeff r (G k) * ((r.factorial : ℚ) * (T n (r + 1) : ℚ)) := by
          rw [hterm_g r hr']
        _ = (T n (r + 1) : ℚ) * ((r.factorial : ℚ) * PowerSeries.coeff r (G k)) := by ring
        _ = (T n (r + 1) : ℚ) * (M (r + 1) k : ℚ) := by rw [coeff_G r k]
    rw [hsum1] at he1
    have hshift :
        ∑ r ∈ Finset.range n, (T n (r + 1) : ℚ) * (M (r + 1) k : ℚ) =
          ∑ m ∈ Finset.Icc 1 n, (T n m : ℚ) * (M m k : ℚ) := by
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Icc]
        omega
      · intro r1 _ r2 _ h
        omega
      · intro m hm
        rw [Finset.mem_Icc] at hm
        refine ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _
        rfl
    have hsplit : Finset.Icc 1 n = Finset.Ico 1 k ∪ Finset.Icc k n := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico 1 k) (Finset.Icc k n) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_Ico] at hm1
      simp only [Finset.mem_Icc] at hm2
      omega
    have hzero : ∑ m ∈ Finset.Ico 1 k, (T n m : ℚ) * (M m k : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm' := Finset.mem_Ico.mp hm
      rw [M_eq_zero_of_lt hm'.2, Int.cast_zero, mul_zero]
    rw [hshift, hsplit, Finset.sum_union hdisj, hzero, zero_add] at he1
    exact he1.symm
  have hZ : (if n = k then (1 : ℤ) else 0) = ∑ m ∈ Finset.Icc k n, T n m * M m k := by
    exact_mod_cast hQeq
  exact hZ.symm

theorem T_inv_eq_M (n : ℕ) : ∀ k : ℕ, 1 ≤ k → k ≤ n → T_inv n k = M n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k hk hkn
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · have hsum := sum_T_mul_M k k hk (le_refl k)
      rw [Finset.Icc_self, Finset.sum_singleton, T_diag, one_mul, if_pos rfl] at hsum
      have hTinv : T_inv k k = 1 := by
        rw [T_inv]
        simp
      linarith
    · have hsum := sum_T_mul_M n k hk hkn
      have hIcc : Finset.Icc k n = insert n (Finset.Ico k n) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hn_mem : n ∉ Finset.Ico k n := by simp
      rw [hIcc, Finset.sum_insert hn_mem, T_diag, one_mul, if_neg (by omega)] at hsum
      have hM : M n k = - ∑ j ∈ Finset.Ico k n, T n j * M j k := by linarith
      have hTinv : T_inv n k = - ∑ j ∈ Finset.Ico k n, T n j * T_inv j k := by
        have h1 : ¬ n < k := by omega
        have h2 : n ≠ k := by omega
        rw [T_inv]
        simp only [h1, ↓reduceIte, h2]
        congr 1
        rw [Fin.sum_univ_eq_sum_range (fun j => if k ≤ j then T n j * T_inv j k else 0)]
        have hsplit : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
          ext j
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_range] at hj1
          simp only [Finset.mem_Ico] at hj2
          omega
        rw [hsplit, Finset.sum_union hdisj]
        have hz : ∑ j ∈ Finset.range k, (if k ≤ j then T n j * T_inv j k else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          rw [if_neg (by omega)]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Ico.mp hj
        rw [if_pos hj'.1]
      rw [hTinv, hM]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Ico.mp hj
      rw [ih j hj'.2 k hk hj'.1]

theorem main_proof :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      T_inv n k = A354795 n k - ((n : ℤ) - 1) * A354795 (n - 1) k := by
  intro n k hk hkn
  rw [T_inv_eq_M n k hk hkn, M, if_neg (by omega)]

end OMA.A360753Proof

open OMA.S_oeis_a360753 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360753.main :=
  OMA.A360753Proof.main_proof
