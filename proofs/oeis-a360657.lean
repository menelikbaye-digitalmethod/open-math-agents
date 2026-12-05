import OMAStatements.S_oeis_a360657
import Mathlib

namespace OMA.A360657Proof

open OMA.S_oeis_a360657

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
    have hc : c ≠ 0 := by omega
    simp [B, hc]
  | succ r =>
    simp [B, h]

theorem B_diag (r : ℕ) : B r r = 1 := by
  cases r with
  | zero => simp [B]
  | succ r =>
    simp [B]

theorem A_mul_B (r c : ℕ) (h : c ≤ r) :
    ∑ j ∈ Finset.range (r + 1), A r j * B j c = if r = c then 1 else 0 := by
  cases r with
  | zero =>
    have hc : c = 0 := by omega
    subst hc
    simp [A, B]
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
        simp [B, hlt, heq]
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

theorem main_proof :
    ∀ m k : ℕ, 1 ≤ k → k ≤ m →
      ((k - 1).factorial : ℤ) * T m k =
        ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i * (Nat.choose (k - 1) i : ℤ) * ((m : ℤ) - i) ^ (m - 1) := by
  intro m k hk hkm
  rcases Nat.eq_or_lt_of_le (by omega : 1 ≤ m) with rfl | hm2
  · have hk1 : k = 1 := by omega
    subst hk1
    simp [T, B, A]
  · rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · simp only [T, Nat.sub_self, Nat.zero_add, add_zero, Finset.range_one, Finset.sum_singleton,
        B_diag, A_diag, mul_one]
      exact (forward_diff_pow k hk).symm
    · have hm_nz : ((m - 2).factorial : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (m - 2)).ne'
      apply Int.eq_of_mul_eq_mul_left hm_nz
      have h1 :
          ((m - 2).factorial : ℤ) * (((k - 1).factorial : ℤ) * T m k) =
            ((k - 1).factorial : ℤ) *
              ∑ i ∈ Finset.range (m - k + 1),
                B (m - k) i * (((m - 2).factorial : ℤ) * A (m - 1 + i) (m - 1)) := by
        rw [T]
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

end OMA.A360657Proof

open OMA.S_oeis_a360657 in
theorem OMA.solution : type_of% @OMA.S_oeis_a360657.main :=
  OMA.A360657Proof.main_proof
