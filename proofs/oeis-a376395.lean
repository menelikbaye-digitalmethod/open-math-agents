import OMAStatements.S_oeis_a376395
import Mathlib

/-!
Proof of both conjectures of A376395.

Write O(n,k) = P_2(n, n+2k+1) for the case f(d) = d mod 2. The defining recurrence gives
O(0,k) = 1, O(n+1,0) = O(n,0) + O(n,1) and O(n+1,k+1) = O(n+1,k) + O(n,k+1) + O(n,k+2),
which is the royal-path recurrence for royalRow (n+k) n. Hence P_2(n+1,n+1) = O(n,0) is the
Schroeder number.

For f(d) = [(d mod 3) > 0] let B(t,n,k) = sum_i C(t,i) O(n,k+i) (iterated forward sums).
From the O recurrence, B(t,n+1,k+1) = B(t,n+1,k) + B(t+1,n,k+1). Then by induction on n and
t, with P_3 the mod-3 array:
  2^t P_3(n, n+3t+1) = B(t,n,t), 2^t P_3(n, n+3t+3) = B(t,n,t+1),
  2^(t+1) P_3(n, n+3t+2) = B(t+1,n,t).
At t = 0 this gives P_3(n+1,n+1) = P_3(n,n+1) = O(n,0), the same Schroeder number.
-/

namespace OMA.A376395Proof

open OMA.S_oeis_a376395

theorem P_zero (f : ℕ → ℕ) (m : ℕ) : P f 0 m = 1 := rfl

theorem P_diag (f : ℕ → ℕ) (n : ℕ) : P f (n + 1) (n + 1) = P f n (n + 1) := by
  show nextRow f n (P f n) (n + 1) = _
  simp [nextRow]

theorem P_off2 (f : ℕ → ℕ) (n j i : ℕ) (hj : n + 1 ≤ j) (hi : i = j + 1 + f (j - n)) :
    P f (n + 1) (j + 1) = P f (n + 1) j + P f n i := by
  subst hi
  show nextRow f n (P f n) (j + 1) = nextRow f n (P f n) j + _
  rw [nextRow, if_neg (by omega)]

theorem royal_zero (i : ℕ) : royalRow i 0 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => show royalNext i (royalRow i) 0 = 1; simp [royalNext, ih]

theorem royal_above (i j : ℕ) (h : i < j) : royalRow i j = 0 := by
  cases i with
  | zero => show (if j = 0 then 1 else 0) = 0; simp; omega
  | succ i =>
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    show royalNext i (royalRow i) (j + 1) = 0
    simp [royalNext]; omega

theorem royal_step (i j : ℕ) (h : j ≤ i) :
    royalRow (i + 1) (j + 1) = royalRow i (j + 1) + royalRow (i + 1) j + royalRow i j := by
  show royalNext i (royalRow i) (j + 1) = _
  rw [royalNext, if_pos (by omega)]
  rfl

/-- The array O of the module comment, defined by its recurrence. -/
def O : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, 0 => O n 0 + O n 1
  | n + 1, k + 1 => O (n + 1) k + O n (k + 1) + O n (k + 2)

theorem O_zero (k : ℕ) : O 0 k = 1 := by rw [O]
theorem O_sz (n : ℕ) : O (n + 1) 0 = O n 0 + O n 1 := by rw [O]
theorem O_ss (n k : ℕ) : O (n + 1) (k + 1) = O (n + 1) k + O n (k + 1) + O n (k + 2) := by
  rw [O]

theorem O_royal (n k : ℕ) : O n k = royalRow (n + k) n := by
  induction n generalizing k with
  | zero => rw [O_zero, Nat.zero_add, royal_zero]
  | succ n ih =>
    induction k with
    | zero =>
      rw [O_sz, ih, ih, show n + 1 + 0 = n + 1 by omega, royal_step n n le_rfl,
        royal_above n (n + 1) (by omega), Nat.add_zero]
      omega
    | succ k ihk =>
      rw [O_ss, ihk, ih, ih, show n + 1 + (k + 1) = (n + k + 1) + 1 by omega,
        royal_step (n + k + 1) n (by omega)]
      rw [show n + 1 + k = n + k + 1 by omega, show n + (k + 1) = n + k + 1 by omega,
        show n + (k + 2) = n + k + 1 + 1 by omega]
      omega

def f2 : ℕ → ℕ := fun d => d % 2
def f3 : ℕ → ℕ := fun d => if 0 < d % 3 then 1 else 0

theorem P2_O (n k : ℕ) : P f2 n (n + 2 * k + 1) = O n k := by
  induction n generalizing k with
  | zero => rw [O_zero]; rfl
  | succ n ih =>
    induction k with
    | zero =>
      rw [O_sz, ← ih 0, ← ih 1]
      have h := P_off2 f2 n (n + 1) (n + 2 * 1 + 1) le_rfl (by simp only [f2]; omega)
      rw [P_diag] at h
      rw [show n + 1 + 2 * 0 + 1 = n + 1 + 1 by omega, h, show n + 2 * 0 + 1 = n + 1 by omega]
    | succ k ihk =>
      rw [O_ss, ← ihk, ← ih, ← ih]
      have h1 := P_off2 f2 n (n + 1 + 2 * k + 2) (n + 2 * (k + 2) + 1) (by omega)
        (by simp only [f2]; omega)
      have h2 := P_off2 f2 n (n + 1 + 2 * k + 1) (n + 2 * (k + 1) + 1) (by omega)
        (by simp only [f2]; omega)
      rw [show n + 1 + 2 * (k + 1) + 1 = n + 1 + 2 * k + 2 + 1 by omega, h1,
        show n + 1 + 2 * k + 2 = n + 1 + 2 * k + 1 + 1 by omega, h2]

/-- Iterated forward sums of O. -/
def B : ℕ → ℕ → ℕ → ℕ
  | 0, n, k => O n k
  | t + 1, n, k => B t n k + B t n (k + 1)

theorem B_succ (t n k : ℕ) : B (t + 1) n k = B t n k + B t n (k + 1) := rfl

theorem B_zero_row (t k : ℕ) : B t 0 k = 2 ^ t := by
  induction t generalizing k with
  | zero => rw [pow_zero]; exact O_zero k
  | succ t ih => rw [B_succ, ih, ih, pow_succ]; ring

theorem B_step (t n k : ℕ) : B t (n + 1) (k + 1) = B t (n + 1) k + B (t + 1) n (k + 1) := by
  induction t generalizing k with
  | zero =>
    show O (n + 1) (k + 1) = O (n + 1) k + (O n (k + 1) + O n (k + 2))
    rw [O_ss]; omega
  | succ t ih =>
    show B t (n + 1) (k + 1) + B t (n + 1) (k + 1 + 1) =
      (B t (n + 1) k + B t (n + 1) (k + 1)) + (B (t + 1) n (k + 1) + B (t + 1) n (k + 1 + 1))
    have h1 := ih k
    have h2 := ih (k + 1)
    omega

theorem P3_B (n : ℕ) : ∀ t : ℕ,
    P f3 n (n + 3 * t + 1) * 2 ^ t = B t n t ∧
    P f3 n (n + 3 * t + 3) * 2 ^ t = B t n (t + 1) ∧
    P f3 n (n + 3 * t + 2) * 2 ^ (t + 1) = B (t + 1) n t := by
  induction n with
  | zero => intro t; simp [P_zero, B_zero_row, pow_succ]
  | succ n ih =>
    -- the 3t+2 and 3t+3 cases follow from the 3t+1 case at the same t
    have rest : ∀ t, P f3 (n + 1) (n + 1 + 3 * t + 1) * 2 ^ t = B t (n + 1) t →
        P f3 (n + 1) (n + 1 + 3 * t + 3) * 2 ^ t = B t (n + 1) (t + 1) ∧
        P f3 (n + 1) (n + 1 + 3 * t + 2) * 2 ^ (t + 1) = B (t + 1) (n + 1) t := by
      intro t c1
      have h3 := P_off2 f3 n (n + 1 + 3 * t + 1) (n + 3 * (t + 1) + 1) (by omega)
        (by simp only [f3]; split_ifs <;> omega)
      have q3 := (ih (t + 1)).1
      have bs := B_step t n t
      have c3 : P f3 (n + 1) (n + 1 + 3 * t + 2) * 2 ^ (t + 1) = B (t + 1) (n + 1) t := by
        rw [show n + 1 + 3 * t + 2 = n + 1 + 3 * t + 1 + 1 by omega, h3, add_mul, q3, pow_succ,
          ← mul_assoc, c1, B_succ t (n + 1) t]
        omega
      have h2 := P_off2 f3 n (n + 1 + 3 * t + 2) (n + 3 * (t + 1) + 1) (by omega)
        (by simp only [f3]; split_ifs <;> omega)
      refine ⟨?_, c3⟩
      have key : P f3 (n + 1) (n + 1 + 3 * t + 3) * 2 ^ t * 2 = B t (n + 1) (t + 1) * 2 := by
        rw [mul_assoc, ← pow_succ, show n + 1 + 3 * t + 3 = n + 1 + 3 * t + 2 + 1 by omega, h2,
          add_mul, c3, q3, B_succ t (n + 1) t]
        omega
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) key
    intro t
    induction t with
    | zero =>
      have a0 := (ih 0).1
      have a1 := (ih 0).2.1
      simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one, B] at a0 a1
      have h := P_off2 f3 n (n + 1) (n + 3) le_rfl (by simp only [f3]; split_ifs <;> omega)
      rw [P_diag] at h
      have c1 : P f3 (n + 1) (n + 1 + 3 * 0 + 1) * 2 ^ 0 = B 0 (n + 1) 0 := by
        rw [show B 0 (n + 1) 0 = O (n + 1) 0 from rfl, O_sz,
          show n + 1 + 3 * 0 + 1 = n + 1 + 1 by omega, pow_zero, Nat.mul_one, h, a0, a1]
      exact ⟨c1, rest 0 c1⟩
    | succ s ihs =>
      have h := P_off2 f3 n (n + 1 + 3 * s + 3) (n + 3 * (s + 1) + 3) (by omega)
        (by simp only [f3]; split_ifs <;> omega)
      have q := (ih (s + 1)).2.1
      have bs := B_step s n (s + 1)
      have c1 : P f3 (n + 1) (n + 1 + 3 * (s + 1) + 1) * 2 ^ (s + 1) =
          B (s + 1) (n + 1) (s + 1) := by
        rw [show n + 1 + 3 * (s + 1) + 1 = n + 1 + 3 * s + 3 + 1 by omega, h, add_mul, q,
          pow_succ, ← mul_assoc, ihs.2.1, B_succ s (n + 1) (s + 1)]
        omega
      exact ⟨c1, rest (s + 1) c1⟩

end OMA.A376395Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a376395.main := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · show OMA.S_oeis_a376395.P OMA.A376395Proof.f2 (n + 1) (n + 1) = OMA.S_oeis_a376395.royalRow n n
    rw [OMA.A376395Proof.P_diag]
    have := OMA.A376395Proof.P2_O n 0
    simp only [Nat.mul_zero, Nat.add_zero] at this
    rw [this, OMA.A376395Proof.O_royal, Nat.add_zero]
  · show OMA.S_oeis_a376395.P OMA.A376395Proof.f3 (n + 1) (n + 1) = OMA.S_oeis_a376395.royalRow n n
    rw [OMA.A376395Proof.P_diag]
    have := (OMA.A376395Proof.P3_B n 0).1
    simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.mul_one, OMA.A376395Proof.B] at this
    rw [this, OMA.A376395Proof.O_royal, Nat.add_zero]
