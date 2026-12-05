import OMAStatements.S_oeis_a094856
import Mathlib

/-!
Proof. For f : ℕ → ℤ let S f n = ∑_{i+j=n} C(n,i) 4^j f(i), so a n = S q n. Pascal's rule gives
S f (n+1) = 4 S f n + S (f(·+1)) n (`h1`), absorption gives S (i f(i)) (m+1) = (m+1) S (f(·+1)) m
(`h3`), and q(i+1) = (4 i + 1) q(i). Together: a(m+2) = (4 m + 9) a(m+1) - 16 (m+1) a(m) (`r`).
Periodicity mod k: the triples (n, a n, a (n+1)) mod k take finitely many values, and by `r`
each triple determines the next one.
-/

open OMA.S_oeis_a094856 Finset

def S (f : ℕ → ℤ) (n : ℕ) : ℤ := ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℤ) * (4 ^ ij.2 * f ij.1)

theorem h1 (f n) : S f (n + 1) = 4 * S f n + S (fun i => f (i + 1)) n := by
  unfold S
  rw [sum_antidiagonal_choose_succ_mul (fun i j => (4 : ℤ) ^ j * f i), mul_sum]
  congr 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun ij h => by
      rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.1 h).symm]

theorem h3 (f : ℕ → ℤ) (m : ℕ) :
    S (fun i => i * f i) (m + 1) = (m + 1) * S (fun i => f (i + 1)) m := by
  unfold S
  rw [Nat.sum_antidiagonal_succ, mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  exact sum_congr rfl fun ij _ => by
    have := congrArg (Nat.cast (R := ℤ)) (Nat.add_one_mul_choose_eq m ij.1)
    push_cast at this ⊢
    linear_combination -(4 ^ ij.2 * f (ij.1 + 1)) * this

theorem r (m : ℕ) : a (m + 1 + 1) = (4 * m + 9) * a (m + 1) - 16 * (m + 1) * a m := by
  have h2 : S (fun i => q (i + 1)) (m + 1) = S q (m + 1) + 4 * S (fun i => i * q i) (m + 1) := by
    simp only [S, q, prod_range_succ, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  show S q _ = _ * S q _ - _ * S q _
  linear_combination h1 q (m + 1) + h2 + 4 * h3 q m - 4 * (m + 1) * h1 q m

theorem OMA.solution : type_of% @OMA.S_oeis_a094856.main := by
  refine ⟨fun n hn => ?_, fun k hk => ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl, r]
    push_cast
    ring
  · have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite
      fun n : ℕ => ((n, a n, a (n + 1)) : ZMod k × ZMod k × ZMod k)
    wlog hlt : x < y generalizing x y
    · exact this y x hxy.symm h.symm (by omega)
    have key (t : ℕ) : ((x + t : ℕ) : ZMod k) = (y + t : ℕ) ∧ (a (x + t) : ZMod k) = a (y + t) ∧
        (a (x + t + 1) : ZMod k) = a (y + t + 1) := by
      induction t with
      | zero => simpa using h
      | succ t ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        simp only [← add_assoc, r]
        push_cast at h1 ⊢
        exact ⟨by rw [h1], h3, by rw [h1, h2, h3]⟩
    refine ⟨x, y - x, by omega, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show x + t + (y - x) = y + t by omega]
    exact (ZMod.intCast_eq_intCast_iff ..).1 (key t).2.1.symm
