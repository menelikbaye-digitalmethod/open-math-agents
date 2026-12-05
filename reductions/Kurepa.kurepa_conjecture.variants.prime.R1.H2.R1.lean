import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1
import Mathlib.NumberTheory.Wilson

/-!
# Paired factorial sums in Kurepa’s conjecture

Wilson reflection separates the two residue classes of odd primes.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R1

open Finset Kurepa

/-- Reflecting the upper factors in Wilson's product changes the sign at each step. -/
private theorem factorial_reflection (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) :
    (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) = -(-1 : ZMod p) ^ k := by
  induction k with
  | zero => simp [ZMod.wilsons_lemma]
  | succ k ih =>
    have step : p - 1 - k = (p - 1 - (k + 1)) + 1 := by omega
    have indices : p - 1 - k + (k + 1) = p := by omega
    have casts : ((p - 1 - k : ℕ) : ZMod p) + ((k + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, indices, ZMod.natCast_self]
    have reflect_cast : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) :=
      eq_neg_of_add_eq_zero_left casts
    have prev : (k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p) = -(-1 : ZMod p) ^ k :=
      ih (by omega)
    have piece : ((p - 1 - k).factorial : ZMod p) =
        ((p - 1 - k : ℕ) : ZMod p) * ((p - 1 - (k + 1)).factorial : ZMod p) := by
      rw [step, Nat.factorial_succ, Nat.cast_mul]
    rw [piece, reflect_cast] at prev
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    linear_combination -prev

private theorem factorial_nonzero {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  intro h
  exact (Nat.not_le_of_lt hk) ((Fact.out (p := p.Prime)).dvd_factorial.mp
    ((CharP.cast_eq_zero_iff (ZMod p) p _).mp h))

private theorem half_sum (p m : ℕ) [Fact p.Prime] (shape : p = 2 * m + 1) :
    (left_factorial p : ZMod p) =
      (∑ k ∈ range m, ((k.factorial : ZMod p) + ((p - 1 - k).factorial : ZMod p))) +
        (m.factorial : ZMod p) := by
  classical
  let f : ℕ → ZMod p := fun i => i.factorial
  have split : (∑ i ∈ range p, f i) = (∑ i ∈ range m, f i) + f m +
      ∑ i ∈ range m, f (m + 1 + i) := by
    calc
      (∑ i ∈ range p, f i) = ∑ i ∈ range ((m + 1) + m), f i :=
        congrArg (fun n : ℕ => ∑ i ∈ range n, f i) (by omega)
      _ = _ := by rw [sum_range_add, sum_range_succ]
  have tail : (∑ i ∈ range m, f (m + 1 + i)) = ∑ i ∈ range m, f (p - 1 - i) := by
    calc
      (∑ i ∈ range m, f (m + 1 + i)) = ∑ i ∈ range m, f (m + 1 + (m - 1 - i)) :=
        (sum_range_reflect (fun i => f (m + 1 + i)) m).symm
      _ = ∑ i ∈ range m, f (p - 1 - i) := by
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [show m + 1 + (m - 1 - i) = p - 1 - i by omega]
  simp only [left_factorial, Nat.cast_sum]
  change (∑ i ∈ range p, f i) = (∑ i ∈ range m, (f i + f (p - 1 - i))) + f m
  rw [split, tail, sum_add_distrib]
  abel

/-- Multiply a reflected pair by the midpoint factorial without dividing in `ZMod p`. -/
private theorem scaled_pair (p m k : ℕ) [Fact p.Prime] (hm : m < p) (hk : k < m) :
    ((k.factorial : ZMod p) + ((p - 1 - k).factorial : ZMod p)) * (m.factorial : ZMod p) =
      (k.factorial : ZMod p) * (m.factorial : ZMod p) -
        (-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p) := by
  have factor : (m.factorial : ZMod p) =
      (k.factorial : ZMod p) * ((k + 1).ascFactorial (m - k) : ZMod p) := by
    have product := Nat.factorial_mul_ascFactorial k (m - k)
    rw [Nat.add_sub_of_le hk.le] at product
    simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod p)) product.symm
  have reflected : ((p - 1 - k).factorial : ZMod p) * (m.factorial : ZMod p) =
      -((-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p)) := by
    rw [factor]
    calc
      _ = ((k.factorial : ZMod p) * ((p - 1 - k).factorial : ZMod p)) *
          ((k + 1).ascFactorial (m - k) : ZMod p) := by ring
      _ = _ := by rw [factorial_reflection p k (hk.trans hm), neg_mul]
  rw [add_mul, reflected, sub_eq_add_neg]

/-- The inverse-free paired sum takes a fixed value exactly at a counterexample. -/
private theorem normalized_obstruction (p m : ℕ) [Fact p.Prime] (shape : p = 2 * m + 1) :
    left_factorial p % p = 0 ↔
      (∑ k ∈ range m, ((k.factorial : ZMod p) * (m.factorial : ZMod p) -
        (-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p))) = (-1 : ZMod p) ^ m := by
  let S := ∑ k ∈ range m, ((k.factorial : ZMod p) * (m.factorial : ZMod p) -
    (-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p))
  let F : ZMod p := m.factorial
  have hm : m < p := by omega
  have hsquare : F * F = -(-1 : ZMod p) ^ m := by
    have h := factorial_reflection p m hm
    rwa [show p - 1 - m = m by omega] at h
  have hf : F ≠ 0 := factorial_nonzero hm
  have cast_zero : left_factorial p % p = 0 ↔ (left_factorial p : ZMod p) = 0 :=
    Nat.dvd_iff_mod_eq_zero.symm.trans (CharP.cast_eq_zero_iff (ZMod p) p _).symm
  have scaled : (left_factorial p : ZMod p) * F = S - (-1 : ZMod p) ^ m := by
    rw [half_sum p m shape, add_mul, sum_mul, hsquare, sub_eq_add_neg]
    congr 1
    exact sum_congr rfl (fun k hk => scaled_pair p m k hm (mem_range.mp hk))
  rw [cast_zero]
  change (left_factorial p : ZMod p) = 0 ↔ S = (-1 : ZMod p) ^ m
  constructor
  · intro h
    exact sub_eq_zero.mp (by rw [← scaled, h, zero_mul])
  · intro h
    apply (mul_eq_zero.mp ?_).resolve_right hf
    rw [scaled, h, sub_self]

/-- Primes 1 modulo 4 have a positive unit as the forbidden value. -/
def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 50000 < p → p % 4 = 1 →
  let m := (p - 1) / 2
  (∑ k ∈ range m, ((k.factorial : ZMod p) * (m.factorial : ZMod p) -
    (-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p))) ≠ 1

/-- Primes 3 modulo 4 have a negative unit as the forbidden value. -/
def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 50000 < p → p % 4 = 3 →
  let m := (p - 1) / 2
  (∑ k ∈ range m, ((k.factorial : ZMod p) * (m.factorial : ZMod p) -
    (-1 : ZMod p) ^ k * ((k + 1).ascFactorial (m - k) : ZMod p))) ≠ -1

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1.H2 := by
  intro one three p large prime bad
  let _ : Fact p.Prime := ⟨prime⟩
  let m := (p - 1) / 2
  have parity : p % 2 = 1 := prime.eq_two_or_odd.resolve_left (by omega)
  have shape : p = 2 * m + 1 := by dsimp [m]; omega
  have obstacle := (normalized_obstruction p m shape).mp bad
  have residues : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases residues with residue | residue
  · have even_m : Even m := Nat.even_iff.mpr (by dsimp [m]; omega)
    rw [even_m.neg_one_pow] at obstacle
    exact one p large residue obstacle
  · have odd_m : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
    rw [odd_m.neg_one_pow] at obstacle
    exact three p large residue obstacle

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R1
