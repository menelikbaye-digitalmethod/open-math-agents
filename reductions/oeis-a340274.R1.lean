import OMAStatements.S_oeis_a340274
import Mathlib

/-!
Reduction oeis-a340274.R1: every n > 2 is x + y + z with x, y, z positive and
3 x^2 y^2 + 5 y^2 z^2 + 8 z^2 x^2 a square.

Proved here: the form is homogeneous of degree 4, so a solution with sum d scales to a solution
with sum d * t. The triples (1,1,1), (2,1,1), (2,2,1) give sums 3, 4, 5 (values 4^2, 7^2, 10^2).
Every n > 2 is divisible by 4 or by an odd prime, so the claim is reduced to primes p > 5.

Left over: the claim for primes p > 5 with p = 1 mod 4 (H1) and for primes p = 3 mod 4,
p > 3 (H2).
-/

namespace OMA.R_oeis_a340274_R1

/-- The claim for primes `p ≡ 1 (mod 4)`, `p > 5`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → 5 < p →
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧
    IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

/-- The claim for primes `p ≡ 3 (mod 4)`, `p > 3`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → 3 < p →
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = p ∧
    IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)

lemma lift (d n : ℕ) (hn : 0 < n) (hd : d ∣ n)
    (h : ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = d ∧
      IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2)) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      IsSquare (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by
  obtain ⟨x, y, z, hx, hy, hz, hsum, s, hs⟩ := h
  obtain ⟨t, rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  refine ⟨t * x, t * y, t * z, Nat.mul_pos ht hx, Nat.mul_pos ht hy, Nat.mul_pos ht hz,
    by rw [← hsum]; ring, t ^ 2 * s, ?_⟩
  have e : 3 * (t * x) ^ 2 * (t * y) ^ 2 + 5 * (t * y) ^ 2 * (t * z) ^ 2
      + 8 * (t * z) ^ 2 * (t * x) ^ 2
      = t ^ 4 * (3 * x ^ 2 * y ^ 2 + 5 * y ^ 2 * z ^ 2 + 8 * z ^ 2 * x ^ 2) := by ring
  rw [e, hs]
  ring

lemma oddPrime (n : ℕ) (hn : 2 < n) (h4 : ¬ 4 ∣ n) : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm1 : m ≠ 1 := by omega
    refine ⟨m.minFac, Nat.minFac_prime hm1, ?_, Dvd.dvd.mul_left (Nat.minFac_dvd m) 2⟩
    intro h
    have hd : 2 ∣ m := by
      have := Nat.minFac_dvd m
      rw [h] at this
      exact this
    exact h4 (by omega)
  · have hn1 : n ≠ 1 := by omega
    refine ⟨n.minFac, Nat.minFac_prime hn1, ?_, Nat.minFac_dvd n⟩
    intro h
    apply h2
    have := Nat.minFac_dvd n
    rw [h] at this
    exact this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a340274.main := by
  intro h1 h2 n hn
  by_cases h4 : 4 ∣ n
  · exact lift 4 n (by omega) h4 ⟨2, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num,
      7, by norm_num⟩
  obtain ⟨p, hp, hp2, hpn⟩ := oddPrime n hn h4
  apply lift p n (by omega) hpn
  by_cases h3 : p = 3
  · subst h3
    exact ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, 4, by norm_num⟩
  by_cases h5 : p = 5
  · subst h5
    exact ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, 10, by norm_num⟩
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact h
  have hge := hp.two_le
  have h4' : p ≠ 4 := by
    intro h; omega
  by_cases hm : p % 4 = 1
  · exact h1 p hp hm (by omega)
  · exact h2 p hp (by omega) (by omega)

end OMA.R_oeis_a340274_R1
