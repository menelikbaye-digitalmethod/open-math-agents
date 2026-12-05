import OMAStatements.S_oeis_a083339

/-!
# Reduction of A083339 (odd composites as `p + q + r` with `p` a prime factor)

Let `n = p c` be odd and composite with `p` prime. Then `p` and `c` are odd and `c ≥ 3`,
so `n - p = p (c - 1) = 2pd` (with `c = 2d + 1`) is even and at least `6`. Hence it suffices
that `n - p` is a sum of two primes: the binary Goldbach statement for even numbers `≥ 6`,
split by the residue modulo `4`.
-/

namespace OMA.R_oeis_a083339_R1

/-- Every `m ≥ 6` with `m ≡ 0 (mod 4)` is a sum of two primes. -/
def H1 : Prop := ∀ m : ℕ, 6 ≤ m → m % 4 = 0 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

/-- Every `m ≥ 6` with `m ≡ 2 (mod 4)` is a sum of two primes. -/
def H2 : Prop := ∀ m : ℕ, 6 ≤ m → m % 4 = 2 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083339.main := by
  intro h1 h2 n hodd hn hnp p hp hpn
  obtain ⟨c, rfl⟩ := hpn
  have hpo : Odd p := (Nat.odd_mul.mp hodd).1
  have hco : Odd c := (Nat.odd_mul.mp hodd).2
  have hc1 : c ≠ 1 := by rintro rfl; rw [mul_one] at hnp; exact hnp hp
  obtain ⟨d, rfl⟩ := hco
  have hd : 1 ≤ d := by omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨t, ht⟩ := hpo
    omega
  have hm : p * (2 * d + 1) - p = 2 * (p * d) := by
    rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]; ring
  have h6 : 6 ≤ 2 * (p * d) := by nlinarith
  have key : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 2 * (p * d) := by
    rcases (by omega : 2 * (p * d) % 4 = 0 ∨ 2 * (p * d) % 4 = 2) with h | h
    · exact h1 _ h6 h
    · exact h2 _ h6 h
  obtain ⟨q, r, hq, hr, hqr⟩ := key
  refine ⟨q, r, hq, hr, ?_⟩
  have : p ≤ p * (2 * d + 1) := Nat.le_mul_of_pos_right p (by omega)
  omega

end OMA.R_oeis_a083339_R1
