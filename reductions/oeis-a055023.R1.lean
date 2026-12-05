import OMAStatements.S_oeis_a055023

/-!
# Reduction of A055023 (`n / A055032(n) = n` exactly for `n = 1` and the primes)

Write `G(n) = 1 + ∑_{m=1}^{n-1} m^(n-1)`. Then `A055032(n) = n / gcd(G(n), n)`, so
`A055023(n) = n` holds exactly when `n ∣ G(n)`: this is Giuga's condition. For a prime `p`
every term `m^(p-1)` is `1` modulo `p` (Fermat), so `G(p) ≡ 1 + (p - 1) ≡ 0`; and `G(1) = 1`.
The converse, Giuga's conjecture, is split by whether `n` is squarefree.
-/

namespace OMA.R_oeis_a055023_R1

open OMA.S_oeis_a055023 Finset

/-- No non-squarefree `n > 1` satisfies Giuga's condition. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ Squarefree n →
    ¬ n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1

/-- A squarefree `n > 1` satisfying Giuga's condition is prime. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → Squarefree n →
    n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 → n.Prime

theorem den_eq (x y : ℕ) (hy : 0 < y) : ((x : ℚ) / (y : ℚ)).den = y / Nat.gcd x y := by
  have hg : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_right x hy
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hyq : 0 < y / Nat.gcd x y := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hq : (x : ℚ) / (y : ℚ) =
      (((x / Nat.gcd x y : ℕ) : ℤ) : ℚ) / (((y / Nat.gcd x y : ℕ) : ℤ) : ℚ) := by
    have hg' : ((Nat.gcd x y : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left x y) hg',
      Nat.cast_div (Nat.gcd_dvd_right x y) hg', div_div_div_cancel_right₀ hg']
  rw [hq]
  have := Rat.den_div_eq_of_coprime (a := ((x / Nat.gcd x y : ℕ) : ℤ))
    (b := ((y / Nat.gcd x y : ℕ) : ℤ)) (by exact_mod_cast hyq)
    (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  exact_mod_cast this

theorem fermat (p : ℕ) (hp : p.Prime) :
    p ∣ (∑ m ∈ Finset.Icc 1 (p - 1), m ^ (p - 1)) + 1 := by
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h1 : ∀ m ∈ Icc 1 (p - 1), ((m : ZMod p)) ^ (p - 1) = 1 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  rw [sum_congr rfl h1, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have e : ((p - 1 + 1 - 1 : ℕ) : ZMod p) + 1 = ((p - 1 + 1 - 1 + 1 : ℕ) : ZMod p) := by
    push_cast; ring
  rw [e, show p - 1 + 1 - 1 + 1 = p by have := hp.one_le; omega, ZMod.natCast_self]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a055023.main := by
  intro h1 h2 n hn
  set G := (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 with hG
  have hcast : (∑ m ∈ Finset.Icc 1 (n - 1), (m : ℚ) ^ (n - 1)) + 1 = ((G : ℕ) : ℚ) := by
    rw [hG]; push_cast; rfl
  have hden : A055032 n = n / Nat.gcd G n := by
    unfold A055032; rw [hcast, den_eq _ _ (by omega)]
  have hg : 0 < Nat.gcd G n := Nat.gcd_pos_of_pos_right _ (by omega)
  have key : A055023 n = n ↔ n ∣ G := by
    unfold A055023; rw [hden]
    constructor
    · intro h
      have h1' : n / Nat.gcd G n = 1 := by
        by_contra hne
        have hpos : 0 < n / Nat.gcd G n := Nat.div_pos (Nat.gcd_le_right _ (by omega)) hg
        have : n / (n / Nat.gcd G n) < n := Nat.div_lt_self (by omega) (by omega)
        omega
      have hgn : Nat.gcd G n = n := by
        have := Nat.div_mul_cancel (Nat.gcd_dvd_right G n)
        rw [h1', one_mul] at this; exact this
      rw [← hgn]; exact Nat.gcd_dvd_left _ _
    · intro h
      rw [Nat.gcd_eq_right h, Nat.div_self (by omega), Nat.div_one]
  rw [key]
  constructor
  · intro hd
    by_cases h1n : n = 1
    · exact Or.inl h1n
    right
    by_cases hsq : Squarefree n
    · exact h2 n (by omega) hsq hd
    · exact absurd hd (h1 n (by omega) hsq)
  · rintro (rfl | hp)
    · exact one_dvd _
    · exact fermat n hp

end OMA.R_oeis_a055023_R1
