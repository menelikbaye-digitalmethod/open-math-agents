import OMAStatements.S_oeis_a186253

namespace OMA.R_oeis_a186253_R1

open OMA.S_oeis_a186253

/-- A positive value that divides the current index drops directly to zero.
This condition concerns only arrivals whose last decrement exceeds one. -/
def H1 : Prop := ∀ k : ℕ, 1 < v k → v k ∣ k + 1 → (k + 2).Prime

/-- After a proper gcd drop, the new sum of the index and value is either
prime or has a prime factor within the remaining countdown. -/
def H2 : Prop := ∀ k : ℕ,
  let d := Nat.gcd (v k) (k + 1)
  let w := v k - d
  let N := k + 2 + w
  1 < d → d < v k → ¬N.Prime → N.minFac ≤ w

theorem after_zero (k : ℕ) (h : v k = 0) : v (k + 1) = k + 1 := by
  rw [v, h, Nat.gcd_zero_left, Int.natAbs_natCast_sub_natCast_of_le (Nat.zero_le _),
    Nat.sub_zero]

theorem after_positive (k : ℕ) (h : 0 < v k) :
    v (k + 1) = v k - Nat.gcd (v k) (k + 1) :=
  Int.natAbs_natCast_sub_natCast_of_ge (Nat.gcd_le_left _ h)

theorem gcd_dvd_landing (k : ℕ) : Nat.gcd (v k) (k + 1) ∣ v (k + 1) := by
  by_cases h : v k = 0
  · rw [after_zero k h, h, Nat.gcd_zero_left]
  · rw [after_positive k (by omega)]
    exact Nat.dvd_sub (Nat.gcd_dvd_left ..) (dvd_refl _)

private theorem odd_sum (k : ℕ) : Odd ((k + 2) + 1 + v (k + 2)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let j := k + 2
    change Odd (j + 1 + v j) at ih
    change Odd ((j + 1) + 1 + v (j + 1))
    by_cases h : v j = 0
    · rw [after_zero j h]
      exact ⟨j + 1, by omega⟩
    · have pos : 0 < v j := by omega
      have oddG := ih.of_dvd_nat (dvd_add (Nat.gcd_dvd_right (v j) (j + 1))
        (Nat.gcd_dvd_left (v j) (j + 1)))
      have h₁ := Nat.odd_iff.mp ih
      have h₂ := Nat.odd_iff.mp oddG
      have h₃ := Nat.gcd_le_left (j + 1) pos
      rw [after_positive j pos, Nat.odd_iff]
      omega

/-- When the value lies below the least factor of the sum, every remaining
step subtracts one. The zero occurs at the index predicted by that sum. -/
theorem countdown (w k : ℕ) (state : v k = w)
    (small : w < (k + 1 + w).minFac) : v (k + w) = 0 := by
  induction w generalizing k with
  | zero => simpa using state
  | succ w ih =>
    have cop := Nat.coprime_of_lt_minFac (Nat.succ_ne_zero w) small
    have divides : Nat.gcd (v k) (k + 1) ∣ (k + 1 + (w + 1)).gcd (w + 1) := by
      rw [← state]
      exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
        (Nat.gcd_dvd_left ..)
    rw [cop.gcd_eq_one] at divides
    have unit : Nat.gcd (v k) (k + 1) = 1 := Nat.dvd_one.mp divides
    have next : v (k + 1) = w := by
      rw [after_positive k (by omega), unit, state]
      omega
    have eq : k + 1 + 1 + w = k + 1 + (w + 1) := by omega
    have ends := ih (k + 1) next (by rw [eq]; omega)
    rwa [show k + 1 + w = k + (w + 1) by omega] at ends

/-- A composite sum below whose least factor the value has fallen must
have been entered by a gcd drop of size greater than one. -/
private theorem find_drop (k N : ℕ) (hN : 2 ≤ N) (composite : ¬N.Prime)
    (sum : k + 1 + v k = N) (small : v k < N.minFac) :
    ∃ i < k, 0 < v i ∧ 1 < Nat.gcd (v i) (i + 1) ∧
      i + 2 + v (i + 1) = N ∧ v (i + 1) < N.minFac := by
  induction k with
  | zero =>
    have eq : N = 2 := by simpa [v] using sum.symm
    exact (composite (eq ▸ Nat.prime_two)).elim
  | succ k ih =>
    by_cases zero : v k = 0
    · rw [after_zero k zero] at sum small
      have sq := Nat.minFac_sq_le_self (by omega : 0 < N) composite
      have two := (Nat.minFac_prime (by omega : N ≠ 1)).two_le
      nlinarith
    · have pos : 0 < v k := by omega
      let g := Nat.gcd (v k) (k + 1)
      have step : v (k + 1) = v k - g := after_positive k pos
      by_cases unit : g = 1
      · have oldSum : k + 1 + v k = N := by omega
        have oldSmall : v k < N.minFac := by
          by_contra! no
          have eq : v k = N.minFac := by omega
          have divides : N.minFac ∣ v k := eq ▸ dvd_refl _
          have idx := Nat.dvd_sub (Nat.minFac_dvd N) divides
          rw [show N - v k = k + 1 by omega] at idx
          have common : N.minFac ∣ g := Nat.dvd_gcd divides idx
          rw [unit, Nat.dvd_one] at common
          have two := (Nat.minFac_prime (by omega : N ≠ 1)).two_le
          omega
        obtain ⟨i, hi, h⟩ := ih oldSum oldSmall
        exact ⟨i, by omega, h⟩
      · have gp : 0 < g := Nat.gcd_pos_of_pos_left _ pos
        exact ⟨k, Nat.lt_succ_self _, pos, (show 1 < g by omega), sum, small⟩

/-- Any composite zero index has an odd prime factor of its predecessor.
Unless the last drop exceeded one, that factor is smaller than the least
prime factor of the zero index. -/
theorem odd_factor_before_composite_zero (k : ℕ) (hz : v k = 0)
    (hc : ¬(k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ k ∧ (p < (k + 1).minFac ∨ 1 < v (k - 1)) := by
  have kpos : k ≠ 0 := by rintro rfl; simp [v] at hz
  have mf := Nat.minFac_pos (k + 1)
  obtain ⟨i, _, pos, big, sum, small⟩ := find_drop k (k + 1) (by omega) hc (by omega) (by omega)
  let d := Nat.gcd (v i) (i + 1)
  have bound : d ≤ v i := Nat.gcd_le_left _ pos
  have two : 2 ≤ i := by
    change 1 < d at big
    by_contra! lt
    have vi : 2 ≤ v i := by omega
    obtain h | h : i = 0 ∨ i = 1 := by omega
    · rw [h, show v 0 = 1 by decide] at vi
      omega
    · rw [h, show v 1 = 0 by decide] at vi
      omega
  have oddSum : Odd (i + 1 + v i) := by
    simpa [Nat.sub_add_cancel two] using odd_sum (i - 2)
  have oddD : Odd d := oddSum.of_dvd_nat (dvd_add (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..))
  have divides : d ∣ k := by
    rw [show k = (i + 1) + v (i + 1) by omega]
    exact dvd_add (Nat.gcd_dvd_right ..) (gcd_dvd_landing _)
  have prime := Nat.minFac_prime (n := d) (by change Nat.gcd (v i) (i + 1) ≠ 1; omega)
  have hd := Nat.minFac_dvd d
  refine ⟨d.minFac, prime, oddD.of_dvd_nat hd, hd.trans divides, ?_⟩
  by_cases stop : v (i + 1) = 0
  · right
    rw [show k - 1 = i by omega]
    change 1 < d at big
    omega
  · have lands : d ∣ v (i + 1) := gcd_dvd_landing i
    exact Or.inl (lt_of_le_of_lt (Nat.le_of_dvd (by omega) (hd.trans lands)) small)

/-- Every zero at a sequence index one above a power of two has a prime index. -/
theorem prime_at_power_of_two (e : ℕ) (hz : v (2 ^ e) = 0) : (2 ^ e + 1).Prime := by
  by_contra hc
  obtain ⟨p, prime, odd, dvd, _⟩ := odd_factor_before_composite_zero _ hz hc
  rcases (Nat.dvd_prime Nat.prime_two).mp (prime.dvd_of_dvd_pow dvd) with eq | eq
  · exact prime.ne_one eq
  · exact (by decide : ¬Odd (2 : ℕ)) (eq ▸ odd)

/-- A zero at a multiple of three greater than three must arrive directly
from a value greater than one. -/
theorem multiple_three_requires_large_drop (k : ℕ) (large : 3 < k + 1)
    (divides : 3 ∣ k + 1) (zero : v k = 0) : 1 < v (k - 1) := by
  have composite : ¬(k + 1).Prime := fun h =>
    (Nat.prime_def_lt'.mp h).2 3 (by decide) large divides
  obtain ⟨p, prime, odd, _, lt | jump⟩ := odd_factor_before_composite_zero k zero composite
  · have bound := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) divides
    have pos := prime.two_le
    have parity := Nat.odd_iff.mp odd
    omega
  · exact jump

/-- Each of the two conditions follows from primality at all zeros. -/
theorem necessary (atZero : ∀ k : ℕ, v k = 0 → (k + 1).Prime) : H1 ∧ H2 := by
  constructor
  · intro k pos divides
    apply atZero (k + 1)
    rw [after_positive k (by omega), Nat.gcd_eq_left divides, Nat.sub_self]
  · intro k
    let d := Nat.gcd (v k) (k + 1)
    let w := v k - d
    change 1 < d → d < v k → ¬(k + 2 + w).Prime → (k + 2 + w).minFac ≤ w
    intro big proper composite
    by_contra! small
    have state : v (k + 1) = w := after_positive k (by omega)
    have zero := countdown w (k + 1) state small
    have prime := atZero _ zero
    rw [show k + 1 + w + 1 = k + 2 + w by omega] at prime
    exact composite prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186253.main := by
  intro terminal proper k zero
  by_contra composite
  have nonzero : k ≠ 0 := by rintro rfl; simp [v] at zero
  have mf := Nat.minFac_pos (k + 1)
  obtain ⟨i, _, pos, big, sum, small⟩ :=
    find_drop k (k + 1) (by omega) composite (by omega) (by omega)
  let d := Nat.gcd (v i) (i + 1)
  have step : v (i + 1) = v i - d := after_positive i pos
  have bound : d ≤ v i := Nat.gcd_le_left _ pos
  change 1 < d at big
  by_cases eq : d = v i
  · have divides : d ∣ i + 1 := Nat.gcd_dvd_right ..
    rw [eq] at divides
    have prime := terminal i (by omega) divides
    have same : i + 2 = k + 1 := by omega
    exact composite (same ▸ prime)
  · have hd : d < v i := by omega
    have same : i + 2 + (v i - d) = k + 1 := by omega
    have compositeSum : ¬(i + 2 + (v i - d)).Prime := by rwa [same]
    have localBound := proper i big hd compositeSum
    change (i + 2 + (v i - d)).minFac ≤ v i - d at localBound
    rw [same, ← step] at localBound
    omega

end OMA.R_oeis_a186253_R1
