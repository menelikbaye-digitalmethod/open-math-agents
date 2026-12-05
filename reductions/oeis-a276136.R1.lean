import OMAStatements.S_oeis_a276136

/-! Reduction of A276136 to three explicit prime-pair families.
The classification is due to Robert Israel (OEIS A276136, April 27, 2020).
The cases with centre below 12 contribute only to the finite initial range.
Credit: @speech115
-/

namespace OMA.R_oeis_a276136_R1
open OMA.S_oeis_a276136

theorem three_times_pow {n : ℕ} (hd : 3 ∣ n) (hp : (largestOddDivisor n).Prime) :
    n = 3 * 2 ^ n.factorization 2 := by
  have hfac : largestOddDivisor n * 2 ^ n.factorization 2 = n :=
    Nat.div_mul_cancel (Nat.ordProj_dvd n 2)
  rw [← hfac] at hd
  rcases Nat.prime_three.dvd_mul.mp hd with h | h
  · have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    simpa only [← he] using hfac.symm
  · exact absurd (Nat.prime_three.dvd_of_dvd_pow h) (by decide)

theorem candidates {m : ℕ} (h : 1 < m ∧ (largestOddDivisor (m - 1)).Prime ∧ (largestOddDivisor m).Prime ∧
    (largestOddDivisor (m + 1)).Prime) :
    ∃ k, m + 1 = 3 * 2 ^ k ∨ m = 3 * 2 ^ k ∨ m - 1 = 3 * 2 ^ k := by
  obtain ⟨hm, hl, hc, hr⟩ := h
  have hthree : 3 ∣ m + 1 ∨ 3 ∣ m ∨ 3 ∣ m - 1 := by omega
  rcases hthree with h | h | h
  · exact ⟨_, Or.inl (three_times_pow h hr)⟩
  · exact ⟨_, Or.inr (Or.inl (three_times_pow h hc))⟩
  · exact ⟨_, Or.inr (Or.inr (three_times_pow h hl))⟩

private theorem oddPart {n : ℕ} (h : ¬ 2 ∣ n) : largestOddDivisor n = n := by
  simp [largestOddDivisor, Nat.factorization_eq_zero_of_not_dvd h]

private theorem twiceOddPart {n : ℕ} (h : ¬ 2 ∣ n) :
    largestOddDivisor (2 * n) = n := by
  change ordCompl[2] (2 * n) = n
  simpa using (Nat.ordCompl_self_pow_mul n 1 Nat.prime_two).trans (oddPart h)

private theorem centralPart (k : ℕ) : largestOddDivisor (3 * 2 ^ k) = 3 := by
  change ordCompl[2] (3 * 2 ^ k) = 3
  rw [Nat.mul_comm, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  exact oddPart (by decide)

/-- All three primality tests near 3*2^(k+2), including both directions. -/
theorem prime_pairs (k : ℕ) :
    let member := fun m : ℕ => 1 < m ∧ (largestOddDivisor (m - 1)).Prime ∧ (largestOddDivisor m).Prime ∧
    (largestOddDivisor (m + 1)).Prime
    let t := 3 * 2 ^ k
    (member (4*t-1) ↔ (4*t-1).Prime ∧ (2*t-1).Prime) ∧
    (member (4*t) ↔ (4*t-1).Prime ∧ (4*t+1).Prime) ∧
    (member (4*t+1) ↔ (4*t+1).Prime ∧ (2*t+1).Prime) := by
  intro member t
  have ht : 0 < t := Nat.mul_pos (by decide) (pow_pos (by decide) _)
  have center : largestOddDivisor (4*t) = 3 := by
    convert centralPart (k+2) using 2
    simp [t, pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  have left := oddPart (n := 4*t-1) (by omega)
  have right := oddPart (n := 4*t+1) (by omega)
  have farLeft := twiceOddPart (n := 2*t-1) (by omega)
  have farRight := twiceOddPart (n := 2*t+1) (by omega)
  dsimp only [member]
  rw [show 4*t-1-1 = 2*(2*t-1) by omega, show 4*t-1+1 = 4*t by omega,
      show 4*t+1-1 = 4*t by omega, show 4*t+1+1 = 2*(2*t+1) by omega,
      left, right, center, farLeft, farRight]
  simp [show 1 < 4*t-1 by omega, show 1 < 4*t by omega, show 1 < 4*t+1 by omega,
    Nat.prime_three, and_comm]

/-- Finite bound for centres immediately above a lower-side prime pair. -/
def H1 : Prop := ∃ B : ℕ, ∀ k : ℕ, let t := 3 * 2 ^ k
  (4*t-1).Prime → (2*t-1).Prime → t ≤ B

/-- Finite bound for the centres of the twin-prime pairs. -/
def H2 : Prop := ∃ B : ℕ, ∀ k : ℕ, let t := 3 * 2 ^ k
  (4*t-1).Prime → (4*t+1).Prime → t ≤ B

/-- Finite bound for centres immediately below an upper-side prime pair. -/
def H3 : Prop := ∃ B : ℕ, ∀ k : ℕ, let t := 3 * 2 ^ k
  (4*t+1).Prime → (2*t+1).Prime → t ≤ B

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276136.main := by
  rintro ⟨L, hL⟩ ⟨C, hC⟩ ⟨R, hR⟩
  apply (Set.finite_le_nat (7 + 4*(L+C+R))).subset
  intro m hm
  change m ≤ 7 + 4*(L+C+R)
  have large : m > 7 ∨ m ≤ 7 := by omega
  rcases large with hm7 | hsmall
  · obtain ⟨k, hk⟩ := candidates hm
    cases k with
    | zero => simp at hk; omega
    | succ k =>
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        let t := 3 * 2 ^ k
        have heq : 3 * 2^(k+2) = 4*t := by
          simp [t, pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
        rw [heq] at hk
        obtain ⟨left, center, right⟩ := prime_pairs k
        rcases hk with h | h | h
        · have hh : m = 4*t-1 := by omega
          obtain ⟨p,q⟩ := left.mp (hh ▸ hm)
          have : t ≤ L := hL k p q
          omega
        · obtain ⟨p,q⟩ := center.mp (h ▸ hm)
          have : t ≤ C := hC k p q
          omega
        · have hh : m = 4*t+1 := by omega
          obtain ⟨p,q⟩ := right.mp (hh ▸ hm)
          have : t ≤ R := hR k p q
          omega
  · omega

end OMA.R_oeis_a276136_R1
