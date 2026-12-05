import OMAStatements.S_oeis_a261302

namespace OMA.R_oeis_a261302_R1

open OMA.S_oeis_a261302 (a)

/-- A jump that leaves a positive remainder retains enough room for
the least prime factor of the new candidate, if it is composite. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 < Nat.gcd (a n) (2 * n + 1) →
    0 < a n → 0 < a (n + 1) →
    ¬ (2 * a (n + 1) + (2 * (n + 1) + 1)).Prime →
    (2 * a (n + 1) + (2 * (n + 1) + 1)).minFac ≤ a (n + 1)

/-- A nontrivial gcd cannot consume the entire positive remainder. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 1 < a n → ¬ a n ∣ (2 * n + 1)

theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) =
      Int.natAbs ((a n : ℤ) - (Nat.gcd (a n) (2 * n + 1) : ℤ)) := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    a (n + 1) = a n - Nat.gcd (a n) (2 * n + 1) := by
  rw [recurrence n hn, ← Int.ofNat_sub (Nat.gcd_le_left _ ha)]
  simp

theorem restart (n : ℕ) (hn : 1 ≤ n) (ha : a n = 0) :
    a (n + 1) = 2 * n + 1 := by
  rw [recurrence n hn, ha]
  simp only [Nat.cast_zero, Nat.gcd_zero_left, Int.zero_sub, Int.natAbs_neg,
    Int.natAbs_natCast]

theorem block_terminates (k n : ℕ) (hn : 1 ≤ n) (hk : a n ≤ k) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n + k ∧ a t = 0 := by
  induction k generalizing n with
  | zero => exact ⟨n, by omega, by omega, by omega⟩
  | succ k ih =>
    by_cases hz : a n = 0
    · exact ⟨n, by omega, by omega, hz⟩
    · have hp : 0 < a n := by omega
      have hs := step n hn hp
      have hg := Nat.gcd_pos_of_pos_left (2 * n + 1) hp
      obtain ⟨t, ht, hbound, hzero⟩ := ih (n + 1) (by omega) (by omega)
      exact ⟨t, by omega, by omega, hzero⟩

theorem candidate_step (n : ℕ) (hn : 1 ≤ n) (ha : 0 < a n) :
    2 * a (n + 1) + (2 * (n + 1) + 1) =
      2 * a n + (2 * n + 1) - 2 * (Nat.gcd (a n) (2 * n + 1) - 1) := by
  have hs := step n hn ha
  have hg := Nat.gcd_pos_of_pos_left (2 * n + 1) ha
  have hle := Nat.gcd_le_left (2 * n + 1) ha
  omega

theorem gcd_dvd_candidate (x n : ℕ) :
    Nat.gcd x (2 * n + 1) ∣ 2 * x + (2 * n + 1) :=
  Nat.dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2)
    (Nat.gcd_dvd_right _ _)

theorem gcd_candidate (x n : ℕ) (p : ℕ)
    (hx : p ∣ x) (hd : p ∣ 2 * x + (2 * n + 1)) :
    p ∣ Nat.gcd x (2 * n + 1) :=
  Nat.dvd_gcd hx ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hx 2)).mpr hd)

theorem invariant (h1 : H1) (h2 : H2) (n : ℕ) (hn : 1 ≤ n) :
    ¬ (2 * a n + (2 * n + 1)).Prime →
      (2 * a n + (2 * n + 1)).minFac ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn' : 1 ≤ n
    · intro hcomp
      by_cases haz : a n = 0
      · have hnext := restart n hn' haz
        have hn2 : 2 ≤ n := by
          by_contra he
          have : n = 1 := by omega
          subst n
          exact (by decide : a 1 ≠ 0) haz
        have hsq := Nat.minFac_sq_le_self (by omega) hcomp
        rw [hnext] at hsq ⊢
        by_contra hlt
        have hlt := Nat.lt_of_not_ge hlt
        have hh : 2 * n + 2 ≤ (2 * (2 * n + 1) + (2 * (n + 1) + 1)).minFac := by omega
        have hm := Nat.mul_self_le_mul_self hh
        rw [pow_two] at hsq
        nlinarith
      · have hapos : 0 < a n := by omega
        have hs := step n hn' hapos
        have hgpos : 0 < Nat.gcd (a n) (2 * n + 1) := Nat.gcd_pos_of_pos_left _ hapos
        by_cases hg : 1 < Nat.gcd (a n) (2 * n + 1)
        · apply h1 n hn' hg hapos _ hcomp
          by_contra he
          have hEq : Nat.gcd (a n) (2 * n + 1) = a n := by
            have := Nat.gcd_le_left (2 * n + 1) hapos
            omega
          apply h2 n hn' (by omega)
          rw [← hEq]
          exact Nat.gcd_dvd_right _ _
        · have hgone : Nat.gcd (a n) (2 * n + 1) = 1 := by omega
          have hD : 2 * a (n + 1) + (2 * (n + 1) + 1) = 2 * a n + (2 * n + 1) := by
            simpa [hgone] using candidate_step n hn' hapos
          rw [hD] at hcomp ⊢
          have hle := ih hn' hcomp
          by_contra hlt
          have he : (2 * a n + (2 * n + 1)).minFac = a n := by omega
          have hdiv := gcd_candidate (a n) n _ (by rw [he])
            (Nat.minFac_dvd (2 * a n + (2 * n + 1)))
          rw [hgone] at hdiv
          have htwo := (Nat.minFac_prime (n := 2 * a n + (2 * n + 1)) (by omega)).two_le
          have := Nat.dvd_one.mp hdiv
          omega
    · have he : n = 0 := by omega
      subst n
      exact fun h => (h (by decide)).elim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261302.main := by
  intro h1 h2 n hn hz
  by_contra hc
  have hD : 2 * a n + (2 * n + 1) = 2 * n + 1 := by omega
  have hle := invariant h1 h2 n hn (hD.symm ▸ hc)
  have hp := (Nat.minFac_prime (n := 2 * a n + (2 * n + 1)) (by omega)).two_le
  omega

end OMA.R_oeis_a261302_R1
