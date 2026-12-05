import OMAReductions.R_mo_239499_R1

-- Reduction mo-239499.R1.H2.R1 of step mo-239499.R1.H2
-- Credit: @Laren-Hagen

namespace OMA.R_mo_239499_R1_H2_R1

/-- A squarefree composite candidate has a prime factor at which the test fails. -/
def H1 : Prop := ∀ n : ℕ, n % 2 = 1 →
  let N := 4 + n ^ 2
  ¬ 17 ∣ N → Squarefree N → ¬ N.Prime →
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ (2 : ZMod q) ^ ((N - 1) / 2) ≠ -1

/-- Rule out candidates containing the square of a base-two Wieferich prime. -/
def H2 : Prop := ∀ n p : ℕ, n % 2 = 1 →
  let N := 4 + n ^ 2
  ¬ 17 ∣ N → p.Prime → p ^ 2 ∣ N → (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 →
    ¬ N ∣ 2 ^ ((N - 1) / 2) + 1

lemma local_sign {d N : ℕ} (hd : d ∣ N) (h : N ∣ 2 ^ ((N - 1) / 2) + 1) :
    (2 : ZMod d) ^ ((N - 1) / 2) = -1 := by
  have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans h)
  push_cast at hzero
  linear_combination hzero

/-- For a repeated prime divisor, the order modulo its square divides both the
Fermat exponent of the candidate and the totient of the prime square. -/
lemma repeated_prime {N p : ℕ} (hodd : N % 2 = 1) (hp : p.Prime) (hsq : p ^ 2 ∣ N)
    (h : N ∣ 2 ^ ((N - 1) / 2) + 1) : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have hdiv : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hc : Nat.Coprime 2 (p ^ 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have := hd.trans hsq
    omega
  let d := orderOf (2 : ZMod (p ^ 2))
  have hN : d ∣ N - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show N - 1 = (N - 1) / 2 * 2 by omega, pow_mul, local_sign hsq h, neg_one_sq]
  have hphi : d ∣ p * (p - 1) := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
    push_cast at he
    have he' := orderOf_dvd_of_pow_eq_one he
    simpa [d, Nat.totient_prime_pow_succ hp 1] using he'
  have hcop : Nat.Coprime p (N - 1) := hp.coprime_iff_not_dvd.mpr fun hd => by
    have hone := Nat.dvd_sub hdiv hd
    rw [show N - (N - 1) = 1 by omega] at hone
    exact hp.not_dvd_one hone
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.Coprime.of_dvd_right hN hcop).symm.dvd_of_dvd_mul_left hphi)

theorem main : H1 → H2 → OMA.R_mo_239499_R1.H2 := by
  intro hsf hwie n hn
  dsimp only
  intro h17 hpass
  let N := 4 + n ^ 2
  change N.Prime
  by_contra hcomp
  by_cases hs : Squarefree N
  · obtain ⟨q, _, hq, hbad⟩ := hsf n hn h17 hs hcomp
    exact hbad (local_sign hq hpass)
  · rw [Nat.squarefree_iff_prime_squarefree] at hs
    push Not at hs
    obtain ⟨p, hp, hs⟩ := hs
    have hsq : p ^ 2 ∣ N := by simpa [pow_two] using hs
    have hodd : N % 2 = 1 := by
      dsimp [N]
      rw [Nat.add_mod, Nat.pow_mod n, hn]
    exact hwie n p hn h17 hp hsq (repeated_prime hodd hp hsq hpass) hpass

end OMA.R_mo_239499_R1_H2_R1
