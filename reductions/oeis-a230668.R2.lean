import OMAStatements.S_oeis_a230668

/-!
# A230668: separate squarefree runs from runs with a repeated Wieferich prime

If a prime square divides an odd base-two pseudoprime, the order of two
modulo the square divides both the Fermat exponent and the Euler exponent.
The prime cannot divide the Fermat exponent. Thus the order already divides
the prime minus one. This excludes every non-Wieferich prime square from
all five positions of a possible counterexample.

Source: https://oeis.org/A230668
The prime-square obstruction is the base-two case of the argument in case 2 of
https://oeis.org/A001567/a001567_5.pdf.
-/

namespace OMA.R_oeis_a230668_R2

open OMA.S_oeis_a230668

def H1 : Prop :=
  ∀ m : ℕ, Odd m → (∀ i < 5, Squarefree (m + 2 * i)) →
    (∀ i < 5, Good (m + 2 * i)) → m % 10 = 1

def H2 : Prop :=
  ∀ m i p : ℕ, Odd m → i < 5 → p.Prime → p ^ 2 ∣ m + 2 * i →
    2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    (∀ j < 5, Good (m + 2 * j)) → m % 10 = 1

lemma wieferich_of_square_factor {n p : ℕ} (ho : Odd n) (hg : Good n)
    (hp : p.Prime) (hd : p ^ 2 ∣ n) : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  rcases hg with hprime | ⟨hn, hfermat⟩
  · exact False.elim ((Nat.squarefree_iff_prime_squarefree.mp hprime.squarefree)
      p hp (by simpa [pow_two] using hd))
  have hpn : p ∣ n := (show p ∣ p ^ 2 by simp [pow_two]).trans hd
  have hpodd : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    obtain ⟨k, hk⟩ := ho
    omega))
  have convertPow (e : ℕ) :
      (2 : ZMod (p ^ 2)) ^ e = 1 ↔ (2 : ℕ) ^ e ≡ 1 [MOD p ^ 2] := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_eq_natCast_iff (2 ^ e) 1 (p ^ 2)
  have hmod : 2 ^ (n - 1) ≡ 1 [MOD n] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hn] using hfermat
  have horder := orderOf_dvd_of_pow_eq_one ((convertPow _).mpr (hmod.of_dvd hd))
  have hc : Nat.Coprime p (n - 1) := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have hdiff := Nat.dvd_sub hpn h
    rw [show n - (n - 1) = 1 by omega] at hdiff
    exact hp.not_dvd_one hdiff)
  have he := Nat.ModEq.pow_totient ((Nat.coprime_two_left.mpr hpodd).pow_right 2)
  have hEuler := orderOf_dvd_of_pow_eq_one ((convertPow _).mpr he)
  rw [Nat.totient_prime_pow hp (by decide), show 2 - 1 = 1 by decide, pow_one] at hEuler
  exact (convertPow _).mp (orderOf_dvd_iff_pow_eq_one.mp
    ((hc.coprime_dvd_right horder).symm.dvd_of_dvd_mul_left hEuler))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a230668.main := by
  intro h₁ h₂ m hm hg
  by_cases hs : ∀ i < 5, Squarefree (m + 2 * i)
  · exact h₁ m hm hs hg
  push Not at hs
  obtain ⟨i, hi, hbad⟩ := hs
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p, hp, hd⟩ := hbad
  have hsq : p ^ 2 ∣ m + 2 * i := by simpa [pow_two] using hd
  have ho : Odd (m + 2 * i) := by
    obtain ⟨k, hk⟩ := hm
    exact ⟨k + i, by omega⟩
  exact h₂ m i p hm hi hp hsq (wieferich_of_square_factor ho (hg i hi) hp hsq) hg

end OMA.R_oeis_a230668_R2
