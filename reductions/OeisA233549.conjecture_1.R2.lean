import FormalConjectures.OEIS.«233549»
import Mathlib.NumberTheory.Bertrand

-- Credit: @perturbedmuffin

/-!
Count prime values of the quartic separately from the realization of its
bases by totient products. Interior prime summands give bases divisible
by four, and Bertrand's postulate supplies a nonempty set of such bases.
-/

namespace OMA.R_OeisA233549_conjecture_1_R2

private def base (n p : ℕ) : ℕ := p.totient * (n - p).totient

private def band (n : ℕ) : Finset ℕ :=
  (Finset.Icc (n / 2) (n ^ 2 / 4)).filter fun b => 4 ∣ b

private def quarticPrimes (n : ℕ) : Finset ℕ :=
  (band n).filter (fun b => (b ^ 4 + 1).Prime)

private def realized (n : ℕ) : Finset ℕ :=
  (((Finset.range n).filter Nat.Prime).image (base n)).filter (fun b => b ∈ band n)

private theorem realized_nonempty {n : ℕ} (hn : 20 < n) : (realized n).Nonempty := by
  let k := (n + 3) / 4
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by dsimp [k]; omega)
  have hpn : p < n := by dsimp [k] at hpk; omega
  have hp2 : 2 < p := by dsimp [k] at hkp; omega
  have hq2 : 2 < n - p := by dsimp [k] at hpk; omega
  have hqeven := Nat.totient_even hq2
  have hpeven := Nat.totient_even hp2
  have hqpos := Nat.totient_pos.mpr (show 0 < n - p by omega)
  have hqphi : 2 ≤ (n - p).totient := by
    obtain ⟨s, hs⟩ := hqeven
    omega
  have hkphi : k ≤ p.totient := by rw [Nat.totient_prime hp]; omega
  have hlow : n / 2 ≤ base n p := by
    have hle : k * 2 ≤ base n p := Nat.mul_le_mul hkphi hqphi
    dsimp [k] at hle
    omega
  have hprod : base n p ≤ p * (n - p) := Nat.mul_le_mul (Nat.totient_le _) (Nat.totient_le _)
  have hquad : 4 * (p * (n - p)) ≤ n ^ 2 := by
    have hs : p + (n - p) = n := by omega
    have hs' : (p : ℤ) + ((n - p : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hs
    exact_mod_cast (show 4 * ((p : ℤ) * ((n - p : ℕ) : ℤ)) ≤ (n : ℤ) ^ 2 by
      rw [← hs']
      nlinarith only [sq_nonneg ((p : ℤ) - ((n - p : ℕ) : ℤ))])
  have hhigh : base n p ≤ n ^ 2 / 4 := by
    have hle := (Nat.mul_le_mul_left 4 hprod).trans hquad
    omega
  have hfour : 4 ∣ base n p := by
    obtain ⟨r, hr⟩ := hpeven
    obtain ⟨s, hs⟩ := hqeven
    exact ⟨r * s, by unfold base; rw [hr, hs]; ring⟩
  refine ⟨base n p, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpn, hp⟩, rfl⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow, hhigh⟩, hfour⟩

/-- The verification range reported by Sun. -/
def H1 : Prop := ∀ n : ℕ, 2 < n → n ≤ 10000000 → 0 < OeisA233549.a n

/-- Supply of prime quartic values with bases divisible by four in the band. -/
def H2 : Prop := ∀ n : ℕ, 10000000 < n → (quarticPrimes n).Nonempty

/-- The prime-base and realized-base sets intersect in at least a fixed
positive fraction of the count predicted by their marginal sizes. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ, 10000000 < n →
  (quarticPrimes n).card * (realized n).card ≤
    C * (band n).card * ((quarticPrimes n) ∩ (realized n)).card

theorem main : H1 → H2 → H3 → type_of% @OeisA233549.conjecture_1 := by
  intro initial supply correlation n hn
  by_cases hsmall : n ≤ 10000000
  · exact initial n hn hsmall
  have hlarge : 10000000 < n := by omega
  obtain ⟨C, hC⟩ := correlation
  have hp := Finset.card_pos.mpr (supply n hlarge)
  have hr := Finset.card_pos.mpr (realized_nonempty (by omega : 20 < n))
  have hbound := hC n hlarge
  have hinter : ((quarticPrimes n) ∩ (realized n)).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hz : ((quarticPrimes n) ∩ (realized n)).card = 0 :=
      Nat.eq_zero_of_le_zero hzero
    rw [hz, mul_zero] at hbound
    exact (not_le_of_gt (Nat.mul_pos hp hr)) hbound
  obtain ⟨b, hb⟩ := hinter
  obtain ⟨hbPrime, hbRealized⟩ := Finset.mem_inter.mp hb
  have hql := (Finset.mem_filter.mp hbPrime).2
  obtain ⟨p, hpi, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hbRealized).1
  obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpi
  have hprime : (base n p ^ 4 + 1).Prime := by rwa [heq]
  unfold OeisA233549.a
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpRange, hpPrime, hprime⟩⟩

end OMA.R_OeisA233549_conjecture_1_R2
