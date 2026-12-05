import FormalConjectures.OEIS.«218656»
import Mathlib

-- Credit: @perturbedmuffin

/-!
For a primitive split of an odd total, any dividing prime is 1 modulo
32. At a prime in this class that does not divide the total, the
fractional change x/(total-x) gives sixteen local roots. The early
sieve counts with these local factors and with the coprimality density
φ(total)/total. The subsequent estimates control loss up to the cube
root of each value and then count products of two split primes.
-/

namespace OMA.R_OeisA218656_conjecture_4_R2

private def total (n : ℕ) : ℕ := 2 * n + 1

private def value (n x : ℕ) : ℕ := x ^ 16 + (total n - x) ^ 16

private def smallPrimes (n : ℕ) : Finset ℕ :=
  (Finset.range (n.sqrt.sqrt + 1)).filter fun p =>
    p.Prime ∧ 32 ∣ p - 1 ∧ ¬p ∣ total n

private noncomputable def localDensity (n : ℕ) : ℝ :=
  (Nat.totient (total n) : ℝ) / (total n : ℝ) *
    ∏ p ∈ smallPrimes n, (1 - 16 / (p : ℝ))

private def early (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun x =>
    x.Coprime (total n) ∧ ∀ p ∈ smallPrimes n, ¬p ∣ value n x

private def rough (n : ℕ) : Finset ℕ :=
  (early n).filter fun x => value n x < (value n x).minFac ^ 3

private def twoFactors (n : ℕ) : Finset ℕ :=
  (rough n).filter fun x =>
    let a := (value n x).minFac
    let b := value n x / a
    b.Prime ∧ 32 ∣ a - 1 ∧ 32 ∣ b - 1

private theorem density_pos (n : ℕ) : 0 < localDensity n := by
  unfold localDensity
  have htotal : 0 < total n := by unfold total; omega
  have hφ : 0 < Nat.totient (total n) := Nat.totient_pos.mpr htotal
  apply mul_pos (div_pos (by exact_mod_cast hφ) (by exact_mod_cast htotal))
  apply Finset.prod_pos
  intro p hp
  obtain ⟨_, hprime, ⟨k, hk⟩, _⟩ := Finset.mem_filter.mp hp
  have htwo := hprime.two_le
  have h16 : 16 < p := by omega
  exact sub_pos.mpr ((div_lt_one (by exact_mod_cast hprime.pos)).mpr (by exact_mod_cast h16))

-- Adapt the eighth-power argument in OeisA218656.conjecture_3.R1.
private theorem split_prime {n x y p : ℕ} (hs : x + y = 2 * n + 1)
    (hc : x.Coprime (2 * n + 1)) (hp : p.Prime) (hf : p ∣ x ^ 16 + y ^ 16) :
    32 ∣ p - 1 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hm := Nat.mod_eq_zero_of_dvd hf
    rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod y] at hm
    have e := Nat.mod_lt x (by decide : 0 < 2)
    have f := Nat.mod_lt y (by decide : 0 < 2)
    interval_cases hx : x % 2 <;> interval_cases hy : y % 2 <;>
      norm_num [hx, hy] at hm <;> omega
  letI : Fact p.Prime := ⟨hp⟩
  have hz : (x : ZMod p) ^ 16 + (y : ZMod p) ^ 16 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hf
  have hx : (x : ZMod p) ≠ 0 := by
    intro hx
    simp [hx] at hz
    have xdiv := (ZMod.natCast_eq_zero_iff x p).1 hx
    have ydiv := (ZMod.natCast_eq_zero_iff y p).1 hz
    have hg : p ∣ x.gcd (2 * n + 1) := Nat.dvd_gcd xdiv (hs ▸ dvd_add xdiv ydiv)
    rw [hc.gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    simp [hy] at hz
    exact hx hz
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hh)
  let z : ZMod p := x / y
  have hz16 : z ^ 16 = -1 := by
    dsimp [z]
    rw [div_pow, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination hz
  have hz32 : z ^ 32 = 1 := calc
    z ^ 32 = (z ^ 16) ^ 2 := by ring
    _ = 1 := by rw [hz16]; ring
  have h16 : z ^ 16 ≠ 1 := by
    rw [hz16]
    intro h
    exact htwo (by linear_combination -h)
  have ho : orderOf z = 32 := orderOf_eq_prime_pow (p := 2) (n := 4) h16 hz32
  rw [← ho]
  exact ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

-- The least-factor argument is also used in OeisA238568.conjecture_1.R2.
private theorem cofactor_prime {m : ℕ} (hm : 1 < m)
    (hrough : m < m.minFac ^ 3) (hnp : ¬m.Prime) : (m / m.minFac).Prime := by
  let r := m.minFac
  let v := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hprod : r * v = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hv : 1 < v := by
    by_contra hv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt hv) with hzero | hone
    · rw [hzero, mul_zero] at hprod
      omega
    · rw [hone, mul_one] at hprod
      exact hnp (hprod ▸ hr)
  change v.Prime
  by_contra hnv
  have hvd : v.minFac ∣ m :=
    (Nat.minFac_dvd v).trans (hprod ▸ dvd_mul_left v r)
  have hsmall : r ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le hvd
  have hsq : r ^ 2 ≤ v := (Nat.pow_le_pow_left hsmall 2).trans
    (Nat.minFac_sq_le_self (by omega) hnv)
  have hcube : r ^ 3 ≤ m := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * v := Nat.mul_le_mul_left r hsq
      _ = m := hprod
  exact (not_le_of_gt hrough) hcube

/-- Lower-bound sieve at the fourth root of the interval length, with the
local densities for primitive splits and split primes. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ ({2, 4} : Set ℕ) →
  (n : ℝ) * localDensity n ≤ (C : ℝ) * ((early n).card : ℝ)

/-- A fixed proportion of the early sieve survives the extra factors
below the individual cube-root cutoffs. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ ({2, 4} : Set ℕ) →
  (early n).card ≤ K * (rough n).card

/-- Products of two split primes occupy a fraction bounded away from one
among the cube-root survivors. -/
def H3 : Prop := ∃ D : ℕ, ∀ n : ℕ, 1 ≤ n → n ∉ ({2, 4} : Set ℕ) →
  (D + 1) * (twoFactors n).card ≤ D * (rough n).card

theorem main : H1 → H2 → H3 → type_of% @OeisA218656.conjecture_4 := by
  intro hEarly hRough hTwo n hn hexc
  obtain ⟨C, hC⟩ := hEarly
  obtain ⟨K, hK⟩ := hRough
  obtain ⟨D, hD⟩ := hTwo
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdens : 0 < (n : ℝ) * localDensity n := mul_pos hnp (density_pos n)
  have hEarlyPos : 0 < (early n).card := by
    by_contra! h
    have hz : (early n).card = 0 := by omega
    have hb := hC n hn hexc
    rw [hz, Nat.cast_zero, mul_zero] at hb
    exact (not_le_of_gt hdens) hb
  have hRoughPos : 0 < (rough n).card := by
    by_contra! h
    have hz : (rough n).card = 0 := by omega
    have hb := hK n hn hexc
    rw [hz, Nat.mul_zero] at hb
    omega
  have hxexists : ∃ x ∈ rough n, x ∉ twoFactors n := by
    by_contra! hall
    have heq : twoFactors n = rough n := Finset.Subset.antisymm
      (Finset.filter_subset _ _) hall
    have hb := hD n hn hexc
    rw [heq, Nat.add_mul, Nat.one_mul] at hb
    omega
  obtain ⟨x, hx, hnot⟩ := hxexists
  obtain ⟨hEarly, hcut⟩ := Finset.mem_filter.mp hx
  obtain ⟨hxrange, hcoprime, _⟩ := Finset.mem_filter.mp hEarly
  obtain ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp hxrange
  have hp : (value n x).Prime := by
    by_contra hnp
    let y := total n - x
    have hy : 1 < y := by unfold y total; omega
    have hsum : x + y = 2*n+1 := by unfold y total; omega
    have hv : 1 < value n x := by
      have hyvalue : y ≤ y ^ 16 := Nat.le_pow (by decide)
      change 1 < x ^ 16 + y ^ 16
      omega
    let m := value n x
    have hd := Nat.minFac_dvd m
    have hq := cofactor_prime hv hcut hnp
    have hg : m / m.minFac ∣ m := Nat.div_dvd_of_dvd hd
    apply hnot
    apply Finset.mem_filter.mpr
    exact ⟨hx, hq,
      split_prime hsum hcoprime (Nat.minFac_prime hv.ne') hd,
      split_prime hsum hcoprime hq hg⟩
  exact ⟨x, hxlo, hxhi, hp⟩

end OMA.R_OeisA218656_conjecture_4_R2
