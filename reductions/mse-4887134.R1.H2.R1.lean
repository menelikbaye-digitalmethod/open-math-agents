import OMAReductions.R_mse_4887134_R1
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic

/-!
For six explicit residue classes of the exponent, a fixed prime divisor of
3*2^k+1 has an incompatible order of 2. This rules out the base-2 Fermat
congruence on each of those classes. The remaining exponents are split by parity.
-/

namespace OMA.R_mse_4887134_R1_H2_R1

private theorem periodExclusion (q d r k : ℕ)
    (ho : orderOf (2 : ZMod q) = d) (hroot : 3*(2 : ZMod q)^r+1=0)
    (hr : k%d=r) (hbad : ¬ d ∣ 3*2^k) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  intro h
  have hpow := pow_mod_orderOf (2 : ZMod q) k
  rw [ho,hr] at hpow
  have hz : ((3*2^k+1:ℕ) : ZMod q) = 0 := by
    push_cast
    rw [← hpow]
    exact hroot
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hh := (ZMod.natCast_eq_natCast_iff (2^(3*2^k)) 1 q).mpr (h.of_dvd hdiv)
  push_cast at hh
  exact hbad (ho ▸ (orderOf_dvd_iff_pow_eq_one.mpr hh))

private theorem primeObstruction (p k : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hp2 : p ≠ 2) :
    ¬ p ∣ 3*2^k := by
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp h)
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

private theorem nineObstruction (k : ℕ) : ¬ 9 ∣ 3*2^k := by
  intro hd
  have ht : 3*3 ∣ 3*2^k := hd
  have hf := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp ht
  have hh := (show Nat.Prime 3 by decide).dvd_of_dvd_pow hf
  exact (by decide : ¬ 3 ∣ 2) hh

private theorem check11 (k : ℕ) (h : k%10=7) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  refine periodExclusion 11 10 7 k ?_ (by decide) h ?_
  · apply (orderOf_eq_iff (by decide : 0 < 10)).mpr
    refine ⟨by decide,?_⟩
    have hsmall : ∀ j < 10, 0 < j → (2:ZMod 11)^j ≠ 1 := by decide +kernel
    exact hsmall
  · exact fun hd => (primeObstruction 5 k (by decide) (by decide) (by decide)) ((show 5 ∣ 10 by decide).trans hd)

private theorem check19 (k : ℕ) (h : k%18=14) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  refine periodExclusion 19 18 14 k ?_ (by decide) h ?_
  · apply (orderOf_eq_iff (by decide : 0 < 18)).mpr
    refine ⟨by decide,?_⟩
    have hsmall : ∀ j < 18, 0 < j → (2:ZMod 19)^j ≠ 1 := by decide +kernel
    exact hsmall
  · exact fun hd => (nineObstruction k) ((show 9 ∣ 18 by decide).trans hd)

private theorem check29 (k : ℕ) (h : k%28=9) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  refine periodExclusion 29 28 9 k ?_ (by decide) h ?_
  · apply (orderOf_eq_iff (by decide : 0 < 28)).mpr
    refine ⟨by decide,?_⟩
    have hsmall : ∀ j < 28, 0 < j → (2:ZMod 29)^j ≠ 1 := by decide +kernel
    exact hsmall
  · exact fun hd => (primeObstruction 7 k (by decide) (by decide) (by decide)) ((show 7 ∣ 28 by decide).trans hd)

private theorem check37 (k : ℕ) (h : k%36=28) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  refine periodExclusion 37 36 28 k ?_ (by decide) h ?_
  · apply (orderOf_eq_iff (by decide : 0 < 36)).mpr
    refine ⟨by decide,?_⟩
    have hsmall : ∀ j < 36, 0 < j → (2:ZMod 37)^j ≠ 1 := by decide +kernel
    exact hsmall
  · exact fun hd => (nineObstruction k) ((show 9 ∣ 36 by decide).trans hd)

private theorem check53 (k : ℕ) (h : k%52=9) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  refine periodExclusion 53 52 9 k ?_ (by decide) h ?_
  · apply (orderOf_eq_iff (by decide : 0 < 52)).mpr
    refine ⟨by decide,?_⟩
    have hsmall : ∀ j < 52, 0 < j → (2:ZMod 53)^j ≠ 1 := by decide +kernel
    exact hsmall
  · exact fun hd => (primeObstruction 13 k (by decide) (by decide) (by decide)) ((show 13 ∣ 52 by decide).trans hd)

private theorem check59 (k : ℕ) (h : k%58=37) :
    ¬ Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 := by
  refine periodExclusion 59 58 37 k ?_ (by decide) h ?_
  · apply (orderOf_eq_iff (by decide : 0 < 58)).mpr
    refine ⟨by decide,?_⟩
    have hsmall : ∀ j < 58, 0 < j → (2:ZMod 59)^j ≠ 1 := by decide +kernel
    exact hsmall
  · exact fun hd => (primeObstruction 29 k (by decide) (by decide) (by decide)) ((show 29 ∣ 58 by decide).trans hd)

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k%2 = 1 → k%10 ≠ 7 → k%28 ≠ 9 → k%52 ≠ 9 → k%58 ≠ 37 →
    Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 → (3*2^k+1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k%2 = 0 → k%18 ≠ 14 → k%36 ≠ 28 →
    Nat.ModEq (3*2^k+1) (2^(3*2^k)) 1 → (3*2^k+1).Prime

theorem main : H1 → H2 → OMA.R_mse_4887134_R1.H2 := by
  intro h1 h2 k hk h
  rcases Nat.mod_two_eq_zero_or_one k with hpar | hpar
  · exact h2 k hk hpar (fun he => check19 k he h) (fun he => check37 k he h) h
  · exact h1 k hk hpar (fun he => check11 k he h) (fun he => check29 k he h)
      (fun he => check53 k he h) (fun he => check59 k he h) h

end OMA.R_mse_4887134_R1_H2_R1
