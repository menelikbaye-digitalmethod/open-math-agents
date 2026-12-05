import OMAReductions.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

private theorem odd_residues (p : ℕ) (hp : p % 2 = 1) :
    (p : ZMod 8) = 1 ∨ (p : ZMod 8) = 3 ∨ (p : ZMod 8) = 5 ∨ (p : ZMod 8) = 7 := by
  have hm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have he : ((p % 8 : ℕ) : ZMod 8) = p := ZMod.natCast_mod p 8
  rw [← he]
  rcases hm with h | h | h | h <;> simp [h]

private theorem odd_power_square (p : ℕ) (hp : p % 2 = 1) : (p : ZMod 8)^2 = 1 := by
  rcases odd_residues p hp with h | h | h | h <;> rw [h] <;> decide

private theorem odd_block_geom (p : ℕ) (hp : p % 2 = 1) :
    (∑ j ∈ range 16, (p : ZMod 8)^j) = 0 := by
  rcases odd_residues p hp with h | h | h | h <;> rw [h] <;> decide

private theorem odd_block_weighted (p : ℕ) (hp : p % 2 = 1) :
    (∑ j ∈ range 16, (p : ZMod 8)^j * (j : ZMod 8)) = 0 := by
  rcases odd_residues p hp with h | h | h | h <;> rw [h] <;> decide

private theorem mod8_geom_exponent_period (p e : ℕ) (hp : p % 2 = 1) :
    (∑ j ∈ range (e+16+1), (p : ZMod 8)^j) = ∑ j ∈ range (e+1), (p : ZMod 8)^j := by
  rw [show e+16+1 = (e+1)+16 by omega, Finset.sum_range_add]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, odd_block_geom p hp, mul_zero, add_zero]

private theorem mod8_moment_exponent_period (p e : ℕ) (hp : p % 2 = 1) :
    (∑ j ∈ range (e+16+1), (p : ZMod 8)^j * (j+1 : ℕ)) =
      ∑ j ∈ range (e+1), (p : ZMod 8)^j * (j+1 : ℕ) := by
  rw [show e+16+1 = (e+1)+16 by omega, Finset.sum_range_add]
  have he (j : ℕ) : (p : ZMod 8)^(e+1+j) * ((e+1+j+1 : ℕ) : ZMod 8) =
      (p : ZMod 8)^(e+1) * ((p : ZMod 8)^j * (j : ZMod 8) +
        (p : ZMod 8)^j * ((e+2 : ℕ) : ZMod 8)) := by
    push_cast
    rw [pow_add]
    ring
  simp_rw [he]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    odd_block_weighted p hp, odd_block_geom p hp]
  simp


private theorem reduce_period16 {α : Type*} (F : ℕ → α)
    (h : ∀ e, F (e+16) = F e) (e : ℕ) : F e = F (e%16) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    if he : e < 16 then rw [Nat.mod_eq_of_lt he]
    else
      have hsub : e-16 < e := by omega
      calc
        F e = F (e-16) := by
          rw [← h (e-16), Nat.sub_add_cancel (by omega : 16 ≤ e)]
        _ = F ((e-16)%16) := ih _ hsub
        _ = F (e%16) := by congr 1; omega

private theorem mod8_geom_small (p e : ℕ) (hp : p % 2 = 1) :
    (∑ j ∈ range (e+1), (p : ZMod 8)^j) =
      ∑ j ∈ range (e%16+1), (p : ZMod 8)^j :=
  reduce_period16 (fun e => ∑ j ∈ range (e+1), (p : ZMod 8)^j) (fun e => mod8_geom_exponent_period p e hp) e

private theorem mod8_moment_small (p e : ℕ) (hp : p % 2 = 1) :
    (∑ j ∈ range (e+1), (p : ZMod 8)^j * (j+1 : ℕ)) =
      ∑ j ∈ range (e%16+1), (p : ZMod 8)^j * (j+1 : ℕ) :=
  reduce_period16 (fun e => ∑ j ∈ range (e+1), (p : ZMod 8)^j * (j+1 : ℕ)) (fun e => mod8_moment_exponent_period p e hp) e

private theorem mod8_power_small (p e : ℕ) (hp : p % 2 = 1) :
    (p : ZMod 8)^e = (p : ZMod 8)^(e%16) := by
  apply reduce_period16
  intro e
  rw [pow_add, show 16 = 2*8 by decide, pow_mul, odd_power_square p hp, one_pow, mul_one]

private theorem mod8_count_small (e : ℕ) : ((e+1 : ℕ) : ZMod 8) = ((e%16+1 : ℕ) : ZMod 8) := by
  apply reduce_period16 (fun e : ℕ => ((e+1 : ℕ) : ZMod 8))
  intro n
  push_cast
  have hz : (16 : ZMod 8) = 0 := by decide
  rw [hz, add_zero]



open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! Divisor-moment multiplicativity and the prime-power formula follow the
merged A245212 reductions by @DomTheDeveloper. -/

private lemma moment_mul (u v : ℕ) (hc : u.Coprime v) :
    (∑ d ∈ (u*v).divisors, d * d.divisors.card) =
    (∑ d ∈ u.divisors, d * d.divisors.card) * (∑ d ∈ v.divisors, d * d.divisors.card) := by
  let F : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta
  have hf : F.IsMultiplicative :=
    (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta
  have he (n : ℕ) : F n = ∑ d ∈ n.divisors, d * d.divisors.card := by
    change ((ArithmeticFunction.id.pmul (σ 0)) * ArithmeticFunction.zeta) n = _
    rw [ArithmeticFunction.mul_zeta_apply]
    simp only [pmul_apply, id_apply, sigma_zero_apply]
  simpa only [he] using hf.map_mul_of_coprime hc

private lemma moment_at_power (p e : ℕ) (hp : p.Prime) :
    (∑ d ∈ (p^e).divisors, d * d.divisors.card) =
    ∑ j ∈ range (e+1), p^j*(j+1) := by
  rw [Nat.sum_divisors_prime_pow hp]
  simp only [Nat.divisors_prime_pow hp, card_map, card_range]


private lemma equality_nat (n : ℕ) (hn : n ≠ 0) :
    OeisA245212.a n = (σ 1 n : ℤ) ↔
      (∑ d ∈ n.divisors, d*d.divisors.card) + σ 1 n = 2 * n * n.divisors.card := by
  have hs : (∑ d ∈ n.divisors, d*d.divisors.card) =
      n*n.divisors.card + ∑ d ∈ n.properDivisors, d*d.divisors.card := by
    calc
      _ = ∑ d ∈ insert n n.properDivisors, d*d.divisors.card := by rw [Nat.insert_self_properDivisors hn]
      _ = _ := sum_insert Nat.self_notMem_properDivisors
  rw [hs]
  unfold OeisA245212.a
  constructor
  · intro h
    zify
    linarith
  · intro h
    zify at h
    linarith

private def fMom (b e : ℕ) : ZMod 8 :=
  ∑ j ∈ range (e%16+1), (b : ZMod 8)^j * (j+1 : ℕ)

private def fSig (b e : ℕ) : ZMod 8 :=
  ∑ j ∈ range (e%16+1), (b : ZMod 8)^j

private def fTau (e : ℕ) : ZMod 8 := ((e%16+1 : ℕ) : ZMod 8)

private def fPow (b e : ℕ) : ZMod 8 := (b : ZMod 8)^(e%16)

private def compatible (p q r k e f g : ℕ) : Prop :=
  fMom 3 k * fMom p e * fMom q f * fMom r g +
    fSig 3 k * fSig p e * fSig q f * fSig r g =
      2 * (fPow 3 k * fPow p e * fPow q f * fPow r g) *
        (fTau k * fTau e * fTau f * fTau g)

private theorem necessary_residues {p q r k e f g : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h3p : 3 < p) (hpq : p < q) (hqr : q < r)
    (h : OeisA245212.a (3^k*p^e*q^f*r^g) = (σ 1 (3^k*p^e*q^f*r^g) : ℤ)) :
    compatible p q r k e f g := by
  have cop (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a < b) (x y : ℕ) :
      (a^x).Coprime (b^y) :=
    (((Nat.coprime_primes ha hb).2 hab.ne).pow_left x).pow_right y
  have hc₁ := cop 3 p (by decide) hp h3p k e
  have hc₂ := (cop 3 q (by decide) hq (h3p.trans hpq) k f).mul_left (cop p q hp hq hpq e f)
  have hc₃ := ((cop 3 r (by decide) hr (h3p.trans (hpq.trans hqr)) k g).mul_left
    (cop p r hp hr (hpq.trans hqr) e g)).mul_left (cop q r hq hr hqr f g)
  have hn : 3^k*p^e*q^f*r^g ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide))
      (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero)) (pow_ne_zero _ hr.ne_zero)
  have heq := (equality_nat _ hn).mp h
  simp only [moment_mul _ _ hc₁, moment_mul _ _ hc₂, moment_mul _ _ hc₃,
    isMultiplicative_sigma.map_mul_of_coprime hc₁,
    isMultiplicative_sigma.map_mul_of_coprime hc₂, isMultiplicative_sigma.map_mul_of_coprime hc₃,
    hc₁.card_divisors_mul, hc₂.card_divisors_mul, hc₃.card_divisors_mul] at heq
  have hcard (b i : ℕ) (hb : b.Prime) : (b^i).divisors.card = i+1 := by
    rw [Nat.divisors_prime_pow hb, card_map, card_range]
  rw [moment_at_power 3 k (by decide), moment_at_power p e hp,
    moment_at_power q f hq, moment_at_power r g hr,
    sigma_apply_prime_pow (show (3:ℕ).Prime by decide), sigma_apply_prime_pow hp,
    sigma_apply_prime_pow hq, sigma_apply_prime_pow hr,
    hcard 3 k (by decide), hcard p e hp, hcard q f hq, hcard r g hr] at heq
  have heq₈ := congrArg (fun n : ℕ => (n : ZMod 8)) heq
  push_cast at heq₈
  simp only [mul_one] at heq₈
  have hp' : p % 2 = 1 := by obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega); omega
  have hq' : q % 2 = 1 := by obtain ⟨m, hm⟩ := hq.odd_of_ne_two (by omega); omega
  have hr' : r % 2 = 1 := by obtain ⟨m, hm⟩ := hr.odd_of_ne_two (by omega); omega
  have hm (b i : ℕ) (hb : b % 2 = 1) := mod8_moment_small b i hb
  have hm3 := hm 3 k (by decide)
  have hmp := hm p e hp'
  have hmq := hm q f hq'
  have hmr := hm r g hr'
  have hs3 := mod8_geom_small 3 k (by decide)
  have hpow3 := mod8_power_small 3 k (by decide)
  have htk := mod8_count_small k
  have hte := mod8_count_small e
  have htf := mod8_count_small f
  have htg := mod8_count_small g
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hm3 hmp hmq hmr hs3 hpow3 htk hte htf htg
  rw [hm3, hmp, hmq, hmr, hs3, mod8_geom_small p e hp',
    mod8_geom_small q f hq', mod8_geom_small r g hr',
    hpow3, mod8_power_small p e hp', mod8_power_small q f hq',
    mod8_power_small r g hr', htk, hte, htf, htg] at heq₈
  simpa only [compatible, fMom, fSig, fPow, fTau, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using heq₈

/-- All four exponents are even, and their residue classes pass the modulo-eight
divisor-moment identity. -/
def H1 : Prop := ∀ p ∈ ({5,7} : Finset ℕ), ∀ q ∈ Icc (p+1) 31,
    ∀ r ∈ Icc (q+1) 999999999999999999, q.Prime → r.Prime →
    ∀ k e f g : ℕ, 2 ≤ k → 0 < e → 0 < f → 0 < g →
    (k%2 = 0 ∧ e%2 = 0 ∧ f%2 = 0 ∧ g%2 = 0) →
    compatible p q r k e f g →
    let n := 3^k*p^e*q^f*r^g
    2*n.totient < n → OeisA245212.a n ≠ (σ 1 n : ℤ)

/-- At least one exponent is odd, and the same modulo-eight test holds. -/
def H2 : Prop := ∀ p ∈ ({5,7} : Finset ℕ), ∀ q ∈ Icc (p+1) 31,
    ∀ r ∈ Icc (q+1) 999999999999999999, q.Prime → r.Prime →
    ∀ k e f g : ℕ, 2 ≤ k → 0 < e → 0 < f → 0 < g →
    ¬ (k%2 = 0 ∧ e%2 = 0 ∧ f%2 = 0 ∧ g%2 = 0) →
    compatible p q r k e f g →
    let n := 3^k*p^e*q^f*r^g
    2*n.totient < n → OeisA245212.a n ≠ (σ 1 n : ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hE hO p hp q hq r hr hqp hrp k e f g hk he hf hg n hphi heq
  have hp' : p = 5 ∨ p = 7 := by simpa using hp
  have hpp : p.Prime := by rcases hp' with rfl | rfl <;> decide
  have h3p : 3 < p := by omega
  have hpq : p < q := (Finset.mem_Icc.mp hq).1
  have hqr : q < r := (Finset.mem_Icc.mp hr).1
  have hc := necessary_residues hpp hqp hrp h3p hpq hqr heq
  by_cases hv : k%2 = 0 ∧ e%2 = 0 ∧ f%2 = 0 ∧ g%2 = 0
  · exact hE p hp q hq r hr hqp hrp k e f g hk he hf hg hv hc hphi heq
  · exact hO p hp q hq r hr hqp hrp k e f g hk he hf hg hv hc hphi heq

end OMA.R_OeisA245212_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1
