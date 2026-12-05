import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Primorial

/-!
# A finite sieve for the square interval above a twin prime

Every composite strictly between p² and (p+2)² has a prime factor at most p when p
is odd. Inclusion-exclusion over p# therefore counts the primes exactly. The first
hypothesis bounds the finite Euler product from below. The arithmetic hypothesis is
a lower estimate for the signed sum of explicit differences of integer quotients.
-/

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem multiples_Ioo {x y : ℕ} (hxy : x < y) (d : ℕ) :
    ((Ioo x y).filter fun t => d ∣ t).card = (y - 1) / d - x / d := by
  have sub : ((Ioc 0 x).filter fun t => d ∣ t) ⊆ ((Ioc 0 (y - 1)).filter fun t => d ∣ t) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right (by omega))
  have eq : ((Ioo x y).filter fun t => d ∣ t) =
      ((Ioc 0 (y - 1)).filter fun t => d ∣ t) \ ((Ioc 0 x).filter fun t => d ∣ t) := by
    apply Finset.ext
    intro t
    rw [Finset.mem_sdiff]
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc]
    omega
  rw [eq, card_sdiff_of_subset sub, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]

private theorem sum_mu (g : ℕ) :
    (∑ d ∈ g.divisors, (μ d : ℝ)) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f g)
    (coe_moebius_mul_coe_zeta (R := ℝ))
  simpa only [coe_mul_zeta_apply, intCoe_apply, one_apply] using h

private theorem coprime_Ioo {x y P : ℕ} (hxy : x < y) (hP : P ≠ 0) :
    (((Ioo x y).filter fun t => t.Coprime P).card : ℝ) =
      ∑ d ∈ P.divisors, (μ d : ℝ) * (((y - 1) / d - x / d : ℕ) : ℝ) := by
  classical
  have indicator (t : ℕ) : (if t.Coprime P then (1 : ℝ) else 0) =
      ∑ d ∈ P.divisors, if d ∣ t then (μ d : ℝ) else 0 := by
    have hd : (P.divisors.filter fun d => d ∣ t) = (t.gcd P).divisors := by
      rw [← Nat.divisors_filter_dvd_of_dvd hP (Nat.gcd_dvd_right t P)]
      ext d
      simp +contextual [Nat.mem_divisors, Nat.dvd_gcd_iff, hP]
    rw [← sum_filter, hd, sum_mu]
  rw [natCast_card_filter]
  simp_rw [indicator]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul, multiples_Ioo hxy, mul_comm]

private theorem prime_filter {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (Ioo (p ^ 2) ((p + 2) ^ 2)).filter Nat.Prime =
    (Ioo (p ^ 2) ((p + 2) ^ 2)).filter (fun t => t.Coprime (primorial p)) := by
  apply filter_congr
  intro t ht
  obtain ⟨htl, htu⟩ := mem_Ioo.mp ht
  have hpt : p < t := by nlinarith
  constructor
  · intro htprime
    exact htprime.coprime_iff_not_dvd.mpr fun h => hpt.not_ge (htprime.dvd_primorial_iff.mp h)
  · intro hc
    by_contra hnp
    have hprime := Nat.minFac_prime (n := t) (by omega)
    have hs := Nat.minFac_sq_le_self (by omega : 0 < t) hnp
    have hlt : t.minFac < p + 2 := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
    have hle : t.minFac ≤ p := by
      rcases hprime.eq_two_or_odd with h | h <;> omega
    have hg := Nat.dvd_gcd (Nat.minFac_dvd t) (hprime.dvd_primorial_iff.mpr hle)
    rw [hc.gcd_eq_one] at hg
    exact hprime.not_dvd_one hg

/-- The squared sieve density above odd cutoff u is at least 1/(4u). -/
def H1 : Prop :=
  ∀ m : ℕ, let u := 2 * m + 3
    1 ≤ 4 * (u : ℝ) * (∏ r ∈ Nat.primesLE u, (1 - 1 / (r : ℝ))) ^ 2

/-- A one-sided estimate for the signed count of multiples in the twin square interval. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → (p + 2).Prime →
    let x := p ^ 2
    let y := (p + 2) ^ 2
    (4 * (p : ℝ) + 3) * (∏ r ∈ Nat.primesLE p, (1 - 1 / (r : ℝ))) / 2 ≤
      ∑ d ∈ (primorial p).divisors, (μ d : ℝ) * (((y - 1) / d - x / d : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2.H2 := by
  intro density lower
  filter_upwards [eventually_ge_atTop 16, lower] with p hp16 hbound
  intro hp htwin
  let v := ∏ r ∈ Nat.primesLE p, (1 - 1 / (r : ℝ))
  have hv : 0 ≤ v := by
    apply prod_nonneg
    intro r hr
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast Nat.two_le_of_mem_primesLE hr
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have hpodd := hp.eq_two_or_odd.resolve_left (by omega)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p = 2 * m + 3 := ⟨(p - 3) / 2, by omega⟩
  have hd : 1 ≤ 4 * (p : ℝ) * v ^ 2 := by simpa [v, hm] using density m
  have hpR : (16 : ℝ) ≤ p := by exact_mod_cast hp16
  have hsq : (4 : ℝ) ^ 2 ≤ (2 * (p : ℝ) * v) ^ 2 := calc
    _ ≤ (p : ℝ) := by linarith
    _ ≤ p * (4 * p * v ^ 2) := le_mul_of_one_le_right (Nat.cast_nonneg p) hd
    _ = _ := by ring
  have hmain := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4) (by positivity)).mp hsq
  have hs : (4 : ℝ) ≤ (4 * (p : ℝ) + 3) * v / 2 := by linarith
  have h := hs.trans (hbound hp htwin)
  rw [← coprime_Ioo (by nlinarith : p ^ 2 < (p + 2) ^ 2) (primorial_ne_zero p),
    ← prime_filter hp (by omega)] at h
  exact_mod_cast h

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2
