import FormalConjectures.Mathoverflow.«17560»
import Mathlib

/-!
A prime-support reduction of the two-base integer exponent problem.
-/

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3

open Real

/-- A homogeneous version of the nonquadraticity of log 3 / log 2.
Gel'fond–Schneider implies transcendence of this ratio because it is irrational
by unique factorization and raising 2 to this power gives 3. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, b ≠ 0 →
    (b : ℝ) * log 3 ^ 2 + ((a : ℝ) - d) * log 2 * log 3 -
      (c : ℝ) * log 2 ^ 2 ≠ 0

/-- The integral power of 2 has no prime factor outside the two given bases. -/
def H2 : Prop :=
  ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n →
    m.primeFactors ⊆ ({2, 3} : Finset ℕ)

/-- The integral power of 3 has no prime factor outside the two given bases. -/
def H3 : Prop :=
  ∀ (x : ℝ) (m n : ℕ), (2 : ℝ) ^ x = m → (3 : ℝ) ^ x = n →
    n.primeFactors ⊆ ({2, 3} : Finset ℕ)

lemma factors_two_three {n : ℕ} (hn : n ≠ 0)
    (hs : n.primeFactors ⊆ ({2, 3} : Finset ℕ)) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn
    _ = ∏ p ∈ ({2, 3} : Finset ℕ), p ^ n.factorization p := by
      apply Finset.prod_subset hs
      intro p _ hp
      have hzero : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hp)
      rw [hzero, pow_zero]
    _ = _ := by simp

private lemma log_of_factors {u x : ℝ} {n a b : ℕ} (hu : 0 < u)
    (hn : u ^ x = n) (hab : n = 2 ^ a * 3 ^ b) :
    x * log u = a * log 2 + b * log 3 := by
  have hfactor : u ^ x = (2 : ℝ) ^ a * (3 : ℝ) ^ b := by
    rw [hn, hab]
    push_cast
    rfl
  have hlog := congrArg log hfactor
  rwa [log_rpow hu, log_mul (by positivity) (by positivity), log_pow, log_pow] at hlog

theorem main : H1 → H2 → H3 → type_of% @Mathoverflow17560.mathoverflow_17560 := by
  intro nonquad supportTwo supportThree x hx hy
  obtain ⟨m, hm⟩ := hx
  obtain ⟨n, hn⟩ := hy
  have hm0 : m ≠ 0 := by
    intro h
    have hp := Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) x
    rw [hm, h] at hp
    norm_num at hp
  have hn0 : n ≠ 0 := by
    intro h
    have hp := Real.rpow_pos_of_pos (by norm_num : 0 < (3 : ℝ)) x
    rw [hn, h] at hp
    norm_num at hp
  let a := m.factorization 2
  let b := m.factorization 3
  let c := n.factorization 2
  let d := n.factorization 3
  have htwo : x * log 2 = a * log 2 + b * log 3 :=
    log_of_factors (by norm_num) hm (factors_two_three hm0 (supportTwo x m n hm hn))
  have hthree : x * log 3 = c * log 2 + d * log 3 :=
    log_of_factors (by norm_num) hn (factors_two_three hn0 (supportThree x m n hm hn))
  have hb : b = 0 := by
    by_contra h
    apply nonquad a b c d h
    linear_combination log 2 * hthree - log 3 * htwo
  have hzero : 0 < log (2 : ℝ) := log_pos (by norm_num)
  refine ⟨a, mul_right_cancel₀ hzero.ne' ?_⟩
  simpa only [hb, Nat.cast_zero, zero_mul, add_zero] using htwo

end OMA.R_Mathoverflow17560_mathoverflow_17560_R3
