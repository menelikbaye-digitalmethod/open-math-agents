import OMAStatements.S_oeis_a176584
import Mathlib

namespace OMA.R_oeis_a176584_R1

open Polynomial

/-- Prime-power values on Robert Israel's sextic occur at unbounded arguments. -/
def H1 : Prop := ∀ B : ℕ, ∃ x : ℕ, B < x ∧ IsPrimePow (128*x^6+96*x^4+21*x^2+1)

/-- The squarefree case of Schinzel and Tijdeman, Acta Arith. 31 (1976),
Corollary 2, restricted to nonnegative integer points. -/
def H2 : Prop := ∀ f : ℚ[X], 3 ≤ f.natDegree → IsCoprime f f.derivative →
    ∃ B : ℕ, ∀ x y e : ℕ, 1 < y → 1 < e → f.eval (x : ℚ) = (y : ℚ)^e → x ≤ B

lemma degree_sextic : (C 128*X^6+C 96*X^4+C 21*X^2+1 : ℚ[X]).natDegree=6 := by
  compute_degree <;> norm_num

lemma separable_certificate : IsCoprime (C 128*X^6+C 96*X^4+C 21*X^2+1 : ℚ[X]) (C 128*X^6+C 96*X^4+C 21*X^2+1 : ℚ[X]).derivative := by
  refine ⟨1-C 128*X^4, C (64/3)*X^5+C (16/3)*X^3-C (1/2)*X, ?_⟩
  apply Polynomial.funext
  intro r
  simp
  ring

lemma eval_sextic (x : ℕ) : (C 128*X^6+C 96*X^4+C 21*X^2+1 : ℚ[X]).eval (x : ℚ) = (((128*x^6+96*x^4+21*x^2+1) : ℕ) : ℚ) := by
  push_cast
  simp

/-- For x>0, the proposed square lies below the cube and the next square
exceeds it. Their lower gap is exactly 3x²+1. -/
lemma specialization (x : ℕ) (hx : 0<x) :
    (128*x^6+96*x^4+21*x^2+1) = (4*x^2+1)^3 + Nat.sqrt ((4*x^2+1)^3)^2 := by
  have root : 8*x^3+3*x = Nat.sqrt ((4*x^2+1)^3) := by
    apply Nat.eq_sqrt'.mpr
    constructor
    · nlinarith only [Nat.zero_le (x^2)]
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      simp only [Nat.succ_eq_add_one]
      nlinarith only [Nat.zero_le (t^3), Nat.zero_le (t^2), Nat.zero_le t]
  rw [← root]
  ring

/-- Every initial segment of the prime sieve can be avoided on this very
family. In particular the least prime factors are unbounded. -/
lemma rough_value (B : ℕ) : ∃ x : ℕ, B<x ∧ B<((128*x^6+96*x^4+21*x^2+1)).minFac := by
  let x := (B+1).factorial
  have hx : B<x := by
    have := Nat.self_le_factorial (B+1)
    omega
  have form : (128*x^6+96*x^4+21*x^2+1) = x*(128*x^5+96*x^3+21*x)+1 := by ring
  have big : 1<(128*x^6+96*x^4+21*x^2+1) := by
    rw [form]
    have : 0<x*(128*x^5+96*x^3+21*x) := by positivity
    omega
  refine ⟨x,hx,?_⟩
  by_contra! le
  let p := ((128*x^6+96*x^4+21*x^2+1)).minFac
  have hp := Nat.minFac_prime (show (128*x^6+96*x^4+21*x^2+1) ≠ 1 by omega)
  have dx : p ∣ x := Nat.dvd_factorial hp.pos (show p≤B+1 by dsimp [p]; omega)
  have dv : p ∣ (128*x^6+96*x^4+21*x^2+1) := Nat.minFac_dvd _
  rw [form] at dv
  exact hp.not_dvd_one ((Nat.dvd_add_right (dx.mul_right _)).mp dv)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176584.main := by
  intro powers fin
  let value := (fun x : ℕ => (128*x^6+96*x^4+21*x^2+1))
  obtain ⟨B,hB⟩ := fin (C 128*X^6+C 96*X^4+C 21*X^2+1 : ℚ[X]) (by rw [degree_sextic]; decide) separable_certificate
  apply Set.infinite_iff_exists_gt.mpr
  intro T
  obtain ⟨x,hx,hpow⟩ := powers (max B T)
  change IsPrimePow (value x) at hpow
  obtain ⟨p,e,hp,he,eq⟩ := (isPrimePow_nat_iff _).mp hpow
  have one : e=1 := by
    by_contra ne
    have h := hB x p e hp.one_lt (by omega) (by
      rw [eval_sextic]
      exact_mod_cast eq.symm)
    omega
  rw [one,pow_one] at eq
  have vx : x ≤ value x := by
    have h := Nat.pow_le_pow_right (show 0<x by omega) (show 1≤2 by decide)
    simp only [pow_one] at h
    dsimp [value]
    omega
  exact ⟨value x,⟨eq ▸ hp,4*x^2+1,specialization x (by omega)⟩,by omega⟩

end OMA.R_oeis_a176584_R1
