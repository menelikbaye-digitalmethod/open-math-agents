import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2
import Mathlib

/-!
In @Pixelstorm44's simple-prime gain problem (#67656), call a simple odd
prime p terminal when no simple odd prime divides p+1. In each dyadic interval
2^j ≤ p < 2^(j+1), allow a separate exceptional set of primes for each n.
It suffices for this set to cover all but a fixed number of the odd primes
of exponent one in each terminal successor p+1. Its reciprocal sum can grow
as C + (log j)/10. No cutoff or common exceptional set is prescribed.

The sieve uses the finite estimates of #74526. Relative to the fixed-mass
argument of @jaredsaintaubin (#62051), the cost of the varying exceptional
primes here is at most a multiple of j^(3/20). The resulting j^(-21/20)
bound is summable. Descent in the simple-prime forest transfers this to the
product in #67656. Graham introduced the disjoint prime paths. The project
formalizations include work by @adammcarter, @Rexarrior and @jaredsaintaubin.

Jared Whalen initiated this AI-assisted work. Codex derived the varying
exceptional-set estimate and formalized its application. H2 is open.
-/
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2_H1_R1
open Nat Finset
open scoped Classical

private theorem ratio_bound (A : Finset ℕ) (small : (∑ p∈A, (p:ℝ)⁻¹) ≤ Real.log (126/125)) :
    (∏ p ∈ A, (1 + 1 / (p:ℚ)) / (1 + 1 / (p:ℚ)^2)) ≤ 126/125 := by
  have r : (∏ p ∈ A, (1 + 1 / (p:ℝ)) / (1 + 1 / (p:ℝ)^2)) ≤ 126/125 := by
    calc _ ≤ ∏ p ∈ A, (1+(p:ℝ)⁻¹) := by
           apply prod_le_prod
           · intro p _; positivity
           · intro p _
             have d : (0:ℝ) < 1+1/(p:ℝ)^2 := by positivity
             rw [div_le_iff₀ d,one_div]
             nlinarith [mul_nonneg (show 0≤1+(p:ℝ)⁻¹ by positivity) (show 0≤1/(p:ℝ)^2 by positivity)]
         _ ≤ Real.exp (∑ p∈A, (p:ℝ)⁻¹) := Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)
         _ ≤ Real.exp (Real.log (126/125)) := Real.exp_le_exp.mpr small
         _ = 126/125 := Real.exp_log (by norm_num)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact r

/-- A cover of the terminal successors in each dyadic interval, allowing
logarithmic growth of the exceptional mass with the interval index, implies
uniform harmonic tightness of all the simple odd primes. -/
def H1 : Prop :=
  ∀ W : Set ℕ, (∀ n∈W, Erdos1052.IsUnitaryPerfect n) →
    ∀ (C : ℝ) (K : ℕ), (∀ n∈W, ∀ j : ℕ, 2≤j →
      let S := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
      let T := S.filter (fun p => ∀ q∈S, ¬ q∣p+1)
      ∃ E : Finset ℕ, (∀ q∈E, q.Prime) ∧
        (∑ q∈E, (q:ℝ)⁻¹) ≤ C + (1/10:ℝ)*Real.log j ∧
        ∀ p∈T, Nat.log 2 p=j →
          ((((p+1).primeFactors.erase 2).filter (fun q => (p+1).factorization q=1)) \ E).card ≤ K) →
    ∀ ε : ℝ, 0<ε → ∃ B : ℕ, ∀ n∈W,
      let S := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
      (∑ p∈S.filter (B<·), (p:ℝ)⁻¹) ≤ ε

/-- For the eligible numbers, find a common allowance K and per-interval
exceptional sets covering all but K odd exponent-one factors per successor. -/
def H2 : Prop :=
  ∃ (C : ℝ) (K : ℕ), ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    9 ≤ n.primeFactors.card → 6 ≤ padicValNat 2 n → ∀ j : ℕ, 2≤j →
      let S := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
      let T := S.filter (fun p => ∀ q∈S, ¬ q∣p+1)
      ∃ E : Finset ℕ, (∀ q∈E, q.Prime) ∧
        (∑ q∈E, (q:ℝ)⁻¹) ≤ C + (1/10:ℝ)*Real.log j ∧
        ∀ p∈T, Nat.log 2 p=j →
          ((((p+1).primeFactors.erase 2).filter (fun q => (p+1).factorization q=1)) \ E).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2.H1 := by
  classical
  intro transfer marked
  obtain ⟨C,K,bounds⟩ := marked
  let W := {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 9≤n.primeFactors.card ∧ 6≤padicValNat 2 n}
  have tight := transfer W (fun _ h => h.1) C K (fun n hn => bounds n hn.1 hn.2.1 hn.2.2)
  obtain ⟨B,cut⟩ := tight (Real.log (126/125)) (Real.log_pos (by norm_num))
  exact ⟨B, fun n perfect many two => ratio_bound _ (cut n ⟨perfect,many,two⟩)⟩
end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R2_H2_R2_H1_R1
