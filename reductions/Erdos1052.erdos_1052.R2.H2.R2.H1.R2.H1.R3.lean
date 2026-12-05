import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2
import Mathlib

/-!
# Square-overlap budget and a single large seed prime

H1 is an arithmetic consequence of a squarefree support budget. If F*Q
divides c*P, with P squarefree and coprime to c, then gcd(F,Q)^2 divides c.
Every d with d^2 dividing F also divides c. The first statement controls
the full multiplicity of the overlap; the second rules out a repeated
prime factor of F which exceeds the positive core c.

H2 bounds the number of distinct prime factors of the seed 2^a+1 above a
uniform cutoff, under the square-overlap invariant. The parent balance
identity supplies H1 with Q the product of the odd parts of all simple
successors. Two prime factors above the cutoff would contradict H2, while
a repeated large prime contradicts the square-divisor part of H1.

The squarefree-support setup follows the merged sibling R1 by PianothShaveck.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3

def H1 : Prop :=
  ∀ F Q c P : ℕ, Squarefree P → c.Coprime P → F * Q ∣ c * P →
    (Nat.gcd F Q) ^ 2 ∣ c ∧ ∀ d : ℕ, d ^ 2 ∣ F → d ∣ c

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (Nat.gcd (2 ^ a + 1) (∏ q ∈ S, ordCompl[2] (1 + q))) ^ 2 ∣ c →
      ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2.H1 := by
  classical
  intro squareBudget oneLarge c hc powerful
  obtain ⟨B, hB⟩ := oneLarge c hc powerful
  refine ⟨B, ?_⟩
  intro a S b u ha hsize hinterval hS balance p r hp hr pair cp cr
  let P := ∏ q ∈ S, q
  let Q := ∏ q ∈ S, ordCompl[2] (1 + q)
  let F := 2 ^ a + 1
  have hfree : Squarefree P :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun q hq t ht hqt => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hS q hq).1 (hS t ht).1).mpr hqt))
      (fun q hq => (hS q hq).1.squarefree)
  have hcop : c.Coprime P := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply ((hS q hq).1.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    exact (hS q hq).2 (hd.trans (dvd_mul_left c (2 ^ a)))
  have hbudget : F * Q ∣ c * P :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S balance
  have invariant := squareBudget F Q c P hfree hcop hbudget
  have bound := hB a S ha hsize hinterval hS balance invariant.1
  by_cases heq : p = r
  · subst r
    have hd : p ∣ c := invariant.2 p (by simpa only [pow_two] using pair)
    exact False.elim (cp.not_ge (Nat.le_of_dvd hc.pos hd))
  by_contra hsmall
  have hpB : B < p := by omega
  have hrB : B < r := by omega
  let T := F.primeFactors.filter (fun q => B < q)
  have hpF : p ∣ F := (dvd_mul_right p r).trans pair
  have hrF : r ∣ F := (dvd_mul_left r p).trans pair
  have hpT : p ∈ T := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp, hpF, by dsimp [F]; positivity⟩, hpB⟩
  have hrT : r ∈ T := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hr, hrF, by dsimp [F]; positivity⟩, hrB⟩
  have hpair : ({p, r} : Finset ℕ) ⊆ T := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact hpT
    · exact hrT
  have hcard := Finset.card_le_card hpair
  have htwo : ({p, r} : Finset ℕ).card = 2 := by simp [heq]
  change T.card ≤ 1 at bound
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3
