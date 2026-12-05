import OMAStatements.S_oeis_a309906
import Mathlib

/-!
Normalize the cyclotomic factors on an arithmetic progression, separating
the fixed contribution from the remaining factors. If those factors are
simultaneously prime, coprimality gives the asserted divisor count.
-/

namespace OMA.R_oeis_a309906_R1

open Finset Polynomial OMA.S_oeis_a309906

private theorem count_mul_prod (c : ℕ) (S : Finset ℕ) (f : ℕ → ℕ)
    (hPrime : ∀ d ∈ S, (f d).Prime)
    (hFixed : ∀ d ∈ S, c.Coprime (f d))
    (hPair : ∀ d ∈ S, ∀ e ∈ S, d ≠ e → (f d).Coprime (f e)) :
    (c * ∏ d ∈ S, f d).divisors.card = c.divisors.card * 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert d S hd ih =>
    have hdP := hPrime d (mem_insert_self d S)
    have hdc : (f d).Coprime c := (hFixed d (mem_insert_self d S)).symm
    have hdS : (f d).Coprime (∏ e ∈ S, f e) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro e he
      exact hPair d (mem_insert_self d S) e (mem_insert_of_mem he)
        (fun heq => hd (heq ▸ he))
    have hcop : (f d).Coprime (c * ∏ e ∈ S, f e) := hdc.mul_right hdS
    have htwo : (f d).divisors.card = 2 := by
      rw [hdP.divisors]
      simp [show (1 : ℕ) ≠ f d from hdP.ne_one.symm]
    have hrest := ih (fun e he => hPrime e (mem_insert_of_mem he))
      (fun e he => hFixed e (mem_insert_of_mem he))
      (fun e he j hj => hPair e (mem_insert_of_mem he) j (mem_insert_of_mem hj))
    rw [prod_insert hd, card_insert_of_notMem hd,
      show c * (f d * ∏ e ∈ S, f e) = f d * (c * ∏ e ∈ S, f e) by ac_rfl,
      hcop.card_divisors_mul, htwo, hrest, pow_succ]
    ring

/-- Normalize the cyclotomic factors on an admissible arithmetic progression. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃ a M : ℕ, ∃ F : ℕ → ℤ[X], 0 < M ∧
      (∀ d ∈ n.divisors, Irreducible ((F d).map (Int.castRingHom ℚ)) ∧
        0 < (F d).leadingCoeff) ∧
      (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ a + M * t ∧
        ∀ d ∈ n.divisors, ¬ (q : ℤ) ∣ (F d).eval (t : ℤ)) ∧
      ∀ t : ℕ,
        let v := fun d => ((F d).eval (t : ℤ)).toNat
        (a + M * t) ^ n - 1 = fixedPart n * ∏ d ∈ n.divisors, v d ∧
        (∀ d ∈ n.divisors, (fixedPart n).Coprime (v d)) ∧
        (∀ d ∈ n.divisors, ∀ e ∈ n.divisors, d ≠ e → (v d).Coprime (v e))

/-- The prime-tuple assertion for the admissible normalized polynomial family. -/
def H2 : Prop :=
  ∀ (n a M : ℕ) (F : ℕ → ℤ[X]), 0 < n → 0 < M →
    (∀ d ∈ n.divisors, Irreducible ((F d).map (Int.castRingHom ℚ)) ∧
      0 < (F d).leadingCoeff) →
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ¬ q ∣ a + M * t ∧
      ∀ d ∈ n.divisors, ¬ (q : ℤ) ∣ (F d).eval (t : ℤ)) →
    (∀ t : ℕ, (a + M * t) ^ n - 1 =
      fixedPart n * ∏ d ∈ n.divisors, ((F d).eval (t : ℤ)).toNat) →
    ∀ B : ℕ, ∃ t : ℕ, B < t ∧ (a + M * t).Prime ∧
      ∀ d ∈ n.divisors, ((F d).eval (t : ℤ)).toNat.Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309906.main := by
  intro hNormalize hPrimes n hn
  obtain ⟨a, M, F, hM, hIrr, hLocal, hData⟩ := hNormalize n hn
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hp, hFt⟩ := hPrimes n a M F hn hM hIrr hLocal
    (fun k => (hData k).1) B
  obtain ⟨hProd, hFixed, hPair⟩ := hData t
  refine ⟨a + M * t, ⟨hp, ?_⟩, ?_⟩
  · rw [hProd]
    exact count_mul_prod _ _ _ hFt hFixed hPair
  · have hle : t ≤ M * t := by simpa using (Nat.mul_le_mul_right t (show 1 ≤ M by omega))
    omega

end OMA.R_oeis_a309906_R1
