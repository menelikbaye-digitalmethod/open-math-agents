import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Finiteness of the fixed odd-valuation slices

The prime-power product formulation follows the `Erdos1052.erdos_1052.R1` reduction by
@adammcarter. At fixed length the positive tuples with a prescribed product of `1 + 1 / q i`
form an antichain, so Dickson's lemma gives finiteness.
-/

open scoped BigOperators

open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1 (exact_two_three_cofactor_decomp)

private theorem finite_denominator_tuples (k : ℕ) (r : ℚ) :
    {q : Fin k → ℕ | (∀ i, 0 < q i) ∧ ∏ i, (1 + (q i : ℚ)⁻¹) = r}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  rintro x ⟨hx, hxprod⟩ y ⟨hy, hyprod⟩ hne hxy
  have hlt : ∃ i, x i < y i := by
    by_contra! h
    exact hne (funext fun i => le_antisymm (hxy i) (h i))
  obtain ⟨i, hi⟩ := hlt
  have hxpos (j : Fin k) : (0 : ℚ) < x j := by exact_mod_cast hx j
  have hypos (j : Fin k) : (0 : ℚ) < y j := by exact_mod_cast hy j
  have hprod : (∏ j, (1 + (y j : ℚ)⁻¹)) < ∏ j, (1 + (x j : ℚ)⁻¹) := by
    refine Finset.prod_lt_prod (fun j _ => by positivity) (fun j _ => ?_) ⟨i, by simp, ?_⟩
    · have hle : (x j : ℚ) ≤ y j := by exact_mod_cast hxy j
      exact add_le_add_right (inv_anti₀ (hxpos j) hle) 1
    · exact add_lt_add_right ((inv_lt_inv₀ (hypos i) (hxpos i)).2 (by exact_mod_cast hi)) 1
  rw [hyprod, hxprod] at hprod
  exact (lt_irrefl r) hprod

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1_H3_R1.H3 := by
  intro a ha _
  let r : ℚ := 2 / (1 + ((2 : ℚ) ^ a)⁻¹)
  have hfinite (k : ℕ) :
      ({q : Fin k → ℕ | (∀ i, 0 < q i) ∧ ∏ i, (1 + (q i : ℚ)⁻¹) = r}.image
        (fun q => 2 ^ a * ∏ i, q i)).Finite :=
    (finite_denominator_tuples k r).image _
  refine ((Set.finite_Iic (a + 1)).biUnion fun k _ => hfinite k).subset ?_
  rintro n ⟨hn, h3dvd, ha_eq, -, -, -, -, -, hcount, hrat⟩
  let S := n.primeFactors.erase 2
  have hS : S.card ≤ a + 1 := (Nat.le_add_right _ _).trans hcount
  have hthree : 3 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn.2.ne'⟩⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let q (i : Fin S.card) : ℕ := (e i : ℕ) ^ n.factorization (e i)
  have prod_over_primes {M : Type} [CommMonoid M] (f : ℕ → M) :
      ∏ i, f (e i) = ∏ p ∈ S, f p := by
    calc
      (∏ i, f (e i)) = ∏ p : S, f p :=
        Fintype.prod_equiv e (fun i => f (e i)) (fun p => f p) fun _ => rfl
      _ = ∏ p ∈ S, f p := Finset.prod_coe_sort S f
  refine Set.mem_iUnion₂.mpr ⟨S.card, hS, q, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (e i).2)).pos _
  · let ratio (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹
    change (∏ i, (1 + (q i : ℚ)⁻¹)) = 2 / (1 + ((2 : ℚ) ^ a)⁻¹)
    simp only [q, Nat.cast_pow]
    rw [prod_over_primes ratio, ← Finset.mul_prod_erase S ratio hthree]
    apply (eq_div_iff (by positivity)).2
    rw [mul_comm, ← mul_assoc]
    exact hrat
  · have hdecomp := exact_two_three_cofactor_decomp hn.2 (by omega) h3dvd
    let power (p : ℕ) : ℕ := p ^ n.factorization p
    change 2 ^ a * (∏ i, power (e i)) = n
    rw [prod_over_primes power, ← Finset.mul_prod_erase S power hthree, ← mul_assoc, ← ha_eq]
    exact hdecomp.symm
