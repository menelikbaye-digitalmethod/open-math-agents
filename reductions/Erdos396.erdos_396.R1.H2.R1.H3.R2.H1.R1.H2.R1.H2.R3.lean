import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1
import Mathlib

/-!
A polynomial certificate for the aligned endpoint search of @weed1231.
Schinzel's hypothesis H supplies one common evaluation where every candidate
is prime. The arithmetic certificate is uniform over all sufficiently large
parameters and asks for a second-level carry even at composite candidates.
A product over distinct numerical values controls prime-power multiplicities.
-/

-- Credit: @kaleidoKurt

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3

open Polynomial Finset

private theorem distinct_prime_product {U : Finset ℕ} (hu : ∀ u ∈ U, u.Prime) (p : ℕ) :
    (U.prod id).factorization p = if p ∈ U then 1 else 0 := by
  rw [Nat.factorization_prod_apply (g := id) (fun u hu' => (hu u hu').ne_zero)]
  calc
    ∑ u ∈ U, u.factorization p = ∑ u ∈ U, (if u = p then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro u h
      rw [(hu u h).factorization]
      by_cases heq : u = p <;> simp [heq]
    _ = _ := by simp

private theorem valuation_eq_carries {n p : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p =
      ((Finset.Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul,Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  congr 1
  ext x
  simp only [mem_filter,mem_Ico]
  omega

private theorem level_two {n p : ℕ} (hp : p.Prime) (hc : p^2 ≤ 2*(n%p^2)) :
    1 ≤ ((Finset.Ico 1 (Nat.log p (2*n)+1)).filter fun j => p^j ≤ 2*(n%p^j)).card := by
  apply Finset.card_pos.mpr
  refine ⟨2,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by decide,?_⟩,hc⟩⟩
  apply Nat.lt_succ_of_le
  apply Nat.le_log_of_pow_le hp.one_lt
  have := Nat.mod_le n (p^2)
  omega

/-- The catalogue statement of Schinzel's hypothesis H. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →
    Infinite {t : ℕ | ∀ f ∈ fs, (f.eval (t : ℤ)).natAbs.Prime}

/-- An admissible family covers the descending product up to a fixed integer.
Fixed prime divisors of that integer have a bounded target. Every distinct
candidate exceeds the fixed integer and numerically carries at level two. -/
def H2 : Prop :=
  ∀ L d : ℕ, 19 ≤ L → 0 < d → ∃ E : ℤ[X], ∃ fs : Finset ℤ[X], ∃ K T : ℕ,
    0 < E.natDegree ∧ 0 < K ∧ (∀ f ∈ fs, BunyakovskyCondition f) ∧ SchinzelCondition fs ∧
    ∀ t ≥ T, let n := (E.eval (t : ℤ)).natAbs
             let U := fs.image (fun f => (f.eval (t : ℤ)).natAbs)
             L ≤ n ∧ d ∣ n+1 ∧ n.descFactorial L ∣ K * U.prod id ∧
             (∀ p ∈ K.primeFactors, L < p → K.factorization p ≤ n.centralBinom.factorization p) ∧
             ∀ u ∈ U, K < u ∧ u^2 ≤ 2*(n%u^2)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1.H2 := by
  classical
  intro primes cert k hk _
  let L := k+2
  let d := L.factorial * ∏ p ∈ (Finset.Ioc (L/2) L).filter Nat.Prime, p
  have hd : 0<d := by
    apply Nat.mul_pos (Nat.factorial_pos L)
    exact Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos)
  obtain ⟨E,fs,K,T,_,hK,hfs,hadm,data⟩ := cert L d (by dsimp [L]; omega) hd
  obtain ⟨t,hprime,ht⟩ := (Set.infinite_coe_iff.mp (primes fs hfs hadm)).exists_gt T
  let n := (E.eval (t:ℤ)).natAbs
  let U := fs.image (fun f => (f.eval (t:ℤ)).natAbs)
  obtain ⟨hn,halign,hcover,hfixed,hcarry⟩ := data t ht.le
  have hu : ∀ u ∈ U, u.Prime := by
    intro u h
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    exact hprime f hf
  have hU : U.prod id ≠ 0 := (Finset.prod_pos (fun u h => (hu u h).pos)).ne'
  refine ⟨n,hn,halign,?_⟩
  intro i hi p hp hlarge hit
  change i < L at hi
  change L < p at hlarge
  have hw : n-i ∣ n.descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun j => n-j) (Finset.mem_range.mpr hi)
  have hx : n-i ≠ 0 := by omega
  have hval := (Nat.factorization_le_iff_dvd hx (Nat.mul_ne_zero hK.ne' hU)).mpr
    (hw.trans hcover) p
  rw [Nat.factorization_mul hK.ne' hU,Finsupp.add_apply,distinct_prime_product hu] at hval
  by_cases hdiv : p ∣ K
  · have hle := Nat.le_of_dvd hK hdiv
    have hnot : p ∉ U := fun h => (Nat.not_lt_of_ge hle) (hcarry p h).1
    rw [if_neg hnot,add_zero] at hval
    have hs := hfixed p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,hK.ne'⟩) hlarge
    exact hval.trans (hs.trans_eq (valuation_eq_carries hp))
  · rw [Nat.factorization_eq_zero_of_not_dvd hdiv,zero_add] at hval
    have hm : p ∈ U := by
      by_contra h
      rw [if_neg h] at hval
      have := hp.factorization_pos_of_dvd hx hit
      omega
    rw [if_pos hm] at hval
    exact hval.trans (level_two hp (hcarry p hm).2)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R3
