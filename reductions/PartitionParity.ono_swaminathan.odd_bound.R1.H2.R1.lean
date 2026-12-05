import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
Ono, *Parity of the partition function*, Lemma 3.4 and §3.4
(https://uva.theopenscholar.com/files/ken-ono/files/126.pdf).
Ono–Swaminathan, Proposition 7 (https://arxiv.org/abs/2509.09553v4).
Modulo two, E₄³ has expansion 1, so Δ^h H(j) is the reversed monic
class polynomial evaluated at Δ. Its constant term is 1.
-/

namespace OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H2_R1

open Finset Nat NumberField PowerSeries
open scoped PowerSeries MatrixGroups

/-- Ono's holomorphic lift after clearing the CM poles. -/
def H1 : Prop := ∀ D : ℕ, 1 < D → Squarefree D → D % 24 = 23 →
    ∀ [Fact (Irreducible (Polynomial.X^2 + Polynomial.C (D : ℚ)))],
    let h := classNumber (AdjoinRoot (Polynomial.X^2 + Polynomial.C (D : ℚ)))
    let δ : (ZMod 2)⟦X⟧ := X * (pentagonalSeries (ZMod 2))^24
    let F : (ZMod 2)⟦X⟧ := mk fun n ↦ ∑ m ∈ n.divisors,
      if m.Coprime 6 ∧ (n/m).Coprime D then (partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0
    ∃ (P : Polynomial (ZMod 2))
      (g : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ((12*h+2 : ℕ) : ℤ))
      (b : ℕ → ℤ), P.Monic ∧ P.natDegree = h ∧
      (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n = (b n : ℂ)) ∧
      (∑ i ∈ range (h+1), C (P.coeff i) * δ^(h-i)) * F = mk (fun n ↦ (b n : ZMod 2))

/-- The mod-two Sturm bound at level 6 for the weights occurring in the lift.
The index is 12, so the inclusive cutoff is precisely the weight. -/
def H2 : Prop := ∀ (h : ℕ)
    (g : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ((12*h+2 : ℕ) : ℤ))
    (b : ℕ → ℤ), (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n = (b n : ℂ)) →
    (∀ n ≤ 12*h+2, (b n : ZMod 2) = 0) → ∀ n, (b n : ZMod 2) = 0

private theorem reverse_unit {R : Type*} [CommRing R] {P : Polynomial R} (hp : P.Monic)
    (δ : R⟦X⟧) (hδ : constantCoeff δ = 0) :
    IsUnit (∑ i ∈ range (P.natDegree+1), C (P.coeff i) * δ^(P.natDegree-i)) := by
  apply isUnit_iff_constantCoeff.mpr
  rw [sum_range_succ, map_add, map_sum]
  simp only [map_mul, constantCoeff_C, map_pow, hδ, Nat.sub_self, pow_zero,
    mul_one, hp.coeff_natDegree]
  have hz : (∑ i ∈ range P.natDegree, P.coeff i * (0:R)^(P.natDegree-i)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hlt := mem_range.mp hi
    simp [zero_pow (by omega : P.natDegree - i ≠ 0)]
  simpa only [hz, zero_add] using (isUnit_one : IsUnit (1:R))

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1.H2 := by
  intro lift sturm D hD hsq hmod hI
  let _ := hI
  let h := classNumber (AdjoinRoot (Polynomial.X^2 + Polynomial.C (D : ℚ)))
  let δ : (ZMod 2)⟦X⟧ := X * (pentagonalSeries (ZMod 2))^24
  let F : (ZMod 2)⟦X⟧ := mk fun n ↦ ∑ m ∈ n.divisors,
    if m.Coprime 6 ∧ (n/m).Coprime D then (partitionNumber ((D*m^2+1)/24) : ZMod 2) else 0
  obtain ⟨P,g,b,hP,hdeg,hq,heq⟩ := lift D hD hsq hmod
  let U := ∑ i ∈ range (h+1), C (P.coeff i) * δ^(h-i)
  have hu : IsUnit U := by
    change IsUnit (∑ i ∈ range (h+1), C (P.coeff i) * δ^(h-i))
    change P.natDegree = h at hdeg
    rw [← hdeg]
    exact reverse_unit hP δ (by simp [δ])
  change U * F = mk (fun n ↦ (b n : ZMod 2)) at heq
  dsimp only
  intro hz n
  have hf : (X : (ZMod 2)⟦X⟧)^(12*h+2+1) ∣ F := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    simpa only [F, coeff_mk] using hz j (Nat.lt_succ_iff.mp hj)
  have hg := hu.dvd_mul_left.mpr hf
  rw [heq, X_pow_dvd_iff] at hg
  have hall := sturm h g b hq (fun j hj ↦ by simpa only [coeff_mk] using hg j (Nat.lt_succ_of_le hj))
  have hzero : mk (fun j ↦ (b j : ZMod 2)) = 0 := by ext j; simpa only [coeff_mk, map_zero] using hall j
  have hF : F = 0 := hu.mul_left_cancel ((heq.trans hzero).trans (mul_zero _).symm)
  simpa only [F, coeff_mk, map_zero] using congrArg (coeff (R := ZMod 2) n) hF

end OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H2_R1
