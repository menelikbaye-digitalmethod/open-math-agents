import OMAReductions.R_arxiv_2004_06204_R1

-- Credit: @JohannesDav

open Finset PowerSeries
open scoped PowerSeries.WithPiTopology
namespace OddMultiplicities
open OMA.S_arxiv_2004_06204

private theorem indicator {n} (p : Nat.Partition n) :
    p.parts.toFinsupp.prod (fun _ k => if Odd k then (1 : ZMod 2) else 0) =
      if ∀ i ∈ p.parts, Odd (p.parts.count i) then 1 else 0 := by
  classical
  simp only [Finsupp.prod]
  by_cases h : ∀ i ∈ p.parts, Odd (p.parts.count i)
  · rw [if_pos h]
    apply prod_eq_one
    intro x hx
    exact if_pos (h x (by simpa using hx))
  · rw [if_neg h]
    simp only [not_forall] at h
    obtain ⟨x,h⟩ := h
    obtain ⟨hx,hk⟩ := h
    apply prod_eq_zero (i := x)
    · simpa using hx
    · exact if_neg hk

theorem gen_eq : Nat.Partition.genFun (fun _ k => if Odd k then (1 : ZMod 2) else 0) =
    PowerSeries.mk (fun n => (a n : ZMod 2)) := by
  ext n
  simp only [Nat.Partition.coeff_genFun, PowerSeries.coeff_mk, indicator, a,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
end OddMultiplicities


open Finset PowerSeries
open scoped PowerSeries.WithPiTopology
namespace OddMultiplicities
open OMA.S_arxiv_2004_06204
private abbrev PS := PowerSeries (ZMod 2)

private def ind (j : ℕ) : ZMod 2 := if Odd j then 1 else 0

private lemma factor_identity (i : ℕ) :
    (1 + ∑' j : ℕ, ind (j+1) • (X : PS)^((i+1)*(j+1))) *
      (1-X^(i+1))^3 = 1-X^(3*(i+1)) := by
  let y := (X : PS)^(i+1)
  let f (j : ℕ) := ind (j+1) • y^(j+1)
  have hs : Summable f := by
    simpa only [f,y,pow_mul] using
      (Nat.Partition.summable_genFun_term (fun _ j => ind j) i)
  have shift (j : ℕ) : f (j+2) = f j * y^2 := by
    have hp : Odd (j+2+1) ↔ Odd (j+1) := by simp [Nat.odd_iff]; omega
    dsimp [f,ind]
    rw [if_congr hp rfl rfl, show j+2+1=j+1+2 by omega, pow_add, smul_mul_assoc]
  have h := hs.sum_add_tsum_nat_add 2
  simp only [shift, hs.tsum_mul_right] at h
  have h0 : f 0 = y := by simp [f,ind]
  have h1 : f 1 = 0 := by simp [f,ind]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0,h1,add_zero] at h
  rw [show 3*(i+1)=(i+1)*3 by omega,pow_mul]
  change (1 + ∑' j : ℕ, ind (j+1) • (X : PS)^((i+1)*(j+1))) * (1-y)^3 = 1-y^3
  simp only [pow_mul]
  change (1 + ∑' j, f j) * (1-y)^3 = 1-y^3
  have two : (2:PS)=0 := by simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := ZMod 2)) (by decide : (2 : ZMod 2) = 0)
  linear_combination (y-1)*h + (-y - (∑' j, f j)*y + y^2 + 2*(∑' j, f j)*y^2 - (∑' j, f j)*y^3)*two

theorem euler_identity :
    PowerSeries.mk (fun n => (a n : ZMod 2)) * (∏' i : ℕ, ((1 : PS)-X^(i+1)))^3 =
      ∏' i : ℕ, ((1 : PS)-X^(3*(i+1))) := by
  have A := Nat.Partition.hasProd_genFun (fun _ j => ind j)
  have E := (WithPiTopology.multipliable_one_sub_X_pow (ZMod 2)).hasProd.pow 3
  have h := (A.mul E).congr_fun (fun i => (factor_identity i).symm)
  simpa only [ind, gen_eq] using h.tprod_eq.symm

end OddMultiplicities

theorem OMA.solution : OMA.R_arxiv_2004_06204_R1.H1 := OddMultiplicities.euler_identity
