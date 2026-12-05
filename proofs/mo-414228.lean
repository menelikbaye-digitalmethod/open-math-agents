import OMAStatements.S_mo_414228

namespace OMA.S_mo_414228
open Finset MvPolynomial

private theorem prod_mono {ι σ : Type*} (s : Finset ι) (f : ι → σ →₀ ℕ) :
    (∏ i ∈ s, (monomial (f i) 1 : MvPolynomial σ ℕ)) = monomial (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, monomial_mul, mul_one]

private theorem slot_mono {n : ℕ} (e : PairIndex n) (m : ℕ) :
    (X e.1.1 * X e.1.2 : MvPolynomial (Fin n) ℕ)^m = monomial (edgeDegrees e m) 1 := by
  induction m with
  | zero => simp [edgeDegrees]
  | succ m ih =>
    rw [pow_succ, ih]
    simp only [X, monomial_mul, mul_one]
    apply congrArg (fun x : Fin n →₀ ℕ => (monomial x 1 : MvPolynomial (Fin n) ℕ))
    ext i
    simp only [edgeDegrees, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i <;> simp [h1,h2] <;> omega

private theorem degree_apply (n d : ℕ) (v : Fin n) : regularDegree n d v = d := by
  classical
  rw [regularDegree, Finsupp.finsetSum_apply, sum_eq_single_of_mem v (mem_univ _)]
  · simp
  · intro i _ hi
    simp [Finsupp.single_apply, hi]

end OMA.S_mo_414228

open OMA.S_mo_414228 Finset MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_414228.main := by
  classical
  intro n d c
  let w (a : PairIndex n → Fin (d+1)) := ∑ i : PairIndex n, edgeDegrees i (a i).val
  have hdegree (a : PairIndex n → Fin (d+1)) :
      w a = regularDegree n d ↔ ∀ v, w a v = d := by
    constructor
    · intro h v
      rw [h, degree_apply]
    · intro h
      ext v
      rw [degree_apply, h]
  have hcoeff : coeff (regularDegree n d) (slots n d) = Nat.card (RegPseudograph n d) := by
    unfold slots
    simp_rw [slot_mono]
    rw [Fintype.prod_sum]
    simp_rw [prod_mono, coeff_sum, coeff_monomial]
    change (∑ a : PairIndex n → Fin (d+1), if w a = regularDegree n d then 1 else 0) = _
    simp_rw [hdegree]
    rw [← Finset.card_filter]
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype (fun a : PairIndex n → Fin (d+1) => ∀ v, w a v = d)).symm
  rw [hcoeff, Nat.card_prod, Nat.card_fun]
  simp only [Nat.card_fin]
  exact Nat.mul_comm _ _
