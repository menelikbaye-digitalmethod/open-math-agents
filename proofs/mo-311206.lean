import OMAStatements.S_mo_311206
import Mathlib
open MvPolynomial
private theorem box {K : Type*} [Field K] {n d : ℕ} (S : Finset (Fin n → K))
    (h : S.card < (d+1)^n) : ∃ P : MvPolynomial (Fin n) K, P ≠ 0 ∧
    P.totalDegree ≤ n*d ∧ ∀ x ∈ S, eval x P = 0 := by
  classical
  let I := Fin n → Fin (d+1)
  let a (u : I) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (u i : ℕ))
  let m (u : I) : MvPolynomial (Fin n) K := monomial (a u) 1
  let v (u : I) (s : S) : K := eval s.val (m u)
  have hl : ¬ LinearIndependent K v := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    exact not_le_of_gt h (by simpa [I] using hc)
  rw [Fintype.linearIndependent_iff] at hl
  push Not at hl
  obtain ⟨c,hc,i,hi⟩ := hl
  let P := ∑ j, c j • m j
  refine ⟨P, ?_, ?_, ?_⟩
  · intro hz
    have ha : Function.Injective a := by
      intro j k hh
      funext t
      exact Fin.ext (DFunLike.congr_fun hh t)
    have hm := (MvPolynomial.basisMonomials (Fin n) K).linearIndependent.comp a ha
    exact hi ((Fintype.linearIndependent_iff.mp hm) c hz i)
  · apply (totalDegree_finset_sum _ _).trans
    apply Finset.sup_le
    intro j _
    apply (totalDegree_smul_le _ _).trans
    apply (totalDegree_monomial_le (a j) (1 : K)).trans
    rw [Finsupp.sum_fintype _ _ (by simp)]
    calc
      _ ≤ ∑ _k : Fin n, d := Finset.sum_le_sum fun k _ => Nat.le_of_lt_succ (j k).isLt
      _ = _ := by simp
  · intro x hx
    have hv := congrFun hc (⟨x,hx⟩ : S)
    simpa [P, v, smul_eq_C_mul] using hv

theorem OMA.solution : type_of% @OMA.S_mo_311206.main := by
  intro K _ n _ S T hsub d e hd he
  obtain ⟨A,hA,bA,zA⟩ := box S hd
  obtain ⟨B,hB,bB,zB⟩ := box T he
  refine ⟨A*B, mul_ne_zero hA hB, ?_, ?_, ?_⟩
  · rw [Nat.mul_add]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add bA bB)
  · intro x hx
    simp [zA x hx]
  · intro x hx i
    simp [zA x (hsub hx), zB x hx, Derivation.leibniz]
