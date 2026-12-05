import OMAStatements.S_mo_376856
import Mathlib
open OMA.S_mo_376856
private def line {K : Type} [Field K] (t : K) : V K := ![1,0,1,t,1]
private theorem good {K : Type} [Field K] (t : K) (ht : t ≠ 0) : line t ∈ S := by
  intro s hs
  refine ⟨s,(1-s)/t,0,1,by simpa using hs,?_⟩
  funext i
  fin_cases i <;> simp [act,line,ht]
private theorem bad {K : Type} [Field K] [Infinite K] : line (0 : K) ∉ S := by
  classical
  intro h
  obtain ⟨s,_,hs⟩ := (Set.infinite_univ (α := K)).exists_notMem_finset {0,1}
  have h0 : s ≠ 0 := fun e => hs (by simp [e])
  have h1 : s ≠ 1 := fun e => hs (by simp [e])
  obtain ⟨a,b,c,d,_,e⟩ := h s h0
  have A := congrFun e 0
  have B := congrFun e 2
  have C := congrFun e 4
  simp [act,line] at A B C
  rw [C,A] at B
  exact h1 (mul_left_cancel₀ h0 (show s*s=s*1 by simpa using B))
theorem OMA.solution : type_of% @OMA.S_mo_376856.main := by
  intro K _ _ p _ _
  have nc : ¬ ∃ F, S (K := K) = zeros F := by
    rintro ⟨F,hF⟩
    apply bad (K := K)
    rw [hF]
    intro f hf
    let coords : Fin 5 → Polynomial K := ![1,0,1,Polynomial.X,1]
    let q := (MvPolynomial.eval₂Hom Polynomial.C coords) f
    have ev (t : K) : q.eval t = MvPolynomial.eval (line t) f := by
      change ((Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C coords)) f = _
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [coords,line]
    have hz : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply (Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))).mono
      intro t ht
      have hg := good t ht.2
      rw [hF] at hg
      exact (ev t).trans (hg f hf)
    rw [← ev, hz, Polynomial.eval_zero]
  exact ⟨fun h => nc ⟨_,h⟩, nc⟩
