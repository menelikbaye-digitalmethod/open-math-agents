import OMAStatements.S_mo_225190
import Mathlib
open OMA.S_mo_225190
private theorem axisInf (b d : ℂ) : (sectionSet 0 b 0 d).Infinite := by
  apply Set.Infinite.mono (s := Set.range (fun x : ℂ => (x,(0:ℂ))))
  · rintro _ ⟨x,rfl⟩; simp [sectionSet]
  · exact Set.infinite_range_of_injective (fun _ _ h => congrArg Prod.fst h)
private theorem onAxis (p : ℂ × ℂ) : p ∈ sectionSet 0 0 0 0 ↔ p.2 = 0 := by simp_all [P, sectionSet, vanishes, irred]
private noncomputable def res (f : P) : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X,0] f
private theorem evres (f : P) (x : ℂ) : (res f).eval x = MvPolynomial.eval ![x,0] f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [res]
  | add f g hf hg => simpa [res] using congrArg₂ (· + ·) hf hg
  | mul_X f i hf => fin_cases i <;> simp_all [res]
private theorem vanishres (f : P) : vanishes (sectionSet 0 0 0 0) f ↔ res f = 0 := by
  constructor
  · intro h; apply Polynomial.funext; intro x; simpa [evres] using h (x,0) ((onAxis _).2 rfl)
  · rintro h ⟨x,y⟩ hp; obtain rfl : y = 0 := (onAxis _).1 hp; simpa [← evres,h]
private theorem finiteC (a b c d : ℂ) (hc : c ≠ 0) : (sectionSet a b c d).Finite := by
  let f : Polynomial ℂ := Polynomial.X^3 - Polynomial.C (a+d)*Polynomial.X^2 + Polynomial.C (a*d-b*c)*Polynomial.X
  have hf : f ≠ 0 := by
    intro h; have := congrArg (fun p : Polynomial ℂ => p.coeff 3) h
    simp [f,Polynomial.coeff_X_pow,Polynomial.coeff_C_mul,add_mul] at this
  apply Set.Finite.subset ((f.roots.toFinset.finite_toSet).image (fun y => ((y^2-d*y)/c,y)))
  rintro ⟨x,y⟩ ⟨h,j⟩; change x*y = a*x+b*y at h; change y^2=c*x+d*y at j
  refine ⟨y, ?_, Prod.ext ((div_eq_iff hc).2 (by linear_combination j)) rfl⟩
  simp only [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots hf,Polynomial.IsRoot,f,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
  linear_combination c*h + (y-a)*j

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225190.main) := by
  intro H
  have irr : irred (sectionSet 0 0 0 0) := by
    refine ⟨⟨(0,0),(onAxis _).2 rfl⟩,fun f g h => ?_⟩
    rw [vanishres,vanishres]; apply eq_zero_or_eq_zero_of_mul_eq_zero
    simpa [res] using (vanishres _).1 h
  obtain ⟨a,b,c,d,hi,hn,hr⟩ := H ⟨0,0,0,0,axisInf 0 0,irr⟩ (MvPolynomial.X 1 * MvPolynomial.X 3) ⟨0,1,0,1,axisInf 1 1,by simp⟩
  simp at hn
  have hc : c = 0 := by by_contra h; exact hi (finiteC _ _ _ _ h)
  subst c
  have split (p) (hp : p ∈ sectionSet a b 0 d) : p.2 = 0 ∨ p.2 = d := by
    have h := hp.2; change p.2^2=0*p.1+d*p.2 at h
    have : p.2*(p.2-d)=0 := by linear_combination h
    simpa [sub_eq_zero] using mul_eq_zero.mp this
  have dich := hr.2 (MvPolynomial.X 1) (MvPolynomial.X 1 - MvPolynomial.C d) (by
    intro p hp; rcases split p hp with h|h <;> simp [h])
  rcases dich with h|h
  · by_cases e : a = d
    · apply hi; apply (Set.finite_singleton ((0,0):ℂ × ℂ)).subset
      intro p hp; have hy := h p hp; simp at hy; have hx := hp.1; change p.1*p.2=a*p.1+b*p.2 at hx; simp [hy,e] at hx; exact Prod.ext (hx.resolve_left hn.2) hy
    · have hp : (b*d/(d-a),d) ∈ sectionSet a b 0 d := by
        constructor <;> dsimp <;> field_simp [sub_ne_zero.mpr (Ne.symm e)] <;> ring
      have := h _ hp; simp [hn.2] at this
  · have hp : ((0,0):ℂ × ℂ) ∈ sectionSet a b 0 d := by simp [sectionSet]
    have := h _ hp; simp [hn.2] at this
