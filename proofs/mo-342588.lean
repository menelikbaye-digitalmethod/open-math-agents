import OMAStatements.S_mo_342588
import Mathlib
open OMA.S_mo_342588
variable {G H : Type*} [Group G] [DecidableEq G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private theorem sep (x y : Op (K G H)) (h : ∀ i j v, entry x i j v = entry y i j v) : x = y := by
  apply ContinuousLinearMap.ext
  intro f
  have he (j : G) : x (lp.single 2 j (f j)) = y (lp.single 2 j (f j)) := lp.ext (funext (fun i => h i j (f j)))
  have hx : HasSum (fun j => x (lp.single 2 j (f j))) (x f) :=
    (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f).map x.toAddMonoidHom x.continuous
  have hy : HasSum (fun j => y (lp.single 2 j (f j))) (y f) :=
    (lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) f).map y.toAddMonoidHom y.continuous
  rw [← funext he] at hy
  exact hx.unique hy
theorem OMA.solution : type_of% @OMA.S_mo_342588.main := by
  intro G H _ _ _ _ _ M α d u hd hu
  dsimp only
  have ds a j (v : H) : d a (lp.single 2 j v) = lp.single 2 j (((α j⁻¹ a : M.toStarSubalgebra) : Op H) v) := by
    apply lp.ext; funext i; rw [hd]; by_cases e : i = j
    · subst i; simp [lp.single_apply]
    · simp [lp.single_apply, Pi.single_apply, e, Ne.symm e]
  have us h j (v : H) : u h (lp.single 2 j v) = lp.single 2 (h*j) v := by
    apply lp.ext; funext i; rw [hu]; by_cases e : i = h*j
    · subst i; simp [lp.single_apply]
    · have ne : h⁻¹*i ≠ j := by intro q; apply e; rw [← q]; group
      simp [lp.single_apply, Pi.single_apply, e, ne, Ne.symm e, Ne.symm ne]
  constructor
  · ext x; constructor
    · rintro ⟨hc,hp⟩; refine ⟨hp, ?_⟩; intro a i j v
      have eq := congrArg (fun t : Op (K G H) => entry t i j v) (hc (d a) ⟨a,rfl⟩)
      simpa [entry, mul_apply_eq_comp, hd, ds] using eq
    · rintro ⟨hp,h⟩; refine ⟨?_,hp⟩; rintro _ ⟨a,rfl⟩; apply sep; intro i j v
      simpa [entry, mul_apply_eq_comp, hd, ds] using h a i j v
  · have e : C (C (C (Set.range u))) = C (Set.range u) := Set.centralizer_centralizer_centralizer _
    rw [e]; ext x; constructor
    · rintro ⟨hc,hp⟩; refine ⟨hp, ?_⟩; intro a i j v
      have eq := congrArg (fun t : Op (K G H) => entry t (a*i) j v) (hc (u a) ⟨a,rfl⟩)
      simpa [entry, mul_apply_eq_comp, hu, us] using eq.symm
    · rintro ⟨hp,h⟩; refine ⟨?_,hp⟩; rintro _ ⟨a,rfl⟩; apply sep; intro i j v
      simpa [entry, mul_apply_eq_comp, hu, us] using (h a (a⁻¹*i) j v).symm
