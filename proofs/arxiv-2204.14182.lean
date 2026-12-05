import OMAStatements.S_arxiv_2204_14182

open OMA.S_arxiv_2204_14182

namespace DualFrobenius

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

private theorem tr (a : A) (f : Module.Dual k A) (x : A) :
    rightTranslateDual a f x = f (x*a) := rfl

private def orbit (e : Module.Dual k A) : A →ₗ[k] Module.Dual k A where
  toFun a := rightTranslateDual a e
  map_add' a b := by ext x; simp [tr, mul_add]
  map_smul' c a := by ext x; simp [tr, mul_smul_comm]

private def product (T : Module.Dual k A →ₗ[k] A) : DualProduct k A where
  toFun f := (orbit f).comp T
  map_add' f g := by ext h x; rfl
  map_smul' c f := by ext h x; rfl

private theorem ev (T : Module.Dual k A →ₗ[k] A) (f g : Module.Dual k A) (x : A) :
    product T f g x = f (x * T g) := rfl

private theorem product_ne (T : Module.Dual k A →ₗ[k] A) (g : Module.Dual k A)
    (hg : T g ≠ 0) : product T ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero k hg
  intro hz
  have hh := congrArg (fun m : DualProduct k A => m f g 1) hz
  exact hf (by simpa [ev] using hh)

private theorem compat (T : Module.Dual k A →ₗ[k] A)
    (hT : ∀ a f, T (rightTranslateDual a f) = a * T f) : Compatible (product T) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    ext x
    change f ((x*T h)*T g) = f (x*T (rightTranslateDual (T h) g))
    rw [hT, mul_assoc]
  · intro f g a x
    change f ((a*x)*T g) = f (a*(x*T g))
    rw [mul_assoc]
  · intro f g a x
    simp only [ev, hT, mul_assoc]

private theorem from_counit (T : Module.Dual k A →ₗ[k] A)
    (hT : ∀ a f, T (rightTranslateDual a f) = a * T f) (hu : Counital (product T)) :
    Frobenius k A := by
  obtain ⟨e,he⟩ := hu
  have one : T e = 1 := by
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro f
    have hh := congrArg (fun z : Module.Dual k A => z 1) (he f).2
    simpa [ev, map_sub, sub_eq_zero] using hh
  refine ⟨e, ?_, fun g => ⟨T g, (he g).1⟩⟩
  intro a b h
  simpa [hT, one] using congrArg T h

private def dualModule : Module A (Module.Dual k A) where
  smul := rightTranslateDual
  one_smul f := by ext x; change f (x*1) = f x; rw [mul_one]
  mul_smul a b f := by ext x; change f (x*(a*b)) = f ((x*a)*b); rw [mul_assoc]
  smul_zero a := by ext x; rfl
  smul_add a f g := by ext x; rfl
  zero_smul f := by ext x; change f (x*0) = 0; rw [mul_zero, map_zero]
  add_smul a b f := by ext x; change f (x*(a+b)) = f (x*a) + f (x*b); rw [mul_add,map_add]

private theorem nonzeroMap [Nontrivial A] [FiniteDimensional k A]
    (hI : Module.Injective A A) :
    ∃ T : Module.Dual k A →ₗ[k] A, (∃ g, T g ≠ 0) ∧
      ∀ a f, T (rightTranslateDual a f) = a * T f := by
  classical
  letI : Module A (Module.Dual k A) := dualModule
  let b := Module.finBasis k A
  let n := Module.finrank k A
  let V := Fin n → Module.Dual k A
  let i : A →ₗ[A] V :=
    { toFun := fun a j => rightTranslateDual a (b.coord j)
      map_add' := fun a c => by
        ext j x
        change b.coord j (x*(a+c)) = b.coord j (x*a) + b.coord j (x*c)
        rw [mul_add, map_add]
      map_smul' := fun a c => by
        funext j
        ext x
        change b.coord j (x*(a*c)) = b.coord j ((x*a)*c)
        rw [mul_assoc] }
  have hi : Function.Injective i := by
    intro a c h
    apply b.repr.injective
    ext j
    have z := congrArg (fun v : V => v j 1) h
    simpa [i, tr] using z
  obtain ⟨p,hp⟩ := hI.out i hi (LinearMap.id : A →ₗ[A] A)
  let single := fun j : Fin n => LinearMap.single A (fun _ : Fin n => Module.Dual k A) j
  have ex : ∃ (j : Fin n) (g : Module.Dual k A), p (single j g) ≠ 0 := by
    by_contra! h
    have hz : p (i 1) = 0 := by
      calc
        p (i 1) = p (∑ j, single j (i 1 j)) := by
          congr 1
          exact (LinearMap.sum_single_apply (φ := fun _ : Fin n => Module.Dual k A) (i 1)).symm
        _ = 0 := by simp [map_sum, h]
    exact one_ne_zero ((hp 1).symm.trans hz)
  obtain ⟨j,g,hg⟩ := ex
  let t := p.comp (single j)
  have eqv (a : A) (f : Module.Dual k A) : t (rightTranslateDual a f) = a * t f := t.map_smul a f
  let T : Module.Dual k A →ₗ[k] A :=
    { toFun := t
      map_add' := t.map_add
      map_smul' := fun c f => by
        have ha : rightTranslateDual (algebraMap k A c) f = c • f := by
          ext x
          change f (x*algebraMap k A c) = c • f x
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_smul]
        change t (c • f) = c • t f
        rw [← ha, eqv, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] }
  exact ⟨T,⟨g,hg⟩,eqv⟩

private theorem inFrobeniusCase [Nontrivial A] (hf : Frobenius k A) :
    ∃ m : DualProduct k A, m ≠ 0 ∧ Compatible m ∧ Counital m := by
  classical
  obtain ⟨e,he⟩ := hf
  let U := LinearEquiv.ofBijective (orbit e) he
  let T := U.symm.toLinearMap
  have inv (f : Module.Dual k A) : rightTranslateDual (T f) e = f := U.apply_symm_apply f
  have unit : T e = 1 := by
    apply U.injective
    change rightTranslateDual (T e) e = rightTranslateDual 1 e
    rw [inv]
    ext x
    simp [tr]
  have eqv (a : A) (f : Module.Dual k A) : T (rightTranslateDual a f) = a*T f := by
    apply U.injective
    change rightTranslateDual (T (rightTranslateDual a f)) e = rightTranslateDual (a*T f) e
    rw [inv]
    ext x
    have h := congrArg (fun z : Module.Dual k A => z (x*a)) (inv f)
    simpa [tr, mul_assoc] using h.symm
  refine ⟨product T, product_ne T e (by rw [unit]; exact one_ne_zero), compat T eqv, e, ?_⟩
  intro f
  refine ⟨inv f, ?_⟩
  ext x
  simp [ev, unit]

end DualFrobenius

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_14182.main := by
  intro k A _ _ _ _ _ _ hI _
  by_cases h : Frobenius k A
  · obtain ⟨m,hn,hc,hu⟩ := DualFrobenius.inFrobeniusCase h
    exact ⟨m,hn,hc,⟨fun _ => h, fun _ => hu⟩⟩
  · obtain ⟨T,⟨g,hg⟩,hT⟩ := DualFrobenius.nonzeroMap (k := k) hI
    exact ⟨DualFrobenius.product T, DualFrobenius.product_ne T g hg,
      DualFrobenius.compat T hT, ⟨DualFrobenius.from_counit T hT, fun hf => (h hf).elim⟩⟩
