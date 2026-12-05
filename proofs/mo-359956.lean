import OMAStatements.S_mo_359956

/- Crux. Let K = 𝔽₂, D = K[ε]/(ε²), and B = D ⊗[K] Dᵐᵒᵖ.
For every B-module Z, put L = ε ⊗ 1 and δ = 1 ⊗ ε - ε ⊗ 1.
Let Y = D × D with L(a,b) = (εa, εb) and δ(a,b) = (0, εa),
and let D be regular, with L acting by ε and δ by zero.
For every B-linear f : Z → D with no B-linear section, there is a
B-linear g : Z → Y with fst ∘ g = f.
For every B-linear f : D → Z with no B-linear retraction, there is a
B-linear g : Y → Z with g(0,a) = f(a) for every a : D. -/

open CategoryTheory TensorProduct MulOpposite TrivSqZeroExt
open OMA.S_mo_359956 hiding main

namespace OMA.DualCounterexample

noncomputable section

universe v

private abbrev K := ULift.{v} (ZMod 2)
private abbrev D := DualNumber K.{v}
private abbrev B := Enveloping K.{v} D.{v}
private abbrev H := DualNumber D.{v}
private abbrev e : D.{v} := DualNumber.eps

private theorem kCases (a : K.{v}) : a = 0 ∨ a = 1 := by
  rcases a with ⟨a⟩
  have h : a = 0 ∨ a = 1 := by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h with h | h <;> subst a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem coeff (a : D.{v}) : e.{v} * a = inr a.fst := by
  apply TrivSqZeroExt.ext <;> simp

private theorem dual_expansion (a : D.{v}) :
    a = algebraMap K.{v} D.{v} a.fst + algebraMap K.{v} D.{v} a.snd * e.{v} := by
  apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

private theorem map_base_smul {R S V V₂ : Type v} [Ring R] [Ring S]
    [Algebra K.{v} R] [Algebra K.{v} S] [AddCommGroup V] [AddCommGroup V₂]
    [Module R V] [Module S V₂] (f : V →+ V₂) (c : K.{v}) (v : V) :
    f (algebraMap K.{v} R c • v) = algebraMap K.{v} S c • f v := by
  rcases kCases c with hc | hc <;> subst c <;> simp

private theorem map_dual_smul {R S V V₂ : Type v} [Ring R] [Ring S]
    [Algebra K.{v} R] [Algebra K.{v} S] [AddCommGroup V] [AddCommGroup V₂]
    [Module R V] [Module S V₂] (f : V →+ V₂) (l : D.{v} →ₐ[K.{v}] R) (r : D.{v} →ₐ[K.{v}] S)
    (h : ∀ v, f (l e.{v} • v) = r e.{v} • f v) (a : D.{v}) (v : V) :
    f (l a • v) = r a • f v := by
  conv_lhs => rw [dual_expansion a]
  conv_rhs => rw [dual_expansion a]
  simp only [map_add, map_mul, add_smul, mul_smul, AlgHom.commutes]
  rw [map_base_smul (S := S) f, map_base_smul (S := S) f, h]

private abbrev lop : D.{v} →ₐ[K.{v}] B.{v} := Algebra.TensorProduct.includeLeft
private abbrev rop : D.{v} →ₐ[K.{v}] B.{v} :=
  Algebra.TensorProduct.includeRight.comp (AlgEquiv.toOpposite K.{v} D.{v}).toAlgHom

private abbrev L (Z : ModuleCat.{v} B.{v}) (z : Z) : Z := lop e.{v} • z
private abbrev R (Z : ModuleCat.{v} B.{v}) (z : Z) : Z := rop e.{v} • z
private abbrev delta (Z : ModuleCat.{v} B.{v}) (z : Z) : Z := R Z z - L Z z

set_option maxHeartbeats 1300000 in
private def bHom {Z V₂ : ModuleCat.{v} B.{v}} (f : Z →+ V₂)
    (hl : ∀ z, f (L Z z) = L V₂ (f z))
    (hd : ∀ z, f (delta Z z) = delta V₂ (f z)) : Z ⟶ V₂ :=
  ModuleCat.ofHom (X := Z) (Y := V₂) {
    f with
    map_smul' := by
      letI : Module B.{v} Z := Z.isModule
      letI : Module B.{v} V₂ := V₂.isModule
      have hr (z : Z) : f (R Z z) = R V₂ (f z) := by
        have h := hd z
        change f (R Z z - L Z z) = R V₂ (f z) - L V₂ (f z) at h
        rw [map_sub, hl] at h
        exact sub_left_inj.mp h
      intro b z
      change f (b • z) = b • f z
      induction b using TensorProduct.induction_on with
      | zero =>
        change f ((0 : B.{v}) • z) = (0 : B.{v}) • f z
        exact (congrArg f (Z.isModule.zero_smul z)).trans
          (f.map_zero.trans (V₂.isModule.zero_smul (f z)).symm)
      | add x y hx hy => rw [add_smul x y z, map_add, hx, hy, add_smul x y (f z)]
      | tmul a b =>
        have hmul : a ⊗ₜ[K.{v}] b = lop a * rop b.unop := by
          change _ = (a ⊗ₜ[K.{v}] (1 : (D.{v})ᵐᵒᵖ)) * ((1 : D.{v}) ⊗ₜ[K.{v}] op b.unop)
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have hL (a' : D.{v}) (v' : Z) : f (lop a' • v') = lop a' • f v' :=
          map_dual_smul (R := B.{v}) (S := B.{v}) f lop lop hl a' v'
        have hR (a' : D.{v}) (v' : Z) : f (rop a' • v') = rop a' • f v' :=
          map_dual_smul (R := B.{v}) (S := B.{v}) f rop rop hr a' v'
        calc
          f ((a ⊗ₜ[K.{v}] b : B.{v}) • z) = f ((lop a * rop b.unop) • z) :=
            congrArg (fun c : B.{v} => f (c • z)) hmul
          _ = f (lop a • (rop b.unop • z)) :=
            congrArg f (Z.isModule.mul_smul (lop a) (rop b.unop) z)
          _ = lop a • f (rop b.unop • z) := hL a _
          _ = lop a • (rop b.unop • f z) := congrArg (fun x : V₂ => lop a • x) (hR b.unop z)
          _ = (lop a * rop b.unop) • f z := (V₂.isModule.mul_smul (lop a) (rop b.unop) (f z)).symm
          _ = (a ⊗ₜ[K.{v}] b : B.{v}) • f z := congrArg (fun c : B.{v} => c • f z) hmul.symm }

private theorem bHom_apply {Z V₂ : ModuleCat.{v} B.{v}} (f : Z →+ V₂) (hl hd) (z : Z) :
    bHom f hl hd z = f z := rfl

private def W : ModuleCat.{v} B.{v} := Regular K.{v} D.{v}

private def hBaseMap : K.{v} →+* H.{v} :=
  (TrivSqZeroExt.inlHom D.{v} D.{v}).comp (algebraMap K.{v} D.{v})

local instance algebraKH : Algebra K.{v} H.{v} where
  algebraMap := hBaseMap
  smul s x := hBaseMap s * x
  commutes' s x := mul_comm (hBaseMap s) x
  smul_def' _ _ := rfl

local instance (priority := 2000) smulKH : SMul K.{v} H.{v} := algebraKH.toSMul

local instance towerKKH :
    @IsScalarTower K.{v} K.{v} H.{v}
      (@Algebra.toSMul K.{v} K.{v} _ _ (Algebra.id K.{v}))
      algebraKH.toSMul algebraKH.toSMul where
  smul_assoc a b x := by
    change hBaseMap (a * b) * x = hBaseMap a * (hBaseMap b * x)
    rw [map_mul, mul_assoc]

private abbrev hLeft : D.{v} →ₐ[K.{v}] H.{v} :=
  { TrivSqZeroExt.inlHom D.{v} D.{v} with commutes' := fun _ => rfl }

private abbrev vRight : H.{v} := (e.{v}, e.{v})

private def hRight : D.{v} →ₐ[K.{v}] H.{v} :=
  DualNumber.lift ⟨(Algebra.ofId K.{v} H.{v}, vRight),
    by
      apply TrivSqZeroExt.ext
      · change e.{v} * e.{v} = 0
        exact DualNumber.eps_mul_eps
      · change e.{v} * e.{v} + e.{v} * e.{v} = 0
        simp,
    fun _ => mul_comm (G := H.{v}) _ _⟩

private def action : B.{v} →ₐ[K.{v}] H.{v} :=
  Algebra.TensorProduct.lift (R := K.{v}) (S := K.{v}) hLeft (hRight.comp (AlgEquiv.toOpposite K.{v} D.{v}).symm.toAlgHom)
    (fun _ _ => mul_comm (G := H.{v}) _ _)

private def Y : ModuleCat.{v} B.{v} :=
  (ModuleCat.restrictScalars action.toRingHom).obj (ModuleCat.of H.{v} H.{v})

private theorem action_lop (a : D.{v}) : action (lop a) = inl a := by
  change action (a ⊗ₜ[K.{v}] (1 : (D.{v})ᵐᵒᵖ)) = _
  change hLeft a * (hRight.comp (AlgEquiv.toOpposite K.{v} D.{v}).symm.toAlgHom) 1 = _
  rw [map_one, mul_one]
  rfl

private theorem action_rop (a : D.{v}) : action (rop a) = hRight a := by
  change action ((1 : D.{v}) ⊗ₜ[K.{v}] op a) = _
  change hLeft 1 * hRight a = _
  rw [map_one, one_mul]

private theorem y_left (a : D.{v}) (y : Y.{v}) :
    lop a • y = ((a * (show H.{v} from y).fst, a * (show H.{v} from y).snd) : H.{v}) := by
  change action (lop a) * (show H.{v} from y) = _
  rw [action_lop, inl_mul_eq_smul]
  rfl

private theorem y_delta (y : Y.{v}) :
    delta Y.{v} y = (inr (e.{v} * (show H.{v} from y).fst) : H.{v}) := by
  change action (rop e.{v}) * (show H.{v} from y) - action (lop e.{v}) * (show H.{v} from y) = _
  rw [action_lop, action_rop, hRight, DualNumber.lift_apply_eps]
  apply TrivSqZeroExt.ext
  · change e.{v} * (show H.{v} from y).fst - e.{v} * (show H.{v} from y).fst = 0
    exact sub_self _
  · change (e.{v} * (show H.{v} from y).snd + e.{v} * (show H.{v} from y).fst) -
      (e.{v} * (show H.{v} from y).snd + 0 * (show H.{v} from y).fst) = _
    simp

private theorem w_left (a : D.{v}) (w : W.{v}) : (lop a • w : W.{v}) = (a * (show D.{v} from w) : D.{v}) := by
  change AlgHom.mulLeftRight K.{v} D.{v} (a ⊗ₜ[K.{v}] (1 : (D.{v})ᵐᵒᵖ)) w = _
  have h := AlgHom.mulLeftRight_apply K.{v} D.{v} a (1 : (D.{v})ᵐᵒᵖ) (show D.{v} from w)
  simpa only [unop_one, mul_one] using h

private theorem w_right (a : D.{v}) (w : W.{v}) : (rop a • w : W.{v}) = (a * (show D.{v} from w) : D.{v}) := by
  change AlgHom.mulLeftRight K.{v} D.{v} ((1 : D.{v}) ⊗ₜ[K.{v}] op a) w = _
  have h := AlgHom.mulLeftRight_apply K.{v} D.{v} (1 : D.{v}) (op a) (show D.{v} from w)
  exact h.trans ((congrArg (· * a) (one_mul (show D.{v} from w))).trans (mul_comm _ _))

private theorem w_delta (w : W.{v}) : delta W.{v} w = 0 := by
  change (rop e.{v} • w : W.{v}) - (lop e.{v} • w : W.{v}) = _
  erw [w_left, w_right]
  exact sub_self (e.{v} * (show D.{v} from w))

private theorem l_sq (Z : ModuleCat.{v} B.{v}) (z : Z) : L Z (L Z z) = 0 := by
  letI : Module B.{v} Z := Z.isModule
  change lop e.{v} • lop e.{v} • z = _
  erw [← mul_smul, ← map_mul, DualNumber.eps_mul_eps, map_zero]
  exact Z.isModule.zero_smul z

private theorem delta_left (Z : ModuleCat.{v} B.{v}) (a : D.{v}) (z : Z) :
    delta Z (lop a • z) = lop a • delta Z z := by
  change rop e.{v} • lop a • z - lop e.{v} • lop a • z =
    lop a • (rop e.{v} • z - lop e.{v} • z)
  simp only [smul_sub, ← mul_smul]
  rw [mul_comm (rop e.{v}), mul_comm (lop e.{v})]

private theorem map_delta {Z V : ModuleCat.{v} B.{v}} (f : Z ⟶ V) (z : Z) :
    f (delta Z z) = delta V (f z) := by
  change f.hom (rop e.{v} • z - lop e.{v} • z) = _
  rw [map_sub, map_smul, map_smul]

private def wi : W.{v} ⟶ Y.{v} :=
  bHom
    { toFun := fun a => inr (show D.{v} from a)
      map_zero' := by exact inr_zero D.{v}
      map_add' := by exact inr_add D.{v} }
    (fun a => by change (inr (show D.{v} from (L W.{v} a)) : H.{v}) = L Y.{v} (show Y.{v} from (inr (show D.{v} from a) : H.{v}))
                 apply (congrArg (fun x : W.{v} => (inr (show D.{v} from x) : H.{v})) (w_left e.{v} a)).trans
                 apply Eq.trans _ (y_left e.{v} (show Y.{v} from (inr (show D.{v} from a) : H.{v}))).symm
                 exact TrivSqZeroExt.ext (mul_zero e.{v}).symm rfl)
    (fun a => by rw [w_delta, y_delta]; change (inr (0 : D.{v}) : H.{v}) = inr (e.{v} * 0); rw [mul_zero])

private def wp : Y.{v} ⟶ W.{v} :=
  bHom
    { toFun := fun a => (show H.{v} from a).fst
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun a => by change (show H.{v} from (L Y.{v} a)).fst = L W.{v} (show W.{v} from (show H.{v} from a).fst)
                 exact (congrArg (fun x : Y.{v} => (show H.{v} from x).fst) (y_left e.{v} a)).trans
                   (w_left e.{v} (show W.{v} from (show H.{v} from a).fst)).symm)
    (fun a => by rw [y_delta, w_delta]; rfl)

private theorem wi_apply (a : W.{v}) : wi a = (inr (show D.{v} from a) : H.{v}) := rfl

private def baseLinear {S : Type v} [Ring S] [Algebra K.{v} S] (Z : ModuleCat.{v} S)
    (f : Z →+ K.{v}) : OverField K.{v} Z →ₗ[K.{v}] K.{v} :=
  { f with
    map_smul' := by
      intro c z
      change f (algebraMap K.{v} S c • z) = c * f z
      exact map_base_smul (R := S) (S := K.{v}) f c z }

private def scalarLinear {S : Type v} [Ring S] [Algebra K.{v} S] (Z : ModuleCat.{v} S)
    (s : S) : OverField K.{v} Z →ₗ[K.{v}] OverField K.{v} Z where
  toFun z := s • (show Z from z)
  map_add' x y := smul_add s (show Z from x) (show Z from y)
  map_smul' c z := by
    change s • algebraMap K.{v} S c • (show Z from z) = algebraMap K.{v} S c • s • (show Z from z)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

private def dLin (Z : ModuleCat.{v} B.{v}) : OverField K.{v} Z →ₗ[K.{v}] OverField K.{v} Z :=
  scalarLinear Z (rop e.{v} - lop e.{v})

private theorem dLin_apply (Z : ModuleCat.{v} B.{v}) (z : Z) : dLin Z z = delta Z z := by
  change (rop e.{v} - lop e.{v}) • z = _
  exact sub_smul _ _ z

private theorem extendAlong {V : Type v} [AddCommGroup V] [Module K.{v} V]
    (s : V →ₗ[K.{v}] V) (f : V →ₗ[K.{v}] K.{v}) (h : ∀ x, s x = 0 → f x = 0) :
    ∃ l : V →ₗ[K.{v}] K.{v}, ∀ x, l (s x) = f x := by
  let g := (LinearMap.ker s).liftQ f (fun x hx => h x hx)
  let r := g.comp s.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l, hl⟩ := r.exists_extend
  refine ⟨l, fun x => ?_⟩
  let y := s.quotKerEquivRange ((LinearMap.ker s).mkQ x)
  have hh := DFunLike.congr_fun hl y
  change l (s x) = g ((LinearMap.ker s).mkQ x)
  change l (s x) = g (s.quotKerEquivRange.symm y) at hh
  simpa only [y, LinearEquiv.symm_apply_apply] using hh

private def coinduced {V : Type v} [AddCommGroup V] (t : V →+ V) (l : V →+ K.{v}) : V →+ D.{v} where
  toFun z := (l (t z), l z)
  map_zero' := by apply TrivSqZeroExt.ext <;> change _ = (0 : K.{v}) <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · change l (t (x + y)) = l (t x) + l (t y)
      simp only [map_add]
    · change l (x + y) = l x + l y
      exact l.map_add x y

private theorem coinduced_t {V : Type v} [AddCommGroup V] (t : V →+ V) (l : V →+ K.{v})
    (ht : ∀ z, t (t z) = 0) (z : V) : coinduced t l (t z) = e.{v} * coinduced t l z := by
  rw [coeff]
  apply TrivSqZeroExt.ext
  · change l (t (t z)) = 0
    rw [ht, map_zero]
  · rfl

private def lAdd (Z : ModuleCat.{v} B.{v}) : Z →+ Z where
  toFun := L Z
  map_zero' := smul_zero (lop e.{v})
  map_add' := smul_add (lop e.{v})

private theorem lop_zero (Z : ModuleCat.{v} B.{v}) (z : Z) : lop (0 : D.{v}) • z = 0 :=
  (congrArg (fun a : B.{v} => a • z) lop.map_zero).trans (Z.isModule.zero_smul z)

private theorem lop_one (Z : ModuleCat.{v} B.{v}) (z : Z) : lop (1 : D.{v}) • z = z :=
  (congrArg (fun a : B.{v} => a • z) lop.map_one).trans (Z.isModule.one_smul z)

private def fromW (Z : ModuleCat.{v} B.{v}) (z : Z) (hz : delta Z z = 0) : W.{v} ⟶ Z :=
  bHom
    { toFun := fun a => lop (show D.{v} from a) • z
      map_zero' := lop_zero Z z
      map_add' := fun a b =>
        (congrArg (fun c : B.{v} => c • z) (lop.map_add a b)).trans
          (Z.isModule.add_smul (lop a) (lop b) z) }
    (fun a => by
      change lop (L W.{v} a) • z = lop e.{v} • lop (show D.{v} from a) • z
      exact (congrArg (fun x : W.{v} => lop (show D.{v} from x) • z) (w_left e.{v} a)).trans
        ((congrArg (fun b : B.{v} => b • z) (lop.map_mul e.{v} a)).trans
          (Z.isModule.mul_smul (lop e.{v}) (lop a) z)))
    (fun a => by
      change lop (delta W.{v} a) • z = delta Z (lop (show D.{v} from a) • z)
      apply (congrArg (fun x : W.{v} => lop (show D.{v} from x) • z) (w_delta a)).trans
      apply (lop_zero Z z).trans
      exact ((delta_left Z a z).trans ((congrArg (fun x : Z => lop a • x) hz).trans (smul_zero _))).symm)

private theorem fromW_apply (Z : ModuleCat.{v} B.{v}) (z : Z) (hz : delta Z z = 0) (a : W.{v}) :
    fromW Z z hz a = lop (show D.{v} from a) • z := rfl

private theorem fromW_one (Z : ModuleCat.{v} B.{v}) (z : Z) (hz : delta Z z = 0) :
    fromW Z z hz (show W.{v} from (1 : D.{v})) = z := lop_one Z z

private theorem w_hom_eval {Z : ModuleCat.{v} B.{v}} (f : W.{v} ⟶ Z) (a : W.{v}) :
    f a = lop (show D.{v} from a) • f (show W.{v} from (1 : D.{v})) := by
  have h : (lop (show D.{v} from a) • (show W.{v} from (1 : D.{v})) : W.{v}) = a := by
    rw [w_left, mul_one]
  have hh := f.hom.map_smul (lop (show D.{v} from a)) (show W.{v} from (1 : D.{v}))
  rw [h] at hh
  exact hh

private theorem w_hom_ext {Z : ModuleCat.{v} B.{v}} {f g : W.{v} ⟶ Z}
    (h : f (show W.{v} from (1 : D.{v})) = g (show W.{v} from (1 : D.{v}))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change f a = g a
  rw [w_hom_eval f, w_hom_eval g, h]

private theorem right_split_of_unit {Z : ModuleCat.{v} B.{v}} (f : Z ⟶ W.{v})
    (z : Z) (hz : delta Z z = 0) (hu : IsUnit (show D.{v} from f z)) : IsSplitEpi f := by
  obtain ⟨u, hu⟩ := hu
  let w : Z := lop (↑u⁻¹ : D.{v}) • z
  have hw : delta Z w = 0 := by
    change delta Z (lop (↑u⁻¹ : D.{v}) • z) = _
    rw [delta_left, hz, smul_zero]
  apply IsSplitEpi.mk' ⟨fromW Z w hw, ?_⟩
  apply w_hom_ext
  rw [ModuleCat.comp_apply, fromW_one, ModuleCat.id_apply]
  change f.hom (lop (↑u⁻¹ : D.{v}) • z) = _
  rw [map_smul, w_left, ← hu, Units.inv_mul]

private def toW (Z : ModuleCat.{v} B.{v}) (l : OverField K.{v} Z →ₗ[K.{v}] K.{v})
    (hl : ∀ z : Z, l (delta Z z) = 0) : Z ⟶ W.{v} :=
  bHom (coinduced (lAdd Z) l.toAddMonoidHom)
    (fun z => by
      change coinduced (lAdd Z) l.toAddMonoidHom (lAdd Z z) =
        L W.{v} (coinduced (lAdd Z) l.toAddMonoidHom z)
      exact (coinduced_t _ _ (l_sq Z) z).trans
        (w_left e.{v} (coinduced (lAdd Z) l.toAddMonoidHom z)).symm)
    (fun z => by
      rw [w_delta]
      apply TrivSqZeroExt.ext
      · change l (L Z (delta Z z)) = 0
        exact (congrArg (fun v : Z => l (show OverField K.{v} Z from v))
          (delta_left Z e.{v} z)).symm.trans (hl (L Z z))
      · exact hl z)

private theorem left_factor (Z : ModuleCat.{v} B.{v}) (f : W.{v} ⟶ Z) (hf : ¬ IsSplitMono f) :
    ∃ g : Y.{v} ⟶ Z, wi ≫ g = f := by
  let z := f (show W.{v} from (1 : D.{v}))
  have hz : delta Z z = 0 := by
    rw [← map_delta, w_delta]
    exact f.hom.map_zero
  have hmem : L Z z ∈ LinearMap.range (dLin Z) := by
    by_contra hn
    obtain ⟨l, hl, h1⟩ := LinearMap.exists_extend_of_notMem
      (0 : LinearMap.range (dLin Z) →ₗ[K.{v}] K.{v}) hn 1
    have hlδ (v : Z) : l (delta Z v) = 0 := by
      have h := DFunLike.congr_fun hl ⟨dLin Z v, ⟨v, rfl⟩⟩
      change l (dLin Z v) = 0 at h
      exact (congrArg (fun x : Z => l (show OverField K.{v} Z from x))
        (dLin_apply Z v)).symm.trans h
    let r := toW Z l hlδ
    have hu : IsUnit (show D.{v} from (f ≫ r) (show W.{v} from (1 : D.{v}))) := by
      rw [isUnit_iff_isUnit_fst]
      change IsUnit (l (L Z z))
      exact h1.symm ▸ isUnit_one
    obtain ⟨u, hu⟩ := hu
    let h := fromW W.{v} (show W.{v} from (↑u⁻¹ : D.{v})) (w_delta _)
    apply hf (IsSplitMono.mk' ⟨r ≫ h, ?_⟩)
    apply w_hom_ext
    rw [← Category.assoc, ModuleCat.comp_apply, fromW_apply, w_left, ModuleCat.id_apply]
    change (show D.{v} from (f ≫ r) (show W.{v} from (1 : D.{v}))) * (↑u⁻¹ : D.{v}) = 1
    rw [← hu, Units.mul_inv]
  obtain ⟨v, hv⟩ := hmem
  let w : Z := v
  have hw : delta Z w = L Z z := (dLin_apply Z w).symm.trans hv
  let F : Y.{v} →+ Z :=
    { toFun := fun y => lop (show H.{v} from y).fst • w + lop (show H.{v} from y).snd • z
      map_zero' := by
        change lop (0 : D.{v}) • w + lop (0 : D.{v}) • z = 0
        rw [lop_zero Z w, lop_zero Z z, add_zero]
      map_add' := fun a b => by
        change lop ((show H.{v} from a).fst + (show H.{v} from b).fst) • w +
          lop ((show H.{v} from a).snd + (show H.{v} from b).snd) • z = _
        simp only [map_add, Z.isModule.add_smul]
        ac_rfl }
  have hL (y : Y.{v}) : F (L Y.{v} y) = L Z (F y) := by
    change lop (show H.{v} from (L Y.{v} y)).fst • w + lop (show H.{v} from (L Y.{v} y)).snd • z =
      lop e.{v} • (lop (show H.{v} from y).fst • w + lop (show H.{v} from y).snd • z)
    apply (congrArg F (y_left e.{v} y)).trans
    change lop (e.{v} * (show H.{v} from y).fst) • w + lop (e.{v} * (show H.{v} from y).snd) • z = _
    simp only [map_mul, Z.isModule.mul_smul, smul_add]
  have hd (y : Y.{v}) : F (delta Y.{v} y) = delta Z (F y) := by
    change lop (show H.{v} from (delta Y.{v} y)).fst • w + lop (show H.{v} from (delta Y.{v} y)).snd • z = _
    apply (congrArg F (y_delta y)).trans
    change lop (0 : D.{v}) • w + lop (e.{v} * (show H.{v} from y).fst) • z =
      delta Z (lop (show H.{v} from y).fst • w + lop (show H.{v} from y).snd • z)
    have hadd (a b : Z) : delta Z (a + b) = delta Z a + delta Z b := by
      change rop e.{v} • (a + b) - lop e.{v} • (a + b) = (rop e.{v} • a - lop e.{v} • a) + (rop e.{v} • b - lop e.{v} • b)
      rw [smul_add, smul_add, add_sub_add_comm]
    rw [lop_zero Z w, zero_add, hadd, delta_left, delta_left, hw, hz,
      smul_zero, add_zero, mul_comm e.{v}, map_mul, Z.isModule.mul_smul]
  refine ⟨bHom F hL hd, ?_⟩
  apply w_hom_ext
  rw [ModuleCat.comp_apply, bHom_apply, wi_apply]
  change lop (0 : D.{v}) • w + lop (1 : D.{v}) • z = z
  rw [lop_zero Z w, lop_one Z z, zero_add]

private theorem right_factor (Z : ModuleCat.{v} B.{v}) (f : Z ⟶ W.{v}) (hf : ¬ IsSplitEpi f) :
    ∃ g : Z ⟶ Y.{v}, g ≫ wp = f := by
  let F := baseLinear Z (show Z →+ K.{v} from (TrivSqZeroExt.fstHom K.{v} K.{v} K.{v}).toRingHom.toAddMonoidHom.comp
    f.hom.toAddMonoidHom)
  have hk (v : OverField K.{v} Z) (hv : dLin Z v = 0) : F v = 0 := by
    by_contra hn
    apply hf (right_split_of_unit f v ((dLin_apply Z v).symm.trans hv) ?_)
    exact isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)
  obtain ⟨l, hl⟩ := extendAlong (dLin Z) F hk
  have hlδ (v : Z) : l (delta Z v) = (show D.{v} from f v).fst := by
    have h := hl v
    change l (dLin Z v) = (show D.{v} from f v).fst at h
    erw [dLin_apply Z v] at h
    exact h
  let G : Z →+ Y.{v} :=
    { toFun := fun z => ((show D.{v} from f z), coinduced (lAdd Z) l.toAddMonoidHom z)
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact f.hom.map_zero
        · exact map_zero (coinduced (lAdd Z) l.toAddMonoidHom)
      map_add' := fun a b => by
        apply TrivSqZeroExt.ext
        · exact f.hom.map_add a b
        · exact map_add (coinduced (lAdd Z) l.toAddMonoidHom) a b }
  have hL (z : Z) : G (L Z z) = L Y.{v} (G z) := by
    apply Eq.trans _ (y_left e.{v} (G z)).symm
    apply TrivSqZeroExt.ext
    · change f.hom (lop e.{v} • z) = e.{v} * (show D.{v} from f z)
      exact (f.hom.map_smul (lop e.{v}) z).trans (w_left e.{v} (f z))
    · exact coinduced_t _ _ (l_sq Z) z
  have hd (z : Z) : G (delta Z z) = delta Y.{v} (G z) := by
    rw [y_delta, coeff]
    apply TrivSqZeroExt.ext
    · change f (delta Z z) = 0
      rw [map_delta, w_delta]
    · apply TrivSqZeroExt.ext
      · change l (L Z (delta Z z)) = 0
        exact (congrArg (fun v : Z => l (show OverField K.{v} Z from v))
          (delta_left Z e.{v} z)).symm.trans ((hlδ (L Z z)).trans
          (congrArg (fun x : W.{v} => (show D.{v} from x).fst)
            ((f.hom.map_smul (lop e.{v}) z).trans ((w_left e.{v} (f z)).trans (coeff (f z))))))
      · exact hlδ z
  exact ⟨bHom G hL hd, rfl⟩

private theorem e_ne_zero : e.{v} ≠ 0 := by
  intro h
  have he := congrArg (TrivSqZeroExt.snd : D.{v} → K.{v}) h
  exact one_ne_zero he

private theorem finiteDim_of_finite {S : Type v} [Ring S] [Algebra K.{v} S]
    (Z : ModuleCat.{v} S) (h : Finite Z) : FiniteDim K.{v} Z := by
  letI : Finite (OverField K.{v} Z) := h
  dsimp [FiniteDim]
  infer_instance

private theorem wAlmost : AlmostSplit K.{v} wi wp := by
  have hW : FiniteDim K.{v} W.{v} := finiteDim_of_finite W.{v} (inferInstanceAs (Finite (K.{v} × K.{v})))
  have hY : FiniteDim K.{v} Y.{v} := finiteDim_of_finite Y.{v} (inferInstanceAs (Finite ((K.{v} × K.{v}) × (K.{v} × K.{v}))))
  refine ⟨hW, hY, hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact congrArg (TrivSqZeroExt.snd : H.{v} → D.{v}) hab
  · intro y
    change (show H.{v} from y).fst = 0 ↔ y ∈ Set.range wi.hom
    constructor
    · intro h
      refine ⟨(show W.{v} from (show H.{v} from y).snd), ?_⟩
      change (inr (show H.{v} from y).snd : H.{v}) = (show H.{v} from y)
      exact TrivSqZeroExt.ext h.symm rfl
    · rintro ⟨a, rfl⟩
      rfl
  · intro a
    exact ⟨(show Y.{v} from (inl (show D.{v} from a) : H.{v})), rfl⟩
  · rintro ⟨⟨r, hr⟩⟩
    let y : Y.{v} := (1 : H.{v})
    have hd : delta Y.{v} y = wi (show W.{v} from e.{v}) := by
      rw [y_delta, wi_apply]
      change (inr (e.{v} * 1) : H.{v}) = inr e.{v}
      rw [mul_one]
    have he := congrArg (fun f : W.{v} ⟶ W.{v} => f (show W.{v} from e.{v})) hr
    change r (wi (show W.{v} from e.{v})) = (show W.{v} from e.{v}) at he
    rw [← hd, map_delta, w_delta] at he
    exact e_ne_zero he.symm
  · rintro ⟨⟨s, hs⟩⟩
    let y := s (show W.{v} from (1 : D.{v}))
    have hδ : delta Y.{v} y = 0 := by
      change delta Y.{v} (s (show W.{v} from (1 : D.{v}))) = 0
      rw [← map_delta, w_delta]
      exact s.hom.map_zero
    have he := congrArg (fun f : W.{v} ⟶ W.{v} => f (show W.{v} from (1 : D.{v}))) hs
    change (show H.{v} from y).fst = (1 : D.{v}) at he
    rw [y_delta, he, mul_one] at hδ
    exact e_ne_zero (congrArg (TrivSqZeroExt.snd : H.{v} → D.{v}) hδ)
  · exact fun Z f _ hf => left_factor Z f hf
  · exact fun Z f _ hf => right_factor Z f hf

private abbrev dOp : D.{v} →ₐ[K.{v}] (D.{v})ᵐᵒᵖ := (AlgEquiv.toOpposite K.{v} D.{v}).toAlgHom
private abbrev t (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (z : Z) : Z := dOp e.{v} • z

private def aHom {Z V : ModuleCat.{v} (D.{v})ᵐᵒᵖ} (f : Z →+ V) (hf : ∀ z, f (t Z z) = t V (f z)) :
    Z ⟶ V :=
  ModuleCat.ofHom (X := Z) (Y := V) {
    f with
    map_smul' := fun a z => map_dual_smul (R := (D.{v})ᵐᵒᵖ) (S := (D.{v})ᵐᵒᵖ) f dOp dOp hf a.unop z }


private def E : ModuleCat.{v} (D.{v})ᵐᵒᵖ :=
  (ModuleCat.restrictScalars (AlgEquiv.toOpposite K.{v} D.{v}).symm.toRingHom).obj (ModuleCat.of D.{v} D.{v})

private def residue : (D.{v})ᵐᵒᵖ →+* K.{v} :=
  (TrivSqZeroExt.fstHom K.{v} K.{v} K.{v}).toRingHom.comp (AlgEquiv.toOpposite K.{v} D.{v}).symm.toRingHom

private def M : ModuleCat.{v} (D.{v})ᵐᵒᵖ :=
  (ModuleCat.restrictScalars residue).obj (ModuleCat.of K.{v} K.{v})

private theorem tE (a : E.{v}) : t E.{v} a = (e.{v} * (show D.{v} from a) : D.{v}) := rfl

private theorem m_smul (a : D.{v}) (x : M.{v}) : (op a • x : M.{v}) = (a.fst * (show K.{v} from x) : K.{v}) := rfl

private theorem tM (x : M.{v}) : t M.{v} x = 0 := by
  change (0 : K.{v}) * (show K.{v} from x) = 0
  exact zero_mul _

private theorem t_sq (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (z : Z) : t Z (t Z z) = 0 := by
  change (op e.{v} : (D.{v})ᵐᵒᵖ) • (op e.{v} : (D.{v})ᵐᵒᵖ) • z = _
  rw [← mul_smul, ← op_mul, DualNumber.eps_mul_eps]
  exact zero_smul (M₀ := (D.{v})ᵐᵒᵖ) z

private def tAdd (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) : Z →+ Z where
  toFun := t Z
  map_zero' := smul_zero (dOp e.{v})
  map_add' := smul_add (dOp e.{v})

private def tj : M.{v} ⟶ E.{v} :=
  aHom {toFun := fun x => inr (show K.{v} from x), map_zero' := inr_zero K.{v}, map_add' := inr_add K.{v}}
    (fun x => by rw [tM, tE, coeff]; rfl)

private def tq : E.{v} ⟶ M.{v} :=
  aHom {toFun := fun x => (show D.{v} from x).fst, map_zero' := rfl, map_add' := fun _ _ => rfl}
    (fun x => by rw [tE, tM, coeff]; rfl)


private def fromE (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (z : Z) : E.{v} ⟶ Z :=
  aHom { toFun := fun a => dOp (show D.{v} from a) • z
         map_zero' := zero_smul (M₀ := (D.{v})ᵐᵒᵖ) z
         map_add' := fun a b => by
           change dOp ((show D.{v} from a) + (show D.{v} from b)) • z =
             dOp (show D.{v} from a) • z + dOp (show D.{v} from b) • z
           rw [map_add, add_smul] }
    (fun a => by
      change dOp (e.{v} * (show D.{v} from a)) • z = dOp e.{v} • dOp (show D.{v} from a) • z
      rw [map_mul, mul_smul])

private theorem m_hom_ext {Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ} {f g : M.{v} ⟶ Z}
    (h : f (show M.{v} from (1 : K.{v})) = g (show M.{v} from (1 : K.{v}))) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rcases kCases (show K.{v} from x) with h0 | h1
  · exact (congrArg f (show x = (0 : M.{v}) from h0)).trans
      (f.hom.map_zero.trans (g.hom.map_zero.symm.trans
        (congrArg g (show x = (0 : M.{v}) from h0)).symm))
  · exact (congrArg f (show x = (show M.{v} from (1 : K.{v})) from h1)).trans
      (h.trans (congrArg g (show x = (show M.{v} from (1 : K.{v})) from h1)).symm)

private def fromM (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (z : Z) (hz : t Z z = 0) : M.{v} ⟶ Z :=
  aHom
    { toFun := fun a => algebraMap K.{v} (D.{v})ᵐᵒᵖ (show K.{v} from a) • z
      map_zero' := by change algebraMap K.{v} (D.{v})ᵐᵒᵖ 0 • z = 0; rw [map_zero, zero_smul (M₀ := (D.{v})ᵐᵒᵖ)]
      map_add' := fun a b => by
        change algebraMap K.{v} (D.{v})ᵐᵒᵖ ((show K.{v} from a) + (show K.{v} from b)) • z = _
        rw [map_add, add_smul] }
    (fun a => by
      rw [tM]
      change algebraMap K.{v} (D.{v})ᵐᵒᵖ 0 • z =
        dOp e.{v} • algebraMap K.{v} (D.{v})ᵐᵒᵖ (show K.{v} from a) • z
      have hc := (Algebra.commutes (R := K.{v}) (A := (D.{v})ᵐᵒᵖ) (show K.{v} from a) (dOp e.{v})).symm
      rw [map_zero, zero_smul (M₀ := (D.{v})ᵐᵒᵖ), ← mul_smul]
      apply Eq.trans _ (congrArg (fun b : (D.{v})ᵐᵒᵖ => b • z) hc).symm
      rw [mul_smul]
      change 0 = algebraMap K.{v} (D.{v})ᵐᵒᵖ (show K.{v} from a) • t Z z
      rw [hz, smul_zero])

private theorem fromM_one (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (z : Z) (hz : t Z z = 0) :
    fromM Z z hz (show M.{v} from (1 : K.{v})) = z := by
  change algebraMap K.{v} (D.{v})ᵐᵒᵖ 1 • z = z
  rw [map_one, one_smul]

private theorem aLeft (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (f : M.{v} ⟶ Z) (hf : ¬ IsSplitMono f) :
    ∃ g : E.{v} ⟶ Z, tj ≫ g = f := by
  let z := f (show M.{v} from (1 : K.{v}))
  let s := scalarLinear Z (dOp e.{v})
  have hm : z ∈ LinearMap.range s := by
    by_contra hn
    obtain ⟨l, hl, hz⟩ := LinearMap.exists_extend_of_notMem
      (0 : LinearMap.range s →ₗ[K.{v}] K.{v}) hn 1
    have hlt (v : Z) : l (t Z v) = 0 := by
      exact DFunLike.congr_fun hl ⟨s v, ⟨v, rfl⟩⟩
    let g : Z ⟶ M.{v} := aHom l.toAddMonoidHom (fun v => by
      change (show K.{v} from l (t Z v)) = (show M.{v} from t M.{v} (l v))
      exact (hlt v).trans (tM (show M.{v} from l v)).symm)
    apply hf (IsSplitMono.mk' ⟨g, ?_⟩)
    apply m_hom_ext
    exact hz
  obtain ⟨w, hw⟩ := hm
  refine ⟨fromE Z w, ?_⟩
  apply m_hom_ext
  exact hw

private theorem aRight (Z : ModuleCat.{v} (D.{v})ᵐᵒᵖ) (f : Z ⟶ M.{v}) (hf : ¬ IsSplitEpi f) :
    ∃ g : Z ⟶ E.{v}, g ≫ tq = f := by
  let s := scalarLinear Z (dOp e.{v})
  let F := baseLinear Z (show Z →+ K.{v} from f.hom.toAddMonoidHom)
  have hker (z : OverField K.{v} Z) (hz : s z = 0) : F z = 0 := by
    by_contra hne
    have h1 : (show K.{v} from f z) = 1 := (kCases (show K.{v} from f z)).resolve_left hne
    let v : Z := z
    apply hf (IsSplitEpi.mk' ⟨fromM Z v hz, ?_⟩)
    apply m_hom_ext
    exact (congrArg f (fromM_one Z v hz)).trans h1
  obtain ⟨l, hl⟩ := extendAlong s F hker
  let g : Z ⟶ E.{v} := aHom (coinduced (tAdd Z) l.toAddMonoidHom) (fun v => by
    change coinduced (tAdd Z) l.toAddMonoidHom (tAdd Z v) =
      t E.{v} (coinduced (tAdd Z) l.toAddMonoidHom v)
    exact (coinduced_t _ _ (t_sq Z) v).trans
      (tE (coinduced (tAdd Z) l.toAddMonoidHom v)).symm)
  refine ⟨g, ModuleCat.hom_ext (LinearMap.ext fun z => ?_)⟩
  exact hl z

private theorem aAlmost : AlmostSplit K.{v} tj tq := by
  have hM : FiniteDim K.{v} M.{v} := finiteDim_of_finite M.{v} (inferInstanceAs (Finite K.{v}))
  have hE : FiniteDim K.{v} E.{v} := finiteDim_of_finite E.{v} (inferInstanceAs (Finite (K.{v} × K.{v})))
  refine ⟨hM, hE, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact congrArg (TrivSqZeroExt.snd : D.{v} → K.{v}) hab
  · intro a
    change (show D.{v} from a).fst = 0 ↔ a ∈ Set.range tj.hom
    constructor
    · intro h
      exact ⟨(show M.{v} from (show D.{v} from a).snd), TrivSqZeroExt.ext h.symm rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  · intro x
    exact ⟨(show E.{v} from (inl (show K.{v} from x) : D.{v})), rfl⟩
  · rintro ⟨⟨r, hr⟩⟩
    have h := r.hom.map_smul (dOp e.{v}) (show E.{v} from (1 : D.{v}))
    change r (t E.{v} (show E.{v} from (1 : D.{v}))) = t M.{v} (r (show E.{v} from (1 : D.{v}))) at h
    rw [tE, mul_one, tM] at h
    have he := congrArg (fun f : M.{v} ⟶ M.{v} => f (show M.{v} from (1 : K.{v}))) hr
    change r (show E.{v} from e.{v}) = (show M.{v} from (1 : K.{v})) at he
    exact (one_ne_zero : (1 : K.{v}) ≠ 0) (he.symm.trans h)
  · rintro ⟨⟨r, hr⟩⟩
    let a := r (show M.{v} from (1 : K.{v}))
    have h := r.hom.map_smul (dOp e.{v}) (show M.{v} from (1 : K.{v}))
    change r.hom (t M.{v} (show M.{v} from (1 : K.{v}))) = t E.{v} a at h
    rw [tM, map_zero, tE, coeff] at h
    have he := congrArg (fun f : M.{v} ⟶ M.{v} => f (show M.{v} from (1 : K.{v}))) hr
    change (show D.{v} from a).fst = (1 : K.{v}) at he
    exact one_ne_zero (he.symm.trans (congrArg (TrivSqZeroExt.snd : D.{v} → K.{v}) h).symm)
  · exact fun Z f _ hf => aLeft Z f hf
  · exact fun Z f _ hf => aRight Z f hf

private def gen (Z : ModuleCat.{v} B.{v})
    (z : OverField K.{v} (RightPart K.{v} D.{v} Z)) (m : OverField K.{v} M.{v}) : TensorOver K.{v} D.{v} M.{v} Z :=
  (Balancing K.{v} D.{v} M.{v} Z).mkQ (z ⊗ₜ[K.{v}] m)

private theorem gen_smul (Z : ModuleCat.{v} B.{v}) (a : D.{v})
    (z : OverField K.{v} (RightPart K.{v} D.{v} Z)) (m : OverField K.{v} M.{v}) :
    (op a : (D.{v})ᵐᵒᵖ) • gen Z z m = gen Z (rop a • (show Z from z)) m := by
  change (op a : (D.{v})ᵐᵒᵖ) • (Balancing K.{v} D.{v} M.{v} Z).mkQ (z ⊗ₜ[K.{v}] m) = _
  erw [← LinearMap.map_smul, TensorProduct.smul_tmul']
  rfl

private theorem gen_balance (Z : ModuleCat.{v} B.{v}) (a : D.{v})
    (z : OverField K.{v} (RightPart K.{v} D.{v} Z)) (m : OverField K.{v} M.{v}) :
    gen Z z ((op a : (D.{v})ᵐᵒᵖ) • m) = gen Z (lop a • (show Z from z)) m := by
  apply (Submodule.Quotient.eq (p := Balancing K.{v} D.{v} M.{v} Z)).mpr
  exact Submodule.subset_span ⟨a, m, z, rfl⟩

private theorem gen_induction (Z : ModuleCat.{v} B.{v}) (P : TensorOver K.{v} D.{v} M.{v} Z → Prop)
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (ht : ∀ x m, P (gen Z x m)) (x : TensorOver K.{v} D.{v} M.{v} Z) : P x := by
  obtain ⟨x, rfl⟩ := (Balancing K.{v} D.{v} M.{v} Z).mkQ_surjective x
  induction x using TensorProduct.induction_on with
  | zero =>
    have h := (Balancing K.{v} D.{v} M.{v} Z).mkQ.map_zero
    erw [h]
    exact h0
  | tmul x y => exact ht x y
  | add x y hx hy =>
    erw [LinearMap.map_add]
    exact ha _ _ hx hy

private theorem y_right_range (y : Y.{v}) : ∃ y' : Y.{v}, rop e.{v} • y = lop e.{v} • y' := by
  let y' : Y.{v} := (show H.{v} from y) + inr (show H.{v} from y).fst
  refine ⟨y', ?_⟩
  have h := sub_eq_iff_eq_add.mp (y_delta y)
  apply h.trans
  apply Eq.trans _ (y_left e.{v} y').symm
  have hL := congrArg (fun z : Y.{v} => (inr (e.{v} * (show H.{v} from y).fst) : H.{v}) + (show H.{v} from z))
    (y_left e.{v} y)
  apply hL.trans
  apply TrivSqZeroExt.ext
  · change 0 + e.{v} * (show H.{v} from y).fst = e.{v} * ((show H.{v} from y).fst + 0)
    rw [zero_add, add_zero]
  · change e.{v} * (show H.{v} from y).fst + e.{v} * (show H.{v} from y).snd =
      e.{v} * ((show H.{v} from y).snd + (show H.{v} from y).fst)
    rw [mul_add, add_comm]

private theorem tensor_t_zero (Z : ModuleCat.{v} B.{v})
    (h : ∀ z : Z, ∃ z' : Z, rop e.{v} • z = lop e.{v} • z')
    (v : TensorOver K.{v} D.{v} M.{v} Z) : t (TensorOver K.{v} D.{v} M.{v} Z) v = 0 := by
  apply gen_induction Z (fun v => t (TensorOver K.{v} D.{v} M.{v} Z) v = 0) _ _ _ v
  · exact smul_zero (dOp e.{v})
  · intro x y hx hy
    change (op e.{v} : (D.{v})ᵐᵒᵖ) • (x + y) = 0
    rw [smul_add]
    exact (congrArg₂ (· + ·) hx hy).trans (add_zero _)
  · intro x m
    obtain ⟨x', hx'⟩ := h x
    change (op e.{v} : (D.{v})ᵐᵒᵖ) • gen Z x m = 0
    erw [gen_smul, hx', ← gen_balance]
    have hm : (op e.{v} : (D.{v})ᵐᵒᵖ) • m = (0 : OverField K.{v} M.{v}) := tM m
    erw [hm]
    change (Balancing K.{v} D.{v} M.{v} Z).mkQ (_ ⊗ₜ[K.{v}] (0 : OverField K.{v} M.{v})) = 0
    exact (congrArg (Balancing K.{v} D.{v} M.{v} Z).mkQ
      (TensorProduct.tmul_zero (R := K.{v}) (OverField K.{v} M.{v}) (show OverField K.{v} (RightPart K.{v} D.{v} Z) from x'))).trans
      (Balancing K.{v} D.{v} M.{v} Z).mkQ.map_zero

private theorem tTW (v : TensorOver K.{v} D.{v} M.{v} W.{v}) : t (TensorOver K.{v} D.{v} M.{v} W.{v}) v = 0 :=
  tensor_t_zero W.{v} (fun w => ⟨w, (w_right e.{v} w).trans (w_left e.{v} w).symm⟩) v

private theorem tTY (v : TensorOver K.{v} D.{v} M.{v} Y.{v}) : t (TensorOver K.{v} D.{v} M.{v} Y.{v}) v = 0 :=
  tensor_t_zero Y.{v} y_right_range v

private def oneTensor (Z : ModuleCat.{v} B.{v}) (z : OverField K.{v} (RightPart K.{v} D.{v} Z))
    (h : ∀ v : TensorOver K.{v} D.{v} M.{v} Z, t (TensorOver K.{v} D.{v} M.{v} Z) v = 0) :
    M.{v} ⟶ TensorOver K.{v} D.{v} M.{v} Z :=
  aHom ((Balancing K.{v} D.{v} M.{v} Z).mkQ.toAddMonoidHom.comp
    (TensorProduct.mk K.{v} (OverField K.{v} (RightPart K.{v} D.{v} Z)) (OverField K.{v} M.{v}) z).toAddMonoidHom) (fun m => by
      rw [h, tM]
      exact map_zero _)

private theorem oneTensor_apply (Z : ModuleCat.{v} B.{v}) (z : OverField K.{v} (RightPart K.{v} D.{v} Z)) (h) (m : M.{v}) :
    oneTensor Z z h m = gen Z z m := rfl

private theorem gen_regular (x : OverField K.{v} (RightPart K.{v} D.{v} W.{v})) (m : OverField K.{v} M.{v}) :
    gen W.{v} x m = gen W.{v} (show D.{v} from (1 : D.{v})) (op (show D.{v} from x) • m) := by
  erw [gen_balance, w_left, mul_one]

private abbrev FT (Z : ModuleCat.{v} B.{v}) : ModuleCat.{v} (D.{v})ᵐᵒᵖ :=
  ModuleCat.of (D.{v})ᵐᵒᵖ (FieldTensor K.{v} D.{v} M.{v} Z)

private def residueTensor : FieldTensor K.{v} D.{v} M.{v} W.{v} →ₗ[K.{v}] K.{v} :=
  (TensorProduct.lid K.{v} K.{v}).toLinearMap.comp
    (TensorProduct.map
      (baseLinear (RightPart K.{v} D.{v} W.{v}) (TrivSqZeroExt.fstHom K.{v} K.{v} K.{v}).toRingHom.toAddMonoidHom)
      (baseLinear M.{v} (AddMonoidHom.id K.{v})))

private theorem residueTensor_tmul (x : OverField K.{v} (RightPart K.{v} D.{v} W.{v})) (m : OverField K.{v} M.{v}) :
    residueTensor (x ⊗ₜ[K.{v}] m) = (show D.{v} from x).fst * (show K.{v} from m) := by
  change (TensorProduct.lid K.{v} K.{v})
    (TensorProduct.map (baseLinear (RightPart K.{v} D.{v} W.{v})
      (TrivSqZeroExt.fstHom K.{v} K.{v} K.{v}).toRingHom.toAddMonoidHom)
      (baseLinear M.{v} (AddMonoidHom.id K.{v})) (x ⊗ₜ[K.{v}] m)) = _
  rw [TensorProduct.map_tmul, TensorProduct.lid_tmul]
  rfl

private def residueFT : FT W.{v} ⟶ M.{v} :=
  aHom residueTensor.toAddMonoidHom (fun v => by
    erw [tM]
    change residueTensor ((op e.{v} : (D.{v})ᵐᵒᵖ) • v) = 0
    induction v using TensorProduct.induction_on with
    | zero =>
      erw [smul_zero, map_zero]
    | tmul x m =>
      erw [TensorProduct.smul_tmul', residueTensor_tmul]
      change (show D.{v} from (rop e.{v} • (show W.{v} from x) : W.{v})).fst * (show K.{v} from m) = 0
      erw [w_right, coeff]
      exact zero_mul _
    | add x y hx hy =>
      erw [smul_add, map_add, hx, hy, add_zero])

private def toSimple : TensorOver K.{v} D.{v} M.{v} W.{v} ⟶ M.{v} :=
  ModuleCat.ofHom (Y := M.{v}) ((Balancing K.{v} D.{v} M.{v} W.{v}).liftQ residueFT.hom (by
    apply Submodule.span_le.mpr
    rintro v ⟨a, m, x, rfl⟩
    apply LinearMap.mem_ker.mpr
    erw [residueFT.hom.map_sub]
    change residueTensor (x ⊗ₜ[K.{v}] ((op a : (D.{v})ᵐᵒᵖ) • m)) -
      residueTensor ((lop a • (show W.{v} from x)) ⊗ₜ[K.{v}] m) = 0
    erw [residueTensor_tmul, residueTensor_tmul, m_smul, w_left, TrivSqZeroExt.fst_mul]
    rw [← mul_assoc, mul_comm (show D.{v} from x).fst a.fst, sub_self]))

private theorem toSimple_gen (x : OverField K.{v} (RightPart K.{v} D.{v} W.{v})) (m : OverField K.{v} M.{v}) :
    toSimple (gen W.{v} x m) = ((show D.{v} from x).fst * (show K.{v} from m) : K.{v}) :=
  residueTensor_tmul x m

private def tensorUnit : TensorOver K.{v} D.{v} M.{v} W.{v} ≅ M.{v} where
  hom := toSimple
  inv := oneTensor W.{v} (show D.{v} from (1 : D.{v})) tTW
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change oneTensor W.{v} (show D.{v} from (1 : D.{v})) tTW (toSimple x) = x
    refine gen_induction W.{v} (fun v => oneTensor W.{v} (show D.{v} from (1 : D.{v})) tTW (toSimple v) = v) ?_ ?_ ?_ x
    · change (oneTensor W.{v} (show D.{v} from (1 : D.{v})) tTW).hom (toSimple.hom 0) = _
      erw [map_zero]
    · intro a b ha hb
      change (oneTensor W.{v} (show D.{v} from (1 : D.{v})) tTW).hom (toSimple.hom (a + b)) = _
      erw [map_add, map_add, ha, hb]
    · intro a m
      erw [oneTensor_apply, toSimple_gen]
      exact (gen_regular a m).symm
  inv_hom_id := by
    apply m_hom_ext
    exact toSimple_gen (show D.{v} from (1 : D.{v})) (show K.{v} from (1 : K.{v}))

private theorem tensorMap_gen {Z Z' : ModuleCat.{v} B.{v}} (f : Z ⟶ Z')
    (z : OverField K.{v} (RightPart K.{v} D.{v} Z)) (m : OverField K.{v} M.{v}) :
    TensorMap K.{v} D.{v} M.{v} f (gen Z z m) = gen Z' (f z) m := by
  let fRight : OverField K.{v} (RightPart K.{v} D.{v} Z) →ₗ[(D.{v})ᵐᵒᵖ] OverField K.{v} (RightPart K.{v} D.{v} Z') :=
    ((ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeRight : (D.{v})ᵐᵒᵖ →ₐ[K.{v}] B.{v}).toRingHom).map f).hom
  exact congrArg (Balancing K.{v} D.{v} M.{v} Z').mkQ
    (TensorProduct.AlgebraTensorModule.map_tmul fRight (LinearMap.id (R := K.{v})) z m)

private theorem tensorSplit : IsSplitEpi (TensorMap K.{v} D.{v} M.{v} wp) := by
  let s := oneTensor Y.{v} (show H.{v} from (1 : H.{v})) tTY
  have hs : s ≫ TensorMap K.{v} D.{v} M.{v} wp = tensorUnit.inv := by
    apply m_hom_ext
    exact tensorMap_gen wp (show H.{v} from (1 : H.{v})) (show K.{v} from (1 : K.{v}))
  exact IsSplitEpi.mk' ⟨tensorUnit.hom ≫ s, by
    rw [Category.assoc, hs, tensorUnit.hom_inv_id]⟩

private theorem dFinite : Module.Finite K.{v} D.{v} := by
  letI : Finite D.{v} := inferInstanceAs (Finite (K.{v} × K.{v}))
  infer_instance

end

end OMA.DualCounterexample

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359956.main) := by
  intro h
  have hc := @h OMA.DualCounterexample.K OMA.DualCounterexample.D
    inferInstance inferInstance inferInstance OMA.DualCounterexample.dFinite
    _ _ _ _ _ _ _ _ _
    OMA.DualCounterexample.aAlmost OMA.DualCounterexample.wAlmost
    ⟨OMA.DualCounterexample.tensorUnit⟩
  exact hc.2.2.2.2.2.2.2.1 OMA.DualCounterexample.tensorSplit
