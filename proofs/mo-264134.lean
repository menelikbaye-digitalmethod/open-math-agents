import OMAStatements.S_mo_264134
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Polynomial.Derivative

namespace OMA.S_mo_264134

universe u

private theorem signedAmalgam {L : Type u} [Group L] (H A B : Subgroup L)
    (t : L) (ht : t * t = 1) (htA : t ∈ A) (htB : t ∈ B) (hout : t ∉ H)
    (hcover : ∀ g, g ∈ H ∨ g * t ∈ H)
    (hconj : ∀ h : H, t * (h : L) * t ∈ H)
    (hH : IsAmalgam (A.subgroupOf H) (B.subgroupOf H)) :
    IsAmalgam A B := by
  classical
  intro D _ a b hab
  let restrict (S : Subgroup L) (f : S →* D) : S.subgroupOf H →* D :=
    f.comp {
      toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have compat (g : H) (ha : g ∈ A.subgroupOf H) (hb : g ∈ B.subgroupOf H) :
      restrict A a ⟨g, ha⟩ = restrict B b ⟨g, hb⟩ := hab g ha hb
  obtain ⟨F, ⟨hFA, hFB⟩, huniq⟩ := hH D (restrict A a) (restrict B b) compat
  let s := a ⟨t, htA⟩
  have hsB : s = b ⟨t, htB⟩ := hab t htA htB
  have hs : s * s = 1 := by
    rw [← map_mul]
    exact (congrArg a (Subtype.ext ht)).trans (map_one a)
  have htt (g : L) : g * t * t = g := by rw [mul_assoc, ht, mul_one]
  have hss (d : D) : d * s * s = d := by rw [mul_assoc, hs, mul_one]
  have hshift (h : H) : (h : L) * t ∉ H := by
    intro hmem
    apply hout
    simpa using H.mul_mem (H.inv_mem h.property) hmem
  let c : H →* H := {
    toFun := fun h => ⟨t * (h : L) * t, hconj h⟩
    map_one' := by apply Subtype.ext; simpa using ht
    map_mul' := by
      intro g h
      apply Subtype.ext
      change t * ((g : L) * (h : L)) * t =
        t * (g : L) * t * (t * (h : L) * t)
      simp only [← mul_assoc, htt] }
  let cD : D →* D := {
    toFun := fun d => s * d * s
    map_one' := by simpa using hs
    map_mul' := by
      intro d e
      simp only [← mul_assoc, hss] }
  have conjugation_on (S : Subgroup L) (f : S →* D) (htS : t ∈ S)
      (hsS : f ⟨t, htS⟩ = s) (hF : ∀ z : S.subgroupOf H, F z = restrict S f z)
      (h : S.subgroupOf H) : F (c h) = cD (F h) := by
    have hm : c (h : H) ∈ S.subgroupOf H := S.mul_mem (S.mul_mem htS h.property) htS
    calc
      F (c h) = restrict S f ⟨c h, hm⟩ := hF ⟨c h, hm⟩
      _ = f (⟨t, htS⟩ * ⟨h.val.val, h.property⟩ * ⟨t, htS⟩) := rfl
      _ = cD (F h) := by
        change _ = s * F h * s
        rw [map_mul, map_mul, hsS, hF h]
        rfl
  let fA := (cD.comp F).comp (A.subgroupOf H).subtype
  let fB := (cD.comp F).comp (B.subgroupOf H).subtype
  obtain ⟨J, _, hJ⟩ := hH D fA fB (fun _ _ _ => rfl)
  have conjugation : F.comp c = cD.comp F :=
    (hJ _ ⟨conjugation_on A a htA rfl hFA, conjugation_on B b htB hsB.symm hFB⟩).trans
      (hJ _ ⟨fun _ => rfl, fun _ => rfl⟩).symm
  have hFC (h : H) : F (c h) = s * F h * s := DFunLike.congr_fun conjugation h
  let eval (g : L) : D :=
    if hg : g ∈ H then F ⟨g, hg⟩ else F ⟨g * t, (hcover g).resolve_left hg⟩ * s
  have even (h : H) : eval h = F h := by simp [eval, h.property]
  have odd (h : H) : eval ((h : L) * t) = F h * s := by
    simp only [eval, dif_neg (hshift h)]
    exact congrArg (fun z : H => F z * s) (Subtype.ext (htt h))
  have decompose (g : L) : (∃ h : H, (h : L) = g) ∨ (∃ h : H, (h : L) * t = g) :=
    (hcover g).imp (fun hg => ⟨⟨g, hg⟩, rfl⟩) (fun hg => ⟨⟨g * t, hg⟩, htt g⟩)
  let E : L →* D := {
    toFun := eval
    map_one' := by simpa using even (1 : H)
    map_mul' := by
      intro g h
      rcases decompose g with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
        rcases decompose h with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · change eval ((x * y : H) : L) = _
        rw [even (x * y), even x, even y, map_mul]
      · rw [even, odd, ← mul_assoc]
        change eval (((x * y : H) : L) * t) = _
        rw [odd, map_mul, mul_assoc]
      · rw [odd, even]
        have he : (x : L) * t * (y : L) = ((x * c y : H) : L) * t := by
          change _ = (x : L) * (t * (y : L) * t) * t
          rw [mul_assoc (x : L) t, mul_assoc (x : L), htt]
        rw [he, odd, map_mul, hFC, mul_assoc (F x), hss, ← mul_assoc]
      · rw [odd, odd]
        have he : (x : L) * t * ((y : L) * t) = (x * c y : H) := by
          change _ = (x : L) * (t * (y : L) * t)
          simp only [mul_assoc]
        rw [he, even, map_mul, hFC]
        simp only [mul_assoc] }
  have extension_on (S : Subgroup L) (f : S →* D) (htS : t ∈ S)
      (hsS : f ⟨t, htS⟩ = s) (hF : ∀ z : S.subgroupOf H, F z = restrict S f z)
      (g : S) : E (g : L) = f g := by
    change eval g = _
    rcases decompose g with ⟨h, he⟩ | ⟨h, he⟩
    · have hm : (h : L) ∈ S := by rw [he]; exact g.property
      calc
        eval g = eval h := congrArg eval he.symm
        _ = F h := even h
        _ = f ⟨h, hm⟩ := hF ⟨h, hm⟩
        _ = f g := congrArg f (Subtype.ext he)
    · have hm : (h : L) ∈ S := by
        have hm' := S.mul_mem g.property htS
        rw [← he, htt] at hm'
        exact hm'
      calc
        eval g = eval ((h : L) * t) := congrArg eval he.symm
        _ = F h * s := odd h
        _ = f ⟨h, hm⟩ * f ⟨t, htS⟩ := by rw [hF ⟨h, hm⟩, hsS]; rfl
        _ = f g := (map_mul f _ _).symm.trans (congrArg f (Subtype.ext he))
  refine ⟨E, ⟨extension_on A a htA rfl hFA, extension_on B b htB hsB.symm hFB⟩, ?_⟩
  intro E' ⟨hEA, hEB⟩
  have hEH : E'.comp H.subtype = F := huniq _ ⟨
    fun z => hEA ⟨z.val.val, z.property⟩, fun z => hEB ⟨z.val.val, z.property⟩⟩
  have hEt : E' t = s := hEA ⟨t, htA⟩
  apply MonoidHom.ext
  intro g
  rcases decompose g with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact (DFunLike.congr_fun hEH h).trans (even h).symm
  · rw [map_mul, hEt]
    exact (congrArg (fun d => d * s) (DFunLike.congr_fun hEH h)).trans (odd h).symm

open Function MulOpposite Polynomial

variable (k : Type u) [Field k]

private theorem weylRelation : y k * x k = x k * y k + 1 := by
  simpa only [x, y, map_mul, map_add, map_one] using
    RingQuot.mkAlgHom_rel k (WeylRel.weyl (k := k))

private noncomputable def liftWeyl {R : Type u} [Ring R] [Algebra k R]
    (a b : R) (h : b * a = a * b + 1) : Weyl k →ₐ[k] R :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (fun i => if i then b else a), by
    intro _ _ hr
    cases hr
    simpa only [map_mul, map_add, map_one, FreeAlgebra.lift_ι_apply, Bool.false_eq_true,
      if_false, if_true] using h⟩

@[simp] private theorem liftWeyl_x {R : Type u} [Ring R] [Algebra k R]
    (a b : R) (h : b * a = a * b + 1) : liftWeyl k a b h (x k) = a := by simp [liftWeyl, x]

@[simp] private theorem liftWeyl_y {R : Type u} [Ring R] [Algebra k R]
    (a b : R) (h : b * a = a * b + 1) : liftWeyl k a b h (y k) = b := by simp [liftWeyl, y]

private theorem weylHomExt {R : Type u} [Ring R] [Algebra k R]
    {f g : Weyl k →ₐ[k] R} (hx : f (x k) = g (x k)) (hy : f (y k) = g (y k)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  cases i
  · exact hx
  · exact hy

private noncomputable def flipOp : Weyl k →ₐ[k] (Weyl k)ᵐᵒᵖ :=
  liftWeyl k (op (x k)) (op (-y k)) (unop_injective (by
    change x k * -y k = -y k * x k + 1
    calc
      x k * (-y k) = -(x k * y k) := mul_neg (x k) (y k)
      _ = -(y k * x k) + 1 := by rw [weylRelation, neg_add, add_assoc, neg_add_cancel, add_zero]
      _ = -y k * x k + 1 := congrArg (fun z : Weyl k => z + 1) (neg_mul (y k) (x k)).symm))

@[simp] private theorem flipOp_x : flipOp k (x k) = op (x k) := by simp [flipOp]

@[simp] private theorem flipOp_y : flipOp k (y k) = op (-y k) := by simp [flipOp]

private noncomputable def flipLinear : Weyl k →ₗ[k] Weyl k :=
  (opLinearEquiv k).symm.toLinearMap.comp (flipOp k).toLinearMap

private theorem flipLinear_apply (a : Weyl k) : flipLinear k a = unop (flipOp k a) := rfl

@[simp] private theorem flipLinear_x : flipLinear k (x k) = x k := by
  simp [flipLinear_apply]

@[simp] private theorem flipLinear_y : flipLinear k (y k) = -y k := by
  simp [flipLinear_apply]

@[simp] private theorem flipLinear_one : flipLinear k 1 = 1 := by
  simp [flipLinear_apply]

private theorem flipLinear_mul (a b : Weyl k) :
    flipLinear k (a * b) = flipLinear k b * flipLinear k a := by
  simp [flipLinear_apply]

private theorem flipLinear_involutive : Involutive (flipLinear k) := by
  have he : (flipOp k).op.comp (flipOp k) = (AlgEquiv.opOp k (Weyl k)).toAlgHom := by
    apply weylHomExt k
    · change op (flipOp k (unop (flipOp k (x k)))) = op (op (x k))
      simp
    · change op (flipOp k (unop (flipOp k (y k)))) = op (op (y k))
      simp
  intro a
  exact congrArg (fun b => unop (unop b)) (DFunLike.congr_fun he a)

private noncomputable def flip : G k :=
  ⟨LinearEquiv.ofInvolutive (flipLinear k) (flipLinear_involutive k),
    ⟨flipLinear_one k, Or.inr (flipLinear_mul k)⟩⟩

private theorem flip_order : flip k * flip k = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext
  exact flipLinear_involutive k

private theorem weyl_one_ne_zero : (1 : Weyl k) ≠ 0 := by
  let multX : Module.End k k[X] := {
    toFun := fun p => X * p
    map_add' := fun p q => mul_add _ _ _
    map_smul' := fun a p => mul_smul_comm _ _ _ }
  let repr : Weyl k →ₐ[k] Module.End k k[X] :=
    liftWeyl k multX derivative (by
      apply LinearMap.ext
      intro p
      simp only [Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]
      change derivative ((X : k[X]) * p) = X * derivative p + p
      rw [derivative_mul, derivative_X, one_mul, add_comm])
  intro h
  have h' : (1 : Module.End k k[X]) = 0 := by
    simpa using congrArg repr h
  exact one_ne_zero (congrArg (fun f : Module.End k k[X] => f 1) h')

private theorem flip_outside : flip k ∉ ordinary k := by
  intro hf
  have hf' : PreservesMul k (flip k).val := hf
  have e : x k * y k = y k * x k := by
    apply (flip k).val.injective
    change flipLinear k (x k * y k) = flipLinear k (y k * x k)
    exact (hf' _ _).trans (flipLinear_mul k _ _).symm
  have : x k * y k + 0 = x k * y k + 1 := by
    simpa only [add_zero, ← e] using weylRelation k
  exact weyl_one_ne_zero k (add_left_cancel this).symm

private theorem flip_stabilizes {V : Submodule k (Weyl k)}
    (hV : ∀ a ∈ V, flipLinear k a ∈ V) : flip k ∈ stabilizer k V := by
  change Submodule.map (flipLinear k) V = V
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact hV a ha
  · intro a ha
    exact ⟨flipLinear k a, hV a ha, flipLinear_involutive k a⟩

private theorem flip_span_stable (s : Set (Weyl k))
    (h : ∀ a ∈ s, flipLinear k a ∈ Submodule.span k s) :
    ∀ a ∈ Submodule.span k s, flipLinear k a ∈ Submodule.span k s := by
  have hle : Submodule.span k s ≤ (Submodule.span k s).comap (flipLinear k) :=
    Submodule.span_le.mpr h
  exact fun _ ha => hle ha

private theorem flip_affine : flip k ∈ affine k := by
  apply flip_stabilizes k
  apply flip_span_stable k
  intro a ha
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl <;> simp only [flipLinear_one, flipLinear_x, flipLinear_y,
    Submodule.neg_mem_iff] <;> apply Submodule.subset_span <;> simp

private theorem flip_polynomial (p : k[X]) : flipLinear k (aeval (x k) p) = aeval (x k) p := by
  have power (n : ℕ) : flipLinear k (x k ^ n) = x k ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        flipLinear k (x k ^ (n + 1)) = flipLinear k (x k * x k ^ n) :=
          congrArg (flipLinear k) (pow_succ' _ _)
        _ = x k ^ (n + 1) := by rw [flipLinear_mul, flipLinear_x, ih, pow_succ]
  rw [aeval_eq_sum_range, map_sum]
  simp only [map_smul, power]

private theorem flip_triangular : flip k ∈ triangular k := by
  constructor <;> apply flip_stabilizes k
  · apply flip_span_stable k
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> simp only [flipLinear_one, flipLinear_x] <;>
      apply Submodule.subset_span <;> simp
  · intro a ha
    rw [Submodule.mem_sup] at ha ⊢
    obtain ⟨p, hp, q, hq, rfl⟩ := ha
    refine ⟨flipLinear k p, ?_, flipLinear k q, ?_, (map_add _ _ _).symm⟩
    · change p ∈ Algebra.adjoin k {x k} at hp
      change flipLinear k p ∈ Algebra.adjoin k {x k}
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hp ⊢
      obtain ⟨p', rfl⟩ := hp
      exact ⟨p', (flip_polynomial k p').symm⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
      simp [map_smul, flipLinear_y, Submodule.mem_span_singleton.mpr ⟨c, rfl⟩]

private theorem flip_cover (g : G k) : g ∈ ordinary k ∨ g * flip k ∈ ordinary k := by
  rcases g.property.2 with hg | hg
  · exact Or.inl hg
  · right
    intro a b
    change g.val (flipLinear k (a * b)) = g.val (flipLinear k a) * g.val (flipLinear k b)
    rw [flipLinear_mul, hg]

private theorem flip_conj (g : ordinary k) : flip k * (g : G k) * flip k ∈ ordinary k := by
  have hg : PreservesMul k g.val.val := g.property
  intro a b
  change flipLinear k (g.val.val (flipLinear k (a * b))) =
    flipLinear k (g.val.val (flipLinear k a)) * flipLinear k (g.val.val (flipLinear k b))
  rw [flipLinear_mul k a b, hg, flipLinear_mul]

end OMA.S_mo_264134

open OMA.S_mo_264134 in
theorem OMA.solution : type_of% @OMA.S_mo_264134.main := by
  intro k _ _ h
  exact signedAmalgam (ordinary k) (affine k) (triangular k)
    (flip k) (flip_order k) (flip_affine k) (flip_triangular k) (flip_outside k)
    (flip_cover k) (flip_conj k) h
