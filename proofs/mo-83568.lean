import OMAStatements.S_mo_83568

/-!
# Counterexample to mo-83568

Consider the commutative Noetherian ring `R = ℚ × ℚ[X]`, graded by
`𝒜 0 = {(q, C c) | q, c : ℚ}` and `𝒜 (k + 1) = {(0, c * X^(k + 1)) | c : ℚ}`.
Then `𝒜 0 ≃+* ℚ × ℚ` is Artinian, while `I = ker fst = {0} × ℚ[X]` has height `0`
and `J = ker (eval 0 ∘ snd) = ℚ × (X)` strictly contains the prime ideal `ker snd = ℚ × {0}`,
so `I` and `J` are maximal homogeneous ideals of unequal heights (`0 ≠ J.height`).
-/

namespace OMA.Disproof_mo_83568

noncomputable section

open Polynomial DirectSum

private abbrev CounterR : Type := ℚ × Polynomial ℚ

private def degZero : AddSubgroup CounterR where
  carrier := {p : CounterR | p.2 = Polynomial.C (p.2.coeff 0)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a.2 + b.2 = Polynomial.C ((a.2 + b.2).coeff 0)
    conv_lhs => rw [ha, hb]
    simp [map_add]
  neg_mem' {a} ha := by
    change -a.2 = Polynomial.C ((-a.2).coeff 0)
    conv_lhs => rw [ha]
    simp

private def degPos (k : ℕ) : AddSubgroup CounterR where
  carrier := {p : CounterR | p.1 = 0 ∧ p.2 = Polynomial.monomial (k + 1) (p.2.coeff (k + 1))}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rcases ha with ⟨ha1, ha2⟩
    rcases hb with ⟨hb1, hb2⟩
    refine ⟨by simp [ha1, hb1], ?_⟩
    change a.2 + b.2 = Polynomial.monomial (k + 1) ((a.2 + b.2).coeff (k + 1))
    conv_lhs => rw [ha2, hb2]
    simp [map_add]
  neg_mem' {a} ha := by
    rcases ha with ⟨ha1, ha2⟩
    refine ⟨by simp [ha1], ?_⟩
    change -a.2 = Polynomial.monomial (k + 1) ((-a.2).coeff (k + 1))
    conv_lhs => rw [ha2]
    simp

private def grading : ℕ → AddSubgroup CounterR
  | 0 => degZero
  | k + 1 => degPos k

private lemma zero_pair_monomial_mem (n : ℕ) (c : ℚ) :
    ((0 : ℚ), Polynomial.monomial n c) ∈ grading n := by
  cases n with
  | zero =>
    change Polynomial.monomial 0 c = Polynomial.C ((Polynomial.monomial 0 c).coeff 0)
    simp
  | succ k =>
    refine ⟨rfl, ?_⟩
    change Polynomial.monomial (k + 1) c =
      Polynomial.monomial (k + 1) ((Polynomial.monomial (k + 1) c).coeff (k + 1))
    simp

private lemma fst_pair_zero_mem (q : ℚ) : (q, (0 : Polynomial ℚ)) ∈ grading 0 := by
  change (0 : Polynomial ℚ) = Polynomial.C ((0 : Polynomial ℚ).coeff 0)
  simp

private instance instGradedMonoid : SetLike.GradedMonoid grading where
  one_mem := by
    change (1 : Polynomial ℚ) = Polynomial.C ((1 : Polynomial ℚ).coeff 0)
    simp
  mul_mem i j x y hx hy := by
    cases i with
    | zero =>
      cases j with
      | zero =>
        change x.2 * y.2 = Polynomial.C ((x.2 * y.2).coeff 0)
        have hx' : x.2 = Polynomial.C (x.2.coeff 0) := hx
        have hy' : y.2 = Polynomial.C (y.2.coeff 0) := hy
        rw [hx', hy', ← map_mul, Polynomial.coeff_C_zero]
      | succ k =>
        rw [zero_add]
        rcases hy with ⟨hy1, hy2⟩
        have hx' : x.2 = Polynomial.C (x.2.coeff 0) := hx
        refine ⟨by simp [hy1], ?_⟩
        change x.2 * y.2 = Polynomial.monomial (k + 1) ((x.2 * y.2).coeff (k + 1))
        rw [hx', hy2, ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, zero_add]
        simp
    | succ i =>
      cases j with
      | zero =>
        rw [add_zero]
        rcases hx with ⟨hx1, hx2⟩
        have hy' : y.2 = Polynomial.C (y.2.coeff 0) := hy
        refine ⟨by simp [hx1], ?_⟩
        change x.2 * y.2 = Polynomial.monomial (i + 1) ((x.2 * y.2).coeff (i + 1))
        rw [hx2, hy', ← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial, add_zero]
        simp
      | succ j =>
        rcases hx with ⟨hx1, hx2⟩
        rcases hy with ⟨hy1, hy2⟩
        refine ⟨by simp [hx1, hy1], ?_⟩
        change x.2 * y.2 = Polynomial.monomial (i + 1 + j + 1) ((x.2 * y.2).coeff (i + 1 + j + 1))
        rw [hx2, hy2, Polynomial.monomial_mul_monomial]
        have hidx : i + 1 + (j + 1) = i + 1 + j + 1 := rfl
        rw [hidx, Polynomial.coeff_monomial_same]

private def inlZeroHom : ℚ →+ grading 0 where
  toFun q := ⟨(q, 0), fst_pair_zero_mem q⟩
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)

private def sndMonomialHom (n : ℕ) : ℚ →+ grading n where
  toFun c := ⟨(0, Polynomial.monomial n c), zero_pair_monomial_mem n c⟩
  map_zero' := Subtype.ext (Prod.ext rfl (Polynomial.monomial_zero_right n))
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero 0).symm (map_add (Polynomial.monomial n) _ _))

private def polyDecompose : Polynomial ℚ →+ ⨁ n, grading n where
  toFun p :=
    Finsupp.liftAddHom (fun n => (DirectSum.of (fun k => grading k) n).comp (sndMonomialHom n))
      p.toFinsupp.coeff
  map_zero' := by
    rw [Polynomial.toFinsupp_zero, AddMonoidAlgebra.coeff_zero, map_zero]
  map_add' a b := by
    rw [Polynomial.toFinsupp_add, AddMonoidAlgebra.coeff_add, map_add]

private lemma polyDecompose_monomial (n : ℕ) (c : ℚ) :
    polyDecompose (Polynomial.monomial n c) =
      DirectSum.of (fun k => grading k) n (sndMonomialHom n c) := by
  simp [polyDecompose]

private lemma coe_polyDecompose (p : Polynomial ℚ) :
    DirectSum.coeAddMonoidHom grading (polyDecompose p) = (0, p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    exact Prod.ext (add_zero 0) rfl
  | monomial n c =>
    rw [polyDecompose_monomial, DirectSum.coeAddMonoidHom_of]
    rfl

private def decomposeHom : CounterR →+ ⨁ n, grading n :=
  ((DirectSum.of (fun k => grading k) 0).comp inlZeroHom).comp
      (AddMonoidHom.fst ℚ (Polynomial ℚ)) +
    polyDecompose.comp (AddMonoidHom.snd ℚ (Polynomial ℚ))

private lemma decomposeHom_apply (x : CounterR) :
    decomposeHom x =
      DirectSum.of (fun k => grading k) 0 (inlZeroHom x.1) + polyDecompose x.2 := rfl

private lemma decomposeHom_left_inv :
    (DirectSum.coeAddMonoidHom grading).comp decomposeHom = .id CounterR := by
  ext1 x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, decomposeHom_apply, map_add,
    DirectSum.coeAddMonoidHom_of, coe_polyDecompose]
  exact Prod.ext (add_zero x.1) (zero_add x.2)

private lemma decomposeHom_right_inv :
    decomposeHom.comp (DirectSum.coeAddMonoidHom grading) = .id (⨁ n, grading n) := by
  refine DirectSum.addHom_ext fun n x => ?_
  rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply,
    decomposeHom_apply]
  cases n with
  | zero =>
    have hx2 : x.1.2 = Polynomial.C (x.1.2.coeff 0) := x.2
    have hpoly : polyDecompose x.1.2 =
        DirectSum.of (fun k => grading k) 0 (sndMonomialHom 0 (x.1.2.coeff 0)) := by
      conv_lhs => rw [hx2, ← Polynomial.monomial_zero_left]
      exact polyDecompose_monomial 0 (x.1.2.coeff 0)
    rw [hpoly, ← map_add]
    congr 1
    apply Subtype.ext
    refine Prod.ext (add_zero x.1.1) ?_
    change 0 + Polynomial.monomial 0 (x.1.2.coeff 0) = x.1.2
    rw [zero_add, Polynomial.monomial_zero_left, ← hx2]
  | succ k =>
    rcases x with ⟨⟨q, f⟩, hq, hf⟩
    have hq' : q = 0 := hq
    have hf' : f = Polynomial.monomial (k + 1) (f.coeff (k + 1)) := hf
    have hzero : inlZeroHom q = 0 := Subtype.ext (Prod.ext hq' rfl)
    have hpoly : polyDecompose f =
        DirectSum.of (fun i => grading i) (k + 1) (sndMonomialHom (k + 1) (f.coeff (k + 1))) := by
      conv_lhs => rw [hf']
      exact polyDecompose_monomial (k + 1) (f.coeff (k + 1))
    rw [hzero, map_zero, zero_add, hpoly]
    congr 1
    exact Subtype.ext (Prod.ext hq'.symm hf'.symm)

private instance instDecomposition : DirectSum.Decomposition grading where
  decompose' := decomposeHom
  left_inv := DFunLike.congr_fun decomposeHom_left_inv
  right_inv := DFunLike.congr_fun decomposeHom_right_inv

private instance instGradedRing : GradedRing grading where

private def gradeZeroEquiv : (ℚ × ℚ) ≃+* grading 0 where
  toFun p := ⟨(p.1, Polynomial.C p.2), by
    change Polynomial.C p.2 = Polynomial.C ((Polynomial.C p.2).coeff 0)
    simp⟩
  invFun x := (x.1.1, x.1.2.coeff 0)
  left_inv p := Prod.ext rfl (Polynomial.coeff_C_zero)
  right_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (by simp))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (by simp))

private lemma gradeZero_artinian : IsArtinianRing (grading 0) :=
  gradeZeroEquiv.isArtinianRing

private lemma ker_isMaximal_of_surjective {f : CounterR →+* ℚ} (hf : Function.Surjective f) :
    (RingHom.ker f).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => one_ne_zero (by rw [RingHom.mem_ker, map_one] at h1; exact h1),
    fun K x hJK hxJ hxK => ?_⟩
  have hfx : f x ≠ 0 := by simpa [RingHom.mem_ker] using hxJ
  obtain ⟨y, hy⟩ := hf (f x)⁻¹
  have hsub : 1 - x * y ∈ RingHom.ker f := by
    simp [RingHom.mem_ker, hy, mul_inv_cancel₀ hfx]
  have hmem : 1 - x * y + x * y ∈ K := K.add_mem (hJK hsub) (K.mul_mem_right y hxK)
  simpa only [sub_add_cancel] using hmem

private lemma isMaximalHomogeneous_of_isMaximal {I : Ideal CounterR}
    (hh : I.IsHomogeneous grading) (hm : I.IsMaximal) :
    OMA.S_mo_83568.IsMaximalHomogeneous grading I :=
  ⟨hh, hm.ne_top, fun _ _ hIJ hJtop => (hm.eq_of_le hJtop hIJ).symm⟩

private def idealI : Ideal CounterR := RingHom.ker (RingHom.fst ℚ (Polynomial ℚ))

private lemma idealI_homogeneous : idealI.IsHomogeneous grading := by
  intro i x hx
  have hx1 : x.1 = 0 := hx
  have hpair : x = (0, x.2) := Prod.ext hx1 rfl
  rw [hpair]
  change ((DirectSum.decompose grading ((0 : ℚ), x.2) i : CounterR)).1 = 0
  generalize x.2 = f
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show ((0 : ℚ), p + q) = (0, p) + (0, q) from Prod.ext (add_zero 0).symm rfl,
      DirectSum.decompose_add]
    simp [hp, hq]
  | monomial n c =>
    rw [DirectSum.decompose_of_mem _ (zero_pair_monomial_mem n c), DirectSum.coe_of_apply]
    split_ifs <;> simp

private lemma idealI_maximal : idealI.IsMaximal :=
  ker_isMaximal_of_surjective fun q => ⟨(q, 0), rfl⟩

private lemma idealI_height_zero : idealI.height = 0 := by
  have : idealI.IsPrime := idealI_maximal.isPrime
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨idealI_maximal.isPrime, bot_le⟩, fun P ⟨hP, _⟩ hPI => ?_⟩
  intro x hx
  have hx1 : x.1 = 0 := hx
  have hmul : ((1 : ℚ), (0 : Polynomial ℚ)) * x ∈ P := by
    have hzero : ((1 : ℚ), (0 : Polynomial ℚ)) * x = 0 :=
      Prod.ext (by simp [hx1]) (zero_mul x.2)
    rw [hzero]
    exact P.zero_mem
  rcases hP.mem_or_mem hmul with h1 | hxP
  · have h1I : ((1 : ℚ), (0 : Polynomial ℚ)) ∈ idealI := hPI h1
    change (1 : ℚ) = 0 at h1I
    exact absurd h1I one_ne_zero
  · exact hxP

private def idealJ : Ideal CounterR :=
  RingHom.ker ((Polynomial.evalRingHom (0 : ℚ)).comp (RingHom.snd ℚ (Polynomial ℚ)))

private lemma decompose_zero_pair_degZero (p : Polynomial ℚ) :
    ((DirectSum.decompose grading ((0 : ℚ), p) 0 : CounterR)).2.coeff 0 = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show ((0 : ℚ), p + q) = (0, p) + (0, q) from Prod.ext (add_zero 0).symm rfl,
      DirectSum.decompose_add]
    simp [hp, hq]
  | monomial n c =>
    rw [DirectSum.decompose_of_mem _ (zero_pair_monomial_mem n c), DirectSum.coe_of_apply]
    split_ifs with h
    · subst h
      rfl
    · simp [Polynomial.coeff_monomial, h]

private lemma idealJ_homogeneous : idealJ.IsHomogeneous grading := by
  intro i x hx
  change (DirectSum.decompose grading x i : CounterR).2.eval 0 = 0
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  cases i with
  | zero =>
    have hx0 : x.2.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact hx
    have hsplit : x = (x.1, (0 : Polynomial ℚ)) + ((0 : ℚ), x.2) :=
      Prod.ext (add_zero x.1).symm (zero_add x.2).symm
    rw [hsplit, DirectSum.decompose_add]
    simp [DirectSum.decompose_of_mem_same _ (fst_pair_zero_mem x.1),
      decompose_zero_pair_degZero, hx0]
  | succ k =>
    have hmem := (DirectSum.decompose grading x (k + 1)).2
    have h2 : (DirectSum.decompose grading x (k + 1) : CounterR).2 =
        Polynomial.monomial (k + 1)
          ((DirectSum.decompose grading x (k + 1) : CounterR).2.coeff (k + 1)) := hmem.2
    rw [h2]
    simp

private lemma idealJ_maximal : idealJ.IsMaximal :=
  ker_isMaximal_of_surjective fun q => ⟨(0, Polynomial.C q), by simp⟩

private def idealP0 : Ideal CounterR := RingHom.ker (RingHom.snd ℚ (Polynomial ℚ))

private lemma idealP0_lt_idealJ : idealP0 < idealJ := by
  refine lt_of_le_of_ne (fun x hx => ?_) ?_
  · have hx2 : x.2 = 0 := hx
    change x.2.eval 0 = 0
    simp [hx2]
  · intro heq
    have hX : ((0 : ℚ), Polynomial.X) ∈ idealJ := by
      change (Polynomial.X : Polynomial ℚ).eval 0 = 0
      simp
    rw [← heq] at hX
    change (Polynomial.X : Polynomial ℚ) = 0 at hX
    exact Polynomial.X_ne_zero hX

private lemma idealJ_height_pos : idealJ.height ≠ 0 := by
  have hP0 : idealP0.IsPrime := RingHom.ker_isPrime (RingHom.snd ℚ (Polynomial ℚ))
  have hJ : idealJ.IsPrime := idealJ_maximal.isPrime
  have hle : idealP0.height + 1 ≤ idealJ.height :=
    @Ideal.height_add_one_le_of_lt_of_isPrime _ _ _ _ hP0 hJ idealP0_lt_idealJ
  intro h0
  rw [h0] at hle
  simp at hle

end

end OMA.Disproof_mo_83568

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83568.main) := by
  intro hmain
  have hEq : OMA.Disproof_mo_83568.idealI.height = OMA.Disproof_mo_83568.idealJ.height :=
    hmain OMA.Disproof_mo_83568.CounterR OMA.Disproof_mo_83568.grading
      OMA.Disproof_mo_83568.gradeZero_artinian
      OMA.Disproof_mo_83568.idealI OMA.Disproof_mo_83568.idealJ
      (OMA.Disproof_mo_83568.isMaximalHomogeneous_of_isMaximal
        OMA.Disproof_mo_83568.idealI_homogeneous OMA.Disproof_mo_83568.idealI_maximal)
      (OMA.Disproof_mo_83568.isMaximalHomogeneous_of_isMaximal
        OMA.Disproof_mo_83568.idealJ_homogeneous OMA.Disproof_mo_83568.idealJ_maximal)
  rw [OMA.Disproof_mo_83568.idealI_height_zero] at hEq
  exact OMA.Disproof_mo_83568.idealJ_height_pos hEq.symm
