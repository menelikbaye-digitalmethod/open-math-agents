import OMAStatements.S_wpc_sha_finite
import Mathlib

-- Credit: @samuelkahessay
namespace OMA.R_wpc_sha_finite_R1

open Classical OMA.S_wpc_sha_finite

/-- Modularity, expressed by agreement of normalized Fourier coefficients. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- The analytic rank zero and one finiteness theorem. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨
      deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) →
    Finite (TateShafarevichClasses E)

/-- Primary finiteness in the remaining analytic ranks. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∀ p : ℕ, p.Prime → Finite {x : TateShafarevichClasses E //
      ∃ (k : ℕ) (c : LocalCocycles E), Quot.mk _ c = x ∧
        ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, (p ^ k : ℕ) • c.val g = galoisAction E g P - P}

/-- Eventual absence of prime torsion in the remaining analytic ranks. -/
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0 →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p → ∀ c : LocalCocycles E,
      (∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, p • c.val g = galoisAction E g P - P) →
      ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, c.val g = galoisAction E g P - P

variable {E : WeierstrassCurve ℚ} {K : Type} [Field K] [CharZero K]

lemma act_one (P : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E (1 : Field.absoluteGaloisGroup K) P = P := by cases P <;> rfl

lemma act_mul (g h : Field.absoluteGaloisGroup K) (P : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E (g * h) P = galoisAction E g (galoisAction E h P) := by cases P <;> rfl

lemma act_add (g : Field.absoluteGaloisGroup K) (P Q : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E g (P + Q) = galoisAction E g P + galoisAction E g Q := map_add _ _ _

lemma act_sub (g : Field.absoluteGaloisGroup K) (P Q : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E g (P - Q) = galoisAction E g P - galoisAction E g Q := map_sub _ _ _

lemma act_nsmul (g : Field.absoluteGaloisGroup K) (n : ℕ) (P : CurvePoints E (AlgebraicClosure K)) :
    galoisAction E g (n • P) = n • galoisAction E g P := map_nsmul _ _ _

lemma closure_algebraic (a : Algebra ℚ (AlgebraicClosure ℚ)) :
    @Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) _ _ a := by
  convert! AlgebraicClosure.isAlgebraic ℚ using 1
  apply Subsingleton.elim

lemma closure_compact [a : Algebra ℚ (AlgebraicClosure ℚ)] :
    CompactSpace (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) := by
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, closure_algebraic a⟩
  infer_instance

lemma embeddings_conjugate (e f : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ s : Field.absoluteGaloisGroup ℚ, ∀ x, e (fieldAut s x) = f x := by
  let : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, closure_algebraic _⟩
  let s := f.restrictNormal' (AlgebraicClosure ℚ)
  exact ⟨{ s.toRingEquiv with commutes' := fun q => map_ratCast s.toRingEquiv q },
    fun x => f.restrictNormal_commutes (AlgebraicClosure ℚ) x⟩

lemma compatible_points (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (g : Field.absoluteGaloisGroup K) (h : Field.absoluteGaloisGroup ℚ)
    (compat : ∀ x, e (fieldAut h x) = fieldAut g (e x))
    (P : CurvePoints E (AlgebraicClosure ℚ)) :
    pointMap E e (galoisAction E h P) = galoisAction E g (pointMap E e P) := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
    exact ⟨compat x, compat y⟩

lemma fixed_embedding {c : Cochain E}
    (hc : ∀ g h, c (g * h) = c g + galoisAction E g (c h))
    (hl : IsLocalCoboundary E c K) (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    ∃ P : CurvePoints E (AlgebraicClosure K),
      ∀ g h, (∀ x, e (fieldAut h x) = fieldAut g (e x)) →
        pointMap E e (c h) = galoisAction E g P - P := by
  obtain ⟨f, Q, hQ⟩ := hl
  obtain ⟨s, hs⟩ := embeddings_conjugate e f
  refine ⟨Q - pointMap E e (c s), fun g h he => ?_⟩
  let t := s⁻¹ * h * s
  have ht : h * s = s * t := by simp [t, mul_assoc]
  have hst (x) : fieldAut s (fieldAut t x) = fieldAut h (fieldAut s x) :=
    congrArg (fun u => fieldAut u x) ht.symm
  have hf (x) : f (fieldAut t x) = fieldAut g (f x) := by rw [← hs, hst, he, hs]
  have hpoints (P : CurvePoints E (AlgebraicClosure ℚ)) :
      pointMap E e (galoisAction E s P) = pointMap E f P := by
    cases P with
    | zero => rfl
    | some x y hxy =>
      apply (WeierstrassCurve.Affine.Point.some.injEq ..).mpr
      exact ⟨hs x, hs y⟩
  have heq := congrArg (pointMap E e) ((hc h s).symm.trans ((congrArg c ht).trans (hc s t)))
  rw [map_add, map_add, compatible_points e g h he, hpoints, hQ g t hf] at heq
  rw [act_sub]
  abel_nf at heq ⊢
  grind

lemma cocycle_kernel {c : Cochain E}
    (hc : ∀ g h, c (g * h) = c g + galoisAction E g (c h)) :
    ∃ U : Subgroup (Field.absoluteGaloisGroup ℚ), (U : Set _) = {g | c g = 0} := by
  have h1 : c 1 = 0 := by simpa [act_one] using hc 1 1
  refine ⟨{ carrier := {g | c g = 0}, one_mem' := h1, mul_mem' := ?_, inv_mem' := ?_ }, rfl⟩
  · intro g h hg hh
    change c (g * h) = 0
    rw [hc, show c g = 0 from hg, show c h = 0 from hh]
    rfl
  · intro g hg
    have h := hc g⁻¹ g
    simpa [show c g = 0 from hg, h1, galoisAction] using h.symm

lemma cocycle_torsion (c : LocalCocycles E) :
    ∃ n : ℕ, 0 < n ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
      ∀ g, n • c.val g = galoisAction E g P - P := by
  classical
  have hc := c.property.2.1
  obtain ⟨U, hU⟩ := cocycle_kernel hc
  have : CompactSpace (Field.absoluteGaloisGroup ℚ) :=
    by unfold Field.absoluteGaloisGroup; exact closure_compact
  have := U.quotient_finite_of_isOpen (hU ▸ c.property.1)
  let T := Field.absoluteGaloisGroup ℚ ⧸ U
  let : Fintype T := Fintype.ofFinite _
  let v : T → CurvePoints E (AlgebraicClosure ℚ) := fun q => c.val q.out
  have hv (g : Field.absoluteGaloisGroup ℚ) : v (QuotientGroup.mk g) = c.val g := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (s := U) g
    have hz : c.val u = 0 := (show (u : Field.absoluteGaloisGroup ℚ) ∈ {g | c.val g = 0} from
      hU ▸ u.property)
    simp [v, hu, hc, hz, galoisAction]
  let S := ∑ q : T, v q
  refine ⟨Fintype.card T, Fintype.card_pos, -S, fun g => ?_⟩
  have shift (q : T) : v (g • q) = c.val g + galoisAction E g (v q) := by
    obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q
    change v (QuotientGroup.mk (g * r)) = _
    rw [hv, hv, hc]
  have perm := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm T) v
  change (∑ q : T, v (g • q)) = S at perm
  simp only [shift, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at perm
  change _ = (pointMap E _) (-S) - (-S)
  rw [map_neg]
  simp only [S, map_sum]
  change _ = -(∑ q : T, galoisAction E g (v q)) - -S
  rw [← perm]
  abel

lemma local_add {a b : Cochain E}
    (ha : ∀ g h, a (g * h) = a g + galoisAction E g (a h))
    (hb : ∀ g h, b (g * h) = b g + galoisAction E g (b h))
    (h₁ : IsLocalCoboundary E a K) (h₂ : IsLocalCoboundary E b K) :
    IsLocalCoboundary E (a + b) K := by
  have := closure_algebraic (inferInstance : Algebra ℚ (AlgebraicClosure ℚ))
  let e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨P, hP⟩ := fixed_embedding ha h₁ e
  obtain ⟨Q, hQ⟩ := fixed_embedding hb h₂ e
  refine ⟨e, P + Q, fun g h hh => ?_⟩
  simp only [Pi.add_apply, map_add, hP g h hh, hQ g h hh, act_add]
  abel

lemma local_neg {a : Cochain E} (ha : IsLocalCoboundary E a K) :
    IsLocalCoboundary E (-a) K := by
  obtain ⟨e, P, hP⟩ := ha
  refine ⟨e, -P, fun g h hh => ?_⟩
  simp [hP g h hh, galoisAction]
  abel

lemma local_zero : IsLocalCoboundary E 0 K := by
  have := closure_algebraic (inferInstance : Algebra ℚ (AlgebraicClosure ℚ))
  exact ⟨IsAlgClosed.lift, 0, by simp [galoisAction]⟩

lemma cocycle_subgroup (E : WeierstrassCurve ℚ) :
    ∃ L : AddSubgroup (Cochain E), (L : Set _) = Set.range (fun d : LocalCocycles E => d.val) := by
  classical
  refine ⟨{ carrier := Set.range (fun d : LocalCocycles E => d.val),
            zero_mem' := ?_, add_mem' := ?_, neg_mem' := ?_ }, rfl⟩
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    have hc (g h) : (a.val + b.val) (g * h) =
        (a.val + b.val) g + galoisAction E g ((a.val + b.val) h) := by
      simp only [Pi.add_apply, a.property.2.1, b.property.2.1, act_add]
      abel
    obtain ⟨U, hU⟩ := cocycle_kernel hc
    have ho : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) := by
      obtain ⟨V, hV⟩ := cocycle_kernel a.property.2.1
      obtain ⟨W, hW⟩ := cocycle_kernel b.property.2.1
      apply U.isOpen_of_mem_nhds (g := 1)
      apply Filter.mem_of_superset (Filter.inter_mem
        ((hV ▸ a.property.1 : IsOpen (V : Set (Field.absoluteGaloisGroup ℚ))).mem_nhds V.one_mem)
        ((hW ▸ b.property.1 : IsOpen (W : Set (Field.absoluteGaloisGroup ℚ))).mem_nhds W.one_mem))
      rw [hV, hW, hU]
      rintro g ⟨h₁, h₂⟩
      exact (congrArg₂ (· + ·) h₁ h₂).trans (zero_add 0)
    refine ⟨⟨a.val + b.val, hU ▸ ho, hc, ?_, ?_⟩, rfl⟩
    · exact local_add a.property.2.1 b.property.2.1 a.property.2.2.1 b.property.2.2.1
    · intro p hp
      exact local_add a.property.2.1 b.property.2.1 (a.property.2.2.2 p hp) (b.property.2.2.2 p hp)
  · refine ⟨⟨0, ?_, ?_, local_zero, fun p _ => local_zero⟩, rfl⟩ <;> simp [galoisAction]
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨-a.val, ?_, ?_, local_neg a.property.2.2.1,
      fun p hp => local_neg (a.property.2.2.2 p hp)⟩, rfl⟩
    · simpa only [Pi.neg_apply, neg_eq_zero] using a.property.1
    · intro g h
      simp [a.property.2.1, galoisAction, add_comm]

/-- Present the raw quotient by an additive group quotient, retaining the exact
criterion that a multiple of a representative vanishes. -/
lemma presentation (E : WeierstrassCurve ℚ) :
    ∃ (A : Type) (_ : AddCommGroup A) (e : TateShafarevichClasses E ≃ A),
      ∀ (n : ℕ) (c : LocalCocycles E), n • e (Quot.mk _ c) = 0 ↔
        ∃ P : CurvePoints E (AlgebraicClosure ℚ),
          ∀ g, n • c.val g = galoisAction E g P - P := by
  classical
  obtain ⟨L, hL⟩ := cocycle_subgroup E
  let δ : CurvePoints E (AlgebraicClosure ℚ) →+ Cochain E :=
    { toFun := fun P g => galoisAction E g P - P
      map_zero' := by ext g; simp [galoisAction]
      map_add' := by intro x y; funext g; simp only [act_add, Pi.add_apply]; abel }
  let D := δ.range.comap L.subtype
  let A := L ⧸ D
  let rep (c : LocalCocycles E) : L := ⟨c.val, by change c.val ∈ (L : Set (Cochain E)); rw [hL]; exact ⟨c, rfl⟩⟩
  let mk := QuotientAddGroup.mk' D
  have rel (c d : LocalCocycles E) :
      mk (rep c) = mk (rep d) ↔ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, d.val g = c.val g + (galoisAction E g P - P) := by
    rw [eq_comm]
    change (QuotientAddGroup.mk (rep d) : A) = QuotientAddGroup.mk (rep c) ↔ _
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change (∃ P, δ P = d.val - c.val) ↔ _
    constructor
    · rintro ⟨P, hP⟩
      exact ⟨P, fun g => by have h := congrFun hP g; change galoisAction E g P - P = d.val g - c.val g at h; rw [h]; abel⟩
    · rintro ⟨P, hP⟩
      refine ⟨P, funext fun g => ?_⟩
      change galoisAction E g P - P = d.val g - c.val g
      rw [hP]; abel
  let q : TateShafarevichClasses E → A :=
    Quot.lift (fun c => mk (rep c)) fun c d h => (rel c d).2 h
  have inj : Function.Injective q := by
    intro x y
    induction x using Quot.ind with | _ c => induction y using Quot.ind with
      | _ d => exact fun h => Quot.sound ((rel c d).1 h)
  have sur : Function.Surjective q := by
    intro x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective D x
    obtain ⟨c, hc⟩ : r.val ∈ Set.range (fun c : LocalCocycles E => c.val) := hL ▸ r.property
    exact ⟨Quot.mk _ c, congrArg mk (Subtype.ext hc)⟩
  refine ⟨A, inferInstance, Equiv.ofBijective q ⟨inj, sur⟩, fun n c => ?_⟩
  change n • mk (rep c) = 0 ↔ _
  rw [← map_nsmul]
  change (QuotientAddGroup.mk (n • rep c) : A) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  change (∃ P, δ P = n • c.val) ↔ _
  exact ⟨fun ⟨P, hP⟩ => ⟨P, fun g => (congrFun hP g).symm⟩,
    fun ⟨P, hP⟩ => ⟨P, funext fun g => (hP g).symm⟩⟩

/-- A torsion group with finite primary components and bounded prime support
is the image of a finite product of its primary components. -/
lemma finite_of_primary {A : Type} [AddCommGroup A]
    (tors : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (primary : ∀ p : ℕ, p.Prime → Finite (AddCommGroup.primaryComponent A p))
    (B : ℕ) (bound : ∀ p : ℕ, p.Prime → B < p → ∀ x : A, p • x = 0 → x = 0) :
    Finite A := by
  classical
  let I := {i : Fin (B + 1) // (i : ℕ).Prime}
  let C (i : I) := AddCommGroup.primaryComponent A (i.val : ℕ)
  have (i : I) : Finite (C i) := primary _ i.property
  let total : (∀ i : I, C i) →+ A :=
    { toFun := fun v => ∑ i, (v i : A)
      map_zero' := by simp
      map_add' := by intro x y; simp [Finset.sum_add_distrib] }
  have part (p k : ℕ) (hp : p.Prime) (x : A) (hx : p ^ k • x = 0) : x ∈ total.range := by
    by_cases h : p ≤ B
    · let i : I := ⟨⟨p, by omega⟩, hp⟩
      let v : C i := ⟨x, k, hx⟩
      refine ⟨Pi.single (M := fun j => ↥(C j)) i v, ?_⟩
      change (∑ j : I, ((Pi.single (M := fun j => ↥(C j)) i v j : C j) : A)) = x
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · suffices x = 0 by rw [this]; exact total.range.zero_mem
      induction k generalizing x with
      | zero => simpa using hx
      | succ k ih =>
        apply ih x
        apply bound p hp (by omega)
        simpa [pow_succ', mul_smul] using hx
  have split (n : ℕ) : 0 < n → ∀ x : A, n • x = 0 → x ∈ total.range := by
    induction n using Nat.recOnPrimeCoprime with
    | zero => omega
    | prime_pow p k hp => exact fun _ x hx => part p k hp x hx
    | coprime a b ha hb hab ia ib =>
      intro _ x hx
      have hax : a • x ∈ total.range := ib (by omega) _ (by rwa [← mul_smul, mul_comm])
      have hbx : b • x ∈ total.range := ia (by omega) _ (by rwa [← mul_smul])
      have h := total.range.add_mem (total.range.zsmul_mem hax (a.gcdA b))
        (total.range.zsmul_mem hbx (a.gcdB b))
      have bez := Nat.gcd_eq_gcd_ab a b
      rw [hab.gcd_eq_one] at bez
      rw [← natCast_zsmul x a, ← natCast_zsmul x b, ← mul_smul, ← mul_smul, ← add_smul,
        mul_comm (a.gcdA b), mul_comm (a.gcdB b), ← bez] at h
      simpa using h
  apply Finite.of_surjective total
  intro x
  obtain ⟨n, hn, hx⟩ := tors x
  exact split n hn x hx

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_wpc_sha_finite.main := by
  intro modular low primary support E hE
  obtain ⟨N, hN, f, hf⟩ := modular E
  have : NeZero N := ⟨hN.ne'⟩
  by_cases h₀ : ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0
  · by_cases h₁ : deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0
    · obtain ⟨B, hB⟩ := support E N f hf h₀ h₁
      obtain ⟨A, instA, e, he⟩ := presentation E
      have repr (x : A) : ∃ c : LocalCocycles E, Quot.mk _ c = e.symm x :=
        Quot.exists_rep _
      have : Finite A := by
        apply finite_of_primary (B := B)
        · intro x
          obtain ⟨c, hc⟩ := repr x
          obtain ⟨n, hn, h⟩ := cocycle_torsion c
          exact ⟨n, hn, by simpa [hc] using (he n c).2 h⟩
        · intro p hp
          have := primary E N f hf h₀ h₁ p hp
          let embed (x : AddCommGroup.primaryComponent A p) :
              {y : TateShafarevichClasses E //
                ∃ (k : ℕ) (c : LocalCocycles E), Quot.mk _ c = y ∧
                  ∃ P : CurvePoints E (AlgebraicClosure ℚ),
                    ∀ g, (p ^ k : ℕ) • c.val g = galoisAction E g P - P} := by
            refine ⟨e.symm x.val, ?_⟩
            obtain ⟨k, hk⟩ := x.property
            obtain ⟨c, hc⟩ := repr x.val
            exact ⟨k, c, hc, (he _ c).1 (by simpa [hc] using hk)⟩
          exact Finite.of_injective embed fun x y h =>
            Subtype.ext (e.symm.injective (congrArg Subtype.val h))
        · intro p hp hBp x hx
          obtain ⟨c, hc⟩ := repr x
          have h := hB p hp hBp c ((he p c).1 (by simpa [hc] using hx))
          simpa [hc] using (he 1 c).2 (by simpa using h)
      exact Finite.of_injective e e.injective
    · exact low E N f hf (Or.inr h₁)
  · exact low E N f hf (Or.inl h₀)

end OMA.R_wpc_sha_finite_R1
