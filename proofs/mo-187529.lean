import OMAStatements.S_mo_187529

-- Problem: Rational conjugation of elements of a finite group (MathOverflow 187529)
-- Statement: statements/mo-187529.lean (OMA.S_mo_187529.main)
-- Proof outline:
-- 1. Embed `charField G` into the cyclotomic field `L = ℚ(ζ_n)` (`n = |G|`) via eigenspace
--    decomposition of `ρ x` (`(ρ x)^n = 1`); show `τ(χ(x)) = χ(x^k)` for `τ(ζ) = ζ^k`.
-- 2. Show complex characters separate conjugacy classes using Maschke's theorem on `ℂ[G]`
--    and the scalar action of central class sums `∑ h, h x h⁻¹` on simple `ℂ[G]`-submodules.
-- 3. Combine (1) and (2) with `AlgEquiv.liftNormal` and `IsCyclotomicExtension.autEquivPow`
--    to prove well-definedness of the `Gal(ℚ(A)/ℚ)`-action on `ConjClasses G` and orbit
--    coincidence with `RationallyConjugate`.

namespace OMA.P187529

open OMA.S_mo_187529

noncomputable section

private lemma trace_conj_group {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (h x : G) :
    LinearMap.trace ℂ V (ρ (h * x * h⁻¹)) = LinearMap.trace ℂ V (ρ x) := by
  have h1 : ρ (h * x * h⁻¹) = ρ h * (ρ x * ρ h⁻¹) := by
    simp [map_mul, mul_assoc]
  rw [h1, LinearMap.trace_mul_comm]
  have h2 : ρ x * ρ h⁻¹ * ρ h = ρ x := by
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  exact congrArg (LinearMap.trace ℂ V) h2

lemma trace_eq_of_mk_eq {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    LinearMap.trace ℂ V (ρ x) = LinearMap.trace ℂ V (ρ y) := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h)
  exact (trace_conj_group ρ g x).symm

section Cyclotomic

variable {G : Type} [Group G] [Fintype G]

private def rootZeta (G : Type) [Group G] [Fintype G] : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (Fintype.card G : ℂ))

private lemma rootZeta_isPrimitiveRoot (G : Type) [Group G] [Fintype G] :
    IsPrimitiveRoot (rootZeta G) (Fintype.card G) := by
  have hpos : Fintype.card G ≠ 0 := Nat.ne_of_gt Fintype.card_pos
  exact Complex.isPrimitiveRoot_exp (Fintype.card G) hpos

private def cycField (G : Type) [Group G] [Fintype G] : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {rootZeta G}

private lemma rootZeta_mem_cycField (G : Type) [Group G] [Fintype G] :
    rootZeta G ∈ cycField G :=
  IntermediateField.subset_adjoin ℚ {rootZeta G} (Set.mem_singleton (rootZeta G))

private lemma rootZeta_sub_isPrimitiveRoot (G : Type) [Group G] [Fintype G] :
    IsPrimitiveRoot (⟨rootZeta G, rootZeta_mem_cycField G⟩ : cycField G) (Fintype.card G) := by
  have hζ := rootZeta_isPrimitiveRoot G
  rw [IsPrimitiveRoot.iff_def] at hζ ⊢
  refine ⟨Subtype.ext hζ.1, fun l hl => hζ.2 l (congrArg Subtype.val hl)⟩

private instance cycField_isCyclotomic (G : Type) [Group G] [Fintype G] :
    let _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
    IsCyclotomicExtension {Fintype.card G} ℚ (cycField G) := by
  let _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  rw [IsCyclotomicExtension.iff_singleton]
  let r : cycField G := ⟨rootZeta G, rootZeta_mem_cycField G⟩
  have hr : IsPrimitiveRoot r (Fintype.card G) := rootZeta_sub_isPrimitiveRoot G
  refine ⟨⟨r, hr⟩, fun x => ?_⟩
  have hr_alg : IsAlgebraic ℚ r := by
    refine ⟨Polynomial.X ^ Fintype.card G - 1, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero Fintype.card_pos 1
    · simp [hr.pow_eq_one]
  have hadj_top : (IntermediateField.adjoin ℚ {r} : IntermediateField ℚ (cycField G)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (y : ℂ) ∈ IntermediateField.adjoin ℚ {rootZeta G} := y.2
    have hle : IntermediateField.adjoin ℚ {rootZeta G} ≤
        (IntermediateField.adjoin ℚ {r}).map (cycField G).val := by
      rw [IntermediateField.adjoin_simple_le_iff]
      exact ⟨r, IntermediateField.subset_adjoin ℚ {r} (Set.mem_singleton r), rfl⟩
    obtain ⟨z, hz, hzy⟩ := hle hy
    have : z = y := Subtype.ext hzy
    rwa [← this]
  have halg_top : Algebra.adjoin ℚ {r} = (⊤ : Subalgebra ℚ (cycField G)) :=
    Algebra.adjoin_eq_top_of_primitive_element hr_alg hadj_top
  have hsub : ({r} : Set (cycField G)) ⊆ {b : cycField G | b ^ Fintype.card G = 1} := by
    intro b hb
    rcases Set.mem_singleton_iff.1 hb with rfl
    exact hr.pow_eq_one
  have hx_top : x ∈ (⊤ : Subalgebra ℚ (cycField G)) := trivial
  rw [← halg_top] at hx_top
  exact Algebra.adjoin_mono hsub hx_top

private lemma trace_eq_sum_eigenspace {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (x : G) (k : ℕ) :
    let n := Fintype.card G
    let ζ := rootZeta G
    let f : Module.End ℂ V := ρ x
    LinearMap.trace ℂ V (ρ (x ^ k)) =
      ∑ j : Fin n, (Module.finrank ℂ (f.eigenspace (ζ ^ (j : ℕ))) : ℂ) * (ζ ^ (j : ℕ)) ^ k := by
  intro n ζ f
  have hpos : 0 < n := Fintype.card_pos
  have hn0 : n ≠ 0 := Nat.ne_of_gt hpos
  have : NeZero n := ⟨hn0⟩
  have hζ : IsPrimitiveRoot ζ n := rootZeta_isPrimitiveRoot G
  have hfn : f ^ n = 1 := by
    change (ρ x) ^ n = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  have hsep : (Polynomial.X ^ n - Polynomial.C (1 : ℂ)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.2 hn0) one_ne_zero
  have haeval : Polynomial.aeval f (Polynomial.X ^ n - Polynomial.C (1 : ℂ)) = 0 := by
    simp [hfn]
  have hss : f.IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree haeval
  let N : Fin n → Submodule ℂ V := fun j => f.eigenspace (ζ ^ (j : ℕ))
  have hinj : Function.Injective (fun j : Fin n => ζ ^ (j : ℕ)) := by
    intro a b hab
    exact Fin.ext (hζ.pow_inj a.isLt b.isLt hab)
  have hindep : iSupIndep N := (f.eigenspaces_iSupIndep).comp hinj
  have hsup : ⨆ j : Fin n, N j = ⊤ := by
    rw [← hss.iSup_eigenspace_eq_top]
    refine le_antisymm (iSup_le fun j => le_iSup (fun μ : ℂ => f.eigenspace μ) (ζ ^ (j : ℕ)))
      (iSup_le fun μ => ?_)
    by_cases hbot : f.eigenspace μ = ⊥
    · simp [hbot]
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hbot
      rw [Module.End.mem_eigenspace_iff] at hv
      have hvpow : (f ^ n) v = μ ^ n • v := by
        clear hbot hfn haeval hss hindep
        induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ', mul_comm]
      rw [hfn, Module.End.one_apply] at hvpow
      have hμn : μ ^ n = 1 := by
        have hsub : (1 - μ ^ n) • v = 0 := by
          rw [sub_smul, one_smul, ← hvpow, sub_self]
        rcases smul_eq_zero.1 hsub with h | h
        · exact (sub_eq_zero.1 h).symm
        · exact absurd h hv0
      obtain ⟨j, hj, hjζ⟩ := hζ.eq_pow_of_pow_eq_one hμn
      rw [← hjζ]
      exact le_iSup (fun j : Fin n => f.eigenspace (ζ ^ (j : ℕ))) ⟨j, hj⟩
  have hint : DirectSum.IsInternal N :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hindep hsup
  have hfk : ρ (x ^ k) = f ^ k := map_pow ρ x k
  have hpow_eig : ∀ (j : Fin n) (v : V), v ∈ N j → (f ^ k) v = (ζ ^ (j : ℕ)) ^ k • v := by
    intro j v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    clear hfk
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, pow_succ', mul_comm]
  have hmaps : ∀ j : Fin n, Set.MapsTo (ρ (x ^ k)) (N j) (N j) := by
    intro j v hv
    rw [SetLike.mem_coe] at hv ⊢
    rw [hfk, hpow_eig j v hv]
    exact (N j).smul_mem ((ζ ^ (j : ℕ)) ^ k) hv
  rw [LinearMap.trace_eq_sum_trace_restrict hint hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hres : (ρ (x ^ k)).restrict (hmaps j) = ((ζ ^ (j : ℕ)) ^ k) • LinearMap.id := by
    ext ⟨v, hv⟩
    change ((ρ (x ^ k)) v) = ((ζ ^ (j : ℕ)) ^ k) • v
    rw [hfk, hpow_eig j v hv]
  change (LinearMap.trace ℂ ↥(N j)) ((ρ (x ^ k)).restrict (hmaps j)) =
    (Module.finrank ℂ ↥(N j) : ℂ) * (ζ ^ (j : ℕ)) ^ k
  rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]

private lemma charField_le_cycField (G : Type) [Group G] [Fintype G] :
    charField G ≤ cycField G := by
  rw [charField, IntermediateField.adjoin_le_iff]
  rintro z ⟨V, _, _, _, ρ, x, rfl⟩
  have htr := trace_eq_sum_eigenspace (G := G) ρ x 1
  simp only [pow_one] at htr
  rw [htr]
  refine Subalgebra.sum_mem (cycField G).toSubalgebra fun j _ => ?_
  refine Subalgebra.mul_mem (cycField G).toSubalgebra ?_ ?_
  · exact (cycField G).natCast_mem _
  · exact (cycField G).pow_mem (rootZeta_mem_cycField G) (j : ℕ)

private lemma cycField_aut_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x : G) (τ : cycField G ≃ₐ[ℚ] cycField G) (k : ℕ)
    (hk : (τ ⟨rootZeta G, rootZeta_mem_cycField G⟩ : ℂ) = (rootZeta G) ^ k) :
    (τ ⟨LinearMap.trace ℂ V (ρ x), charField_le_cycField G (charVal ρ x).2⟩ : ℂ) =
      LinearMap.trace ℂ V (ρ (x ^ k)) := by
  have h1 := trace_eq_sum_eigenspace (G := G) ρ x 1
  have hk_tr := trace_eq_sum_eigenspace (G := G) ρ x k
  simp only [pow_one] at h1
  let ζ := rootZeta G
  let f : Module.End ℂ V := ρ x
  have hsum : (⟨LinearMap.trace ℂ V f, charField_le_cycField G (charVal ρ x).2⟩ : cycField G) =
      ∑ j : Fin (Fintype.card G),
        (Module.finrank ℂ (f.eigenspace (ζ ^ (j : ℕ))) : cycField G) *
          ⟨ζ, rootZeta_mem_cycField G⟩ ^ (j : ℕ) := by
    ext
    push_cast
    exact h1
  rw [hsum, map_sum]
  push_cast
  rw [hk_tr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_natCast, map_pow]
  push_cast
  rw [hk, pow_right_comm]

end Cyclotomic

section CharactersSeparate

private def classSum {G : Type} [Group G] [Fintype G] (z : G) : MonoidAlgebra ℂ G :=
  ∑ h : G, MonoidAlgebra.single (h * z * h⁻¹) (1 : ℂ)

private lemma classSum_comm {G : Type} [Group G] [Fintype G] (z : G) (a : MonoidAlgebra ℂ G) :
    classSum z * a = a * classSum z := by
  have hsingle : ∀ (g : G) (c : ℂ),
      classSum z * MonoidAlgebra.single g c = MonoidAlgebra.single g c * classSum z := by
    intro g c
    simp only [classSum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single,
      one_mul, mul_one]
    refine (Fintype.sum_bijective (g * ·) (Group.mulLeft_bijective g) _ _ fun h => ?_).symm
    congr 1
    group
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ hf₁ hf₂ => simp [mul_add, add_mul, hf₁, hf₂]
  | single g c => exact hsingle g c

lemma conj_of_forall_trace_eq {G : Type} [Group G] [Fintype G] (x y : G)
    (hxy : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), LinearMap.trace ℂ V (ρ x) = LinearMap.trace ℂ V (ρ y)) :
    ConjClasses.mk x = ConjClasses.mk y := by
  classical
  let A := MonoidAlgebra ℂ G
  have : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card, Nat.cast_ne_zero]
    exact Nat.ne_of_gt Fintype.card_pos⟩
  have hsimple_eq : ∀ S : Submodule A A, IsSimpleModule A S →
      ∀ v : S, classSum x • v = classSum y • v := by
    intro S hS v
    have : FiniteDimensional ℂ S := by
      change Module.Finite ℂ (S.restrictScalars ℂ)
      infer_instance
    have : Nontrivial S := IsSimpleModule.nontrivial A S
    let ρS : Representation ℂ G S :=
      { toFun := fun g =>
          { toFun := fun w => MonoidAlgebra.single g (1 : ℂ) • w
            map_add' := fun w₁ w₂ => smul_add _ _ _
            map_smul' := fun c w => by
              dsimp
              rw [smul_comm] }
        map_one' := by
          ext w
          simp
        map_mul' := fun g₁ g₂ => by
          ext w
          simp [Module.End.mul_apply, smul_smul, MonoidAlgebra.single_mul_single] }
    have act_const : ∀ z : G, ∃ μ : ℂ,
        (∀ w : S, classSum z • w = μ • w) ∧
        (Module.finrank ℂ S : ℂ) * μ =
          (Fintype.card G : ℂ) * LinearMap.trace ℂ S (ρS z) := by
      intro z
      let Lz : Module.End A S :=
        { toFun := fun w => classSum z • w
          map_add' := fun w₁ w₂ => smul_add _ _ _
          map_smul' := fun a w => by
            dsimp
            rw [smul_smul, classSum_comm, ← smul_smul] }
      let LzC : Module.End ℂ S := Lz.restrictScalars ℂ
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue LzC
      let EA : Submodule A S :=
        { carrier := LzC.eigenspace μ
          zero_mem' := (LzC.eigenspace μ).zero_mem
          add_mem' := fun ha hb => (LzC.eigenspace μ).add_mem ha hb
          smul_mem' := fun a w hw => by
            rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hw ⊢
            change Lz (a • w) = μ • (a • w)
            rw [Lz.map_smul]
            change a • LzC w = μ • (a • w)
            rw [hw, smul_comm] }
      have hEA_ne : EA ≠ ⊥ := by
        intro hbot
        apply hμ
        change LzC.eigenspace μ = ⊥
        exact congrArg (Submodule.restrictScalars ℂ) hbot
      have hEA_top : EA = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top EA).resolve_left hEA_ne
      have hact : ∀ w : S, classSum z • w = μ • w := by
        intro w
        have hw : w ∈ EA := hEA_top ▸ Submodule.mem_top
        rw [← SetLike.mem_coe] at hw
        change w ∈ LzC.eigenspace μ at hw
        rw [Module.End.mem_eigenspace_iff] at hw
        exact hw
      refine ⟨μ, hact, ?_⟩
      have hLz_eq : LzC = ∑ h : G, ρS (h * z * h⁻¹) := by
        ext w
        simp only [LzC, LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk,
          Lz, LinearMap.sum_apply, ρS, MonoidHom.coe_mk, OneHom.coe_mk, classSum, Finset.sum_smul]
      have hLz_μ : LzC = μ • LinearMap.id := LinearMap.ext hact
      have htr1 : LinearMap.trace ℂ S LzC = (Module.finrank ℂ S : ℂ) * μ := by
        rw [hLz_μ, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
      have htr2 : LinearMap.trace ℂ S LzC = (Fintype.card G : ℂ) * LinearMap.trace ℂ S (ρS z) := by
        rw [hLz_eq, map_sum]
        simp_rw [trace_conj_group ρS _ z]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact htr1.symm.trans htr2
    obtain ⟨μx, hax, htrx⟩ := act_const x
    obtain ⟨μy, hay, htry⟩ := act_const y
    have hμ : μx = μy := by
      have hfin : (Module.finrank ℂ S : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.ne_of_gt Module.finrank_pos)
      have heq : (Module.finrank ℂ S : ℂ) * μx = (Module.finrank ℂ S : ℂ) * μy := by
        rw [htrx, htry, hxy S ρS]
      exact mul_left_cancel₀ hfin heq
    rw [hax v, hay v, hμ]
  let Ksub : Submodule A A :=
    { carrier := {v : A | (classSum x - classSum y) • v = 0}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => by
        change (classSum x - classSum y) • (u + v) = 0
        change (classSum x - classSum y) • u = 0 at hu
        change (classSum x - classSum y) • v = 0 at hv
        rw [smul_add, hu, hv, add_zero]
      smul_mem' := fun a v hv => by
        change (classSum x - classSum y) • (a • v) = 0
        change (classSum x - classSum y) • v = 0 at hv
        simp only [smul_eq_mul, sub_mul] at hv ⊢
        rw [← mul_assoc (classSum x) a v, classSum_comm x a, mul_assoc a (classSum x) v,
          ← mul_assoc (classSum y) a v, classSum_comm y a, mul_assoc a (classSum y) v,
          ← mul_sub, hv, mul_zero] }
  have hsup : sSup {S : Submodule A A | IsSimpleModule A S} = ⊤ :=
    IsSemisimpleModule.sSup_simples_eq_top A A
  have hle : (⊤ : Submodule A A) ≤ Ksub := by
    rw [← hsup]
    refine sSup_le fun S hS v hv => ?_
    change (classSum x - classSum y) • v = 0
    rw [sub_smul, sub_eq_zero]
    exact congrArg Subtype.val (hsimple_eq S hS ⟨v, hv⟩)
  have h1 : (1 : A) ∈ Ksub := hle Submodule.mem_top
  have hdiff : classSum x - classSum y = 0 := by
    change (classSum x - classSum y) • (1 : A) = 0 at h1
    simpa [smul_eq_mul] using h1
  have hsum_eq : classSum x = classSum y := sub_eq_zero.1 hdiff
  have hcoeff_sum : ∀ (s : Finset G) (f : G → A) (z : G),
      (∑ h ∈ s, f h).coeff z = ∑ h ∈ s, (f h).coeff z := by
    intro s f z
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        Finset.sum_insert ha, ih]
  have hcoeff_single : ∀ (g z : G),
      (MonoidAlgebra.single g (1 : ℂ)).coeff z = if g = z then (1 : ℂ) else 0 := by
    intro g z
    simp [Finsupp.single_apply]
  have hx_coeff : (classSum x).coeff x ≠ 0 := by
    rw [classSum, hcoeff_sum]
    simp_rw [hcoeff_single]
    have hsum_nat : (∑ h : G, if h * x * h⁻¹ = x then (1 : ℂ) else 0) =
        ((Finset.univ.filter (fun h : G => h * x * h⁻¹ = x)).card : ℂ) := by
      simp [Finset.sum_boole]
    rw [hsum_nat, Nat.cast_ne_zero]
    have hne : (Finset.univ.filter (fun h : G => h * x * h⁻¹ = x)).Nonempty :=
      ⟨1, Finset.mem_filter.2 ⟨Finset.mem_univ 1, by simp⟩⟩
    exact Finset.card_ne_zero.2 hne
  rw [hsum_eq, classSum, hcoeff_sum] at hx_coeff
  obtain ⟨h, _, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx_coeff
  have hhy : h * y * h⁻¹ = x := by
    by_contra hne
    rw [hcoeff_single, if_neg hne] at hh
    exact hh rfl
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨h⁻¹, by rw [← hhy]; group⟩)

end CharactersSeparate

section MainProof

lemma lift_charField_aut {G : Type} [Group G] [Fintype G]
    (σ : charField G ≃ₐ[ℚ] charField G) :
    let _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
    ∃ (k : (ZMod (Fintype.card G))ˣ),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V) (x : G),
        (σ (charVal ρ x) : ℂ) = LinearMap.trace ℂ V (ρ (x ^ (k : ZMod (Fintype.card G)).val)) := by
  let n := Fintype.card G
  have : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let L := cycField G
  let hle := charField_le_cycField G
  let inc : charField G →ₐ[ℚ] L := IntermediateField.inclusion hle
  let _ : Algebra (charField G) L := inc.toAlgebra
  have _ : IsScalarTower ℚ (charField G) L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  let τ : L ≃ₐ[ℚ] L := σ.liftNormal L
  let r : L := ⟨rootZeta G, rootZeta_mem_cycField G⟩
  have hr : IsPrimitiveRoot r n := rootZeta_sub_isPrimitiveRoot G
  let k : (ZMod n)ˣ := hr.autToPow ℚ τ
  have hk_spec : τ r = r ^ (k : ZMod n).val := (hr.autToPow_spec ℚ τ).symm
  refine ⟨k, fun V _ _ _ ρ x => ?_⟩
  have hcomm := AlgEquiv.liftNormal_commutes σ L (charVal ρ x)
  have hlhs : (σ (charVal ρ x) : ℂ) = (τ ⟨LinearMap.trace ℂ V (ρ x), hle (charVal ρ x).2⟩ : ℂ) := by
    have h1 := congrArg (fun z : L => (z : ℂ)) hcomm
    exact h1.symm
  rw [hlhs]
  exact cycField_aut_trace ρ x τ (k : ZMod n).val (congrArg Subtype.val hk_spec)

private lemma cycField_aut_maps_charField {G : Type} [Group G] [Fintype G]
    (τ : cycField G ≃ₐ[ℚ] cycField G) (m : ℕ)
    (hm : (τ ⟨rootZeta G, rootZeta_mem_cycField G⟩ : ℂ) = (rootZeta G) ^ m) :
    ∀ z : ℂ, ∀ hz : z ∈ charField G, (τ ⟨z, charField_le_cycField G hz⟩ : ℂ) ∈ charField G := by
  let S : IntermediateField ℚ ℂ :=
    { carrier := {z : ℂ | ∃ hz : z ∈ cycField G, (τ ⟨z, hz⟩ : ℂ) ∈ charField G}
      algebraMap_mem' := fun q => ⟨(cycField G).algebraMap_mem q, by
        have hq : τ (algebraMap ℚ (cycField G) q) = algebraMap ℚ (cycField G) q := τ.commutes q
        change (τ (algebraMap ℚ (cycField G) q) : ℂ) ∈ charField G
        rw [hq]
        exact (charField G).algebraMap_mem q⟩
      zero_mem' := ⟨(cycField G).zero_mem, by
        change (τ 0 : ℂ) ∈ charField G
        rw [map_zero]
        exact (charField G).zero_mem⟩
      add_mem' := fun {a b} ⟨ha, hta⟩ ⟨hb, htb⟩ => ⟨(cycField G).add_mem ha hb, by
        change (τ (⟨a, ha⟩ + ⟨b, hb⟩) : ℂ) ∈ charField G
        rw [map_add]
        exact (charField G).add_mem hta htb⟩
      one_mem' := ⟨(cycField G).one_mem, by
        change (τ 1 : ℂ) ∈ charField G
        rw [map_one]
        exact (charField G).one_mem⟩
      mul_mem' := fun {a b} ⟨ha, hta⟩ ⟨hb, htb⟩ => ⟨(cycField G).mul_mem ha hb, by
        change (τ (⟨a, ha⟩ * ⟨b, hb⟩) : ℂ) ∈ charField G
        rw [map_mul]
        exact (charField G).mul_mem hta htb⟩
      inv_mem' := fun {a} ⟨ha, hta⟩ => ⟨(cycField G).inv_mem ha, by
        change (τ (⟨a, ha⟩⁻¹) : ℂ) ∈ charField G
        rw [map_inv₀]
        exact (charField G).inv_mem hta⟩ }
  have hle : charField G ≤ S := by
    rw [charField, IntermediateField.adjoin_le_iff]
    rintro z ⟨V, _, _, _, ρ, x, rfl⟩
    refine ⟨charField_le_cycField G (charVal ρ x).2, ?_⟩
    rw [cycField_aut_trace ρ x τ m hm]
    exact (charVal ρ (x ^ m)).2
  intro z hz
  obtain ⟨_, hmem⟩ := hle hz
  exact hmem

lemma restrict_cycField_aut {G : Type} [Group G] [Fintype G]
    (k : let _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
         (ZMod (Fintype.card G))ˣ) :
    ∃ (σ : charField G ≃ₐ[ℚ] charField G),
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V) (x : G),
        (σ (charVal ρ x) : ℂ) = LinearMap.trace ℂ V (ρ (x ^ (k : ZMod (Fintype.card G)).val)) := by
  let n := Fintype.card G
  have : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  let L := cycField G
  have h_irr : Irreducible (Polynomial.cyclotomic n ℚ) :=
    Polynomial.cyclotomic.irreducible_rat Fintype.card_pos
  let e := IsCyclotomicExtension.autEquivPow L h_irr
  let τ : L ≃ₐ[ℚ] L := e.symm k
  let ζ₀ := IsCyclotomicExtension.zeta n ℚ L
  have hζ₀ : IsPrimitiveRoot ζ₀ n := IsCyclotomicExtension.zeta_spec n ℚ L
  have aut_pow_r : ∀ (ψ : L ≃ₐ[ℚ] L) (u : (ZMod n)ˣ), e ψ = u →
      ψ ⟨rootZeta G, rootZeta_mem_cycField G⟩ =
        ⟨rootZeta G, rootZeta_mem_cycField G⟩ ^ (u : ZMod n).val := by
    intro ψ u hu
    have h1 : hζ₀.autToPow ℚ ψ = u := by
      have h2 := IsCyclotomicExtension.autEquivPow_apply L h_irr ψ
      exact Units.ext (congrArg Units.val (h2.symm.trans hu))
    have hψ_ζ₀ : ψ ζ₀ = ζ₀ ^ (u : ZMod n).val := by
      rw [← h1]
      exact (hζ₀.autToPow_spec ℚ ψ).symm
    let r : L := ⟨rootZeta G, rootZeta_mem_cycField G⟩
    have hr : IsPrimitiveRoot r n := rootZeta_sub_isPrimitiveRoot G
    obtain ⟨j, _, hj⟩ := hζ₀.eq_pow_of_pow_eq_one hr.pow_eq_one
    change ψ r = r ^ (u : ZMod n).val
    rw [← hj, map_pow, hψ_ζ₀, pow_right_comm]
  have hτ_r := aut_pow_r τ k (e.apply_symm_apply k)
  have hτ_inv_r := aut_pow_r τ.symm k⁻¹ (by change e (τ⁻¹) = k⁻¹; rw [map_inv, e.apply_symm_apply k])
  have hmaps : ∀ z : ℂ, ∀ hz : z ∈ charField G,
      (τ ⟨z, charField_le_cycField G hz⟩ : ℂ) ∈ charField G :=
    cycField_aut_maps_charField τ (k : ZMod n).val (congrArg Subtype.val hτ_r)
  have hmaps_inv : ∀ z : ℂ, ∀ hz : z ∈ charField G,
      (τ.symm ⟨z, charField_le_cycField G hz⟩ : ℂ) ∈ charField G :=
    cycField_aut_maps_charField τ.symm (k⁻¹ : (ZMod n)ˣ).val.val (congrArg Subtype.val hτ_inv_r)
  let σ : charField G ≃ₐ[ℚ] charField G :=
    { toFun := fun z => ⟨(τ ⟨z.1, charField_le_cycField G z.2⟩).1, hmaps z.1 z.2⟩
      invFun := fun z => ⟨(τ.symm ⟨z.1, charField_le_cycField G z.2⟩).1, hmaps_inv z.1 z.2⟩
      left_inv := fun z => Subtype.ext (by
        have h1 := congrArg Subtype.val (τ.symm_apply_apply ⟨z.1, charField_le_cycField G z.2⟩)
        simp)
      right_inv := fun z => Subtype.ext (by
        have h1 := congrArg Subtype.val (τ.apply_symm_apply ⟨z.1, charField_le_cycField G z.2⟩)
        simp)
      map_mul' := fun a b => Subtype.ext (by
        change (τ (⟨a.1, charField_le_cycField G a.2⟩ *
          ⟨b.1, charField_le_cycField G b.2⟩) : ℂ) = _
        rw [map_mul]; rfl)
      map_add' := fun a b => Subtype.ext (by
        change (τ (⟨a.1, charField_le_cycField G a.2⟩ +
          ⟨b.1, charField_le_cycField G b.2⟩) : ℂ) = _
        rw [map_add]; rfl)
      commutes' := fun q => Subtype.ext (by
        change (τ (algebraMap ℚ L q) : ℂ) = (algebraMap ℚ L q : ℂ)
        rw [τ.commutes q]) }
  refine ⟨σ, fun V _ _ _ ρ x => ?_⟩
  exact cycField_aut_trace ρ x τ (k : ZMod n).val (congrArg Subtype.val hτ_r)

lemma isConj_of_rationallyConjugate_aux {G : Type} [Group G] [Fintype G] {x y : G}
    (h : RationallyConjugate x y) :
    let _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
    ∃ (k : (ZMod (Fintype.card G))ˣ), ConjClasses.mk (x ^ (k : ZMod (Fintype.card G)).val) =
      ConjClasses.mk y := by
  let n := Fintype.card G
  have : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  obtain ⟨g, hg⟩ := h
  have hy_mem : y ∈ (Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom := by
    rw [hg]
    exact Subgroup.mem_zpowers y
  obtain ⟨z, hz, rfl⟩ := hy_mem
  have hgen : Subgroup.zpowers z = Subgroup.zpowers x := by
    have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
    apply Subgroup.map_injective hinj
    rw [MonoidHom.map_zpowers, hg]
  have hz_mem : z ∈ Subgroup.zpowers x := hz
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hz_mem
  have hx_mem : x ∈ Subgroup.zpowers z := by
    rw [hgen]
    exact Subgroup.mem_zpowers x
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 hx_mem
  have hxa : x ^ (m * a) = x := by
    rw [zpow_mul, hm, ha]
  have hdvd_ord : (orderOf x : ℤ) ∣ m * a - 1 := by
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_one, hxa]
    exact mul_inv_cancel x
  let d := orderOf x
  have hd_pos : 0 < d := orderOf_pos x
  have : NeZero d := ⟨Nat.ne_of_gt hd_pos⟩
  have hm_cop : IsUnit ((m : ZMod d)) := by
    refine IsUnit.of_mul_eq_one (a : ZMod d) ?_
    rw [← Int.cast_mul, ← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd_ord
  have hd_dvd : d ∣ n := orderOf_dvd_card
  obtain ⟨k, hk⟩ := ZMod.unitsMap_surjective hd_dvd hm_cop.unit
  refine ⟨k, ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨g, ?_⟩)⟩
  change g * (x ^ (k : ZMod n).val) * g⁻¹ = (MulAut.conj g) z
  change g * (x ^ (k : ZMod n).val) * g⁻¹ = g * z * g⁻¹
  congr 2
  rw [← hm]
  have hk_mod : ((k : ZMod n).val : ℤ) ≡ m [ZMOD d] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    have hk1 : (((k : ZMod n).val : ℤ) : ZMod d) =
        ((ZMod.unitsMap hd_dvd k : (ZMod d)ˣ) : ZMod d) := by
      simp [ZMod.unitsMap_def]
    rw [hk1, hk]
    simp
  have hsub : (d : ℤ) ∣ ((k : ZMod n).val : ℤ) - m := Int.modEq_iff_dvd.1 hk_mod.symm
  rw [← zpow_natCast, eq_comm, ← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one]
  exact Int.dvd_neg.1 (by simpa [neg_sub] using hsub)

lemma rationallyConjugate_of_conj_pow {G : Type} [Group G] [Fintype G]
    {x y : G} (k : let _ : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
                  (ZMod (Fintype.card G))ˣ)
    (hconj : ConjClasses.mk (x ^ (k : ZMod (Fintype.card G)).val) = ConjClasses.mk y) :
    RationallyConjugate x y := by
  let n := Fintype.card G
  have : NeZero n := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  obtain ⟨g, hg⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hconj)
  refine ⟨g, ?_⟩
  have hpow : Subgroup.zpowers (x ^ (k : ZMod n).val) = Subgroup.zpowers x := by
    refine le_antisymm ?_ ?_
    · exact Subgroup.zpowers_le.2 ((Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _)
    · rw [Subgroup.zpowers_le]
      let m : ℕ := (k⁻¹ : (ZMod n)ˣ).val.val
      have hm : ((k : ZMod n).val * m : ℕ) ≡ 1 [MOD n] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        simp [m]
      have hdvd : (n : ℤ) ∣ (((k : ZMod n).val * m : ℕ) : ℤ) - 1 := by
        exact Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hm).symm
      have hxpow : (x ^ (k : ZMod n).val) ^ m = x := by
        rw [← pow_mul, ← zpow_natCast, eq_comm, ← mul_inv_eq_one]
        nth_rw 1 [← zpow_one x]
        rw [← zpow_sub, ← Int.neg_sub, zpow_neg, inv_eq_one]
        have hdiv : (x ^ n) ^ (((((k : ZMod n).val * m : ℕ) : ℤ) - 1) / n) =
            x ^ ((((k : ZMod n).val * m : ℕ) : ℤ) - 1) := by
          rw [← zpow_natCast, ← zpow_mul, Int.mul_ediv_cancel' hdvd]
        rw [← hdiv, pow_card_eq_one, one_zpow]
      have hmem : (x ^ (k : ZMod n).val) ^ m ∈ Subgroup.zpowers (x ^ (k : ZMod n).val) :=
        (Subgroup.zpowers (x ^ (k : ZMod n).val)).pow_mem (Subgroup.mem_zpowers _) m
      rwa [hxpow] at hmem
  rw [← hpow, MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers hg

end MainProof

end

end OMA.P187529

theorem OMA.solution : type_of% @OMA.S_mo_187529.main := by
  intro G _ _
  have : NeZero (Fintype.card G) := ⟨Nat.ne_of_gt Fintype.card_pos⟩
  refine ⟨?_, ?_⟩
  · intro σ x
    obtain ⟨k, hk⟩ := OMA.P187529.lift_charField_aut σ
    refine ⟨ConjClasses.mk (x ^ (k : ZMod (Fintype.card G)).val), ?_, ?_⟩
    · intro y hy V _ _ _ ρ
      rw [hk V ρ x]
      exact OMA.P187529.trace_eq_of_mk_eq ρ hy.symm
    · intro c' hc'
      obtain ⟨y, hy⟩ := ConjClasses.exists_rep c'
      have heq : ConjClasses.mk (x ^ (k : ZMod (Fintype.card G)).val) = ConjClasses.mk y := by
        apply OMA.P187529.conj_of_forall_trace_eq
        intro V _ _ _ ρ
        rw [← hk V ρ x, hc' y hy V ρ]
      rw [← hy, ← heq]
  · intro x y
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨k, hk⟩ := OMA.P187529.lift_charField_aut σ
      have hconj : ConjClasses.mk (x ^ (k : ZMod (Fintype.card G)).val) = ConjClasses.mk y := by
        apply OMA.P187529.conj_of_forall_trace_eq
        intro V _ _ _ ρ
        rw [← hk V ρ x, hσ V ρ]
      exact OMA.P187529.rationallyConjugate_of_conj_pow k hconj
    · intro hrc
      obtain ⟨k, hk⟩ := OMA.P187529.isConj_of_rationallyConjugate_aux hrc
      obtain ⟨σ, hσ⟩ := OMA.P187529.restrict_cycField_aut k
      refine ⟨σ, fun V _ _ _ ρ => ?_⟩
      rw [hσ V ρ x]
      exact OMA.P187529.trace_eq_of_mk_eq ρ hk
