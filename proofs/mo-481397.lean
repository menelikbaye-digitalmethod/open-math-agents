import OMAStatements.S_mo_481397

open CategoryTheory ProfiniteGrp.ProfiniteCompletion
open OMA.S_mo_481397

/-- The universal permutation kernels are cofinal, by the regular action of each quotient. -/
private theorem testKernel_cofinal (N : FiniteIndexNormalSubgroup Words) :
    ∃ n, testKernel n ≤ N := by
  classical
  let Q := Words ⧸ N.toSubgroup
  let : Fintype Q := Fintype.ofFinite Q
  let regular : Q →* Equiv.Perm Q :=
    { toFun := Equiv.mulLeft
      map_one' := Equiv.mulLeft_one
      map_mul' := Equiv.mulLeft_mul }
  have regular_injective : Function.Injective regular := by
    intro x y h
    simpa [regular] using congrArg (fun p : Equiv.Perm Q => p 1) h
  let n := Fintype.card Q
  let relabel := (Fintype.equivFin Q).permCongrHom
  let action : Words →* Equiv.Perm (Fin n) :=
    relabel.toMonoidHom.comp (regular.comp (QuotientGroup.mk' N.toSubgroup))
  let pair : PermPair n := fun i => action (FreeGroup.of i)
  have evaluate : FreeGroup.lift pair = action := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  refine ⟨n, ?_⟩
  intro w hw
  change wordEvaluations n w = 1 at hw
  have haction : action w = 1 := by
    rw [← evaluate]
    exact congrFun hw pair
  apply (QuotientGroup.eq_one_iff w).mp
  have hwone : QuotientGroup.mk' N.toSubgroup w = QuotientGroup.mk' N.toSubgroup 1 :=
    regular_injective (relabel.injective (haction.trans (map_one action).symm))
  exact hwone.trans (map_one (QuotientGroup.mk' N.toSubgroup))

private theorem projection_surjective (N : FiniteIndexNormalSubgroup Words) :
    Function.Surjective (quotientProjection N) := by
  intro q
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective N.toSubgroup q
  exact ⟨etaFn (GrpCat.of Words) w, hw⟩

private theorem reduction_surjective (n : ℕ) : Function.Surjective (reduction n) :=
  (QuotientGroup.quotientKerEquivRange (wordEvaluations n)).surjective.comp
    (projection_surjective (testKernel n))

private theorem projection_eq_of_le {M N : FiniteIndexNormalSubgroup Words} (h : M ≤ N)
    {x y : Fhat} (hxy : quotientProjection M x = quotientProjection M y) :
    quotientProjection N x = quotientProjection N y := by
  let F := diagram (GrpCat.of Words)
  have hx : F.map h.hom (quotientProjection M x) = quotientProjection N x :=
    x.property h.hom
  have hy : F.map h.hom (quotientProjection M y) = quotientProjection N y :=
    y.property h.hom
  rw [← hx, ← hy, hxy]

private theorem eq_of_projections {x y : Fhat}
    (h : ∀ N, quotientProjection N x = quotientProjection N y) : x = y := by
  apply Subtype.ext
  exact funext h

/-- Simultaneous continuous equations can be solved in the profinite group
if they can be solved in each of the finite test groups. -/
private theorem lift_equations {ι : Type*} (f : ι → C(Fhat, Fhat)) (target : ι → Fhat)
    (h : ∀ n, ∃ u : Fhat, ∀ i, reduction n (f i u) = reduction n (target i)) :
    ∃ u : Fhat, ∀ i, f i u = target i := by
  let solutions (N : FiniteIndexNormalSubgroup Words) : Set Fhat :=
    {u | ∀ i, quotientProjection N (f i u) = quotientProjection N (target i)}
  have hc (N) : IsClosed (solutions N) := by
    rw [show solutions N = ⋂ i,
      {u | quotientProjection N (f i u) = quotientProjection N (target i)} by
      ext u
      simp [solutions]]
    exact isClosed_iInter fun i =>
      isClosed_eq ((quotientProjection N).continuous.comp (f i).continuous) continuous_const
  have hne : ∀ N, (solutions N).Nonempty := by
    intro N
    obtain ⟨n, hn⟩ := testKernel_cofinal N
    obtain ⟨u, hu⟩ := h n
    refine ⟨u, fun i => projection_eq_of_le hn ?_⟩
    exact (QuotientGroup.quotientKerEquivRange (wordEvaluations n)).injective (hu i)
  have hd : Directed (fun s t : Set Fhat => s ⊇ t) solutions := by
    intro M N
    refine ⟨M ⊓ N, ?_, ?_⟩
    · exact fun _ hu i => projection_eq_of_le inf_le_left (hu i)
    · exact fun _ hu i => projection_eq_of_le inf_le_right (hu i)
  have : Nonempty (FiniteIndexNormalSubgroup Words) := ⟨testKernel 0⟩
  obtain ⟨u, hu⟩ := Set.nonempty_iInter.mp
    (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      solutions hd hne (fun N => (hc N).isCompact) hc)
  exact ⟨u, fun i => eq_of_projections (fun N => hu N i)⟩

private theorem fixed_iff_conjugates {G : Type*} [Group G] (u x y : G) :
    x * u * y⁻¹ = u ↔ u * y * u⁻¹ = x := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

private theorem finite_count_iff (n : ℕ) (pairs : List (Fhat × Fhat)) :
    0 < fixedPointCount n (pairs.map fun p => (reduction n p.1, reduction n p.2)) ↔
      ∃ u : Fhat, ∀ p ∈ pairs, reduction n (inner u p.2) = reduction n p.1 := by
  classical
  unfold fixedPointCount
  rw [Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and,
    List.forall_mem_map, fixed_iff_conjugates, inner, map_mul, map_inv]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨u, rfl⟩ := reduction_surjective n v
    exact ⟨u, hv⟩
  · rintro ⟨u, hu⟩
    exact ⟨reduction n u, hu⟩

private theorem conjugacy_test (pairs : List (Fhat × Fhat)) :
    (∃ u : Fhat, ∀ p ∈ pairs, inner u p.2 = p.1) ↔
    ∀ n, 0 < fixedPointCount n (pairs.map fun p => (reduction n p.1, reduction n p.2)) := by
  constructor
  · rintro ⟨u, hu⟩ n
    exact (finite_count_iff n pairs).mpr ⟨u, fun p hp => congrArg (reduction n) (hu p hp)⟩
  · intro h
    let f (p : {p : Fhat × Fhat // p ∈ pairs}) : C(Fhat, Fhat) :=
      ⟨fun u => inner u p.val.2, (continuous_id.mul continuous_const).mul continuous_inv⟩
    obtain ⟨u, hu⟩ := lift_equations f (fun p => p.val.1) (fun n => by
      obtain ⟨v, hv⟩ := (finite_count_iff n pairs).mp (h n)
      exact ⟨v, fun p => hv p.val p.property⟩)
    exact ⟨u, fun p hp => hu ⟨p, hp⟩⟩

private theorem hom_ext_on_generators {P : Type*} [Group P] [TopologicalSpace P] [T2Space P]
    {f g : Fhat →ₜ* P} (h : ∀ i, f (generator i) = g (generator i)) : f = g := by
  let embedding := (eta (GrpCat.of Words)).hom
  have hwords : f.toMonoidHom.comp embedding = g.toMonoidHom.comp embedding :=
    FreeGroup.ext_hom _ _ h
  exact DFunLike.ext _ _ (congrFun ((denseRange (G := GrpCat.of Words)).equalizer
    f.continuous g.continuous (funext fun w => DFunLike.congr_fun hwords w)))

private theorem agree_on_generators (φ ψ : Fhat ≃ₜ* Fhat) (u : Fhat)
    (h : ∀ i, ψ (generator i) = inner u (φ (generator i))) :
    ∀ x : Fhat, ψ x = inner u (φ x) := by
  let f : Fhat →ₜ* Fhat := ⟨ψ.toMulEquiv.toMonoidHom, ψ.continuous⟩
  let g : Fhat →ₜ* Fhat :=
    ⟨(MulAut.conj u).toMonoidHom.comp φ.toMulEquiv.toMonoidHom,
      (continuous_const.mul φ.continuous).mul continuous_const⟩
  exact DFunLike.congr_fun (hom_ext_on_generators (f := f) (g := g) h)

private noncomputable def substitute (pair : Fin 2 → Fhat) : Fhat →ₜ* Fhat :=
  (lift (P := Fhat) (GrpCat.ofHom (FreeGroup.lift pair))).hom

private theorem substitute_generator (pair : Fin 2 → Fhat) (i : Fin 2) :
    substitute pair (generator i) = pair i := by
  have h := ConcreteCategory.congr_hom
    (lift_eta (P := Fhat) (GrpCat.ofHom (FreeGroup.lift pair))) (FreeGroup.of i)
  exact h.trans FreeGroup.lift_apply_of

private theorem generates_iff (f : Fhat →ₜ* Fhat) (n : ℕ) :
    Subgroup.closure (Set.range fun i => reduction n (f (generator i))) = ⊤ ↔
      Function.Surjective (reduction n ∘ f) := by
  let embedding := (eta (GrpCat.of Words)).hom
  let reduced := (reduction n).comp f.toMonoidHom
  have evaluate : FreeGroup.lift (fun i => reduction n (f (generator i))) =
      reduced.comp embedding := by
    apply FreeGroup.ext_hom
    intro i
    exact FreeGroup.lift_apply_of
  rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top, evaluate]
  constructor
  · intro h z
    obtain ⟨w, hw⟩ := h z
    exact ⟨embedding w, hw⟩
  · intro h z
    obtain ⟨x, hx⟩ := h z
    let π := (quotientProjection (testKernel n)).comp f
    let : Finite ((diagram (GrpCat.of Words)).obj (testKernel n)) :=
      inferInstanceAs (Finite (Words ⧸ (testKernel n).toSubgroup))
    let wordImage := Set.range (π ∘ etaFn (GrpCat.of Words))
    have closed : IsClosed wordImage := (Set.toFinite wordImage).isClosed
    have hmem : π x ∈ wordImage :=
      (denseRange (G := GrpCat.of Words)).induction_on x (closed.preimage π.continuous)
        (fun w => ⟨w, rfl⟩)
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, (congrArg (QuotientGroup.quotientKerEquivRange (wordEvaluations n)) hw).trans hx⟩

/-- Surjective endomorphisms are injective because precomposition permutes the
finite set of continuous homomorphisms to each finite quotient. -/
private theorem injective_of_surjective (f : Fhat →ₜ* Fhat) (hf : Function.Surjective f) :
    Function.Injective f := by
  intro x y hxy
  apply eq_of_projections
  intro N
  let Q := (diagram (GrpCat.of Words)).obj N
  let H := Fhat →ₜ* Q
  let : Finite Q := inferInstanceAs (Finite (Words ⧸ N.toSubgroup))
  have : Finite H := Finite.of_injective (fun q : H => fun i => q (generator i))
    (fun _ _ h => hom_ext_on_generators (congrFun h))
  let precompose (q : H) : H := q.comp f
  have hinj : Function.Injective precompose := by
    intro p q h
    apply DFunLike.ext
    intro z
    obtain ⟨w, rfl⟩ := hf z
    exact DFunLike.congr_fun h w
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.mp hinj) (quotientProjection N)
  exact (DFunLike.congr_fun hq x).symm.trans
    ((congrArg q hxy).trans (DFunLike.congr_fun hq y))

private theorem realize_pair (pair : Fin 2 → Fhat)
    (h : ∀ n, Subgroup.closure (Set.range fun i => reduction n (pair i)) = ⊤) :
    ∃ ψ : Fhat ≃ₜ* Fhat, ∀ i, ψ (generator i) = pair i := by
  let f := substitute pair
  have hs (n : ℕ) : Function.Surjective (reduction n ∘ f) := by
    apply (generates_iff f n).mp
    simpa only [f, substitute_generator] using h n
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := lift_equations (fun _ : Unit => f.toContinuousMap) (fun _ => y)
      (fun n => by
        obtain ⟨x, hx⟩ := hs n (reduction n y)
        exact ⟨x, fun _ => hx⟩)
    exact ⟨x, hx ()⟩
  let e := MulEquiv.ofBijective f ⟨injective_of_surjective f hf, hf⟩
  let ψ : Fhat ≃ₜ* Fhat :=
    { (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) f.continuous) with
      map_mul' := e.map_mul }
  exact ⟨ψ, substitute_generator pair⟩

theorem OMA.solution : type_of% @OMA.S_mo_481397.main := by
  constructor
  · intro ψ
    constructor
    · simpa [S_mo_481397.commutator, S_mo_481397.comm, inner, isConj_iff] using
        (conjugacy_test [(ψ commutator, commutator)])
    · simpa [S_mo_481397.commutator, S_mo_481397.comm, inner, isConj_iff] using
        (conjugacy_test [(ψ commutator, commutator⁻¹)])
  constructor
  · intro pair
    refine ⟨?_, realize_pair pair⟩
    rintro ⟨ψ, hψ⟩ n
    let f : Fhat →ₜ* Fhat := ⟨ψ.toMulEquiv.toMonoidHom, ψ.continuous⟩
    simp only [← hψ]
    exact (generates_iff f n).mpr ((reduction_surjective n).comp ψ.surjective)
  · intro φ ψ
    have h := conjugacy_test
      [(ψ (generator 0), φ (generator 0)), (ψ (generator 1), φ (generator 1))]
    simp only [List.map_cons, List.map_nil] at h
    rw [← h]
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      simp [hu]
    · rintro ⟨u, hu⟩
      refine ⟨u, agree_on_generators φ ψ u ?_⟩
      intro i
      fin_cases i
      · exact (hu (ψ (generator 0), φ (generator 0)) (by simp)).symm
      · exact (hu (ψ (generator 1), φ (generator 1)) (by simp)).symm
