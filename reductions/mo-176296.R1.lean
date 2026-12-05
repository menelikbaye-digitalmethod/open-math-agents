import OMAStatements.S_mo_176296

-- Credit: @UlteriorAI
namespace OMA.R_mo_176296_R1

/-!
Allen Knutson suggested embedding the components in a common ambient space
in zcn's MathOverflow question (https://mathoverflow.net/questions/176296).
We join the components using the residue fields at their intersection points.
The finite pinching argument is an instance of Eakin–Nagata descent.
We give the needed module argument directly.
-/

/-- Two Noetherian domains of the same characteristic with a common residue
field at nonzero maximal ideals admit surjections from one Noetherian domain. -/
def H1 : Prop :=
  ∀ (A B K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Field K],
    ringChar A = ringChar B → ∀ (a : A →+* K) (b : B →+* K),
    Function.Surjective a → Function.Surjective b → ¬ Function.Injective a → ¬ Function.Injective b →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (f : D →+* A) (g : D →+* B), Function.Surjective f ∧ Function.Surjective g

/-- The common-domain question for domains of different characteristics
with a common residue field at nonzero maximal ideals. -/
def H2 : Prop :=
  ∀ (A B K : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Field K],
    ringChar A ≠ ringChar B → ∀ (a : A →+* K) (b : B →+* K),
    Function.Surjective a → Function.Surjective b → ¬ Function.Injective a → ¬ Function.Injective b →
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (f : D →+* A) (g : D →+* B), Function.Surjective f ∧ Function.Surjective g

/-- If a subring is the kernel of a linear map to a Noetherian module,
Noetherianity of the ambient ring descends to the subring. -/
theorem subring_noetherian {D : Type} [CommRing D] [IsNoetherianRing D]
    (S : Subring D) {U : Type} [AddCommGroup U] [Module S U] [IsNoetherian S U]
    (q : D →ₗ[S] U) (hq : ∀ d, q d = 0 ↔ d ∈ S) : IsNoetherianRing S := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let inc := Algebra.linearMap S D
  let L := Submodule.map inc I
  -- Choose elements of I generating the extended ideal over D.
  have hfg := IsNoetherian.noetherian (Submodule.span D (L : Set D))
  obtain ⟨t, ht, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  let dot := (Fintype.linearCombination D (fun i : t => (i : D))).restrictScalars S
  let N := L.comap dot
  have hcover : N.map dot = L := by
    apply Submodule.map_comap_eq_self
    intro d hd
    have hspan := heq ▸ (Submodule.subset_span hd : d ∈ Submodule.span D (L : Set D))
    rw [← Subtype.range_coe (s := (t : Set D))] at hspan
    obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hspan
    exact ⟨v, hv⟩
  let Q := q.compLeft t
  let E := inc.compLeft t
  -- The allowable coefficient vectors contain all vectors over S.
  -- Their images modulo these vectors form a submodule of a finite power of U.
  have hker : LinearMap.ker Q = LinearMap.range E := by
    ext v
    constructor
    · intro hv
      have hz : ∀ i, q (v i) = 0 := congrFun (LinearMap.mem_ker.mp hv)
      exact ⟨fun i => ⟨v i, (hq _).mp (hz i)⟩, rfl⟩
    · rintro ⟨v, rfl⟩
      exact funext fun i => (hq _).mpr (v i).2
  have hle : LinearMap.range E ≤ N := by
    rintro _ ⟨v, rfl⟩
    change (∑ i : t, (v i : D) * (i : D)) ∈ L
    exact L.sum_mem fun i _ => L.smul_mem (v i) (ht i.2)
  have hN : N.FG := by
    apply Submodule.fg_of_fg_map_of_fg_inf_ker Q (IsNoetherian.noetherian _)
    rw [hker, inf_eq_right.mpr hle]
    rw [← Submodule.map_top]
    exact Submodule.FG.map E Module.Finite.fg_top
  have hL : L.FG := hcover ▸ hN.map dot
  exact Submodule.fg_of_fg_map_injective inc Subtype.val_injective hL

/-- A surjective change of scalars preserves the lattice of submodules. -/
private theorem noetherian_compHom {S R U : Type} [CommRing S] [CommRing R]
    [AddCommGroup U] [Module R U] [IsNoetherian R U] (g : S →+* R)
    (hg : Function.Surjective g) :
    letI := Module.compHom U g
    IsNoetherian S U := by
  let : Module S U := Module.compHom U g
  let : RingHomSurjective g := ⟨hg⟩
  let idMap : U →ₛₗ[g] U :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (idMap.isNoetherian_iff_of_bijective Function.bijective_id).mpr inferInstance


/-- A finite embedding into a quotient of a Noetherian domain can be pulled
back to a surjection from a Noetherian subring of that domain. -/
theorem descend_cover {R B D : Type} [CommRing R] [IsNoetherianRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [CommRing D] [IsDomain D]
    [IsNoetherianRing D] (hinj : Function.Injective (algebraMap R B))
    (f : D →+* B) (hf : Function.Surjective f) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsDomain T) (_ : IsNoetherianRing T)
      (g : T →+* R), Function.Surjective g := by
  let j := algebraMap R B
  let S := j.range.comap f
  let e : R ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h => hinj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let g : S →+* R := e.symm.toRingHom.comp
    ((f.comp S.subtype).codRestrict j.range fun x => x.2)
  have hgval (x : S) : j (g x) = f x := congrArg Subtype.val (e.apply_symm_apply _)
  have hg : Function.Surjective g := by
    intro r
    obtain ⟨d, hd⟩ := hf (j r)
    let x : S := ⟨d, r, hd.symm⟩
    exact ⟨x, hinj ((hgval x).trans hd)⟩
  let V := (Algebra.linearMap R B).range
  let U := B ⧸ V
  let : Module S U := Module.compHom U g
  have : IsNoetherian S U := noetherian_compHom g hg
  let q : D →ₗ[S] U :=
    { toFun := fun d => V.mkQ (f d)
      map_add' := fun _ _ => by simp
      map_smul' := fun s d => by
        change V.mkQ (f ((s : D) * d)) = g s • V.mkQ (f d)
        rw [map_mul, ← hgval, ← Algebra.smul_def, map_smul] }
  have hq (d : D) : q d = 0 ↔ d ∈ S := by
    change V.mkQ (f d) = 0 ↔ f d ∈ j.range
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  exact ⟨S, inferInstance, inferInstance, subring_noetherian S q hq, g, hg⟩


/-- Distinct components on opposite sides of every nontrivial partition
meet at a closed point when the spectrum is connected. -/
private theorem crossing_point {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (p : ι → Ideal R) (hp : ∀ i, (p i).IsPrime)
    (hzero : Finset.univ.inf p = ⊥)
    (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (s : Finset ι) (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    ∃ (i j : ι) (m : Ideal R), i ∈ s ∧ j ∉ s ∧
      m.IsMaximal ∧ p i ≤ m ∧ p j ≤ m := by
  let I := s.inf p
  let J := sᶜ.inf p
  have hIJ : I ⊓ J = ⊥ := by
    change s.inf p ⊓ sᶜ.inf p = ⊥
    simpa only [← Finset.inf_union, Finset.union_compl] using hzero
  have hproper : I ⊔ J ≠ ⊤ := by
    intro h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
    have hmul : u * v = 0 := by
      have hmem : u * v ∈ I ⊓ J := ⟨I.mul_mem_right _ hu, J.mul_mem_left _ hv⟩
      simpa [hIJ] using hmem
    rcases hc u (IsIdempotentElem.of_mul_add hmul huv).1 with he | he
    · obtain ⟨j, hj⟩ := ht
      have hv1 : v = 1 := by simpa [he] using huv
      exact (hp j).one_notMem (Finset.inf_le (f := p) hj (hv1 ▸ hv))
    · obtain ⟨i, hi⟩ := hs
      exact (hp i).one_notMem (Finset.inf_le (f := p) hi (he ▸ hu))
  obtain ⟨m, hm, hmIJ⟩ := Ideal.exists_le_maximal _ hproper
  obtain ⟨i, hi, him⟩ := hm.isPrime.inf_le'.mp (le_sup_left.trans hmIJ : I ≤ m)
  obtain ⟨j, hj, hjm⟩ := hm.isPrime.inf_le'.mp (le_sup_right.trans hmIJ : J ≤ m)
  exact ⟨i, j, m, hi, Finset.mem_compl.mp hj, hm, him, hjm⟩

/-- Variables selecting the individual factors turn separate quotient maps
into a single surjection onto the finite product. -/
private theorem product_surjection {ι D : Type} [Fintype ι] [CommRing D]
    {B : ι → Type} [∀ i, CommRing (B i)] (f : ∀ i, D →+* B i)
    (hf : ∀ i, Function.Surjective (f i)) :
    ∃ F : MvPolynomial ι D →+* (∀ i, B i), Function.Surjective F := by
  classical
  let F := RingHom.pi (fun i => MvPolynomial.eval₂Hom (f i)
    (fun j => if j = i then 1 else 0))
  refine ⟨F, fun b => ?_⟩
  choose d hd using fun i => hf i (b i)
  refine ⟨∑ j, MvPolynomial.C (d j) * MvPolynomial.X j, ?_⟩
  funext i
  change (MvPolynomial.eval₂Hom (f i) _) _ = b i
  simp [map_sum, hd]


/-- Grow a family of components with a common domain until it contains every
component. At each step the old domain and the new component have a common
residue field, because an already covered component meets the new one. -/
private theorem common_cover (h₁ : H1) (h₂ : H2) {R ι : Type}
    [CommRing R] [IsNoetherianRing R] [Fintype ι] [Nonempty ι]
    (p : ι → Ideal R) (hp : ∀ i, (p i).IsPrime)
    (hzero : Finset.univ.inf p = ⊥)
    (hc : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D),
      ∀ i, ∃ f : D →+* R ⧸ p i, Function.Surjective f := by
  classical
  let covered (s : Finset ι) : Prop :=
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D),
      ∀ i ∈ s, ∃ f : D →+* R ⧸ p i, Function.Surjective f
  let family := {s : Finset ι | s.Nonempty ∧ covered s}
  have hstart : family.Nonempty := by
    let i : ι := Classical.arbitrary ι
    refine ⟨{i}, Finset.singleton_nonempty _, R ⧸ p i, inferInstance, inferInstance,
      inferInstance, ?_⟩
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact ⟨RingHom.id _, Function.surjective_id⟩
  obtain ⟨s, hs, hmax⟩ := family.exists_max_image Finset.card (Set.toFinite _) hstart
  obtain ⟨hne, D, _, _, _, hD⟩ := hs
  have hall : s = Finset.univ := by
    by_contra h
    have ht : sᶜ.Nonempty := by
      by_contra! he
      exact h (by simpa using congrArg (fun t : Finset ι => tᶜ) he)
    obtain ⟨i, j, m, hi, hj, hm, him, hjm⟩ := crossing_point p hp hzero hc s hne ht
    let := Ideal.Quotient.field m
    obtain ⟨f, hf⟩ := hD i hi
    let a := (Ideal.Quotient.factor him).comp f
    let b := Ideal.Quotient.factor hjm
    have ha : Function.Surjective a := (Ideal.Quotient.factor_surjective him).comp hf
    have hb : Function.Surjective b := Ideal.Quotient.factor_surjective hjm
    have pair : ∃ (E : Type) (_ : CommRing E) (_ : IsDomain E) (_ : IsNoetherianRing E)
        (l : E →+* D) (r : E →+* R ⧸ p j), Function.Surjective l ∧ Function.Surjective r := by
      by_cases hA : Function.Injective a
      · let e := RingEquiv.ofBijective a ⟨hA, ha⟩
        exact ⟨R ⧸ p j, inferInstance, inferInstance, inferInstance, e.symm.toRingHom.comp b,
          RingHom.id _, e.symm.surjective.comp hb, Function.surjective_id⟩
      by_cases hB : Function.Injective b
      · let e := RingEquiv.ofBijective b ⟨hB, hb⟩
        exact ⟨D, inferInstance, inferInstance, inferInstance, RingHom.id _, e.symm.toRingHom.comp a,
          Function.surjective_id, e.symm.surjective.comp ha⟩
      by_cases eq : ringChar D = ringChar (R ⧸ p j)
      · exact h₁ D (R ⧸ p j) (R ⧸ m) eq a b ha hb hA hB
      · exact h₂ D (R ⧸ p j) (R ⧸ m) eq a b ha hb hA hB
    obtain ⟨E, _, _, _, l, r, hl, hr⟩ := pair
    have hnew : insert j s ∈ family := by
      refine ⟨Finset.insert_nonempty _ _, E, inferInstance, inferInstance, inferInstance, ?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact ⟨r, hr⟩
      · obtain ⟨g, hg⟩ := hD k hk
        exact ⟨g.comp l, hg.comp hl⟩
    have hcard := hmax _ hnew
    rw [Finset.card_insert_of_notMem hj] at hcard
    omega
  exact ⟨D, inferInstance, inferInstance, inferInstance, fun i => hD i (hall ▸ Finset.mem_univ i)⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_176296.main := by
  classical
  intro h₁ h₂ R _ hN hred hnon hc
  let ι := minimalPrimes R
  let : Fintype ι := (minimalPrimes.finite_of_isNoetherianRing R).fintype
  have : Nonempty ι := (⊥ : Ideal R).nonempty_minimalPrimes bot_ne_top
  let p : ι → Ideal R := Subtype.val
  have hp (i : ι) : (p i).IsPrime := i.2.isPrime
  have hzero : Finset.univ.inf p = ⊥ := by
    rw [Finset.inf_univ_eq_iInf]
    change (⨅ i : minimalPrimes R, (i : Ideal R)) = ⊥
    rw [← sInf_eq_iInf', Ideal.sInf_minimalPrimes]
    exact nilradical_eq_zero R
  obtain ⟨D, _, _, _, hD⟩ := common_cover h₁ h₂ p hp hzero hc
  choose f hf using hD
  obtain ⟨F, hF⟩ := product_surjection f hf
  have hinj : Function.Injective (algebraMap R (∀ i, R ⧸ p i)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hx' : x ∈ Finset.univ.inf p := by
      rw [Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
      exact fun i => Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx i)
    simpa [hzero] using hx'
  exact descend_cover hinj F hF


/-- The converse uses the two domains glued at their prescribed residue
field. A pair with no common cover therefore gives a connected reduced
counterexample to the original question. -/
theorem pair_of_positive_answer (h : type_of% @OMA.S_mo_176296.main)
    {A B K : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [IsDomain B] [IsNoetherianRing B] [Field K]
    (a : A →+* K) (b : B →+* K)
    (ha : Function.Surjective a) (hb : Function.Surjective b) :
    ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsNoetherianRing D)
      (f : D →+* A) (g : D →+* B), Function.Surjective f ∧ Function.Surjective g := by
  let S := a.pullback b
  let l := a.pullbackFst b
  let r := a.pullbackSnd b
  have hl := a.surjective_pullbackFst_of_surjective b hb
  have hr := a.surjective_pullbackSnd_of_surjective b ha
  let c := a.comp l
  let : Module S K := Module.compHom K c
  have : IsNoetherian S K := noetherian_compHom c (ha.comp hl)
  let q : (A × B) →ₗ[S] K :=
    { toFun := fun x => a x.1 - b x.2
      map_add' := fun x y => by simp; abel
      map_smul' := fun s x => by
        change a (s.val.1 * x.1) - b (s.val.2 * x.2) = a s.val.1 * (a x.1 - b x.2)
        rw [map_mul, map_mul, ← (show a s.val.1 = b s.val.2 from s.prop), mul_sub] }
  have hS := subring_noetherian S q fun _ => sub_eq_zero
  have hc (e : S) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
    have hl' : e.val.1 = 0 ∨ e.val.1 = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp (he.map l)
    have hr' : e.val.2 = 0 ∨ e.val.2 = 1 := IsIdempotentElem.iff_eq_zero_or_one.mp (he.map r)
    have hmatch : a e.val.1 = b e.val.2 := e.prop
    rcases hl' with h₀ | h₁ <;> rcases hr' with h₀' | h₁'
    · exact Or.inl (Subtype.ext (Prod.ext h₀ h₀'))
    · simp [h₀, h₁'] at hmatch
    · simp [h₁, h₀'] at hmatch
    · exact Or.inr (Subtype.ext (Prod.ext h₁ h₁'))
  have hred : IsReduced S := isReduced_of_injective S.subtype Subtype.val_injective
  obtain ⟨D, _, _, _, f, hf⟩ := h S hS hred inferInstance hc
  exact ⟨D, inferInstance, inferInstance, inferInstance, l.comp f, r.comp f,
    hl.comp hf, hr.comp hf⟩

/-- The two common-domain cases are together equivalent to the original question. -/
theorem positive_answer_iff : (type_of% @OMA.S_mo_176296.main) ↔ H1 ∧ H2 := by
  constructor
  · intro h
    constructor <;> intro A B K _ _ _ _ _ _ _ _ a b ha hb _ _ <;>
      exact pair_of_positive_answer h a b ha hb
  · rintro ⟨h₁, h₂⟩
    exact main h₁ h₂

end OMA.R_mo_176296_R1
