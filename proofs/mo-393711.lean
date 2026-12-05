import OMAStatements.S_mo_393711

/-!
Source: https://mathoverflow.net/questions/393711
Credit: @Aryan-Poonacha
Hadrian Heine (2021-05-25, edited 2021-05-31) gives the finite separation
argument for injectivity. The construction of the lift is this submission's own.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_393711
open CategoryTheory.ConcreteCategory
open scoped TensorProduct
noncomputable section

namespace CoalgebraLimitProof

universe u v w s t
variable {K : Type u} [Field K]

private theorem push_eq {S T : Type*} (f : S → T) (z : S →₀ K) :
    push f z = z.mapDomain f := by
  have he : push (K := K) f = Finsupp.lmapDomain K K f := by
    apply Finsupp.lhom_ext
    intro x a
    simp [push,Finsupp.lmapDomain_apply]
  exact LinearMap.congr_fun he z

variable {J : Type v} [Category.{s} J] [IsCofiltered J] {X : J ⥤ Type w}
variable {c : Cone X}

omit [IsCofiltered J] in
private theorem project_map {i j : J} (f : i ⟶ j) (x : c.pt) :
    X.map f (c.π.app i x) = c.π.app j x := congr_hom (c.w f) x

private theorem separate (hc : IsLimit c) (S : Finset c.pt) :
    ∃ j, Set.InjOn (fun x : c.pt => c.π.app j x) (S : Set c.pt) := by
  classical
  let : Nonempty J := IsCofiltered.nonempty
  have hd (x y : S) : ∃ j, c.π.app j x.val = c.π.app j y.val → x = y := by
    by_contra! hh
    have hxy : x.val = y.val := (Types.isLimitEquivSections hc).injective (Subtype.ext (funext (fun j => (hh j).1)))
    exact (hh (Classical.arbitrary J)).2 (Subtype.ext hxy)
  choose d hd using hd
  let js := (Finset.univ : Finset (S × S)).image (fun z => d z.1 z.2)
  obtain ⟨j,hj⟩ := IsCofiltered.inf_objs_exists js
  refine ⟨j,fun x hx y hy he => ?_⟩
  let a : S := ⟨x,hx⟩
  let b : S := ⟨y,hy⟩
  obtain ⟨f⟩ := hj (X := d a b) (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩)
  exact congrArg Subtype.val (hd a b (by
    simpa only [project_map] using congrArg (X.map f) he))

private theorem recover (hc : IsLimit c) (S : Finset (c.pt →₀ K)) :
    ∃ (i : J) (r : (X.obj i →₀ K) →ₗ[K] (c.pt →₀ K)),
      ∀ z ∈ S, r (push (fun x => c.π.app i x) z) = z := by
  classical
  let B := S.biUnion Finsupp.support
  obtain ⟨i,hi⟩ := separate hc B
  cases isEmpty_or_nonempty c.pt with
  | inl h => exact ⟨i,0,fun _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    let f : c.pt → X.obj i := c.π.app i
    let g := Function.invFunOn f (B : Set c.pt)
    refine ⟨i,push g,fun z hz => ?_⟩
    rw [push_eq, push_eq, ← Finsupp.mapDomain_comp]
    calc z.mapDomain (g ∘ f) = z.mapDomain id := Finsupp.mapDomain_congr fun x hx =>
            hi.leftInvOn_invFunOn (Finset.mem_biUnion.mpr ⟨z,hz,hx⟩)
      _ = z := Finsupp.mapDomain_id

private theorem joint (hc : IsLimit c) {v w : c.pt →₀ K}
    (h : ∀ i, push (fun x => c.π.app i x) v = push (fun x => c.π.app i x) w) : v = w := by
  classical
  obtain ⟨i,r,hr⟩ := recover hc ({v,w} : Finset _)
  rw [← hr v (by simp), ← hr w (by simp), h i]

private theorem tensor_joint (hc : IsLimit c)
    {v w : (c.pt →₀ K) ⊗[K] (c.pt →₀ K)}
    (h : ∀ i, let e := push (K := K) (fun x => c.π.app i x)
      TensorProduct.map e e v = TensorProduct.map e e w) : v = w := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (v-w)
  obtain ⟨i,r,hr⟩ := recover hc (S.image Prod.fst ∪ S.image Prod.snd)
  let e := push (K := K) (fun x => c.π.app i x)
  have h0 : TensorProduct.map e e (v-w) = 0 := by rw [map_sub, sub_eq_zero.mpr (h i)]
  apply sub_eq_zero.mp
  calc v-w = TensorProduct.map r r (TensorProduct.map e e (v-w)) := by
          rw [hS, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro z hz
          simp only [TensorProduct.map_tmul]
          rw [hr z.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)),
            hr z.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))]
    _ = 0 := by rw [h0,map_zero]


private theorem stable {S T : Type*} {z : S →₀ K} {w : T →₀ K} (f : S → T)
    (hf : push f z = w) (hc : z.support.card ≤ w.support.card) :
    ∃ e : z.support ≃ w.support, ∀ x, (e x).val = f x.val ∧ w (e x).val = z x.val := by
  classical
  rw [push_eq] at hf
  have sub : w.support ⊆ z.support.image f := hf ▸ Finsupp.mapDomain_support
  have eq : w.support = z.support.image f :=
    Finset.eq_of_subset_of_card_le sub (Finset.card_image_le.trans hc)
  have inj : Set.InjOn f (z.support : Set S) := Finset.card_image_iff.mp
    (le_antisymm Finset.card_image_le ((Finset.card_le_card sub).trans' hc))
  let g (x : z.support) : w.support := ⟨f x.val, eq ▸ Finset.mem_image_of_mem _ x.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      exact Subtype.ext (inj x.property y.property (congrArg Subtype.val h))
    · intro y
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp (sub y.property)
      exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  refine ⟨Equiv.ofBijective g hg,fun x => ⟨rfl,?_⟩⟩
  change w (f x.val) = z x.val
  rw [← hf]
  exact Finsupp.mapDomain_apply' _ z (Set.Subset.refl _) inj x.property

private theorem push_sum_support {S T : Type*} (z : S →₀ K) (f : S → T) :
    push f z = ∑ x : z.support, Finsupp.single (f x.val) (z x.val) := by
  classical
  rw [push_eq]
  exact (Finset.sum_attach z.support (fun x => Finsupp.single (f x) (z x))).symm

private theorem value_lift (hc : IsLimit c) (v : (j : J) → X.obj j →₀ K)
    (hn : ∀ {k j : J} (f : k ⟶ j), push (fun x => X.map f x) (v k) = v j)
    (hb : BddAbove (Set.range fun j => (v j).support.card)) :
    ∃ z : c.pt →₀ K, ∀ j, push (fun x => c.π.app j x) z = v j := by
  classical
  let : Nonempty J := IsCofiltered.nonempty
  let N (j : J) := (v j).support.card
  obtain ⟨i,hi⟩ := Nat.sSup_mem (Set.range_nonempty N) hb
  have maximal (j : J) : N j ≤ N i := hi ▸ le_csSup hb (Set.mem_range_self j)
  have mono {k j : J} (f : k ⟶ j) : N j ≤ N k := by
    change (v j).support.card ≤ _
    rw [← hn f,push_eq]
    exact (Finset.card_le_card Finsupp.mapDomain_support).trans Finset.card_image_le
  have big {k : J} (f : k ⟶ i) : N k = N i := le_antisymm (maximal k) (mono f)
  have heq {k j : J} (f : k ⟶ j) (hj : N j = N i) :=
    stable (fun x => X.map f x) (hn f) ((maximal k).trans_eq hj.symm)
  let e {k j : J} (f : k ⟶ j) (hj : N j = N i) := (heq f hj).choose
  have he {k j : J} (f : k ⟶ j) (hj : N j = N i) := (heq f hj).choose_spec
  let pre {k : J} (f : k ⟶ i) (u : (v i).support) := (e f rfl).symm u
  have hpre {k : J} (f : k ⟶ i) (u : (v i).support) : X.map f (pre f u).val = u.val := by
    rw [← (he f rfl (pre f u)).1]
    exact congrArg Subtype.val ((e f rfl).apply_symm_apply u)
  have precomp {m k : J} (g : m ⟶ k) (f : k ⟶ i) (u : (v i).support) :
      X.map g (pre (g ≫ f) u).val = (pre f u).val := by
    let x := pre (g ≫ f) u
    let y := e g (big f) x
    have hy : y.val = X.map g x.val := (he g (big f) x).1
    rw [← hy]
    apply congrArg Subtype.val
    apply (e f rfl).injective
    rw [(e f rfl).apply_symm_apply]
    apply Subtype.ext
    change ((e f rfl) y).val = u.val
    rw [(he f rfl y).1,hy,← Functor.map_comp_apply]
    exact hpre _ _
  have same {j k l : J} (a : k ⟶ i) (b : k ⟶ j) (a' : l ⟶ i) (b' : l ⟶ j)
      (u : (v i).support) : X.map b (pre a u).val = X.map b' (pre a' u).val := by
    obtain ⟨m,g,g',h1,h2⟩ := IsCofiltered.bowtie a a' b b'
    rw [← precomp g a u,← precomp g' a' u,← Functor.map_comp_apply,← Functor.map_comp_apply,h1,h2]
  let point (u : (v i).support) (j : J) : X.obj j :=
    X.map (IsCofiltered.minToRight i j) (pre (IsCofiltered.minToLeft i j) u).val
  have compat (u : (v i).support) : point u ∈ X.sections := by
    intro j k f
    dsimp only [point]
    rw [← Functor.map_comp_apply]
    exact same _ _ _ _ u
  let lift (u : (v i).support) := (Types.isLimitEquivSections hc).symm ⟨point u,compat u⟩
  have hl (u : (v i).support) {k j : J} (a : k ⟶ i) (b : k ⟶ j) :
      c.π.app j (lift u) = X.map b (pre a u).val := by
    change c.π.app j ((Types.isLimitEquivSections hc).symm _) = _
    rw [Types.isLimitEquivSections_symm_apply]
    exact same _ _ _ _ u
  refine ⟨∑ u : (v i).support, Finsupp.single (lift u) (v i u.val),fun j => ?_⟩
  let k := IsCofiltered.min i j
  let a : k ⟶ i := IsCofiltered.minToLeft i j
  let b : k ⟶ j := IsCofiltered.minToRight i j
  rw [map_sum,← hn b, push_sum_support]
  symm
  apply Fintype.sum_equiv (e a rfl)
  intro x
  rw [push_eq,Finsupp.mapDomain_single,hl _ a b, (he a rfl x).2]
  simp [pre]


private def slice {S : Type*} (x : S) :
    ((S →₀ K) ⊗[K] (S →₀ K)) →ₗ[K] (S →₀ K) :=
  (TensorProduct.rid K (S →₀ K)).toLinearMap.comp (TensorProduct.map LinearMap.id (Finsupp.lapply x))

private theorem slice_diag {S : Type*} (x : S) (z : S →₀ K) :
    slice x (diagonal K S z) = Finsupp.single x (z x) := by
  classical
  have he : (slice x).comp (diagonal K S) = (Finsupp.lsingle x).comp (Finsupp.lapply x) := by
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    by_cases h : y = x
    · subst y; simp [slice,diagonal]
    · simp [slice,diagonal,Ne.symm h]
  exact LinearMap.congr_fun he z

private theorem support_bound {A S : Type*} [AddCommGroup A] [Module K A] [Coalgebra K A]
    (f : A →ₗ[K] (S →₀ K)) (hf : IsMapToFree f) (a : A) (B : Finset (A × A))
    (hB : (Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a = ∑ uv ∈ B, uv.1 ⊗ₜ[K] uv.2) :
    (f a).support.card ≤ B.card := by
  classical
  let generators (z : B) := f z.val.1
  let H := Submodule.span K (Set.range generators)
  let : Module.Finite K H := Module.Finite.span_of_finite K (Set.finite_range generators)
  have mem (x : (f a).support) : Finsupp.single x.val (1 : K) ∈ H := by
    have hs : Finsupp.single x.val (f a x.val) ∈ H := by
      rw [← slice_diag, (hf.1 a),hB,map_sum,map_sum]
      apply Submodule.sum_mem
      intro z hz
      simp only [slice, TensorProduct.map_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.id_coe, id_eq, Finsupp.lapply_apply, TensorProduct.rid_tmul]
      exact H.smul_mem _ (Submodule.subset_span (Set.mem_range.mpr ⟨⟨z,hz⟩,rfl⟩))
    have hn := Finsupp.mem_support_iff.mp x.property
    simpa [← Finsupp.single_smul, smul_eq_mul, hn] using H.smul_mem (f a x.val)⁻¹ hs
  let b (x : (f a).support) : H := ⟨Finsupp.single x.val 1,mem x⟩
  have li : LinearIndependent K b := LinearIndependent.of_comp H.subtype
    ((Finsupp.linearIndependent_single_one (R := K) (ι := S)).comp Subtype.val Subtype.val_injective)
  calc (f a).support.card = Fintype.card (f a).support := (Fintype.card_coe _).symm
    _ ≤ Module.finrank K H := li.fintype_card_le_finrank
    _ ≤ Fintype.card B := finrank_range_le_card generators
    _ = _ := Fintype.card_coe _

private theorem diag_push {S T : Type*} (g : S → T) (z : S →₀ K) :
    TensorProduct.map (push g) (push g) (diagonal K S z) = diagonal K T (push g z) := by
  have he : (TensorProduct.map (push g) (push g)).comp (diagonal K S) =
      (diagonal K T).comp (push g) := by
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    simp [diagonal,push]
  exact LinearMap.congr_fun he z

private theorem aug_push {S T : Type*} (g : S → T) (z : S →₀ K) :
    augmentation K T (push g z) = augmentation K S z := by
  have he : (augmentation K T).comp (push g) = augmentation K S := by
    refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
    simp [augmentation,push]
  exact LinearMap.congr_fun he z

end CoalgebraLimitProof

open CoalgebraLimitProof

theorem OMA.solution : type_of% @OMA.S_mo_393711.main := by
  classical
  intro K _ I _ _ X c hc A _ _ _ _ p hp hn
  let π (i : Iᵒᵖ) := push (K := K) (fun x : c.pt => c.π.app i x)
  have hval (a : A) : ∃ z : c.pt →₀ K, ∀ i, π i z = p i a := by
    obtain ⟨B,hB⟩ := TensorProduct.exists_finset ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a)
    apply value_lift hc (fun i => p i a) (fun f => LinearMap.congr_fun (hn f) a)
    exact ⟨B.card,Set.forall_mem_range.mpr (fun i => support_bound (p i) (hp i) a B hB)⟩
  choose f hf using hval
  let q : A →ₗ[K] (c.pt →₀ K) :=
    { toFun := f
      map_add' := fun a b => joint hc (fun i => by change π i _ = π i _; rw [map_add,hf,hf,hf,map_add])
      map_smul' := fun k a => joint hc (fun i => by change π i _ = π i _; simp only [map_smul,hf,RingHom.id_apply]) }
  have hq (i : Iᵒᵖ) : (π i).comp q = p i := LinearMap.ext (fun a => hf a i)
  refine ⟨q,⟨⟨?_,?_⟩,hq⟩,?_⟩
  · intro a
    apply tensor_joint hc
    intro i
    calc
      _ = diagonal K (X.obj i) (π i (q a)) := diag_push (fun x : c.pt => c.π.app i x) (q a)
      _ = diagonal K (X.obj i) (p i a) := congrArg _ (hf a i)
      _ = TensorProduct.map (p i) (p i) (Coalgebra.comul a) := (hp i).1 a
      _ = _ := by
        have h := TensorProduct.map_map (π i) (π i) q q (Coalgebra.comul a)
        rw [hq] at h
        exact h.symm
  · intro a
    let i : Iᵒᵖ := @Classical.arbitrary _ IsCofiltered.nonempty
    rw [← aug_push (fun x : c.pt => c.π.app i x) (q a)]
    change augmentation K _ (π i (q a)) = _
    rw [show π i (q a) = p i a from hf a i,(hp i).2]
  · intro q' hq'
    apply LinearMap.ext
    intro a
    apply joint hc
    intro i
    exact (LinearMap.congr_fun (hq'.2 i) a).trans (hf a i).symm
