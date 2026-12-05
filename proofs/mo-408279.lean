import OMAStatements.S_mo_408279

/-!
# Injectivity of certain homomorphisms on free groups (Proof)

Let `q₂ : FreeGroup (A₁ ⊕ A₂) →* FreeGroup A₂` and `p₂ : FreeGroup (B₁ ⊕ B₂) →* FreeGroup B₂`
be the canonical projections killing `A₁` and `B₁`, and let `f₂bar := p₂ ∘ f|_{F(A₂)}`.
Since `f(F(A₁)) ⊆ F(B₁) ⊆ ker p₂`, we have `p₂ ∘ f = f₂bar ∘ q₂`, so `f x = 1` implies `q₂ x = 1`.

Using the semidirect-product decomposition
`FreeGroup (A₁ ⊕ A₂) ≃* FreeGroup (FreeGroup A₂ × A₁) ⋊ FreeGroup A₂`
(and likewise for `B₁, B₂`), elements of `ker q₂` lie in `FreeGroup (FreeGroup A₂ × A₁)` and
`f` restricts to a map `Φ : FreeGroup (FreeGroup A₂ × A₁) →* FreeGroup (FreeGroup B₂ × B₁)`
factoring as `Ψ ∘ Φ₁`:
1. `Φ₁` sends `(w, a₁)` to `(f₂bar w, ϕ(a₁))`, which is injective because both `f₂bar` and
   `ϕ := f|_{F(A₁)}` are injective (proved via reduced block words).
2. `Ψ` conjugates each generator `s = (y, b₁)` in `FreeGroup (FreeGroup B₂ × B₁)` by an
   element `c_y`, which is injective by the Magnus truncation homomorphism into
   `ℤ[FreeMonoid S]` modulo words of length `> d`.
-/

namespace OMA.Mo408279

private lemma fg_hom_ext {α G : Type*} [Group G] {f g : FreeGroup α →* G}
    (h : ∀ a, f (FreeGroup.of a) = g (FreeGroup.of a)) : f = g :=
  FreeGroup.lift.symm.injective (funext h)

section Decomp

private def shiftHom (A₁ A₂ : Type*) (w : FreeGroup A₂) :
    FreeGroup (FreeGroup A₂ × A₁) →* FreeGroup (FreeGroup A₂ × A₁) :=
  FreeGroup.map (fun p => (w * p.1, p.2))

private lemma shiftHom_one (A₁ A₂ : Type*) :
    shiftHom A₁ A₂ 1 = MonoidHom.id _ := by
  apply fg_hom_ext
  rintro ⟨w, a⟩
  simp [shiftHom]

private lemma shiftHom_mul (A₁ A₂ : Type*) (w₁ w₂ : FreeGroup A₂) :
    shiftHom A₁ A₂ (w₁ * w₂) = (shiftHom A₁ A₂ w₁).comp (shiftHom A₁ A₂ w₂) := by
  apply fg_hom_ext
  rintro ⟨w, a⟩
  simp [shiftHom, mul_assoc]

private def shiftAction (A₁ A₂ : Type*) :
    FreeGroup A₂ →* MulAut (FreeGroup (FreeGroup A₂ × A₁)) where
  toFun w :=
    { toFun := shiftHom A₁ A₂ w
      invFun := shiftHom A₁ A₂ w⁻¹
      left_inv := fun x => by
        rw [← MonoidHom.comp_apply, ← shiftHom_mul, inv_mul_cancel, shiftHom_one, MonoidHom.id_apply]
      right_inv := fun x => by
        rw [← MonoidHom.comp_apply, ← shiftHom_mul, mul_inv_cancel, shiftHom_one, MonoidHom.id_apply]
      map_mul' := (shiftHom A₁ A₂ w).map_mul }
  map_one' := MulEquiv.ext fun x => DFunLike.congr_fun (shiftHom_one A₁ A₂) x
  map_mul' w₁ w₂ := MulEquiv.ext fun x => DFunLike.congr_fun (shiftHom_mul A₁ A₂ w₁ w₂) x

private def toSemi (A₁ A₂ : Type*) :
    FreeGroup (A₁ ⊕ A₂) →*
      FreeGroup (FreeGroup A₂ × A₁) ⋊[shiftAction A₁ A₂] FreeGroup A₂ :=
  FreeGroup.lift <| Sum.elim
    (fun a₁ => SemidirectProduct.inl (FreeGroup.of (1, a₁)))
    (fun a₂ => SemidirectProduct.inr (FreeGroup.of a₂))

private def fromSemi (A₁ A₂ : Type*) :
    FreeGroup (FreeGroup A₂ × A₁) ⋊[shiftAction A₁ A₂] FreeGroup A₂ →*
      FreeGroup (A₁ ⊕ A₂) :=
  SemidirectProduct.lift
    (FreeGroup.lift fun p =>
      FreeGroup.map Sum.inr p.1 * FreeGroup.of (Sum.inl p.2) * (FreeGroup.map Sum.inr p.1)⁻¹)
    (FreeGroup.map Sum.inr)
    (fun w => by
      apply fg_hom_ext
      rintro ⟨w', a₁⟩
      simp [shiftAction, shiftHom, mul_assoc])

private lemma fromSemi_toSemi (A₁ A₂ : Type*) (x : FreeGroup (A₁ ⊕ A₂)) :
    fromSemi A₁ A₂ (toSemi A₁ A₂ x) = x := by
  have h : (fromSemi A₁ A₂).comp (toSemi A₁ A₂) = MonoidHom.id _ := by
    apply fg_hom_ext
    rintro (a₁ | a₂) <;> simp [fromSemi, toSemi]
  exact DFunLike.congr_fun h x

private lemma toSemi_injective (A₁ A₂ : Type*) : Function.Injective (toSemi A₁ A₂) :=
  Function.HasLeftInverse.injective ⟨fromSemi A₁ A₂, fromSemi_toSemi A₁ A₂⟩

private lemma rightHom_toSemi (A₁ A₂ : Type*) (x : FreeGroup (A₁ ⊕ A₂)) :
    SemidirectProduct.rightHom (toSemi A₁ A₂ x) =
      FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of) x := by
  have h : SemidirectProduct.rightHom.comp (toSemi A₁ A₂) =
      FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of) := by
    apply fg_hom_ext
    rintro (a₁ | a₂) <;> simp [toSemi]
  exact DFunLike.congr_fun h x

private lemma toSemi_inl (A₁ A₂ : Type*) (u : FreeGroup A₁) :
    toSemi A₁ A₂ (FreeGroup.map Sum.inl u) =
      SemidirectProduct.inl (FreeGroup.map (Prod.mk 1) u) := by
  have h : (toSemi A₁ A₂).comp (FreeGroup.map Sum.inl) =
      SemidirectProduct.inl.comp (FreeGroup.map (Prod.mk 1)) := by
    apply fg_hom_ext
    intro a₁
    simp [toSemi]
  exact DFunLike.congr_fun h u

end Decomp

section FiberMap

private def groupBlocks {Y A : Type*} [DecidableEq Y] :
    List ((Y × A) × Bool) → List (Y × List (A × Bool))
  | [] => []
  | ((y, a), b) :: t =>
    match groupBlocks t with
    | [] => [(y, [(a, b)])]
    | (y', L) :: r =>
      if y = y' then (y', (a, b) :: L) :: r
      else (y, [(a, b)]) :: (y', L) :: r

private lemma groupBlocks_spec {Y A : Type*} [DecidableEq Y] :
    ∀ W : List ((Y × A) × Bool), FreeGroup.IsReduced W →
      (groupBlocks W).IsChain (fun p q => p.1 ≠ q.1) ∧
      (∀ p ∈ groupBlocks W, p.2 ≠ [] ∧ FreeGroup.IsReduced p.2) ∧
      (∀ y a b t, W = ((y, a), b) :: t → ∃ L₀ r, groupBlocks W = (y, (a, b) :: L₀) :: r) ∧
      FreeGroup.mk W =
        ((groupBlocks W).map fun p => FreeGroup.map (Prod.mk p.1) (FreeGroup.mk p.2)).prod
  | [], _ => by
    refine ⟨List.isChain_nil, by simp [groupBlocks], ?_, ?_⟩
    · intro _ _ _ _ h; cases h
    · simp [groupBlocks]; rfl
  | [((y, a), b)], _ => by
    refine ⟨List.isChain_singleton _, ?_, ?_, ?_⟩
    · simp [groupBlocks]
    · intro _ _ _ _ h; cases h; exact ⟨[], [], rfl⟩
    · simp [groupBlocks, FreeGroup.map.mk]
  | ((y₁, a₁), b₁) :: ((y₂, a₂), b₂) :: t, hred => by
    have hpair : (y₁, a₁) = (y₂, a₂) → b₁ = b₂ := (FreeGroup.isReduced_cons_cons.mp hred).1
    have hred_tail : FreeGroup.IsReduced (((y₂, a₂), b₂) :: t) :=
      (FreeGroup.isReduced_cons_cons.mp hred).2
    obtain ⟨hchain, hmem, hhead, hprod⟩ := groupBlocks_spec (((y₂, a₂), b₂) :: t) hred_tail
    obtain ⟨L₀, r, hGB⟩ := hhead y₂ a₂ b₂ t rfl
    have hL : FreeGroup.IsReduced ((a₂, b₂) :: L₀) := (hmem (y₂, (a₂, b₂) :: L₀) (by simp [hGB])).2
    by_cases hy : y₁ = y₂
    · subst hy
      have ha : a₁ = a₂ → b₁ = b₂ := fun ha => hpair (by simp [ha])
      have hGB' : groupBlocks (((y₁, a₁), b₁) :: ((y₁, a₂), b₂) :: t) =
          (y₁, (a₁, b₁) :: (a₂, b₂) :: L₀) :: r := by
        change (match groupBlocks (((y₁, a₂), b₂) :: t) with
          | [] => [(y₁, [(a₁, b₁)])]
          | (y', L) :: r => if y₁ = y' then (y', (a₁, b₁) :: L) :: r
            else (y₁, [(a₁, b₁)]) :: (y', L) :: r) = _
        rw [hGB]
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hGB']
        rw [hGB] at hchain
        cases r with
        | nil => exact List.isChain_singleton _
        | cons hd tl =>
          simp only [List.isChain_cons_cons] at hchain ⊢
          exact hchain
      · rw [hGB']
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨by simp, FreeGroup.isReduced_cons_cons.mpr ⟨ha, hL⟩⟩
        · exact hmem p (by simp [hGB, hp])
      · intro y' a' b' t' hW
        cases hW
        exact ⟨(a₂, b₂) :: L₀, r, hGB'⟩
      · rw [hGB']
        have hmk : FreeGroup.mk (((y₁, a₁), b₁) :: ((y₁, a₂), b₂) :: t) =
            FreeGroup.map (Prod.mk y₁) (FreeGroup.mk [(a₁, b₁)]) *
              FreeGroup.mk (((y₁, a₂), b₂) :: t) := by
          have h1 : [((y₁, a₁), b₁)] ++ ((y₁, a₂), b₂) :: t =
              ((y₁, a₁), b₁) :: ((y₁, a₂), b₂) :: t := rfl
          rw [← h1, ← FreeGroup.mul_mk, FreeGroup.map.mk]
          rfl
        rw [hmk, hprod, hGB]
        simp only [List.map_cons, List.prod_cons, FreeGroup.map.mk, List.map_nil]
        rw [← mul_assoc, FreeGroup.mul_mk]
        rfl
    · have hGB' : groupBlocks (((y₁, a₁), b₁) :: ((y₂, a₂), b₂) :: t) =
          (y₁, [(a₁, b₁)]) :: (y₂, (a₂, b₂) :: L₀) :: r := by
        change (match groupBlocks (((y₂, a₂), b₂) :: t) with
          | [] => [(y₁, [(a₁, b₁)])]
          | (y', L) :: r => if y₁ = y' then (y', (a₁, b₁) :: L) :: r
            else (y₁, [(a₁, b₁)]) :: (y', L) :: r) = _
        rw [hGB]
        simp [hy]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hGB']
        rw [hGB] at hchain
        exact List.isChain_cons_cons.mpr ⟨hy, hchain⟩
      · rw [hGB']
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact ⟨by simp, FreeGroup.IsReduced.singleton⟩
        · exact hmem (y₂, (a₂, b₂) :: L₀) (by simp [hGB])
        · exact hmem p (by simp [hGB, hp])
      · intro y' a' b' t' hW
        cases hW
        exact ⟨[], (y₂, (a₂, b₂) :: L₀) :: r, hGB'⟩
      · rw [hGB']
        have hmk : FreeGroup.mk (((y₁, a₁), b₁) :: ((y₂, a₂), b₂) :: t) =
            FreeGroup.map (Prod.mk y₁) (FreeGroup.mk [(a₁, b₁)]) *
              FreeGroup.mk (((y₂, a₂), b₂) :: t) := by
          have h1 : [((y₁, a₁), b₁)] ++ ((y₂, a₂), b₂) :: t =
              ((y₁, a₁), b₁) :: ((y₂, a₂), b₂) :: t := rfl
          rw [← h1, ← FreeGroup.mul_mk, FreeGroup.map.mk]
          rfl
        rw [hmk, hprod, hGB]
        simp

private lemma isChain_map_fst {Y α β : Type*} (f : Y × α → Y × β) (hf : ∀ p, (f p).1 = p.1) :
    ∀ L : List (Y × α), L.IsChain (fun p q => p.1 ≠ q.1) →
      (L.map f).IsChain (fun p q => p.1 ≠ q.1)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, h => by
    have h1 : (f a).1 ≠ (f b).1 := by
      rw [hf a, hf b]
      exact (List.isChain_cons_cons.mp h).1
    exact List.isChain_cons_cons.mpr ⟨h1, isChain_map_fst f hf (b :: t) (List.isChain_cons_cons.mp h).2⟩

private lemma isReduced_map_prod_mk_append {Y B : Type*} {y : Y}
    {L : List (B × Bool)} {rest : List ((Y × B) × Bool)}
    (hL : FreeGroup.IsReduced L) (hrest : FreeGroup.IsReduced rest)
    (hhead : ∀ y' b' s' r', rest = ((y', b'), s') :: r' → y ≠ y') :
    FreeGroup.IsReduced ((L.map fun p => ((y, p.1), p.2)) ++ rest) := by
  induction L with
  | nil => simpa using hrest
  | cons p L ih =>
    cases L with
    | nil =>
      cases rest with
      | nil => exact FreeGroup.IsReduced.singleton
      | cons q r' =>
        rcases q with ⟨⟨y', b'⟩, s'⟩
        have hy : y ≠ y' := hhead y' b' s' r' rfl
        exact FreeGroup.isReduced_cons_cons.mpr ⟨fun h => absurd (congrArg Prod.fst h) hy, hrest⟩
    | cons p₂ L' =>
      have h12 : p.1 = p₂.1 → p.2 = p₂.2 := (FreeGroup.isReduced_cons_cons.mp hL).1
      have hL' : FreeGroup.IsReduced (p₂ :: L') := (FreeGroup.isReduced_cons_cons.mp hL).2
      exact FreeGroup.isReduced_cons_cons.mpr ⟨fun h => h12 (congrArg Prod.snd h), ih hL'⟩

private lemma isReduced_flatMap_blocks {Y B : Type*} :
    ∀ B' : List (Y × List (B × Bool)),
      B'.IsChain (fun p q => p.1 ≠ q.1) →
      (∀ p ∈ B', p.2 ≠ [] ∧ FreeGroup.IsReduced p.2) →
      FreeGroup.IsReduced (B'.flatMap fun p => p.2.map fun q => ((p.1, q.1), q.2))
  | [], _, _ => FreeGroup.IsReduced.nil
  | [(y, L)], _, hmem => by
    simpa using isReduced_map_prod_mk_append (hmem (y, L) (by simp)).2 FreeGroup.IsReduced.nil
      (fun _ _ _ _ h => by cases h)
  | (y₁, L₁) :: (y₂, L₂) :: r, hchain, hmem => by
    have hy : y₁ ≠ y₂ := (List.isChain_cons_cons.mp hchain).1
    have hchain' : ((y₂, L₂) :: r).IsChain (fun p q => p.1 ≠ q.1) :=
      (List.isChain_cons_cons.mp hchain).2
    have hmem' : ∀ p ∈ (y₂, L₂) :: r, p.2 ≠ [] ∧ FreeGroup.IsReduced p.2 :=
      fun p hp => hmem p (by simp [hp])
    have ih := isReduced_flatMap_blocks ((y₂, L₂) :: r) hchain' hmem'
    have hL₁ : FreeGroup.IsReduced L₁ := (hmem (y₁, L₁) (by simp)).2
    have hL₂ : L₂ ≠ [] := (hmem (y₂, L₂) (by simp)).1
    obtain ⟨⟨b₂, s₂⟩, L₂', hL₂eq⟩ := List.exists_cons_of_ne_nil hL₂
    refine isReduced_map_prod_mk_append hL₁ ih ?_
    intro y' b' s' r' hrest
    simp only [hL₂eq, List.map_cons] at hrest
    cases hrest
    exact hy

private def fiberMap (Y : Type*) {A B : Type*} (ϕ : FreeGroup A →* FreeGroup B) :
    FreeGroup (Y × A) →* FreeGroup (Y × B) :=
  FreeGroup.lift (fun p => FreeGroup.map (Prod.mk p.1) (ϕ (FreeGroup.of p.2)))

private lemma fiberMap_map_mk (Y : Type*) {A B : Type*} (ϕ : FreeGroup A →* FreeGroup B)
    (y : Y) (u : FreeGroup A) :
    fiberMap Y ϕ (FreeGroup.map (Prod.mk y) u) = FreeGroup.map (Prod.mk y) (ϕ u) := by
  have h : (fiberMap Y ϕ).comp (FreeGroup.map (Prod.mk y)) =
      (FreeGroup.map (Prod.mk y)).comp ϕ := by
    apply fg_hom_ext
    intro a
    simp [fiberMap]
  exact DFunLike.congr_fun h u

private lemma fiberMap_injective (Y : Type*) {A B : Type*} {ϕ : FreeGroup A →* FreeGroup B}
    (hϕ : Function.Injective ϕ) : Function.Injective (fiberMap Y ϕ) := by
  classical
  rw [injective_iff_map_eq_one]
  intro x hx
  have hxW : x = FreeGroup.mk x.toWord := FreeGroup.mk_toWord.symm
  obtain ⟨hchain, hmem, _, hprod⟩ := groupBlocks_spec x.toWord FreeGroup.isReduced_toWord
  set blocks := groupBlocks x.toWord
  set blocks' : List (Y × List (B × Bool)) :=
    blocks.map fun p => (p.1, (ϕ (FreeGroup.mk p.2)).toWord)
  have hchain' : blocks'.IsChain (fun p q => p.1 ≠ q.1) :=
    isChain_map_fst (fun p => (p.1, (ϕ (FreeGroup.mk p.2)).toWord)) (fun _ => rfl) blocks hchain
  have hmem' : ∀ p ∈ blocks', p.2 ≠ [] ∧ FreeGroup.IsReduced p.2 := by
    intro p hp
    simp only [blocks', List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hqspec := hmem q hq
    have hqne1 : FreeGroup.mk q.2 ≠ 1 := by
      intro h1
      have hw := congrArg FreeGroup.toWord h1
      rw [FreeGroup.toWord_mk, hqspec.2.reduce_eq, FreeGroup.toWord_one] at hw
      exact hqspec.1 hw
    have hϕne1 : ϕ (FreeGroup.mk q.2) ≠ 1 := fun h => hqne1 (hϕ (by simpa using h))
    exact ⟨fun hw => hϕne1 (FreeGroup.toWord_eq_nil_iff.mp hw), FreeGroup.isReduced_toWord⟩
  have hred' := isReduced_flatMap_blocks blocks' hchain' hmem'
  have hprod_flat :
      (blocks'.map fun p => FreeGroup.map (Prod.mk p.1) (FreeGroup.mk p.2)).prod =
        FreeGroup.mk (blocks'.flatMap fun p => p.2.map fun q => ((p.1, q.1), q.2)) := by
    clear hchain' hmem' hred'
    induction blocks' with
    | nil => rfl
    | cons p r ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, ih]
      rw [← FreeGroup.mul_mk, FreeGroup.map.mk]
  have heq1 : fiberMap Y ϕ x =
      FreeGroup.mk (blocks'.flatMap fun p => p.2.map fun q => ((p.1, q.1), q.2)) := by
    rw [hxW, hprod, map_list_prod, List.map_map]
    have hmap : (blocks.map (⇑(fiberMap Y ϕ) ∘ fun p => FreeGroup.map (Prod.mk p.1) (FreeGroup.mk p.2))) =
        (blocks'.map fun p => FreeGroup.map (Prod.mk p.1) (FreeGroup.mk p.2)) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      dsimp only [Function.comp_apply]
      rw [fiberMap_map_mk, FreeGroup.mk_toWord]
    rw [hmap, hprod_flat]
  rw [hx] at heq1
  have hw1 := congrArg FreeGroup.toWord heq1.symm
  rw [FreeGroup.toWord_mk, hred'.reduce_eq, FreeGroup.toWord_one] at hw1
  have hblocks'_nil : blocks' = [] := by
    cases h : blocks' with
    | nil => rfl
    | cons p r =>
      have hp := (hmem' p (by simp [h])).1
      simp only [h, List.flatMap_cons, List.append_eq_nil_iff, List.map_eq_nil_iff] at hw1
      exact absurd hw1.1 hp
  have hblocks_nil : blocks = [] := by
    simpa [blocks'] using hblocks'_nil
  have htoWord_nil : x.toWord = [] := by
    cases hw : x.toWord with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨⟨y, a⟩, b⟩
      have hgb : blocks ≠ [] := by
        obtain ⟨L₀, r, hr⟩ := (groupBlocks_spec x.toWord FreeGroup.isReduced_toWord).2.2.1 y a b tl hw
        simp [blocks, hr]
      exact absurd hblocks_nil hgb
  exact FreeGroup.toWord_eq_nil_iff.mp htoWord_nil

end FiberMap

section Magnus

noncomputable section

private abbrev Poly (S : Type*) := MonoidAlgebra ℤ (FreeMonoid S)

private def X {S : Type*} (s : S) : Poly S := MonoidAlgebra.single (FreeMonoid.of s) 1

private lemma length_of_pow {S : Type*} (s : S) (m : ℕ) : (FreeMonoid.of s ^ m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [pow_succ', FreeMonoid.length_mul, FreeMonoid.length_of, ih]; omega

private def minDeg {S : Type*} (k : ℕ) (x : Poly S) : Prop :=
  ∀ w : FreeMonoid S, w.length < k → x.coeff w = 0

private lemma minDeg_mono {S : Type*} {k₁ k₂ : ℕ} {x : Poly S} (h : k₁ ≤ k₂)
    (hx : minDeg k₂ x) : minDeg k₁ x :=
  fun w hw => hx w (lt_of_lt_of_le hw h)

private lemma minDeg_zero {S : Type*} (x : Poly S) : minDeg 0 x :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private lemma minDeg_add {S : Type*} {k : ℕ} {x y : Poly S}
    (hx : minDeg k x) (hy : minDeg k y) : minDeg k (x + y) :=
  fun w hw => by simp [hx w hw, hy w hw]

private lemma minDeg_neg {S : Type*} {k : ℕ} {x : Poly S}
    (hx : minDeg k x) : minDeg k (-x) :=
  fun w hw => by simp [hx w hw]

private lemma minDeg_X {S : Type*} (s : S) : minDeg 1 (X s) := by
  intro w hw
  have hw0 : w.length = 0 := Nat.lt_one_iff.mp hw
  have hw1 : w = 1 := FreeMonoid.length_eq_zero.mp hw0
  subst hw1
  simp [X]

private lemma minDeg_mul {S : Type*} {k₁ k₂ : ℕ} {x y : Poly S}
    (hx : minDeg k₁ x) (hy : minDeg k₂ y) : minDeg (k₁ + k₂) (x * y) := by
  classical
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  dsimp only
  split_ifs with huv
  · subst huv
    have hlen : u.length + v.length < k₁ + k₂ := by simpa [FreeMonoid.length_mul] using hw
    have hu_or_hv : u.length < k₁ ∨ v.length < k₂ := by omega
    rcases hu_or_hv with hu | hv
    · simp [hx u hu]
    · simp [hy v hv]
  · rfl

private lemma minDeg_pow {S : Type*} {k : ℕ} {x : Poly S} (hx : minDeg k x) (n : ℕ) :
    minDeg (n * k) (x ^ n) := by
  induction n with
  | zero => simpa using minDeg_zero 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact minDeg_mul ih hx

private def trunc {S : Type*} (d : ℕ) (x : Poly S) : Poly S :=
  MonoidAlgebra.coeffAddEquiv.symm (x.coeff.filter (fun w => w.length ≤ d))

private lemma trunc_coeff {S : Type*} (d : ℕ) (x : Poly S) (w : FreeMonoid S) :
    (trunc d x).coeff w = if w.length ≤ d then x.coeff w else 0 := by
  change (x.coeff.filter (fun w => w.length ≤ d)) w = _
  exact Finsupp.filter_apply (fun w : FreeMonoid S => w.length ≤ d) x.coeff w

private lemma minDeg_sub_trunc {S : Type*} (d : ℕ) (x : Poly S) :
    minDeg (d + 1) (x - trunc d x) := by
  intro w hw
  have hwd : w.length ≤ d := Nat.lt_succ_iff.mp hw
  simp [trunc_coeff, hwd]

private lemma mul_coeff_trunc {S : Type*} (d : ℕ) (x y : Poly S) {w : FreeMonoid S}
    (hw : w.length ≤ d) : (x * y).coeff w = (trunc d x * trunc d y).coeff w := by
  have hx : x = trunc d x + (x - trunc d x) := (add_sub_cancel _ _).symm
  have hy : y = trunc d y + (y - trunc d y) := (add_sub_cancel _ _).symm
  have hw' : w.length < d + 1 := Nat.lt_succ_of_le hw
  have h1 : minDeg (d + 1) ((x - trunc d x) * y) := by
    simpa using minDeg_mul (minDeg_sub_trunc d x) (minDeg_zero y)
  have h2 : minDeg (d + 1) (trunc d x * (y - trunc d y)) := by
    simpa using minDeg_mul (minDeg_zero (trunc d x)) (minDeg_sub_trunc d y)
  calc
    (x * y).coeff w = ((trunc d x + (x - trunc d x)) * y).coeff w := by rw [← hx]
    _ = (trunc d x * y + (x - trunc d x) * y).coeff w := by rw [add_mul]
    _ = (trunc d x * y).coeff w := by simp [h1 w hw']
    _ = (trunc d x * (trunc d y + (y - trunc d y))).coeff w := by rw [← hy]
    _ = (trunc d x * trunc d y + trunc d x * (y - trunc d y)).coeff w := by rw [mul_add]
    _ = (trunc d x * trunc d y).coeff w := by simp [h2 w hw']

private def magnusCon (S : Type*) (d : ℕ) : RingCon (Poly S) where
  r x y := trunc d x = trunc d y
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  add' {x₁ y₁ x₂ y₂} h1 h2 := by
    ext w
    change (trunc d (x₁ + x₂)).coeff w = (trunc d (y₁ + y₂)).coeff w
    simp only [trunc_coeff, MonoidAlgebra.coeff_add]
    split_ifs with hw
    · have e1 : x₁.coeff w = y₁.coeff w := by
        simpa [trunc_coeff, hw] using congrArg (fun f : Poly S => f.coeff w) h1
      have e2 : x₂.coeff w = y₂.coeff w := by
        simpa [trunc_coeff, hw] using congrArg (fun f : Poly S => f.coeff w) h2
      change x₁.coeff w + x₂.coeff w = y₁.coeff w + y₂.coeff w
      rw [e1, e2]
    · rfl
  mul' {x₁ y₁ x₂ y₂} h1 h2 := by
    ext w
    simp only [trunc_coeff]
    split_ifs with hw
    · rw [mul_coeff_trunc d x₁ x₂ hw, mul_coeff_trunc d y₁ y₂ hw, h1, h2]
    · rfl

private abbrev Q (S : Type*) (d : ℕ) := (magnusCon S d).Quotient

private def mkQ {S : Type*} (d : ℕ) : Poly S →+* Q S d :=
  (magnusCon S d).mk'

private lemma mkQ_eq_iff {S : Type*} (d : ℕ) (x y : Poly S) :
    mkQ d x = mkQ d y ↔ trunc d x = trunc d y :=
  Quotient.eq

private lemma mkQ_eq_zero_of_minDeg {S : Type*} (d : ℕ) {x : Poly S} (hx : minDeg (d + 1) x) :
    mkQ d x = 0 := by
  rw [← map_zero (mkQ d), mkQ_eq_iff]
  ext w
  simp only [trunc_coeff, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs with hw
  · exact hx w (Nat.lt_succ_of_le hw)
  · rfl

private def coeffQ {S : Type*} {d : ℕ} (q : Q S d) (w : FreeMonoid S) : ℤ :=
  Quotient.liftOn q (fun x => (trunc d x).coeff w) fun _ _ h => congrArg (fun f : Poly S => f.coeff w) h

@[simp]
private lemma coeffQ_mkQ {S : Type*} (d : ℕ) (x : Poly S) (w : FreeMonoid S) :
    coeffQ (mkQ d x) w = (trunc d x).coeff w := rfl

private lemma coeffQ_sub_one {S : Type*} (d : ℕ) (q : Q S d) (w : FreeMonoid S)
    [Decidable (w = 1)] (hw : w.length ≤ d) :
    coeffQ (q - 1) w = coeffQ q w - if w = 1 then 1 else 0 := by
  rcases Quotient.exists_rep q with ⟨x, rfl⟩
  change (trunc d (x - 1)).coeff w = (trunc d x).coeff w - if w = 1 then 1 else 0
  simp only [MonoidAlgebra.coeff_sub, trunc_coeff, hw, ↓reduceIte, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_single]
  by_cases h : w = 1
  · subst h; simp
  · simp [h]

private def unitOfMinDeg1 {S : Type*} (d : ℕ) (u : Poly S) (hu : minDeg 1 u) : (Q S d)ˣ where
  val := mkQ d (1 + u)
  inv := mkQ d (∑ i ∈ Finset.range (d + 1), (-u) ^ i)
  val_inv := by
    rw [← map_mul]
    have hmul : (1 + u) * ∑ i ∈ Finset.range (d + 1), (-u) ^ i = 1 - (-u) ^ (d + 1) := by
      have h1 : (1 + u) * ∑ i ∈ Finset.range (d + 1), (-u) ^ i =
          ∑ i ∈ Finset.range (d + 1), (-u) ^ i - ∑ i ∈ Finset.range (d + 1), (-u) ^ (i + 1) := by
        rw [add_mul, one_mul, Finset.mul_sum]
        have heq : ∑ i ∈ Finset.range (d + 1), u * (-u) ^ i =
            - ∑ i ∈ Finset.range (d + 1), (-u) ^ (i + 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ', ← neg_mul, neg_neg]
        rw [heq, sub_eq_add_neg]
      rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i => (-u) ^ i) (d + 1), pow_zero]
    rw [hmul, map_sub, map_one,
      mkQ_eq_zero_of_minDeg d (by simpa using minDeg_pow (minDeg_neg hu) (d + 1)), sub_zero]
  inv_val := by
    rw [← map_mul]
    have hmul : (∑ i ∈ Finset.range (d + 1), (-u) ^ i) * (1 + u) = 1 - (-u) ^ (d + 1) := by
      have h1 : (∑ i ∈ Finset.range (d + 1), (-u) ^ i) * (1 + u) =
          ∑ i ∈ Finset.range (d + 1), (-u) ^ i - ∑ i ∈ Finset.range (d + 1), (-u) ^ (i + 1) := by
        rw [mul_add, mul_one, Finset.sum_mul]
        have heq : ∑ i ∈ Finset.range (d + 1), (-u) ^ i * u =
            - ∑ i ∈ Finset.range (d + 1), (-u) ^ (i + 1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ, ← mul_neg, neg_neg]
        rw [heq, sub_eq_add_neg]
      rw [h1, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i => (-u) ^ i) (d + 1), pow_zero]
    rw [hmul, map_sub, map_one,
      mkQ_eq_zero_of_minDeg d (by simpa using minDeg_pow (minDeg_neg hu) (d + 1)), sub_zero]

private def magnus (S : Type*) (d : ℕ) : FreeGroup S →* (Q S d)ˣ :=
  FreeGroup.lift fun s => unitOfMinDeg1 d (X s) (minDeg_X s)

private def constHomR (S : Type*) : Poly S →+* ℤ where
  toFun x := x.coeff 1
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by
    classical
    rw [MonoidAlgebra.coeff_mul]
    have h1 : ∀ u : FreeMonoid S,
        (∑ v ∈ y.coeff.support, if u * v = 1 then x.coeff u * y.coeff v else 0) =
          if u = 1 then x.coeff 1 * y.coeff 1 else 0 := by
      intro u
      by_cases hu : u = 1
      · subst hu
        simp only [one_mul, ↓reduceIte]
        by_cases hy : (1 : FreeMonoid S) ∈ y.coeff.support
        · rw [Finset.sum_eq_single 1]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd hy h
        · simp only [Finsupp.notMem_support_iff.mp hy, mul_zero]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hv1 : v ≠ 1 := fun h => hy (h ▸ hv)
          simp [hv1]
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs with huv
        · have hlen := congrArg FreeMonoid.length huv
          simp only [FreeMonoid.length_mul, FreeMonoid.length_one, Nat.add_eq_zero_iff] at hlen
          exact absurd (FreeMonoid.length_eq_zero.mp hlen.1) hu
        · rfl
    rw [show (x.coeff.sum fun a₁ b₁ => y.coeff.sum fun a₂ b₂ => if a₁ * a₂ = 1 then b₁ * b₂ else 0) =
        ∑ u ∈ x.coeff.support, ∑ v ∈ y.coeff.support,
          if u * v = 1 then x.coeff u * y.coeff v else 0 from rfl]
    simp_rw [h1]
    by_cases hx : (1 : FreeMonoid S) ∈ x.coeff.support
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd hx h
    · simp only [Finsupp.notMem_support_iff.mp hx, zero_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu1 : u ≠ 1 := fun h => hx (h ▸ hu)
      simp [hu1]
  map_zero' := by simp
  map_add' _ _ := by simp

private def constHom (S : Type*) (d : ℕ) : Q S d →+* ℤ :=
  (magnusCon S d).lift (constHomR S) fun x y h => by
    change x.coeff 1 = y.coeff 1
    have e := congrArg (fun f : Poly S => f.coeff 1) h
    simpa [trunc_coeff] using e

private lemma constHom_magnus {S : Type*} (d : ℕ) (g : FreeGroup S) :
    constHom S d ((magnus S d g : (Q S d)ˣ) : Q S d) = 1 := by
  let hom : FreeGroup S →* ℤˣ :=
    (Units.map (constHom S d : Q S d →* ℤ)).comp (magnus S d)
  have htriv : hom = 1 := by
    apply fg_hom_ext
    intro s
    apply Units.ext
    simp only [hom, MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe,
      MonoidHom.one_apply, Units.val_one]
    have hof : ((magnus S d (FreeGroup.of s) : (Q S d)ˣ) : Q S d) = mkQ d (1 + X s) := by
      simp [magnus, unitOfMinDeg1]
    rw [hof]
    change (1 + X s).coeff 1 = 1
    simp [X, MonoidAlgebra.one_def]
  exact congrArg Units.val (DFunLike.congr_fun htriv g)

private lemma coeffQ_magnus_one {S : Type*} (d : ℕ) (g : FreeGroup S) :
    coeffQ ((magnus S d g : (Q S d)ˣ) : Q S d) 1 = 1 := by
  have h := constHom_magnus d g
  rcases Quotient.exists_rep ((magnus S d g : (Q S d)ˣ) : Q S d) with ⟨x, hx⟩
  have hx' : mkQ d x = ((magnus S d g : (Q S d)ˣ) : Q S d) := hx
  rw [← hx'] at h ⊢
  change x.coeff 1 = 1 at h
  change (trunc d x).coeff 1 = 1
  simpa [trunc_coeff] using h

private lemma coeffQ_magnus_eq {S : Type*} {d k : ℕ} (hdk : d ≤ k) (g : FreeGroup S)
    {w : FreeMonoid S} (hw : w.length ≤ d) :
    coeffQ ((magnus S d g : (Q S d)ˣ) : Q S d) w =
      coeffQ ((magnus S k g : (Q S k)ˣ) : Q S k) w := by
  let proj : Q S k →+* Q S d :=
    (magnusCon S k).lift (mkQ d) fun x y h => by
      change mkQ d x = mkQ d y
      rw [mkQ_eq_iff]
      ext u
      simp only [trunc_coeff]
      split_ifs with hu
      · have e := congrArg (fun f : Poly S => f.coeff u) h
        simp only [trunc_coeff, hu.trans hdk, ↓reduceIte] at e
        exact e
      · rfl
  have hproj : ∀ u : Poly S, proj (mkQ k u) = mkQ d u := fun _ => rfl
  have hcomp : (Units.map (proj : Q S k →* Q S d)).comp (magnus S k) = magnus S d := by
    apply fg_hom_ext
    intro s
    apply Units.ext
    simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe, magnus,
      FreeGroup.lift_apply_of]
    change proj (mkQ k (1 + X s)) = mkQ d (1 + X s)
    exact hproj (1 + X s)
  have hg := congrArg (fun u : (Q S d)ˣ => coeffQ (u : Q S d) w)
    (DFunLike.congr_fun hcomp g)
  rcases Quotient.exists_rep ((magnus S k g : (Q S k)ˣ) : Q S k) with ⟨x, hx⟩
  have hx' : mkQ k x = ((magnus S k g : (Q S k)ˣ) : Q S k) := hx
  simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe] at hg
  rw [← hx'] at hg ⊢
  rw [← hg, hproj x, coeffQ_mkQ, coeffQ_mkQ, trunc_coeff, trunc_coeff]
  simp [hw, hw.trans hdk]

private def groupRuns {S : Type*} [DecidableEq S] :
    List (S × Bool) → List (S × Bool × ℕ)
  | [] => []
  | (s, b) :: t =>
    match groupRuns t with
    | [] => [(s, b, 1)]
    | (s', b', c) :: r =>
      if s = s' then (s', b', c + 1) :: r
      else (s, b, 1) :: (s', b', c) :: r

private lemma groupRuns_spec {S : Type*} [DecidableEq S] :
    ∀ L : List (S × Bool), FreeGroup.IsReduced L →
      (groupRuns L).IsChain (fun p q => p.1 ≠ q.1) ∧
      (∀ p ∈ groupRuns L, 0 < p.2.2) ∧
      (∀ s b t, L = (s, b) :: t → ∃ c r, groupRuns L = (s, b, c) :: r) ∧
      FreeGroup.mk L =
        ((groupRuns L).map fun p =>
          (if p.2.1 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) ^ p.2.2).prod
  | [], _ => by
    refine ⟨List.isChain_nil, by simp [groupRuns], ?_, ?_⟩
    · intro _ _ _ h; cases h
    · simp [groupRuns]; rfl
  | [(s, b)], _ => by
    refine ⟨List.isChain_singleton _, ?_, ?_, ?_⟩
    · simp [groupRuns]
    · intro _ _ _ h; cases h; exact ⟨1, [], rfl⟩
    · simp [groupRuns]; cases b <;> rfl
  | (s₁, b₁) :: (s₂, b₂) :: t, hred => by
    have hpair : s₁ = s₂ → b₁ = b₂ := (FreeGroup.isReduced_cons_cons.mp hred).1
    have hred_tail : FreeGroup.IsReduced ((s₂, b₂) :: t) :=
      (FreeGroup.isReduced_cons_cons.mp hred).2
    obtain ⟨hchain, hmem, hhead, hprod⟩ := groupRuns_spec ((s₂, b₂) :: t) hred_tail
    obtain ⟨c, r, hGR⟩ := hhead s₂ b₂ t rfl
    by_cases hs : s₁ = s₂
    · subst hs
      have hb : b₁ = b₂ := hpair rfl
      subst hb
      have hGR' : groupRuns ((s₁, b₁) :: (s₁, b₁) :: t) = (s₁, b₁, c + 1) :: r := by
        change (match groupRuns ((s₁, b₁) :: t) with
          | [] => [(s₁, b₁, 1)]
          | (s', b', c) :: r => if s₁ = s' then (s', b', c + 1) :: r
            else (s₁, b₁, 1) :: (s', b', c) :: r) = _
        rw [hGR]
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hGR']
        rw [hGR] at hchain
        cases r with
        | nil => exact List.isChain_singleton _
        | cons hd tl =>
          simp only [List.isChain_cons_cons] at hchain ⊢
          exact hchain
      · rw [hGR']
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact Nat.succ_pos c
        · exact hmem p (by simp [hGR, hp])
      · intro s' b' t' hL; cases hL; exact ⟨c + 1, r, hGR'⟩
      · rw [hGR']
        have hmk : FreeGroup.mk ((s₁, b₁) :: (s₁, b₁) :: t) =
            (if b₁ then FreeGroup.of s₁ else (FreeGroup.of s₁)⁻¹) *
              FreeGroup.mk ((s₁, b₁) :: t) := by
          have h1 : [(s₁, b₁)] ++ (s₁, b₁) :: t = (s₁, b₁) :: (s₁, b₁) :: t := rfl
          rw [← h1, ← FreeGroup.mul_mk]
          cases b₁ <;> rfl
        rw [hmk, hprod, hGR]
        cases b₁
        · simp only [List.map_cons, List.prod_cons, Bool.false_eq_true, ↓reduceIte, ← mul_assoc]
          congr 1
          group
        · simp only [List.map_cons, List.prod_cons, ↓reduceIte, pow_succ', mul_assoc]
    · have hGR' : groupRuns ((s₁, b₁) :: (s₂, b₂) :: t) = (s₁, b₁, 1) :: (s₂, b₂, c) :: r := by
        change (match groupRuns ((s₂, b₂) :: t) with
          | [] => [(s₁, b₁, 1)]
          | (s', b', c) :: r => if s₁ = s' then (s', b', c + 1) :: r
            else (s₁, b₁, 1) :: (s', b', c) :: r) = _
        rw [hGR]
        simp [hs]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hGR']; rw [hGR] at hchain; exact List.isChain_cons_cons.mpr ⟨hs, hchain⟩
      · rw [hGR']
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact Nat.one_pos
        · exact hmem (s₂, b₂, c) (by simp [hGR])
        · exact hmem p (by simp [hGR, hp])
      · intro s' b' t' hL; cases hL; exact ⟨1, (s₂, b₂, c) :: r, hGR'⟩
      · rw [hGR']
        have hmk : FreeGroup.mk ((s₁, b₁) :: (s₂, b₂) :: t) =
            (if b₁ then FreeGroup.of s₁ else (FreeGroup.of s₁)⁻¹) *
              FreeGroup.mk ((s₂, b₂) :: t) := by
          have h1 : [(s₁, b₁)] ++ (s₂, b₂) :: t = (s₁, b₁) :: (s₂, b₂) :: t := rfl
          rw [← h1, ← FreeGroup.mul_mk]
          cases b₁ <;> rfl
        rw [hmk, hprod, hGR]
        simp

private def jumps {S : Type*} [DecidableEq S] : List S → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 0 else 1) + jumps (b :: t)

private lemma jumps_append_le {S : Type*} [DecidableEq S] :
    ∀ u v : List S, jumps (u ++ v) ≤ jumps u + jumps v + (if u ≠ [] ∧ v ≠ [] then 1 else 0)
  | [], v => by simp [jumps]
  | [a], [] => by simp [jumps]
  | [a], b :: v => by simp [jumps]; split_ifs <;> omega
  | a :: b :: u, v => by
    have ih := jumps_append_le (b :: u) v
    simp only [List.cons_append, jumps] at ih ⊢
    cases u with
    | nil =>
      cases v with
      | nil => simp [jumps] at ih ⊢
      | cons c w =>
        simp only [List.nil_append, jumps, ne_eq, not_false_eq_true,
          List.cons_ne_nil, and_self, ↓reduceIte] at ih ⊢
        split_ifs at ih ⊢ <;> omega
    | cons d u' =>
      simp only [List.cons_append, jumps, ne_eq, List.cons_ne_nil, not_false_eq_true,
        true_and] at ih ⊢
      split_ifs at ih ⊢ <;> omega

private lemma jumps_replicate {S : Type*} [DecidableEq S] (s : S) (m : ℕ) :
    jumps (List.replicate m s) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    cases m with
    | zero => rfl
    | succ m' =>
      simpa [List.replicate_succ, jumps] using ih

private lemma jumps_chain_ne {S : Type*} [DecidableEq S] :
    ∀ L : List S, L.IsChain (· ≠ ·) → L ≠ [] → jumps L + 1 = L.length
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [jumps]
  | a :: b :: t, hchain, _ => by
    have hab : a ≠ b := (List.isChain_cons_cons.mp hchain).1
    have ih := jumps_chain_ne (b :: t) (List.isChain_cons_cons.mp hchain).2 (by simp)
    simp only [jumps, hab, ↓reduceIte, List.length_cons] at ih ⊢
    omega

private lemma list_filter_lt_of_mem_false {α : Type*} (p : α → Bool) :
    ∀ (L : List α) {x : α}, x ∈ L → p x = false → (L.filter p).length < L.length
  | [], _, hx, _ => by simp at hx
  | a :: t, x, hx, hpx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [hpx, Nat.lt_succ_of_le (List.length_filter_le p t)]
    · by_cases hpa : p a = true
      · simp [hpa, list_filter_lt_of_mem_false p t hx' hpx]
      · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
        simp [hpa', Nat.lt_succ_of_le (List.length_filter_le p t)]

private lemma freeMonoid_length_prod {S : Type*} :
    ∀ ws : List (FreeMonoid S), ws.prod.length = (ws.map FreeMonoid.length).sum
  | [] => rfl
  | a :: t => by simp [FreeMonoid.length_mul, freeMonoid_length_prod t]

private lemma list_sum_gt_length_of_ge1 (L : List ℕ) (h1 : ∀ n ∈ L, 1 ≤ n)
    {n : ℕ} (hn : n ∈ L) (h2 : 2 ≤ n) : L.length < L.sum := by
  have hle : ∀ (M : List ℕ), (∀ m ∈ M, 1 ≤ m) → M.length ≤ M.sum := fun M hM => by
    induction M with
    | nil => simp
    | cons x xs ixs =>
      have := hM x (by simp)
      have := ixs (fun y hy => hM y (by simp [hy]))
      simp only [List.length_cons, List.sum_cons]
      omega
  induction L with
  | nil => simp at hn
  | cons a t ih =>
    have ha : 1 ≤ a := h1 a (by simp)
    have ht1 : ∀ m ∈ t, 1 ≤ m := fun m hm => h1 m (by simp [hm])
    rcases List.mem_cons.mp hn with rfl | hm
    · have := hle t ht1
      simp only [List.length_cons, List.sum_cons]
      omega
    · have := ih ht1 hm
      simp only [List.length_cons, List.sum_cons]
      omega

private lemma list_prod_replicate_eq_chain {S : Type*} [DecidableEq S] :
    ∀ (ss : List S) (ws : List (FreeMonoid S))
      (_ : ss.IsChain (· ≠ ·))
      (hlen : ws.length = ss.length),
      (∀ i (hi : i < ss.length), ∃ m, ws[i]'(hlen.symm ▸ hi) = FreeMonoid.of (ss[i]) ^ m) →
      ws.prod = FreeMonoid.ofList ss →
      ∀ i (hi : i < ss.length), ws[i]'(hlen.symm ▸ hi) = FreeMonoid.of (ss[i]) := by
  intro ss ws hchain hlen hmono hprod
  have hjumps_upper :
      ∀ (vs : List (FreeMonoid S)),
        (∀ v ∈ vs, ∃ s m, v = FreeMonoid.of s ^ m) →
        vs.prod ≠ 1 →
        jumps (vs.prod).toList + 1 ≤ (vs.filter (fun v => !v.toList.isEmpty)).length := by
    intro vs hvs hne_prod
    induction vs with
    | nil => exact absurd rfl hne_prod
    | cons v vs ih =>
      obtain ⟨s, m, rfl⟩ := hvs v (by simp)
      have hv_list : (FreeMonoid.of s ^ m).toList = List.replicate m s := by
        clear hvs ih hne_prod
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ihm, List.replicate_succ]
          rfl
      have hjv : jumps (FreeMonoid.of s ^ m).toList = 0 := by rw [hv_list, jumps_replicate]
      rw [List.prod_cons, FreeMonoid.toList_mul]
      have ha := jumps_append_le (FreeMonoid.of s ^ m).toList vs.prod.toList
      rw [hjv, zero_add] at ha
      by_cases hv1 : FreeMonoid.of s ^ m = 1
      · have hvs_ne : vs.prod ≠ 1 := by
          intro hvs1
          apply hne_prod
          rw [List.prod_cons, hv1, hvs1, one_mul]
        have ih' := ih (fun u hu => hvs u (by simp [hu])) hvs_ne
        simpa [hv1] using ih'
      · have hne : (FreeMonoid.of s ^ m).toList ≠ [] := by
          intro h
          have h1 : (FreeMonoid.of s ^ m).length = 0 := by
            change (FreeMonoid.of s ^ m).toList.length = 0
            rw [h]; rfl
          exact hv1 (FreeMonoid.length_eq_zero.mp h1)
        have hbool : (!(FreeMonoid.of s ^ m).toList.isEmpty) = true := by
          cases h : (FreeMonoid.of s ^ m).toList with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        rw [List.filter_cons]
        simp only [hbool, ↓reduceIte, List.length_cons]
        by_cases hvs1 : vs.prod = 1
        · have hjl0 : jumps ((FreeMonoid.of s ^ m).toList ++ vs.prod.toList) = 0 := by
            rw [hvs1, FreeMonoid.toList_one, List.append_nil, hjv]
          rw [hjl0]
          omega
        · have ih' := ih (fun u hu => hvs u (by simp [hu])) hvs1
          split_ifs at ha <;> omega
  have hvs_mono : ∀ v ∈ ws, ∃ s m, v = FreeMonoid.of s ^ m := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    obtain ⟨m, hm⟩ := hmono i (hlen ▸ hi)
    exact ⟨ss[i]'(hlen ▸ hi), m, hm⟩
  cases ss with
  | nil => intro i hi; simp at hi
  | cons s₀ ss₀ =>
    have hju := hjumps_upper ws hvs_mono (by
      rw [hprod]
      intro h1
      have hlen0 : (FreeMonoid.ofList (s₀ :: ss₀)).length = 0 := by rw [h1]; rfl
      simp at hlen0)
    rw [hprod] at hju
    have hjl := jumps_chain_ne (s₀ :: ss₀) hchain (by simp)
    have hfilt_le : (ws.filter (fun v => !v.toList.isEmpty)).length ≤ ws.length :=
      List.length_filter_le _ _
    have hfilt_eq : (ws.filter (fun v => !v.toList.isEmpty)).length = ws.length := by
      change jumps (s₀ :: ss₀) + 1 ≤ (ws.filter (fun v => !v.toList.isEmpty)).length at hju
      rw [hjl, ← hlen] at hju
      exact le_antisymm hfilt_le hju
    have hall_ne1 : ∀ i (hi : i < ws.length), ws[i] ≠ 1 := by
      have hmem : ∀ v ∈ ws, v ≠ 1 := by
        by_contra hcon
        push Not at hcon
        obtain ⟨v, hv, hv1⟩ := hcon
        have hv_false : (!v.toList.isEmpty) = false := by simp [hv1]
        have hlt := list_filter_lt_of_mem_false (fun u : FreeMonoid S => !u.toList.isEmpty) ws hv hv_false
        exact absurd hfilt_eq (Nat.ne_of_lt hlt)
      intro i hi; exact hmem ws[i] (List.getElem_mem hi)
    have hlen_sum : (ws.map FreeMonoid.length).sum = (s₀ :: ss₀).length := by
      have h1 := congrArg FreeMonoid.length hprod
      rw [freeMonoid_length_prod] at h1
      exact h1.trans (by rfl)
    have hlen_ge1 : ∀ i (hi : i < ws.length), 1 ≤ ws[i].length := by
      intro i hi
      by_contra hlt
      have h0 : ws[i].length = 0 := by omega
      exact hall_ne1 i hi (FreeMonoid.length_eq_zero.mp h0)
    have hlen_eq1 : ∀ i (hi : i < ws.length), ws[i].length = 1 := by
      intro i hi
      by_contra hne1
      have hge2 : 2 ≤ ws[i].length := by have := hlen_ge1 i hi; omega
      have hsum_gt : ws.length < (ws.map FreeMonoid.length).sum := by
        have h1' : ∀ m ∈ ws.map FreeMonoid.length, 1 ≤ m := by
          intro m hm
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          exact hlen_ge1 j hj
        have hmem_i : ws[i].length ∈ ws.map FreeMonoid.length :=
          List.mem_map_of_mem (List.getElem_mem hi)
        simpa using list_sum_gt_length_of_ge1 (ws.map FreeMonoid.length) h1' hmem_i hge2
      omega
    intro i hi
    obtain ⟨m, hm⟩ := hmono i hi
    have hmlen := congrArg FreeMonoid.length hm
    rw [hlen_eq1 i (hlen.symm ▸ hi), length_of_pow] at hmlen
    rw [hm, ← hmlen, pow_one]

private lemma mem_support_list_prod {S : Type*} :
    ∀ (gs : List (Poly S)) {v : FreeMonoid S}, v ∈ gs.prod.coeff.support →
      ∃ ws : List (FreeMonoid S), ∃ hlen : ws.length = gs.length,
        (∀ i (hi : i < gs.length), ws[i]'(hlen.symm ▸ hi) ∈ gs[i].coeff.support) ∧
        ws.prod = v
  | [], v, hv => by
    simp only [List.prod_nil, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.mem_support_iff] at hv
    have hv1 : v = 1 := by by_contra h; simp [h] at hv
    exact ⟨[], rfl, fun i hi => by simp at hi, hv1.symm⟩
  | g :: gs, v, hv => by
    classical
    rw [List.prod_cons, Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hv
    obtain ⟨u, hu, hu_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    obtain ⟨w, hw, hw_ite⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_sum
    dsimp only at hw_ite
    split_ifs at hw_ite with huw
    · obtain ⟨ws, hlen, hmem, hprod⟩ := mem_support_list_prod gs hw
      refine ⟨u :: ws, by simp [hlen], ?_, by simp [huw, hprod]⟩
      intro i hi
      cases i with
      | zero => exact hu
      | succ i' => exact hmem i' (by simpa using hi)
    · simp at hw_ite

private lemma ofFn_of_prod {S : Type*} (ss : List S) :
    (List.ofFn (fun i : Fin ss.length => FreeMonoid.of (ss[i]))).prod = FreeMonoid.ofList ss := by
  induction ss with
  | nil => rfl
  | cons a t iht =>
    rw [List.ofFn_succ, List.prod_cons]
    exact congrArg (FreeMonoid.of a * ·) iht

private lemma list_prod_chain_apply {S : Type*} [DecidableEq S] :
    ∀ (fs : List (Poly S)) (ss : List S),
      ss.IsChain (· ≠ ·) →
      ∀ (hlen : fs.length = ss.length),
      (∀ i (hi : i < fs.length) w, w ∈ fs[i].coeff.support →
        ∃ m, w = FreeMonoid.of (ss[i]'(hlen ▸ hi)) ^ m) →
      (∀ i (hi : i < fs.length), fs[i].coeff (FreeMonoid.of (ss[i]'(hlen ▸ hi))) ≠ 0) →
      fs.prod.coeff (FreeMonoid.ofList ss) =
        ∏ i : Fin fs.length, fs[i].coeff (FreeMonoid.of (ss[i]'(hlen ▸ i.2)))
  | [], [], _, _, _, _ => by simp [MonoidAlgebra.one_def]
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | f :: fs, s :: ss, hchain, hlen, hsupp, hne0 => by
    classical
    have hchain' : ss.IsChain (· ≠ ·) := List.IsChain.tail hchain
    have hlen' : fs.length = ss.length := by simpa using hlen
    have hsupp' : ∀ i (hi : i < fs.length) w, w ∈ fs[i].coeff.support →
        ∃ m, w = FreeMonoid.of (ss[i]'(hlen' ▸ hi)) ^ m :=
      fun i hi w hw => hsupp (i + 1) (by simp [hi]) w hw
    have hne0' : ∀ i (hi : i < fs.length), fs[i].coeff (FreeMonoid.of (ss[i]'(hlen' ▸ hi))) ≠ 0 :=
      fun i hi => hne0 (i + 1) (by simp [hi])
    have ih := list_prod_chain_apply fs ss hchain' hlen' hsupp' hne0'
    have hfs_ne0 : fs.prod.coeff (FreeMonoid.ofList ss) ≠ 0 := by
      rw [ih]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => hne0' i.1 i.2
    have hf_supp : FreeMonoid.of s ∈ f.coeff.support :=
      Finsupp.mem_support_iff.mpr (hne0 0 (by simp))
    have hfs_supp : FreeMonoid.ofList ss ∈ fs.prod.coeff.support :=
      Finsupp.mem_support_iff.mpr hfs_ne0
    rw [List.prod_cons, MonoidAlgebra.coeff_mul]
    change (∑ u ∈ f.coeff.support, ∑ v ∈ fs.prod.coeff.support,
        if u * v = FreeMonoid.ofList (s :: ss) then f.coeff u * fs.prod.coeff v else 0) = _
    rw [Finset.sum_eq_single (FreeMonoid.of s)]
    · rw [Finset.sum_eq_single (FreeMonoid.ofList ss)]
      · have hprod_eq : FreeMonoid.of s * FreeMonoid.ofList ss = FreeMonoid.ofList (s :: ss) := rfl
        simp only [hprod_eq, ↓reduceIte, ih, List.length_cons, Fin.prod_univ_succ]
        rfl
      · intro v hv hvne
        split_ifs with huv
        · exfalso
          obtain ⟨ws, hwslen, hwsmem, hwsprod⟩ := mem_support_list_prod fs hv
          have hall := list_prod_replicate_eq_chain (s :: ss) (FreeMonoid.of s :: ws) hchain
            (by simp [hwslen, hlen'])
            (fun i hi => by
              cases i with
              | zero => exact ⟨1, by simp⟩
              | succ i' =>
                have hi' : i' < fs.length := by simp at hi; omega
                exact hsupp' i' hi' (ws[i']'(hwslen.symm ▸ hi')) (hwsmem i' hi'))
            (by rw [List.prod_cons, hwsprod]; exact huv)
          have hws_eq : ws = List.ofFn (fun i : Fin ss.length => FreeMonoid.of (ss[i])) := by
            refine List.ext_getElem (by simp [hwslen, hlen']) fun i hi1 hi2 => ?_
            have hi' : i + 1 < (s :: ss).length := by simp only [List.length_cons]; omega
            rw [List.getElem_ofFn]
            exact hall (i + 1) hi'
          have hv_eq : v = FreeMonoid.ofList ss := by
            rw [← hwsprod, hws_eq]
            exact ofFn_of_prod ss
          exact hvne hv_eq
        · rfl
      · intro h; exact absurd hfs_supp h
    · intro u hu hune
      refine Finset.sum_eq_zero fun v hv => ?_
      split_ifs with huv
      · exfalso
        obtain ⟨ws, hwslen, hwsmem, hwsprod⟩ := mem_support_list_prod fs hv
        have hall := list_prod_replicate_eq_chain (s :: ss) (u :: ws) hchain
          (by simp [hwslen, hlen'])
          (fun i hi => by
            cases i with
            | zero => exact hsupp 0 (by simp) u hu
            | succ i' =>
              have hi' : i' < fs.length := by simp at hi; omega
              exact hsupp' i' hi' (ws[i']'(hwslen.symm ▸ hi')) (hwsmem i' hi'))
          (by rw [List.prod_cons, hwsprod]; exact huv)
        have h0 := hall 0 (by simp)
        exact hune (by simpa using h0)
      · rfl
    · intro h; exact absurd hf_supp h

private def runPoly {S : Type*} (k : ℕ) (p : S × Bool × ℕ) : Poly S :=
  if p.2.1 then (1 + X p.1) ^ p.2.2 else (∑ j ∈ Finset.range (k + 1), (-X p.1) ^ j) ^ p.2.2

private lemma mkQ_runPoly {S : Type*} (k : ℕ) (p : S × Bool × ℕ) :
    mkQ k (runPoly k p) =
      ((magnus S k ((if p.2.1 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) ^ p.2.2) : (Q S k)ˣ) :
        Q S k) := by
  rcases p with ⟨s, b, c⟩
  have hval : mkQ k (1 + X s) = ((magnus S k (FreeGroup.of s) : (Q S k)ˣ) : Q S k) := by
    simp [magnus, unitOfMinDeg1]
  have hinv : mkQ k (∑ j ∈ Finset.range (k + 1), (-X s) ^ j) =
      (((magnus S k (FreeGroup.of s))⁻¹ : (Q S k)ˣ) : Q S k) := by
    simp [magnus, unitOfMinDeg1]
  cases b
  · simp only [runPoly, Bool.false_eq_true, ↓reduceIte, map_pow, map_inv, Units.val_pow_eq_pow_val]
    rw [hinv]
  · simp only [runPoly, ↓reduceIte, map_pow, Units.val_pow_eq_pow_val]
    rw [hval]

private lemma support_mono_mul {S : Type*} {s : S} {f g : Poly S}
    (hf : ∀ w ∈ f.coeff.support, ∃ m, w = FreeMonoid.of s ^ m)
    (hg : ∀ w ∈ g.coeff.support, ∃ m, w = FreeMonoid.of s ^ m) :
    ∀ w ∈ (f * g).coeff.support, ∃ m, w = FreeMonoid.of s ^ m := by
  classical
  intro w hw
  rw [Finsupp.mem_support_iff, MonoidAlgebra.coeff_mul] at hw
  obtain ⟨u, hu, hu_sum⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, hv, hv_ite⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_sum
  dsimp only at hv_ite
  split_ifs at hv_ite with huv
  · obtain ⟨m₁, rfl⟩ := hf u hu
    obtain ⟨m₂, rfl⟩ := hg v hv
    exact ⟨m₁ + m₂, by rw [← huv, pow_add]⟩
  · simp at hv_ite

private lemma support_mono_pow {S : Type*} {s : S} {f : Poly S}
    (hf : ∀ w ∈ f.coeff.support, ∃ m, w = FreeMonoid.of s ^ m) (n : ℕ) :
    ∀ w ∈ (f ^ n).coeff.support, ∃ m, w = FreeMonoid.of s ^ m := by
  induction n with
  | zero =>
    intro w hw
    simp only [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hw
    have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    exact ⟨0, by simp [hw1]⟩
  | succ n ih =>
    rw [pow_succ']
    exact support_mono_mul hf ih

private lemma runPoly_support {S : Type*} (k : ℕ) (p : S × Bool × ℕ) :
    ∀ w ∈ (runPoly k p).coeff.support, ∃ m, w = FreeMonoid.of p.1 ^ m := by
  classical
  rcases p with ⟨s, b, c⟩
  have h1 : ∀ w ∈ (1 : Poly S).coeff.support, ∃ m, w = FreeMonoid.of s ^ m := fun w hw => by
    simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hw
    have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    exact ⟨0, by simp [hw1]⟩
  have hX : ∀ w ∈ (X s).coeff.support, ∃ m, w = FreeMonoid.of s ^ m := fun w hw => by
    simp only [X, MonoidAlgebra.coeff_single] at hw
    have hws : w = FreeMonoid.of s := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    exact ⟨1, by simp [hws]⟩
  have hnegX : ∀ w ∈ (-X s).coeff.support, ∃ m, w = FreeMonoid.of s ^ m := fun w hw => by
    simp only [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hw
    exact hX w hw
  cases b
  · apply support_mono_pow
    intro w hw
    simp only [MonoidAlgebra.coeff_sum] at hw
    rw [Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply] at hw
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact support_mono_pow hnegX j w (Finsupp.mem_support_iff.mpr hj)
  · apply support_mono_pow
    intro w hw
    simp only [MonoidAlgebra.coeff_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
    · exact h1 w h
    · exact hX w h

private lemma mul_coeff_of {S : Type*} {s : S} {f g : Poly S}
    (hf : ∀ w ∈ f.coeff.support, ∃ m, w = FreeMonoid.of s ^ m)
    (hg : ∀ w ∈ g.coeff.support, ∃ m, w = FreeMonoid.of s ^ m) :
    (f * g).coeff (FreeMonoid.of s) =
      f.coeff 1 * g.coeff (FreeMonoid.of s) + f.coeff (FreeMonoid.of s) * g.coeff 1 := by
  classical
  have hdecomp : ∀ m₁ m₂ : ℕ,
      FreeMonoid.of s ^ m₁ * FreeMonoid.of s ^ m₂ = FreeMonoid.of s ↔
        (m₁ = 0 ∧ m₂ = 1) ∨ (m₁ = 1 ∧ m₂ = 0) := by
    intro m₁ m₂
    rw [← pow_add]
    constructor
    · intro h
      have hlen := congrArg FreeMonoid.length h
      rw [length_of_pow, FreeMonoid.length_of] at hlen
      omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [MonoidAlgebra.coeff_mul]
  change (∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
      if u * v = FreeMonoid.of s then f.coeff u * g.coeff v else 0) = _
  have hsplit : (∑ u ∈ f.coeff.support, ∑ v ∈ g.coeff.support,
      if u * v = FreeMonoid.of s then f.coeff u * g.coeff v else 0) =
      (∑ u ∈ f.coeff.support, if u = 1 then f.coeff 1 * g.coeff (FreeMonoid.of s) else 0) +
      (∑ u ∈ f.coeff.support, if u = FreeMonoid.of s then f.coeff (FreeMonoid.of s) * g.coeff 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨m₁, rfl⟩ := hf u hu
    by_cases hm₁0 : m₁ = 0
    · subst hm₁0
      simp only [pow_zero, one_mul]
      have hne : (1 : FreeMonoid S) ≠ FreeMonoid.of s := by
        intro h; have := congrArg FreeMonoid.length h; simp at this
      simp only [↓reduceIte, hne, add_zero]
      by_cases hgs : FreeMonoid.of s ∈ g.coeff.support
      · rw [Finset.sum_eq_single (FreeMonoid.of s)]
        · simp
        · intro v _ hv; simp [hv]
        · intro h; exact absurd hgs h
      · simp only [Finsupp.notMem_support_iff.mp hgs, mul_zero]
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvs : v ≠ FreeMonoid.of s := fun h => hgs (h ▸ hv)
        simp [hvs]
    · by_cases hm₁1 : m₁ = 1
      · subst hm₁1
        simp only [pow_one]
        have hne : FreeMonoid.of s ≠ (1 : FreeMonoid S) := by
          intro h; have := congrArg FreeMonoid.length h; simp at this
        simp only [hne, ↓reduceIte, zero_add]
        have heq : ∀ v ∈ g.coeff.support,
            (if FreeMonoid.of s * v = FreeMonoid.of s then f.coeff (FreeMonoid.of s) * g.coeff v else 0) =
              if v = 1 then f.coeff (FreeMonoid.of s) * g.coeff 1 else 0 := by
          intro v _
          simp only [mul_eq_left]
          split_ifs with hv1
          · subst hv1; rfl
          · rfl
        rw [Finset.sum_congr rfl heq]
        by_cases hg1 : (1 : FreeMonoid S) ∈ g.coeff.support
        · rw [Finset.sum_eq_single 1]
          · simp
          · intro v _ hv; simp [hv]
          · intro h; exact absurd hg1 h
        · simp only [Finsupp.notMem_support_iff.mp hg1, mul_zero]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hv1 : v ≠ 1 := fun h => hg1 (h ▸ hv)
          simp [hv1]
      · have hne1 : FreeMonoid.of s ^ m₁ ≠ 1 := by
          intro h; have := congrArg FreeMonoid.length h; rw [length_of_pow] at this; simp at this; omega
        have hnes : FreeMonoid.of s ^ m₁ ≠ FreeMonoid.of s := by
          intro h; have := congrArg FreeMonoid.length h; rw [length_of_pow] at this; simp at this; omega
        simp only [hne1, hnes, ↓reduceIte, add_zero]
        refine Finset.sum_eq_zero fun v hv => ?_
        obtain ⟨m₂, rfl⟩ := hg v hv
        have hne : FreeMonoid.of s ^ m₁ * FreeMonoid.of s ^ m₂ ≠ FreeMonoid.of s := by
          intro h
          have := (hdecomp m₁ m₂).mp h
          omega
        simp [hne]
  rw [hsplit]
  have hs1 : (∑ u ∈ f.coeff.support, if u = 1 then f.coeff 1 * g.coeff (FreeMonoid.of s) else 0) =
      f.coeff 1 * g.coeff (FreeMonoid.of s) := by
    by_cases hf1 : (1 : FreeMonoid S) ∈ f.coeff.support
    · rw [Finset.sum_eq_single 1]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd hf1 h
    · simp only [Finsupp.notMem_support_iff.mp hf1, zero_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hu1 : u ≠ 1 := fun h => hf1 (h ▸ hu)
      simp [hu1]
  have hs2 : (∑ u ∈ f.coeff.support, if u = FreeMonoid.of s then f.coeff (FreeMonoid.of s) * g.coeff 1 else 0) =
      f.coeff (FreeMonoid.of s) * g.coeff 1 := by
    by_cases hfs : FreeMonoid.of s ∈ f.coeff.support
    · rw [Finset.sum_eq_single (FreeMonoid.of s)]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd hfs h
    · simp only [Finsupp.notMem_support_iff.mp hfs, zero_mul]
      refine Finset.sum_eq_zero fun u hu => ?_
      have hus : u ≠ FreeMonoid.of s := fun h => hfs (h ▸ hu)
      simp [hus]
  rw [hs1, hs2]

private lemma runPoly_coeff_of {S : Type*} (k : ℕ) (hk : 1 ≤ k) (p : S × Bool × ℕ) :
    (runPoly k p).coeff (FreeMonoid.of p.1) = if p.2.1 then (p.2.2 : ℤ) else -(p.2.2 : ℤ) := by
  classical
  rcases p with ⟨s, b, c⟩
  have hpow_const_of : ∀ (f : Poly S), (∀ w ∈ f.coeff.support, ∃ m, w = FreeMonoid.of s ^ m) →
      f.coeff 1 = 1 → ∀ n : ℕ,
        (f ^ n).coeff 1 = 1 ∧ (f ^ n).coeff (FreeMonoid.of s) = (n : ℤ) * f.coeff (FreeMonoid.of s) := by
    intro f hfs hf1 n
    induction n with
    | zero =>
      simp only [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_apply, ↓reduceIte, CharP.cast_eq_zero, zero_mul, true_and]
      split_ifs with h
      · have := congrArg FreeMonoid.length h; simp at this
      · rfl
    | succ n ih =>
      rw [pow_succ']
      constructor
      · have hm : constHomR S (f * f ^ n) = constHomR S f * constHomR S (f ^ n) := map_mul _ _ _
        change constHomR S (f * f ^ n) = 1
        rw [hm]
        change f.coeff 1 * (f ^ n).coeff 1 = 1
        rw [hf1, ih.1, mul_one]
      · rw [mul_coeff_of hfs (support_mono_pow hfs n), hf1, ih.1, ih.2]
        push_cast
        ring
  cases b
  · simp only [runPoly, Bool.false_eq_true, ↓reduceIte]
    set f : Poly S := ∑ j ∈ Finset.range (k + 1), (-X s) ^ j
    have hfs : ∀ w ∈ f.coeff.support, ∃ m, w = FreeMonoid.of s ^ m := by
      intro w hw
      simp only [f, MonoidAlgebra.coeff_sum] at hw
      rw [Finsupp.mem_support_iff, Finsupp.coe_finsetSum, Finset.sum_apply] at hw
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      refine support_mono_pow (fun u hu => ?_) j w (Finsupp.mem_support_iff.mpr hj)
      simp only [MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hu
      simp only [X, MonoidAlgebra.coeff_single] at hu
      have hus : u = FreeMonoid.of s := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
      exact ⟨1, by simp [hus]⟩
    have hf1 : f.coeff 1 = 1 := by
      have hcr : f.coeff 1 = constHomR S f := rfl
      rw [hcr, map_sum]
      have h0 : constHomR S ((-X s) ^ 0) = 1 := by simp
      have hj : ∀ j ∈ Finset.range (k + 1), j ≠ 0 → constHomR S ((-X s) ^ j) = 0 := by
        intro j _ hj0
        rw [map_pow, map_neg]
        have hX0 : constHomR S (X s) = 0 := by
          change (X s).coeff 1 = 0
          simp [X, MonoidAlgebra.coeff_single]
        rw [hX0, neg_zero, zero_pow hj0]
      rw [Finset.sum_eq_single 0]
      · exact h0
      · intro j hj1 hj0; exact hj j hj1 hj0
      · intro h; simp at h
    have hfs_of : f.coeff (FreeMonoid.of s) = -1 := by
      simp only [f, MonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      rw [Finset.sum_eq_single 1]
      · simp [X]
      · intro j _ hj1
        cases j with
        | zero =>
          simp only [pow_zero, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          split_ifs with h
          · have := congrArg FreeMonoid.length h; simp at this
          · rfl
        | succ j' =>
          have hjge2 : 2 ≤ j' + 1 := by omega
          have hm : minDeg (j' + 1) ((-X s) ^ (j' + 1)) := by
            simpa using minDeg_pow (minDeg_neg (minDeg_X s)) (j' + 1)
          exact hm (FreeMonoid.of s) (by simp; omega)
      · intro h; simp at h; omega
    have hres := (hpow_const_of f hfs hf1 c).2
    rw [hres, hfs_of]
    ring
  · simp only [runPoly, ↓reduceIte]
    set f : Poly S := 1 + X s
    have hfs : ∀ w ∈ f.coeff.support, ∃ m, w = FreeMonoid.of s ^ m := by
      intro w hw
      simp only [f, MonoidAlgebra.coeff_add] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h | h
      · simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at h
        have hw1 : w = 1 := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
        exact ⟨0, by simp [hw1]⟩
      · simp only [X, MonoidAlgebra.coeff_single] at h
        have hws : w = FreeMonoid.of s := Finset.mem_singleton.mp (Finsupp.support_single_subset h)
        exact ⟨1, by simp [hws]⟩
    have hf1 : f.coeff 1 = 1 := by
      simp [f, MonoidAlgebra.one_def, X]
    have hfs_of : f.coeff (FreeMonoid.of s) = 1 := by
      simp [f, MonoidAlgebra.one_def, X]
    have hres := (hpow_const_of f hfs hf1 c).2
    rw [hres, hfs_of, mul_one]

private lemma isChain_map_fst_list {S β : Type*} :
    ∀ L : List (S × β), L.IsChain (fun p q => p.1 ≠ q.1) →
      (L.map Prod.fst).IsChain (· ≠ ·)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | _ :: b :: t, h =>
    List.isChain_cons_cons.mpr
      ⟨(List.isChain_cons_cons.mp h).1, isChain_map_fst_list (b :: t) (List.isChain_cons_cons.mp h).2⟩

private lemma magnus_ne_one {S : Type*} {g : FreeGroup S} (hg : g ≠ 1) :
    ∃ W : FreeMonoid S, 1 ≤ W.length ∧
      coeffQ ((magnus S W.length g : (Q S W.length)ˣ) : Q S W.length) W ≠ 0 := by
  classical
  have hW_ne : g.toWord ≠ [] := fun h => hg (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨hchain, hmem, hhead, hprod⟩ := groupRuns_spec g.toWord FreeGroup.isReduced_toWord
  set R := groupRuns g.toWord
  set k := R.length
  have hk : 1 ≤ k := by
    obtain ⟨⟨s, b⟩, t, ht⟩ := List.exists_cons_of_ne_nil hW_ne
    obtain ⟨c, r, hr⟩ := hhead s b t ht
    simp [k, R, hr]
  set ss := R.map Prod.fst
  set W := FreeMonoid.ofList ss
  have hWlen : W.length = k := List.length_map _
  refine ⟨W, hWlen ▸ hk, ?_⟩
  rw [hWlen]
  set fs := R.map (runPoly k)
  have hmagnus : ((magnus S k g : (Q S k)ˣ) : Q S k) = mkQ k fs.prod := by
    have hgmk : g = FreeGroup.mk g.toWord := FreeGroup.mk_toWord.symm
    conv_lhs => rw [hgmk, hprod]
    rw [map_list_prod]
    have hval_prod : ∀ us : List (Q S k)ˣ, ((us.prod : (Q S k)ˣ) : Q S k) = (us.map Units.val).prod := by
      intro us; induction us with | nil => rfl | cons u us ih => simp [ih]
    rw [hval_prod, List.map_map, map_list_prod]
    congr 1
    simp only [fs, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    exact (mkQ_runPoly k p).symm
  have hchain_ss : ss.IsChain (· ≠ ·) := isChain_map_fst_list R hchain
  rw [hmagnus, coeffQ_mkQ, trunc_coeff]
  have hWle : W.length ≤ k := hWlen.le
  simp only [hWle, ↓reduceIte]
  have hlen_fs : fs.length = ss.length := by simp [fs, ss]
  have hfs_apply := list_prod_chain_apply fs ss hchain_ss hlen_fs
    (fun i hi w hw => by
      have hiR : i < R.length := by simpa [fs] using hi
      simp only [fs, List.getElem_map] at hw
      simpa [ss] using runPoly_support k (R[i]'hiR) w hw)
    (fun i hi => by
      have hiR : i < R.length := by simpa [fs] using hi
      simp only [fs, ss, List.getElem_map]
      have hpi : 0 < (R[i]'hiR).2.2 := hmem (R[i]'hiR) (List.getElem_mem hiR)
      rw [runPoly_coeff_of k hk (R[i]'hiR)]
      cases (R[i]'hiR).2.1 <;> simp <;> omega)
  rw [hfs_apply]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hiR : i.1 < R.length := by simpa [fs] using i.2
  simp only [fs, ss, Fin.getElem_fin, List.getElem_map]
  have hpi : 0 < (R[i.1]'hiR).2.2 := hmem (R[i.1]'hiR) (List.getElem_mem hiR)
  rw [runPoly_coeff_of k hk (R[i.1]'hiR)]
  cases (R[i.1]'hiR).2.1 <;> simp <;> omega

private lemma magnus_conj_inj {S : Type*} (b : S → FreeGroup S) :
    Function.Injective (FreeGroup.lift fun s => b s * FreeGroup.of s * (b s)⁻¹) := by
  classical
  rw [injective_iff_map_eq_one]
  intro g hΨ
  by_contra hg
  obtain ⟨W₀, hW₀len, hW₀ne⟩ := magnus_ne_one hg
  let P (n : ℕ) : Prop := ∃ w : FreeMonoid S, w.length = n ∧
    coeffQ ((magnus S w.length g : (Q S w.length)ˣ) : Q S w.length) w -
      (if w = 1 then 1 else 0) ≠ 0
  have hex : ∃ n, P n := ⟨W₀.length, W₀, rfl, by
    have hW₀ne1 : W₀ ≠ 1 := fun h => by subst h; simp at hW₀len
    simpa [hW₀ne1] using hW₀ne⟩
  let d := Nat.find hex
  obtain ⟨w₀, hw₀len, hw₀ne⟩ := Nat.find_spec hex
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hw₀1 : w₀ = 1 := FreeMonoid.length_eq_zero.mp (hw₀len.trans hd0)
    subst hw₀1
    have hc1 := coeffQ_magnus_one 0 g
    rw [FreeMonoid.length_one] at hw₀ne
    rw [hc1] at hw₀ne
    simp at hw₀ne
  have hmin : ∀ w : FreeMonoid S, w.length < d →
      coeffQ ((magnus S d g : (Q S d)ˣ) : Q S d) w - (if w = 1 then 1 else 0) = 0 := by
    intro w hwd
    have hnot : ¬ P w.length := Nat.find_min hex hwd
    have heq : coeffQ ((magnus S w.length g : (Q S w.length)ˣ) : Q S w.length) w -
        (if w = 1 then 1 else 0) = 0 := by
      by_contra hne
      exact hnot ⟨w, rfl, hne⟩
    rw [← coeffQ_magnus_eq (le_of_lt hwd) g le_rfl]
    exact heq
  let rep_b : S → Poly S := fun s =>
    Quotient.out ((magnus S d (b s) : (Q S d)ˣ) : Q S d)
  let rep_binv : S → Poly S := fun s =>
    Quotient.out ((magnus S d (b s)⁻¹ : (Q S d)ˣ) : Q S d)
  have hmk_b : ∀ s, mkQ d (rep_b s) = (magnus S d (b s) : (Q S d)ˣ) :=
    fun s => Quotient.out_eq _
  have hmk_binv : ∀ s, mkQ d (rep_binv s) = (magnus S d (b s)⁻¹ : (Q S d)ˣ) :=
    fun s => Quotient.out_eq _
  let u : S → Poly S := fun s => rep_b s - 1
  let v : S → Poly S := fun s => rep_binv s - 1
  have hu_min : ∀ s, minDeg 1 (u s) := fun s w hw => by
    have hw1 : w = 1 := FreeMonoid.length_eq_zero.mp (Nat.lt_one_iff.mp hw)
    subst hw1
    have hc := coeffQ_magnus_one d (b s)
    rw [← hmk_b s, coeffQ_mkQ, trunc_coeff] at hc
    simp only [FreeMonoid.length_one, Nat.zero_le, ↓reduceIte] at hc
    simp [u, MonoidAlgebra.one_def, hc]
  have hv_min : ∀ s, minDeg 1 (v s) := fun s w hw => by
    have hw1 : w = 1 := FreeMonoid.length_eq_zero.mp (Nat.lt_one_iff.mp hw)
    subst hw1
    have hc := coeffQ_magnus_one d (b s)⁻¹
    rw [← hmk_binv s, coeffQ_mkQ, trunc_coeff] at hc
    simp only [FreeMonoid.length_one, Nat.zero_le, ↓reduceIte] at hc
    simp [v, MonoidAlgebra.one_def, hc]
  let y : S → Poly S := fun s => (1 + u s) * X s * (1 + v s)
  have hy_sub : ∀ s, y s - X s = u s * X s + X s * v s + u s * X s * v s := fun s => by
    simp only [y, add_mul, mul_add, one_mul, mul_one]
    abel
  have hy_min2 : ∀ s, minDeg 2 (y s - X s) := fun s => by
    rw [hy_sub s]
    exact minDeg_add (minDeg_add (minDeg_mul (hu_min s) (minDeg_X s))
      (minDeg_mul (minDeg_X s) (hv_min s)))
      (minDeg_mono (by omega) (minDeg_mul (minDeg_mul (hu_min s) (minDeg_X s)) (hv_min s)))
  have hy_min1 : ∀ s, minDeg 1 (y s) := fun s => by
    have h : y s = X s + (y s - X s) := (add_sub_cancel _ _).symm
    rw [h]
    exact minDeg_add (minDeg_X s) (minDeg_mono (by omega) (hy_min2 s))
  let ly : FreeMonoid S →* Poly S := FreeMonoid.lift y
  let θR : Poly S →+* Poly S :=
    MonoidAlgebra.liftNCRingHom (Int.castRingHom (Poly S)) ly
      (fun n r => Int.cast_commute n (ly r))
  have hlift_min : ∀ w : FreeMonoid S, minDeg w.length (ly w) := by
    intro w
    induction w using FreeMonoid.inductionOn with
    | one => simpa [ly] using minDeg_zero 1
    | of s => simpa [ly] using hy_min1 s
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul, FreeMonoid.length_mul]
      exact minDeg_mul ih₁ ih₂
  have hθR_min : ∀ k (x : Poly S), minDeg k x → minDeg k (θR x) := by
    intro k x hx
    have hsum : θR x = ∑ w ∈ x.coeff.support, (x.coeff w : ℤ) • ly w := by
      simp [θR, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC, Finsupp.sum, zsmul_eq_mul]
    rw [hsum]
    intro a ha
    simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwlen : k ≤ w.length := by
      by_contra hlt
      exact Finsupp.mem_support_iff.mp hw (hx w (by omega))
    simp [(hlift_min w) a (lt_of_lt_of_le ha hwlen)]
  let θ : Q S d →+* Q S d :=
    (magnusCon S d).lift ((mkQ d).comp θR) fun x₁ x₂ h => by
      have hdiff : minDeg (d + 1) (x₁ - x₂) := by
        intro w hw
        have hwd : w.length ≤ d := Nat.lt_succ_iff.mp hw
        have e := congrArg (fun f : Poly S => f.coeff w) h
        simp only [trunc_coeff, hwd, ↓reduceIte] at e
        simp [e]
      have hθdiff : mkQ d (θR (x₁ - x₂)) = 0 :=
        mkQ_eq_zero_of_minDeg d (hθR_min (d + 1) (x₁ - x₂) hdiff)
      change mkQ d (θR x₁) = mkQ d (θR x₂)
      rw [← sub_eq_zero, ← map_sub (mkQ d), ← map_sub θR]
      exact hθdiff
  have hθ_magnus : ∀ x : FreeGroup S,
      θ ((magnus S d x : (Q S d)ˣ) : Q S d) =
        ((magnus S d (FreeGroup.lift (fun s => b s * FreeGroup.of s * (b s)⁻¹) x) : (Q S d)ˣ) :
          Q S d) := by
    have hhom : (Units.map (θ : Q S d →* Q S d)).comp (magnus S d) =
        (magnus S d).comp (FreeGroup.lift fun s => b s * FreeGroup.of s * (b s)⁻¹) := by
      apply fg_hom_ext
      intro s
      apply Units.ext
      simp only [MonoidHom.comp_apply, Units.coe_map, MonoidHom.coe_coe, FreeGroup.lift_apply_of]
      have hXs : ((magnus S d (FreeGroup.of s) : (Q S d)ˣ) : Q S d) = mkQ d (1 + X s) := by
        simp [magnus, unitOfMinDeg1]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, hXs]
      have hθ1X : θ (mkQ d (1 + X s)) = mkQ d (1 + y s) := by
        change mkQ d (θR (1 + X s)) = mkQ d (1 + y s)
        have h1X : θR (1 + X s) = 1 + y s := by
          rw [map_add, map_one]
          congr 1
          simp [θR, X, ly, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]
        rw [h1X]
      rw [hθ1X]
      have h1uv : mkQ d ((1 + u s) * (1 + v s)) = (1 : Q S d) := by
        rw [(mkQ d).map_mul]
        have hu1 : mkQ d (1 + u s) = ((magnus S d (b s) : (Q S d)ˣ) : Q S d) := by
          simpa [u] using hmk_b s
        have hv1 : mkQ d (1 + v s) = ((magnus S d (b s)⁻¹ : (Q S d)ˣ) : Q S d) := by
          simpa [v] using hmk_binv s
        rw [hu1, hv1, ← Units.val_mul, map_inv, mul_inv_cancel, Units.val_one]
      have hmul_eq : (1 + u s) * (1 + X s) * (1 + v s) =
          (1 + u s) * (1 + v s) + (1 + u s) * X s * (1 + v s) := by
        simp [add_mul, mul_add]; abel
      have hu1 : ((magnus S d (b s) : (Q S d)ˣ) : Q S d) = mkQ d (1 + u s) := by
        simpa [u] using (hmk_b s).symm
      have hv1 : ((magnus S d (b s)⁻¹ : (Q S d)ˣ) : Q S d) = mkQ d (1 + v s) := by
        simpa [v] using (hmk_binv s).symm
      rw [hu1, hv1, ← (mkQ d).map_mul, ← (mkQ d).map_mul, hmul_eq]
      rw [(mkQ d).map_add, (mkQ d).map_add, (mkQ d).map_one, h1uv]
    intro x
    exact congrArg Units.val (DFunLike.congr_fun hhom x)
  have hlift_diff : ∀ w : FreeMonoid S,
      minDeg (w.length + 1) (ly w - MonoidAlgebra.single w 1) := by
    intro w
    induction w using FreeMonoid.inductionOn with
    | one =>
      simp only [ly, map_one, FreeMonoid.length_one, MonoidAlgebra.one_def, sub_self]
      intro a _
      simp
    | of s =>
      simpa [ly, X] using hy_min2 s
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul, FreeMonoid.length_mul]
      have hsingle : MonoidAlgebra.single (w₁ * w₂) (1 : ℤ) =
          MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 := by
        simp [MonoidAlgebra.single_mul_single]
      rw [hsingle]
      have hid : ly w₁ * ly w₂ - MonoidAlgebra.single w₁ 1 * MonoidAlgebra.single w₂ 1 =
          (ly w₁ - MonoidAlgebra.single w₁ 1) * ly w₂ +
            MonoidAlgebra.single w₁ 1 * (ly w₂ - MonoidAlgebra.single w₂ 1) := by
        rw [sub_mul, mul_sub]; abel
      rw [hid]
      have hsingle_min : minDeg w₁.length (MonoidAlgebra.single w₁ (1 : ℤ)) := by
        intro a ha
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · rfl
      have hterm1 : minDeg (w₁.length + w₂.length + 1)
          ((ly w₁ - MonoidAlgebra.single w₁ 1) * ly w₂) := by
        have := minDeg_mul ih₁ (hlift_min w₂)
        simpa [add_comm, add_left_comm, add_assoc] using this
      have hterm2 : minDeg (w₁.length + w₂.length + 1)
          (MonoidAlgebra.single w₁ 1 * (ly w₂ - MonoidAlgebra.single w₂ 1)) := by
        have := minDeg_mul hsingle_min ih₂
        simpa [add_assoc] using this
      exact minDeg_add hterm1 hterm2
  let z : Q S d := (magnus S d g : (Q S d)ˣ) - 1
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hcz : coeffQ z w₀ = 0 := by
      rw [hz0]
      change coeffQ (mkQ d 0) w₀ = 0
      rw [coeffQ_mkQ]
      simp [trunc_coeff]
    rw [coeffQ_sub_one d _ w₀ hw₀len.le,
      ← coeffQ_magnus_eq (le_of_eq hw₀len) g le_rfl] at hcz
    exact hw₀ne hcz
  have hz_fix : θ z = z := by
    rcases Quotient.exists_rep z with ⟨r, hr⟩
    have hr_trunc : z = mkQ d (trunc d r) := by
      rw [← hr]
      change mkQ d r = mkQ d (trunc d r)
      rw [mkQ_eq_iff]
      ext w
      by_cases hw : w.length ≤ d <;> simp [trunc_coeff, hw]
    have hmin_r : minDeg d (trunc d r) := by
      intro w hwd
      have hcz := hmin w hwd
      have hrew : (trunc d r).coeff w = coeffQ z w := by
        rw [hr_trunc, coeffQ_mkQ, trunc_coeff]
        simp [trunc_coeff, le_of_lt hwd]
      rw [hrew]
      simpa [z, coeffQ_sub_one d _ w (le_of_lt hwd)] using hcz
    have hr_sum : trunc d r =
        ∑ w ∈ (trunc d r).coeff.support, (trunc d r).coeff w • MonoidAlgebra.single w 1 := by
      ext u
      simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul, Finsupp.coe_finsetSum,
        Finset.sum_apply, MonoidAlgebra.coeff_single]
      by_cases hu : u ∈ (trunc d r).coeff.support
      · rw [Finset.sum_eq_single u]
        · simp
        · intro v _ hvu; simp [hvu]
        · intro h; exact absurd hu h
      · rw [Finsupp.notMem_support_iff.mp hu]
        symm
        refine Finset.sum_eq_zero fun v hv => ?_
        have hvu : v ≠ u := fun h => hu (h ▸ hv)
        simp [hvu]
    have hθ_single : ∀ w ∈ (trunc d r).coeff.support,
        θ (mkQ d (MonoidAlgebra.single w 1)) = mkQ d (MonoidAlgebra.single w 1) := by
      intro w hw
      have hwle : w.length ≤ d := by
        by_contra hgt
        have h0 : (trunc d r).coeff w = 0 := by simp [trunc_coeff, hgt]
        exact Finsupp.mem_support_iff.mp hw h0
      have hwge : d ≤ w.length := by
        by_contra hlt
        exact Finsupp.mem_support_iff.mp hw (hmin_r w (by omega))
      have hwlen : w.length = d := le_antisymm hwle hwge
      change mkQ d (θR (MonoidAlgebra.single w 1)) = mkQ d (MonoidAlgebra.single w 1)
      have hθs : θR (MonoidAlgebra.single w 1) = ly w := by
        simp [θR, MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC]
      rw [hθs, ← sub_eq_zero, ← map_sub]
      exact mkQ_eq_zero_of_minDeg d (hwlen ▸ hlift_diff w)
    rw [hr_trunc]
    conv_lhs => rw [hr_sum]
    rw [map_sum, map_sum]
    have hsum_eq : ∑ w ∈ (trunc d r).coeff.support,
          θ (mkQ d ((trunc d r).coeff w • MonoidAlgebra.single w 1)) =
        ∑ w ∈ (trunc d r).coeff.support,
          mkQ d ((trunc d r).coeff w • MonoidAlgebra.single w 1) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [zsmul_eq_mul, map_mul, map_intCast, hθ_single w hw]
    rw [hsum_eq, ← map_sum, ← hr_sum]
  have hΨz : θ z =
      ((magnus S d (FreeGroup.lift (fun s => b s * FreeGroup.of s * (b s)⁻¹) g) : (Q S d)ˣ) :
        Q S d) - 1 := by
    rw [map_sub, map_one, hθ_magnus]
  rw [hΨ, map_one, Units.val_one, sub_self, hz_fix] at hΨz
  exact hz_ne hΨz

end

end Magnus

end OMA.Mo408279

theorem OMA.solution : type_of% @OMA.S_mo_408279.main := by
  classical
  intro A₁ A₂ B₁ B₂ _ _ _ _ f h1 hinj1 hinj2
  rw [injective_iff_map_eq_one]
  intro x hx
  let p₂ : FreeGroup (B₁ ⊕ B₂) →* FreeGroup B₂ :=
    FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)
  let q₂ : FreeGroup (A₁ ⊕ A₂) →* FreeGroup A₂ :=
    FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)
  let f₂bar : FreeGroup A₂ →* FreeGroup B₂ := p₂.comp (f.comp (FreeGroup.map Sum.inr))
  have hp₂_comp : p₂.comp f = f₂bar.comp q₂ := by
    apply OMA.Mo408279.fg_hom_ext
    rintro (a₁ | a₂)
    · obtain ⟨y, hy⟩ := h1 (FreeGroup.of a₁)
      have hp₂_inl : ∀ z : FreeGroup B₁, p₂ (FreeGroup.map Sum.inl z) = 1 := fun z => by
        have h : p₂.comp (FreeGroup.map Sum.inl) = 1 := by
          apply OMA.Mo408279.fg_hom_ext; intro b₁; simp [p₂]
        exact DFunLike.congr_fun h z
      simp only [MonoidHom.comp_apply, q₂, FreeGroup.lift_apply_of, Sum.elim_inl, map_one]
      rw [← FreeGroup.map.of (f := Sum.inl), hy, hp₂_inl y]
    · simp [q₂, f₂bar]
  have hq₂x : q₂ x = 1 := by
    apply hinj2
    have h : f₂bar (q₂ x) = p₂ (f x) := (DFunLike.congr_fun hp₂_comp x).symm
    rw [h, hx, map_one, map_one]
  have hrx : (OMA.Mo408279.toSemi A₁ A₂ x).right = 1 := by
    rw [← SemidirectProduct.rightHom_eq_right, OMA.Mo408279.rightHom_toSemi, hq₂x]
  have hx_inl : OMA.Mo408279.toSemi A₁ A₂ x =
      SemidirectProduct.inl (OMA.Mo408279.toSemi A₁ A₂ x).left := by
    ext <;> simp [hrx]
  set g := (OMA.Mo408279.toSemi A₁ A₂ x).left
  let ϕ_of : A₁ → FreeGroup B₁ := fun a₁ => Classical.choose (h1 (FreeGroup.of a₁))
  let ϕ : FreeGroup A₁ →* FreeGroup B₁ := FreeGroup.lift ϕ_of
  have hϕ_spec : f.comp (FreeGroup.map Sum.inl) = (FreeGroup.map Sum.inl).comp ϕ := by
    apply OMA.Mo408279.fg_hom_ext
    intro a₁
    simp only [MonoidHom.comp_apply, FreeGroup.map.of, ϕ, FreeGroup.lift_apply_of]
    exact Classical.choose_spec (h1 (FreeGroup.of a₁))
  have hϕ_inj : Function.Injective ϕ := by
    intro u₁ u₂ hu
    apply hinj1
    have e := congrArg (FreeGroup.map (Sum.inl : B₁ → B₁ ⊕ B₂)) hu
    simpa [MonoidHom.comp_apply, hϕ_spec] using e
  let b_fun : FreeGroup A₂ → FreeGroup (FreeGroup B₂ × B₁) :=
    fun w => (OMA.Mo408279.toSemi B₁ B₂ (f (FreeGroup.map Sum.inr w))).left
  have hb_right : ∀ w : FreeGroup A₂,
      (OMA.Mo408279.toSemi B₁ B₂ (f (FreeGroup.map Sum.inr w))).right = f₂bar w := fun w => by
    rw [← SemidirectProduct.rightHom_eq_right, OMA.Mo408279.rightHom_toSemi]
    rfl
  let c_fun : FreeGroup B₂ × B₁ → FreeGroup (FreeGroup B₂ × B₁) := fun p =>
    if h : ∃ w, f₂bar w = p.1 then b_fun (Classical.choose h) else 1
  let Ψ : FreeGroup (FreeGroup B₂ × B₁) →* FreeGroup (FreeGroup B₂ × B₁) :=
    FreeGroup.lift fun p => c_fun p * FreeGroup.of p * (c_fun p)⁻¹
  let Φ₁ : FreeGroup (FreeGroup A₂ × A₁) →* FreeGroup (FreeGroup B₂ × B₁) :=
    (OMA.Mo408279.fiberMap (FreeGroup B₂) ϕ).comp (FreeGroup.map (Prod.map f₂bar id))
  have hΦ_eq : ((OMA.Mo408279.toSemi B₁ B₂).comp (f.comp (OMA.Mo408279.fromSemi A₁ A₂))).comp
      SemidirectProduct.inl = SemidirectProduct.inl.comp (Ψ.comp Φ₁) := by
    apply OMA.Mo408279.fg_hom_ext
    rintro ⟨w, a₁⟩
    simp only [MonoidHom.comp_apply, SemidirectProduct.lift_inl, FreeGroup.lift_apply_of,
      OMA.Mo408279.fromSemi]
    rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv]
    have hinl_a : OMA.Mo408279.toSemi B₁ B₂ (f (FreeGroup.of (Sum.inl a₁))) =
        SemidirectProduct.inl (FreeGroup.map (Prod.mk 1) (ϕ (FreeGroup.of a₁))) := by
      have ha' : f (FreeGroup.of (Sum.inl a₁)) = FreeGroup.map Sum.inl (ϕ (FreeGroup.of a₁)) := by
        simpa [FreeGroup.map.of] using DFunLike.congr_fun hϕ_spec (FreeGroup.of a₁)
      rw [ha', OMA.Mo408279.toSemi_inl]
    have hsemi_w : OMA.Mo408279.toSemi B₁ B₂ (f (FreeGroup.map Sum.inr w)) =
        ⟨b_fun w, f₂bar w⟩ := by
      ext
      · rfl
      · exact hb_right w
    rw [hinl_a, hsemi_w]
    have hconj : (⟨b_fun w, f₂bar w⟩ :
          FreeGroup (FreeGroup B₂ × B₁) ⋊[OMA.Mo408279.shiftAction B₁ B₂] FreeGroup B₂) *
        SemidirectProduct.inl (FreeGroup.map (Prod.mk 1) (ϕ (FreeGroup.of a₁))) *
        (⟨b_fun w, f₂bar w⟩ :
          FreeGroup (FreeGroup B₂ × B₁) ⋊[OMA.Mo408279.shiftAction B₁ B₂] FreeGroup B₂)⁻¹ =
        SemidirectProduct.inl
          (b_fun w * FreeGroup.map (Prod.mk (f₂bar w)) (ϕ (FreeGroup.of a₁)) * (b_fun w)⁻¹) := by
      rw [show (⟨b_fun w, f₂bar w⟩ :
          FreeGroup (FreeGroup B₂ × B₁) ⋊[OMA.Mo408279.shiftAction B₁ B₂] FreeGroup B₂) =
          SemidirectProduct.inl (b_fun w) * SemidirectProduct.inr (f₂bar w) from
          (SemidirectProduct.inl_left_mul_inr_right _).symm,
        mul_inv_rev]
      have hmid : (SemidirectProduct.inr (f₂bar w) :
            FreeGroup (FreeGroup B₂ × B₁) ⋊[OMA.Mo408279.shiftAction B₁ B₂] FreeGroup B₂) *
          SemidirectProduct.inl (FreeGroup.map (Prod.mk 1) (ϕ (FreeGroup.of a₁))) *
          (SemidirectProduct.inr (f₂bar w))⁻¹ =
          SemidirectProduct.inl (FreeGroup.map (Prod.mk (f₂bar w)) (ϕ (FreeGroup.of a₁))) := by
        rw [← map_inv, ← SemidirectProduct.inl_aut]
        congr 1
        have hact : (OMA.Mo408279.shiftAction B₁ B₂ (f₂bar w)).toMonoidHom.comp
            (FreeGroup.map (Prod.mk 1)) = FreeGroup.map (Prod.mk (f₂bar w)) := by
          apply OMA.Mo408279.fg_hom_ext
          intro b₁
          simp [OMA.Mo408279.shiftAction, OMA.Mo408279.shiftHom]
        exact DFunLike.congr_fun hact (ϕ (FreeGroup.of a₁))
      calc
        (SemidirectProduct.inl (b_fun w) * SemidirectProduct.inr (f₂bar w)) *
            SemidirectProduct.inl (FreeGroup.map (Prod.mk 1) (ϕ (FreeGroup.of a₁))) *
            ((SemidirectProduct.inr (f₂bar w))⁻¹ * (SemidirectProduct.inl (b_fun w))⁻¹)
            = SemidirectProduct.inl (b_fun w) *
                (SemidirectProduct.inr (f₂bar w) *
                  SemidirectProduct.inl (FreeGroup.map (Prod.mk 1) (ϕ (FreeGroup.of a₁))) *
                  (SemidirectProduct.inr (f₂bar w))⁻¹) *
                (SemidirectProduct.inl (b_fun w))⁻¹ := by
          simp only [mul_assoc]
        _ = SemidirectProduct.inl (b_fun w) *
              SemidirectProduct.inl (FreeGroup.map (Prod.mk (f₂bar w)) (ϕ (FreeGroup.of a₁))) *
              (SemidirectProduct.inl (b_fun w))⁻¹ := by
          rw [hmid]
        _ = SemidirectProduct.inl
              (b_fun w * FreeGroup.map (Prod.mk (f₂bar w)) (ϕ (FreeGroup.of a₁)) * (b_fun w)⁻¹) := by
          simp only [map_mul, map_inv]
    rw [hconj]
    congr 1
    have hc_eq : ∀ b₁ : B₁, c_fun (f₂bar w, b₁) = b_fun w := fun b₁ => by
      have hex : ∃ w', f₂bar w' = f₂bar w := ⟨w, rfl⟩
      simp only [c_fun, dif_pos hex]
      have hcw : Classical.choose hex = w := hinj2 (Classical.choose_spec hex)
      rw [hcw]
    have hΨ_map : ∀ u : FreeGroup B₁,
        Ψ (FreeGroup.map (Prod.mk (f₂bar w)) u) =
          b_fun w * FreeGroup.map (Prod.mk (f₂bar w)) u * (b_fun w)⁻¹ := fun u => by
      have hhom : Ψ.comp (FreeGroup.map (Prod.mk (f₂bar w))) =
          (MulAut.conj (b_fun w)).toMonoidHom.comp (FreeGroup.map (Prod.mk (f₂bar w))) := by
        apply OMA.Mo408279.fg_hom_ext
        intro b₁
        simp [Ψ, hc_eq b₁, MulAut.conj_apply]
      exact DFunLike.congr_fun hhom u
    have hΦ₁_of : Φ₁ (FreeGroup.of (w, a₁)) = FreeGroup.map (Prod.mk (f₂bar w)) (ϕ (FreeGroup.of a₁)) := by
      simp [Φ₁, OMA.Mo408279.fiberMap]
    rw [hΦ₁_of, hΨ_map]
  have hx_eq : x = OMA.Mo408279.fromSemi A₁ A₂ (SemidirectProduct.inl g) := by
    rw [← OMA.Mo408279.fromSemi_toSemi A₁ A₂ x, hx_inl]
  have hinl_one : SemidirectProduct.inl (Ψ (Φ₁ g)) =
      (SemidirectProduct.inl 1 :
        FreeGroup (FreeGroup B₂ × B₁) ⋊[OMA.Mo408279.shiftAction B₁ B₂] FreeGroup B₂) := by
    have h1 := DFunLike.congr_fun hΦ_eq g
    simp only [MonoidHom.comp_apply, map_one] at h1 ⊢
    rw [← h1, ← hx_eq, hx, map_one]
  have hΨg : Ψ (Φ₁ g) = 1 := SemidirectProduct.inl_injective hinl_one
  have hΦ₁g : Φ₁ g = 1 := by
    apply OMA.Mo408279.magnus_conj_inj c_fun
    simpa [Ψ] using hΨg
  have hmap_g : FreeGroup.map (Prod.map f₂bar id) g = 1 := by
    apply OMA.Mo408279.fiberMap_injective (FreeGroup B₂) hϕ_inj
    simpa [Φ₁] using hΦ₁g
  have hg1 : g = 1 := by
    apply FreeGroup.map_injective (hinj2.prodMap Function.injective_id)
    exact hmap_g
  apply OMA.Mo408279.toSemi_injective A₁ A₂
  rw [hx_inl, hg1, map_one, map_one]
