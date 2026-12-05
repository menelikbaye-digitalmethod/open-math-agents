import OMAStatements.S_mo_486103

namespace OMA.S_mo_486103

open CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u

section Comparison

variable {A : Type u} [Ring A]

private theorem short_zero {Y X : ModuleCat.{u} A} (S : Short Y X) :
    S.i ≫ S.p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact S.exactness.apply_apply_eq_zero x

private theorem short_desc {Y X W : ModuleCat.{u} A} (S : Short Y X)
    (b : S.mid ⟶ W) (hb : S.i ≫ b = 0) :
    ∃ c : X ⟶ W, S.p ≫ c = b := by
  have he : Function.Exact S.i.hom S.p.hom := S.exactness
  let e := he.linearEquivOfSurjective S.surj
  have hk : S.i.hom.range ≤ b.hom.ker := by
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hb) x
  let c := ModuleCat.ofHom ((S.i.hom.range.liftQ b.hom hk).comp e.symm.toLinearMap)
  refine ⟨c, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change (S.i.hom.range.liftQ b.hom hk) (e.symm (S.p.hom x)) = b.hom x
  rw [Function.Exact.linearEquivOfSurjective_symm_apply]
  rfl

private theorem short_extend {Y X W : ModuleCat.{u} A} (S : Short Y X)
    (hW : Injective W) (b : Y ⟶ W) :
    ∃ c : S.mid ⟶ W, S.i ≫ c = b := by
  let : Injective W := hW
  let : Mono S.i := (ModuleCat.mono_iff_injective _).2 S.inj
  exact ⟨Injective.factorThru b S.i, Injective.comp_factorThru b S.i⟩

/-- Extend a map across the left injection and descend its composite with the right projection. -/
private theorem short_compare {Y X Y' X' : ModuleCat.{u} A} (S : Short Y X)
    (T : Short Y' X') (hT : Injective T.mid) (f : Y ⟶ Y') :
    ∃ g : X ⟶ X', ShortDiagram f g S T := by
  obtain ⟨b, hb⟩ := short_extend S hT (f ≫ T.i)
  obtain ⟨g, hg⟩ := short_desc S (b ≫ T.p) (by
    rw [← Category.assoc, hb, Category.assoc, short_zero, comp_zero])
  exact ⟨g, b, hb, hg.symm⟩

private theorem short_compare_sub {Y X Y' X' : ModuleCat.{u} A} {S : Short Y X}
    {T : Short Y' X'} {f f' : Y ⟶ Y'} {g g' : X ⟶ X'}
    (h : ShortDiagram f g S T) (h' : ShortDiagram f' g' S T)
    (r : S.mid ⟶ T.mid) (hr : S.i ≫ r = (f - f') ≫ T.i)
    (hr' : r ≫ T.p = 0) :
    ∃ b : X ⟶ T.mid, g - g' = b ≫ T.p := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b', h₁', h₂'⟩ := h'
  obtain ⟨s, hs⟩ := short_desc S (b - b' - r) (by
    rw [Preadditive.comp_sub, Preadditive.comp_sub, h₁, h₁', hr, Preadditive.sub_comp, sub_self])
  let : Epi S.p := (ModuleCat.epi_iff_surjective _).2 S.surj
  refine ⟨s, (cancel_epi S.p).mp ?_⟩
  rw [← Category.assoc, hs, Preadditive.sub_comp, Preadditive.sub_comp, h₂, h₂', hr', sub_zero,
    Preadditive.comp_sub]

private theorem short_id {Y X : ModuleCat.{u} A} (S : Short Y X) :
    ShortDiagram (𝟙 Y) (𝟙 X) S S :=
  ⟨𝟙 _, by simp, by simp⟩

private theorem short_comp {Y X Y' X' Y'' X'' : ModuleCat.{u} A}
    {S : Short Y X} {T : Short Y' X'} {U : Short Y'' X''}
    {f : Y ⟶ Y'} {g : X ⟶ X'} {f' : Y' ⟶ Y''} {g' : X' ⟶ X''}
    (h : ShortDiagram f g S T) (h' : ShortDiagram f' g' T U) :
    ShortDiagram (f ≫ f') (g ≫ g') S U := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b', h₁', h₂'⟩ := h'
  exact ⟨b ≫ b', by rw [← Category.assoc, h₁, Category.assoc, h₁', Category.assoc],
    by rw [Category.assoc, h₂', ← Category.assoc, h₂, Category.assoc]⟩

private theorem diagram_id {Y : ModuleCat.{u} A} :
    ∀ (k : ℕ) {X : ModuleCat.{u} A} (S : Extension Y k X), Diagram (𝟙 Y) k (𝟙 X) S S
  | 0, _, S => short_id S
  | k + 1, _, S => ⟨𝟙 _, diagram_id k S.2.1, short_id S.2.2⟩

private theorem diagram_comp {Y Y' Y'' : ModuleCat.{u} A}
    (f : Y ⟶ Y') (f' : Y' ⟶ Y'') :
    ∀ (k : ℕ) {X X' X'' : ModuleCat.{u} A} {g : X ⟶ X'} {g' : X' ⟶ X''}
      {S : Extension Y k X} {T : Extension Y' k X'} {U : Extension Y'' k X''},
      Diagram f k g S T → Diagram f' k g' T U → Diagram (f ≫ f') k (g ≫ g') S U
  | 0, _, _, _, _, _, _, _, _, h, h' => short_comp h h'
  | k + 1, _, _, _, _, _, _, _, _, ⟨b, h, h₀⟩, ⟨b', h', h₀'⟩ =>
    ⟨b ≫ b', diagram_comp f f' k h h', short_comp h₀ h₀'⟩

private abbrev lastShort {Y X : ModuleCat.{u} A} :
    (k : ℕ) → Extension Y k X → Σ Z : ModuleCat.{u} A, Short Z X
  | 0, S => ⟨Y, S⟩
  | _ + 1, S => ⟨S.1, S.2.2⟩

private def InjectiveMids {Y : ModuleCat.{u} A} :
    (k : ℕ) → {X : ModuleCat.{u} A} → Extension Y k X → Prop
  | 0, _, S => Injective (show Short Y _ from S).mid
  | k + 1, _, S => InjectiveMids k S.2.1 ∧ Injective S.2.2.mid

private theorem last_injective {Y X : ModuleCat.{u} A} (k : ℕ) (S : Extension Y k X)
    (h : InjectiveMids k S) : Injective (lastShort k S).2.mid := by
  cases k with
  | zero => exact h
  | succ k => exact h.2

private theorem compare_extension {Y Y' : ModuleCat.{u} A} (f : Y ⟶ Y') :
    ∀ (k : ℕ) {X X' : ModuleCat.{u} A} (S : Extension Y k X) (T : Extension Y' k X'),
      InjectiveMids k T → ∃ g : X ⟶ X', Diagram f k g S T
  | 0, _, _, S, T, hT => short_compare S T hT f
  | k + 1, _, _, S, T, hT => by
    obtain ⟨b, hb⟩ := compare_extension f k S.2.1 T.2.1 hT.1
    obtain ⟨g, hg⟩ := short_compare S.2.2 T.2.2 hT.2 b
    exact ⟨g, b, hb, hg⟩

/-- Two comparisons with the same left map differ on the right by a map through
the last middle module. The induction extends the preceding difference before descending. -/
private theorem compare_sub {Y Y' : ModuleCat.{u} A} (f : Y ⟶ Y') :
    ∀ (k : ℕ) {X X' : ModuleCat.{u} A} {S : Extension Y k X} {T : Extension Y' k X'},
      InjectiveMids k T → ∀ {g g' : X ⟶ X'}, Diagram f k g S T → Diagram f k g' S T →
      ∃ b : X ⟶ (lastShort k T).2.mid, g - g' = b ≫ (lastShort k T).2.p
  | 0, _, _, _, _, _, _, _, h, h' =>
    short_compare_sub h h' 0 (by rw [sub_self, zero_comp, comp_zero]) (by simp)
  | k + 1, _, _, S, T, hT, _, _, ⟨c, hc, hc₀⟩, ⟨c', hc', hc₀'⟩ => by
    obtain ⟨b, hb⟩ := compare_sub f k hT.1 hc hc'
    obtain ⟨r, hr⟩ := short_extend S.2.2 (last_injective k T.2.1 hT.1) b
    exact short_compare_sub (S := S.2.2) (T := T.2.2) hc₀ hc₀' (r ≫ (lastShort k T.2.1).2.p ≫ T.2.2.i)
      (by rw [← Category.assoc, hr, ← Category.assoc, ← hb])
      (by simp [short_zero])

private def pullbackMid {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) :
    Submodule A (T.mid × X) :=
  (T.p.hom.comp (LinearMap.fst A T.mid X) - g.hom.comp (LinearMap.snd A T.mid X)).ker

private theorem mem_pullbackMid {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K)
    (z : T.mid × X) : z ∈ pullbackMid T g ↔ T.p z.1 = g z.2 :=
  sub_eq_zero

private def pullbackLift {Y K X W : ModuleCat.{u} A} {T : Short Y K} {g : X ⟶ K}
    (b : W ⟶ T.mid) (c : W ⟶ X) (hc : b ≫ T.p = c ≫ g) :
    W ⟶ ModuleCat.of A (pullbackMid T g) :=
  ModuleCat.ofHom ((b.hom.prod c.hom).codRestrict _ fun x =>
    (mem_pullbackMid T g _).2 (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hc) x))

private def pullbackShort {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) : Short Y X where
  mid := ModuleCat.of A (pullbackMid T g)
  i := pullbackLift T.i 0 (by rw [short_zero, zero_comp])
  p := ModuleCat.ofHom ((LinearMap.snd A T.mid X).comp (pullbackMid T g).subtype)
  inj := by
    intro x y h
    exact T.inj (congrArg (fun z : pullbackMid T g => z.val.1) h)
  surj := by
    intro x
    obtain ⟨b, hb⟩ := T.surj (g x)
    exact ⟨⟨(b, x), (mem_pullbackMid T g _).2 hb⟩, rfl⟩
  exactness := by
    rintro ⟨⟨b, x⟩, hx⟩
    change x = 0 ↔ ∃ y : Y, _
    constructor
    · rintro rfl
      obtain ⟨y, hy⟩ := (T.exactness b).mp
        ((mem_pullbackMid T g _).1 hx |>.trans (map_zero g.hom))
      exact ⟨y, Subtype.ext (Prod.ext hy rfl)⟩
    · rintro ⟨y, hy⟩
      exact (congrArg (fun z : pullbackMid T g => z.val.2) hy).symm

private def pullbackFst {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) :
    (pullbackShort T g).mid ⟶ T.mid :=
  ModuleCat.ofHom ((LinearMap.fst A T.mid X).comp (pullbackMid T g).subtype)

private theorem pullback_short_diagram {Y K X : ModuleCat.{u} A} (T : Short Y K) (g : X ⟶ K) :
    ShortDiagram (𝟙 Y) g (pullbackShort T g) T := by
  refine ⟨pullbackFst T g, ?_, ?_⟩
  · rw [Category.id_comp]
    rfl
  · exact ModuleCat.hom_ext (LinearMap.ext fun x => (mem_pullbackMid T g _).1 x.property)

private theorem short_to_pullback {Y Y' K X : ModuleCat.{u} A} {S : Short Y X} {T : Short Y' K}
    {f : Y ⟶ Y'} {g : X ⟶ K} (h : ShortDiagram f g S T) :
    ShortDiagram f (𝟙 X) S (pullbackShort T g) := by
  obtain ⟨b, hb, hp⟩ := h
  refine ⟨pullbackLift b S.p hp, ?_, by simp only [Category.comp_id]; rfl⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  refine Prod.ext (DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp hb) x) ?_
  exact S.exactness.apply_apply_eq_zero x

private theorem pullback_short_sub {Y K X : ModuleCat.{u} A} (T : Short Y K) {g g' : X ⟶ K}
    (b : X ⟶ T.mid) (hb : g - g' = b ≫ T.p) :
    ShortDiagram (𝟙 Y) (𝟙 X) (pullbackShort T g) (pullbackShort T g') := by
  let S := pullbackShort T g
  obtain ⟨c, hc, hp⟩ := pullback_short_diagram T g
  apply short_to_pullback
  refine ⟨c - S.p ≫ b, ?_, ?_⟩
  · rw [Preadditive.comp_sub, hc, ← Category.assoc, short_zero, zero_comp, sub_zero]
  · rw [Preadditive.sub_comp, hp, Category.assoc, ← hb, ← Preadditive.comp_sub]
    simp

private def pullbackExtension {Y K X : ModuleCat.{u} A} :
    (k : ℕ) → Extension Y k K → (X ⟶ K) → Extension Y k X
  | 0, T, g => pullbackShort T g
  | _ + 1, T, g => ⟨T.1, T.2.1, pullbackShort T.2.2 g⟩

private theorem pullback_diagram {Y K X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (T : Extension Y k K) (g : X ⟶ K),
      Diagram (𝟙 Y) k g (pullbackExtension k T g) T
  | 0, T, g => pullback_short_diagram T g
  | k + 1, T, g => ⟨𝟙 _, diagram_id k T.2.1, pullback_short_diagram T.2.2 g⟩

private theorem to_pullback {Y Y' K X : ModuleCat.{u} A} (f : Y ⟶ Y') :
    ∀ (k : ℕ) {S : Extension Y k X} {T : Extension Y' k K} {g : X ⟶ K},
      Diagram f k g S T → Diagram f k (𝟙 X) S (pullbackExtension k T g)
  | 0, _, _, _, h => short_to_pullback h
  | _ + 1, _, _, _, ⟨b, hb, h⟩ => ⟨b, hb, short_to_pullback h⟩

private theorem pullback_sub {Y K X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (T : Extension Y k K) {g g' : X ⟶ K}
      (b : X ⟶ (lastShort k T).2.mid), g - g' = b ≫ (lastShort k T).2.p →
      Diagram (𝟙 Y) k (𝟙 X) (pullbackExtension k T g) (pullbackExtension k T g')
  | 0, T, _, _, b, hb => pullback_short_sub T b hb
  | k + 1, T, _, _, b, hb => ⟨𝟙 _, diagram_id k T.2.1, pullback_short_sub T.2.2 b hb⟩

private def compareRel {Y K X : ModuleCat.{u} A} (k : ℕ) (T : Extension Y k K)
    (g g' : X ⟶ K) : Prop :=
  ∃ b : X ⟶ (lastShort k T).2.mid, g - g' = b ≫ (lastShort k T).2.p

/-- The inverse on classes pulls back the last short exact sequence along the
chosen endpoint map. Earlier terms stay in their original order. -/
private noncomputable def extensionEquiv {Y K X : ModuleCat.{u} A} (k : ℕ)
    (T : Extension Y k K) (hT : InjectiveMids k T) :
    YonedaExt Y X k ≃ Quot (compareRel (X := X) k T) := by
  let g (S : Extension Y k X) := (compare_extension (𝟙 Y) k S T hT).choose
  have hg (S : Extension Y k X) : Diagram (𝟙 Y) k (g S) S T :=
    (compare_extension (𝟙 Y) k S T hT).choose_spec
  refine
    { toFun := Quot.lift (fun S => Quot.mk _ (g S)) ?_
      invFun := Quot.lift (fun f => Quot.mk _ (pullbackExtension k T f)) ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro S S' h
    have hh : Diagram (𝟙 Y) k (g S') S T := by
      simpa only [Category.id_comp] using diagram_comp (𝟙 Y) (𝟙 Y) k h (hg S')
    exact Quot.sound (compare_sub (𝟙 Y) k hT (hg S) hh)
  · intro f f' h
    obtain ⟨b, hb⟩ := h
    exact Quot.sound (pullback_sub k T b hb)
  · intro q
    refine Quot.inductionOn q fun S => ?_
    exact (Quot.sound (to_pullback (𝟙 Y) k (hg S))).symm
  · intro q
    refine Quot.inductionOn q fun f => ?_
    exact Quot.sound (compare_sub (𝟙 Y) k hT (hg _) (pullback_diagram k T f))

end Comparison

section Cohomology

variable (F : Type u) [Field F] {A : Type u} [Ring A] [Algebra F A]

private theorem value_zero {B : Type u} [Ring B] {W X Y : ModuleCat.{u} B}
    {f : W ⟶ X} {g : X ⟶ Y} (h : f ≫ g = 0) (x : W) :
    g (f x) = 0 :=
  DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

private theorem evaluate_detect {W X : ModuleCat.{u} A}
    (f : W ⟶ (coinduction F).obj X) (h : ∀ w : W, evaluate F X (f w) = 0) :
    f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  apply ModuleCat.CoextendScalars.ext
  apply LinearMap.ext
  intro a
  have h' := h ((show A from a) • w)
  let e := ModuleCat.CoextendScalars.equiv (algebraMap F A)
    ((ModuleCat.restrictScalars (algebraMap F A)).obj X)
  change e (f.hom ((show A from a) • w)) (1 : A) = 0 at h'
  rw [map_smul f.hom] at h'
  change e (f.hom w) ((1 : A) * (show A from a)) = 0 at h'
  change e (f.hom w) a = 0
  exact (congrArg (fun b : A => e (f.hom w) b) (one_mul (show A from a))).symm.trans h'

private noncomputable def ev (N : ModuleCat.{u} A) (k : ℕ) (x : J F N (k + 1)) :
    J F N k :=
  evaluate F (J F N k) x

private theorem ev_zero (N : ModuleCat.{u} A) (k : ℕ) :
    ev F N k 0 = 0 :=
  map_zero (evaluate F (J F N k)).hom

private theorem eval_d_zero (N : ModuleCat.{u} A) (x : N) :
    ev F N 0 (d F N 0 x) = x := by
  change (1 : A) • x = x
  simp

/-- Evaluating at the unit gives the contracting homotopy identity with its sign. -/
private theorem eval_d_succ (N : ModuleCat.{u} A) (k : ℕ) (x : J F N (k + 1)) :
    ev F N (k + 1) (d F N (k + 1) x) =
      d F N k (ev F N k x) + ((-1 : ℤ) ^ (k + 1)) • x := by
  let R := ModuleCat.restrictScalars (algebraMap F A)
  let m : R.obj (J F N (k + 1)) ⟶ R.obj (J F N (k + 1)) :=
    evaluate F (J F N k) ≫ R.map (d F N k) +
      ((-1 : ℤ) ^ (k + 1)) • 𝟙 (R.obj (J F N (k + 1)))
  change m ((1 : A) • x) = m x
  rw [one_smul]

private theorem d_sq (N : ModuleCat.{u} A) : ∀ k, d F N k ≫ d F N (k + 1) = 0
  | 0 => by
    apply evaluate_detect F (X := J F N 1)
    intro x
    change ev F N 1 (d F N 1 (d F N 0 x)) = 0
    rw [eval_d_succ, eval_d_zero]
    simp
  | k + 1 => by
    apply evaluate_detect F (X := J F N ((k + 1) + 1))
    intro x
    change ev F N (k + 2) (d F N (k + 2) (d F N (k + 1) x)) = 0
    rw [eval_d_succ, eval_d_succ]
    rw [map_add (d F N (k + 1)).hom, map_zsmul (d F N (k + 1)).hom,
      value_zero (d_sq N k), zero_add]
    have hsign : (-1 : ℤ) ^ (k + 1 + 1) = -((-1 : ℤ) ^ (k + 1)) := by
      rw [pow_succ, mul_neg_one]
    rw [hsign, neg_zsmul]
    exact add_neg_cancel _

private theorem d_exact (N : ModuleCat.{u} A) (k : ℕ) :
    Function.Exact (d F N k) (d F N (k + 1)) := by
  intro x
  constructor
  · intro hx
    let s := (-1 : ℤ) ^ (k + 1)
    have hs : s * s = 1 := by
      dsimp [s]
      rw [← mul_pow]
      simp
    have hz := eval_d_succ F N k x
    rw [hx, ev_zero] at hz
    have he : d F N k (ev F N k x) = -(s • x) :=
      eq_neg_of_add_eq_zero_left hz.symm
    refine ⟨(-s) • ev F N k x, ?_⟩
    rw [map_zsmul (d F N k).hom, he, zsmul_neg, neg_zsmul, neg_neg, ← mul_zsmul, hs, one_zsmul]
  · rintro ⟨y, rfl⟩
    exact value_zero (d_sq F N k) y

private theorem d_zero_inj (N : ModuleCat.{u} A) : Function.Injective (d F N 0) := by
  intro x y h
  have h' := congrArg (ev F N 0) h
  rw [eval_d_zero, eval_d_zero] at h'
  exact h'

/-- Restriction preserves injections and vector spaces over the field are injective. -/
private theorem coinduction_inj (X : ModuleCat.{u} A) :
    Injective ((coinduction F).obj X) := by
  let R := ModuleCat.restrictScalars (algebraMap F A)
  have : Injective (R.obj X) := by
    constructor
    intro L M g i hi
    obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective i.hom
      (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective i).1 hi))
    refine ⟨ModuleCat.ofHom (X := M) (Y := R.obj X) (g.hom.comp r), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    change g.hom (r (i.hom x)) = g.hom x
    exact congrArg g.hom (DFunLike.congr_fun hr x)
  exact Injective.injective_of_adjoint (ModuleCat.restrictCoextendScalarsAdj (algebraMap F A)) _

private noncomputable abbrev K (N : ModuleCat.{u} A) : ℕ → ModuleCat.{u} A
  | 0 => N
  | k + 1 => ModuleCat.of A ((d F N (k + 2)).hom.ker)

private noncomputable def incl (N : ModuleCat.{u} A) :
    (k : ℕ) → K F N k ⟶ J F N (k + 1)
  | 0 => d F N 0
  | k + 1 => ModuleCat.ofHom (X := K F N (k + 1)) (Y := J F N (k + 2))
      (d F N (k + 2)).hom.ker.subtype

private theorem incl_inj (N : ModuleCat.{u} A) :
    ∀ k, Function.Injective (incl F N k)
  | 0 => d_zero_inj F N
  | _ + 1 => Subtype.val_injective

private theorem incl_zero (N : ModuleCat.{u} A) :
    ∀ k, incl F N k ≫ d F N (k + 1) = 0
  | 0 => d_sq F N 0
  | _ + 1 => ModuleCat.hom_ext (LinearMap.ext fun x => x.property)

private noncomputable def onto (N : ModuleCat.{u} A) (k : ℕ) :
    J F N (k + 1) ⟶ K F N (k + 1) :=
  ModuleCat.ofHom (X := J F N (k + 1)) (Y := K F N (k + 1))
    ((d F N (k + 1)).hom.codRestrict _ fun x => value_zero (d_sq F N (k + 1)) x)

private theorem onto_incl (N : ModuleCat.{u} A) (k : ℕ) :
    onto F N k ≫ incl F N (k + 1) = d F N (k + 1) :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private noncomputable def towerShort (N : ModuleCat.{u} A) (k : ℕ) :
    Short (K F N k) (K F N (k + 1)) where
  mid := J F N (k + 1)
  i := incl F N k
  p := onto F N k
  inj := incl_inj F N k
  surj := by
    intro y
    obtain ⟨x, hx⟩ := (d_exact F N (k + 1) y.val).mp y.property
    exact ⟨x, Subtype.ext hx⟩
  exactness := by
    intro x
    constructor
    · intro hx
      have he : d F N (k + 1) x = 0 := congrArg Subtype.val hx
      cases k with
      | zero => exact (d_exact F N 0 x).mp he
      | succ k => exact ⟨⟨x, he⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact Subtype.ext (value_zero (incl_zero F N k) y)

private noncomputable def tower (N : ModuleCat.{u} A) :
    (k : ℕ) → Extension N k (K F N (k + 1))
  | 0 => towerShort F N 0
  | k + 1 => ⟨K F N (k + 1), tower N k, towerShort F N (k + 1)⟩

private theorem tower_inj (N : ModuleCat.{u} A) : ∀ k, InjectiveMids k (tower F N k)
  | 0 => coinduction_inj F N
  | k + 1 => ⟨tower_inj N k, coinduction_inj F (J F N (k + 1))⟩

private theorem tower_rel (N X : ModuleCat.{u} A) (k : ℕ) (g g' : X ⟶ K F N (k + 1)) :
    compareRel k (tower F N k) g g' ↔
      ∃ b : X ⟶ J F N (k + 1), g - g' = b ≫ onto F N k := by
  cases k <;> rfl

private noncomputable def inCycles (N X : ModuleCat.{u} A) (k : ℕ) :
    (X ⟶ K F N (k + 1)) ≃ Cocycles F X N (k + 1) where
  toFun g := ⟨g ≫ incl F N (k + 1), by
    change (g ≫ incl F N (k + 1)) ≫ d F N (k + 2) = 0
    rw [Category.assoc, incl_zero, comp_zero]⟩
  invFun f := ModuleCat.ofHom (X := X) (Y := K F N (k + 1)) (f.val.hom.codRestrict _ fun x =>
    value_zero (show f.val ≫ d F N (k + 2) = 0 from f.property) x)
  left_inv _ := ModuleCat.hom_ext (LinearMap.ext fun _ => Subtype.ext rfl)
  right_inv _ := Subtype.ext (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

private theorem inCycles_rel (N X : ModuleCat.{u} A) (k : ℕ) (g g' : X ⟶ K F N (k + 1)) :
    compareRel k (tower F N k) g g' ↔
      (Boundaries F X N k).quotientRel (inCycles F N X k g) (inCycles F N X k g') := by
  rw [tower_rel, Submodule.quotientRel_def]
  change (∃ b : X ⟶ J F N (k + 1), g - g' = b ≫ onto F N k) ↔
    ∃ b : X ⟶ J F N (k + 1),
      b ≫ d F N (k + 1) = (g ≫ incl F N (k + 1)) - (g' ≫ incl F N (k + 1))
  let : Mono (incl F N (k + 1)) := (ModuleCat.mono_iff_injective _).2 (incl_inj F N (k + 1))
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, Eq.symm ?_⟩
    rw [← Preadditive.sub_comp, hb, Category.assoc, onto_incl]
  · rintro ⟨b, hb⟩
    refine ⟨b, (cancel_mono (incl F N (k + 1))).mp ?_⟩
    rw [Preadditive.sub_comp, Category.assoc, onto_incl]
    exact hb.symm

private noncomputable def cohomologyEquiv (N X : ModuleCat.{u} A) (k : ℕ) :
    Quot (compareRel (X := X) k (tower F N k)) ≃ Hochschild F X N k :=
  Quot.congr (inCycles F N X k) (inCycles_rel F N X k)

end Cohomology

section LinearComparison

variable {A : Type u} [Ring A]

private theorem short_diagram_add {Y X Y' X' : ModuleCat.{u} A}
    {f f' : Y ⟶ Y'} {g g' : X ⟶ X'} {S : Short Y X} {T : Short Y' X'}
    (h : ShortDiagram f g S T) (h' : ShortDiagram f' g' S T) :
    ShortDiagram (f + f') (g + g') S T := by
  obtain ⟨b, h₁, h₂⟩ := h
  obtain ⟨b', h₁', h₂'⟩ := h'
  exact ⟨b + b', by rw [Preadditive.comp_add, Preadditive.add_comp, h₁, h₁'],
    by rw [Preadditive.add_comp, Preadditive.comp_add, h₂, h₂']⟩

private theorem diagram_add {Y X Y' X' : ModuleCat.{u} A} :
    ∀ (k : ℕ) {f f' : Y ⟶ Y'} {g g' : X ⟶ X'}
      {S : Extension Y k X} {T : Extension Y' k X'},
      Diagram f k g S T → Diagram f' k g' S T → Diagram (f + f') k (g + g') S T
  | 0, _, _, _, _, _, _, h, h' => short_diagram_add h h'
  | k + 1, _, _, _, _, _, _, ⟨b, h, h₀⟩, ⟨b', h', h₀'⟩ =>
    ⟨b + b', diagram_add k h h', short_diagram_add h₀ h₀'⟩

private def doubleShort {Y X : ModuleCat.{u} A} (S : Short Y X) : Short (double Y) (double X) where
  mid := double S.mid
  i := ModuleCat.ofHom (S.i.hom.prodMap S.i.hom)
  p := ModuleCat.ofHom (S.p.hom.prodMap S.p.hom)
  inj := by
    intro x y h
    exact Prod.ext (S.inj (congrArg Prod.fst h)) (S.inj (congrArg Prod.snd h))
  surj := by
    rintro ⟨x, y⟩
    obtain ⟨a, ha⟩ := S.surj x
    obtain ⟨b, hb⟩ := S.surj y
    exact ⟨(a, b), Prod.ext ha hb⟩
  exactness := by
    intro z
    constructor
    · intro h
      obtain ⟨a, ha⟩ := (S.exactness z.1).1 (congrArg Prod.fst h)
      obtain ⟨b, hb⟩ := (S.exactness z.2).1 (congrArg Prod.snd h)
      exact ⟨(a, b), Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact Prod.ext (S.exactness.apply_apply_eq_zero a) (S.exactness.apply_apply_eq_zero b)

private def doubleExtension {Y X : ModuleCat.{u} A} :
    (k : ℕ) → Extension Y k X → Extension (double Y) k (double X)
  | 0, S => doubleShort S
  | k + 1, S => ⟨double S.1, doubleExtension k S.2.1, doubleShort S.2.2⟩

private theorem double_first {Y X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (S : Extension Y k X),
      Diagram (first Y) k (first X) (doubleExtension k S) S
  | 0, S => ⟨first (show Short Y X from S).mid, rfl, rfl⟩
  | k + 1, S => ⟨first S.1, double_first k S.2.1, first S.2.2.mid, rfl, rfl⟩

private theorem double_second {Y X : ModuleCat.{u} A} :
    ∀ (k : ℕ) (S : Extension Y k X),
      Diagram (second Y) k (second X) (doubleExtension k S) S
  | 0, S => ⟨second (show Short Y X from S).mid, rfl, rfl⟩
  | k + 1, S => ⟨second S.1, double_second k S.2.1, second S.2.2.mid, rfl, rfl⟩

private def toDouble {X Y : ModuleCat.{u} A} (f g : X ⟶ Y) : X ⟶ double Y :=
  ModuleCat.ofHom (f.hom.prod g.hom)

private theorem toDouble_first {X Y : ModuleCat.{u} A} (f g : X ⟶ Y) :
    toDouble f g ≫ first Y = f :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem toDouble_second {X Y : ModuleCat.{u} A} (f g : X ⟶ Y) :
    toDouble f g ≫ second Y = g :=
  ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private theorem extensionEquiv_from_diagram {Y K X : ModuleCat.{u} A} (k : ℕ)
    (S : Extension Y k X) (T : Extension Y k K) (hT : InjectiveMids k T)
    (g : X ⟶ K) (h : Diagram (𝟙 Y) k g S T) :
    extensionEquiv k T hT (Quot.mk _ S) = Quot.mk _ g :=
  Quot.sound (compare_sub (𝟙 Y) k hT
    (compare_extension (𝟙 Y) k S T hT).choose_spec h)

variable (F : Type u) [Field F] [Algebra F A]

private theorem short_diagram_smul {Y X Y' X' : ModuleCat.{u} A} (c : F)
    {f : Y ⟶ Y'} {g : X ⟶ X'} {S : Short Y X} {T : Short Y' X'}
    (h : ShortDiagram f g S T) : ShortDiagram (c • f) (c • g) S T := by
  obtain ⟨b, h₁, h₂⟩ := h
  exact ⟨c • b, by rw [Linear.comp_smul, Linear.smul_comp, h₁],
    by rw [Linear.smul_comp, Linear.comp_smul, h₂]⟩

private theorem diagram_smul {Y X Y' X' : ModuleCat.{u} A} (c : F) :
    ∀ (k : ℕ) {f : Y ⟶ Y'} {g : X ⟶ X'} {S : Extension Y k X} {T : Extension Y' k X'},
      Diagram f k g S T → Diagram (c • f) k (c • g) S T
  | 0, _, _, _, _, h => short_diagram_smul F c h
  | k + 1, _, _, _, _, ⟨b, h, h₀⟩ =>
    ⟨c • b, diagram_smul c k h, short_diagram_smul F c h₀⟩

private noncomputable def comparison (N X : ModuleCat.{u} A) (k : ℕ) :
    YonedaExt N X k ≃ Hochschild F X N k :=
  (extensionEquiv k (tower F N k) (tower_inj F N k)).trans (cohomologyEquiv F N X k)

private noncomputable def endpointClass {N X : ModuleCat.{u} A} {k : ℕ}
    (g : X ⟶ K F N (k + 1)) : Hochschild F X N k :=
  Submodule.Quotient.mk (inCycles F N X k g)

private theorem endpoint_add {N X : ModuleCat.{u} A} {k : ℕ}
    (g g' : X ⟶ K F N (k + 1)) :
    endpointClass F (g + g') = endpointClass F g + endpointClass F g' := by
  change Submodule.Quotient.mk (inCycles F N X k (g + g')) =
    Submodule.Quotient.mk (inCycles F N X k g) + Submodule.Quotient.mk (inCycles F N X k g')
  rw [← Submodule.Quotient.mk_add]
  rfl

private theorem endpoint_smul {N X : ModuleCat.{u} A} {k : ℕ}
    (c : F) (g : X ⟶ K F N (k + 1)) :
    endpointClass F (c • g) = c • endpointClass F g := by
  change Submodule.Quotient.mk (inCycles F N X k (c • g)) =
    c • Submodule.Quotient.mk (inCycles F N X k g)
  rw [← Submodule.Quotient.mk_smul]
  rfl

private theorem class_from_diagram {N X : ModuleCat.{u} A} {k : ℕ} (S : Extension N k X)
    (g : X ⟶ K F N (k + 1)) (h : Diagram (𝟙 N) k g S (tower F N k)) :
    comparison F N X k (Quot.mk _ S) = endpointClass F g := by
  change cohomologyEquiv F N X k (extensionEquiv k (tower F N k) (tower_inj F N k)
    (Quot.mk _ S)) = _
  rw [extensionEquiv_from_diagram k S (tower F N k) (tower_inj F N k) g h]
  rfl

private theorem class_agrees {N Y X : ModuleCat.{u} A} {k : ℕ} {f : Y ⟶ N}
    {S : Extension Y k X} {g g' : X ⟶ K F N (k + 1)}
    (h : Diagram f k g S (tower F N k)) (h' : Diagram f k g' S (tower F N k)) :
    endpointClass F g = endpointClass F g' :=
  Quotient.sound ((inCycles_rel F N X k g g').1 (compare_sub f k (tower_inj F N k) h h'))

private theorem class_represented {N X : ModuleCat.{u} A} {k : ℕ} (x : YonedaExt N X k) :
    ∃ g : X ⟶ K F N (k + 1), comparison F N X k x = endpointClass F g := by
  refine Quot.inductionOn x fun S => ?_
  obtain ⟨g, h⟩ := compare_extension (𝟙 N) k S (tower F N k) (tower_inj F N k)
  exact ⟨g, class_from_diagram F S g h⟩

/-- The comparison identifies addition using projection and sum diagrams. -/
private theorem comparison_baer {N X : ModuleCat.{u} A} {k : ℕ} (x y z : YonedaExt N X k) :
    BaerSum x y z ↔ comparison F N X k z = comparison F N X k x + comparison F N X k y := by
  let T := tower F N k
  have hT := tower_inj F N k
  constructor
  · rintro ⟨V, S₁, S₂, S₃, rfl, rfl, rfl, h₁, h₂, h₃⟩
    obtain ⟨g₁, c₁⟩ := compare_extension (𝟙 N) k S₁ T hT
    obtain ⟨g₂, c₂⟩ := compare_extension (𝟙 N) k S₂ T hT
    obtain ⟨g₃, c₃⟩ := compare_extension (𝟙 N) k S₃ T hT
    have a₁ : Diagram (first N) k g₁ V T := by
      simpa only [Category.comp_id, Category.id_comp] using diagram_comp _ _ k h₁ c₁
    have a₂ : Diagram (second N) k g₂ V T := by
      simpa only [Category.comp_id, Category.id_comp] using diagram_comp _ _ k h₂ c₂
    have a₃ : Diagram (first N + second N) k g₃ V T := by
      simpa only [Category.comp_id, Category.id_comp] using diagram_comp _ _ k h₃ c₃
    rw [class_from_diagram F S₁ g₁ c₁, class_from_diagram F S₂ g₂ c₂,
      class_from_diagram F S₃ g₃ c₃, ← endpoint_add]
    exact class_agrees F a₃ (diagram_add k a₁ a₂)
  · intro h
    obtain ⟨g₁, h₁⟩ := class_represented F x
    obtain ⟨g₂, h₂⟩ := class_represented F y
    let V := pullbackExtension k (doubleExtension k T) (toDouble g₁ g₂)
    let U₁ := pullbackExtension k T g₁
    let U₂ := pullbackExtension k T g₂
    let U₃ := pullbackExtension k T (g₁ + g₂)
    have dV : Diagram (𝟙 (double N)) k (toDouble g₁ g₂) V (doubleExtension k T) :=
      pullback_diagram k (doubleExtension k T) _
    have a₁ : Diagram (first N) k g₁ V T := by
      simpa only [Category.id_comp, toDouble_first] using diagram_comp _ _ k dV (double_first k T)
    have a₂ : Diagram (second N) k g₂ V T := by
      simpa only [Category.id_comp, toDouble_second] using diagram_comp _ _ k dV (double_second k T)
    refine ⟨V, U₁, U₂, U₃, (comparison F N X k).injective ?_,
      (comparison F N X k).injective ?_, (comparison F N X k).injective ?_,
      to_pullback _ k a₁, to_pullback _ k a₂, to_pullback _ k (diagram_add k a₁ a₂)⟩
    · exact (class_from_diagram F U₁ g₁ (pullback_diagram k T g₁)).trans h₁.symm
    · exact (class_from_diagram F U₂ g₂ (pullback_diagram k T g₂)).trans h₂.symm
    · rw [class_from_diagram F U₃ (g₁ + g₂) (pullback_diagram k T _), endpoint_add, h, h₁, h₂]

private theorem comparison_scalar {N X : ModuleCat.{u} A} {k : ℕ} (c : F) (x y : YonedaExt N X k) :
    YonedaSMul F c x y ↔ comparison F N X k y = c • comparison F N X k x := by
  let T := tower F N k
  have hT := tower_inj F N k
  constructor
  · rintro ⟨S₁, S₂, rfl, rfl, h⟩
    obtain ⟨g₁, c₁⟩ := compare_extension (𝟙 N) k S₁ T hT
    obtain ⟨g₂, c₂⟩ := compare_extension (𝟙 N) k S₂ T hT
    have a : Diagram (c • 𝟙 N) k g₂ S₁ T := by
      simpa only [Category.comp_id, Category.id_comp] using diagram_comp _ _ k h c₂
    rw [class_from_diagram F S₁ g₁ c₁, class_from_diagram F S₂ g₂ c₂, ← endpoint_smul]
    exact class_agrees F a (diagram_smul F c k c₁)
  · intro h
    obtain ⟨g, hg⟩ := class_represented F x
    let U₁ := pullbackExtension k T g
    let U₂ := pullbackExtension k T (c • g)
    refine ⟨U₁, U₂, (comparison F N X k).injective ?_, (comparison F N X k).injective ?_,
      to_pullback _ k (diagram_smul F c k (pullback_diagram k T g))⟩
    · exact (class_from_diagram F U₁ g (pullback_diagram k T g)).trans hg.symm
    · rw [class_from_diagram F U₂ (c • g) (pullback_diagram k T _), endpoint_smul, h, hg]

end LinearComparison

end OMA.S_mo_486103

open OMA.S_mo_486103 in
theorem OMA.solution : type_of% @OMA.S_mo_486103.main := by
  intro F _ A _ _ M₁ M₂ n _
  exact ⟨comparison F M₂ M₁ (n - 1), comparison_baer F, comparison_scalar F⟩
