import OMAStatements.S_mo_199282
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Proof of MO 199282: Covariant transport for left fibrations (Lurie, HTT Lemma 2.1.1.4)

Attribution:
- Mathematical result: Jacob Lurie, *Higher Topos Theory*, Lemma 2.1.1.4;
  MathOverflow 199282 (https://mathoverflow.net/questions/199282).
- Lean statement: `statements/mo-199282.lean`.
- Simplicial pairing & pushout-product machinery: Mathlib's `AnodyneExtensions`
  (Joël Riou, Jack McKoen, Sean Moss).
- Complete Lean 4 proof: `@bdolan02` (Antigravity / Gemini).

Proof outline:
1. Define `leftAnodyneExtensions := leftHornInclusions.rlp.llp`. Since Moss's regular pairing
   `prodStdSimplex.pairingCore k n` for `Λ[m + 1, k.castSucc].unionProd ∂Δ[n]` (`k : Fin (m + 1)`)
   never uses the last face index (`ne_last`), every cell in its relative cell complex is a left
   horn inclusion; hence `leftAnodyneExtensions` is closed under pushout-products with
   monomorphisms and left-whiskering `K ◁ ·`.
2. Any fiber `fiber q t` of a left fibration `q : X ⟶ S` over `t : S _⦋0⦌` is left-fibrant
   (`IsLeftFibration (terminal.from (fiber q t))`).
3. Using `horn₂₀.isPushout` and `horn₂₁.isPushout` preserved by `tensorLeft K`, filling
   `K ◁ Λ[2, 0].ι` and `K ◁ Λ[2, 1].ι` yields symmetry and transitivity of `SSet.Homotopy`
   into any left-fibrant simplicial set.
4. Forward direction (`→`): take `p := η ▷ Δ[1] ≫ h`, `p₀ := η`, `p₁ := η ≫ f_bang`, using
   reflexivity and symmetry of homotopy in `fiber q s'`.
5. Reverse direction (`←`): fill `K ◁ Λ[2, 0].ι` against `q` over `snd K Δ[2] ≫ σ₁ ≫ f` with
   `d₂ = p` and `d₁ = p₀ ▷ Δ[1] ≫ h` to obtain a homotopy `p₁ ⟶ p₀ ≫ f_bang` in `fiber q s'`,
   postcompose `p₀ ⟶ η` with `f_bang`, and chain `η' ⟶ p₁ ⟶ p₀ ≫ f_bang ⟶ η ≫ f_bang`.
-/

namespace OMA.MO199282Proof

open CategoryTheory MorphismProperty Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Limits Opposite SSet
open OMA.S_mo_199282

universe u

/-! ## Part 1: Left anodyne extensions and pushout-products -/

def leftAnodyneExtensions : MorphismProperty SSet.{u} :=
  leftHornInclusions.rlp.llp
deriving IsMultiplicative, RespectsIso, IsStableUnderCobaseChange,
  IsStableUnderRetracts, IsStableUnderTransfiniteComposition,
  IsStableUnderCoproducts

lemma horn_ι_mem_leftHornInclusions {n : ℕ} {i : Fin (n + 1)}
    (hn : i < Fin.last n) : leftHornInclusions.{u} (horn.{u} n i).ι := by
  obtain _ | k := n
  · exact absurd hn (by simp)
  · exact ⟨i, hn⟩

lemma leftAnodyneExtensions.horn_ι {n : ℕ} {i : Fin (n + 1)}
    (hn : i < Fin.last n) : leftAnodyneExtensions.{u} (horn.{u} n i).ι :=
  le_llp_rlp _ _ (horn_ι_mem_leftHornInclusions hn)

lemma leftAnodyneExtensions_unionProd_ι {m : ℕ} (k : Fin (m + 1)) (n : ℕ) :
    leftAnodyneExtensions.{u} (Subcomplex.unionProd.{u} Λ[m + 1, k.castSucc] ∂Δ[n]).ι := by
  let h := prodStdSimplex.pairingCore.{u} k n
  let P := h.pairing
  refine transfiniteCompositionsOfShape_le leftAnodyneExtensions.{u} _ _
    ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj ↦ ?_⟩
  refine (?_ : (_ : MorphismProperty _) ≤ leftAnodyneExtensions.{u}) _
    (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
  simp only [pushouts_le_iff, coproducts_le_iff]
  rintro _ _ _ ⟨c⟩
  have hne : c.index ≠ Fin.last (c.dim + 1) := by
    suffices ∀ (x : P.II), (P.isUniquelyCodimOneFace x).index rfl ≠ Fin.last (x.val.dim + 1) from
      this c.s
    intro x
    obtain ⟨s, rfl⟩ := h.equivII.surjective x
    have hcast_eq : ∀ {y : (Δ[m + 1] ⊗ Δ[n]).S} (hy : y = (h.type₁ s).toS)
        (hd : y.dim = (h.equivII s).val.toS.dim + 1),
        (y.cast hd).simplex = h.simplex s := by
      rintro _ rfl _
      rfl
    have hidx : (P.isUniquelyCodimOneFace (h.equivII s)).index rfl = h.index s := by
      symm
      apply ((P.isUniquelyCodimOneFace (h.equivII s)).δ_eq_iff rfl (h.index s)).mp
      rw [hcast_eq (congr_arg (fun z ↦ z.toS) (h.type₁_pairing s)).symm]
      rfl
    intro heq
    have hv := congr_arg Fin.val (hidx.symm.trans heq)
    rw [Fin.val_last] at hv
    have hlt : s.index.val < s.d + 1 := s.index.isLt
    change s.index.val = s.d + 1 at hv
    omega
  exact leftAnodyneExtensions.horn_ι (Fin.lt_last_iff_ne_last.mpr hne)

lemma leftFibration_pullbackObjObjπ {X₁ Y₁ E B : SSet.{u}} {i : X₁ ⟶ Y₁} {p : E ⟶ B}
    [Mono i] (hp : IsLeftFibration p)
    (sq₁₃ : MonoidalClosed.internalHom.PullbackObjObj i p) :
    IsLeftFibration sq₁₃.π := by
  intro _ _ _ h
  obtain @⟨m, k, hk⟩ := h
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hk)
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i Λ[m + 1, k.castSucc].ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂]
  suffices leftAnodyneExtensions sq₁₂.ι from this _ hp
  intro E' B' p' hp'
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk sq₁₂.ι ≅ Arrow.mk sq₁₂.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let sq₁₃' :=
    Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[m + 1, k.castSucc].ι p'
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃']
  suffices (MorphismProperty.monomorphisms _).rlp sq₁₃'.π from this _ inferInstance
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact leftAnodyneExtensions_unionProd_ι k n _ hp'

lemma leftAnodyneExtensions_pushoutObjObjι {X₁ X₂ Y₁ Y₂ : SSet.{u}}
    {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂}
    (sq₁₂ : (curriedTensor _).PushoutObjObj i j) [Mono i]
    (hj : leftAnodyneExtensions j) :
    leftAnodyneExtensions sq₁₂.ι := by
  intro E B p hp
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ sq₁₃]
  exact hj _ (leftFibration_pullbackObjObjπ hp sq₁₃)

lemma leftAnodyneExtensions.whiskerLeft {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : leftAnodyneExtensions f) (Z : SSet.{u}) :
    leftAnodyneExtensions (Z ◁ f) :=
  leftAnodyneExtensions_pushoutObjObjι
    (.ofIsInitialLeft (curriedTensor _) (initial.to Z) f initialIsInitial) hf

/-! ## Part 2: Fibers of left fibrations are left-fibrant -/

lemma fiber_ι_comp_eq_const {X S : SSet.{u}} (q : X ⟶ S) (t : S _⦋0⦌) :
    (fiber q t).ι ≫ q = SSet.const t := by
  ext m x
  have hx : q.app m x.1 ∈ (Subcomplex.ofSimplex t).obj m := x.2
  rw [Subcomplex.mem_ofSimplex_obj_iff] at hx
  obtain ⟨g, hg⟩ := hx
  change q.app m x.1 = S.map (SimplexCategory.const m.unop ⦋0⦌ 0).op t
  rw [← hg]
  have hge : g = SimplexCategory.const m.unop ⦋0⦌ 0 := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [hge]

lemma lift_fiber_of_comp_eq_const {X S Y : SSet.{u}} (q : X ⟶ S) (t : S _⦋0⦌)
    (g : Y ⟶ X) (hg : g ≫ q = SSet.const t) :
    ∃ g' : Y ⟶ (fiber q t : SSet.{u}), g' ≫ (fiber q t).ι = g := by
  refine ⟨Subcomplex.lift g ?_, Subcomplex.lift_ι _ _⟩
  rintro m _ ⟨y, rfl⟩
  show q.app m (g.app m y) ∈ (Subcomplex.ofSimplex t).obj m
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨SimplexCategory.const m.unop ⦋0⦌ 0, ?_⟩
  exact (ConcreteCategory.congr_hom (congr_app hg m) y).symm

lemma fiber_isLeftFibration {X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q)
    (t : S _⦋0⦌) :
    IsLeftFibration (terminal.from (fiber q t : SSet.{u})) := by
  intro A B i hi
  constructor
  intro top bot sq
  have : HasLiftingProperty i q := hq i hi
  have hsq : CommSq (top ≫ (fiber q t).ι) i q (SSet.const t) := ⟨by
    rw [Category.assoc, fiber_ι_comp_eq_const]
    ext m x
    rfl⟩
  let l : B ⟶ X := hsq.lift
  have hlq : l ≫ q = SSet.const t := hsq.fac_right
  obtain ⟨l', hl'⟩ := lift_fiber_of_comp_eq_const q t l hlq
  refine ⟨⟨⟨l', ?_, Subsingleton.elim _ _⟩⟩⟩
  rw [← cancel_mono (fiber q t).ι, Category.assoc, hl']
  exact hsq.fac_left

/-! ## Part 3: Standard simplex identities and horn gluing on `K ⊗ Λ[2, i]` -/

noncomputable def isoTensorZero (K : SSet.{u}) : K ≅ K ⊗ Δ[0] where
  hom := lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0))
  inv := fst K Δ[0]
  hom_inv_id := by simp
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · ext

lemma isoTensorZero_hom_comp_δ1 (K : SSet.{u}) :
    (isoTensorZero K).hom ≫ (K ◁ stdSimplex.δ (1 : Fin 2)) = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [isoTensorZero, ι₀]
  · ext m x
    apply stdSimplex.objEquiv.injective
    ext j
    rfl

lemma isoTensorZero_hom_comp_δ0 (K : SSet.{u}) :
    (isoTensorZero K).hom ≫ (K ◁ stdSimplex.δ (0 : Fin 2)) = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [isoTensorZero, ι₁]
  · ext m x
    apply stdSimplex.objEquiv.injective
    ext j
    rfl

lemma stdSimplex_δ1_comp_δ0 :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  (stdSimplex.map_comp _ _).symm.trans
    ((congr_arg stdSimplex.map (by decide)).trans (stdSimplex.map_comp _ _))

lemma stdSimplex_δ0_comp_δ0 :
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  (stdSimplex.map_comp _ _).symm.trans
    ((congr_arg stdSimplex.map (by decide)).trans (stdSimplex.map_comp _ _))

lemma stdSimplex_δ1_comp_δ1 :
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  (stdSimplex.map_comp _ _).symm.trans
    ((congr_arg stdSimplex.map (by decide)).trans (stdSimplex.map_comp _ _))

lemma stdSimplex_δ2_comp_σ1 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1] :=
  (stdSimplex.map_comp _ _).symm.trans
    ((congr_arg stdSimplex.map (by decide)).trans (stdSimplex.map_id _))

lemma stdSimplex_δ1_comp_σ1 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 Δ[1] :=
  (stdSimplex.map_comp _ _).symm.trans
    ((congr_arg stdSimplex.map (by decide)).trans (stdSimplex.map_id _))

lemma stdSimplex_δ0_comp_σ1 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1) := by
  have h1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
      stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 1) :=
    (stdSimplex.map_comp _ _).symm.trans (congr_arg stdSimplex.map (by decide))
  rw [h1]
  ext m x
  apply stdSimplex.objEquiv.injective
  ext j
  rfl

lemma const_comp_eq_const {A B C : SSet.{u}} (x : B _⦋0⦌) (f : B ⟶ C) :
    SSet.const (X := A) x ≫ f = SSet.const (f.app (op ⦋0⦌) x) := by
  ext m a
  cases m with
  | op m =>
    exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const m ⦋0⦌ 0).op) x

/-- Fill `K ⊗ Λ[2, 0] ⟶ K ⊗ Δ[2]` against a left fibration `q : X ⟶ S`
given compatible `d₂` (`0 → 1`) and `d₁` (`0 → 2`) faces. -/
lemma fill_horn20 {K X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q)
    (g₀₁ g₀₂ : K ⊗ Δ[1] ⟶ X) (b : K ⊗ Δ[2] ⟶ S)
    (h0 : ι₀ ≫ g₀₁ = ι₀ ≫ g₀₂)
    (hb01 : g₀₁ ≫ q = (K ◁ stdSimplex.δ 2) ≫ b)
    (hb02 : g₀₂ ≫ q = (K ◁ stdSimplex.δ 1) ≫ b) :
    ∃ Φ : K ⊗ Δ[2] ⟶ X,
      (K ◁ stdSimplex.δ 2) ≫ Φ = g₀₁ ∧
      (K ◁ stdSimplex.δ 1) ≫ Φ = g₀₂ ∧
      Φ ≫ q = b := by
  have hpo := horn₂₀.isPushout.{u}.map (tensorLeft K)
  have hcompat : (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ g₀₁ = (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ g₀₂ := by
    rw [← cancel_epi (isoTensorZero K).hom, ← Category.assoc, ← Category.assoc,
      isoTensorZero_hom_comp_δ1]
    exact h0
  let φ : K ⊗ Λ[2, 0] ⟶ X := hpo.desc g₀₁ g₀₂ hcompat
  have hφ01 : (K ◁ horn₂₀.ι₀₁) ≫ φ = g₀₁ := hpo.inl_desc g₀₁ g₀₂ hcompat
  have hφ02 : (K ◁ horn₂₀.ι₀₂) ≫ φ = g₀₂ := hpo.inr_desc g₀₁ g₀₂ hcompat
  have hsq : CommSq φ (K ◁ Λ[2, 0].ι) q b := ⟨by
    apply hpo.hom_ext
    · change (K ◁ horn₂₀.ι₀₁) ≫ φ ≫ q = (K ◁ horn₂₀.ι₀₁) ≫ (K ◁ Λ[2, 0].ι) ≫ b
      rw [← Category.assoc, hφ01, hb01, ← whiskerLeft_comp_assoc, horn.ι_ι]
    · change (K ◁ horn₂₀.ι₀₂) ≫ φ ≫ q = (K ◁ horn₂₀.ι₀₂) ≫ (K ◁ Λ[2, 0].ι) ≫ b
      rw [← Category.assoc, hφ02, hb02, ← whiskerLeft_comp_assoc, horn.ι_ι]⟩
  have : HasLiftingProperty (K ◁ Λ[2, 0].ι) q :=
    (leftAnodyneExtensions.whiskerLeft (leftAnodyneExtensions.horn_ι (by decide)) K) q hq
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · rw [← horn.ι_ι (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by simp),
      whiskerLeft_comp, Category.assoc, hsq.fac_left, hφ01]
  · rw [← horn.ι_ι (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by simp),
      whiskerLeft_comp, Category.assoc, hsq.fac_left, hφ02]

/-- Fill `K ⊗ Λ[2, 1] ⟶ K ⊗ Δ[2]` against a left fibration `q : X ⟶ S`
given compatible `d₂` (`0 → 1`) and `d₀` (`1 → 2`) faces. -/
lemma fill_horn21 {K X S : SSet.{u}} (q : X ⟶ S) (hq : IsLeftFibration q)
    (g₀₁ g₁₂ : K ⊗ Δ[1] ⟶ X) (b : K ⊗ Δ[2] ⟶ S)
    (h1 : ι₁ ≫ g₀₁ = ι₀ ≫ g₁₂)
    (hb01 : g₀₁ ≫ q = (K ◁ stdSimplex.δ 2) ≫ b)
    (hb12 : g₁₂ ≫ q = (K ◁ stdSimplex.δ 0) ≫ b) :
    ∃ Φ : K ⊗ Δ[2] ⟶ X,
      (K ◁ stdSimplex.δ 2) ≫ Φ = g₀₁ ∧
      (K ◁ stdSimplex.δ 0) ≫ Φ = g₁₂ ∧
      Φ ≫ q = b := by
  have hpo := horn₂₁.isPushout.{u}.map (tensorLeft K)
  have hcompat : (K ◁ stdSimplex.δ (0 : Fin 2)) ≫ g₀₁ = (K ◁ stdSimplex.δ (1 : Fin 2)) ≫ g₁₂ := by
    rw [← cancel_epi (isoTensorZero K).hom, ← Category.assoc, ← Category.assoc,
      isoTensorZero_hom_comp_δ0, isoTensorZero_hom_comp_δ1]
    exact h1
  let φ : K ⊗ Λ[2, 1] ⟶ X := hpo.desc g₀₁ g₁₂ hcompat
  have hφ01 : (K ◁ horn₂₁.ι₀₁) ≫ φ = g₀₁ := hpo.inl_desc g₀₁ g₁₂ hcompat
  have hφ12 : (K ◁ horn₂₁.ι₁₂) ≫ φ = g₁₂ := hpo.inr_desc g₀₁ g₁₂ hcompat
  have hsq : CommSq φ (K ◁ Λ[2, 1].ι) q b := ⟨by
    apply hpo.hom_ext
    · change (K ◁ horn₂₁.ι₀₁) ≫ φ ≫ q = (K ◁ horn₂₁.ι₀₁) ≫ (K ◁ Λ[2, 1].ι) ≫ b
      rw [← Category.assoc, hφ01, hb01, ← whiskerLeft_comp_assoc, horn.ι_ι]
    · change (K ◁ horn₂₁.ι₁₂) ≫ φ ≫ q = (K ◁ horn₂₁.ι₁₂) ≫ (K ◁ Λ[2, 1].ι) ≫ b
      rw [← Category.assoc, hφ12, hb12, ← whiskerLeft_comp_assoc, horn.ι_ι]⟩
  have : HasLiftingProperty (K ◁ Λ[2, 1].ι) q :=
    (leftAnodyneExtensions.whiskerLeft (leftAnodyneExtensions.horn_ι (by decide)) K) q hq
  refine ⟨hsq.lift, ?_, ?_, hsq.fac_right⟩
  · rw [← horn.ι_ι (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by simp),
      whiskerLeft_comp, Category.assoc, hsq.fac_left, hφ01]
  · rw [← horn.ι_ι (i := (1 : Fin 3)) (j := (0 : Fin 3)) (by simp),
      whiskerLeft_comp, Category.assoc, hsq.fac_left, hφ12]

/-! ## Part 4: Helper constructor, symmetry, transitivity, and postcomposition of `SSet.Homotopy` -/

noncomputable def mkHomotopy {K Y : SSet.{u}} {a b : K ⟶ Y}
    (h : K ⊗ Δ[1] ⟶ Y) (h0 : ι₀ ≫ h = a) (h1 : ι₁ ≫ h = b) :
    SSet.Homotopy a b where
  h := h
  h₀ := h0
  h₁ := h1
  rel := by
    ext m ⟨x, _⟩
    exact x.2.elim

lemma homotopy_refl {K Y : SSet.{u}} (a : K ⟶ Y) :
    Nonempty (SSet.Homotopy a a) :=
  ⟨mkHomotopy (fst K Δ[1] ≫ a) (by simp) (by simp)⟩

noncomputable def homotopy_postcomp {K Y Z : SSet.{u}} {a b : K ⟶ Y}
    (H : SSet.Homotopy a b) (g : Y ⟶ Z) :
    SSet.Homotopy (a ≫ g) (b ≫ g) :=
  mkHomotopy (H.h ≫ g) (by rw [← Category.assoc, H.h₀]) (by rw [← Category.assoc, H.h₁])

lemma homotopy_symm {K Y : SSet.{u}} (hY : IsLeftFibration (terminal.from Y))
    {a b : K ⟶ Y} (H : SSet.Homotopy a b) :
    Nonempty (SSet.Homotopy b a) := by
  obtain ⟨Φ, hΦ01, hΦ02, _⟩ := fill_horn20 (terminal.from Y) hY
    H.h (fst K Δ[1] ≫ a) (terminal.from (K ⊗ Δ[2]))
    (by simp) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine ⟨mkHomotopy ((K ◁ stdSimplex.δ 0) ≫ Φ) ?_ ?_⟩
  · rw [← isoTensorZero_hom_comp_δ1, Category.assoc, ← whiskerLeft_comp_assoc,
      stdSimplex_δ1_comp_δ0, whiskerLeft_comp_assoc, ← Category.assoc,
      isoTensorZero_hom_comp_δ0, hΦ01, H.h₁]
  · rw [← isoTensorZero_hom_comp_δ0, Category.assoc, ← whiskerLeft_comp_assoc,
      stdSimplex_δ0_comp_δ0, whiskerLeft_comp_assoc, ← Category.assoc,
      isoTensorZero_hom_comp_δ0, hΦ02]
    simp

lemma homotopy_trans {K Y : SSet.{u}} (hY : IsLeftFibration (terminal.from Y))
    {a b c : K ⟶ Y} (H₁ : SSet.Homotopy a b) (H₂ : SSet.Homotopy b c) :
    Nonempty (SSet.Homotopy a c) := by
  obtain ⟨Φ, hΦ01, hΦ12, _⟩ := fill_horn21 (terminal.from Y) hY
    H₁.h H₂.h (terminal.from (K ⊗ Δ[2]))
    (by rw [H₁.h₁, H₂.h₀]) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine ⟨mkHomotopy ((K ◁ stdSimplex.δ 1) ≫ Φ) ?_ ?_⟩
  · rw [← isoTensorZero_hom_comp_δ1, Category.assoc, ← whiskerLeft_comp_assoc,
      stdSimplex_δ1_comp_δ1, whiskerLeft_comp_assoc, ← Category.assoc,
      isoTensorZero_hom_comp_δ1, hΦ01, H₁.h₀]
  · rw [← isoTensorZero_hom_comp_δ0, Category.assoc, ← whiskerLeft_comp_assoc,
      ← stdSimplex_δ0_comp_δ0, whiskerLeft_comp_assoc, ← Category.assoc,
      isoTensorZero_hom_comp_δ0, hΦ12, H₂.h₁]

end OMA.MO199282Proof

open CategoryTheory MorphismProperty Simplicial MonoidalCategory CartesianMonoidalCategory
  Limits SSet OMA.S_mo_199282 OMA.MO199282Proof in
theorem OMA.solution : type_of% @OMA.S_mo_199282.main := by
  intro X S K q hq f s s' hs hs' h f_bang hh₀ hhq hf_bang η η'
  have hfs' : IsLeftFibration (terminal.from (fiber q s' : SSet.{_})) :=
    fiber_isLeftFibration q hq s'
  constructor
  · rintro ⟨H⟩
    obtain ⟨Hinv⟩ := homotopy_symm hfs' H
    refine ⟨(η ▷ Δ[1]) ≫ h, η, η ≫ f_bang, ?_, ?_, ?_, homotopy_refl η, ⟨Hinv⟩⟩
    · rw [← Category.assoc, ι₀_comp, Category.assoc, hh₀]
    · rw [Category.assoc, hf_bang, ← ι₁_comp_assoc]
    · rw [Category.assoc, hhq, whiskerRight_snd_assoc]
  · rintro ⟨p, p₀, p₁, hp₀, hp₁, hpq, ⟨H₀⟩, ⟨H₁⟩⟩
    let σ₁ : Δ[2] ⟶ Δ[1] := stdSimplex.map (SimplexCategory.σ (1 : Fin 2))
    let b : K ⊗ Δ[2] ⟶ S := snd K Δ[2] ≫ σ₁ ≫ f
    have hb01 : p ≫ q = (K ◁ stdSimplex.δ 2) ≫ b := by
      rw [hpq]
      dsimp [b, σ₁]
      rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 2), stdSimplex_δ2_comp_σ1,
        Category.id_comp]
    have hb02 : ((p₀ ▷ Δ[1]) ≫ h) ≫ q = (K ◁ stdSimplex.δ 1) ≫ b := by
      rw [Category.assoc, hhq, whiskerRight_snd_assoc]
      dsimp [b, σ₁]
      rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 1), stdSimplex_δ1_comp_σ1,
        Category.id_comp]
    have h0 : ι₀ ≫ p = ι₀ ≫ ((p₀ ▷ Δ[1]) ≫ h) := by
      rw [← hp₀, ← Category.assoc, ι₀_comp, Category.assoc, hh₀]
    obtain ⟨Φ, hΦ01, hΦ02, hΦq⟩ := fill_horn20 q hq p ((p₀ ▷ Δ[1]) ≫ h) b h0 hb01 hb02
    have hd0q : ((K ◁ stdSimplex.δ 0) ≫ Φ) ≫ q = SSet.const s' := by
      rw [Category.assoc, hΦq]
      dsimp [b, σ₁]
      rw [whiskerLeft_snd_assoc, ← Category.assoc (stdSimplex.δ 0), stdSimplex_δ0_comp_σ1,
        const_comp_eq_const, hs']
      ext m x
      rfl
    obtain ⟨g, hg⟩ := lift_fiber_of_comp_eq_const q s' ((K ◁ stdSimplex.δ 0) ≫ Φ) hd0q
    have Hmid : SSet.Homotopy p₁ (p₀ ≫ f_bang) := by
      refine mkHomotopy g ?_ ?_
      · rw [← cancel_mono (fiber q s').ι, Category.assoc, hg,
          ← isoTensorZero_hom_comp_δ1, Category.assoc, ← whiskerLeft_comp_assoc,
          stdSimplex_δ1_comp_δ0, whiskerLeft_comp_assoc, ← Category.assoc,
          isoTensorZero_hom_comp_δ0, hΦ01, hp₁]
      · rw [← cancel_mono (fiber q s').ι, Category.assoc, hg,
          ← isoTensorZero_hom_comp_δ0, Category.assoc, ← whiskerLeft_comp_assoc,
          stdSimplex_δ0_comp_δ0, whiskerLeft_comp_assoc, ← Category.assoc,
          isoTensorZero_hom_comp_δ0, hΦ02, Category.assoc, hf_bang, ι₁_comp_assoc]
    have Hpost : SSet.Homotopy (p₀ ≫ f_bang) (η ≫ f_bang) := homotopy_postcomp H₀ f_bang
    obtain ⟨H₁inv⟩ := homotopy_symm hfs' H₁
    obtain ⟨H₁₂⟩ := homotopy_trans hfs' H₁inv Hmid
    exact homotopy_trans hfs' H₁₂ Hpost
