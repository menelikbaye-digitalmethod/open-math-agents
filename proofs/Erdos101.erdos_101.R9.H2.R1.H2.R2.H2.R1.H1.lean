import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1
import Mathlib

/-! Construct an affine chart preserving the full pencils at five projective anchors. -/

-- Credit: @Rexarrior
-- The frame lemma adapts the basis and dual-basis argument of @bennybuoy in PR 83024.
namespace FiveAnchorChart
open scoped Classical
abbrev Vec := Fin 3 → ℝ
abbrev Pt := ℝ × ℝ

lemma frame : ∀ S : Finset (Fin 3 → ℝ), S.card = 5 →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (S.filter fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0).card ≤ 4) →
    ∃ T D : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ),
      (∀ w v, (D w) 0 * (T v) 0 + (D w) 1 * (T v) 1 + (D w) 2 * (T v) 2 =
        w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ∧
      ∀ i : Fin 3, Pi.single i (1 : ℝ) ∈ S.image T := by
  classical
  intro S hcard hbound
  let E := Pi.basisFun ℝ (Fin 3)
  have pairing (B : Module.Basis (Fin 3) ℝ (Fin 3 → ℝ))
      (f : Module.Dual ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
      (B.dualBasis.equivFun f) 0 * (B.equivFun v) 0 +
      (B.dualBasis.equivFun f) 1 * (B.equivFun v) 1 +
      (B.dualBasis.equivFun f) 2 * (B.equivFun v) 2 = f v := by
    have h := congrArg f (B.sum_equivFun v)
    simpa only [map_add, map_sum, map_smul, smul_eq_mul, Fin.sum_univ_three, B.dualBasis_equivFun, mul_comm] using h
  have standard (f : Module.Dual ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :=
    pairing E f v
  simp only [E, Pi.basisFun_equivFun, LinearEquiv.refl_apply] at standard
  have hs : ⊤ ≤ Submodule.span ℝ (S : Set (Fin 3 → ℝ)) := by
    by_contra h
    obtain ⟨f, hf, hk⟩ := (Submodule.span ℝ (S : Set (Fin 3 → ℝ))).exists_le_ker_of_lt_top
      (lt_of_le_not_ge le_top h)
    let w := E.dualBasis.equivFun f
    have hw : w ≠ 0 := E.dualBasis.equivFun.map_ne_zero_iff.mpr hf
    have bound := hbound w hw
    have heq : (S.filter fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) = S := by
      apply Finset.filter_true_of_mem
      intro v hv
      exact (standard f v).trans (hk (Submodule.subset_span hv))
    rw [heq, hcard] at bound
    omega
  let A := Module.Basis.ofSpan hs
  let e := A.indexEquiv E
  let B := A.reindex e
  refine ⟨B.equivFun, E.dualBasis.equivFun.symm.trans B.dualBasis.equivFun, ?_, ?_⟩
  · intro w v
    let f := E.dualBasis.equivFun.symm w
    exact (pairing B f v).trans (by simpa only [f, E, LinearEquiv.apply_symm_apply] using (standard f v).symm)
  · intro i
    refine Finset.mem_image.mpr ⟨B i, ?_, ?_⟩
    · exact Module.Basis.ofSpan_subset hs ⟨e.symm i, (A.reindex_apply e i).symm⟩
    · ext j
      simp [Pi.single_apply, eq_comm]

def dot (w v : Vec) : ℝ := w 0 * v 0 + w 1 * v 1 + w 2 * v 2

def join (u v : Vec) : Vec :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma join_ne {u v : Vec} (hv : v ≠ 0) (hi : ∀ t : ℝ, u ≠ t • v) : join u v ≠ 0 := by
  intro h
  rcases OMA.R_Erdos101_erdos_101_R9_H2_R1.cross_ne_zero_of_indep hv hi with h0 | h1 | h2
  · exact h0 (by simpa [join] using congrFun h 0)
  · exact h1 (by simpa [join] using congrFun h 1)
  · exact h2 (by simpa [join] using congrFun h 2)

lemma join_left (u v : Vec) : dot (join u v) u = 0 := by simp [dot, join]; ring

lemma join_right (u v : Vec) : dot (join u v) v = 0 := by simp [dot, join]; ring

lemma join_transfer {a v l z : Vec} (hv : v ≠ 0) (hi : ∀ t : ℝ, a ≠ t • v)
    (hl : l ≠ 0) (ha : dot l a = 0) (hv' : dot l v = 0) (hz : dot l z = 0) :
    dot (join a v) z = 0 := by
  obtain ⟨t, ht⟩ := OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
    hv hi hl (join_left a v) (join_right a v) ha hv'
  rw [ht]
  change (t * l 0) * z 0 + (t * l 1) * z 1 + (t * l 2) * z 2 = 0
  change l 0 * z 0 + l 1 * z 1 + l 2 * z 2 = 0 at hz
  linear_combination t * hz

noncomputable def proj (v : Vec) : Pt := (v 0 / v 2, v 1 / v 2)

def det (a : Vec) (p q : Pt) : ℝ :=
  a 0 * (p.2-q.2) + a 1 * (q.1-p.1) + a 2 * (p.1*q.2-p.2*q.1)

lemma det_proj (a v z : Vec) (hv : v 2 ≠ 0) (hz : z 2 ≠ 0) :
    det a (proj v) (proj z) = dot (join a v) z / (v 2 * z 2) := by
  simp [det, proj, dot, join]
  field_simp [hv, hz]
  ring

lemma proj_smul {u v : Vec} (hu : u 2 ≠ 0) (hv : v 2 ≠ 0) (h : proj u = proj v) :
    u = (u 2 / v 2) • v := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change u 0 / u 2 = v 0 / v 2 at hx
  change u 1 / u 2 = v 1 / v 2 at hy
  ext i
  fin_cases i
  · change u 0 = u 2 / v 2 * v 0
    field_simp at hx ⊢
    linarith
  · change u 1 = u 2 / v 2 * v 1
    field_simp at hy ⊢
    linarith
  · change u 2 = u 2 / v 2 * v 2
    exact (div_mul_cancel₀ _ hv).symm

lemma single_dot (i : Fin 3) (v : Vec) : dot (Pi.single i 1) v = v i := by
  fin_cases i <;> simp [dot]

lemma dot_single (w : Vec) (i : Fin 3) : dot w (Pi.single i 1) = w i := by
  fin_cases i <;> simp [dot]

end FiveAnchorChart

open FiveAnchorChart in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro V S
  dsimp only
  intro hn hi hc hs h5
  obtain ⟨T, D, pairing, axes⟩ := frame S h5 fun w hw =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hs)).trans (hc w hw)
  change ∀ w v, dot (D w) (T v) = dot w v at pairing
  have pull (w v : Vec) : dot w (T v) = dot (D.symm w) v := by
    simpa using pairing (D.symm w) v
  have sep {u v : Vec} (hu : u ∈ V) (hv : v ∈ V) (hne : u ≠ v) (t : ℝ) : T u ≠ t • T v := by
    intro eq
    exact hi u hu v hv hne t (T.injective (by simpa using eq))
  let cut (w : Vec) := V.filter fun v => dot w v = 0
  have cap (w : Vec) (hw : w ≠ 0) : (cut w).card ≤ 4 := hc w hw
  let e (i : Fin 3) : Vec := Pi.single i 1
  have e_ne (i : Fin 3) : e i ≠ 0 := by
    intro h
    have : (1 : ℝ) = 0 := by simpa [e] using congrFun h i
    exact one_ne_zero this
  let a₀ (i : Fin 3) := T.symm (e i)
  have a₀S (i : Fin 3) : a₀ i ∈ S := by
    obtain ⟨a, ha, eq⟩ := Finset.mem_image.mp (axes i)
    simpa [a₀, e, ← eq] using ha
  have einj : Function.Injective a₀ := by
    intro i j h
    have h' : e i = e j := T.symm.injective h
    by_contra ne
    have : (1 : ℝ) = 0 := by simpa [e, ne] using congrFun h' i
    exact one_ne_zero this
  let basisSet := Finset.univ.image a₀
  have basisSize : basisSet.card = 3 := by simp [basisSet, Finset.card_image_of_injective _ einj]
  have basisSub : basisSet ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact a₀S i
  let sides (i : Fin 3) := cut (D.symm (e i))
  let sideUnion := Finset.univ.biUnion sides
  have side_iff (v : Vec) (i : Fin 3) : v ∈ sides i ↔ v ∈ V ∧ T v i = 0 := by
    change v ∈ V.filter _ ↔ _
    rw [Finset.mem_filter, ← pull, single_dot]
  have sideSize : sideUnion.card ≤ 12 := by
    have h := Finset.card_biUnion_le_card_mul Finset.univ sides 4
      (fun i _ => cap _ (D.symm.map_ne_zero_iff.mpr (e_ne i)))
    simpa [sideUnion] using h
  have basisSide : basisSet ⊆ sideUnion := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    let j : Fin 3 := if i = 0 then 1 else 0
    have ne : j ≠ i := by fin_cases i <;> decide
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, (side_iff _ _).mpr
      ⟨hs (a₀S i), by simp [a₀, e, ne]⟩⟩
  let Z := sideUnion ∪ (S \ basisSet)
  have zSize : Z.card ≤ 14 := by
    have h1 := Finset.card_union_le sideUnion (S \ basisSet)
    have h2 := Finset.card_sdiff_add_card_eq_card basisSub
    change _ ≤ 14
    dsimp only [Z]
    omega
  have zSub : Z ⊆ V := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact ((side_iff z i).mp hi).1
    · exact hs (Finset.mem_sdiff.mp h).1
  have sZ : S ⊆ Z := by
    intro a ha
    by_cases hb : a ∈ basisSet
    · exact Finset.mem_union_left _ (basisSide hb)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hb⟩)
  let R := V \ Z
  have finiteCoord {v : Vec} (hv : v ∈ R) (i : Fin 3) : T v i ≠ 0 := by
    intro h
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, (side_iff _ _).mpr ⟨(Finset.mem_sdiff.mp hv).1, h⟩⟩))
  let f (v : Vec) := proj (T v)
  let P := R.image f
  have inj : Set.InjOn f (R : Set Vec) := by
    intro u hu v hv he
    by_contra ne
    exact sep (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1 ne _
      (proj_smul (finiteCoord hu 2) (finiteCoord hv 2) he)
  have pSize : P.card = R.card := Finset.card_image_of_injOn inj
  let block (a z : Vec) := if a = z then ∅ else cut (join a z)
  let K (a : Vec) := Z.biUnion (block a)
  let E := Z ∪ S.biUnion K
  have zE : Z ⊆ E := Finset.subset_union_left
  have kSize {a : Vec} (ha : a ∈ S) : (K a).card ≤ 14 * 4 := by
    apply (Finset.card_biUnion_le_card_mul Z (block a) 4 _).trans (Nat.mul_le_mul_right _ zSize)
    intro z hz
    by_cases h : a = z
    · simp [block,h]
    · simpa [block,h] using cap (join a z) (join_ne (hn z (zSub hz)) (hi a (hs ha) z (zSub hz) h))
  have eSize : E.card ≤ 294 := by
    have k := Finset.card_biUnion_le_card_mul S K (14*4) (fun _ ha => kSize ha)
    have u := Finset.card_union_le Z (S.biUnion K)
    change (Z ∪ S.biUnion K).card ≤ 294
    omega
  have er : V \ E ⊆ R := Finset.sdiff_subset_sdiff (by rfl) zE
  have good {v a l : Vec} (hv : v ∈ V \ E) (ha : a ∈ S) (hl : l ≠ 0)
      (hla : dot l a = 0) (hlv : dot l v = 0) {z : Vec} (hz : z ∈ cut l) (hne : z ≠ a) : z ∈ R := by
    obtain ⟨hzV, hlz⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_sdiff.mpr ⟨hzV, ?_⟩
    intro hzZ
    have hj := join_transfer (hn z hzV) (hi a (hs ha) z hzV hne.symm) hl hla hlz hlv
    have hb : v ∈ block a z := by
      simpa [block,hne.symm,cut] using And.intro (Finset.mem_sdiff.mp hv).1 hj
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a,ha,Finset.mem_biUnion.mpr ⟨z,hzZ,hb⟩⟩))
  let fiber (a : Vec) (p : Pt) := P.filter fun q => det a p q = 0
  let normal (a v : Vec) := D.symm (join (T a) (T v))
  have n_ne {a v : Vec} (ha : a ∈ S) (hv : v ∈ R) : normal a v ≠ 0 := by
    have ne : a ≠ v := fun eq => (Finset.mem_sdiff.mp hv).2 (eq ▸ sZ ha)
    exact D.symm.map_ne_zero_iff.mpr (join_ne (T.map_ne_zero_iff.mpr (hn v (Finset.mem_sdiff.mp hv).1))
      (sep (hs ha) (Finset.mem_sdiff.mp hv).1 ne))
  have n_a (a v : Vec) : dot (normal a v) a = 0 := (pull _ _).symm.trans (join_left _ _)
  have n_v (a v : Vec) : dot (normal a v) v = 0 := (pull _ _).symm.trans (join_right _ _)
  have fiberTest (a : Vec) {v z : Vec} (hv : v ∈ R) (hz : z ∈ R) :
      det (T a) (f v) (f z) = 0 ↔ dot (normal a v) z = 0 := by
    rw [show det (T a) (f v) (f z) = _ from det_proj _ _ _ (finiteCoord hv 2) (finiteCoord hz 2),
      div_eq_zero_iff, or_iff_left (mul_ne_zero (finiteCoord hv 2) (finiteCoord hz 2)), pull]
  have fiberSet (a : Vec) {v : Vec} (hv : v ∈ R) : fiber (T a) (f v) =
      ((R.filter fun z => dot (normal a v) z = 0).image f) := by
    ext q
    constructor
    · intro h
      obtain ⟨hqP, hd⟩ := Finset.mem_filter.mp h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hqP
      exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, (fiberTest a hv hz).mp hd⟩, rfl⟩
    · intro h
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hzR, hd⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hzR, (fiberTest a hv hzR).mpr hd⟩
  have fiberUpper {a v : Vec} (ha : a ∈ S) (hv : v ∈ R) : (fiber (T a) (f v)).card ≤ 3 := by
    have a_on : a ∈ cut (normal a v) := Finset.mem_filter.mpr ⟨hs ha,n_a a v⟩
    have size := Finset.card_erase_add_one a_on
    have bound := cap _ (n_ne ha hv)
    have sub : R.filter (fun z => dot (normal a v) z = 0) ⊆ (cut (normal a v)).erase a := by
      intro z hz
      obtain ⟨hzR, eq⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hzR).2 (h ▸ sZ ha), ?_⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hzR).1,eq⟩
    rw [fiberSet a hv]
    exact Finset.card_image_le.trans ((Finset.card_le_card sub).trans (by omega))
  have fourFiber {v a l : Vec} (hv : v ∈ V \ E) (ha : a ∈ S) (hl : l ≠ 0)
      (h4 : (cut l).card = 4) (hla : dot l a = 0) (hlv : dot l v = 0) :
      (fiber (T a) (f v)).card = 3 := by
    have h1 := fiberUpper ha (er hv)
    have a_on : a ∈ cut l := Finset.mem_filter.mpr ⟨hs ha,hla⟩
    have size := Finset.card_erase_add_one a_on
    have ne : a ≠ v := fun eq => (Finset.mem_sdiff.mp (er hv)).2 (eq ▸ sZ ha)
    have hj := OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
      (hn v (Finset.mem_sdiff.mp hv).1) (hi a (hs ha) v (Finset.mem_sdiff.mp hv).1 ne)
      hl (n_a a v) (n_v a v) hla hlv
    obtain ⟨t, ht⟩ := hj
    have sub : (cut l).erase a ⊆ R.filter (fun z => dot (normal a v) z = 0) := by
      intro z hz
      obtain ⟨hne, hzL⟩ := Finset.mem_erase.mp hz
      refine Finset.mem_filter.mpr ⟨good hv ha hl hla hlv hzL hne, ?_⟩
      have h := (Finset.mem_filter.mp hzL).2
      rw [ht]
      change (t * l 0) * z 0 + (t * l 1) * z 1 + (t * l 2) * z 2 = 0
      change l 0 * z 0 + l 1 * z 1 + l 2 * z 2 = 0 at h
      linear_combination t*h
    rw [fiberSet a (er hv), Finset.card_image_of_injOn (inj.mono (Finset.filter_subset _ R))] at h1 ⊢
    have h2 := Finset.card_le_card sub
    omega
  refine ⟨P, S.image T, E, f, eSize, pSize.le.trans (Finset.card_le_card Finset.sdiff_subset),
    ?_, (Finset.card_image_of_injective S T.injective).trans h5, axes, ?_, ?_, ?_, ?_, ?_,
    inj.mono er, ?_, ?_⟩
  · have h := Finset.card_le_card_sdiff_add_card (s := V) (t := Z)
    change V.card ≤ P.card + 14
    change V.card ≤ R.card + Z.card at h
    omega
  · intro a ha b hb ne t
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact sep (hs hu) (hs hv) (fun h => ne (congrArg T h)) t
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨div_ne_zero (finiteCoord hv 0) (finiteCoord hv 2), div_ne_zero (finiteCoord hv 1) (finiteCoord hv 2)⟩
  · intro b hb p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    exact fiberUpper ha hv
  · intro m k
    let w : Vec := ![-m,1,-k]
    have wn : w ≠ 0 := fun eq => one_ne_zero (show (1 : ℝ) = 0 from congrFun eq 1)
    have sub : P.filter (fun p => p.2 = m * p.1 + k) ⊆ (cut (D.symm w)).image f := by
      intro p hp
      obtain ⟨hpP, eq⟩ := Finset.mem_filter.mp hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpP
      apply Finset.mem_image.mpr
      refine ⟨v, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1, ?_⟩, rfl⟩
      rw [← pull]
      change T v 1 / T v 2 = m * (T v 0 / T v 2) + k at eq
      have hn := finiteCoord hv 2
      field_simp [hn] at eq
      change -m * T v 0 + 1 * T v 1 + -k * T v 2 = 0
      linarith
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (cap _ (D.symm.map_ne_zero_iff.mpr wn)))
  · intro v hv
    exact Finset.mem_image_of_mem f (er hv)
  · intro v hv rich b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨_, l, ⟨hl,h4⟩, hla, hlv⟩ := rich a ha
    exact fourFiber hv ha hl h4 hla hlv
  · intro w hw dis
    let u := D w
    have un : u ≠ 0 := D.map_ne_zero_iff.mpr hw.1
    have h1 : u 1 ≠ 0 := by
      intro eq
      have inc : dot w (a₀ 1) = 0 := by
        rw [← pairing]
        simpa [a₀,e,dot_single] using eq
      exact Finset.disjoint_left.mp dis (Finset.mem_filter.mpr ⟨hs (a₀S 1), inc⟩) (zE (sZ (a₀S 1)))
    refine ⟨-u 0 / u 1, -u 2 / u 1, ?_⟩
    intro v hv
    have vR := er (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hv).1, Finset.disjoint_left.mp dis hv⟩)
    have h2 := finiteCoord vR 2
    have eq := (pairing w v).trans (Finset.mem_filter.mp hv).2
    change u 0 * T v 0 + u 1 * T v 1 + u 2 * T v 2 = 0 at eq
    change T v 1 / T v 2 = -u 0 / u 1 * (T v 0 / T v 2) + -u 2 / u 1
    field_simp [h1,h2]
    linarith
