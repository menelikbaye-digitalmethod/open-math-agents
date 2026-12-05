import OMAStatements.S_arxiv_2602_06918
import Mathlib

open Set Filter Topology

namespace OMA.S_arxiv_2602_06918

private lemma continuous_eval_pt (x : Square) : Continuous (fun F : CDF => F x) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun F G => by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := F) (g := G) x).continuous

private lemma abs_max0_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

private lemma abs_clamp01_sub_le (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  simp only [min_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma continuous_clip (l w : ℝ) : Continuous (clip l w) := by
  apply Continuous.subtype_mk
  fun_prop

private lemma clip_mono {l w : ℝ} (hw : 0 < w) : Monotone (clip l w) := by
  intro x y hxy
  change min 1 (max 0 ((x.val - l) / w)) ≤ min 1 (max 0 ((y.val - l) / w))
  have hdiv : (x.val - l) / w ≤ (y.val - l) / w :=
    div_le_div_of_nonneg_right (by linarith [Subtype.coe_le_coe.2 hxy]) hw.le
  exact min_le_min_left 1 (max_le_max_left 0 hdiv)

private lemma clip_eq_left {l w : ℝ} (hw : 0 < w) {x : UnitI} (hx : x.val ≤ l) :
    clip l w x = left := by
  apply Subtype.ext
  change min 1 (max 0 ((x.val - l) / w)) = 0
  have h1 : (x.val - l) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
  rw [max_eq_left h1, min_eq_right zero_le_one]

private lemma clip_eq_right {l w : ℝ} (hw : 0 < w) {x : UnitI} (hx : l + w ≤ x.val) :
    clip l w x = right := by
  apply Subtype.ext
  change min 1 (max 0 ((x.val - l) / w)) = 1
  have h1 : 1 ≤ (x.val - l) / w := by rw [le_div_iff₀ hw]; linarith
  rw [max_eq_right (by linarith), min_eq_left h1]

private lemma clip_val_mem {l w : ℝ} (hw : 0 < w) {x : UnitI} (h1 : l ≤ x.val) (h2 : x.val ≤ l + w) :
    (clip l w x).val = (x.val - l) / w := by
  change min 1 (max 0 ((x.val - l) / w)) = (x.val - l) / w
  have ha : 0 ≤ (x.val - l) / w := div_nonneg (by linarith) hw.le
  have hb : (x.val - l) / w ≤ 1 := by rw [div_le_one hw]; linarith
  rw [max_eq_right ha, min_eq_right hb]

private lemma mul_clip_val {a b : ℝ} (hab : a < b) (x : UnitI) :
    (b - a) * (clip a (b - a) x).val = min b (max a x.val) - a := by
  have hw : 0 < b - a := sub_pos.2 hab
  rcases le_total x.val a with h1 | h1
  · rw [clip_eq_left hw h1, left, mul_zero, max_eq_left h1, min_eq_right hab.le, sub_self]
  · rcases le_total x.val b with h2 | h2
    · rw [clip_val_mem hw h1 (by linarith), mul_div_cancel₀ _ hw.ne', max_eq_right h1,
        min_eq_right h2]
    · rw [clip_eq_right hw (by linarith), right, mul_one, max_eq_right (by linarith),
        min_eq_left h2]

private lemma copula_mass_nonneg {F : CDF} (hF : Copula F) {a b c d : UnitI}
    (hab : a ≤ b) (hcd : c ≤ d) : 0 ≤ rectangleMass (a, c) (b, d) F := by
  simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk]
  linarith [hF.2.2 a b c d hab hcd]

private lemma copula_mass_mono {F : CDF} (hF : Copula F) {a a' b' b c c' d' d : UnitI}
    (h1 : a ≤ a') (h2 : a' ≤ b') (h3 : b' ≤ b) (h4 : c ≤ c') (h5 : c' ≤ d') (h6 : d' ≤ d) :
    rectangleMass (a', c') (b', d') F ≤ rectangleMass (a, c) (b, d) F := by
  have m11 := copula_mass_nonneg hF h1 h4
  have m12 := copula_mass_nonneg hF h1 h5
  have m13 := copula_mass_nonneg hF h1 h6
  have m21 := copula_mass_nonneg hF h2 h4
  have m23 := copula_mass_nonneg hF h2 h6
  have m31 := copula_mass_nonneg hF h3 h4
  have m32 := copula_mass_nonneg hF h3 h5
  have m33 := copula_mass_nonneg hF h3 h6
  simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk] at *
  linarith

private lemma copula_eq_on_boundary {F G : CDF} (hF : Copula F) (hG : Copula G) (x : Square)
    (hx : x.1 = left ∨ x.1 = right ∨ x.2 = left ∨ x.2 = right) : F x = G x := by
  rcases x with ⟨u, v⟩
  rcases hx with rfl | rfl | rfl | rfl
  · rw [(hF.1 v).1, (hG.1 v).1]
  · rw [(hF.2.1 v).1, (hG.2.1 v).1]
  · rw [(hF.1 u).2, (hG.1 u).2]
  · rw [(hF.2.1 u).2, (hG.2.1 u).2]

private lemma isClosed_copula : IsClosed {F : CDF | Copula F} := by
  have h1 : IsClosed {F : CDF | ∀ x : UnitI, F (left, x) = 0 ∧ F (x, left) = 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun x =>
      (isClosed_eq (continuous_eval_pt (left, x)) continuous_const).inter
      (isClosed_eq (continuous_eval_pt (x, left)) continuous_const)
  have h2 : IsClosed {F : CDF | ∀ x : UnitI, F (right, x) = x.val ∧ F (x, right) = x.val} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun x =>
      (isClosed_eq (continuous_eval_pt (right, x)) continuous_const).inter
      (isClosed_eq (continuous_eval_pt (x, right)) continuous_const)
  have h3 : IsClosed {F : CDF | ∀ a b c d : UnitI, a ≤ b → c ≤ d →
      F (b, c) + F (a, d) ≤ F (a, c) + F (b, d)} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c =>
      isClosed_iInter fun d => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le ((continuous_eval_pt (b, c)).add (continuous_eval_pt (a, d)))
          ((continuous_eval_pt (a, c)).add (continuous_eval_pt (b, d)))
  exact h1.inter (h2.inter h3)

private lemma convex_copula : Convex ℝ {F : CDF | Copula F} := by
  intro F hF G hG a b ha hb hab
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun u v w z huv hwz => ?_⟩
  · simp [(hF.1 x).1, (hG.1 x).1]
  · simp [(hF.1 x).2, (hG.1 x).2]
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      (hF.2.1 x).1, (hG.2.1 x).1]
    rw [← add_mul, hab, one_mul]
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
      (hF.2.1 x).2, (hG.2.1 x).2]
    rw [← add_mul, hab, one_mul]
  · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have h1 := hF.2.2 u v w z huv hwz
    have h2 := hG.2.2 u v w z huv hwz
    nlinarith

private noncomputable def copulaM : CDF where
  toFun x := min x.1.val x.2.val
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).min
    (continuous_subtype_val.comp continuous_snd)

private lemma copula_M : Copula copulaM := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun a b c d hab hcd => ?_⟩
  · exact min_eq_left x.2.1
  · exact min_eq_right x.2.1
  · exact min_eq_right x.2.2
  · exact min_eq_left x.2.2
  · change min b.val c.val + min a.val d.val ≤ min a.val c.val + min b.val d.val
    have hab' : a.val ≤ b.val := hab
    have hcd' : c.val ≤ d.val := hcd
    simp only [min_def]
    split_ifs <;> linarith

private noncomputable def copulaW : CDF where
  toFun x := max 0 (x.1.val + x.2.val - 1)
  continuous_toFun := continuous_const.max
    (((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).sub continuous_const)

private lemma copula_W : Copula copulaW := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun a b c d hab hcd => ?_⟩
  · change max 0 (0 + x.val - 1) = 0; exact max_eq_left (by linarith [x.2.2])
  · change max 0 (x.val + 0 - 1) = 0; exact max_eq_left (by linarith [x.2.2])
  · change max 0 (1 + x.val - 1) = x.val
    rw [show 1 + x.val - 1 = x.val by ring]; exact max_eq_right x.2.1
  · change max 0 (x.val + 1 - 1) = x.val
    rw [show x.val + 1 - 1 = x.val by ring]; exact max_eq_right x.2.1
  · change max 0 (b.val + c.val - 1) + max 0 (a.val + d.val - 1) ≤
      max 0 (a.val + c.val - 1) + max 0 (b.val + d.val - 1)
    have hab' : a.val ≤ b.val := hab
    have hcd' : c.val ≤ d.val := hcd
    simp only [max_def]
    split_ifs <;> linarith

private noncomputable def baseFn (a1 b1 a2 b2 : ℝ) (t : UnitI) : ℝ :=
  t.val - (b1 - a1) * (clip a1 (b1 - a1) t).val - (b2 - a2) * (clip a2 (b2 - a2) t).val

private lemma baseFn_mono {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h12 : b1 ≤ a2) (h2 : a2 < b2) :
    Monotone (baseFn a1 b1 a2 b2) := by
  intro s t hst
  change baseFn a1 b1 a2 b2 s ≤ baseFn a1 b1 a2 b2 t
  simp only [baseFn, mul_clip_val h1, mul_clip_val h2]
  have hst' : s.val ≤ t.val := hst
  simp only [min_def, max_def]
  split_ifs <;> linarith

private lemma monotone_min_twoInc {f : UnitI → ℝ} (hf : Monotone f)
    (a b c d : UnitI) (hab : a ≤ b) (hcd : c ≤ d) :
    f (min b c) + f (min a d) ≤ f (min a c) + f (min b d) := by
  have h1 : f (min b c) ≤ f (min b d) := hf (min_le_min_left b hcd)
  have h2 : f (min a d) ≤ f (min b d) := hf (min_le_min_right d hab)
  rcases le_total a c with hac | hca
  · rw [min_eq_left hac]
    rcases le_total a d with had | hda
    · rw [min_eq_left had]; linarith
    · have hca' : c = a := le_antisymm (le_trans hcd hda) hac
      have hda' : d = a := le_antisymm hda (le_trans hac hcd)
      rw [hca', hda', min_self]; linarith [hf (min_le_right b a)]
  · rw [min_eq_right hca]
    have hcb : c ≤ b := le_trans hca hab
    rw [min_eq_right hcb]
    linarith

private noncomputable def patch2 (a1 b1 a2 b2 : ℝ) (C1 C2 : CDF) : CDF where
  toFun x :=
    baseFn a1 b1 a2 b2 (min x.1 x.2) +
      (b1 - a1) * C1 (clip a1 (b1 - a1) x.1, clip a1 (b1 - a1) x.2) +
      (b2 - a2) * C2 (clip a2 (b2 - a2) x.1, clip a2 (b2 - a2) x.2)
  continuous_toFun := by
    have hmin : Continuous (fun x : Square => min x.1 x.2) :=
      continuous_fst.min continuous_snd
    have hbase : Continuous (baseFn a1 b1 a2 b2) :=
      (continuous_subtype_val.sub (continuous_const.mul
        (continuous_subtype_val.comp (continuous_clip a1 (b1 - a1))))).sub
        (continuous_const.mul (continuous_subtype_val.comp (continuous_clip a2 (b2 - a2))))
    have hC (a b : ℝ) (C : CDF) :
        Continuous (fun x : Square => C (clip a (b - a) x.1, clip a (b - a) x.2)) :=
      C.continuous.comp (((continuous_clip a (b - a)).comp continuous_fst).prodMk
        ((continuous_clip a (b - a)).comp continuous_snd))
    exact ((hbase.comp hmin).add (continuous_const.mul (hC a1 b1 C1))).add
      (continuous_const.mul (hC a2 b2 C2))

private lemma patch2_eq_add_diff {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h2 : a2 < b2)
    (C1 C2 : CDF) (x : Square) :
    patch2 a1 b1 a2 b2 C1 C2 x =
      min x.1.val x.2.val +
        (b1 - a1) * (C1 (clip a1 (b1 - a1) x.1, clip a1 (b1 - a1) x.2) -
          min (clip a1 (b1 - a1) x.1).val (clip a1 (b1 - a1) x.2).val) +
        (b2 - a2) * (C2 (clip a2 (b2 - a2) x.1, clip a2 (b2 - a2) x.2) -
          min (clip a2 (b2 - a2) x.1).val (clip a2 (b2 - a2) x.2).val) := by
  have hm1 : (clip a1 (b1 - a1) (min x.1 x.2)).val =
      min (clip a1 (b1 - a1) x.1).val (clip a1 (b1 - a1) x.2).val :=
    congrArg Subtype.val ((clip_mono (l := a1) (sub_pos.2 h1)).map_min (a := x.1) (b := x.2))
  have hm2 : (clip a2 (b2 - a2) (min x.1 x.2)).val =
      min (clip a2 (b2 - a2) x.1).val (clip a2 (b2 - a2) x.2).val :=
    congrArg Subtype.val ((clip_mono (l := a2) (sub_pos.2 h2)).map_min (a := x.1) (b := x.2))
  have hm0 : (min x.1 x.2).val = min x.1.val x.2.val := rfl
  simp only [patch2, ContinuousMap.coe_mk, baseFn, hm0, hm1, hm2]
  ring

private lemma copula_patch2 {a1 b1 a2 b2 : ℝ} (h0 : 0 ≤ a1) (h1 : a1 < b1)
    (h12 : b1 ≤ a2) (h2 : a2 < b2) (h3 : b2 ≤ 1)
    {C1 C2 : CDF} (hC1 : Copula C1) (hC2 : Copula C2) :
    Copula (patch2 a1 b1 a2 b2 C1 C2) := by
  have hw1 : 0 < b1 - a1 := sub_pos.2 h1
  have hw2 : 0 < b2 - a2 := sub_pos.2 h2
  have hl1 : clip a1 (b1 - a1) left = left := clip_eq_left hw1 h0
  have hl2 : clip a2 (b2 - a2) left = left := clip_eq_left hw2 (by change (0 : ℝ) ≤ a2; linarith)
  have hr1 : clip a1 (b1 - a1) right = right := clip_eq_right hw1 (by change a1 + (b1 - a1) ≤ 1; linarith)
  have hr2 : clip a2 (b2 - a2) right = right := clip_eq_right hw2 (by change a2 + (b2 - a2) ≤ 1; linarith)
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun u v w z huv hwz => ?_⟩
  · rw [patch2_eq_add_diff h1 h2, hl1, hl2, (hC1.1 _).1, (hC2.1 _).1]
    simp [left, x.2.1, (clip _ _ x).2.1]
  · rw [patch2_eq_add_diff h1 h2, hl1, hl2, (hC1.1 _).2, (hC2.1 _).2]
    simp [left, x.2.1, (clip _ _ x).2.1]
  · rw [patch2_eq_add_diff h1 h2, hr1, hr2, (hC1.2.1 _).1, (hC2.2.1 _).1]
    simp [right, x.2.2, (clip _ _ x).2.2]
  · rw [patch2_eq_add_diff h1 h2, hr1, hr2, (hC1.2.1 _).2, (hC2.2.1 _).2]
    simp [right, x.2.2, (clip _ _ x).2.2]
  · simp only [patch2, ContinuousMap.coe_mk]
    have hb := monotone_min_twoInc (baseFn_mono h1 h12 h2) u v w z huv hwz
    have hc1 := hC1.2.2 _ _ _ _ (clip_mono (l := a1) hw1 huv) (clip_mono (l := a1) hw1 hwz)
    have hc2 := hC2.2.2 _ _ _ _ (clip_mono (l := a2) hw2 huv) (clip_mono (l := a2) hw2 hwz)
    nlinarith

private lemma patch2_eval_outside {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h2 : a2 < b2)
    {C1 C2 : CDF} (hC1 : Copula C1) (hC2 : Copula C2) (x : Square)
    (hnot1 : x.1.val ≤ a1 ∨ b1 ≤ x.1.val ∨ x.2.val ≤ a1 ∨ b1 ≤ x.2.val)
    (hnot2 : x.1.val ≤ a2 ∨ b2 ≤ x.1.val ∨ x.2.val ≤ a2 ∨ b2 ≤ x.2.val) :
    patch2 a1 b1 a2 b2 C1 C2 x = min x.1.val x.2.val := by
  have hw1 : 0 < b1 - a1 := sub_pos.2 h1
  have hw2 : 0 < b2 - a2 := sub_pos.2 h2
  have hd1 : C1 (clip a1 (b1 - a1) x.1, clip a1 (b1 - a1) x.2) -
      min (clip a1 (b1 - a1) x.1).val (clip a1 (b1 - a1) x.2).val = 0 := by
    have hb : (clip a1 (b1 - a1) x.1 = left ∨ clip a1 (b1 - a1) x.1 = right ∨
        clip a1 (b1 - a1) x.2 = left ∨ clip a1 (b1 - a1) x.2 = right) := by
      rcases hnot1 with h | h | h | h
      · exact Or.inl (clip_eq_left hw1 h)
      · exact Or.inr (Or.inl (clip_eq_right hw1 (by linarith)))
      · exact Or.inr (Or.inr (Or.inl (clip_eq_left hw1 h)))
      · exact Or.inr (Or.inr (Or.inr (clip_eq_right hw1 (by linarith))))
    have heq := copula_eq_on_boundary hC1 copula_M
      (clip a1 (b1 - a1) x.1, clip a1 (b1 - a1) x.2) hb
    simpa [copulaM] using sub_eq_zero.2 heq
  have hd2 : C2 (clip a2 (b2 - a2) x.1, clip a2 (b2 - a2) x.2) -
      min (clip a2 (b2 - a2) x.1).val (clip a2 (b2 - a2) x.2).val = 0 := by
    have hb : (clip a2 (b2 - a2) x.1 = left ∨ clip a2 (b2 - a2) x.1 = right ∨
        clip a2 (b2 - a2) x.2 = left ∨ clip a2 (b2 - a2) x.2 = right) := by
      rcases hnot2 with h | h | h | h
      · exact Or.inl (clip_eq_left hw2 h)
      · exact Or.inr (Or.inl (clip_eq_right hw2 (by linarith)))
      · exact Or.inr (Or.inr (Or.inl (clip_eq_left hw2 h)))
      · exact Or.inr (Or.inr (Or.inr (clip_eq_right hw2 (by linarith))))
    have heq := copula_eq_on_boundary hC2 copula_M
      (clip a2 (b2 - a2) x.1, clip a2 (b2 - a2) x.2) hb
    simpa [copulaM] using sub_eq_zero.2 heq
  rw [patch2_eq_add_diff h1 h2, hd1, hd2, mul_zero, mul_zero, add_zero, add_zero]

private lemma patch2_eval_box1 {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h12 : b1 ≤ a2) (h2 : a2 < b2)
    {C1 C2 : CDF} (hC2 : Copula C2) (x : Square)
    (hx1 : a1 ≤ x.1.val ∧ x.1.val ≤ b1) (hx2 : a1 ≤ x.2.val ∧ x.2.val ≤ b1) :
    patch2 a1 b1 a2 b2 C1 C2 x =
      a1 + (b1 - a1) * C1 (clip a1 (b1 - a1) x.1, clip a1 (b1 - a1) x.2) := by
  have hw1 : 0 < b1 - a1 := sub_pos.2 h1
  have hw2 : 0 < b2 - a2 := sub_pos.2 h2
  rw [patch2_eq_add_diff h1 h2]
  have hd2 : C2 (clip a2 (b2 - a2) x.1, clip a2 (b2 - a2) x.2) -
      min (clip a2 (b2 - a2) x.1).val (clip a2 (b2 - a2) x.2).val = 0 := by
    rw [clip_eq_left hw2 (x := x.1) (by linarith [hx1.2]), (hC2.1 _).1]
    simp [left, (clip a2 (b2 - a2) x.2).2.1]
  rw [hd2, mul_zero, add_zero]
  have hmin : (b1 - a1) * min (clip a1 (b1 - a1) x.1).val (clip a1 (b1 - a1) x.2).val =
      min x.1.val x.2.val - a1 := by
    rw [clip_val_mem hw1 hx1.1 (by linarith [hx1.2]), clip_val_mem hw1 hx2.1 (by linarith [hx2.2])]
    rcases le_total x.1.val x.2.val with h | h
    · have hdiv : (x.1.val - a1) / (b1 - a1) ≤ (x.2.val - a1) / (b1 - a1) :=
        div_le_div_of_nonneg_right (by linarith) hw1.le
      rw [min_eq_left hdiv, min_eq_left h, mul_div_cancel₀ _ hw1.ne']
    · have hdiv : (x.2.val - a1) / (b1 - a1) ≤ (x.1.val - a1) / (b1 - a1) :=
        div_le_div_of_nonneg_right (by linarith) hw1.le
      rw [min_eq_right hdiv, min_eq_right h, mul_div_cancel₀ _ hw1.ne']
  linarith

private lemma patch2_eval_box2 {a1 b1 a2 b2 : ℝ} (h1 : a1 < b1) (h12 : b1 ≤ a2) (h2 : a2 < b2)
    {C1 C2 : CDF} (hC1 : Copula C1) (x : Square)
    (hx1 : a2 ≤ x.1.val ∧ x.1.val ≤ b2) (hx2 : a2 ≤ x.2.val ∧ x.2.val ≤ b2) :
    patch2 a1 b1 a2 b2 C1 C2 x =
      a2 + (b2 - a2) * C2 (clip a2 (b2 - a2) x.1, clip a2 (b2 - a2) x.2) := by
  have hw1 : 0 < b1 - a1 := sub_pos.2 h1
  have hw2 : 0 < b2 - a2 := sub_pos.2 h2
  rw [patch2_eq_add_diff h1 h2]
  have hd1 : C1 (clip a1 (b1 - a1) x.1, clip a1 (b1 - a1) x.2) -
      min (clip a1 (b1 - a1) x.1).val (clip a1 (b1 - a1) x.2).val = 0 := by
    rw [clip_eq_right hw1 (x := x.1) (by linarith [hx1.1]), (hC1.2.1 _).1]
    simp [right, (clip a1 (b1 - a1) x.2).2.2]
  rw [hd1, mul_zero, add_zero]
  have hmin : (b2 - a2) * min (clip a2 (b2 - a2) x.1).val (clip a2 (b2 - a2) x.2).val =
      min x.1.val x.2.val - a2 := by
    rw [clip_val_mem hw2 hx1.1 (by linarith [hx1.2]), clip_val_mem hw2 hx2.1 (by linarith [hx2.2])]
    rcases le_total x.1.val x.2.val with h | h
    · have hdiv : (x.1.val - a2) / (b2 - a2) ≤ (x.2.val - a2) / (b2 - a2) :=
        div_le_div_of_nonneg_right (by linarith) hw2.le
      rw [min_eq_left hdiv, min_eq_left h, mul_div_cancel₀ _ hw2.ne']
    · have hdiv : (x.2.val - a2) / (b2 - a2) ≤ (x.1.val - a2) / (b2 - a2) :=
        div_le_div_of_nonneg_right (by linarith) hw2.le
      rw [min_eq_right hdiv, min_eq_right h, mul_div_cancel₀ _ hw2.ne']
  linarith

private noncomputable def halfPt : UnitI := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def segA (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)
private noncomputable def segB (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 2)

private lemma seg_bounds (n : ℕ) :
    (1 / 2 : ℝ) ≤ segA n ∧ segA n < segB n ∧ segB n < 1 := by
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 2) := by positivity
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := pow_one _
  have hstep : (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2) := pow_succ _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold segA; linarith
  · unfold segA segB; linarith
  · unfold segB; linarith

private lemma seg_disjoint {m n : ℕ} (h : m < n) : segB m ≤ segA n := by
  unfold segB segA
  have : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private lemma linearIndependent_patch2 {C1 C2 : CDF} (hC1 : Copula C1) (hC2 : Copula C2)
    (hstrict : C2 (halfPt, halfPt) < 1 / 2) :
    LinearIndependent ℝ (fun n : ℕ => patch2 0 (1 / 2) (segA n) (segB n) C1 C2) := by
  rw [linearIndependent_iff']
  intro s g hsum j hj
  have hFcop : ∀ n : ℕ, Copula (patch2 0 (1 / 2) (segA n) (segB n) C1 C2) := fun n => by
    have hb := seg_bounds n
    exact copula_patch2 le_rfl (by norm_num) hb.1 hb.2.1 hb.2.2.le hC1 hC2
  have hsum_g : ∑ i ∈ s, g i = 0 := by
    have hev := congrFun (congrArg DFunLike.coe hsum) (right, right)
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hev
    have h1 : ∀ i, patch2 0 (1 / 2) (segA i) (segB i) C1 C2 (right, right) = 1 :=
      fun i => ((hFcop i).2.1 right).1
    have hcongr : ∑ i ∈ s, g i * patch2 0 (1 / 2) (segA i) (segB i) C1 C2 (right, right) =
        ∑ i ∈ s, g i := Finset.sum_congr rfl fun i _ => by rw [h1 i, mul_one]
    rw [hcongr] at hev
    exact hev
  have hbj := seg_bounds j
  let midVal : ℝ := (segA j + segB j) / 2
  have hmv : midVal = (segA j + segB j) / 2 := rfl
  have hmid_mem : midVal ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hbj.1, hbj.2.1, hmv], by linarith [hbj.2.1, hbj.2.2, hmv]⟩
  let midPt : UnitI := ⟨midVal, hmid_mem⟩
  have hev := congrFun (congrArg DFunLike.coe hsum) (midPt, midPt)
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousMap.zero_apply] at hev
  have hval_ne : ∀ i : ℕ, i ≠ j →
      patch2 0 (1 / 2) (segA i) (segB i) C1 C2 (midPt, midPt) = midVal := by
    intro i hij
    have hbi := seg_bounds i
    have hnot1 : midPt.val ≤ 0 ∨ 1 / 2 ≤ midPt.val ∨ midPt.val ≤ 0 ∨ 1 / 2 ≤ midPt.val :=
      Or.inr (Or.inl (by change 1 / 2 ≤ midVal; linarith [hbj.1, hbj.2.1, hmv]))
    have hnot2 : midPt.val ≤ segA i ∨ segB i ≤ midPt.val ∨
        midPt.val ≤ segA i ∨ segB i ≤ midPt.val := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inr (Or.inl (by change segB i ≤ midVal; linarith [seg_disjoint hlt, hbj.2.1, hmv]))
      · exact Or.inl (by change midVal ≤ segA i; linarith [seg_disjoint hgt, hbj.2.1, hmv])
    simpa [midPt] using patch2_eval_outside (by norm_num) hbi.2.1 hC1 hC2 (midPt, midPt) hnot1 hnot2
  have hval_eq : patch2 0 (1 / 2) (segA j) (segB j) C1 C2 (midPt, midPt) =
      midVal + (segB j - segA j) * (C2 (halfPt, halfPt) - 1 / 2) := by
    have hclip : clip (segA j) (segB j - segA j) midPt = halfPt := by
      apply Subtype.ext
      rw [clip_val_mem (sub_pos.2 hbj.2.1) (by change segA j ≤ midVal; linarith [hbj.2.1, hmv])
        (by change midVal ≤ segA j + (segB j - segA j); linarith [hbj.2.1, hmv])]
      change (midVal - segA j) / (segB j - segA j) = 1 / 2
      have hne : segB j - segA j ≠ 0 := (sub_pos.2 hbj.2.1).ne'
      rw [hmv]
      field_simp
      ring
    rw [patch2_eval_box2 (by norm_num) hbj.1 hbj.2.1 hC1 (midPt, midPt)
      ⟨by change segA j ≤ midVal; linarith [hbj.2.1, hmv], by change midVal ≤ segB j; linarith [hbj.2.1, hmv]⟩
      ⟨by change segA j ≤ midVal; linarith [hbj.2.1, hmv], by change midVal ≤ segB j; linarith [hbj.2.1, hmv]⟩,
      hclip, hmv]
    ring
  have hsplit : ∑ i ∈ s, g i * patch2 0 (1 / 2) (segA i) (segB i) C1 C2 (midPt, midPt) =
      (∑ i ∈ s, g i) * midVal + g j * ((segB j - segA j) * (C2 (halfPt, halfPt) - 1 / 2)) := by
    rw [Finset.sum_mul]
    rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj]
    have hrest : ∑ i ∈ s.erase j, g i * patch2 0 (1 / 2) (segA i) (segB i) C1 C2 (midPt, midPt) =
        ∑ i ∈ s.erase j, g i * midVal := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hval_ne i (Finset.ne_of_mem_erase hi)]
    rw [hrest, hval_eq]
    ring
  rw [hsplit, hsum_g, zero_mul, zero_add] at hev
  have hcoef : (segB j - segA j) * (C2 (halfPt, halfPt) - 1 / 2) ≠ 0 :=
    mul_ne_zero (sub_pos.2 hbj.2.1).ne' (sub_lt_zero.2 hstrict).ne
  exact (mul_eq_zero.1 hev).resolve_right hcoef

/-! ### Part 2: Sharp Lp Lipschitz classes -/

private lemma lp_symm (p : ℝ) (x y : Square) : lp p x y = lp p y x := by
  simp only [lp, abs_sub_comm]

private lemma lp_triangle_pair {p : ℝ} (hp : 1 ≤ p) {a1 a2 b1 b2 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) :
    ((a1 + b1) ^ p + (a2 + b2) ^ p) ^ p⁻¹ ≤
      (a1 ^ p + a2 ^ p) ^ p⁻¹ + (b1 ^ p + b2 ^ p) ^ p⁻¹ := by
  have h := Real.Lp_add_le_of_nonneg (s := (Finset.univ : Finset (Fin 2)))
    (f := ![a1, a2]) (g := ![b1, b2]) hp
    (fun i _ => by fin_cases i <;> assumption)
    (fun i _ => by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two, one_div] using h

private lemma lp_triangle {p : ℝ} (hp : 1 ≤ p) (x y z : Square) :
    lp p x z ≤ lp p x y + lp p y z := by
  have hp0 : 0 ≤ p := by linarith
  have hinv : 0 ≤ p⁻¹ := inv_nonneg.2 hp0
  have h1 : |(x.1 : ℝ) - z.1| ^ p ≤ (|(x.1 : ℝ) - y.1| + |(y.1 : ℝ) - z.1|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le _ _ _) hp0
  have h2 : |(x.2 : ℝ) - z.2| ^ p ≤ (|(x.2 : ℝ) - y.2| + |(y.2 : ℝ) - z.2|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le _ _ _) hp0
  calc lp p x z
      = (|(x.1 : ℝ) - z.1| ^ p + |(x.2 : ℝ) - z.2| ^ p) ^ p⁻¹ := rfl
    _ ≤ ((|(x.1 : ℝ) - y.1| + |(y.1 : ℝ) - z.1|) ^ p +
          (|(x.2 : ℝ) - y.2| + |(y.2 : ℝ) - z.2|) ^ p) ^ p⁻¹ :=
        Real.rpow_le_rpow (by positivity) (add_le_add h1 h2) hinv
    _ ≤ lp p x y + lp p y z :=
        lp_triangle_pair hp (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)

private noncomputable def copulaHp {p : ℝ} (hp : 1 ≤ p) : CDF where
  toFun x := max 0 (1 - ((1 - (x.1 : ℝ)) ^ p + (1 - (x.2 : ℝ)) ^ p) ^ p⁻¹)
  continuous_toFun := by
    have hp0 : 0 < p := by linarith
    have h1 : Continuous (fun x : Square => (1 - (x.1 : ℝ)) ^ p) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).rpow_const
        (fun _ => Or.inr hp0.le)
    have h2 : Continuous (fun x : Square => (1 - (x.2 : ℝ)) ^ p) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).rpow_const
        (fun _ => Or.inr hp0.le)
    exact continuous_const.max (continuous_const.sub
      ((h1.add h2).rpow_const (fun _ => Or.inr (inv_nonneg.2 hp0.le))))

private lemma copula_Hp {p : ℝ} (hp : 1 ≤ p) : Copula (copulaHp hp) := by
  have hp0 : 0 < p := by linarith
  have hinv_pos : 0 < p⁻¹ := inv_pos.2 hp0
  have hinv_le : p⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun a b c d hab hcd => ?_⟩
  · change max 0 (1 - ((1 - (0 : ℝ)) ^ p + (1 - x.val) ^ p) ^ p⁻¹) = 0
    have hge : 1 ≤ (1 - (0 : ℝ)) ^ p + (1 - x.val) ^ p := by
      rw [sub_zero, Real.one_rpow]
      have : 0 ≤ (1 - x.val) ^ p := Real.rpow_nonneg (by linarith [x.2.2]) p
      linarith
    have hpow : 1 ≤ ((1 - (0 : ℝ)) ^ p + (1 - x.val) ^ p) ^ p⁻¹ :=
      Real.one_le_rpow hge hinv_pos.le
    exact max_eq_left (by linarith)
  · change max 0 (1 - ((1 - x.val) ^ p + (1 - (0 : ℝ)) ^ p) ^ p⁻¹) = 0
    have hge : 1 ≤ (1 - x.val) ^ p + (1 - (0 : ℝ)) ^ p := by
      rw [sub_zero, Real.one_rpow]
      have : 0 ≤ (1 - x.val) ^ p := Real.rpow_nonneg (by linarith [x.2.2]) p
      linarith
    have hpow : 1 ≤ ((1 - x.val) ^ p + (1 - (0 : ℝ)) ^ p) ^ p⁻¹ :=
      Real.one_le_rpow hge hinv_pos.le
    exact max_eq_left (by linarith)
  · change max 0 (1 - ((1 - (1 : ℝ)) ^ p + (1 - x.val) ^ p) ^ p⁻¹) = x.val
    rw [sub_self, Real.zero_rpow hp0.ne', zero_add,
      ← Real.rpow_mul (by linarith [x.2.2]), mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      show 1 - (1 - x.val) = x.val by ring]
    exact max_eq_right x.2.1
  · change max 0 (1 - ((1 - x.val) ^ p + (1 - (1 : ℝ)) ^ p) ^ p⁻¹) = x.val
    rw [sub_self, Real.zero_rpow hp0.ne', add_zero,
      ← Real.rpow_mul (by linarith [x.2.2]), mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      show 1 - (1 - x.val) = x.val by ring]
    exact max_eq_right x.2.1
  · let g : ℝ → ℝ := fun u => max 0 (1 - u ^ p⁻¹)
    have hg_cvx : ConvexOn ℝ (Ici (0 : ℝ)) g := by
      have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun u : ℝ => u ^ p⁻¹) :=
        Real.concaveOn_rpow hinv_pos.le hinv_le
      have h1 : ConvexOn ℝ (Ici (0 : ℝ)) (fun u : ℝ => 1 - u ^ p⁻¹) := by
        refine ⟨convex_Ici 0, fun x hx y hy s t hs ht hst => ?_⟩
        have h := hconc.2 hx hy hs ht hst
        simp only [smul_eq_mul] at h ⊢
        nlinarith
      exact (convexOn_const (0 : ℝ) (convex_Ici 0)).sup h1
    let u1 := (1 - b.val) ^ p
    let u2 := (1 - a.val) ^ p
    let v1 := (1 - d.val) ^ p
    let v2 := (1 - c.val) ^ p
    have hu1 : 0 ≤ u1 := Real.rpow_nonneg (by linarith [b.2.2]) p
    have hv1 : 0 ≤ v1 := Real.rpow_nonneg (by linarith [d.2.2]) p
    have hu : u1 ≤ u2 := Real.rpow_le_rpow (by linarith [b.2.2]) (by linarith [Subtype.coe_le_coe.2 hab]) hp0.le
    have hv : v1 ≤ v2 := Real.rpow_le_rpow (by linarith [d.2.2]) (by linarith [Subtype.coe_le_coe.2 hcd]) hp0.le
    suffices hgoal : g (u1 + v2) + g (u2 + v1) ≤ g (u1 + v1) + g (u2 + v2) by
      simp only [copulaHp, ContinuousMap.coe_mk]
      simp only [g, u1, u2, v1, v2] at hgoal
      linarith
    set A := u1 + v1
    set B := u1 + v2
    set C := u2 + v1
    set D := u2 + v2
    have hAD : A ≤ D := by linarith
    rcases eq_or_lt_of_le hAD with hEq | hLt
    · have hB : B = A := by linarith
      have hC : C = A := by linarith
      rw [hB, hC, ← hEq]
    · set t := (B - A) / (D - A)
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (sub_pos.2 hLt).le
      have ht1 : t ≤ 1 := by rw [div_le_one (sub_pos.2 hLt)]; linarith
      have h1t : 0 ≤ 1 - t := by linarith
      have hB_eq : (1 - t) * A + t * D = B := by
        dsimp only [t]; field_simp [(sub_pos.2 hLt).ne']; ring
      have hC_eq : t * A + (1 - t) * D = C := by
        dsimp only [t]; field_simp [(sub_pos.2 hLt).ne']; ring
      have hA_mem : A ∈ Ici (0 : ℝ) := add_nonneg hu1 hv1
      have hD_mem : D ∈ Ici (0 : ℝ) := by change 0 ≤ D; linarith
      have hB_le : g B ≤ (1 - t) * g A + t * g D := by
        rw [← hB_eq]
        simpa [smul_eq_mul] using hg_cvx.2 hA_mem hD_mem h1t ht0 (by ring)
      have hC_le : g C ≤ t * g A + (1 - t) * g D := by
        rw [← hC_eq]
        simpa [smul_eq_mul] using hg_cvx.2 hA_mem hD_mem ht0 h1t (by ring)
      linarith

private lemma lip_Hp {p : ℝ} (hp : 1 ≤ p) : Lip p (copulaHp hp) := by
  intro x y
  have hval : ∀ z : Square,
      ((1 - (z.1 : ℝ)) ^ p + (1 - (z.2 : ℝ)) ^ p) ^ p⁻¹ = lp p (right, right) z := fun z => by
    simp only [lp, right, abs_of_nonneg (sub_nonneg.2 z.1.2.2), abs_of_nonneg (sub_nonneg.2 z.2.2.2)]
  change |max 0 (1 - ((1 - (x.1 : ℝ)) ^ p + (1 - (x.2 : ℝ)) ^ p) ^ p⁻¹) -
      max 0 (1 - ((1 - (y.1 : ℝ)) ^ p + (1 - (y.2 : ℝ)) ^ p) ^ p⁻¹)| ≤ lp p x y
  rw [hval x, hval y]
  have htri1 : lp p (right, right) x - lp p (right, right) y ≤ lp p x y := by
    have := lp_triangle hp (right, right) y x
    rw [lp_symm p y x] at this
    linarith
  have htri2 : lp p (right, right) y - lp p (right, right) x ≤ lp p x y := by
    have := lp_triangle hp (right, right) x y
    linarith
  have habs : |lp p (right, right) x - lp p (right, right) y| ≤ lp p x y :=
    abs_le.2 ⟨by linarith, htri1⟩
  have hmax : |max 0 (1 - lp p (right, right) x) - max 0 (1 - lp p (right, right) y)| ≤
      |(1 - lp p (right, right) x) - (1 - lp p (right, right) y)| :=
    abs_max0_sub_le _ _
  have hsub : |(1 - lp p (right, right) x) - (1 - lp p (right, right) y)| =
      |lp p (right, right) x - lp p (right, right) y| := by
    rw [show (1 - lp p (right, right) x) - (1 - lp p (right, right) y) =
      -(lp p (right, right) x - lp p (right, right) y) by ring, abs_neg]
  linarith

private lemma copulaHp_half_val {p : ℝ} (hp : 1 ≤ p) :
    copulaHp hp (halfPt, halfPt) = 1 - (2 : ℝ) ^ (p⁻¹ - 1) := by
  have hp0 : 0 < p := by linarith
  change max 0 (1 - ((1 - (1 / 2 : ℝ)) ^ p + (1 - (1 / 2 : ℝ)) ^ p) ^ p⁻¹) = 1 - (2 : ℝ) ^ (p⁻¹ - 1)
  have hsum : (1 - (1 / 2 : ℝ)) ^ p + (1 - (1 / 2 : ℝ)) ^ p = (2 : ℝ) ^ (1 - p) := by
    rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
      ← two_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (2 : ℝ) ^ (-1 * p) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-p) by
        rw [Real.rpow_one]; ring_nf,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hpow : ((1 - (1 / 2 : ℝ)) ^ p + (1 - (1 / 2 : ℝ)) ^ p) ^ p⁻¹ = (2 : ℝ) ^ (p⁻¹ - 1) := by
    rw [hsum, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp [hp0.ne']
  rw [hpow]
  have hle : (2 : ℝ) ^ (p⁻¹ - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [inv_le_one_of_one_le₀ hp])
  exact max_eq_right (by linarith)

private lemma affine_sign_right (u v c s0 : ℝ) (hs0 : s0 < 1) :
    ∃ δ : ℝ, 0 < δ ∧ s0 + δ ≤ 1 ∧
      ((∀ t ∈ Icc s0 (s0 + δ), u + t * (v - u) ≤ c) ∨
       (∀ t ∈ Icc s0 (s0 + δ), c ≤ u + t * (v - u))) := by
  let f : ℝ → ℝ := fun t => u + t * (v - u)
  rcases lt_trichotomy (f s0) c with hlt | heq | hgt
  · have hcont : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.1 (isOpen_lt hcont continuous_const) s0 hlt
    let δ := min (ε / 2) (1 - s0)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (sub_pos.2 hs0)
    refine ⟨δ, hδpos, by linarith [min_le_right (ε / 2) (1 - s0)], Or.inl fun t ht => ?_⟩
    have hmem : t ∈ Metric.ball s0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2, min_le_left (ε / 2) (1 - s0)]
    exact (hε hmem).le
  · refine ⟨1 - s0, sub_pos.2 hs0, by linarith, ?_⟩
    rcases le_total u v with huv | hvu
    · right; intro t ht
      have : f t - f s0 = (t - s0) * (v - u) := by dsimp only [f]; ring
      have : 0 ≤ (t - s0) * (v - u) := mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 huv)
      linarith
    · left; intro t ht
      have : f t - f s0 = (t - s0) * (v - u) := by dsimp only [f]; ring
      have : (t - s0) * (v - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht.1) (sub_nonpos.2 hvu)
      linarith
  · have hcont : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
    obtain ⟨ε, hεpos, hε⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hcont) s0 hgt
    let δ := min (ε / 2) (1 - s0)
    have hδpos : 0 < δ := lt_min (half_pos hεpos) (sub_pos.2 hs0)
    refine ⟨δ, hδpos, by linarith [min_le_right (ε / 2) (1 - s0)], Or.inr fun t ht => ?_⟩
    have hmem : t ∈ Metric.ball s0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2, min_le_left (ε / 2) (1 - s0)]
    exact (hε hmem).le

private lemma lip_patch2 {p : ℝ} (hp : 1 ≤ p) {a1 b1 a2 b2 : ℝ}
    (h1 : a1 < b1) (h12 : b1 ≤ a2) (h2 : a2 < b2)
    {C1 C2 : CDF} (hC1 : Copula C1) (hC2 : Copula C2) (hL1 : Lip p C1) (hL2 : Lip p C2) :
    Lip p (patch2 a1 b1 a2 b2 C1 C2) := by
  have hp0 : 0 < p := by linarith
  have hw1 : 0 < b1 - a1 := sub_pos.2 h1
  have hw2 : 0 < b2 - a2 := sub_pos.2 h2
  let F := patch2 a1 b1 a2 b2 C1 C2
  have hlocal : ∀ u v : Square,
      ((a1 ≤ u.1.val ∧ u.1.val ≤ b1 ∧ a1 ≤ u.2.val ∧ u.2.val ≤ b1 ∧
        a1 ≤ v.1.val ∧ v.1.val ≤ b1 ∧ a1 ≤ v.2.val ∧ v.2.val ≤ b1) ∨
       (a2 ≤ u.1.val ∧ u.1.val ≤ b2 ∧ a2 ≤ u.2.val ∧ u.2.val ≤ b2 ∧
        a2 ≤ v.1.val ∧ v.1.val ≤ b2 ∧ a2 ≤ v.2.val ∧ v.2.val ≤ b2) ∨
       ((u.1.val ≤ a1 ∨ b1 ≤ u.1.val ∨ u.2.val ≤ a1 ∨ b1 ≤ u.2.val) ∧
        (u.1.val ≤ a2 ∨ b2 ≤ u.1.val ∨ u.2.val ≤ a2 ∨ b2 ≤ u.2.val) ∧
        (v.1.val ≤ a1 ∨ b1 ≤ v.1.val ∨ v.2.val ≤ a1 ∨ b1 ≤ v.2.val) ∧
        (v.1.val ≤ a2 ∨ b2 ≤ v.1.val ∨ v.2.val ≤ a2 ∨ b2 ≤ v.2.val))) →
      |F u - F v| ≤ lp p u v := by
    intro u v hcases
    have hscale : ∀ (w d1 d2 : ℝ), 0 ≤ w → 0 ≤ d1 → 0 ≤ d2 →
        w * (d1 ^ p + d2 ^ p) ^ p⁻¹ = ((w * d1) ^ p + (w * d2) ^ p) ^ p⁻¹ := fun w d1 d2 hw hd1 hd2 => by
      rw [Real.mul_rpow hw hd1, Real.mul_rpow hw hd2, ← mul_add,
        Real.mul_rpow (Real.rpow_nonneg hw p) (by positivity),
        ← Real.rpow_mul hw, mul_inv_cancel₀ hp0.ne', Real.rpow_one]
    rcases hcases with ⟨hu1l, hu1r, hu2l, hu2r, hv1l, hv1r, hv2l, hv2r⟩ |
        ⟨hu1l, hu1r, hu2l, hu2r, hv1l, hv1r, hv2l, hv2r⟩ | ⟨hu1, hu2, hv1, hv2⟩
    · dsimp only [F]
      rw [patch2_eval_box1 h1 h12 h2 hC2 u ⟨hu1l, hu1r⟩ ⟨hu2l, hu2r⟩,
        patch2_eval_box1 h1 h12 h2 hC2 v ⟨hv1l, hv1r⟩ ⟨hv2l, hv2r⟩]
      have hsub : a1 + (b1 - a1) * C1 (clip a1 (b1 - a1) u.1, clip a1 (b1 - a1) u.2) -
          (a1 + (b1 - a1) * C1 (clip a1 (b1 - a1) v.1, clip a1 (b1 - a1) v.2)) =
          (b1 - a1) * (C1 (clip a1 (b1 - a1) u.1, clip a1 (b1 - a1) u.2) -
            C1 (clip a1 (b1 - a1) v.1, clip a1 (b1 - a1) v.2)) := by ring
      rw [hsub, abs_mul, abs_of_pos hw1]
      calc (b1 - a1) * |C1 _ - C1 _|
          ≤ (b1 - a1) * lp p (clip a1 (b1 - a1) u.1, clip a1 (b1 - a1) u.2)
              (clip a1 (b1 - a1) v.1, clip a1 (b1 - a1) v.2) :=
            mul_le_mul_of_nonneg_left (hL1 _ _) hw1.le
        _ = (((b1 - a1) * |(clip a1 (b1 - a1) u.1).val - (clip a1 (b1 - a1) v.1).val|) ^ p +
              ((b1 - a1) * |(clip a1 (b1 - a1) u.2).val - (clip a1 (b1 - a1) v.2).val|) ^ p) ^ p⁻¹ :=
            hscale (b1 - a1) _ _ hw1.le (abs_nonneg _) (abs_nonneg _)
        _ = lp p u v := by
            have hd1 : (b1 - a1) * |(clip a1 (b1 - a1) u.1).val - (clip a1 (b1 - a1) v.1).val| =
                |u.1.val - v.1.val| := by
              rw [clip_val_mem hw1 hu1l (by linarith), clip_val_mem hw1 hv1l (by linarith),
                ← sub_div, abs_div, abs_of_pos hw1, mul_div_cancel₀ _ hw1.ne']
              congr 1; ring
            have hd2 : (b1 - a1) * |(clip a1 (b1 - a1) u.2).val - (clip a1 (b1 - a1) v.2).val| =
                |u.2.val - v.2.val| := by
              rw [clip_val_mem hw1 hu2l (by linarith), clip_val_mem hw1 hv2l (by linarith),
                ← sub_div, abs_div, abs_of_pos hw1, mul_div_cancel₀ _ hw1.ne']
              congr 1; ring
            rw [hd1, hd2]; rfl
    · dsimp only [F]
      rw [patch2_eval_box2 h1 h12 h2 hC1 u ⟨hu1l, hu1r⟩ ⟨hu2l, hu2r⟩,
        patch2_eval_box2 h1 h12 h2 hC1 v ⟨hv1l, hv1r⟩ ⟨hv2l, hv2r⟩]
      have hsub : a2 + (b2 - a2) * C2 (clip a2 (b2 - a2) u.1, clip a2 (b2 - a2) u.2) -
          (a2 + (b2 - a2) * C2 (clip a2 (b2 - a2) v.1, clip a2 (b2 - a2) v.2)) =
          (b2 - a2) * (C2 (clip a2 (b2 - a2) u.1, clip a2 (b2 - a2) u.2) -
            C2 (clip a2 (b2 - a2) v.1, clip a2 (b2 - a2) v.2)) := by ring
      rw [hsub, abs_mul, abs_of_pos hw2]
      calc (b2 - a2) * |C2 _ - C2 _|
          ≤ (b2 - a2) * lp p (clip a2 (b2 - a2) u.1, clip a2 (b2 - a2) u.2)
              (clip a2 (b2 - a2) v.1, clip a2 (b2 - a2) v.2) :=
            mul_le_mul_of_nonneg_left (hL2 _ _) hw2.le
        _ = (((b2 - a2) * |(clip a2 (b2 - a2) u.1).val - (clip a2 (b2 - a2) v.1).val|) ^ p +
              ((b2 - a2) * |(clip a2 (b2 - a2) u.2).val - (clip a2 (b2 - a2) v.2).val|) ^ p) ^ p⁻¹ :=
            hscale (b2 - a2) _ _ hw2.le (abs_nonneg _) (abs_nonneg _)
        _ = lp p u v := by
            have hd1 : (b2 - a2) * |(clip a2 (b2 - a2) u.1).val - (clip a2 (b2 - a2) v.1).val| =
                |u.1.val - v.1.val| := by
              rw [clip_val_mem hw2 hu1l (by linarith), clip_val_mem hw2 hv1l (by linarith),
                ← sub_div, abs_div, abs_of_pos hw2, mul_div_cancel₀ _ hw2.ne']
              congr 1; ring
            have hd2 : (b2 - a2) * |(clip a2 (b2 - a2) u.2).val - (clip a2 (b2 - a2) v.2).val| =
                |u.2.val - v.2.val| := by
              rw [clip_val_mem hw2 hu2l (by linarith), clip_val_mem hw2 hv2l (by linarith),
                ← sub_div, abs_div, abs_of_pos hw2, mul_div_cancel₀ _ hw2.ne']
              congr 1; ring
            rw [hd1, hd2]; rfl
    · dsimp only [F]
      rw [patch2_eval_outside h1 h2 hC1 hC2 u hu1 hu2, patch2_eval_outside h1 h2 hC1 hC2 v hv1 hv2]
      have hmin : |min u.1.val u.2.val - min v.1.val v.2.val| ≤
          max |u.1.val - v.1.val| |u.2.val - v.2.val| := by
        have ha : |u.1.val - v.1.val| ≤ max |u.1.val - v.1.val| |u.2.val - v.2.val| := le_max_left _ _
        have hb : |u.2.val - v.2.val| ≤ max |u.1.val - v.1.val| |u.2.val - v.2.val| := le_max_right _ _
        rw [abs_le] at ha hb ⊢
        constructor <;> simp only [min_def] <;> split_ifs <;> linarith
      have hmax : max |u.1.val - v.1.val| |u.2.val - v.2.val| ≤ lp p u v := by
        apply max_le
        · calc |u.1.val - v.1.val| = (|u.1.val - v.1.val| ^ p) ^ p⁻¹ := by
                rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
            _ ≤ lp p u v := Real.rpow_le_rpow (by positivity)
                (le_add_of_nonneg_right (by positivity)) (by positivity)
        · calc |u.2.val - v.2.val| = (|u.2.val - v.2.val| ^ p) ^ p⁻¹ := by
                rw [← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
            _ ≤ lp p u v := Real.rpow_le_rpow (by positivity)
                (le_add_of_nonneg_left (by positivity)) (by positivity)
      exact le_trans hmin hmax
  intro x y
  let γ1 : ℝ → ℝ := fun t => x.1.val + t * (y.1.val - x.1.val)
  let γ2 : ℝ → ℝ := fun t => x.2.val + t * (y.2.val - x.2.val)
  let γ : ℝ → Square := fun t =>
    (⟨min 1 (max 0 (γ1 t)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
     ⟨min 1 (max 0 (γ2 t)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, (γ t).1.val = γ1 t ∧ (γ t).2.val = γ2 t := fun t ht => by
    have h1_lo : 0 ≤ γ1 t := by dsimp only [γ1]; nlinarith [x.1.2.1, y.1.2.1, ht.1, ht.2]
    have h1_hi : γ1 t ≤ 1 := by dsimp only [γ1]; nlinarith [x.1.2.2, y.1.2.2, ht.1, ht.2]
    have h2_lo : 0 ≤ γ2 t := by dsimp only [γ2]; nlinarith [x.2.2.1, y.2.2.1, ht.1, ht.2]
    have h2_hi : γ2 t ≤ 1 := by dsimp only [γ2]; nlinarith [x.2.2.2, y.2.2.2, ht.1, ht.2]
    exact ⟨by simp only [γ, max_eq_right h1_lo, min_eq_right h1_hi],
           by simp only [γ, max_eq_right h2_lo, min_eq_right h2_hi]⟩
  have hγ0 : γ 0 = x := by
    have h := hγ_mem 0 ⟨le_rfl, zero_le_one⟩
    apply Prod.ext <;> apply Subtype.ext <;> [exact h.1.trans (by simp [γ1]); exact h.2.trans (by simp [γ2])]
  have hγ1 : γ 1 = y := by
    have h := hγ_mem 1 ⟨zero_le_one, le_rfl⟩
    apply Prod.ext <;> apply Subtype.ext <;> [exact h.1.trans (by simp [γ1]); exact h.2.trans (by simp [γ2])]
  have hlp_seg : ∀ s t : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t →
      lp p (γ s) (γ t) = (t - s) * lp p x y := fun s t hs ht hst => by
    have hs' := hγ_mem s hs
    have ht' := hγ_mem t ht
    have h1 : |(γ s).1.val - (γ t).1.val| = (t - s) * |x.1.val - y.1.val| := by
      rw [hs'.1, ht'.1]
      have : γ1 s - γ1 t = (t - s) * (x.1.val - y.1.val) := by dsimp only [γ1]; ring
      rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
    have h2 : |(γ s).2.val - (γ t).2.val| = (t - s) * |x.2.val - y.2.val| := by
      rw [hs'.2, ht'.2]
      have : γ2 s - γ2 t = (t - s) * (x.2.val - y.2.val) := by dsimp only [γ2]; ring
      rw [this, abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
    change (|(γ s).1.val - (γ t).1.val| ^ p + |(γ s).2.val - (γ t).2.val| ^ p) ^ p⁻¹ =
      (t - s) * (|x.1.val - y.1.val| ^ p + |x.2.val - y.2.val| ^ p) ^ p⁻¹
    rw [h1, h2, Real.mul_rpow (sub_nonneg.2 hst) (abs_nonneg _),
      Real.mul_rpow (sub_nonneg.2 hst) (abs_nonneg _), ← mul_add,
      Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.2 hst) p) (by positivity),
      ← Real.rpow_mul (sub_nonneg.2 hst), mul_inv_cancel₀ hp0.ne', Real.rpow_one]
  let φ : ℝ → ℝ := fun t => F (γ t)
  have hφ_cont : Continuous φ := by
    have hγc : Continuous γ :=
      (Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _)
    exact F.continuous.comp hγc
  have hstep : ∀ s0 ∈ Ico (0 : ℝ) 1, ∃ δ > 0, s0 + δ ≤ 1 ∧
      |φ (s0 + δ) - φ s0| ≤ δ * lp p x y := by
    intro s0 hs0
    obtain ⟨d1, hd1p, hd1le, h1a⟩ := affine_sign_right x.1.val y.1.val a1 s0 hs0.2
    obtain ⟨d2, hd2p, hd2le, h1b⟩ := affine_sign_right x.1.val y.1.val b1 s0 hs0.2
    obtain ⟨d3, hd3p, hd3le, h1c⟩ := affine_sign_right x.1.val y.1.val a2 s0 hs0.2
    obtain ⟨d4, hd4p, hd4le, h1d⟩ := affine_sign_right x.1.val y.1.val b2 s0 hs0.2
    obtain ⟨d5, hd5p, hd5le, h2a⟩ := affine_sign_right x.2.val y.2.val a1 s0 hs0.2
    obtain ⟨d6, hd6p, hd6le, h2b⟩ := affine_sign_right x.2.val y.2.val b1 s0 hs0.2
    obtain ⟨d7, hd7p, hd7le, h2c⟩ := affine_sign_right x.2.val y.2.val a2 s0 hs0.2
    obtain ⟨d8, hd8p, hd8le, h2d⟩ := affine_sign_right x.2.val y.2.val b2 s0 hs0.2
    let δ := min (min (min d1 d2) (min d3 d4)) (min (min d5 d6) (min d7 d8))
    have hδp : 0 < δ := lt_min (lt_min (lt_min hd1p hd2p) (lt_min hd3p hd4p))
      (lt_min (lt_min hd5p hd6p) (lt_min hd7p hd8p))
    have hδ1 : δ ≤ d1 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ2 : δ ≤ d2 := le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ3 : δ ≤ d3 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ4 : δ ≤ d4 := le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hδ5 : δ ≤ d5 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ6 : δ ≤ d6 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ7 : δ ≤ d7 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ8 : δ ≤ d8 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hs1 : s0 + δ ≤ 1 := by linarith
    refine ⟨δ, hδp, hs1, ?_⟩
    have hm0 : s0 ∈ Icc (0 : ℝ) 1 := ⟨hs0.1, hs0.2.le⟩
    have hm1 : s0 + δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs0.1], hs1⟩
    have hev : ∀ d : ℝ, δ ≤ d → ∀ t ∈ ({s0, s0 + δ} : Set ℝ), t ∈ Icc s0 (s0 + d) := fun d hd t ht => by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, by linarith⟩
      · exact ⟨by linarith, by linarith⟩
    have hc := fun (u : ℝ) (hu : u ∈ ({s0, s0 + δ} : Set ℝ)) =>
      hγ_mem u (by rcases hu with rfl | rfl <;> assumption)
    have hle_lp : |F (γ s0) - F (γ (s0 + δ))| ≤ lp p (γ s0) (γ (s0 + δ)) := by
      apply hlocal
      have g1a : (γ s0).1.val ≤ a1 ∧ (γ (s0 + δ)).1.val ≤ a1 ∨
          a1 ≤ (γ s0).1.val ∧ a1 ≤ (γ (s0 + δ)).1.val := by
        rcases h1a with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d1 hδ1 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d1 hδ1 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d1 hδ1 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d1 hδ1 (s0 + δ) (Or.inr rfl))⟩
      have g1b : (γ s0).1.val ≤ b1 ∧ (γ (s0 + δ)).1.val ≤ b1 ∨
          b1 ≤ (γ s0).1.val ∧ b1 ≤ (γ (s0 + δ)).1.val := by
        rcases h1b with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d2 hδ2 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d2 hδ2 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d2 hδ2 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d2 hδ2 (s0 + δ) (Or.inr rfl))⟩
      have g1c : (γ s0).1.val ≤ a2 ∧ (γ (s0 + δ)).1.val ≤ a2 ∨
          a2 ≤ (γ s0).1.val ∧ a2 ≤ (γ (s0 + δ)).1.val := by
        rcases h1c with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d3 hδ3 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d3 hδ3 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d3 hδ3 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d3 hδ3 (s0 + δ) (Or.inr rfl))⟩
      have g1d : (γ s0).1.val ≤ b2 ∧ (γ (s0 + δ)).1.val ≤ b2 ∨
          b2 ≤ (γ s0).1.val ∧ b2 ≤ (γ (s0 + δ)).1.val := by
        rcases h1d with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d4 hδ4 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d4 hδ4 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).1 ▸ h s0 (hev d4 hδ4 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).1 ▸ h (s0 + δ) (hev d4 hδ4 (s0 + δ) (Or.inr rfl))⟩
      have g2a : (γ s0).2.val ≤ a1 ∧ (γ (s0 + δ)).2.val ≤ a1 ∨
          a1 ≤ (γ s0).2.val ∧ a1 ≤ (γ (s0 + δ)).2.val := by
        rcases h2a with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d5 hδ5 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d5 hδ5 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d5 hδ5 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d5 hδ5 (s0 + δ) (Or.inr rfl))⟩
      have g2b : (γ s0).2.val ≤ b1 ∧ (γ (s0 + δ)).2.val ≤ b1 ∨
          b1 ≤ (γ s0).2.val ∧ b1 ≤ (γ (s0 + δ)).2.val := by
        rcases h2b with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d6 hδ6 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d6 hδ6 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d6 hδ6 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d6 hδ6 (s0 + δ) (Or.inr rfl))⟩
      have g2c : (γ s0).2.val ≤ a2 ∧ (γ (s0 + δ)).2.val ≤ a2 ∨
          a2 ≤ (γ s0).2.val ∧ a2 ≤ (γ (s0 + δ)).2.val := by
        rcases h2c with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d7 hδ7 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d7 hδ7 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d7 hδ7 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d7 hδ7 (s0 + δ) (Or.inr rfl))⟩
      have g2d : (γ s0).2.val ≤ b2 ∧ (γ (s0 + δ)).2.val ≤ b2 ∨
          b2 ≤ (γ s0).2.val ∧ b2 ≤ (γ (s0 + δ)).2.val := by
        rcases h2d with h | h
        · left; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d8 hδ8 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d8 hδ8 (s0 + δ) (Or.inr rfl))⟩
        · right; exact ⟨(hc s0 (Or.inl rfl)).2 ▸ h s0 (hev d8 hδ8 s0 (Or.inl rfl)),
            (hc (s0 + δ) (Or.inr rfl)).2 ▸ h (s0 + δ) (hev d8 hδ8 (s0 + δ) (Or.inr rfl))⟩
      rcases g1a with ⟨h1al, h1ar⟩ | ⟨h1al, h1ar⟩
      · right; right
        exact ⟨Or.inl h1al, Or.inl (by linarith), Or.inl h1ar, Or.inl (by linarith)⟩
      · rcases g1b with ⟨h1bl, h1br⟩ | ⟨h1bl, h1br⟩
        · rcases g2a with ⟨h2al, h2ar⟩ | ⟨h2al, h2ar⟩
          · right; right
            exact ⟨Or.inr (Or.inr (Or.inl h2al)), Or.inl (by linarith),
              Or.inr (Or.inr (Or.inl h2ar)), Or.inl (by linarith)⟩
          · rcases g2b with ⟨h2bl, h2br⟩ | ⟨h2bl, h2br⟩
            · left; exact ⟨h1al, h1bl, h2al, h2bl, h1ar, h1br, h2ar, h2br⟩
            · right; right
              exact ⟨Or.inr (Or.inr (Or.inr h2bl)), Or.inl (by linarith),
                Or.inr (Or.inr (Or.inr h2br)), Or.inl (by linarith)⟩
        · rcases g1c with ⟨h1cl, h1cr⟩ | ⟨h1cl, h1cr⟩
          · right; right
            exact ⟨Or.inr (Or.inl h1bl), Or.inl h1cl, Or.inr (Or.inl h1br), Or.inl h1cr⟩
          · rcases g1d with ⟨h1dl, h1dr⟩ | ⟨h1dl, h1dr⟩
            · rcases g2c with ⟨h2cl, h2cr⟩ | ⟨h2cl, h2cr⟩
              · right; right
                exact ⟨Or.inr (Or.inl h1bl), Or.inr (Or.inr (Or.inl h2cl)),
                  Or.inr (Or.inl h1br), Or.inr (Or.inr (Or.inl h2cr))⟩
              · rcases g2d with ⟨h2dl, h2dr⟩ | ⟨h2dl, h2dr⟩
                · right; left; exact ⟨h1cl, h1dl, h2cl, h2dl, h1cr, h1dr, h2cr, h2dr⟩
                · right; right
                  exact ⟨Or.inr (Or.inl h1bl), Or.inr (Or.inr (Or.inr h2dl)),
                    Or.inr (Or.inl h1br), Or.inr (Or.inr (Or.inr h2dr))⟩
            · right; right
              exact ⟨Or.inr (Or.inl h1bl), Or.inr (Or.inl h1dl),
                Or.inr (Or.inl h1br), Or.inr (Or.inl h1dr)⟩
    rw [abs_sub_comm] at hle_lp
    have hseg := hlp_seg s0 (s0 + δ) hm0 hm1 (by linarith)
    simpa only [φ, add_sub_cancel_left] using hle_lp.trans hseg.le
  have hbound : ∀ ε > 0, |φ 1 - φ 0| ≤ (lp p x y + ε) * 1 := by
    intro ε hε
    let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | |φ t - φ 0| ≤ (lp p x y + ε) * t}
    have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simp⟩
    have hS_bdd : BddAbove S := ⟨1, fun t ht => ht.1.2⟩
    let s0 := sSup S
    have hs0_ge : 0 ≤ s0 := le_csSup hS_bdd h0S
    have hs0_le : s0 ≤ 1 := csSup_le ⟨0, h0S⟩ fun t ht => ht.1.2
    have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_le ((hφ_cont.sub continuous_const).abs)
        (continuous_const.mul continuous_id))
    have hs0_mem : s0 ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
    have hs0_eq : s0 = 1 := by
      by_contra hne
      have hlt : s0 < 1 := lt_of_le_of_ne hs0_le hne
      obtain ⟨δ, hδp, hδ1, hδlip⟩ := hstep s0 ⟨hs0_ge, hlt⟩
      have hmem' : s0 + δ ∈ S := by
        refine ⟨⟨by linarith, hδ1⟩, ?_⟩
        have htri := abs_sub_le (φ (s0 + δ)) (φ s0) (φ 0)
        nlinarith [hs0_mem.2]
      have hle := le_csSup hS_bdd hmem'
      linarith
    rw [← hs0_eq]
    exact hs0_mem.2
  have hfinal : |φ 1 - φ 0| ≤ lp p x y := by
    by_contra hgt
    push Not at hgt
    have h := hbound ((|φ 1 - φ 0| - lp p x y) / 2) (by linarith)
    linarith
  simpa only [φ, hγ0, hγ1, abs_sub_comm] using hfinal

private lemma spaceable_sharpClass (p : ℝ) (hp : 1 ≤ p) : Spaceable (sharpClass p) := by
  have hp0 : 0 < p := by linarith
  let qtrPt : UnitI := ⟨1 / 4, by norm_num, by norm_num⟩
  let K : Set CDF :=
    {F | Copula F ∧ Lip p F ∧ F (halfPt, halfPt) - F (qtrPt, qtrPt) = (2 : ℝ) ^ (p⁻¹ - 2)}
  refine ⟨K, ?_, ?_, ?_, fun n => patch2 0 (1 / 2) (segA n) (segB n) (copulaHp hp) (copulaHp hp),
    ?_, ?_⟩
  · have hLip : IsClosed {F : CDF | Lip p F} := by
      simp only [Lip, Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_le (((continuous_eval_pt x).sub (continuous_eval_pt y)).abs) continuous_const
    have hEq : IsClosed {F : CDF | F (halfPt, halfPt) - F (qtrPt, qtrPt) = (2 : ℝ) ^ (p⁻¹ - 2)} :=
      isClosed_eq ((continuous_eval_pt (halfPt, halfPt)).sub
        (continuous_eval_pt (qtrPt, qtrPt))) continuous_const
    exact isClosed_copula.inter (hLip.inter hEq)
  · intro F hF G hG a b ha hb hab
    refine ⟨convex_copula hF.1 hG.1 ha hb hab, ?_, ?_⟩
    · intro x y
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      calc |a * F x + b * G x - (a * F y + b * G y)|
          = |a * (F x - F y) + b * (G x - G y)| := by ring_nf
        _ ≤ |a * (F x - F y)| + |b * (G x - G y)| := abs_add_le _ _
        _ = a * |F x - F y| + b * |G x - G y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * lp p x y + b * lp p x y := add_le_add
            (mul_le_mul_of_nonneg_left (hF.2.1 x y) ha) (mul_le_mul_of_nonneg_left (hG.2.1 x y) hb)
        _ = lp p x y := by rw [← add_mul, hab, one_mul]
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      have h1 : a * F (halfPt, halfPt) + b * G (halfPt, halfPt) -
          (a * F (qtrPt, qtrPt) + b * G (qtrPt, qtrPt)) =
          a * (F (halfPt, halfPt) - F (qtrPt, qtrPt)) +
          b * (G (halfPt, halfPt) - G (qtrPt, qtrPt)) := by ring
      rw [h1, hF.2.2, hG.2.2, ← add_mul, hab, one_mul]
  · intro F hF
    refine ⟨hF.1, hF.2.1, ?_, ?_⟩
    · intro q hq hLipq
      have hq0 : 0 < q := by linarith
      have h := hLipq (halfPt, halfPt) (qtrPt, qtrPt)
      rw [hF.2.2, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at h
      have hlpq : lp q (halfPt, halfPt) (qtrPt, qtrPt) = (2 : ℝ) ^ (q⁻¹ - 2) := by
        simp only [lp, halfPt, qtrPt]
        rw [show |(1 / 2 : ℝ) - 1 / 4| = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
          ← two_mul, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) * (2 : ℝ) ^ (-2 * q) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-2 * q) by
            rw [Real.rpow_one],
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        field_simp [hq0.ne']
        ring
      rw [hlpq] at h
      have hlt : (2 : ℝ) ^ (q⁻¹ - 2) < (2 : ℝ) ^ (p⁻¹ - 2) := by
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        have : q⁻¹ < p⁻¹ := inv_strictAnti₀ hp0 hq
        linarith
      linarith
    · intro hInf
      have h := hInf (halfPt, halfPt) (qtrPt, qtrPt)
      rw [hF.2.2, abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)] at h
      have hmax : max |(halfPt : ℝ) - qtrPt| |(halfPt : ℝ) - qtrPt| = (2 : ℝ) ^ (-2 : ℝ) := by
        simp only [halfPt, qtrPt]; norm_num
      rw [hmax] at h
      have hlt : (2 : ℝ) ^ (-2 : ℝ) < (2 : ℝ) ^ (p⁻¹ - 2) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [inv_pos.2 hp0])
      linarith
  · apply linearIndependent_patch2 (copula_Hp hp) (copula_Hp hp)
    rw [copulaHp_half_val hp]
    have hgt : (1 / 2 : ℝ) < (2 : ℝ) ^ (p⁻¹ - 1) := by
      have : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      rw [this]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [inv_pos.2 hp0])
    linarith
  · intro n
    have hb := seg_bounds n
    refine ⟨copula_patch2 le_rfl (by norm_num) hb.1 hb.2.1 hb.2.2.le (copula_Hp hp) (copula_Hp hp),
      lip_patch2 hp (by norm_num) hb.1 hb.2.1 (copula_Hp hp) (copula_Hp hp) (lip_Hp hp) (lip_Hp hp), ?_⟩
    have hhalf : patch2 0 (1 / 2) (segA n) (segB n) (copulaHp hp) (copulaHp hp) (halfPt, halfPt) = 1 / 2 := by
      rw [patch2_eval_box1 (by norm_num) hb.1 hb.2.1 (copula_Hp hp) (halfPt, halfPt)
        ⟨by simp [halfPt], by simp [halfPt]⟩ ⟨by simp [halfPt], by simp [halfPt]⟩]
      have hcr : clip 0 (1 / 2 - 0) halfPt = right :=
        clip_eq_right (by norm_num) (by simp [halfPt])
      rw [hcr, ((copula_Hp hp).2.1 right).1]
      simp [right]
    have hqtr : patch2 0 (1 / 2) (segA n) (segB n) (copulaHp hp) (copulaHp hp) (qtrPt, qtrPt) =
        (1 / 2) * (1 - (2 : ℝ) ^ (p⁻¹ - 1)) := by
      rw [patch2_eval_box1 (by norm_num) hb.1 hb.2.1 (copula_Hp hp) (qtrPt, qtrPt)
        ⟨by simp [qtrPt], by simp [qtrPt]; norm_num⟩ ⟨by simp [qtrPt], by simp [qtrPt]; norm_num⟩]
      have hch : clip 0 (1 / 2 - 0) qtrPt = halfPt := by
        apply Subtype.ext
        rw [clip_val_mem (by norm_num) (by simp [qtrPt]) (by simp [qtrPt]; norm_num)]
        simp [qtrPt, halfPt]; norm_num
      rw [hch, copulaHp_half_val hp]
      ring
    rw [hhalf, hqtr]
    have hpow : (1 / 2 : ℝ) * (2 : ℝ) ^ (p⁻¹ - 1) = (2 : ℝ) ^ (p⁻¹ - 2) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    linarith

/-! ### Part 1: Fixed point of `transform r (r / 2)` and Hausdorff dimension spaceability -/

private lemma copula_transform {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {F : CDF} (hF : Copula F) : Copula (transform r (r / 2) F) := by
  have hmid : 0 < 1 - 2 * r := by linarith
  have hsum_clip : ∀ x : UnitI,
      r * (low r x).val + (1 - 2 * r) * (mid r x).val + r * (high r x).val = x.val := by
    intro x
    simp only [low, mid, high]
    rcases le_total x.val r with h1 | h1
    · rw [clip_val_mem hr0 x.2.1 (by linarith), clip_eq_left hmid h1,
        clip_eq_left hr0 (by linarith)]
      simp only [left, mul_zero, add_zero, sub_zero]
      field_simp [hr0.ne']
    · rcases le_total x.val (1 - r) with h2 | h2
      · rw [clip_eq_right (l := 0) hr0 (by linarith), clip_val_mem hmid h1 (by linarith),
          clip_eq_left (l := 1 - r) hr0 h2]
        simp only [right, left, mul_one, mul_zero, add_zero]
        rw [mul_div_cancel₀ _ hmid.ne']
        ring
      · rw [clip_eq_right (l := 0) hr0 (by linarith), clip_eq_right (l := r) hmid (by linarith),
          clip_val_mem (l := 1 - r) hr0 h2 (by linarith [x.2.2])]
        simp only [right, mul_one]
        field_simp [hr0.ne']
        ring
  have hl_low : low r left = left := clip_eq_left hr0 le_rfl
  have hl_mid : mid r left = left := clip_eq_left hmid hr0.le
  have hl_high : high r left = left := clip_eq_left hr0 (by change (0 : ℝ) ≤ 1 - r; linarith)
  have hr_low : low r right = right := clip_eq_right hr0 (by change 0 + r ≤ 1; linarith)
  have hr_mid : mid r right = right := clip_eq_right hmid (by change r + (1 - 2 * r) ≤ 1; linarith)
  have hr_high : high r right = right := clip_eq_right hr0 (by change (1 - r) + r ≤ 1; linarith)
  refine ⟨fun x => ⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩, fun a b c d hab hcd => ?_⟩
  · simp only [transform, ContinuousMap.coe_mk, hl_low, hl_mid, hl_high, (hF.1 _).1, mul_zero, add_zero]
  · simp only [transform, ContinuousMap.coe_mk, hl_low, hl_mid, hl_high, (hF.1 _).2, mul_zero, add_zero]
  · simp only [transform, ContinuousMap.coe_mk, hr_low, hr_mid, hr_high, (hF.2.1 _).1]
    linarith [hsum_clip x]
  · simp only [transform, ContinuousMap.coe_mk, hr_low, hr_mid, hr_high, (hF.2.1 _).2]
    linarith [hsum_clip x]
  · simp only [transform, ContinuousMap.coe_mk]
    have h1 := hF.2.2 (low r a) (low r b) (low r c) (low r d) (clip_mono hr0 hab) (clip_mono hr0 hcd)
    have h12 := hF.2.2 (low r a) (low r b) (high r c) (high r d) (clip_mono hr0 hab) (clip_mono hr0 hcd)
    have h3 := hF.2.2 (mid r a) (mid r b) (mid r c) (mid r d) (clip_mono hmid hab) (clip_mono hmid hcd)
    have h21 := hF.2.2 (high r a) (high r b) (low r c) (low r d) (clip_mono hr0 hab) (clip_mono hr0 hcd)
    have h22 := hF.2.2 (high r a) (high r b) (high r c) (high r d) (clip_mono hr0 hab) (clip_mono hr0 hcd)
    nlinarith

private lemma transform_dist_le {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2)
    {F G : CDF} (hF : Copula F) (hG : Copula G) :
    dist (transform r (r / 2) F) (transform r (r / 2) G) ≤
      max (r / 2) (1 - 2 * r) * dist F G := by
  have hmid : 0 < 1 - 2 * r := by linarith
  have hK : 0 ≤ max (r / 2) (1 - 2 * r) := le_max_of_le_left (by linarith)
  rw [dist_eq_norm, ContinuousMap.norm_le _ (mul_nonneg hK dist_nonneg)]
  intro x
  have hle : ∀ u : Square, |F u - G u| ≤ dist F G := fun u => by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := F) (g := G) u
  have hsub : |(transform r (r / 2) F - transform r (r / 2) G) x| =
      |transform r (r / 2) F x - transform r (r / 2) G x| := rfl
  rw [Real.norm_eq_abs, hsub]
  simp only [transform, ContinuousMap.coe_mk]
  have hdiff_zero : ∀ u : Square, (u.1 = left ∨ u.1 = right ∨ u.2 = left ∨ u.2 = right) →
      F u - G u = 0 := fun u hu => sub_eq_zero.2 (copula_eq_on_boundary hF hG u hu)
  have hK1 : r / 2 ≤ max (r / 2) (1 - 2 * r) := le_max_left _ _
  have hK2 : 1 - 2 * r ≤ max (r / 2) (1 - 2 * r) := le_max_right _ _
  have hr2 : r - r / 2 = r / 2 := by ring
  rw [hr2]
  have hreg : ∀ t : UnitI,
      (mid r t = left ∧ high r t = left) ∨
      (low r t = right ∧ high r t = left) ∨
      (low r t = right ∧ mid r t = right) := fun t => by
    rcases le_total t.val r with h1 | h1
    · exact Or.inl ⟨clip_eq_left hmid h1, clip_eq_left hr0 (by linarith)⟩
    · rcases le_total t.val (1 - r) with h2 | h2
      · exact Or.inr (Or.inl ⟨clip_eq_right hr0 (by linarith), clip_eq_left hr0 h2⟩)
      · exact Or.inr (Or.inr ⟨clip_eq_right hr0 (by linarith), clip_eq_right hmid (by linarith)⟩)
  have hstep : ∀ (a b c d e : ℝ),
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∨
      (b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ |a| ≤ max (r / 2) (1 - 2 * r) * dist F G) ∨
      (a = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ |b| ≤ max (r / 2) (1 - 2 * r) * dist F G) ∨
      (a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0 ∧ |c| ≤ max (r / 2) (1 - 2 * r) * dist F G) ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 ∧ |d| ≤ max (r / 2) (1 - 2 * r) * dist F G) ∨
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ |e| ≤ max (r / 2) (1 - 2 * r) * dist F G) →
      |a + b + c + d + e| ≤ max (r / 2) (1 - 2 * r) * dist F G := by
    rintro a b c d e (⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, h⟩ |
      ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩ |
      ⟨rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, h⟩) <;>
    · simp only [add_zero, zero_add, abs_zero]
      first | exact mul_nonneg hK dist_nonneg | exact h
  have hrearr :
      r / 2 * F (low r x.1, low r x.2) + r / 2 * F (low r x.1, high r x.2) +
        (1 - 2 * r) * F (mid r x.1, mid r x.2) + r / 2 * F (high r x.1, low r x.2) +
        r / 2 * F (high r x.1, high r x.2) -
      (r / 2 * G (low r x.1, low r x.2) + r / 2 * G (low r x.1, high r x.2) +
        (1 - 2 * r) * G (mid r x.1, mid r x.2) + r / 2 * G (high r x.1, low r x.2) +
        r / 2 * G (high r x.1, high r x.2)) =
      r / 2 * (F (low r x.1, low r x.2) - G (low r x.1, low r x.2)) +
      r / 2 * (F (low r x.1, high r x.2) - G (low r x.1, high r x.2)) +
      (1 - 2 * r) * (F (mid r x.1, mid r x.2) - G (mid r x.1, mid r x.2)) +
      r / 2 * (F (high r x.1, low r x.2) - G (high r x.1, low r x.2)) +
      r / 2 * (F (high r x.1, high r x.2) - G (high r x.1, high r x.2)) := by ring
  rw [hrearr]
  apply hstep
  have hbd_r : ∀ u, |r / 2 * (F u - G u)| ≤ max (r / 2) (1 - 2 * r) * dist F G := fun u => by
    rw [abs_mul, abs_of_pos (half_pos hr0)]
    calc r / 2 * |F u - G u| ≤ r / 2 * dist F G := mul_le_mul_of_nonneg_left (hle u) (by linarith)
      _ ≤ max (r / 2) (1 - 2 * r) * dist F G := mul_le_mul_of_nonneg_right hK1 dist_nonneg
  have hbd_m : ∀ u, |(1 - 2 * r) * (F u - G u)| ≤ max (r / 2) (1 - 2 * r) * dist F G := fun u => by
    rw [abs_mul, abs_of_pos hmid]
    calc (1 - 2 * r) * |F u - G u| ≤ (1 - 2 * r) * dist F G := mul_le_mul_of_nonneg_left (hle u) hmid.le
      _ ≤ max (r / 2) (1 - 2 * r) * dist F G := mul_le_mul_of_nonneg_right hK2 dist_nonneg
  rcases hreg x.1 with ⟨hm1, hh1⟩ | ⟨hl1, hh1⟩ | ⟨hl1, hm1⟩ <;>
  rcases hreg x.2 with ⟨hm2, hh2⟩ | ⟨hl2, hh2⟩ | ⟨hl2, hm2⟩
  · right; left
    refine ⟨?_, ?_, ?_, ?_, hbd_r _⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hm1, hh1, hm2, hh2]
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hm1, hh1, hl2, hh2]
  · right; right; left
    refine ⟨?_, ?_, ?_, ?_, hbd_r _⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hm1, hh1, hl2, hm2]
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hl1, hh1, hm2, hh2]
  · right; right; right; left
    refine ⟨?_, ?_, ?_, ?_, hbd_m _⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hl1, hh1, hl2, hh2]
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hl1, hh1, hl2, hm2]
  · right; right; right; right; left
    refine ⟨?_, ?_, ?_, ?_, hbd_r _⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hl1, hm1, hm2, hh2]
  · left
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hl1, hm1, hl2, hh2]
  · right; right; right; right; right
    refine ⟨?_, ?_, ?_, ?_, hbd_r _⟩ <;>
    · rw [hdiff_zero, mul_zero]; simp [hl1, hm1, hl2, hm2]

private lemma exists_fixedPoint_transform {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∃ F0 : CDF, Copula F0 ∧ transform r (r / 2) F0 = F0 := by
  let S : Set CDF := {F | Copula F}
  have hS_comp : IsComplete S := isClosed_copula.isComplete
  have hmaps : MapsTo (transform r (r / 2)) S S := fun F hF => copula_transform hr0 hr1 hF
  let K : NNReal := ⟨max (r / 2) (1 - 2 * r), le_max_of_le_left (by linarith)⟩
  have hKlt : K < 1 := by
    change max (r / 2) (1 - 2 * r) < 1
    exact max_lt (by linarith) (by linarith)
  have hcontr : ContractingWith K (hmaps.restrict (transform r (r / 2)) S S) := by
    refine ⟨hKlt, LipschitzWith.of_dist_le_mul fun F G => ?_⟩
    exact transform_dist_le hr0 hr1 F.2 G.2
  obtain ⟨F0, hF0, hfix, -, -⟩ :=
    hcontr.exists_fixedPoint' hS_comp hmaps copula_M (edist_ne_top _ _)
  exact ⟨F0, hF0, hfix⟩

private lemma one_le_dimH_copulaSupport {F : CDF} (hF : Copula F) :
    (1 : ENNReal) ≤ dimH (copulaSupport F) := by
  let proj : Square → ℝ := fun x => x.1.val
  have hLip : LipschitzWith 1 proj := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, proj]
    exact le_trans (le_max_left _ _) le_rfl
  have hsurj : Icc (0 : ℝ) 1 ⊆ proj '' copulaSupport F := by
    intro u hu
    let uPt : UnitI := ⟨u, hu⟩
    suffices ∃ v : UnitI, (uPt, v) ∈ copulaSupport F by
      rcases this with ⟨v, hv⟩
      exact ⟨(uPt, v), hv, rfl⟩
    by_contra hnone
    push Not at hnone
    have hex : ∀ v : UnitI, ∃ t : ℝ, ∃ ht : 0 < t,
        rectangleMass (lower uPt t ht, lower v t ht) (upper uPt t ht, upper v t ht) F = 0 := by
      intro v
      have hv := hnone v
      unfold copulaSupport at hv
      simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hv
      rcases hv with ⟨t, ht, hle⟩
      have hge := copula_mass_nonneg hF (show lower uPt t ht ≤ upper uPt t ht by
        change max 0 (u - t) ≤ min 1 (u + t)
        exact le_min (max_le zero_le_one (by linarith [hu.2])) (max_le (by linarith [hu.1]) (by linarith)))
        (show lower v t ht ≤ upper v t ht by
        change max 0 (v.val - t) ≤ min 1 (v.val + t)
        exact le_min (max_le zero_le_one (by linarith [v.2.2])) (max_le (by linarith [v.2.1]) (by linarith)))
      exact ⟨t, ht, le_antisymm hle hge⟩
    choose tv htv hmass using hex
    let U : UnitI → Set UnitI := fun v => {w | v.val - tv v < w.val ∧ w.val < v.val + tv v}
    have hUopen : ∀ v, IsOpen (U v) := fun v => by
      have : U v = Subtype.val ⁻¹' Ioo (v.val - tv v) (v.val + tv v) := rfl
      rw [this]
      exact isOpen_Ioo.preimage continuous_subtype_val
    have hUcov : (univ : Set UnitI) ⊆ ⋃ v : UnitI, U v := fun w _ =>
      mem_iUnion.2 ⟨w, by simp [U, htv w]⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen hUcov
    have hsne : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hmem := hs (mem_univ left)
      simp [hempty] at hmem
    let tmin : ℝ := s.inf' hsne tv
    have htmin : 0 < tmin := (Finset.lt_inf'_iff hsne).2 fun v _ => htv v
    let a : UnitI := lower uPt tmin htmin
    let b : UnitI := upper uPt tmin htmin
    have hab : a < b := by
      change max 0 (u - tmin) < min 1 (u + tmin)
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      refine ⟨⟨by norm_num, by linarith [hu.2]⟩, ⟨by linarith [hu.1], by linarith⟩⟩
    let g : UnitI → ℝ := fun y => F (b, y) - F (a, y)
    have hg_loc : IsLocallyConstant g := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      have hy := hs (mem_univ y)
      simp only [mem_iUnion, exists_prop] at hy
      rcases hy with ⟨v, hvs, hyv⟩
      filter_upwards [(hUopen v).mem_nhds hyv] with w hw
      have htv_ge : tmin ≤ tv v := Finset.inf'_le tv hvs
      have ha_ge : lower uPt (tv v) (htv v) ≤ a := by
        change max 0 (u - tv v) ≤ max 0 (u - tmin)
        exact max_le_max_left 0 (by linarith)
      have hb_le : b ≤ upper uPt (tv v) (htv v) := by
        change min 1 (u + tmin) ≤ min 1 (u + tv v)
        exact min_le_min_left 1 (by linarith)
      have hw_lo : lower v (tv v) (htv v) ≤ w := max_le w.2.1 hw.1.le
      have hw_hi : w ≤ upper v (tv v) (htv v) := le_min w.2.2 hw.2.le
      have hy_lo : lower v (tv v) (htv v) ≤ y := max_le y.2.1 hyv.1.le
      have hy_hi : y ≤ upper v (tv v) (htv v) := le_min y.2.2 hyv.2.le
      rcases le_total w y with hwy | hyw
      · have hle := copula_mass_mono hF ha_ge hab.le hb_le hw_lo hwy hy_hi
        have hge := copula_mass_nonneg hF hab.le hwy
        rw [hmass v] at hle
        have h0 : rectangleMass (a, w) (b, y) F = 0 := le_antisymm hle hge
        simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk] at h0
        dsimp only [g]; linarith
      · have hle := copula_mass_mono hF ha_ge hab.le hb_le hy_lo hyw hw_hi
        have hge := copula_mass_nonneg hF hab.le hyw
        rw [hmass v] at hle
        have h0 : rectangleMass (a, y) (b, w) F = 0 := le_antisymm hle hge
        simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk] at h0
        dsimp only [g]; linarith
    have : PreconnectedSpace UnitI := Subtype.preconnectedSpace isPreconnected_Icc
    have heq : g right = g left := hg_loc.apply_eq_of_preconnectedSpace right left
    simp only [g, (hF.1 _).2, (hF.2.1 _).2, sub_self] at heq
    have hab' : a.val < b.val := hab
    linarith
  have hdimI : dimH (Icc (0 : ℝ) 1) = 1 := by
    have hne : (interior (Icc (0 : ℝ) 1)).Nonempty :=
      ⟨1 / 2, by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
    simpa using Real.dimH_of_nonempty_interior hne
  calc (1 : ENNReal) = dimH (Icc (0 : ℝ) 1) := hdimI.symm
    _ ≤ dimH (proj '' copulaSupport F) := dimH_mono hsurj
    _ ≤ dimH (copulaSupport F) := hLip.dimH_image_le _

private noncomputable def scaleHalf (x : Square) : Square :=
  (⟨x.1.val / 2, by linarith [x.1.2.1], by linarith [x.1.2.2]⟩,
   ⟨x.2.val / 2, by linarith [x.2.2.1], by linarith [x.2.2.2]⟩)

private lemma dimH_scaleHalf (s : Set Square) : dimH (scaleHalf '' s) = dimH s := by
  have hLip : LipschitzWith 1 scaleHalf := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, scaleHalf]
    have h1 : |x.1.val / 2 - y.1.val / 2| ≤ |x.1.val - y.1.val| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (x.1.val - y.1.val)]
    have h2 : |x.2.val / 2 - y.2.val / 2| ≤ |x.2.val - y.2.val| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg (x.2.val - y.2.val)]
    exact max_le_max h1 h2
  have hAnti : AntilipschitzWith 2 scaleHalf := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    simp only [NNReal.coe_ofNat, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, scaleHalf]
    have h1 : |x.1.val - y.1.val| = 2 * |x.1.val / 2 - y.1.val / 2| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have h2 : |x.2.val - y.2.val| = 2 * |x.2.val / 2 - y.2.val / 2| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [h1, h2, ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  exact le_antisymm (hLip.dimH_image_le s) (hAnti.le_dimH_image s)

private def diagUpper : Set Square :=
  {x | (1 / 2 : ℝ) ≤ x.1.val ∧ x.1.val = x.2.val}

private def antiSeg (n : ℕ) : Set Square :=
  {x | segA n ≤ x.1.val ∧ x.1.val ≤ segB n ∧ x.1.val + x.2.val = segA n + segB n}

private def thinSupport : Set Square :=
  diagUpper ∪ ⋃ n : ℕ, antiSeg n

private def leftBox : Set Square :=
  {x | x.1.val ≤ 1 / 2 ∧ x.2.val ≤ 1 / 2}

private lemma dimH_le_one_of_lip_Icc {s : Set Square} {f : ℝ → Square} {C : NNReal}
    (hLip : LipschitzWith C f) (hsub : s ⊆ f '' Icc (0 : ℝ) 1) : dimH s ≤ 1 := by
  have hdimI : dimH (Icc (0 : ℝ) 1) = 1 := by
    have hne : (interior (Icc (0 : ℝ) 1)).Nonempty :=
      ⟨1 / 2, by rw [interior_Icc]; exact ⟨by norm_num, by norm_num⟩⟩
    simpa using Real.dimH_of_nonempty_interior hne
  calc dimH s ≤ dimH (f '' Icc (0 : ℝ) 1) := dimH_mono hsub
    _ ≤ dimH (Icc (0 : ℝ) 1) := hLip.dimH_image_le _
    _ = 1 := hdimI

private lemma dimH_thinSupport_le_one : dimH thinSupport ≤ 1 := by
  have hdiag : dimH diagUpper ≤ 1 := by
    let f : ℝ → Square := fun t =>
      (⟨min 1 (max 0 t), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
       ⟨min 1 (max 0 t), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
    apply dimH_le_one_of_lip_Icc (f := f) (C := 1)
    · refine LipschitzWith.of_dist_le_mul fun s t => ?_
      simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, f, max_self]
      exact abs_clamp01_sub_le s t
    · intro x hx
      refine ⟨x.1.val, x.1.2, ?_⟩
      apply Prod.ext <;> apply Subtype.ext <;>
        simp only [f, max_eq_right x.1.2.1, min_eq_right x.1.2.2]
      exact hx.2
  have hanti : ∀ n : ℕ, dimH (antiSeg n) ≤ 1 := fun n => by
    let f : ℝ → Square := fun t =>
      (⟨min 1 (max 0 t), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩,
       ⟨min 1 (max 0 (segA n + segB n - t)), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
    apply dimH_le_one_of_lip_Icc (f := f) (C := 1)
    · refine LipschitzWith.of_dist_le_mul fun s t => ?_
      simp only [NNReal.coe_one, one_mul, Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, f]
      have h1 : |min 1 (max 0 s) - min 1 (max 0 t)| ≤ |s - t| := abs_clamp01_sub_le s t
      have h2 : |min 1 (max 0 (segA n + segB n - s)) - min 1 (max 0 (segA n + segB n - t))| ≤
          |s - t| := by
        calc _ ≤ |(segA n + segB n - s) - (segA n + segB n - t)| := abs_clamp01_sub_le _ _
          _ = |s - t| := by rw [show (segA n + segB n - s) - (segA n + segB n - t) = -(s - t) by ring, abs_neg]
      exact max_le h1 h2
    · intro x hx
      refine ⟨x.1.val, x.1.2, ?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · simp only [f, max_eq_right x.1.2.1, min_eq_right x.1.2.2]
      · have hy : segA n + segB n - x.1.val = x.2.val := by linarith [hx.2.2]
        simp only [f, hy, max_eq_right x.2.2.1, min_eq_right x.2.2.2]
  unfold thinSupport
  rw [dimH_union, dimH_iUnion]
  exact max_le hdiag (iSup_le hanti)

private lemma isClosed_leftBox_union_thin : IsClosed (leftBox ∪ thinSupport) := by
  have hleft : IsClosed leftBox :=
    (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  have hdiag : IsClosed diagUpper :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd))
  have hanti : ∀ n : ℕ, IsClosed (antiSeg n) := fun n =>
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).inter
        (isClosed_eq ((continuous_subtype_val.comp continuous_fst).add
          (continuous_subtype_val.comp continuous_snd)) continuous_const))
  have hthin : IsClosed thinSupport := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    have hnot_diag : x ∉ diagUpper := fun h => hx (Or.inl h)
    have hnot_anti : ∀ n, x ∉ antiSeg n := fun n h => hx (Or.inr (mem_iUnion.2 ⟨n, h⟩))
    have hne11 : min x.1.val x.2.val < 1 := by
      by_contra hge
      push Not at hge
      have hx1 : x.1.val = 1 := le_antisymm x.1.2.2 (le_trans hge (min_le_left _ _))
      have hx2 : x.2.val = 1 := le_antisymm x.2.2.2 (le_trans hge (min_le_right _ _))
      exact hnot_diag ⟨by linarith, by linarith⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, min x.1.val x.2.val < segA N := by
      have hpos : 0 < 1 - min x.1.val x.2.val := sub_pos.2 hne11
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, ?_⟩
      have hpow : (1 / 2 : ℝ) ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
      unfold segA; linarith
    let V1 : Set Square := {q | min q.1.val q.2.val < segA N}
    have hV1_open : IsOpen V1 :=
      isOpen_lt ((continuous_subtype_val.comp continuous_fst).min
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    let Ffin : Set Square := diagUpper ∪ ⋃ n ∈ Finset.range N, antiSeg n
    have hFfin_closed : IsClosed Ffin :=
      hdiag.union (isClosed_biUnion_finset fun n _ => hanti n)
    have hxF : x ∈ Ffinᶜ := by
      rintro (h | h)
      · exact hnot_diag h
      · simp only [mem_iUnion] at h
        rcases h with ⟨n, _, hn⟩
        exact hnot_anti n hn
    filter_upwards [(hV1_open.inter hFfin_closed.isOpen_compl).mem_nhds ⟨hN, hxF⟩] with q ⟨hq1, hq2⟩
    rintro (hd | ha)
    · exact hq2 (Or.inl hd)
    · rcases mem_iUnion.1 ha with ⟨n, hn⟩
      by_cases hlt : n < N
      · exact hq2 (Or.inr (mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨Finset.mem_range.2 hlt, hn⟩⟩))
      · have hle : segA N ≤ segA n := by
          unfold segA
          have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            (show N + 1 ≤ n + 1 by omega)
          linarith
        have hq_ge : segA n ≤ q.1.val ∧ segA n ≤ q.2.val :=
          ⟨hn.1, by linarith [hn.2.1, hn.2.2]⟩
        have : segA N ≤ min q.1.val q.2.val := le_min (le_trans hle hq_ge.1) (le_trans hle hq_ge.2)
        linarith [show min q.1.val q.2.val < segA N from hq1]
  exact hleft.union hthin

private lemma spaceable_dimH_fixedPoint {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ∃ F0 : CDF, Copula F0 ∧ transform r (r / 2) F0 = F0 ∧
      Spaceable {F | Copula F ∧ dimH (copulaSupport F) = dimH (copulaSupport F0)} := by
  obtain ⟨F0, hF0, hfix⟩ := exists_fixedPoint_transform hr0 hr1
  let boxSet : Square → Square → Set Square := fun a b =>
    {z | a.1 ≤ z.1 ∧ z.1 ≤ b.1 ∧ a.2 ≤ z.2 ∧ z.2 ≤ b.2}
  let K : Set CDF :=
    {F | Copula F ∧
      (∀ z : Square, F (scaleHalf z) = (1 / 2) * F0 z) ∧
      (∀ a b : Square, a.1 ≤ b.1 → a.2 ≤ b.2 →
        Disjoint (boxSet a b) (leftBox ∪ thinSupport) → rectangleMass a b F = 0)}
  refine ⟨F0, hF0, hfix, K, ?_, ?_, ?_,
    fun n => patch2 0 (1 / 2) (segA n) (segB n) F0 copulaW, ?_, ?_⟩
  · have hEq : IsClosed {F : CDF | ∀ z : Square, F (scaleHalf z) = (1 / 2) * F0 z} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z =>
        isClosed_eq (continuous_eval_pt (scaleHalf z)) continuous_const
    have hZero : IsClosed {F : CDF | ∀ a b : Square, a.1 ≤ b.1 → a.2 ≤ b.2 →
        Disjoint (boxSet a b) (leftBox ∪ thinSupport) → rectangleMass a b F = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_eq ((((continuous_eval_pt b).add
            (continuous_eval_pt a)).sub
            (continuous_eval_pt (a.1, b.2))).sub
            (continuous_eval_pt (b.1, a.2))) continuous_const
    exact isClosed_copula.inter (hEq.inter hZero)
  · intro F hF G hG a b ha hb hab
    refine ⟨convex_copula hF.1 hG.1 ha hb hab, fun z => ?_, fun u v huv1 huv2 hdisj => ?_⟩
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, hF.2.1 z, hG.2.1 z]
      rw [← add_mul, hab, one_mul]
    · rw [map_add, map_smul, map_smul, hF.2.2 u v huv1 huv2 hdisj, hG.2.2 u v huv1 huv2 hdisj]
      simp
  · intro F hF
    refine ⟨hF.1, le_antisymm ?_ ?_⟩
    · let vertMid : Set Square := {x | x.1.val = 1 / 2}
      let horizMid : Set Square := {x | x.2.val = 1 / 2}
      have hsub : copulaSupport F ⊆
          scaleHalf '' copulaSupport F0 ∪ thinSupport ∪ vertMid ∪ horizMid := by
        intro x hx
        by_cases hv : x.1.val = 1 / 2
        · exact Or.inl (Or.inr hv)
        by_cases hh : x.2.val = 1 / 2
        · exact Or.inr hh
        by_cases hthin : x ∈ thinSupport
        · exact Or.inl (Or.inl (Or.inr hthin))
        by_cases hleft : x ∈ leftBox
        · left; left; left
          have hx1 : x.1.val < 1 / 2 := lt_of_le_of_ne hleft.1 hv
          have hx2 : x.2.val < 1 / 2 := lt_of_le_of_ne hleft.2 hh
          let z : Square :=
            (⟨2 * x.1.val, by linarith [x.1.2.1], by linarith⟩,
             ⟨2 * x.2.val, by linarith [x.2.2.1], by linarith⟩)
          have hxz : scaleHalf z = x := by
            apply Prod.ext <;> apply Subtype.ext <;> simp [scaleHalf, z]
          refine ⟨z, ?_, hxz⟩
          intro t ht
          let t' : ℝ := min (t / 2) (min (1 / 2 - x.1.val) (1 / 2 - x.2.val))
          have ht' : 0 < t' := lt_min (half_pos ht) (lt_min (sub_pos.2 hx1) (sub_pos.2 hx2))
          have hpos := hx t' ht'
          have hlo1 : (scaleHalf (lower z.1 t ht, lower z.2 t ht)).1 ≤ lower x.1 t' ht' := by
            change max 0 (2 * x.1.val - t) / 2 ≤ max 0 (x.1.val - t')
            have : t' ≤ t / 2 := min_le_left _ _
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
            exact max_le (by linarith [le_max_left (0 : ℝ) (x.1.val - t')])
              (by linarith [le_max_right (0 : ℝ) (x.1.val - t')])
          have hlo2 : (scaleHalf (lower z.1 t ht, lower z.2 t ht)).2 ≤ lower x.2 t' ht' := by
            change max 0 (2 * x.2.val - t) / 2 ≤ max 0 (x.2.val - t')
            have : t' ≤ t / 2 := min_le_left _ _
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
            exact max_le (by linarith [le_max_left (0 : ℝ) (x.2.val - t')])
              (by linarith [le_max_right (0 : ℝ) (x.2.val - t')])
          have hhi1 : upper x.1 t' ht' ≤ (scaleHalf (upper z.1 t ht, upper z.2 t ht)).1 := by
            change min 1 (x.1.val + t') ≤ min 1 (2 * x.1.val + t) / 2
            have ht1 : t' ≤ t / 2 := min_le_left _ _
            have ht2 : t' ≤ 1 / 2 - x.1.val := le_trans (min_le_right _ _) (min_le_left _ _)
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            exact le_min (by linarith [min_le_right (1 : ℝ) (x.1.val + t')])
              (by linarith [min_le_right (1 : ℝ) (x.1.val + t')])
          have hhi2 : upper x.2 t' ht' ≤ (scaleHalf (upper z.1 t ht, upper z.2 t ht)).2 := by
            change min 1 (x.2.val + t') ≤ min 1 (2 * x.2.val + t) / 2
            have ht1 : t' ≤ t / 2 := min_le_left _ _
            have ht2 : t' ≤ 1 / 2 - x.2.val := le_trans (min_le_right _ _) (min_le_right _ _)
            rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
            exact le_min (by linarith [min_le_right (1 : ℝ) (x.2.val + t')])
              (by linarith [min_le_right (1 : ℝ) (x.2.val + t')])
          have hlu1 : lower x.1 t' ht' ≤ upper x.1 t' ht' := by
            change max 0 (x.1.val - t') ≤ min 1 (x.1.val + t')
            exact le_min (max_le zero_le_one (by linarith [x.1.2.2]))
              (max_le (by linarith [x.1.2.1]) (by linarith))
          have hlu2 : lower x.2 t' ht' ≤ upper x.2 t' ht' := by
            change max 0 (x.2.val - t') ≤ min 1 (x.2.val + t')
            exact le_min (max_le zero_le_one (by linarith [x.2.2.2]))
              (max_le (by linarith [x.2.2.1]) (by linarith))
          have hmono := copula_mass_mono hF.1 hlo1 hlu1 hhi1 hlo2 hlu2 hhi2
          have hsc : rectangleMass (scaleHalf (lower z.1 t ht, lower z.2 t ht))
              (scaleHalf (upper z.1 t ht, upper z.2 t ht)) F =
              (1 / 2) * rectangleMass (lower z.1 t ht, lower z.2 t ht)
                (upper z.1 t ht, upper z.2 t ht) F0 := by
            have h1 := hF.2.1 (upper z.1 t ht, upper z.2 t ht)
            have h2 := hF.2.1 (lower z.1 t ht, lower z.2 t ht)
            have h3 := hF.2.1 (lower z.1 t ht, upper z.2 t ht)
            have h4 := hF.2.1 (upper z.1 t ht, lower z.2 t ht)
            simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk, scaleHalf] at *
            linarith
          linarith
        · exfalso
          have hx_not : x ∈ (leftBox ∪ thinSupport)ᶜ := fun h => h.elim hleft hthin
          obtain ⟨ε, hεpos, hεball⟩ :=
            Metric.isOpen_iff.1 isClosed_leftBox_union_thin.isOpen_compl x hx_not
          let t : ℝ := ε / 2
          have ht_eq : t = ε / 2 := rfl
          have ht : 0 < t := half_pos hεpos
          have hdisj : Disjoint (boxSet (lower x.1 t ht, lower x.2 t ht)
              (upper x.1 t ht, upper x.2 t ht)) (leftBox ∪ thinSupport) := by
            rw [Set.disjoint_left]
            intro q hq
            have hqball : q ∈ Metric.ball x ε := by
              rw [Metric.mem_ball, Prod.dist_eq]
              have hd1 : dist q.1 x.1 < ε := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
                have h1 : x.1.val - t ≤ q.1.val := le_trans (le_max_right _ _) hq.1
                have h2 : q.1.val ≤ x.1.val + t := le_trans hq.2.1 (min_le_right _ _)
                constructor <;> linarith [ht_eq]
              have hd2 : dist q.2 x.2 < ε := by
                rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
                have h1 : x.2.val - t ≤ q.2.val := le_trans (le_max_right _ _) hq.2.2.1
                have h2 : q.2.val ≤ x.2.val + t := le_trans hq.2.2.2 (min_le_right _ _)
                constructor <;> linarith [ht_eq]
              exact max_lt hd1 hd2
            exact hεball hqball
          have hlu1 : lower x.1 t ht ≤ upper x.1 t ht := by
            change max 0 (x.1.val - t) ≤ min 1 (x.1.val + t)
            exact le_min (max_le zero_le_one (by linarith [x.1.2.2]))
              (max_le (by linarith [x.1.2.1]) (by linarith))
          have hlu2 : lower x.2 t ht ≤ upper x.2 t ht := by
            change max 0 (x.2.val - t) ≤ min 1 (x.2.val + t)
            exact le_min (max_le zero_le_one (by linarith [x.2.2.2]))
              (max_le (by linarith [x.2.2.1]) (by linarith))
          have hzero := hF.2.2 _ _ hlu1 hlu2 hdisj
          linarith [hx t ht]
      have hdimV : dimH vertMid ≤ 1 := by
        let f : ℝ → Square := fun t =>
          (halfPt, ⟨min 1 (max 0 t), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩)
        apply dimH_le_one_of_lip_Icc (f := f) (C := 1)
        · refine LipschitzWith.of_dist_le_mul fun s t => ?_
          simp only [NNReal.coe_one, one_mul, Prod.dist_eq, dist_self, Subtype.dist_eq,
            Real.dist_eq, f]
          exact max_le (abs_nonneg _) (abs_clamp01_sub_le s t)
        · intro x hx
          refine ⟨x.2.val, x.2.2, ?_⟩
          apply Prod.ext <;> apply Subtype.ext
          · exact hx.symm
          · simp only [f, max_eq_right x.2.2.1, min_eq_right x.2.2.2]
      have hdimH : dimH horizMid ≤ 1 := by
        let f : ℝ → Square := fun t =>
          (⟨min 1 (max 0 t), le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, halfPt)
        apply dimH_le_one_of_lip_Icc (f := f) (C := 1)
        · refine LipschitzWith.of_dist_le_mul fun s t => ?_
          simp only [NNReal.coe_one, one_mul, Prod.dist_eq, dist_self, Subtype.dist_eq,
            Real.dist_eq, f]
          exact max_le (abs_clamp01_sub_le s t) (abs_nonneg _)
        · intro x hx
          refine ⟨x.1.val, x.1.2, ?_⟩
          apply Prod.ext <;> apply Subtype.ext
          · simp only [f, max_eq_right x.1.2.1, min_eq_right x.1.2.2]
          · exact hx.symm
      have hone := one_le_dimH_copulaSupport hF0
      calc dimH (copulaSupport F)
          ≤ dimH (scaleHalf '' copulaSupport F0 ∪ thinSupport ∪ vertMid ∪ horizMid) :=
            dimH_mono hsub
        _ = max (max (max (dimH (scaleHalf '' copulaSupport F0)) (dimH thinSupport))
              (dimH vertMid)) (dimH horizMid) := by
            simp only [dimH_union]
        _ ≤ dimH (copulaSupport F0) := by
            rw [dimH_scaleHalf]
            exact max_le (max_le (max_le le_rfl (le_trans dimH_thinSupport_le_one hone))
              (le_trans hdimV hone)) (le_trans hdimH hone)
    · have hsub : scaleHalf '' copulaSupport F0 ⊆ copulaSupport F := by
        rintro _ ⟨z, hz, rfl⟩ t ht
        have hpos := hz (2 * t) (by linarith)
        have hlo1 : lower (scaleHalf z).1 t ht ≤ (scaleHalf (lower z.1 (2 * t) (by linarith),
            lower z.2 (2 * t) (by linarith))).1 := by
          change max 0 (z.1.val / 2 - t) ≤ max 0 (z.1.val - 2 * t) / 2
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          exact max_le (by linarith [le_max_left (0 : ℝ) (z.1.val - 2 * t)])
            (by linarith [le_max_right (0 : ℝ) (z.1.val - 2 * t)])
        have hlo2 : lower (scaleHalf z).2 t ht ≤ (scaleHalf (lower z.1 (2 * t) (by linarith),
            lower z.2 (2 * t) (by linarith))).2 := by
          change max 0 (z.2.val / 2 - t) ≤ max 0 (z.2.val - 2 * t) / 2
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), max_mul_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
          exact max_le (by linarith [le_max_left (0 : ℝ) (z.2.val - 2 * t)])
            (by linarith [le_max_right (0 : ℝ) (z.2.val - 2 * t)])
        have hhi1 : (scaleHalf (upper z.1 (2 * t) (by linarith),
            upper z.2 (2 * t) (by linarith))).1 ≤ upper (scaleHalf z).1 t ht := by
          change min 1 (z.1.val + 2 * t) / 2 ≤ min 1 (z.1.val / 2 + t)
          exact le_min (by linarith [min_le_left (1 : ℝ) (z.1.val + 2 * t)])
            (by linarith [min_le_right (1 : ℝ) (z.1.val + 2 * t)])
        have hhi2 : (scaleHalf (upper z.1 (2 * t) (by linarith),
            upper z.2 (2 * t) (by linarith))).2 ≤ upper (scaleHalf z).2 t ht := by
          change min 1 (z.2.val + 2 * t) / 2 ≤ min 1 (z.2.val / 2 + t)
          exact le_min (by linarith [min_le_left (1 : ℝ) (z.2.val + 2 * t)])
            (by linarith [min_le_right (1 : ℝ) (z.2.val + 2 * t)])
        have hlu1 : (scaleHalf (lower z.1 (2 * t) (by linarith), lower z.2 (2 * t) (by linarith))).1 ≤
            (scaleHalf (upper z.1 (2 * t) (by linarith), upper z.2 (2 * t) (by linarith))).1 := by
          change max 0 (z.1.val - 2 * t) / 2 ≤ min 1 (z.1.val + 2 * t) / 2
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact le_min (max_le zero_le_one (by linarith [z.1.2.2]))
            (max_le (by linarith [z.1.2.1]) (by linarith))
        have hlu2 : (scaleHalf (lower z.1 (2 * t) (by linarith), lower z.2 (2 * t) (by linarith))).2 ≤
            (scaleHalf (upper z.1 (2 * t) (by linarith), upper z.2 (2 * t) (by linarith))).2 := by
          change max 0 (z.2.val - 2 * t) / 2 ≤ min 1 (z.2.val + 2 * t) / 2
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact le_min (max_le zero_le_one (by linarith [z.2.2.2]))
            (max_le (by linarith [z.2.2.1]) (by linarith))
        have hmono := copula_mass_mono hF.1 hlo1 hlu1 hhi1 hlo2 hlu2 hhi2
        have hsc : rectangleMass (scaleHalf (lower z.1 (2 * t) (by linarith), lower z.2 (2 * t) (by linarith)))
            (scaleHalf (upper z.1 (2 * t) (by linarith), upper z.2 (2 * t) (by linarith))) F =
            (1 / 2) * rectangleMass (lower z.1 (2 * t) (by linarith), lower z.2 (2 * t) (by linarith))
              (upper z.1 (2 * t) (by linarith), upper z.2 (2 * t) (by linarith)) F0 := by
          have h1 := hF.2.1 (upper z.1 (2 * t) (by linarith), upper z.2 (2 * t) (by linarith))
          have h2 := hF.2.1 (lower z.1 (2 * t) (by linarith), lower z.2 (2 * t) (by linarith))
          have h3 := hF.2.1 (lower z.1 (2 * t) (by linarith), upper z.2 (2 * t) (by linarith))
          have h4 := hF.2.1 (upper z.1 (2 * t) (by linarith), lower z.2 (2 * t) (by linarith))
          simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk, scaleHalf] at *
          linarith
        linarith
      calc dimH (copulaSupport F0) = dimH (scaleHalf '' copulaSupport F0) := (dimH_scaleHalf _).symm
        _ ≤ dimH (copulaSupport F) := dimH_mono hsub
  · apply linearIndependent_patch2 hF0 copula_W
    change max 0 (1 / 2 + 1 / 2 - 1) < 1 / 2
    norm_num
  · intro n
    have hb := seg_bounds n
    have hw2 : 0 < segB n - segA n := sub_pos.2 hb.2.1
    refine ⟨copula_patch2 le_rfl (by norm_num) hb.1 hb.2.1 hb.2.2.le hF0 copula_W, fun z => ?_,
      fun a b hab1 hab2 hdisj => ?_⟩
    · rw [patch2_eval_box1 (by norm_num) hb.1 hb.2.1 copula_W (scaleHalf z)
        ⟨by simp [scaleHalf]; linarith [z.1.2.1], by simp [scaleHalf]; linarith [z.1.2.2]⟩
        ⟨by simp [scaleHalf]; linarith [z.2.2.1], by simp [scaleHalf]; linarith [z.2.2.2]⟩]
      have hcz1 : clip 0 (1 / 2 - 0) (scaleHalf z).1 = z.1 := by
        apply Subtype.ext
        rw [clip_val_mem (by norm_num) (by simp [scaleHalf]; linarith [z.1.2.1])
          (by simp [scaleHalf]; linarith [z.1.2.2])]
        simp [scaleHalf]
      have hcz2 : clip 0 (1 / 2 - 0) (scaleHalf z).2 = z.2 := by
        apply Subtype.ext
        rw [clip_val_mem (by norm_num) (by simp [scaleHalf]; linarith [z.2.2.1])
          (by simp [scaleHalf]; linarith [z.2.2.2])]
        simp [scaleHalf]
      rw [hcz1, hcz2]
      ring
    · have hbase0 : baseFn 0 (1 / 2) (segA n) (segB n) (min b.1 b.2) +
          baseFn 0 (1 / 2) (segA n) (segB n) (min a.1 a.2) -
          baseFn 0 (1 / 2) (segA n) (segB n) (min a.1 b.2) -
          baseFn 0 (1 / 2) (segA n) (segB n) (min b.1 a.2) = 0 := by
        rcases le_or_gt (max a.1.val a.2.val) (min b.1.val b.2.val) with hinter | hno
        · let t : ℝ := max a.1.val a.2.val
          have ht_le1 : t ≤ 1 / 2 := by
            by_contra hgt
            push Not at hgt
            have htmem : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_of_le_left a.1.2.1, le_trans hinter (le_trans (min_le_left _ _) b.1.2.2)⟩
            let pt : Square := (⟨t, htmem⟩, ⟨t, htmem⟩)
            have hpt_box : pt ∈ boxSet a b :=
              ⟨le_max_left _ _, le_trans hinter (min_le_left _ _),
               le_max_right _ _, le_trans hinter (min_le_right _ _)⟩
            have hpt_diag : pt ∈ leftBox ∪ thinSupport :=
              Or.inr (Or.inl ⟨hgt.le, rfl⟩)
            exact Set.disjoint_left.1 hdisj hpt_box hpt_diag
          have ht_hi : min b.1.val b.2.val ≤ 1 / 2 := by
            by_contra hgt
            push Not at hgt
            let s : ℝ := min b.1.val b.2.val
            have hsmem : s ∈ Icc (0 : ℝ) 1 := ⟨le_min (le_trans a.1.2.1 hab1) (le_trans a.2.2.1 hab2), le_trans (min_le_left _ _) b.1.2.2⟩
            let pt : Square := (⟨s, hsmem⟩, ⟨s, hsmem⟩)
            have hpt_box : pt ∈ boxSet a b :=
              ⟨le_trans (le_max_left _ _) hinter, min_le_left _ _,
               le_trans (le_max_right _ _) hinter, min_le_right _ _⟩
            have hpt_diag : pt ∈ leftBox ∪ thinSupport :=
              Or.inr (Or.inl ⟨hgt.le, rfl⟩)
            exact Set.disjoint_left.1 hdisj hpt_box hpt_diag
          have hbase_const : ∀ u : UnitI, u.val ≤ 1 / 2 →
              baseFn 0 (1 / 2) (segA n) (segB n) u = 0 := fun u hu => by
            simp only [baseFn, mul_clip_val (by norm_num : (0 : ℝ) < 1 / 2), mul_clip_val hb.2.1]
            rw [max_eq_right u.2.1, min_eq_right hu,
              max_eq_left (show u.val ≤ segA n by linarith [hb.1]), min_eq_right hb.2.1.le]
            ring
          have ha_le : (min a.1 a.2).val ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (le_max_left _ _) ht_le1)
          have h1_le : (min a.1 b.2).val ≤ 1 / 2 := le_trans (min_le_left _ _) (le_trans (le_max_left _ _) ht_le1)
          have h2_le : (min b.1 a.2).val ≤ 1 / 2 := le_trans (min_le_right _ _) (le_trans (le_max_right _ _) ht_le1)
          rw [hbase_const _ ht_hi, hbase_const _ ha_le, hbase_const _ h1_le, hbase_const _ h2_le]
          ring
        · have hcase : b.1 ≤ a.2 ∨ b.2 ≤ a.1 := by
            have h12 : a.1.val ≤ b.1.val := hab1
            have h34 : a.2.val ≤ b.2.val := hab2
            rcases le_total a.1.val a.2.val with h1 | h1 <;> rcases le_total b.1.val b.2.val with h2 | h2
            · rw [max_eq_right h1, min_eq_left h2] at hno
              exact Or.inl hno.le
            · rw [max_eq_right h1, min_eq_right h2] at hno
              linarith
            · rw [max_eq_left h1, min_eq_left h2] at hno
              linarith
            · rw [max_eq_left h1, min_eq_right h2] at hno
              exact Or.inr hno.le
          rcases hcase with hba | hba
          · rw [min_eq_left (le_trans hba hab2), min_eq_left (le_trans hab1 hba),
              min_eq_left (le_trans (le_trans hab1 hba) hab2), min_eq_left hba]; ring
          · rw [min_eq_right (le_trans hba hab1), min_eq_right (le_trans hab2 hba),
              min_eq_right hba, min_eq_right (le_trans (le_trans hab2 hba) hab1)]; ring
      have hc1_zero : rectangleMass (clip 0 (1 / 2 - 0) a.1, clip 0 (1 / 2 - 0) a.2)
          (clip 0 (1 / 2 - 0) b.1, clip 0 (1 / 2 - 0) b.2) F0 = 0 := by
        have hnot : 1 / 2 < a.1.val ∨ 1 / 2 < a.2.val := by
          by_contra hle
          push Not at hle
          exact Set.disjoint_left.1 hdisj ⟨le_rfl, hab1, le_rfl, hab2⟩ (Or.inl hle)
        rcases hnot with ha1 | ha2
        · have hca : clip 0 (1 / 2 - 0) a.1 = right := clip_eq_right (by norm_num) (by linarith)
          have hcb : clip 0 (1 / 2 - 0) b.1 = right :=
            clip_eq_right (by norm_num) (by linarith [Subtype.coe_le_coe.2 hab1])
          rw [hca, hcb]
          simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk]; ring
        · have hca : clip 0 (1 / 2 - 0) a.2 = right := clip_eq_right (by norm_num) (by linarith)
          have hcb : clip 0 (1 / 2 - 0) b.2 = right :=
            clip_eq_right (by norm_num) (by linarith [Subtype.coe_le_coe.2 hab2])
          rw [hca, hcb]
          simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk]; ring
      have hc2_zero : rectangleMass (clip (segA n) (segB n - segA n) a.1,
          clip (segA n) (segB n - segA n) a.2)
          (clip (segA n) (segB n - segA n) b.1,
          clip (segA n) (segB n - segA n) b.2) copulaW = 0 := by
        let u1 := clip (segA n) (segB n - segA n) a.1
        let u2 := clip (segA n) (segB n - segA n) b.1
        let v1 := clip (segA n) (segB n - segA n) a.2
        let v2 := clip (segA n) (segB n - segA n) b.2
        have hno_cross : 1 ≤ u1.val + v1.val ∨ u2.val + v2.val ≤ 1 := by
          by_cases h1 : u2.val + v2.val ≤ 1
          · exact Or.inr h1
          · by_cases h2 : 1 ≤ u1.val + v1.val
            · exact Or.inl h2
            · exfalso
              have hlo : a.1.val + a.2.val < segA n + segB n := by
                by_contra hge
                push Not at hge
                have hu1_lt : u1.val < 1 := by linarith [v1.2.1]
                have hv1_lt : v1.val < 1 := by linarith [u1.2.1]
                have ha1_lt : a.1.val < segB n := by
                  by_contra h; push Not at h
                  have := clip_eq_right hw2 (by linarith : segA n + (segB n - segA n) ≤ a.1.val)
                  change (clip (segA n) (segB n - segA n) a.1).val < 1 at hu1_lt
                  rw [this] at hu1_lt; simp [right] at hu1_lt
                have ha2_lt : a.2.val < segB n := by
                  by_contra h; push Not at h
                  have := clip_eq_right hw2 (by linarith : segA n + (segB n - segA n) ≤ a.2.val)
                  change (clip (segA n) (segB n - segA n) a.2).val < 1 at hv1_lt
                  rw [this] at hv1_lt; simp [right] at hv1_lt
                have ha1_ge : segA n ≤ a.1.val := by linarith
                have ha2_ge : segA n ≤ a.2.val := by linarith
                have hu1v : u1.val = (a.1.val - segA n) / (segB n - segA n) :=
                  clip_val_mem hw2 ha1_ge (by linarith)
                have hv1v : v1.val = (a.2.val - segA n) / (segB n - segA n) :=
                  clip_val_mem hw2 ha2_ge (by linarith)
                have hsum1 : 1 ≤ u1.val + v1.val := by
                  rw [hu1v, hv1v, ← add_div, le_div_iff₀ hw2]; linarith
                exact h2 hsum1
              have hhi : segA n + segB n < b.1.val + b.2.val := by
                by_contra hle
                push Not at hle
                have hu2_gt : 0 < u2.val := by linarith [v2.2.2]
                have hv2_gt : 0 < v2.val := by linarith [u2.2.2]
                have hb1_gt : segA n < b.1.val := by
                  by_contra h; push Not at h
                  have := clip_eq_left hw2 h
                  change 0 < (clip (segA n) (segB n - segA n) b.1).val at hu2_gt
                  rw [this] at hu2_gt; simp [left] at hu2_gt
                have hb2_gt : segA n < b.2.val := by
                  by_contra h; push Not at h
                  have := clip_eq_left hw2 h
                  change 0 < (clip (segA n) (segB n - segA n) b.2).val at hv2_gt
                  rw [this] at hv2_gt; simp [left] at hv2_gt
                have hb1_le : b.1.val ≤ segB n := by linarith
                have hb2_le : b.2.val ≤ segB n := by linarith
                have hu2v : u2.val = (b.1.val - segA n) / (segB n - segA n) :=
                  clip_val_mem hw2 hb1_gt.le (by linarith)
                have hv2v : v2.val = (b.2.val - segA n) / (segB n - segA n) :=
                  clip_val_mem hw2 hb2_gt.le (by linarith)
                have hsum2 : u2.val + v2.val ≤ 1 := by
                  rw [hu2v, hv2v, ← add_div, div_le_one hw2]; linarith
                exact h1 hsum2
              have hlo_box : max a.1.val (segA n + segB n - b.2.val) ≤
                  min b.1.val (segA n + segB n - a.2.val) := by
                apply max_le <;> apply le_min
                · exact hab1
                · linarith
                · linarith
                · linarith [Subtype.coe_le_coe.2 hab2]
              have hseg_lo : segA n ≤ min b.1.val (segA n + segB n - a.2.val) := by
                apply le_min
                · by_contra h; push Not at h
                  have hu2z : u2.val = 0 := congrArg Subtype.val (clip_eq_left hw2 h.le)
                  linarith [v2.2.2]
                · by_contra h; push Not at h
                  have hv1o : v1.val = 1 := congrArg Subtype.val (clip_eq_right hw2 (by linarith))
                  linarith [u1.2.1]
              have hseg_hi : max a.1.val (segA n + segB n - b.2.val) ≤ segB n := by
                apply max_le
                · by_contra h; push Not at h
                  have hu1o : u1.val = 1 := congrArg Subtype.val (clip_eq_right hw2 (by linarith))
                  linarith [v1.2.1]
                · by_contra h; push Not at h
                  have hv2z : v2.val = 0 := congrArg Subtype.val (clip_eq_left hw2 (by linarith))
                  linarith [u2.2.2]
              let x0 : ℝ := max (segA n) (max a.1.val (segA n + segB n - b.2.val))
              have hx0_lo : segA n ≤ x0 := le_max_left _ _
              have hx0_hi : x0 ≤ segB n := max_le hb.2.1.le hseg_hi
              have hx0_a1 : a.1.val ≤ x0 := le_trans (le_max_left _ _) (le_max_right _ _)
              have hx0_b1 : x0 ≤ b.1.val :=
                max_le (le_trans hseg_lo (min_le_left _ _)) (le_trans hlo_box (min_le_left _ _))
              let y0 : ℝ := segA n + segB n - x0
              have hy0_a2 : a.2.val ≤ y0 := by
                have : x0 ≤ segA n + segB n - a.2.val :=
                  max_le (le_trans hseg_lo (min_le_right _ _)) (le_trans hlo_box (min_le_right _ _))
                dsimp only [y0]; linarith
              have hy0_b2 : y0 ≤ b.2.val := by
                have : segA n + segB n - b.2.val ≤ x0 :=
                  le_trans (le_max_right _ _) (le_max_right _ _)
                dsimp only [y0]; linarith
              have hx0_mem : x0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2.2]⟩
              have hy0_mem : y0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1, hb.2.1], by linarith [hb.2.2]⟩
              let pt : Square := (⟨x0, hx0_mem⟩, ⟨y0, hy0_mem⟩)
              have hpt_box : pt ∈ boxSet a b := ⟨hx0_a1, hx0_b1, hy0_a2, hy0_b2⟩
              have hpt_anti : pt ∈ leftBox ∪ thinSupport :=
                Or.inr (Or.inr (mem_iUnion.2 ⟨n, hx0_lo, hx0_hi, by simp [pt, y0]⟩))
              exact Set.disjoint_left.1 hdisj hpt_box hpt_anti
        have hu12 : u1.val ≤ u2.val := clip_mono hw2 hab1
        have hv12 : v1.val ≤ v2.val := clip_mono hw2 hab2
        change max 0 (u2.val + v2.val - 1) + max 0 (u1.val + v1.val - 1) -
            max 0 (u1.val + v2.val - 1) - max 0 (u2.val + v1.val - 1) = 0
        rcases hno_cross with hge | hle
        · rw [max_eq_right (by linarith), max_eq_right (by linarith),
            max_eq_right (by linarith), max_eq_right (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_left (by linarith),
            max_eq_left (by linarith), max_eq_left (by linarith)]; ring
      have hdecomp : rectangleMass a b (patch2 0 (1 / 2) (segA n) (segB n) F0 copulaW) =
          (baseFn 0 (1 / 2) (segA n) (segB n) (min b.1 b.2) +
            baseFn 0 (1 / 2) (segA n) (segB n) (min a.1 a.2) -
            baseFn 0 (1 / 2) (segA n) (segB n) (min a.1 b.2) -
            baseFn 0 (1 / 2) (segA n) (segB n) (min b.1 a.2)) +
          (1 / 2 - 0) * rectangleMass (clip 0 (1 / 2 - 0) a.1, clip 0 (1 / 2 - 0) a.2)
            (clip 0 (1 / 2 - 0) b.1, clip 0 (1 / 2 - 0) b.2) F0 +
          (segB n - segA n) * rectangleMass (clip (segA n) (segB n - segA n) a.1,
            clip (segA n) (segB n - segA n) a.2)
            (clip (segA n) (segB n - segA n) b.1,
            clip (segA n) (segB n - segA n) b.2) copulaW := by
        simp only [rectangleMass, LinearMap.coe_mk, AddHom.coe_mk, patch2, ContinuousMap.coe_mk]
        ring
      rw [hdecomp, hbase0, hc1_zero, hc2_zero]
      ring

end OMA.S_arxiv_2602_06918

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_06918.main :=
  ⟨fun _ hr0 hr1 => OMA.S_arxiv_2602_06918.spaceable_dimH_fixedPoint hr0 hr1,
   fun p hp => OMA.S_arxiv_2602_06918.spaceable_sharpClass p hp⟩
