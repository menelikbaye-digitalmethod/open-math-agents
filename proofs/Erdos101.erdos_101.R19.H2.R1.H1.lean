import OMAReductions.R_Erdos101_erdos_101_R19_H2_R1
import Mathlib.Tactic

/-! The finite two-pencil chart. The determinant criteria for real lines are adapted from the upstream
Erdos101.erdos_101.R7 reduction. The two affine-chart coordinates record the pencils of the two apices. -/
namespace TwoPencil
open EuclideanGeometry Finset
open scoped Classical
noncomputable section
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma collinear_triple_iff_det_zero (p q r : ℝ²) :
    Collinear ℝ ({p, q, r} : Set ℝ²) ↔
      (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  constructor
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert p _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rq, hrq⟩ := hv q (Set.mem_insert_of_mem p (Set.mem_insert q _))
    obtain ⟨rr, hrr⟩ := hv r
      (Set.mem_insert_of_mem p (Set.mem_insert_of_mem q (Set.mem_singleton r)))
    have hq0 : q 0 - p 0 = rq * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hq1 : q 1 - p 1 = rq * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrq
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr0 : r 0 - p 0 = rr * v 0 := by
      have h := congrArg (fun x : ℝ² => x 0) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    have hr1 : r 1 - p 1 = rr * v 1 := by
      have h := congrArg (fun x : ℝ² => x 1) hrr
      simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
      linarith
    rw [hq0, hq1, hr0, hr1]
    ring
  · intro hdet
    by_cases hpq : p = q
    · subst hpq
      rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨r -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨q -ᵥ p, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · by_cases hdx : q 0 - p 0 ≠ 0
        · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            ring
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdx]
            linarith
        · push Not at hdx
          have hdy : q 1 - p 1 ≠ 0 := by
            intro hdy0
            apply hpq
            apply r2_ext <;> linarith
          refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
          apply r2_ext
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            rw [hdx]
            have hx0 : x 0 - p 0 = 0 := by
              have hmul : (q 1 - p 1) * (x 0 - p 0) = 0 := by
                rw [hdx] at hdet
                linarith
              exact (mul_eq_zero.mp hmul).resolve_left hdy
            linarith
          · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
              smul_eq_mul]
            field_simp [hdy]
            ring

lemma mem_line_iff_collinear_triple {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ Collinear ℝ ({a, b, p} : Set ℝ²) := by
  constructor
  · exact collinear_triple_of_mem_affineSpan_pair
      (left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..)
  · intro h
    exact h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hab

def det (a b p : ℝ²) := (b 0-a 0)*(p 1-a 1) - (b 1-a 1)*(p 0-a 0)
def dot (a b p : ℝ²) := (b 0-a 0)*(p 0-a 0) + (b 1-a 1)*(p 1-a 1)
def chart (a b p : ℝ²) : ℝ × ℝ :=
  (dot a b p / det a b p, (dot a b p-dot a b b) / det a b p)
def area (x y z : ℝ × ℝ) := (y.1-x.1)*(z.2-x.2)-(y.2-x.2)*(z.1-x.1)

lemma line_det {a b p : ℝ²} (h : a ≠ b) : p ∈ line[ℝ,a,b] ↔ det a b p = 0 :=
  (mem_line_iff_collinear_triple h).trans (collinear_triple_iff_det_zero ..)

lemma dot_ne {a b : ℝ²} (hne : a ≠ b) : dot a b b ≠ 0 := by
  intro h
  have sum : (b 0 - a 0)^2 + (b 1 - a 1)^2 = 0 := by
    simpa [dot, pow_two] using h
  obtain ⟨hx,hy⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp sum
  exact hne (r2_ext (by linarith [sq_eq_zero_iff.mp hx]) (by linarith [sq_eq_zero_iff.mp hy]))

variable {a b p q r : ℝ²}

lemma pencil_x (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) :
    (chart a b p).1 = (chart a b q).1 ↔ det a p q = 0 := by
  change _ / _ = _ / _ ↔ _
  rw [div_eq_div_iff hp hq, ← sub_eq_zero]
  have h : dot a b p * det a b q - dot a b q * det a b p = dot a b b * det a p q := by
    unfold dot det
    ring
  rw [h, mul_eq_zero, or_iff_right (dot_ne hab)]

lemma pencil_y (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0) :
    (chart a b p).2 = (chart a b q).2 ↔ det b p q = 0 := by
  change _ / _ = _ / _ ↔ _
  rw [div_eq_div_iff hp hq, ← sub_eq_zero]
  have h : (dot a b p-dot a b b)*det a b q - (dot a b q-dot a b b)*det a b p =
      dot a b b * det b p q := by unfold dot det; ring
  rw [h, mul_eq_zero, or_iff_right (dot_ne hab)]

lemma chart_area (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0)
    (hr : det a b r ≠ 0) :
    area (chart a b p) (chart a b q) (chart a b r) = 0 ↔ det p q r = 0 := by
  have h : area (chart a b p) (chart a b q) (chart a b r) *
      (det a b p * det a b q * det a b r) = (dot a b b)^2 * det p q r := by
    dsimp only [area,chart]
    field_simp [hp,hq,hr]
    unfold dot det
    ring
  rw [← mul_eq_zero_iff_right (mul_ne_zero (mul_ne_zero hp hq) hr), h, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 (dot_ne hab))]

lemma chart_inj (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0)
    (e : chart a b p = chart a b q) : p = q := by
  have hx := (pencil_x hab hp hq).mp (congrArg Prod.fst e)
  have hy := (pencil_y hab hp hq).mp (congrArg Prod.snd e)
  apply r2_ext
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p 0 - q 0)*det a b p = 0 by
      unfold det at *; linear_combination (b 0 - p 0) * hx + (p 0 - a 0) * hy)).resolve_right hp
  · apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (p 1 - q 1)*det a b p = 0 by
      unfold det at *; linear_combination (b 1 - p 1) * hx + (p 1 - a 1) * hy)).resolve_right hp

def slice (S : Finset ℝ²) (p q : ℝ²) := S.filter (· ∈ line[ℝ,p,q])

lemma slice_cap {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) (p q : ℝ²) :
    (slice S p q).card ≤ 4 := by
  by_contra! h
  obtain ⟨A,hA,hsize⟩ := exists_subset_card_eq (show 5 ≤ (slice S p q).card by omega)
  apply cap (A : Set ℝ²) (fun x hx => (mem_filter.mp (hA hx)).1) A.finite_toSet
    (by simpa using hsize)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p, q -ᵥ p, ?_⟩
  intro x hx
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hA hx)).2
  exact ⟨t, AffineMap.lineMap_apply ..⟩

lemma slice_four {S : Finset ℝ²} {x y : ℝ²}
    (rich : line[ℝ,x,y] ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (slice S x y).card = 4 := by
  have e : ((slice S x y : Finset ℝ²) : Set ℝ²) = (line[ℝ,x,y] : Set ℝ²) ∩ S := by
    ext; simp [slice,and_comm]
  rw [← Set.ncard_coe_finset,e]
  exact rich.2

def domain (S : Finset ℝ²) (a b : ℝ²) := S.filter (fun p => det a b p ≠ 0)
def plane (S : Finset ℝ²) (a b : ℝ²) := (domain S a b).image (chart a b)
def source (S : Finset ℝ²) (a b : ℝ²) (f : ℝ × ℝ → Prop) [DecidablePred f] :=
  (domain S a b).filter (fun p => f (chart a b p))

lemma count_source {S : Finset ℝ²} (hab : a ≠ b) (f : ℝ × ℝ → Prop) [DecidablePred f] :
    ((plane S a b).filter f).card = (source S a b f).card := by
  have h : (plane S a b).filter f = (source S a b f).image (chart a b) := by
    ext z
    simp only [plane,source,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hz⟩; exact ⟨p,⟨hp,hz⟩,rfl⟩
    · rintro ⟨p,⟨hp,hz⟩,rfl⟩; exact ⟨⟨p,hp,rfl⟩,hz⟩
  rw [h]
  apply card_image_of_injOn
  intro p hp q hq
  exact chart_inj hab (mem_filter.mp (mem_filter.mp hp).1).2 (mem_filter.mp (mem_filter.mp hq).1).2

lemma apex_diff (hp : det a b p ≠ 0) : a ≠ p ∧ b ≠ p := by
  constructor <;> rintro rfl <;> exact hp (by unfold det; ring)

/-- Each occupied pencil fiber loses precisely its apex when the chart is applied. -/
lemma fibers {S : Finset ℝ²} (hab : a ≠ b) {c : ℝ²} (hc : c ∈ S) {π : ℝ × ℝ → ℝ}
    (apex : ∀ {p : ℝ²}, det a b p ≠ 0 → c ≠ p)
    (at_inf : det a b c = 0)
    (only_inf : ∀ {p q : ℝ²}, det a b p ≠ 0 → q ∈ line[ℝ,c,p] → det a b q = 0 → q = c)
    (criterion : ∀ {p q : ℝ²}, det a b p ≠ 0 → det a b q ≠ 0 →
      (π (chart a b p) = π (chart a b q) ↔ det c p q = 0))
    {p : ℝ²} (hp : det a b p ≠ 0) :
    ((plane S a b).filter (fun z => π z = π (chart a b p))).card + 1 = (slice S c p).card := by
  rw [count_source hab]
  have e : source S a b (fun z => π z = π (chart a b p)) = (slice S c p).erase c := by
    ext q
    simp only [source,domain,slice,mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨hq,hn⟩,he⟩
      exact ⟨fun eq => hn (eq ▸ at_inf), hq,(line_det (apex hp)).mpr ((criterion hp hn).mp he.symm)⟩
    · rintro ⟨hne,hq,hl⟩
      have hn : det a b q ≠ 0 := fun h => hne (only_inf hp hl h)
      exact ⟨⟨hq,hn⟩,((criterion hp hn).mpr ((line_det (apex hp)).mp hl)).symm⟩
  rw [e,card_erase_of_mem]
  · have : 0 < (slice S c p).card := card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,left_mem_affineSpan_pair ..⟩⟩
    omega
  · exact mem_filter.mpr ⟨hc,left_mem_affineSpan_pair ..⟩

lemma horizon_unique {c : ℝ²} (hc' : c ∈ line[ℝ,a,b])
    (hp : det a b p ≠ 0)
    (hab : a ≠ b) (hq : q ∈ line[ℝ,c,p]) (hz : det a b q = 0) : q = c := by
  by_contra hn
  have hne : c ≠ q := Ne.symm hn
  have hq' := (line_det hab).mpr hz
  have e : line[ℝ,c,q] = line[ℝ,c,p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hq hne
  have e' : line[ℝ,c,q] = line[ℝ,a,b] := affineSpan_pair_eq_of_mem_of_mem_of_ne hc' hq' hne
  apply hp
  apply (line_det hab).mp
  rw [← e',e]
  exact right_mem_affineSpan_pair ..

lemma xfiber {S : Finset ℝ²} (hab : a ≠ b) (ha : a ∈ S) (hp : det a b p ≠ 0) :
    ((plane S a b).filter (fun z => z.1 = (chart a b p).1)).card + 1 = (slice S a p).card := by
  have hz : det a b a = 0 := by simp [det]
  exact fibers hab ha (fun h => (apex_diff h).1) hz (fun h => horizon_unique
    (left_mem_affineSpan_pair ..) h hab) (fun h k => pencil_x hab h k) hp

lemma yfiber {S : Finset ℝ²} (hab : a ≠ b) (hb : b ∈ S) (hp : det a b p ≠ 0) :
    ((plane S a b).filter (fun z => z.2 = (chart a b p).2)).card + 1 = (slice S b p).card := by
  have hz : det a b b = 0 := by unfold det; ring
  exact fibers hab hb (fun h => (apex_diff h).2) hz (fun h => horizon_unique
    (right_mem_affineSpan_pair ..) h hab) (fun h k => pencil_y hab h k) hp

def fitted (x y : ℝ × ℝ) : ℝ × ℝ :=
  let m := (y.2-x.2)/(y.1-x.1)
  (m,x.2-m*x.1)
def onGraph (f z : ℝ × ℝ) := z.2 = f.1*z.1+f.2
instance (f : ℝ × ℝ) : DecidablePred (onGraph f) := Classical.decPred _
def hits (P : Finset (ℝ × ℝ)) (f : ℝ × ℝ) := P.filter (onGraph f)

lemma fitted_iff {x y z : ℝ × ℝ} (hne : x.1 ≠ y.1) :
    onGraph (fitted x y) z ↔ area x y z = 0 := by
  have h : y.1-x.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp [onGraph,fitted,area]
  field_simp
  constructor <;> intro e <;> linarith

lemma graph_area {f x y z : ℝ × ℝ} (hx : onGraph f x) (hy : onGraph f y)
    (hz : onGraph f z) : area x y z = 0 := by
  unfold onGraph at *
  unfold area
  rw [hx,hy,hz]
  ring

lemma graph_cap {S : Finset ℝ²} (hab : a ≠ b) (cap : NonCollinearFor 5 (S : Set ℝ²))
    (f : ℝ × ℝ) : (hits (plane S a b) f).card ≤ 4 := by
  rw [hits,count_source hab]
  let V := source S a b (onGraph f)
  change V.card ≤ 4
  by_cases small : V.card ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp (show 1 < V.card by omega)
  have data (z : ℝ²) (hz : z ∈ V) : z ∈ S ∧ det a b z ≠ 0 ∧ onGraph f (chart a b z) :=
    ⟨(mem_filter.mp (mem_filter.mp hz).1).1, (mem_filter.mp (mem_filter.mp hz).1).2,
      (mem_filter.mp hz).2⟩
  apply le_trans _ (slice_cap cap x y)
  apply card_le_card
  intro z hz
  exact mem_filter.mpr ⟨(data z hz).1,(line_det hn).mpr
    ((chart_area hab (data x hx).2.1 (data y hy).2.1 (data z hz).2.1).mp
      (graph_area (data x hx).2.2 (data y hy).2.2 (data z hz).2.2))⟩

lemma all_fibers {S : Finset ℝ²} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (∀ x, ((plane S a b).filter (fun z => z.1 = x)).card ≤ 3) ∧
    (∀ y, ((plane S a b).filter (fun z => z.2 = y)).card ≤ 3) := by
  constructor
  · intro x
    by_contra! h
    obtain ⟨z,hz⟩ := card_pos.mp (lt_trans (by decide : 0 < 3) h)
    obtain ⟨hzP,he⟩ := mem_filter.mp hz
    subst_vars
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hzP
    have k := xfiber hab ha (mem_filter.mp hp).2
    have u := slice_cap cap a p
    omega
  · intro y
    by_contra! h
    obtain ⟨z,hz⟩ := card_pos.mp (lt_trans (by decide : 0 < 3) h)
    obtain ⟨hzP,he⟩ := mem_filter.mp hz
    subst_vars
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hzP
    have k := yfiber hab hb (mem_filter.mp hp).2
    have u := slice_cap cap b p
    omega

def full (P : Finset (ℝ × ℝ)) (z : ℝ × ℝ) :=
  (P.filter (fun q => q.1 = z.1)).card = 3 ∧ (P.filter (fun q => q.2 = z.2)).card = 3
instance (P : Finset (ℝ × ℝ)) : DecidablePred (full P) := Classical.decPred _

lemma full_at {S : Finset ℝ²} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (hp : det a b p ≠ 0)
    (hax : line[ℝ,a,p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hbx : line[ℝ,b,p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) : full (plane S a b) (chart a b p) := by
  have X := xfiber hab ha hp
  have Y := yfiber hab hb hp
  have X' := slice_four hax
  have Y' := slice_four hbx
  constructor <;> omega

lemma fitted_slice {S : Finset ℝ²} (hab : a ≠ b) (hp : det a b p ≠ 0) (hq : det a b q ≠ 0)
    (hn : p ≠ q) (hnx : (chart a b p).1 ≠ (chart a b q).1)
    (clear : ∀ z ∈ slice S p q, det a b z ≠ 0) :
    source S a b (onGraph (fitted (chart a b p) (chart a b q))) = slice S p q := by
  ext z
  simp only [source,domain,slice,mem_filter]
  constructor
  · rintro ⟨⟨hz,hv⟩,hg⟩
    exact ⟨hz,(line_det hn).mpr ((chart_area hab hp hq hv).mp ((fitted_iff hnx).mp hg))⟩
  · rintro ⟨hz,hl⟩
    have hv := clear z (mem_filter.mpr ⟨hz,hl⟩)
    exact ⟨⟨hz,hv⟩,(fitted_iff hnx).mpr ((chart_area hab hp hq hv).mpr ((line_det hn).mp hl))⟩

def family (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  ((P ×ˢ P).image (fun z => fitted z.1 z.2)).filter (fun f =>
    (hits P f).card = 4 ∧ 2 ≤ ((hits P f).filter (full P)).card)

/-- Bases carried by a secant through a point on the deleted line. -/
def badPairs (S : Finset ℝ²) (a b : ℝ²) :=
  (slice S a b).biUnion (fun z => S.biUnion (fun w => (slice S z w).powersetCard 2))

def goodPairs (S : Finset ℝ²) (a b : ℝ²) :=
  (family (plane S a b)).biUnion (fun f => (source S a b (onGraph f)).powersetCard 2)

lemma six {α : Type*} {B : Finset α} (h : B.card ≤ 4) : (B.powersetCard 2).card ≤ 6 := by
  rw [card_powersetCard]
  exact (Nat.choose_le_choose 2 h).trans (by decide)

lemma bad_count {S : Finset ℝ²} (cap : NonCollinearFor 5 (S : Set ℝ²)) :
    (badPairs S a b).card ≤ 24*S.card := by
  have row (z : ℝ²) : (S.biUnion (fun w => (slice S z w).powersetCard 2)).card ≤ S.card*6 := calc
    _ ≤ ∑ w ∈ S, ((slice S z w).powersetCard 2).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 6 := sum_le_sum (fun w _ => six (slice_cap cap z w))
    _ = _ := by simp
  calc
    _ ≤ ∑ z ∈ slice S a b, (S.biUnion (fun w => (slice S z w).powersetCard 2)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ slice S a b, S.card*6 := sum_le_sum (fun z _ => row z)
    _ = (slice S a b).card*(S.card*6) := by simp
    _ ≤ 4*(S.card*6) := Nat.mul_le_mul_right _ (slice_cap cap a b)
    _ = _ := by ring

lemma good_count {S : Finset ℝ²} (hab : a ≠ b) :
    (goodPairs S a b).card ≤ 6*(family (plane S a b)).card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ family (plane S a b), 6 := by
      apply sum_le_sum
      intro f hf
      apply six
      have sz := (mem_filter.mp hf).2.1
      rw [hits,count_source hab] at sz
      exact sz.le
    _ = _ := by simp [Nat.mul_comm]

lemma two_subset {α : Type*} [DecidableEq α] {p q : α} {U : Finset α} (hp : p ∈ U) (hq : q ∈ U) :
    ({p,q} : Finset α) ⊆ U := insert_subset hp (singleton_subset_iff.mpr hq)

lemma pair_bad {S : Finset ℝ²} (hab : a ≠ b) {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S)
    (hn : p ≠ q) {z : ℝ²} (hz : z ∈ slice S p q) (hz0 : det a b z = 0) :
    ({p,q} : Finset ℝ²) ∈ badPairs S a b := by
  obtain ⟨hzS,hzL⟩ := mem_filter.mp hz
  have base : ({p,q} : Finset ℝ²) ∈ (slice S p q).powersetCard 2 := by
    apply mem_powersetCard.mpr
    exact ⟨two_subset (mem_filter.mpr ⟨hp,left_mem_affineSpan_pair ..⟩)
      (mem_filter.mpr ⟨hq,right_mem_affineSpan_pair ..⟩),
      by simp [hn]⟩
  apply mem_biUnion.mpr
  refine ⟨z,mem_filter.mpr ⟨hzS,(line_det hab).mpr hz0⟩, mem_biUnion.mpr ?_⟩
  by_cases h : z = p
  · subst z; exact ⟨q,hq,base⟩
  · refine ⟨p,hp,?_⟩
    have e : line[ℝ,z,p] = line[ℝ,p,q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hzL (left_mem_affineSpan_pair ..) h
    simpa only [slice,e] using base

/-- An intact base gives a four-point graph with two full rows and columns. -/
lemma pair_good {S : Finset ℝ²} (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    {p q : ℝ²} (hp : p ∈ S) (hq : q ∈ S) (hn : p ≠ q)
    (clear : ∀ z ∈ slice S p q, det a b z ≠ 0)
    (noncol : ¬ Collinear ℝ ({a,p,q} : Set ℝ²))
    (ap : line[ℝ,a,p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (aq : line[ℝ,a,q] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (bp : line[ℝ,b,p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (bq : line[ℝ,b,q] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (pq : line[ℝ,p,q] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ({p,q} : Finset ℝ²) ∈ goodPairs S a b := by
  let P := plane S a b
  let X := chart a b p
  let Y := chart a b q
  let f := fitted X Y
  have pL : p ∈ slice S p q := mem_filter.mpr ⟨hp,left_mem_affineSpan_pair ..⟩
  have qL : q ∈ slice S p q := mem_filter.mpr ⟨hq,right_mem_affineSpan_pair ..⟩
  have vp := clear p pL
  have vq := clear q qL
  have Xne : X.1 ≠ Y.1 := fun he => noncol ((collinear_triple_iff_det_zero ..).mpr
    ((pencil_x hab vp vq).mp he))
  have pullback : source S a b (onGraph f) = slice S p q := fitted_slice hab vp vq hn Xne clear
  have sz : (hits P f).card = 4 := (count_source hab (onGraph f)).trans
    ((congrArg card pullback).trans (slice_four pq))
  have lift (z : ℝ²) (hz : z ∈ slice S p q) : chart a b z ∈ hits P f := by
    rw [← pullback] at hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
  have Xmem := lift p pL
  have Ymem := lift q qL
  have hits2 : ({X,Y} : Finset (ℝ × ℝ)) ⊆ (hits P f).filter (full P) := by
    intro z hz
    rcases mem_insert.mp hz with h | h
    · subst z; exact mem_filter.mpr ⟨Xmem,full_at hab ha hb vp ap bp⟩
    · obtain rfl := mem_singleton.mp h
      exact mem_filter.mpr ⟨Ymem,full_at hab ha hb vq aq bq⟩
  have distinct : X ≠ Y := fun he => Xne (congrArg Prod.fst he)
  have fam : f ∈ family P := mem_filter.mpr ⟨
    mem_image.mpr ⟨(X,Y),mem_product.mpr ⟨(mem_filter.mp Xmem).1,(mem_filter.mp Ymem).1⟩,rfl⟩,
    sz,by simpa [distinct] using card_le_card hits2⟩
  apply mem_biUnion.mpr
  refine ⟨f,fam,?_⟩
  rw [pullback,mem_powersetCard]
  exact ⟨two_subset pL qL,by simp [hn]⟩

end
end TwoPencil

open EuclideanGeometry Finset TwoPencil
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R1.H1 := by
  classical
  intro S cap a ha b hb hab
  let T := (S.powersetCard 3).filter fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (S : Set ℝ²)
  let bases := (S.powersetCard 2).filter fun e => insert a e ∈ T ∧ insert b e ∈ T
  let P := plane S a b
  let F := family P
  have cover : bases ⊆ badPairs S a b ∪ goodPairs S a b := by
    intro e he
    obtain ⟨heS,hT⟩ := mem_filter.mp he
    obtain ⟨heS,hsize⟩ := mem_powersetCard.mp heS
    obtain ⟨p,q,hpq,rfl⟩ := card_eq_two.mp hsize
    have hp : p ∈ S := heS (by simp)
    have hq : q ∈ S := heS (by simp)
    by_cases h : ∀ z ∈ slice S p q, det a b z ≠ 0
    · apply mem_union_right
      obtain ⟨nca,A⟩ := (mem_filter.mp hT.1).2
      obtain ⟨ncb,B⟩ := (mem_filter.mp hT.2).2
      have ac : ¬ Collinear ℝ ({a,p,q} : Set ℝ²) := by simpa using nca
      have bc : ¬ Collinear ℝ ({b,p,q} : Set ℝ²) := by simpa using ncb
      exact pair_good hab ha hb hp hq hpq h ac
        (A a (by simp) p (by simp) (ne₁₂_of_not_collinear ac))
        (A a (by simp) q (by simp) (ne₁₃_of_not_collinear ac))
        (B b (by simp) p (by simp) (ne₁₂_of_not_collinear bc))
        (B b (by simp) q (by simp) (ne₁₃_of_not_collinear bc))
        (A p (by simp) q (by simp) hpq)
    · push Not at h
      obtain ⟨z,hz,hzero⟩ := h
      exact mem_union_left _ (pair_bad hab hp hq hpq hz hzero)
  have count : bases.card ≤ 24*S.card + 6*F.card :=
    (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add (bad_count cap) (good_count hab)))
  have sizeP : P.card = (domain S a b).card := by
    apply card_image_of_injOn
    intro p hp q hq
    exact chart_inj hab (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have sizes : (slice S a b).card + (domain S a b).card = S.card := by
    have e : slice S a b = S.filter (fun p => det a b p = 0) := by
      ext p; simp [TwoPencil.slice,line_det hab]
    simpa only [e,domain] using card_filter_add_card_filter_not (s := S) (fun p => det a b p = 0)
  have hcap := slice_cap cap a b
  obtain ⟨cx,cy⟩ := all_fibers hab ha hb cap
  refine ⟨P,F,by omega,by omega,⟨cx,cy,?_⟩,?_,count⟩
  · exact graph_cap hab cap
  · intro f hf
    obtain ⟨hfour,hfull⟩ := (mem_filter.mp hf).2
    refine ⟨hfour,?_⟩
    convert hfull using 1
    congr 1
    ext z
    simp [hits,onGraph,full]
