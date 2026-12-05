import FormalConjectures.ErdosProblems.«210»

/-!
A closest-line proof of the linear bound for ordinary lines. The geometric argument
follows Kelly and Moser, On the Number of Ordinary Lines Determined by n Points (1958).
The previous proof was adapted from https://github.com/plby/lean-proofs
(src/latest/ErdosProblems/Erdos210.lean).
-/

namespace Ordinary210

open EuclideanGeometry
open scoped Classical

noncomputable section

private abbrev Point := EuclideanSpace ℝ (Fin 2)
private abbrev xy (x y : ℝ) : Point := !₂[x, y]

private lemma point_ext {a b : Point} (hx : a 0 = b 0) (hy : a 1 = b 1) : a = b := by
  ext i
  fin_cases i <;> assumption

private def det (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private def lengthSq (a b : Point) : ℝ :=
  (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2

private def distanceSq (p a b : Point) : ℝ := det a b p ^ 2 / lengthSq a b

private lemma lengthSq_pos {a b : Point} (h : a ≠ b) : 0 < lengthSq a b := by
  by_contra! hn
  unfold lengthSq at hn
  exact h (point_ext (by nlinarith) (by nlinarith))

private lemma det_flip (a b p : Point) : det b a p = -det a b p := by
  unfold det
  ring

private lemma det_right (a b : Point) : det a b b = 0 := by
  unfold det
  ring

private lemma det_rotate (a b c : Point) : det b c a = det a b c := by
  unfold det
  ring

private lemma endpoints_ne {a b p : Point} (h : det a b p ≠ 0) : a ≠ b := by
  rintro rfl
  exact h (by simp [det])

private lemma mem_line {a b p : Point} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ det a b p = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp [det, AffineMap.lineMap_apply]
    ring
  · intro h
    unfold det at h
    by_cases hx : b 0 = a 0
    · have hy : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr (fun h => hab (point_ext hx h).symm)
      refine ⟨(p 1 - a 1) / (b 1 - a 1), point_ext ?_ ?_⟩ <;>
        simp [AffineMap.lineMap_apply]
      · have hz : b 1 - a 1 = 0 ∨ p 0 - a 0 = 0 := by simpa [hx] using h
        have hp0 := sub_eq_zero.mp (hz.resolve_left hy)
        simp [hx, hp0]
      · field_simp
        ring
    · have hx' : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨(p 0 - a 0) / (b 0 - a 0), point_ext ?_ ?_⟩ <;>
        simp [AffineMap.lineMap_apply] <;> field_simp
      · ring
      · linear_combination -h

private lemma ordinary_iff {S : Finset Point} {a b : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    line[ℝ, a, b] ∈ ordinaryLines S ↔
      ∀ c ∈ S, det a b c = 0 → c = a ∨ c = b := by
  let T := S.filter fun p => p ∈ line[ℝ, a, b]
  have hsub : {a, b} ⊆ T := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ℝ _ _⟩
  constructor
  · intro h c hc hd
    have heq : {a, b} = T := Finset.eq_of_subset_of_card_le hsub (by
      rw [show T.card = 2 from (mem_ordinaryLines.mp h).2]
      simp [hab])
    have hm : c ∈ ({a, b} : Finset Point) :=
      heq ▸ Finset.mem_filter.mpr ⟨hc, (mem_line hab).mpr hd⟩
    simpa using hm
  · intro h
    have heq : T = {a, b} := Finset.Subset.antisymm (fun x hx => by
      obtain ⟨hS, hL⟩ := Finset.mem_filter.mp hx
      simpa using h x hS ((mem_line hab).mp hL)) hsub
    refine mem_ordinaryLines.mpr ⟨⟨a, ha, b, hb, hab, rfl⟩, ?_⟩
    change T.card = 2
    simp [heq, hab]

private lemma exists_third {S : Finset Point} {a b : Point}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h : line[ℝ, a, b] ∉ ordinaryLines S) :
    ∃ c ∈ S, det a b c = 0 ∧ c ≠ a ∧ c ≠ b := by
  rw [ordinary_iff ha hb hab] at h
  push Not at h
  exact h

-- A connecting line minimizing squared distance to p among those avoiding p.
private def Closest (S : Finset Point) (p a b : Point) : Prop :=
  a ∈ S ∧ b ∈ S ∧ det a b p ≠ 0 ∧
    ∀ ⦃u v⦄, u ∈ S → v ∈ S → det u v p ≠ 0 → distanceSq p a b ≤ distanceSq p u v

private lemma Closest.swap {S : Finset Point} {p a b : Point} (h : Closest S p a b) :
    Closest S p b a := by
  have hlen : lengthSq b a = lengthSq a b := by unfold lengthSq; ring
  refine ⟨h.2.1, h.1, by simpa only [det_flip a b, neg_ne_zero] using h.2.2.1,
    fun u v hu hv hd => ?_⟩
  simpa only [distanceSq, det_flip a b, hlen, neg_sq] using h.2.2.2 hu hv hd

private lemma exists_closest {S : Finset Point} (hs : ¬ Collinear ℝ (S : Set Point))
    {p : Point} (hp : p ∈ S) : ∃ a b, Closest S p a b := by
  have hq : ∃ q ∈ S, p ≠ q := by
    by_contra! h
    exact hs ((collinear_singleton ℝ p).subset fun q hq => (h q hq).symm)
  obtain ⟨q, hq, hpq⟩ := hq
  have hr : ∃ r ∈ S, det p q r ≠ 0 := by
    by_contra! h
    rw [collinear_iff_of_mem (p₀ := p) hp] at hs
    apply hs
    refine ⟨q -ᵥ p, fun r hr => ?_⟩
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ((mem_line hpq).mpr (h r hr))
    exact ⟨t, AffineMap.lineMap_apply _ _ _⟩
  obtain ⟨r, hr, hdr⟩ := hr
  let T := (S ×ˢ S).filter fun ab => det ab.1 ab.2 p ≠ 0
  have hT (a b : Point) : (a, b) ∈ T ↔ a ∈ S ∧ b ∈ S ∧ det a b p ≠ 0 := by
    simp [T, and_assoc]
  obtain ⟨⟨a, b⟩, hm, hmin⟩ := T.exists_min_image (fun ab => distanceSq p ab.1 ab.2)
    ⟨(q, r), (hT _ _).mpr ⟨hq, hr, by rwa [det_rotate]⟩⟩
  obtain ⟨ha, hb, hd⟩ := (hT _ _).mp hm
  exact ⟨a, b, ha, hb, hd, fun u v hu hv hd => hmin (u, v) ((hT _ _).mpr ⟨hu, hv, hd⟩)⟩

-- Send ab to the horizontal axis and the horizontal coordinate of o to zero.
private def frame (a b o : Point) (k : ℝ) (p : Point) : Point :=
  xy (((b 0 - a 0) * (p 0 - o 0) + (b 1 - a 1) * (p 1 - o 1)) * k) (det a b p * k)

private lemma det_frame (a b o : Point) (k : ℝ) (x y z : Point) :
    det (frame a b o k x) (frame a b o k y) (frame a b o k z) =
      (lengthSq a b * k ^ 2) * det x y z := by
  simp [frame, det, lengthSq]
  ring

private lemma lengthSq_frame (a b o : Point) (k : ℝ) (x y : Point) :
    lengthSq (frame a b o k x) (frame a b o k y) = (lengthSq a b * k ^ 2) * lengthSq x y := by
  simp [frame, det, lengthSq]
  ring

private lemma frame_inj {a b o : Point} {k : ℝ} (hab : a ≠ b) (hk : k ≠ 0) :
    Function.Injective (frame a b o k) := by
  intro x y h
  by_contra hne
  have hzero : lengthSq (frame a b o k x) (frame a b o k y) = 0 := by rw [h]; simp [lengthSq]
  rw [lengthSq_frame] at hzero
  exact (mul_pos (mul_pos (lengthSq_pos hab) (sq_pos_of_ne_zero hk)) (lengthSq_pos hne)).ne' hzero

private lemma distanceSq_frame {a b o : Point} {k : ℝ}
    (hab : a ≠ b) (hk : k ≠ 0) (p x y : Point) :
    distanceSq (frame a b o k p) (frame a b o k x) (frame a b o k y) =
      (lengthSq a b * k ^ 2) * distanceSq p x y := by
  let c := lengthSq a b * k ^ 2
  have hc : c ≠ 0 := mul_ne_zero (lengthSq_pos hab).ne' (pow_ne_zero 2 hk)
  simp only [distanceSq, det_frame, lengthSq_frame]
  change (c * det x y p) ^ 2 / (c * lengthSq x y) = c * (det x y p ^ 2 / lengthSq x y)
  rw [mul_pow c (det x y p), pow_two c, mul_assoc, mul_div_mul_left _ _ hc, mul_div_assoc]

private lemma distanceSq_horizontal {p x y : Point} (hx : x 1 = 0) (hy : y 1 = 0)
    (h : x ≠ y) : distanceSq p x y = p 1 ^ 2 := by
  have hd : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h₀ => h (point_ext h₀.symm (hx.trans hy.symm)))
  simp [distanceSq, det, lengthSq, hx, hy, mul_pow, hd]

private lemma closest_frame {S : Finset Point} {a b o p : Point} {k : ℝ}
    (hk : k ≠ 0) (h : Closest S p a b) {u v : Point} (hu : u ∈ S) (hv : v ∈ S)
    (hd : det (frame a b o k u) (frame a b o k v) (frame a b o k p) ≠ 0) :
    (frame a b o k p 1) ^ 2 ≤ distanceSq (frame a b o k p) (frame a b o k u) (frame a b o k v) := by
  have hab := endpoints_ne h.2.2.1
  have hT : Function.Injective (frame a b o k) := frame_inj hab hk
  have heq := distanceSq_horizontal (p := frame a b o k p)
    (by simp [frame, det]) (by simp [frame, det_right]) (hT.ne hab)
  rw [← heq]
  simp only [distanceSq_frame hab hk]
  apply mul_le_mul_of_nonneg_left (h.2.2.2 hu hv ?_) (mul_nonneg (lengthSq_pos hab).le (sq_nonneg k))
  intro hz
  exact hd (by rw [det_frame, hz, mul_zero])

private abbrev foot (p : Point) : Point := xy (p 0) 0

-- A line crossing the segment from p to its foot is closer than the horizontal line.
private lemma closer_of_cross {p a b : Point} (ha : a 1 = 0)
    (hp : p 1 ≠ 0) (hb : b 1 ≠ 0) (hc : det a b p * det a b (foot p) ≤ 0) :
    distanceSq p a b < p 1 ^ 2 := by
  have hab : a ≠ b := fun h => hb (by rw [← h]; exact ha)
  rw [distanceSq, div_lt_iff₀ (lengthSq_pos hab)]
  have he : (det a b p - det a b (foot p)) ^ 2 = (b 0 - a 0) ^ 2 * (p 1) ^ 2 := by
    simp [det, ha]
    ring
  have hpos := mul_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero hp)
  simp only [lengthSq, ha, sub_zero]
  nlinarith only [he, hc, sq_nonneg (det a b (foot p)), hpos]

-- Among three ordered abscissae, some spoke has the other two crossing
-- expressions of opposite weak signs, independently of its third point.
private lemma no_crossing_triple {x : Fin 3 → ℝ} (hx : StrictMono x) (t : Fin 3 → ℝ)
    (h : ∀ i j, i ≠ j → 0 < t j * (x i * (x j - x i))) : False := by
  have h01 := hx (show (0 : Fin 3) < 1 by decide)
  have h12 := hx (show (1 : Fin 3) < 2 by decide)
  have h02 := h01.trans h12
  have bad (i j k : Fin 3) (hij : i ≠ j) (hkj : k ≠ j)
      (hi : 0 ≤ x i * (x j - x i)) (hk : x k * (x j - x k) ≤ 0) : False := by
    have ht := pos_of_mul_pos_left (h i j hij) hi
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le hk).not_gt (h k j hkj)
  by_cases hy : 0 ≤ x 1
  · by_cases h₀ : 0 ≤ x 0
    · exact bad 0 1 2 (by decide) (by decide) (mul_nonneg h₀ (sub_nonneg.mpr h01.le))
        (mul_nonpos_of_nonneg_of_nonpos (hy.trans h12.le) (sub_nonpos.mpr h12.le))
    · exact bad 1 2 0 (by decide) (by decide) (mul_nonneg hy (sub_nonneg.mpr h12.le))
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h₀) (sub_nonneg.mpr h02.le))
  · by_cases h₂ : 0 ≤ x 2
    · exact bad 1 0 2 (by decide) (by decide)
        (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hy) (sub_nonpos.mpr h01.le))
        (mul_nonpos_of_nonneg_of_nonpos h₂ (sub_nonpos.mpr h02.le))
    · exact bad 2 1 0 (by decide) (by decide)
        (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge h₂) (sub_nonpos.mpr h12.le))
        (mul_nonpos_of_nonpos_of_nonneg (h01.le.trans (le_of_not_ge hy)) (sub_nonneg.mpr h01.le))

-- A point on no ordinary line has an ordinary closest line.
private lemma closest_ordinary {S : Finset Point} {p a b : Point}
    (hp : p ∈ S) (hn : ∀ L ∈ ordinaryLines S, p ∉ L) (h : Closest S p a b) :
    line[ℝ, a, b] ∈ ordinaryLines S := by
  by_contra ho
  have hd := h.2.2.1
  have hab := endpoints_ne hd
  obtain ⟨c, hc, hcol, hca, hcb⟩ := exists_third h.1 h.2.1 hab ho
  let C : Finset Point := {a, b, c}
  let k := (det a b p)⁻¹
  have hk : k ≠ 0 := inv_ne_zero hd
  let T := frame a b p k
  have hT : Function.Injective T := frame_inj hab hk
  have hTp : T p = xy 0 1 := by
    apply point_ext <;> simp [T, frame, k, hd]
  have base {u : Point} (hu : u ∈ C) : u ∈ S ∧ det a b u = 0 := by
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact ⟨h.1, by simp [det]⟩
    · exact ⟨h.2.1, det_right _ _⟩
    · exact ⟨hc, hcol⟩
  have horiz {u : Point} (hu : u ∈ C) : T u 1 = 0 := by
    simp [T, frame, (base hu).2]
  let X := C.image fun u => T u 0
  have hX : X.card = 3 := by
    change (C.image fun u => T u 0).card = 3
    rw [Finset.card_image_of_injOn]
    · simp [C, hab, hca.symm, hcb.symm]
    · intro u hu v hv huv
      exact hT (point_ext huv ((horiz hu).trans (horiz hv).symm))
  let x := X.orderEmbOfFin hX
  have exists_base (i : Fin 3) : ∃ u ∈ C, T u = xy (x i) 0 := by
    obtain ⟨u, hu, hx⟩ := Finset.mem_image.mp (X.orderEmbOfFin_mem hX i)
    exact ⟨u, hu, point_ext hx (horiz hu)⟩
  choose u hu hTu using exists_base
  have exists_spoke (i : Fin 3) :
      ∃ w ∈ S, det p (u i) w = 0 ∧ w ≠ p ∧ w ≠ u i := by
    apply exists_third hp (base (hu i)).1
    · intro hp'
      have he := congrArg (fun z : Point => z 1) ((congrArg T hp').trans (hTu i))
      simp [hTp] at he
    · exact fun hm => hn _ hm (left_mem_affineSpan_pair ℝ _ _)
  choose w hw hwcol hwp hwu using exists_spoke
  let t (i : Fin 3) := 1 - T (w i) 1
  have hTw (i : Fin 3) : T (w i) = xy (t i * x i) (1 - t i) := by
    have he : det (T p) (T (u i)) (T (w i)) = 0 := by
      change det (frame a b p k p) (frame a b p k (u i)) (frame a b p k (w i)) = 0
      rw [det_frame, hwcol i, mul_zero]
    rw [hTp, hTu i] at he
    apply point_ext
    · simp [det] at he
      change T (w i) 0 = (1 - T (w i) 1) * x i
      nlinarith only [he]
    · change T (w i) 1 = 1 - (1 - T (w i) 1)
      ring
  have ht0 (i : Fin 3) : t i ≠ 0 := by
    intro ht
    apply hwp i
    apply hT
    simp [hTw i, hTp, ht]
  have ht1 (i : Fin 3) : t i ≠ 1 := by
    intro ht
    apply hwu i
    apply hT
    simp [hTw i, hTu i, ht]
  refine no_crossing_triple x.strictMono (fun j => t j * (1 - t j)) fun i j hij => ?_
  have hdet : det (T (u i)) (T (w j)) (T p) = t j * (x j - x i) := by
    rw [hTu i, hTw j, hTp]
    simp [det]
    ring
  have hfoot : det (T (u i)) (T (w j)) (foot (T p)) = (1 - t j) * x i := by
    rw [hTu i, hTw j, hTp]
    simp [det]
  have hne : det (T (u i)) (T (w j)) (T p) ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (ht0 j) (sub_ne_zero.mpr (x.injective.ne hij.symm))
  have hmin : (T p 1) ^ 2 ≤ distanceSq (T p) (T (u i)) (T (w j)) :=
    closest_frame hk h (base (hu i)).1 (hw j) hne
  refine lt_of_not_ge fun hsign => hmin.not_gt (closer_of_cross ?_ ?_ ?_ ?_)
  · rw [hTu i]
    rfl
  · simp [hTp]
  · simpa [hTw j] using (sub_ne_zero.mpr (ht1 j).symm)
  · rw [hdet, hfoot]
    nlinarith only [hsign]

private lemma same_sign {x y : ℝ} (h : decide (0 ≤ x) = decide (0 ≤ y)) : 0 ≤ x * y := by
  have he := decide_eq_decide.mp h
  by_cases hx : 0 ≤ x
  · exact mul_nonneg hx (he.mp hx)
  · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge (mt he.mpr hx))

private lemma det_eq_of_same_slope_sign {p q a : Point} (ha : a 1 = 0)
    (hp : p 1 ≠ 0) (hq : q 1 ≠ 0)
    (hs : 0 ≤ (p 1 * (p 0 - a 0)) * (q 1 * (q 0 - a 0)))
    (hpmin : det a q p ≠ 0 → p 1 ^ 2 ≤ distanceSq p a q)
    (hqmin : det a p q ≠ 0 → q 1 ^ 2 ≤ distanceSq q a p) :
    det a q p = 0 := by
  by_contra h
  have hf : det a p q = -det a q p := by unfold det; ring
  have hP : 0 < det a q p * det a q (foot p) :=
    lt_of_not_ge fun hc => (hpmin h).not_gt (closer_of_cross ha hp hq hc)
  have hQ : 0 < det a p q * det a p (foot q) :=
    lt_of_not_ge fun hc => (hqmin (by simpa [hf] using h)).not_gt (closer_of_cross ha hq hp hc)
  have he (u v : Point) : det a v (foot u) = -(v 1) * (u 0 - a 0) := by
    simp [det, ha]
  have hh := mul_pos hP hQ
  rw [hf, he, he] at hh
  nlinarith only [hh, mul_nonneg (sq_nonneg (det a q p)) hs]

private lemma horizontal_ext {a b p q : Point} (ha : a 1 = 0) (hb : b 1 = 0)
    (hab : a ≠ b) (hp : p 1 ≠ 0) (hpa : det a q p = 0) (hpb : det b q p = 0) : p = q := by
  have h : a 0 - b 0 ≠ 0 := sub_ne_zero.mpr (fun he => hab (point_ext he (ha.trans hb.symm)))
  simp [det, ha] at hpa
  simp [det, hb] at hpb
  have H : (a 0 - b 0) * (p 1 - q 1) = 0 := by linear_combination hpb - hpa
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h)
  rw [← hy] at hpa
  have Hx : p 1 * (p 0 - q 0) = 0 := by linear_combination -hpa
  exact point_ext (sub_eq_zero.mp ((mul_eq_zero.mp Hx).resolve_left hp)) hy

-- The two slope signs, one from each endpoint, determine an attached point.
private lemma closest_card (S : Finset Point) {a b : Point} (hab : a ≠ b) :
    (S.filter fun p => Closest S p a b).card ≤ 4 := by
  let T := frame a b a 1
  let sign (v p : Point) : Bool := decide (0 ≤ T p 1 * (T p 0 - T v 0))
  let key (p : Point) : Bool × Bool := (sign a p, sign b p)
  have hcard : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  rw [← hcard]
  apply Finset.card_le_card_of_injOn key (fun _ _ => Finset.mem_univ _)
  intro p hp q hq he
  obtain ⟨hpS, hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hq⟩ := Finset.mem_filter.mp hq
  have hp1 : T p 1 ≠ 0 := by simpa [T, frame] using hp.2.2.1
  have hq1 : T q 1 ≠ 0 := by simpa [T, frame] using hq.2.2.1
  have ha : T a 1 = 0 := by simp [T, frame, det]
  have hb : T b 1 = 0 := by simp [T, frame, det_right]
  have hT : Function.Injective T := frame_inj hab one_ne_zero
  have hdet {v : Point} (hv : v ∈ S) (hv0 : T v 1 = 0)
      (hs : sign v p = sign v q) : det (T v) (T q) (T p) = 0 :=
    det_eq_of_same_slope_sign hv0 hp1 hq1 (same_sign hs)
      (closest_frame one_ne_zero hp hv hqS) (closest_frame one_ne_zero hq hv hpS)
  exact hT (horizontal_ext ha hb (hT.ne hab) hp1
    (hdet hp.1 ha (congrArg Prod.fst he))
    (hdet hp.2.1 hb (congrArg Prod.snd he)))

private lemma linear_lower (S : Finset Point) (hs : ¬ Collinear ℝ (S : Set Point)) :
    S.card ≤ 6 * (ordinaryLines S).card := by
  let cover (L : AffineSubspace ℝ Point) :=
    S.filter fun p => p ∈ L ∨ ∃ a b, line[ℝ, a, b] = L ∧ Closest S p a b
  have hcover : S ⊆ (ordinaryLines S).biUnion cover := by
    intro p hp
    apply Finset.mem_biUnion.mpr
    by_cases h : ∃ L ∈ ordinaryLines S, p ∈ L
    · obtain ⟨L, hL, hmem⟩ := h
      exact ⟨L, hL, Finset.mem_filter.mpr ⟨hp, Or.inl hmem⟩⟩
    · obtain ⟨a, b, hab⟩ := exists_closest hs hp
      exact ⟨_, closest_ordinary hp (fun L hL hmem => h ⟨L, hL, hmem⟩) hab,
        Finset.mem_filter.mpr ⟨hp, Or.inr ⟨a, b, rfl, hab⟩⟩⟩
  have hcard (L : AffineSubspace ℝ Point) (hL : L ∈ ordinaryLines S) : (cover L).card ≤ 6 := by
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, htwo⟩ := mem_ordinaryLines.mp hL
    let A := S.filter fun p => p ∈ line[ℝ, a, b]
    let B := S.filter fun p => Closest S p a b
    have hsub : cover (line[ℝ, a, b]) ⊆ A ∪ B := by
      intro p hp
      obtain ⟨hpS, hp | ⟨u, v, heq, h⟩⟩ := Finset.mem_filter.mp hp
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hp⟩)
      · apply Finset.mem_union_right
        apply Finset.mem_filter.mpr
        refine ⟨hpS, ?_⟩
        have hends := (ordinary_iff ha hb hab).mp hL
        have hu := hends u h.1 ((mem_line hab).mp (heq ▸ left_mem_affineSpan_pair ℝ u v))
        have hv := hends v h.2.1 ((mem_line hab).mp (heq ▸ right_mem_affineSpan_pair ℝ u v))
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (endpoints_ne h.2.2.1 rfl).elim
        · exact h
        · exact h.swap
        · exact (endpoints_ne h.2.2.1 rfl).elim
    have hbound := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    have hB : B.card ≤ 4 := closest_card S hab
    change A.card = 2 at htwo
    omega
  calc
    S.card ≤ ((ordinaryLines S).biUnion cover).card := Finset.card_le_card hcover
    _ ≤ ∑ L ∈ ordinaryLines S, (cover L).card := Finset.card_biUnion_le
    _ ≤ ∑ _L ∈ ordinaryLines S, 6 := Finset.sum_le_sum hcard
    _ = _ := by simp [Nat.mul_comm]

end
end Ordinary210

theorem OMA.solution : type_of% @Erdos210.erdos_210.parts.ii := by
  refine ⟨Erdos210.f_isBigO, Asymptotics.IsBigO.of_bound 6 ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  obtain ⟨s, hs, hc, hf⟩ := Erdos210.f_attained hn
  have h := Ordinary210.linear_lower s hc
  rw [hs, hf] at h
  have hr : (n : ℝ) ≤ 6 * (Erdos210.f n : ℝ) := by exact_mod_cast h
  simpa using hr
