import OMAStatements.S_mo_489495
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.IntermediateValue

open Set
open scoped ENNReal NNReal

namespace OMA.S_mo_489495

variable {X : Type*} [MetricSpace X]

private theorem variation_split (f : ℝ → X) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    eVariationOn f (Icc a b) + eVariationOn f (Icc b c) =
      eVariationOn f (Icc a c) := by
  simpa using eVariationOn.Icc_add_Icc f (s := univ) hab hbc (mem_univ b)

private theorem pathLength_trans_le {x y z : X} (p : Path x y) (q : Path y z) :
    pathLength (p.trans q) ≤ pathLength p + pathLength q := by
  unfold pathLength
  rw [← variation_split _ (b := 1 / 2) (by norm_num) (by norm_num)]
  apply add_le_add
  · rw [eVariationOn.congr (s := Icc (0 : ℝ) (1 / 2)) (g := fun u => p.extend (2 * u))
      (fun u hu => Path.extend_trans_of_le_half p q hu.2)]
    exact eVariationOn.comp_le_of_monotoneOn _ (fun u : ℝ => 2 * u)
      (fun u _ v _ huv => by dsimp at *; linarith)
      (fun u hu => show 0 ≤ 2 * u ∧ 2 * u ≤ 1 by constructor <;> linarith [hu.1, hu.2])
  · rw [eVariationOn.congr (s := Icc (1 / 2 : ℝ) 1) (g := fun u => q.extend (2 * u - 1))
      (fun u hu => Path.extend_trans_of_half_le p q hu.1)]
    exact eVariationOn.comp_le_of_monotoneOn _ (fun u : ℝ => 2 * u - 1)
      (fun u _ v _ huv => by dsimp at *; linarith)
      (fun u hu => show 0 ≤ 2 * u - 1 ∧ 2 * u - 1 ≤ 1 by
        constructor <;> linarith [hu.1, hu.2])

private theorem detour_le_length {o x y : X} {r : ℝ} (p : Path x y)
    (hp : ∀ u : unitInterval, r ≤ dist o (p u)) : detour o r x y ≤ pathLength p :=
  (iInf_le _ p).trans (iInf_le _ hp)

private theorem edist_le_detour (o x y : X) (r : ℝ) : edist x y ≤ detour o r x y := by
  refine le_iInf (fun p => le_iInf (fun _ => ?_))
  simpa [pathLength] using eVariationOn.edist_le (p.extend : ℝ → X)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)

private theorem detour_triangle (o x y z : X) (r : ℝ) :
    detour o r x z ≤ detour o r x y + detour o r y z := by
  simp only [detour, ENNReal.iInf_add]
  refine le_iInf (fun (p : Path x y) => le_iInf (fun hp => ?_))
  simp only [ENNReal.add_iInf]
  refine le_iInf (fun (q : Path y z) => le_iInf (fun hq => ?_))
  refine (detour_le_length (p.trans q) ?_).trans (pathLength_trans_le p q)
  intro u
  have hm : (p.trans q) u ∈ range p ∪ range q := by
    rw [← Path.trans_range]
    exact mem_range_self u
  rcases hm with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [← hv]
    exact hp v
  · rw [← hv]
    exact hq v

private theorem segment_distance_le {x y : X} {p : Path x y}
    (hp : ∀ u v : unitInterval, dist (p u) (p v) = dist x y * dist u v)
    (u v : unitInterval) : dist (p u) (p v) ≤ dist x y := by
  have huv : dist u v ≤ 1 := by
    change |(u : ℝ) - (v : ℝ)| ≤ 1
    apply abs_le.mpr
    constructor <;> linarith [u.2.1, u.2.2, v.2.1, v.2.2]
  rw [hp]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left huv (dist_nonneg (x := x) (y := y))

private theorem detour_le_geodesic (hg : HasGeodesicSegments X) {o x y : X} {r : ℝ}
    (h : r + dist x y ≤ max (dist o x) (dist o y)) :
    detour o r x y ≤ ENNReal.ofReal (dist x y) := by
  obtain ⟨p, hp⟩ := hg x y
  have havoid (u : unitInterval) : r ≤ dist o (p u) := by
    have hx := dist_triangle o (p u) x
    have hy := dist_triangle o (p u) y
    have hux := segment_distance_le hp u 0
    have huy := segment_distance_le hp u 1
    rw [p.source] at hux
    rw [p.target] at huy
    rcases le_total (dist o x) (dist o y) with hxy | hyx
    · rw [max_eq_right hxy] at h
      linarith
    · rw [max_eq_left hyx] at h
      linarith
  refine (detour_le_length p havoid).trans ?_
  have hl : LipschitzOnWith (dist x y).toNNReal (p.extend : ℝ → X) (Icc 0 1) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [Real.coe_toNNReal _ dist_nonneg, p.extend_apply hu, p.extend_apply hv, hp] <;> exact le_rfl
  have hv := hl.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (fun _ h => h)
  change eVariationOn (p.extend : ℝ → X) (Icc 0 1) ≤ (↑(dist x y).toNNReal : ℝ≥0∞)
  simpa only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one,
    mul_one] using hv

private def OnRadialSegment (o p x : X) (s : ℝ) : Prop :=
  dist o x = s ∧ dist o x + dist x p = dist o p

private theorem exists_radialPoint (hg : HasGeodesicSegments X) {o p : X} {s : ℝ}
    (hs : 0 ≤ s) (hps : s ≤ dist o p) : ∃ x, OnRadialSegment o p x s := by
  by_cases hzero : dist o p = 0
  · exact ⟨o, by constructor <;> simp [show s = 0 by linarith]⟩
  have hpos : 0 < dist o p := lt_of_le_of_ne dist_nonneg (Ne.symm hzero)
  obtain ⟨σ, hσ⟩ := hg o p
  let u : unitInterval :=
    ⟨s / dist o p, div_nonneg hs hpos.le, (div_le_one hpos).mpr hps⟩
  refine ⟨σ u, ?_, ?_⟩
  · have h := hσ 0 u
    rw [σ.source] at h
    change dist o (σ u) = dist o p * |0 - s / dist o p| at h
    rwa [zero_sub, abs_neg, abs_of_nonneg (div_nonneg hs hpos.le), mul_div_cancel₀ _ hzero] at h
  · have h₁ := hσ 0 u
    have h₂ := hσ u 1
    rw [σ.source] at h₁
    rw [σ.target] at h₂
    change dist o (σ u) = dist o p * |0 - s / dist o p| at h₁
    change dist (σ u) p = dist o p * |s / dist o p - 1| at h₂
    rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg hs hpos.le)] at h₁
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hpos).mpr hps))]
      at h₂
    rw [h₁, h₂]
    ring

private theorem projected_dist_le {δ s B R : ℝ} {o p q x y : X}
    (hδ : ∀ a b c d : X,
      min (gromovProduct a b c) (gromovProduct a c d) ≤ gromovProduct a b d + δ)
    (hp : R ≤ dist o p) (hq : R ≤ dist o q) (hpq : dist p q ≤ B)
    (hx : OnRadialSegment o p x s) (hy : OnRadialSegment o q y s)
    (hR : s + B / 2 ≤ R) (hδ₀ : 0 ≤ δ) :
    dist x y ≤ 4 * δ := by
  have hxp : gromovProduct o x p = s := by
    unfold gromovProduct
    linarith [hx.1, hx.2]
  have hqy : gromovProduct o q y = s := by
    unfold gromovProduct
    linarith [hy.1, hy.2, dist_comm q y]
  have hpq' : s ≤ gromovProduct o p q := by
    unfold gromovProduct
    linarith
  have hxq := hδ o x p q
  rw [hxp, min_eq_left hpq'] at hxq
  have hxy := hδ o x q y
  rw [hqy] at hxy
  have hm : s - δ ≤ min (gromovProduct o x q) s :=
    le_min (by linarith) (by linarith)
  have h := hm.trans hxy
  unfold gromovProduct at h
  linarith [hx.1, hy.1]

/-- An outer path of length below `(n + 1) * B` needs at most `n + 1` links of
length at most `B` before projection. -/
private theorem projected_path_bound (hg : HasGeodesicSegments X) {o : X}
    {δ r C B R : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ a b c d : X,
      min (gromovProduct a b c) (gromovProduct a c d) ≤ gromovProduct a b d + δ)
    (hC : 4 * δ ≤ C) (hB : 0 < B) (hs : 0 ≤ r + C) (hR : r + C + B / 2 ≤ R)
    {f : ℝ → X} (hf : Continuous f) :
    ∀ (n : ℕ) {a b : ℝ} {x y : X}, a ≤ b →
      (∀ u ∈ Icc a b, R ≤ dist o (f u)) →
      OnRadialSegment o (f a) x (r + C) → OnRadialSegment o (f b) y (r + C) →
      eVariationOn f (Icc a b) < ENNReal.ofReal (((n : ℝ) + 1) * B) →
      detour o r x y ≤ ENNReal.ofReal (((n : ℝ) + 1) * C) := by
  have hc : 0 ≤ C := by linarith
  have hsR : r + C ≤ R := by linarith
  have link {p q x y : X} (hp : R ≤ dist o p) (hq : R ≤ dist o q)
      (hx : OnRadialSegment o p x (r + C)) (hy : OnRadialSegment o q y (r + C))
      (hpq : dist p q ≤ B) : detour o r x y ≤ ENNReal.ofReal C := by
    have hxy := projected_dist_le hδ hp hq hpq hx hy hR hδ₀
    refine (detour_le_geodesic hg ?_).trans (ENNReal.ofReal_le_ofReal (hxy.trans hC))
    exact (show r + dist x y ≤ dist o x by linarith [hx.1]).trans (le_max_left _ _)
  intro n
  induction n with
  | zero =>
      intro a b x y hab hout hx hy hlen
      have he := eVariationOn.edist_le f (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      rw [edist_dist] at he
      have hlt : ENNReal.ofReal (dist (f a) (f b)) < ENNReal.ofReal B := by
        simpa using he.trans_lt hlen
      have hclose := (ENNReal.ofReal_lt_ofReal_iff hB).mp hlt
      simpa using link (hout a ⟨le_rfl, hab⟩) (hout b ⟨hab, le_rfl⟩) hx hy hclose.le
  | succ n ih =>
      intro a b x y hab hout hx hy hlen
      have ha := hout a ⟨le_rfl, hab⟩
      have hb := hout b ⟨hab, le_rfl⟩
      by_cases hclose : dist (f a) (f b) ≤ B
      · refine (link ha hb hx hy hclose).trans (ENNReal.ofReal_le_ofReal ?_)
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith
      have hcontinuous : Continuous fun u => dist (f a) (f u) :=
        continuous_const.dist hf
      obtain ⟨c, hcI, hdist⟩ := intermediate_value_Icc hab hcontinuous.continuousOn
        (show B ∈ Icc (dist (f a) (f a)) (dist (f a) (f b)) by
          rw [dist_self]
          exact ⟨hB.le, (lt_of_not_ge hclose).le⟩)
      have hz := hout c hcI
      obtain ⟨z, hproj⟩ := exists_radialPoint hg hs (hsR.trans hz)
      have hleft := eVariationOn.edist_le f (left_mem_Icc.mpr hcI.1)
        (right_mem_Icc.mpr hcI.1)
      change dist (f a) (f c) = B at hdist
      rw [edist_dist, hdist] at hleft
      have hsmall : eVariationOn f (Icc c b) < ENNReal.ofReal (((n : ℝ) + 1) * B) := by
        by_contra! hbig
        have hsum := add_le_add hleft hbig
        rw [← ENNReal.ofReal_add hB.le (by positivity), variation_split f hcI.1 hcI.2] at hsum
        have heq : B + ((n : ℝ) + 1) * B = ((↑(n + 1) : ℝ) + 1) * B := by
          push_cast
          ring
        rw [heq] at hsum
        exact (not_lt_of_ge hsum) hlen
      have htail := ih hcI.2 (fun u hu => hout u ⟨hcI.1.trans hu.1, hu.2⟩) hproj hy hsmall
      calc
        detour o r x y ≤ detour o r x z + detour o r z y := detour_triangle o x z y r
        _ ≤ ENNReal.ofReal C + ENNReal.ofReal (((n : ℝ) + 1) * C) :=
          add_le_add (link ha hz hx hproj hdist.le) htail
        _ = ENNReal.ofReal (((↑(n + 1) : ℝ) + 1) * C) := by
          rw [← ENNReal.ofReal_add hc (by positivity)]
          congr 1
          push_cast
          ring

private theorem ray_dist {γ : ℝ≥0 → X} (hγ : Isometry γ) {a b : ℝ≥0} (hab : a ≤ b) :
    dist (γ a) (γ b) = (b : ℝ) - (a : ℝ) := by
  rw [hγ.dist_eq]
  change |(a : ℝ) - (b : ℝ)| = _
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  rw [abs_of_nonpos (sub_nonpos.mpr hab')]
  ring

private theorem ray_radius {γ : ℝ≥0 → X} (hγ : Isometry γ) (b : ℝ≥0) :
    dist (γ 0) (γ b) = (b : ℝ) := by
  simpa using ray_dist hγ (by positivity : 0 ≤ b)

private theorem outer_length_bound (hg : HasGeodesicSegments X) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ a b c d : X,
      min (gromovProduct a b c) (gromovProduct a c d) ≤ gromovProduct a b d + δ)
    {o x y p₀ q₀ : X} {r C R : ℝ} (hC : 4 * δ ≤ C) (hCpos : 0 < C)
    (hs : 0 ≤ r + C) (hR : r + C + (8 * C) / 2 ≤ R)
    (hx : OnRadialSegment o p₀ x (r + C)) (hy : OnRadialSegment o q₀ y (r + C))
    (p : Path p₀ q₀) (hp : ∀ u : unitInterval, R ≤ dist o (p u))
    (hfinite : pathLength p ≠ ⊤) :
    detour o r x y ≤ ENNReal.ofReal ((pathLength p).toReal / 8 + C) := by
  let L := (pathLength p).toReal
  let B : ℝ := 8 * C
  let n : ℕ := ⌊L / B⌋₊
  have hB : 0 < B := by dsimp [B]; positivity
  have hfloor : (n : ℝ) ≤ L / B := Nat.floor_le (by positivity)
  have hn : L < ((n : ℝ) + 1) * B :=
    (div_lt_iff₀ hB).mp (Nat.lt_floor_add_one (L / B))
  have hlen : pathLength p < ENNReal.ofReal (((n : ℝ) + 1) * B) := by
    rw [← ENNReal.ofReal_toReal hfinite]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hn
  have hproj := projected_path_bound hg hδ₀ hδ hC hB hs hR
    p.continuous_extend n (a := 0) (b := 1) zero_le_one
    (fun u hu => by rw [p.extend_apply hu]; exact hp ⟨u, hu⟩)
    (by simpa using hx) (by simpa using hy) hlen
  refine hproj.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmul := (le_div_iff₀ hB).mp hfloor
  dsimp only [B] at hmul
  linarith [show (n : ℝ) * (8 * C) = 8 * ((n : ℝ) * C) by ring]

end OMA.S_mo_489495

open OMA.S_mo_489495

theorem OMA.solution : type_of% @OMA.S_mo_489495.main := by
  intro X _ hg hhyper
  obtain ⟨δ, hδ₀, hδ⟩ := hhyper
  let C : ℝ≥0 := ⟨4 * δ + 1, by positivity⟩
  have hC : 4 * δ ≤ (C : ℝ) := by
    change 4 * δ ≤ 4 * δ + 1
    linarith
  have hCpos : 0 < (C : ℝ) := by
    change 0 < 4 * δ + 1
    positivity
  refine ⟨8 * C, 16 * C, ?_⟩
  intro γ η hγ hη hbase r t _ ht hsep
  let o := γ 0
  let s := r + C
  let R := r + t
  have hrs : r ≤ s := by dsimp [s]; exact le_add_of_nonneg_right (by positivity)
  have hsr : s ≤ R := by
    have ht' : 8 * (C : ℝ) < (t : ℝ) := by exact_mod_cast ht
    change (r : ℝ) + (C : ℝ) ≤ (r : ℝ) + (t : ℝ)
    linarith
  have hR : (r : ℝ) + (C : ℝ) + (8 * (C : ℝ)) / 2 ≤ (R : ℝ) := by
    have ht' : 8 * (C : ℝ) < (t : ℝ) := by exact_mod_cast ht
    change (r : ℝ) + (C : ℝ) + (8 * (C : ℝ)) / 2 ≤ (r : ℝ) + (t : ℝ)
    linarith
  have hγrad (a : ℝ≥0) : dist o (γ a) = a := ray_radius hγ a
  have hηrad (a : ℝ≥0) : dist o (η a) = a := by
    rw [show o = η 0 from hbase]
    exact ray_radius hη a
  have hx : OnRadialSegment o (γ R) (γ s) ((r : ℝ) + C) := by
    constructor
    · exact hγrad s
    · rw [hγrad, ray_dist hγ hsr, hγrad]
      ring
  have hy : OnRadialSegment o (η R) (η s) ((r : ℝ) + C) := by
    constructor
    · exact hηrad s
    · rw [hηrad, ray_dist hη hsr, hηrad]
      ring
  have hstart : detour o r (γ r) (γ s) ≤ ENNReal.ofReal (C : ℝ) := by
    have he : dist (γ r) (γ s) = (C : ℝ) := by
      rw [ray_dist hγ hrs]
      change (r : ℝ) + (C : ℝ) - (r : ℝ) = (C : ℝ)
      ring
    have h := detour_le_geodesic hg (o := o) (r := (r : ℝ))
      (show (r : ℝ) + dist (γ r) (γ s) ≤ max (dist o (γ r)) (dist o (γ s)) by
        rw [he, hγrad, hγrad]
        exact le_max_right (r : ℝ) (s : ℝ))
    rwa [he] at h
  have hend : detour o r (η s) (η r) ≤ ENNReal.ofReal (C : ℝ) := by
    have he : dist (η s) (η r) = (C : ℝ) := by
      rw [dist_comm, ray_dist hη hrs]
      change (r : ℝ) + (C : ℝ) - (r : ℝ) = (C : ℝ)
      ring
    have h := detour_le_geodesic hg (o := o) (r := (r : ℝ))
      (show (r : ℝ) + dist (η s) (η r) ≤ max (dist o (η s)) (dist o (η r)) by
        rw [he, hηrad, hηrad]
        exact le_max_left (s : ℝ) (r : ℝ))
    rwa [he] at h
  let inner := detour o r (γ r) (η r)
  let outer := detour o R (γ R) (η R)
  change outer = ⊤ ∨ 2 * inner < outer
  have hsep' : 16 * (C : ℝ) < dist (γ r) (η r) := by simpa using hsep
  have hbig : 4 * inner ≤ outer := by
    refine le_iInf (fun p => le_iInf (fun hp => ?_))
    by_cases hfinite : pathLength p = ⊤
    · exact hfinite ▸ le_top
    have hm := outer_length_bound hg hδ₀ hδ hC hCpos (by positivity) hR hx hy p hp hfinite
    let L := (pathLength p).toReal
    have hbound : inner ≤ ENNReal.ofReal (L / 8 + 3 * (C : ℝ)) := by
      calc
        inner ≤ detour o r (γ r) (γ s) + (detour o r (γ s) (η s) + detour o r (η s) (η r)) :=
          (detour_triangle o (γ r) (γ s) (η r) r).trans
            (add_le_add le_rfl (detour_triangle o (γ s) (η s) (η r) r))
        _ ≤ ENNReal.ofReal (C : ℝ) +
            (ENNReal.ofReal (L / 8 + (C : ℝ)) + ENNReal.ofReal (C : ℝ)) :=
          add_le_add hstart (add_le_add hm hend)
        _ = ENNReal.ofReal (L / 8 + 3 * (C : ℝ)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    have hin : inner ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbound
    have hil := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at hil
    have hid := ENNReal.toReal_mono hin (edist_le_detour o (γ r) (η r) r)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at hid
    have h4fin : 4 * inner ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hin
    rw [← ENNReal.ofReal_toReal h4fin]
    apply ENNReal.ofReal_le_of_le_toReal
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    change 4 * inner.toReal ≤ L
    linarith
  by_cases hout : outer = ⊤
  · exact Or.inl hout
  have hin : inner ≠ ⊤ := by
    intro hi
    exact hout (top_unique (by simpa [hi] using hbig))
  have hends : γ r ≠ η r := by
    intro he
    rw [he, dist_self] at hsep'
    linarith
  have hin₀ : inner ≠ 0 :=
    ne_of_gt ((edist_pos.mpr hends).trans_le (edist_le_detour o (γ r) (η r) r))
  exact Or.inr ((ENNReal.mul_lt_mul_left hin₀ hin (by norm_num : (2 : ℝ≥0∞) < 4)).trans_le hbig)
