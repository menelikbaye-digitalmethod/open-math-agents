import OMAStatements.S_mo_439317
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_439317

section

variable {K : Type*} [Field K]

private theorem pairing_interpolate (k t : K) (a b c d e : K × K) :
    linePairing k a (interpolate b c t) d e =
      (1 - t) * linePairing k a b d e + t * linePairing k a c d e := by
  simp only [linePairing, lineCoefficients, interpolate]
  ring

private theorem pairing_self_start (k : K) (a b c : K × K) :
    linePairing k a a b c = 0 := by
  simp only [linePairing, lineCoefficients]
  ring

private theorem orientation_cyclic (a b c : K × K) :
    orientation b c a = orientation a b c := by
  simp only [orientation]
  ring

/-- An altitude through a foot with parameter `t` imposes a relation between two
oriented subtriangle areas. -/
private theorem altitude_area_relation {k t : K} {a b c h : K × K}
    (hf : AltitudeEquation k a b c (interpolate b c t))
    (hs : linePairing k a c b c - linePairing k a b b c ≠ 0)
    (hn : orientation a b c ≠ 0) :
    AltitudeEquation k a b c h ↔ t * orientation a h c = (1 - t) * orientation a b h := by
  unfold AltitudeEquation at hf ⊢
  rw [pairing_interpolate] at hf
  let delta := linePairing k a c b c - linePairing k a b b c
  have hb : linePairing k a b b c = -t * delta := by
    dsimp only [delta]
    linear_combination hf
  have hc : linePairing k a c b c = (1 - t) * delta := by
    dsimp only [delta]
    linear_combination hf
  have harea :
      orientation a b c * linePairing k a h b c =
        orientation a h c * linePairing k a b b c +
        orientation a b h * linePairing k a c b c := by
    simp only [orientation, linePairing, lineCoefficients]
    ring
  rw [hb, hc] at harea
  constructor
  · intro hh
    rw [hh, mul_zero] at harea
    have hzero :
        (t * orientation a h c - (1 - t) * orientation a b h) * delta = 0 := by
      linear_combination harea
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hs)
  · intro hr
    have hzero : orientation a b c * linePairing k a h b c = 0 := by
      linear_combination harea - delta * hr
    exact (mul_eq_zero.mp hzero).resolve_left hn

/-- Symmetry of the line pairing gives a cyclic identity for the altitude equations. -/
private theorem cyclic_pairing (k : K) (a b c h : K × K) :
    linePairing k a h b c + linePairing k b h c a + linePairing k c h a b = 0 := by
  simp only [linePairing, lineCoefficients]
  ring

private theorem altitude_intersection_unique {k t s : K} {a b c h w : K × K}
    (ht : t ≠ 0) (hs : 1 - s ≠ 0) (hd : 1 - s + s * t ≠ 0)
    (hn : orientation a b c ≠ 0)
    (hbc : linePairing k a c b c - linePairing k a b b c ≠ 0)
    (hca : linePairing k b a c a - linePairing k b c c a ≠ 0)
    (hAt : AltitudeEquation k a b c (interpolate b c t))
    (hBs : AltitudeEquation k b c a (interpolate c a s))
    (ha : AltitudeEquation k a b c h) (hb : AltitudeEquation k b c a h)
    (wa : AltitudeEquation k a b c w) (wb : AltitudeEquation k b c a w) : h = w := by
  let x := fun p : K × K => orientation p b c
  let y := fun p : K × K => orientation a p c
  let z := fun p : K × K => orientation a b p
  have hsplit (p : K × K) : x p + y p + z p = orientation a b c := by
    simp only [x, y, z, orientation]
    ring
  have areaA (p : K × K) (hp : AltitudeEquation k a b c p) :
      t * y p = (1 - t) * z p :=
    (altitude_area_relation hAt hbc hn).1 hp
  have areaB (p : K × K) (hp : AltitudeEquation k b c a p) :
      s * z p = (1 - s) * x p := by
    have hn' : orientation b c a ≠ 0 := by rwa [orientation_cyclic a b c]
    have hrel := (altitude_area_relation hBs hca hn').1 hp
    simpa only [x, z, orientation_cyclic a b p, orientation_cyclic p b c] using hrel
  have areaC (p : K × K) (hpA : AltitudeEquation k a b c p) (hpB : AltitudeEquation k b c a p) :
      (1 - s + s * t) * z p = t * (1 - s) * orientation a b c := by
    linear_combination t * (1 - s) * hsplit p - (1 - s) * areaA p hpA + t * areaB p hpB
  have hz : z h = z w := mul_left_cancel₀ hd ((areaC h ha hb).trans (areaC w wa wb).symm)
  have hy : y h = y w := by
    apply mul_left_cancel₀ ht
    rw [areaA h ha, areaA w wa, hz]
  have hx : x h = x w := by
    apply mul_left_cancel₀ hs
    rw [← areaB h hb, ← areaB w wb, hz]
  have coords₁ (p : K × K) :
      orientation a b c * p.1 = x p * a.1 + y p * b.1 + z p * c.1 := by
    simp only [x, y, z, orientation]
    ring
  have coords₂ (p : K × K) :
      orientation a b c * p.2 = x p * a.2 + y p * b.2 + z p * c.2 := by
    simp only [x, y, z, orientation]
    ring
  apply Prod.ext
  · apply mul_left_cancel₀ hn
    rw [coords₁, coords₁, hx, hy, hz]
  · apply mul_left_cancel₀ hn
    rw [coords₂, coords₂, hx, hy, hz]

variable [LinearOrder K] [IsOrderedRing K]

private theorem interpolate_mem {S : Set (K × K)} (hS : Convex K S)
    {a b : K × K} (ha : a ∈ S) (hb : b ∈ S) {t : K} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    interpolate a b t ∈ S := by
  change (1 - t) • a + t • b ∈ S
  exact (convex_iff_add_mem.mp hS) ha hb (sub_nonneg.mpr ht₁) ht₀ (sub_add_cancel 1 t)

/-- The altitude equation cannot vanish identically along the opposite side.
Otherwise both endpoints would be perpendicular feet. -/
private theorem pairing_endpoint_difference_ne_zero (G : NeutralPlane K)
    {a b c : K × K} (ha : a ∈ G.points) (hb : b ∈ G.points) (hc : c ∈ G.points)
    (hTriangle : orientation a b c ≠ 0) {t : K}
    (hFoot : AltitudeEquation G.metric a b c (interpolate b c t)) :
    linePairing G.metric a c b c - linePairing G.metric a b b c ≠ 0 := by
  intro hzero
  have hsame := sub_eq_zero.mp hzero
  unfold AltitudeEquation at hFoot
  rw [pairing_interpolate, hsame] at hFoot
  have hLeft : linePairing G.metric a b b c = 0 := by
    linear_combination hFoot
  have hRight : linePairing G.metric a c b c = 0 := hsame.trans hLeft
  have hColLeft : orientation b c b = 0 := by
    unfold orientation
    ring
  have hColRight : orientation b c c = 0 := by
    unfold orientation
    ring
  obtain ⟨_, _, hUnique⟩ := G.perpendicularFoot a ha b hb c hc hTriangle
  have hbc := (hUnique b ⟨hb, hColLeft, hLeft⟩).trans (hUnique c ⟨hc, hColRight, hRight⟩).symm
  apply hTriangle
  rw [hbc]
  unfold orientation
  ring

/-- For an interior foot, the coordinate equation defines exactly the line
through the vertex and the foot. -/
private theorem altitude_equation_iff_on_altitude (G : NeutralPlane K)
    {a b c h : K × K} (ha : a ∈ G.points) (hb : b ∈ G.points) (hc : c ∈ G.points)
    (hn : orientation a b c ≠ 0) {t : K} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hFoot : AltitudeEquation G.metric a b c (interpolate b c t))
    (hDelta : linePairing G.metric a c b c - linePairing G.metric a b b c ≠ 0) :
    AltitudeEquation G.metric a b c h ↔ OnAltitude G a b c h := by
  let d := interpolate b c t
  have hd : d ∈ G.points := interpolate_mem G.convex hb hc ht₀.le ht₁.le
  have hSide : orientation b c d = 0 := by
    simp only [d, orientation, interpolate]
    ring
  have hDet : orientation a d h =
      (1 - t) * orientation a b h - t * orientation a h c := by
    simp only [d, orientation, interpolate]
    ring
  have hLine : AltitudeEquation G.metric a b c h ↔ orientation a d h = 0 :=
    (altitude_area_relation hFoot hDelta hn).trans (by
      rw [hDet, sub_eq_zero]
      exact eq_comm)
  constructor
  · intro hh
    exact ⟨d, hd, hSide, hFoot, hLine.1 hh⟩
  · rintro ⟨foot, hfoot, hfootSide, hfootPerp, hfootLine⟩
    obtain ⟨_, _, unique⟩ := G.perpendicularFoot a ha b hb c hc hn
    have heq := (unique foot ⟨hfoot, hfootSide, hfootPerp⟩).trans
      (unique d ⟨hd, hSide, hFoot⟩).symm
    exact hLine.2 (heq ▸ hfootLine)

end

theorem OMA.solution : type_of% @OMA.S_mo_439317.main := by
  intro K instField instOrder instOrdered G a ha b hb c hc hTriangle hA hB hC
  let k := G.metric
  obtain ⟨t, ht₀, ht₁, hFootA⟩ := hA
  obtain ⟨s, hs₀, hs₁, hFootB⟩ := hB
  obtain ⟨r, hr₀, hr₁, hFootC⟩ := hC
  let d := interpolate b c t
  let e := interpolate c a s
  have hdS : d ∈ G.points := interpolate_mem G.convex hb hc ht₀.le ht₁.le
  let den := 1 - s + s * t
  have hden : 0 < den := add_pos (sub_pos.mpr hs₁) (mul_pos hs₀ ht₀)
  let u := (1 - s) / den
  let v := t / den
  have hu₀ : 0 < u := div_pos (sub_pos.mpr hs₁) hden
  have hu₁ : u < 1 :=
    (div_lt_one₀ hden).mpr (lt_add_of_pos_right _ (mul_pos hs₀ ht₀))
  let h := interpolate a d u
  have heq : h = interpolate b e v := by
    apply Prod.ext <;>
      simp only [h, d, e, u, v, interpolate] <;>
      field_simp [ne_of_gt hden] <;>
      dsimp only [den] <;>
      ring
  have hAltA : AltitudeEquation k a b c h := by
    change AltitudeEquation k a b c d at hFootA
    unfold AltitudeEquation at hFootA ⊢
    simp only [h, pairing_interpolate, pairing_self_start, hFootA, mul_zero, add_zero]
  have hAltB : AltitudeEquation k b c a h := by
    change AltitudeEquation k b c a e at hFootB
    unfold AltitudeEquation at hFootB ⊢
    rw [heq]
    simp only [pairing_interpolate, pairing_self_start, hFootB, mul_zero, add_zero]
  have hAltC : AltitudeEquation k c a b h := by
    unfold AltitudeEquation at hAltA hAltB ⊢
    simpa only [hAltA, hAltB, add_zero, zero_add] using cyclic_pairing k a b c h
  have hTriangleB : orientation b c a ≠ 0 := by rwa [orientation_cyclic a b c]
  have hTriangleC : orientation c a b ≠ 0 := by
    rwa [orientation_cyclic b c a, orientation_cyclic a b c]
  have hDeltaA := pairing_endpoint_difference_ne_zero G ha hb hc hTriangle hFootA
  have hDeltaB := pairing_endpoint_difference_ne_zero G hb hc ha hTriangleB hFootB
  have hDeltaC := pairing_endpoint_difference_ne_zero G hc ha hb hTriangleC hFootC
  have hOnA (p : K × K) :=
    altitude_equation_iff_on_altitude G ha hb hc hTriangle ht₀ ht₁ hFootA hDeltaA (h := p)
  have hOnB (p : K × K) :=
    altitude_equation_iff_on_altitude G hb hc ha hTriangleB hs₀ hs₁ hFootB hDeltaB (h := p)
  have hOnC :=
    altitude_equation_iff_on_altitude G hc ha hb hTriangleC hr₀ hr₁ hFootC hDeltaC (h := h)
  refine ⟨h, ⟨interpolate_mem G.convex ha hdS hu₀.le hu₁.le,
    (hOnA h).1 hAltA, (hOnB h).1 hAltB, hOnC.1 hAltC⟩, ?_⟩
  rintro w ⟨_, hwA, hwB, _⟩
  exact altitude_intersection_unique ht₀.ne' (sub_pos.mpr hs₁).ne' hden.ne' hTriangle
    hDeltaA hDeltaB hFootA hFootB
    ((hOnA w).2 hwA) ((hOnB w).2 hwB) hAltA hAltB
