import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
Proof of Erdos1082.erdos_1082.parts.i.R1.H2.R1.H2.R1.H3.R1.H3.R1.H4.

Given a critical non-trilinear planar point set A of diameter M with distanceMultiplicity A M <= 5,
distinctDistances A <= 6, and a 5-cycle of diameter edges (a, b, c, d, e):
1. All remaining pairs of distinct points in A have scaled squared distance strictly between 0 and 1
   and belonging to a 5-element set D.
2. Coordinate identities in R^2 establish symmetry of adjacent and opposite short chords of the
   diameter pentagon, forcing either all 5 chords distinct (H2 => A.card <= 6), all 5 equal
   satisfying a^2 - 3a + 1 = 0 (H1 => A.card <= 13), or the pattern ![a, a, b, (a-1)^2, b]
   (H3 => A.card <= 13).
-/

namespace Erdos1082H4Proof

open EuclideanGeometry OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1

private lemma sum_sq_eq_zero {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 :=
  ⟨sq_eq_zero_iff.mp (by nlinarith only [h, sq_nonneg y]),
   sq_eq_zero_iff.mp (by nlinarith only [h, sq_nonneg x])⟩

private lemma dist_sq_eq (x y : ℝ²) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma orth_2d_identity (u0 u1 v0 v1 z0 z1 : ℝ) (huv : u0 * v0 + u1 * v1 = 0) :
    (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) * (z0 ^ 2 + z1 ^ 2) =
      (v0 ^ 2 + v1 ^ 2) * (u0 * z0 + u1 * z1) ^ 2 +
        (u0 ^ 2 + u1 ^ 2) * (v0 * z0 + v1 * z1) ^ 2 := by
  have h1 : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) = (u0 * v1 - u1 * v0) ^ 2 := by
    have ha : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) =
        (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 := by ring
    rw [ha, huv]
    ring
  have h2 : (u0 * v1 - u1 * v0) ^ 2 * (z0 ^ 2 + z1 ^ 2) =
      (v0 ^ 2 + v1 ^ 2) * (u0 * z0 + u1 * z1) ^ 2 +
        (u0 ^ 2 + u1 ^ 2) * (v0 * z0 + v1 * z1) ^ 2 -
        2 * (u0 * v0 + u1 * v1) * (u0 * z0 + u1 * z1) * (v0 * z0 + v1 * z1) := by ring
  rw [h1, h2, huv]
  ring

private lemma unit_pair_symm {u0 u1 v0 v1 e0 e1 c : ℝ}
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (hv : v0 ^ 2 + v1 ^ 2 = 1) (he : e0 ^ 2 + e1 ^ 2 = 1)
    (hue : u0 * e0 + u1 * e1 = c) (hve : v0 * e0 + v1 * e1 = c) :
    (u0 = v0 ∧ u1 = v1) ∨ (u0 + v0 = 2 * c * e0 ∧ u1 + v1 = 2 * c * e1) := by
  let d0 := u0 - c * e0
  let d1 := u1 - c * e1
  let f0 := v0 - c * e0
  let f1 := v1 - c * e1
  have hde : d0 * e0 + d1 * e1 = 0 := by
    change (u0 - c * e0) * e0 + (u1 - c * e1) * e1 = 0
    linear_combination hue - c * he
  have hfe : f0 * e0 + f1 * e1 = 0 := by
    change (v0 - c * e0) * e0 + (v1 - c * e1) * e1 = 0
    linear_combination hve - c * he
  have hdet_mul0 : (d0 * f1 - d1 * f0) * e0 = 0 := by
    linear_combination f1 * hde - d1 * hfe
  have hdet_mul1 : (d0 * f1 - d1 * f0) * e1 = 0 := by
    linear_combination d0 * hfe - f0 * hde
  have hdet_sq : (d0 * f1 - d1 * f0) ^ 2 = 0 := by
    have h0 : (d0 * f1 - d1 * f0) ^ 2 * (e0 ^ 2 + e1 ^ 2) =
        ((d0 * f1 - d1 * f0) * e0) ^ 2 + ((d0 * f1 - d1 * f0) * e1) ^ 2 := by ring
    rw [he, mul_one, hdet_mul0, hdet_mul1] at h0
    linarith only [h0]
  have hd_sq : d0 ^ 2 + d1 ^ 2 = 1 - c ^ 2 := by
    change (u0 - c * e0) ^ 2 + (u1 - c * e1) ^ 2 = 1 - c ^ 2
    linear_combination hu - 2 * c * hue + c ^ 2 * he
  have hf_sq : f0 ^ 2 + f1 ^ 2 = 1 - c ^ 2 := by
    change (v0 - c * e0) ^ 2 + (v1 - c * e1) ^ 2 = 1 - c ^ 2
    linear_combination hv - 2 * c * hve + c ^ 2 * he
  have hprod : ((d0 - f0) ^ 2 + (d1 - f1) ^ 2) * ((d0 + f0) ^ 2 + (d1 + f1) ^ 2) = 0 := by
    have hid : ((d0 - f0) ^ 2 + (d1 - f1) ^ 2) * ((d0 + f0) ^ 2 + (d1 + f1) ^ 2) =
        ((d0 ^ 2 + d1 ^ 2) - (f0 ^ 2 + f1 ^ 2)) ^ 2 + 4 * (d0 * f1 - d1 * f0) ^ 2 := by ring
    rw [hid, hd_sq, hf_sq, hdet_sq]
    ring
  rcases mul_eq_zero.mp hprod with hm | hp
  · left
    obtain ⟨h0, h1⟩ := sum_sq_eq_zero hm
    change u0 - c * e0 - (v0 - c * e0) = 0 at h0
    change u1 - c * e1 - (v1 - c * e1) = 0 at h1
    exact ⟨by linarith only [h0], by linarith only [h1]⟩
  · right
    obtain ⟨h0, h1⟩ := sum_sq_eq_zero hp
    change u0 - c * e0 + (v0 - c * e0) = 0 at h0
    change u1 - c * e1 + (v1 - c * e1) = 0 at h1
    exact ⟨by linarith only [h0], by linarith only [h1]⟩

private structure IsUnitPentagon (p : Fin 5 → ℝ²) (s : ℝ) (w : Fin 5 → ℝ) : Prop where
  hs : 0 < s
  hedge : ∀ i : Fin 5, s * dist (p i) (p (i + 1)) ^ 2 = 1
  hchord : ∀ i : Fin 5, w i = s * dist (p i) (p (i + 2)) ^ 2
  hbounds : ∀ i : Fin 5, 0 < w i ∧ w i < 1

private lemma IsUnitPentagon.shift {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (hp : IsUnitPentagon p s w) (r : Fin 5) :
    IsUnitPentagon (fun i => p (i + r)) s (fun i => w (i + r)) where
  hs := hp.hs
  hedge i := by
    rw [add_right_comm i 1 r]
    exact hp.hedge (i + r)
  hchord i := by
    rw [add_right_comm i 2 r]
    exact hp.hchord (i + r)
  hbounds i := hp.hbounds (i + r)

private lemma adj_chords_eq {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (hp : IsUnitPentagon p s w) (hw : w 0 = w 1) :
    w 3 = (w 0 - 1) ^ 2 ∧ w 2 = w 4 := by
  let t := Real.sqrt s
  have hts : t ^ 2 = s := Real.sq_sqrt hp.hs.le
  let e0 : Fin 5 → ℝ := fun i => t * (p (i + 1) 0 - p i 0)
  let e1 : Fin 5 → ℝ := fun i => t * (p (i + 1) 1 - p i 1)
  have hsum0 : e0 0 + e0 1 + e0 2 + e0 3 + e0 4 = 0 := by
    change t * (p (0 + 1) 0 - p 0 0) + t * (p (1 + 1) 0 - p 1 0) +
      t * (p (2 + 1) 0 - p 2 0) + t * (p (3 + 1) 0 - p 3 0) +
      t * (p (4 + 1) 0 - p 4 0) = 0
    have ha : (0 : Fin 5) + 1 = 1 := rfl
    have hb : (1 : Fin 5) + 1 = 2 := rfl
    have hc : (2 : Fin 5) + 1 = 3 := rfl
    have hd : (3 : Fin 5) + 1 = 4 := rfl
    have he : (4 : Fin 5) + 1 = 0 := rfl
    rw [ha, hb, hc, hd, he]
    ring
  have hsum1 : e1 0 + e1 1 + e1 2 + e1 3 + e1 4 = 0 := by
    change t * (p (0 + 1) 1 - p 0 1) + t * (p (1 + 1) 1 - p 1 1) +
      t * (p (2 + 1) 1 - p 2 1) + t * (p (3 + 1) 1 - p 3 1) +
      t * (p (4 + 1) 1 - p 4 1) = 0
    have ha : (0 : Fin 5) + 1 = 1 := rfl
    have hb : (1 : Fin 5) + 1 = 2 := rfl
    have hc : (2 : Fin 5) + 1 = 3 := rfl
    have hd : (3 : Fin 5) + 1 = 4 := rfl
    have he : (4 : Fin 5) + 1 = 0 := rfl
    rw [ha, hb, hc, hd, he]
    ring
  have he_unit : ∀ i : Fin 5, e0 i ^ 2 + e1 i ^ 2 = 1 := by
    intro i
    change (t * (p (i + 1) 0 - p i 0)) ^ 2 + (t * (p (i + 1) 1 - p i 1)) ^ 2 = 1
    have hsq : (t * (p (i + 1) 0 - p i 0)) ^ 2 + (t * (p (i + 1) 1 - p i 1)) ^ 2 =
        t ^ 2 * ((p i 0 - p (i + 1) 0) ^ 2 + (p i 1 - p (i + 1) 1) ^ 2) := by ring
    rw [hsq, hts, ← dist_sq_eq]
    exact hp.hedge i
  have he_dot : ∀ i : Fin 5, e0 i * e0 (i + 1) + e1 i * e1 (i + 1) = w i / 2 - 1 := by
    intro i
    have hi2 : (e0 i + e0 (i + 1)) ^ 2 + (e1 i + e1 (i + 1)) ^ 2 = w i := by
      change (t * (p (i + 1) 0 - p i 0) + t * (p (i + 1 + 1) 0 - p (i + 1) 0)) ^ 2 +
          (t * (p (i + 1) 1 - p i 1) + t * (p (i + 1 + 1) 1 - p (i + 1) 1)) ^ 2 = w i
      have hid : i + 1 + 1 = i + 2 := by
        rw [add_assoc, show (1 : Fin 5) + 1 = 2 from rfl]
      rw [hid]
      have hsq : (t * (p (i + 1) 0 - p i 0) + t * (p (i + 2) 0 - p (i + 1) 0)) ^ 2 +
          (t * (p (i + 1) 1 - p i 1) + t * (p (i + 2) 1 - p (i + 1) 1)) ^ 2 =
          t ^ 2 * ((p i 0 - p (i + 2) 0) ^ 2 + (p i 1 - p (i + 2) 1) ^ 2) := by ring
      rw [hsq, hts, ← dist_sq_eq, ← hp.hchord i]
    have u0 := he_unit i
    have u1 := he_unit (i + 1)
    have hexp : (e0 i + e0 (i + 1)) ^ 2 + (e1 i + e1 (i + 1)) ^ 2 =
        (e0 i ^ 2 + e1 i ^ 2) + 2 * (e0 i * e0 (i + 1) + e1 i * e1 (i + 1)) +
          (e0 (i + 1) ^ 2 + e1 (i + 1) ^ 2) := by ring
    linarith only [hi2, u0, u1, hexp]
  have hd01 : e0 0 * e0 1 + e1 0 * e1 1 = w 0 / 2 - 1 := he_dot 0
  have hd21 : e0 2 * e0 1 + e1 2 * e1 1 = w 0 / 2 - 1 := by
    have h1 := he_dot 1
    have h12 : (1 : Fin 5) + 1 = 2 := rfl
    rw [h12] at h1
    linarith only [h1, hw]
  rcases unit_pair_symm (he_unit 0) (he_unit 2) (he_unit 1) hd01 hd21 with
      ⟨h02_0, h02_1⟩ | ⟨h02_0, h02_1⟩
  · exfalso
    have hs0 : e0 3 + e0 4 = -(2 * e0 0 + e0 1) := by linarith only [hsum0, h02_0]
    have hs1 : e1 3 + e1 4 = -(2 * e1 0 + e1 1) := by linarith only [hsum1, h02_1]
    have hw3 : w 3 = (e0 3 + e0 4) ^ 2 + (e1 3 + e1 4) ^ 2 := by
      have u3 := he_unit 3
      have u4 := he_unit 4
      have d3 := he_dot 3
      have h34 : (3 : Fin 5) + 1 = 4 := rfl
      rw [h34] at d3
      have hexp : (e0 3 + e0 4) ^ 2 + (e1 3 + e1 4) ^ 2 =
          (e0 3 ^ 2 + e1 3 ^ 2) + 2 * (e0 3 * e0 4 + e1 3 * e1 4) + (e0 4 ^ 2 + e1 4 ^ 2) := by ring
      linarith only [u3, u4, d3, hexp]
    have heq : (e0 3 + e0 4) ^ 2 + (e1 3 + e1 4) ^ 2 = 1 + 2 * w 0 := by
      rw [hs0, hs1]
      have u0 := he_unit 0
      have u1 := he_unit 1
      calc (-(2 * e0 0 + e0 1)) ^ 2 + (-(2 * e1 0 + e1 1)) ^ 2
          = 4 * (e0 0 ^ 2 + e1 0 ^ 2) + 4 * (e0 0 * e0 1 + e1 0 * e1 1) + (e0 1 ^ 2 + e1 1 ^ 2) := by ring
      _ = 1 + 2 * w 0 := by linarith only [u0, u1, hd01]
    have hw0 := (hp.hbounds 0).1
    have hw3b := (hp.hbounds 3).2
    linarith only [hw3, heq, hw0, hw3b]
  · have h34_0 : e0 3 + e0 4 = (1 - w 0) * e0 1 := by linarith only [hsum0, h02_0]
    have h34_1 : e1 3 + e1 4 = (1 - w 0) * e1 1 := by linarith only [hsum1, h02_1]
    have hw3 : w 3 = (w 0 - 1) ^ 2 := by
      have u1 := he_unit 1
      have u3 := he_unit 3
      have u4 := he_unit 4
      have d3 := he_dot 3
      have h34 : (3 : Fin 5) + 1 = 4 := rfl
      rw [h34] at d3
      have hexp : (e0 3 + e0 4) ^ 2 + (e1 3 + e1 4) ^ 2 =
          (e0 3 ^ 2 + e1 3 ^ 2) + 2 * (e0 3 * e0 4 + e1 3 * e1 4) + (e0 4 ^ 2 + e1 4 ^ 2) := by ring
      have hsq : (e0 3 + e0 4) ^ 2 + (e1 3 + e1 4) ^ 2 = (w 0 - 1) ^ 2 := by
        rw [h34_0, h34_1]
        calc ((1 - w 0) * e0 1) ^ 2 + ((1 - w 0) * e1 1) ^ 2
            = (w 0 - 1) ^ 2 * (e0 1 ^ 2 + e1 1 ^ 2) := by ring
        _ = (w 0 - 1) ^ 2 := by rw [u1, mul_one]
      linarith only [u3, u4, d3, hexp, hsq]
    refine ⟨hw3, ?_⟩
    have hdot_diff : (1 - w 0) * ((e0 1 * e0 3 + e1 1 * e1 3) - (e0 1 * e0 4 + e1 1 * e1 4)) = 0 := by
      have h0 : (e0 3 + e0 4) * (e0 3 - e0 4) + (e1 3 + e1 4) * (e1 3 - e1 4) =
          (e0 3 ^ 2 + e1 3 ^ 2) - (e0 4 ^ 2 + e1 4 ^ 2) := by ring
      rw [he_unit 3, he_unit 4, sub_self, h34_0, h34_1] at h0
      have h1 : ((1 - w 0) * e0 1) * (e0 3 - e0 4) + ((1 - w 0) * e1 1) * (e1 3 - e1 4) =
          (1 - w 0) * ((e0 1 * e0 3 + e1 1 * e1 3) - (e0 1 * e0 4 + e1 1 * e1 4)) := by ring
      linarith only [h0, h1]
    have hw0_lt : 1 - w 0 ≠ 0 := by linarith only [(hp.hbounds 0).2]
    have h13_eq_14 : e0 1 * e0 3 + e1 1 * e1 3 = e0 1 * e0 4 + e1 1 * e1 4 := by
      rcases mul_eq_zero.mp hdot_diff with h | h
      · exact absurd h hw0_lt
      · linarith only [h]
    have h1_sum : (e0 1 * e0 3 + e1 1 * e1 3) + (e0 1 * e0 4 + e1 1 * e1 4) = 1 - w 0 := by
      have h0 : e0 1 * (e0 3 + e0 4) + e1 1 * (e1 3 + e1 4) = (1 - w 0) * (e0 1 ^ 2 + e1 1 ^ 2) := by
        rw [h34_0, h34_1]; ring
      rw [he_unit 1, mul_one] at h0
      linarith only [h0]
    have h13 : e0 1 * e0 3 + e1 1 * e1 3 = (1 - w 0) / 2 := by linarith only [h13_eq_14, h1_sum]
    have hd23 : e0 2 * e0 3 + e1 2 * e1 3 = w 2 / 2 - 1 := by
      simpa [show (2 : Fin 5) + 1 = 3 from rfl] using he_dot 2
    have hd40 : e0 4 * e0 0 + e1 4 * e1 0 = w 4 / 2 - 1 := by
      simpa [show (4 : Fin 5) + 1 = 0 from rfl] using he_dot 4
    have he2_0 : e0 2 = (w 0 - 2) * e0 1 - e0 0 := by linarith only [h02_0]
    have he2_1 : e1 2 = (w 0 - 2) * e1 1 - e1 0 := by linarith only [h02_1]
    have he4_0 : e0 4 = (1 - w 0) * e0 1 - e0 3 := by linarith only [h34_0]
    have he4_1 : e1 4 = (1 - w 0) * e1 1 - e1 3 := by linarith only [h34_1]
    have hdiff : (e0 2 * e0 3 + e1 2 * e1 3) - (e0 4 * e0 0 + e1 4 * e1 0) = 0 := by
      rw [he2_0, he2_1, he4_0, he4_1]
      linear_combination (w 0 - 2) * h13 - (1 - w 0) * hd01
    linarith only [hd23, hd40, hdiff]

private lemma nonadj_quad {u0 u1 v0 v1 z0 z1 b x : ℝ}
    (hu : u0 ^ 2 + u1 ^ 2 = 1) (hv : v0 ^ 2 + v1 ^ 2 = b - 1 / 4)
    (huv : u0 * v0 + u1 * v1 = 0) (hz : z0 ^ 2 + z1 ^ 2 = 1)
    (huz : (u0 * z0 + u1 * z1) ^ 2 = x ^ 2)
    (hvz : v0 * z0 + v1 * z1 = (b - x) / 2) :
    4 * b * x ^ 2 - 2 * b * x + (b ^ 2 - 4 * b + 1) = 0 := by
  have hid := orth_2d_identity u0 u1 v0 v1 z0 z1 huv
  rw [hu, hv, hz, huz, hvz] at hid
  linarith only [hid]

private lemma nonadj_chords_eq {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (hp : IsUnitPentagon p s w) (hnc : ¬ Collinear ℝ ({p 1, p 2, p 4} : Set ℝ²))
    (hw : w 2 = w 4) :
    w 0 = w 1 := by
  let t := Real.sqrt s
  have hts : t ^ 2 = s := Real.sq_sqrt hp.hs.le
  have ht0 : t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp.hs)
  have hd_eq : ∀ i j : Fin 5,
      (t * (p i 0 - p j 0)) ^ 2 + (t * (p i 1 - p j 1)) ^ 2 = s * dist (p i) (p j) ^ 2 := by
    intro i j
    have : (t * (p i 0 - p j 0)) ^ 2 + (t * (p i 1 - p j 1)) ^ 2 =
        t ^ 2 * ((p i 0 - p j 0) ^ 2 + (p i 1 - p j 1) ^ 2) := by ring
    rw [this, hts, ← dist_sq_eq]
  let b := w 2
  have hb_pos : 0 < b := (hp.hbounds 2).1
  let u0 := t * (p 2 0 - p 1 0)
  let u1 := t * (p 2 1 - p 1 1)
  let v0 := t * (p 4 0 - p 1 0) - u0 / 2
  let v1 := t * (p 4 1 - p 1 1) - u1 / 2
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    change (t * (p 2 0 - p 1 0)) ^ 2 + (t * (p 2 1 - p 1 1)) ^ 2 = 1
    rw [hd_eq 2 1, dist_comm]
    exact hp.hedge 1
  have h41_sq : (t * (p 4 0 - p 1 0)) ^ 2 + (t * (p 4 1 - p 1 1)) ^ 2 = b := by
    rw [hd_eq 4 1]
    have h41 : (4 : Fin 5) + 2 = 1 := rfl
    have hc4 := hp.hchord 4
    rw [h41] at hc4
    exact hc4.symm.trans hw.symm
  have h42_sq : (t * (p 4 0 - p 2 0)) ^ 2 + (t * (p 4 1 - p 2 1)) ^ 2 = b := by
    rw [hd_eq 4 2, dist_comm]
    have h24 : (2 : Fin 5) + 2 = 4 := rfl
    have hc2 := hp.hchord 2
    rw [h24] at hc2
    exact hc2.symm
  have hu41 : u0 * (t * (p 4 0 - p 1 0)) + u1 * (t * (p 4 1 - p 1 1)) = 1 / 2 := by
    have hs1 : t * (p 4 0 - p 2 0) = t * (p 4 0 - p 1 0) - u0 := by
      change t * (p 4 0 - p 2 0) = t * (p 4 0 - p 1 0) - t * (p 2 0 - p 1 0); ring
    have hs2 : t * (p 4 1 - p 2 1) = t * (p 4 1 - p 1 1) - u1 := by
      change t * (p 4 1 - p 2 1) = t * (p 4 1 - p 1 1) - t * (p 2 1 - p 1 1); ring
    rw [hs1, hs2] at h42_sq
    have hexp : (t * (p 4 0 - p 1 0) - u0) ^ 2 + (t * (p 4 1 - p 1 1) - u1) ^ 2 =
        ((t * (p 4 0 - p 1 0)) ^ 2 + (t * (p 4 1 - p 1 1)) ^ 2) -
          2 * (u0 * (t * (p 4 0 - p 1 0)) + u1 * (t * (p 4 1 - p 1 1))) + (u0 ^ 2 + u1 ^ 2) := by ring
    linarith only [h42_sq, h41_sq, hu_sq, hexp]
  have huv : u0 * v0 + u1 * v1 = 0 := by
    change u0 * (t * (p 4 0 - p 1 0) - u0 / 2) + u1 * (t * (p 4 1 - p 1 1) - u1 / 2) = 0
    linear_combination hu41 - (1 / 2) * hu_sq
  have hv_sq : v0 ^ 2 + v1 ^ 2 = b - 1 / 4 := by
    change (t * (p 4 0 - p 1 0) - u0 / 2) ^ 2 + (t * (p 4 1 - p 1 1) - u1 / 2) ^ 2 = b - 1 / 4
    linear_combination h41_sq - hu41 + (1 / 4) * hu_sq
  have hv_pos : v0 ^ 2 + v1 ^ 2 ≠ 0 := by
    intro hv0
    apply hnc
    obtain ⟨hv0_0, hv0_1⟩ := sum_sq_eq_zero hv0
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p 1, p 2 - p 1, fun q hq => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨1 / 2, ?_⟩
      have hmul0 : t * (p 4 0 - p 1 0 - (1 / 2 : ℝ) * (p 2 0 - p 1 0)) = 0 := by
        have : t * (p 4 0 - p 1 0 - (1 / 2 : ℝ) * (p 2 0 - p 1 0)) = v0 := by
          change t * (p 4 0 - p 1 0 - (1 / 2 : ℝ) * (p 2 0 - p 1 0)) =
            t * (p 4 0 - p 1 0) - t * (p 2 0 - p 1 0) / 2
          ring
        exact this.trans hv0_0
      have hmul1 : t * (p 4 1 - p 1 1 - (1 / 2 : ℝ) * (p 2 1 - p 1 1)) = 0 := by
        have : t * (p 4 1 - p 1 1 - (1 / 2 : ℝ) * (p 2 1 - p 1 1)) = v1 := by
          change t * (p 4 1 - p 1 1 - (1 / 2 : ℝ) * (p 2 1 - p 1 1)) =
            t * (p 4 1 - p 1 1) - t * (p 2 1 - p 1 1) / 2
          ring
        exact this.trans hv0_1
      have hc0 : p 4 0 - p 1 0 - (1 / 2 : ℝ) * (p 2 0 - p 1 0) = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left ht0
      have hc1 : p 4 1 - p 1 1 - (1 / 2 : ℝ) * (p 2 1 - p 1 1) = 0 :=
        (mul_eq_zero.mp hmul1).resolve_left ht0
      have hp4_0 : p 4 0 = (1 / 2 : ℝ) * (p 2 0 - p 1 0) + p 1 0 := by linarith only [hc0]
      have hp4_1 : p 4 1 = (1 / 2 : ℝ) * (p 2 1 - p 1 1) + p 1 1 := by linarith only [hc1]
      ext i
      fin_cases i
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change p 4 0 = (1 / 2 : ℝ) * (p 2 0 - p 1 0) + p 1 0
        exact hp4_0
      · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        change p 4 1 = (1 / 2 : ℝ) * (p 2 1 - p 1 1) + p 1 1
        exact hp4_1
  -- Equation for x0 = 1 - w 0 / 2 using p 0 relative to (p 1, p 2, p 4)
  let x0 := 1 - w 0 / 2
  have hquad0 : 4 * b * x0 ^ 2 - 2 * b * x0 + (b ^ 2 - 4 * b + 1) = 0 := by
    let z0 := t * (p 0 0 - p 1 0)
    let z1 := t * (p 0 1 - p 1 1)
    have hz_sq : z0 ^ 2 + z1 ^ 2 = 1 := by
      change (t * (p 0 0 - p 1 0)) ^ 2 + (t * (p 0 1 - p 1 1)) ^ 2 = 1
      rw [hd_eq 0 1]
      exact hp.hedge 0
    have hz_2 : (z0 - u0) ^ 2 + (z1 - u1) ^ 2 = w 0 := by
      have h0 : z0 - u0 = t * (p 0 0 - p 2 0) := by
        change t * (p 0 0 - p 1 0) - t * (p 2 0 - p 1 0) = t * (p 0 0 - p 2 0); ring
      have h1 : z1 - u1 = t * (p 0 1 - p 2 1) := by
        change t * (p 0 1 - p 1 1) - t * (p 2 1 - p 1 1) = t * (p 0 1 - p 2 1); ring
      rw [h0, h1, hd_eq 0 2]
      exact (hp.hchord 0).symm
    have hz_4 : (t * (p 0 0 - p 4 0)) ^ 2 + (t * (p 0 1 - p 4 1)) ^ 2 = 1 := by
      rw [hd_eq 0 4, dist_comm]
      have h40 : (4 : Fin 5) + 1 = 0 := rfl
      have he4 := hp.hedge 4
      rw [h40] at he4
      exact he4
    have hexp2 : (z0 - u0) ^ 2 + (z1 - u1) ^ 2 =
        (z0 ^ 2 + z1 ^ 2) - 2 * (u0 * z0 + u1 * z1) + (u0 ^ 2 + u1 ^ 2) := by ring
    have huz : u0 * z0 + u1 * z1 = x0 := by
      change u0 * z0 + u1 * z1 = 1 - w 0 / 2
      linarith only [hz_2, hz_sq, hu_sq, hexp2]
    have hvz : v0 * z0 + v1 * z1 = (b - x0) / 2 := by
      have h0 : t * (p 0 0 - p 4 0) = z0 - (v0 + u0 / 2) := by
        change t * (p 0 0 - p 4 0) = t * (p 0 0 - p 1 0) -
          (t * (p 4 0 - p 1 0) - t * (p 2 0 - p 1 0) / 2 + t * (p 2 0 - p 1 0) / 2)
        ring
      have h1 : t * (p 0 1 - p 4 1) = z1 - (v1 + u1 / 2) := by
        change t * (p 0 1 - p 4 1) = t * (p 0 1 - p 1 1) -
          (t * (p 4 1 - p 1 1) - t * (p 2 1 - p 1 1) / 2 + t * (p 2 1 - p 1 1) / 2)
        ring
      rw [h0, h1] at hz_4
      have hexp4 : (z0 - (v0 + u0 / 2)) ^ 2 + (z1 - (v1 + u1 / 2)) ^ 2 =
          (z0 ^ 2 + z1 ^ 2) - 2 * (v0 * z0 + v1 * z1) - (u0 * z0 + u1 * z1) +
            ((v0 + u0 / 2) ^ 2 + (v1 + u1 / 2) ^ 2) := by ring
      have hs : (v0 + u0 / 2) ^ 2 + (v1 + u1 / 2) ^ 2 = b := by
        have hexps : (v0 + u0 / 2) ^ 2 + (v1 + u1 / 2) ^ 2 =
            (v0 ^ 2 + v1 ^ 2) + (u0 * v0 + u1 * v1) + (u0 ^ 2 + u1 ^ 2) / 4 := by ring
        linarith only [hexps, hv_sq, huv, hu_sq]
      linarith only [hz_4, hexp4, hz_sq, huz, hs]
    exact nonadj_quad hu_sq hv_sq huv hz_sq (by rw [huz]) hvz
  -- Equation for x1 = 1 - w 1 / 2 using p 3 relative to (p 1, p 2, p 4)
  let x1 := 1 - w 1 / 2
  have hquad1 : 4 * b * x1 ^ 2 - 2 * b * x1 + (b ^ 2 - 4 * b + 1) = 0 := by
    let z0 := t * (p 3 0 - p 2 0)
    let z1 := t * (p 3 1 - p 2 1)
    have hz_sq : z0 ^ 2 + z1 ^ 2 = 1 := by
      change (t * (p 3 0 - p 2 0)) ^ 2 + (t * (p 3 1 - p 2 1)) ^ 2 = 1
      rw [hd_eq 3 2, dist_comm]
      have h23 : (2 : Fin 5) + 1 = 3 := rfl
      have he2 := hp.hedge 2
      rw [h23] at he2
      exact he2
    have hz_1 : (z0 + u0) ^ 2 + (z1 + u1) ^ 2 = w 1 := by
      have h0 : z0 + u0 = t * (p 3 0 - p 1 0) := by
        change t * (p 3 0 - p 2 0) + t * (p 2 0 - p 1 0) = t * (p 3 0 - p 1 0); ring
      have h1 : z1 + u1 = t * (p 3 1 - p 1 1) := by
        change t * (p 3 1 - p 2 1) + t * (p 2 1 - p 1 1) = t * (p 3 1 - p 1 1); ring
      rw [h0, h1, hd_eq 3 1, dist_comm]
      have h13 : (1 : Fin 5) + 2 = 3 := rfl
      have hc1 := hp.hchord 1
      rw [h13] at hc1
      exact hc1.symm
    have hz_4 : (t * (p 3 0 - p 4 0)) ^ 2 + (t * (p 3 1 - p 4 1)) ^ 2 = 1 := by
      rw [hd_eq 3 4]
      exact hp.hedge 3
    have hexp1 : (z0 + u0) ^ 2 + (z1 + u1) ^ 2 =
        (z0 ^ 2 + z1 ^ 2) + 2 * (u0 * z0 + u1 * z1) + (u0 ^ 2 + u1 ^ 2) := by ring
    have huz : u0 * z0 + u1 * z1 = -x1 := by
      change u0 * z0 + u1 * z1 = -(1 - w 1 / 2)
      linarith only [hz_1, hz_sq, hu_sq, hexp1]
    have hvz : v0 * z0 + v1 * z1 = (b - x1) / 2 := by
      have h0 : t * (p 3 0 - p 4 0) = z0 - (v0 - u0 / 2) := by
        change t * (p 3 0 - p 4 0) = t * (p 3 0 - p 2 0) -
          (t * (p 4 0 - p 1 0) - t * (p 2 0 - p 1 0) / 2 - t * (p 2 0 - p 1 0) / 2)
        ring
      have h1 : t * (p 3 1 - p 4 1) = z1 - (v1 - u1 / 2) := by
        change t * (p 3 1 - p 4 1) = t * (p 3 1 - p 2 1) -
          (t * (p 4 1 - p 1 1) - t * (p 2 1 - p 1 1) / 2 - t * (p 2 1 - p 1 1) / 2)
        ring
      rw [h0, h1] at hz_4
      have hexp4 : (z0 - (v0 - u0 / 2)) ^ 2 + (z1 - (v1 - u1 / 2)) ^ 2 =
          (z0 ^ 2 + z1 ^ 2) - 2 * (v0 * z0 + v1 * z1) + (u0 * z0 + u1 * z1) +
            ((v0 - u0 / 2) ^ 2 + (v1 - u1 / 2) ^ 2) := by ring
      have hs : (v0 - u0 / 2) ^ 2 + (v1 - u1 / 2) ^ 2 = b := by
        have hexps : (v0 - u0 / 2) ^ 2 + (v1 - u1 / 2) ^ 2 =
            (v0 ^ 2 + v1 ^ 2) - (u0 * v0 + u1 * v1) + (u0 ^ 2 + u1 ^ 2) / 4 := by ring
        linarith only [hexps, hv_sq, huv, hu_sq]
      linarith only [hz_4, hexp4, hz_sq, huz, hs]
    exact nonadj_quad hu_sq hv_sq huv hz_sq (by rw [huz, neg_sq]) hvz
  have hdiff : 2 * b * (x0 - x1) * (2 * (x0 + x1) - 1) = 0 := by
    linear_combination hquad0 - hquad1
  have hx0 : 1 / 2 < x0 := by
    change 1 / 2 < 1 - w 0 / 2
    linarith only [(hp.hbounds 0).2]
  have hx1 : 1 / 2 < x1 := by
    change 1 / 2 < 1 - w 1 / 2
    linarith only [(hp.hbounds 1).2]
  have hsum_pos : 0 < 2 * (x0 + x1) - 1 := by linarith only [hx0, hx1]
  have hb_ne : 2 * b ≠ 0 := ne_of_gt (by linarith only [hb_pos])
  have hsum_ne : 2 * (x0 + x1) - 1 ≠ 0 := ne_of_gt hsum_pos
  rcases mul_eq_zero.mp hdiff with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · exact absurd h1 hb_ne
    · change 1 - w 0 / 2 - (1 - w 1 / 2) = 0 at h2
      linarith only [h2]
  · exact absurd h3 hsum_ne

private lemma pentagon_classify {p : Fin 5 → ℝ²} {s : ℝ} {w : Fin 5 → ℝ}
    (hp : IsUnitPentagon p s w)
    (hnc : ∀ r : Fin 5, ¬ Collinear ℝ ({p (1 + r), p (2 + r), p (4 + r)} : Set ℝ²))
    (hninj : ¬ Function.Injective w) :
    (∃ a : ℝ, a ^ 2 - 3 * a + 1 = 0 ∧ ∀ i : Fin 5, w i = a) ∨
      (∃ r : Fin 5, ∃ a b : ℝ, a ≠ b ∧ a ≠ (a - 1) ^ 2 ∧ b ≠ (a - 1) ^ 2 ∧
        ∀ i : Fin 5, w (i + r) = (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i) := by
  have hex : ∃ i j : Fin 5, i ≠ j ∧ w i = w j := by
    by_contra! hinj
    apply hninj
    intro i j hij
    by_contra hne
    exact hinj i j hne hij
  have hsymm : ∃ r : Fin 5, w (0 + r) = w (1 + r) ∧ w (3 + r) = (w (0 + r) - 1) ^ 2 ∧
      w (2 + r) = w (4 + r) := by
    obtain ⟨i, j, hij, hweq⟩ := hex
    have hshift_nonadj : ∀ r : Fin 5, w (2 + r) = w (4 + r) →
        w (0 + r) = w (1 + r) ∧ w (3 + r) = (w (0 + r) - 1) ^ 2 ∧ w (2 + r) = w (4 + r) := by
      intro r hr
      have h01 := nonadj_chords_eq (hp.shift r) (hnc r) hr
      have hadj := adj_chords_eq (hp.shift r) h01
      exact ⟨h01, hadj.1, hadj.2⟩
    have hshift_adj : ∀ r : Fin 5, w (0 + r) = w (1 + r) →
        w (0 + r) = w (1 + r) ∧ w (3 + r) = (w (0 + r) - 1) ^ 2 ∧ w (2 + r) = w (4 + r) := by
      intro r hr
      have hadj := adj_chords_eq (hp.shift r) hr
      exact ⟨hr, hadj.1, hadj.2⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨0, hshift_adj 0 hweq⟩
    · exact ⟨3, hshift_nonadj 3 (by simpa using hweq)⟩
    · exact ⟨1, hshift_nonadj 1 (by simpa using hweq.symm)⟩
    · exact ⟨4, hshift_adj 4 (by simpa using hweq.symm)⟩
    · exact ⟨0, hshift_adj 0 hweq.symm⟩
    · exact absurd rfl hij
    · exact ⟨1, hshift_adj 1 (by simpa using hweq)⟩
    · exact ⟨4, hshift_nonadj 4 (by simpa using hweq)⟩
    · exact ⟨2, hshift_nonadj 2 (by simpa using hweq.symm)⟩
    · exact ⟨3, hshift_nonadj 3 (by simpa using hweq.symm)⟩
    · exact ⟨1, hshift_adj 1 (by simpa using hweq.symm)⟩
    · exact absurd rfl hij
    · exact ⟨2, hshift_adj 2 (by simpa using hweq)⟩
    · exact ⟨0, hshift_nonadj 0 (by simpa using hweq)⟩
    · exact ⟨1, hshift_nonadj 1 (by simpa using hweq)⟩
    · exact ⟨4, hshift_nonadj 4 (by simpa using hweq.symm)⟩
    · exact ⟨2, hshift_adj 2 (by simpa using hweq.symm)⟩
    · exact absurd rfl hij
    · exact ⟨3, hshift_adj 3 (by simpa using hweq)⟩
    · exact ⟨4, hshift_adj 4 (by simpa using hweq)⟩
    · exact ⟨2, hshift_nonadj 2 (by simpa using hweq)⟩
    · exact ⟨0, hshift_nonadj 0 (by simpa using hweq.symm)⟩
    · exact ⟨3, hshift_adj 3 (by simpa using hweq.symm)⟩
    · exact absurd rfl hij
  obtain ⟨r, h01, h3, h24⟩ := hsymm
  let a := w (0 + r)
  let b := w (2 + r)
  have hwpat : ∀ i : Fin 5, w (i + r) = (![a, a, b, (a - 1) ^ 2, b] : Fin 5 → ℝ) i := by
    intro i
    fin_cases i
    · rfl
    · exact h01.symm
    · rfl
    · exact h3
    · exact h24.symm
  by_cases hdistinct : a ≠ b ∧ a ≠ (a - 1) ^ 2 ∧ b ≠ (a - 1) ^ 2
  · right
    exact ⟨r, a, b, hdistinct.1, hdistinct.2.1, hdistinct.2.2, hwpat⟩
  · left
    have h03 : (0 : Fin 5) + (3 + r) = 3 + r := zero_add _
    have h13 : (1 : Fin 5) + (3 + r) = 4 + r := by rw [← add_assoc]; rfl
    have h23 : (2 : Fin 5) + (3 + r) = 0 + r := by rw [← add_assoc]; rfl
    have h43 : (4 : Fin 5) + (3 + r) = 2 + r := by rw [← add_assoc]; rfl
    have h01' : (0 : Fin 5) + (1 + r) = 1 + r := zero_add _
    have h11' : (1 : Fin 5) + (1 + r) = 2 + r := by rw [← add_assoc]; rfl
    have h21 : (2 : Fin 5) + (1 + r) = 3 + r := by rw [← add_assoc]; rfl
    have h41 : (4 : Fin 5) + (1 + r) = 0 + r := by rw [← add_assoc]; rfl
    have hreg : a = b ∧ a = (a - 1) ^ 2 := by
      have hw12 : w (1 + r) = w (2 + r) → a = b := fun h => by
        rw [hwpat 1, hwpat 2] at h; exact h
      have hw34 : w (3 + r) = w (4 + r) → a = b ∧ a = (a - 1) ^ 2 := fun h => by
        have hba : (a - 1) ^ 2 = b := by rw [hwpat 3, hwpat 4] at h; exact h
        have h0' : w (0 + (3 + r)) = w (1 + (3 + r)) := by rw [h03, h13]; exact h
        have hadj3 := adj_chords_eq (hp.shift (3 + r)) h0'
        have h2a : w (2 + (3 + r)) = a := by rw [h23]
        have h4b : w (4 + (3 + r)) = b := by rw [h43]
        have hab : a = b := by linarith only [hadj3.2, h2a, h4b]
        exact ⟨hab, hba.trans hab.symm |>.symm⟩
      rcases not_and_or.mp hdistinct with hab_n | hrest
      · have hab : a = b := not_ne_iff.mp hab_n
        have hw02 : w (2 + (3 + r)) = w (4 + (3 + r)) := by
          rw [h23, h43]; exact (hwpat 0).trans (hab.trans (hwpat 2).symm)
        have hna3 := nonadj_chords_eq (hp.shift (3 + r)) (hnc (3 + r)) hw02
        exact hw34 (by rw [← h03, ← h13]; exact hna3)
      · rcases not_and_or.mp hrest with haq_n | hbq_n
        · have haq : a = (a - 1) ^ 2 := not_ne_iff.mp haq_n
          have hw24' : w (2 + (1 + r)) = w (4 + (1 + r)) := by
            rw [h21, h41, hwpat 3, hwpat 0]; exact haq.symm
          have hna1 := nonadj_chords_eq (hp.shift (1 + r)) (hnc (1 + r)) hw24'
          have hab : a = b := hw12 (by rw [← h01', ← h11']; exact hna1)
          exact ⟨hab, haq⟩
        · have hbq : b = (a - 1) ^ 2 := not_ne_iff.mp hbq_n
          have hw34' : w (3 + r) = w (4 + r) := by
            rw [hwpat 3, hwpat 4]; exact hbq.symm
          exact hw34 hw34'
    refine ⟨a, by linear_combination -hreg.2, fun i => ?_⟩
    have hi : ∃ j : Fin 5, j + r = i := ⟨i - r, sub_add_cancel i r⟩
    obtain ⟨j, rfl⟩ := hi
    rw [hwpat j]
    fin_cases j <;> simp [← hreg.1, ← hreg.2]

private lemma five_inj {α : Type*} {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    Function.Injective (fun i : Fin 5 => match i with
      | ⟨0, _⟩ => a
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => c
      | ⟨3, _⟩ => d
      | ⟨4, _⟩ => e) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, _⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp only at hij
  all_goals first
    | rfl
    | exact absurd hij hab | exact absurd hij hac | exact absurd hij had | exact absurd hij hae
    | exact absurd hij hbc | exact absurd hij hbd | exact absurd hij hbe
    | exact absurd hij hcd | exact absurd hij hce | exact absurd hij hde
    | exact absurd hij.symm hab | exact absurd hij.symm hac | exact absurd hij.symm had | exact absurd hij.symm hae
    | exact absurd hij.symm hbc | exact absurd hij.symm hbd | exact absurd hij.symm hbe
    | exact absurd hij.symm hcd | exact absurd hij.symm hce | exact absurd hij.symm hde

private lemma fin5_step_ne (i : Fin 5) : i ≠ i + 1 := by fin_cases i <;> decide
private lemma fin5_chord_ne (i : Fin 5) : i ≠ i + 2 := by fin_cases i <;> decide
private lemma fin5_edge_disj (i j : Fin 5) : ¬ (i = j + 1 ∧ i + 1 = j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma fin5_chord_not_edge (i j : Fin 5) :
    ¬ (i = j ∧ i + 2 = j + 1) ∧ ¬ (i = j + 1 ∧ i + 2 = j) := by
  fin_cases i <;> fin_cases j <;> decide
private lemma fin5_triangle_ne (r : Fin 5) :
    1 + r ≠ 2 + r ∧ 1 + r ≠ 4 + r ∧ 2 + r ≠ 4 + r := by
  fin_cases r <;> decide
private lemma fin5_shift_iff (i j r : Fin 5) :
    (i = j ↔ i + r = j + r) ∧
    (j = i + 1 ↔ j + r = i + r + 1) ∧
    (i = j + 1 ↔ i + r = j + r + 1) ∧
    (j = i + 2 ↔ j + r = i + r + 2) := by
  fin_cases i <;> fin_cases j <;> fin_cases r <;> decide

theorem main_proof : H4 := by
  classical
  intro hH1 hH2 hH3 A hAnc M hM hlim ⟨a, b, c, d, e, hnodup, hab, hbc, hcd, hde, hea⟩ hmult hdist_card
  let pA : Fin 5 → A := fun i => match i with
    | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d | ⟨4, _⟩ => e
  let p : Fin 5 → ℝ² := fun i => (pA i).1
  have hpA : ∀ i : Fin 5, p i ∈ A := fun i => (pA i).2
  have hpA_inj : Function.Injective pA := five_inj hnodup
  have hpinj : Function.Injective p := fun i j hij => hpA_inj (Subtype.coe_injective hij)
  have hedge_M : ∀ i : Fin 5, dist (p i) (p (i + 1)) = M := fun i => by
    fin_cases i <;> simpa only [p, pA]
  let E : Finset (ℝ² × ℝ²) :=
    Finset.univ.image (fun i : Fin 5 => (p i, p (i + 1))) ∪
    Finset.univ.image (fun i : Fin 5 => (p (i + 1), p i))
  let F : Finset (ℝ² × ℝ²) := A.offDiag.filter (fun pair => dist pair.1 pair.2 = M)
  have hEF : E ⊆ F := by
    intro q hq
    simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpA i, hpA (i + 1), ?_⟩, hedge_M i⟩
      exact hpinj.ne (fin5_step_ne i)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hpA (i + 1), hpA i, ?_⟩, ?_⟩
      · exact hpinj.ne (fin5_step_ne i).symm
      · rw [dist_comm]; exact hedge_M i
  have hE10 : E.card = 10 := by
    have h1 : (Finset.univ.image (fun i : Fin 5 => (p i, p (i + 1)))).card = 5 := by
      rw [Finset.card_image_of_injective _ (fun i j h => hpinj (Prod.ext_iff.mp h).1), Finset.card_fin]
    have h2 : (Finset.univ.image (fun i : Fin 5 => (p (i + 1), p i))).card = 5 := by
      rw [Finset.card_image_of_injective _ (fun i j h => hpinj (Prod.ext_iff.mp h).2), Finset.card_fin]
    have hdisj : Disjoint (Finset.univ.image (fun i : Fin 5 => (p i, p (i + 1))))
        (Finset.univ.image (fun i : Fin 5 => (p (i + 1), p i))) := by
      rw [Finset.disjoint_left]
      rintro q hq1 hq2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq1 hq2
      obtain ⟨i, rfl⟩ := hq1
      obtain ⟨j, hj⟩ := hq2
      exact fin5_edge_disj i j
        ⟨hpinj (Prod.ext_iff.mp hj).1.symm, hpinj (Prod.ext_iff.mp hj).2.symm⟩
    rw [Finset.card_union_of_disjoint hdisj, h1, h2]
  have h_no_extra_M : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (u, v) ∉ E → dist u v < M := by
    intro u hu v hv huv hnotE
    have hle : dist u v ≤ M := hlim ⟨u, hu⟩ ⟨v, hv⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hvunotE : (v, u) ∉ E := by
        intro hvu
        apply hnotE
        simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hvu ⊢
        rcases hvu with ⟨i, hi⟩ | ⟨i, hi⟩
        · right; exact ⟨i, Prod.ext (Prod.ext_iff.mp hi).2 (Prod.ext_iff.mp hi).1⟩
        · left; exact ⟨i, Prod.ext (Prod.ext_iff.mp hi).2 (Prod.ext_iff.mp hi).1⟩
      have h1F : (u, v) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, heq⟩
      have h2F : (v, u) ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hv, hu, huv.symm⟩, by rw [dist_comm]; exact heq⟩
      have hsub : insert (u, v) (insert (v, u) E) ⊆ F := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact h1F
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact h2F
          · exact hEF hx
      have hne_pair : (u, v) ∉ insert (v, u) E := by
        intro h
        rcases Finset.mem_insert.mp h with heq' | heq'
        · exact huv (Prod.ext_iff.mp heq').1
        · exact hnotE heq'
      have hcard_ins : (insert (u, v) (insert (v, u) E)).card = 12 := by
        rw [Finset.card_insert_of_notMem hne_pair, Finset.card_insert_of_notMem hvunotE, hE10]
      have hF12 : 12 ≤ F.card := hcard_ins ▸ Finset.card_le_card hsub
      have hmult' : F.card / 2 ≤ 5 := hmult
      omega
  let P : Finset ℝ² := Finset.univ.image p
  have hP5 : P.card = 5 := by
    rw [Finset.card_image_of_injective _ hpinj, Finset.card_fin]
  have hPA : P ⊆ A := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hpA i
  let S : Finset ℝ² := A \ P
  have hSA : S ⊆ A := Finset.sdiff_subset
  have hSnP : ∀ i : Fin 5, p i ∉ S := fun i h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hA_card : A.card = S.card + 5 := by
    have := Finset.card_sdiff_add_card_inter A P
    rw [Finset.inter_eq_right.mpr hPA, hP5] at this
    exact this.symm
  let s : ℝ := 1 / M ^ 2
  have hs : 0 < s := by positivity
  have hedge : ∀ i : Fin 5, s * dist (p i) (p (i + 1)) ^ 2 = 1 := by
    intro i
    rw [hedge_M i]
    dsimp [s]
    field_simp [ne_of_gt hM]
  let w : Fin 5 → ℝ := fun i => s * dist (p i) (p (i + 2)) ^ 2
  have hchord_notE : ∀ i : Fin 5, (p i, p (i + 2)) ∉ E := by
    intro i hmem
    simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact (fin5_chord_not_edge i j).1
        ⟨hpinj (Prod.ext_iff.mp hj).1.symm, hpinj (Prod.ext_iff.mp hj).2.symm⟩
    · exact (fin5_chord_not_edge i j).2
        ⟨hpinj (Prod.ext_iff.mp hj).1.symm, hpinj (Prod.ext_iff.mp hj).2.symm⟩
  have hchord_dist : ∀ i : Fin 5, 0 < dist (p i) (p (i + 2)) ∧ dist (p i) (p (i + 2)) < M := by
    intro i
    have hne : p i ≠ p (i + 2) := hpinj.ne (fin5_chord_ne i)
    exact ⟨dist_pos.mpr hne, h_no_extra_M _ (hpA i) _ (hpA (i + 2)) hne (hchord_notE i)⟩
  have hw_bounds : ∀ i : Fin 5, 0 < w i ∧ w i < 1 := by
    intro i
    obtain ⟨hd0, hdM⟩ := hchord_dist i
    dsimp [w, s]
    have hm2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have hd2 : dist (p i) (p (i + 2)) ^ 2 < M ^ 2 := by nlinarith only [hd0, hdM]
    constructor
    · positivity
    · rw [one_div_mul_eq_div, div_lt_one hm2]; exact hd2
  have hp_pent : IsUnitPentagon p s w := ⟨hs, hedge, fun _ => rfl, hw_bounds⟩
  have hdist_eq : ∀ i j : Fin 5,
      (if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else if j = i + 2 then w i else w j) =
        s * dist (p i) (p j) ^ 2 := by
    intro i j
    have hcases : i = j ∨ j = i + 1 ∨ i = j + 1 ∨ j = i + 2 ∨ i = j + 2 := by
      fin_cases i <;> fin_cases j <;> decide
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero]
    · have hne : i ≠ i + 1 := fin5_step_ne i
      simp only [hne, ↓reduceIte, true_or, hedge i]
    · have hne : j + 1 ≠ j := (fin5_step_ne j).symm
      have hne1 : j ≠ j + 1 + 1 := by fin_cases j <;> decide
      simp only [hne, ↓reduceIte, hne1, or_true]
      rw [dist_comm]
      exact (hedge j).symm
    · have h1 : i ≠ i + 2 := fin5_chord_ne i
      have h2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
      have h3 : i ≠ i + 2 + 1 := by fin_cases i <;> decide
      simp only [h1, ↓reduceIte, h2, h3, or_self]
      rfl
    · have h1 : j + 2 ≠ j := (fin5_chord_ne j).symm
      have h2 : j ≠ j + 2 + 1 := by fin_cases j <;> decide
      have h3 : j + 2 ≠ j + 1 := by fin_cases j <;> decide
      have h4 : j ≠ j + 2 + 2 := by fin_cases j <;> decide
      simp only [h1, ↓reduceIte, h2, h3, h4, or_self]
      rw [dist_comm]
  let D : Finset ℝ := ((distanceSet A).erase M).image (fun d => s * d ^ 2)
  have hM_mem : M ∈ distanceSet A := by
    refine Finset.mem_image.mpr ⟨(p 0, p 1), Finset.mem_offDiag.mpr ⟨hpA 0, hpA 1, @Function.Injective.ne _ _ p hpinj 0 1 (by decide)⟩, ?_⟩
    exact hedge_M 0
  have hD_card : D.card ≤ 5 := by
    have h1 : D.card ≤ ((distanceSet A).erase M).card := Finset.card_image_le
    have h2 : ((distanceSet A).erase M).card + 1 = (distanceSet A).card :=
      Finset.card_erase_add_one hM_mem
    change (distanceSet A).card ≤ 6 at hdist_card
    omega
  have h_in_D : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → (u, v) ∉ E → s * dist u v ^ 2 ∈ D := by
    intro u hu v hv huv hnotE
    have hlt := h_no_extra_M u hu v hv huv hnotE
    refine Finset.mem_image.mpr ⟨dist u v, Finset.mem_erase.mpr ⟨ne_of_lt hlt, ?_⟩, rfl⟩
    exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_offDiag.mpr ⟨hu, hv, huv⟩, rfl⟩
  have hD_bounds : ∀ x ∈ D, 0 < x ∧ x < 1 := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hneM, hrA⟩ := Finset.mem_erase.mp hr
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hrA
    obtain ⟨hu, hv, huvne⟩ := Finset.mem_offDiag.mp huv
    have hle : dist u v ≤ M := hlim ⟨u, hu⟩ ⟨v, hv⟩
    have hlt : dist u v < M := lt_of_le_of_ne hle hneM
    have hpos : 0 < dist u v := dist_pos.mpr huvne
    dsimp [s]
    have hm2 : 0 < M ^ 2 := sq_pos_of_pos hM
    have hd2 : dist u v ^ 2 < M ^ 2 := by nlinarith only [hpos, hlt]
    exact ⟨by positivity, by rw [one_div_mul_eq_div, div_lt_one hm2]; exact hd2⟩
  have hw_in_D : ∀ i : Fin 5, w i ∈ D := by
    intro i
    exact h_in_D _ (hpA i) _ (hpA (i + 2)) (hpinj.ne (fin5_chord_ne i)) (hchord_notE i)
  have hSx_in_D : ∀ x ∈ S, ∀ i : Fin 5, s * dist (p i) x ^ 2 ∈ D := by
    intro x hx i
    have hxA := hSA hx
    have hxP := (Finset.mem_sdiff.mp hx).2
    have hne : p i ≠ x := fun h => hxP (h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hnotE : (p i, x) ∉ E := by
      intro hmem
      simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h1 : p (j + 1) = x := (Prod.ext_iff.mp hj).2
        exact hxP (h1 ▸ Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, rfl⟩)
      · have h1 : p j = x := (Prod.ext_iff.mp hj).2
        exact hxP (h1 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    exact h_in_D _ (hpA i) x hxA hne hnotE
  have hSxy_in_D : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → s * dist x y ^ 2 ∈ D := by
    intro x hx y hy hxy
    have hxA := hSA hx
    have hyA := hSA hy
    have hxP := (Finset.mem_sdiff.mp hx).2
    have hnotE : (x, y) ∉ E := by
      intro hmem
      simp only [E, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨j, hj⟩ | ⟨j, hj⟩
      · have h0 : p j = x := (Prod.ext_iff.mp hj).1
        exact hxP (h0 ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      · have h0 : p (j + 1) = x := (Prod.ext_iff.mp hj).1
        exact hxP (h0 ▸ Finset.mem_image.mpr ⟨j + 1, Finset.mem_univ _, rfl⟩)
    exact h_in_D x hxA y hyA hxy hnotE
  by_cases hinj : Function.Injective w
  · have himg_sub : Finset.univ.image w ⊆ D := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hw_in_D i
    have himg_card : (Finset.univ.image w).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have himg_eq : Finset.univ.image w = D :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hS_in_w : ∀ x ∈ S, ∀ i : Fin 5, ∃ j : Fin 5, w j = s * dist (p i) x ^ 2 := by
      intro x hx i
      have hmem := hSx_in_D x hx i
      rw [← himg_eq] at hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, hj⟩
    have hS1 := hH2 A S hAnc p hpA hpinj s hs w hw_bounds hinj hdist_eq hS_in_w
    omega
  · have hnc : ∀ r : Fin 5, ¬ Collinear ℝ ({p (1 + r), p (2 + r), p (4 + r)} : Set ℝ²) := by
      intro r
      obtain ⟨t12, t14, t24⟩ := fin5_triangle_ne r
      exact hAnc (hpA (1 + r)) (hpA (2 + r)) (hpA (4 + r))
        (hpinj.ne t12) (hpinj.ne t24) (hpinj.ne t14)
    rcases pentagon_classify hp_pent hnc hinj with
        ⟨a0, ha0_eq, hwa⟩ | ⟨r, a0, b0, hab0, haq, hbq, hpat⟩
    · have ha0_pos : 0 < a0 := by rw [← hwa 0]; exact (hw_bounds 0).1
      have hdist_reg : ∀ i j : Fin 5,
          (if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else if j = i + 2 then a0 else a0) =
            s * dist (p i) (p j) ^ 2 := by
        intro i j
        have h := hdist_eq i j
        simp only [hwa] at h
        exact h
      have ha0_D : a0 ∈ D := by rw [← hwa 0]; exact hw_in_D 0
      have hS8 := hH1 A S hAnc hSA p hpA hSnP hpinj s hs a0 ha0_pos ha0_eq hdist_reg
        D hD_card hD_bounds hSx_in_D hSxy_in_D ha0_D
      omega
    · let p' : Fin 5 → ℝ² := fun i => p (i + r)
      have hp'A : ∀ i : Fin 5, p' i ∈ A := fun i => hpA (i + r)
      have hp'nS : ∀ i : Fin 5, p' i ∉ S := fun i => hSnP (i + r)
      have hp'inj : Function.Injective p' := fun i j h => add_right_cancel (hpinj h)
      have hp0 : w (0 + r) = a0 := hpat 0
      have hp2 : w (2 + r) = b0 := hpat 2
      have ha0_b : 0 < a0 ∧ a0 < 1 := by rw [← hp0]; exact hw_bounds (0 + r)
      have hb0_b : 0 < b0 ∧ b0 < 1 := by rw [← hp2]; exact hw_bounds (2 + r)
      have hdist_sym :
          (let w' : Fin 5 → ℝ := ![a0, a0, b0, (a0 - 1) ^ 2, b0]
           ∀ i j : Fin 5,
             (if i = j then 0 else if j = i + 1 ∨ i = j + 1 then 1 else if j = i + 2 then w' i else w' j) =
               s * dist (p' i) (p' j) ^ 2) := by
        dsimp only
        intro i j
        have h := hdist_eq (i + r) (j + r)
        obtain ⟨heq1, heq2, heq3, heq4⟩ := fin5_shift_iff i j r
        rw [← hpat i, ← hpat j]
        simp only [heq1, heq2, heq3, heq4]
        exact h
      have hSx'_in_D : ∀ x ∈ S, ∀ i : Fin 5, s * dist (p' i) x ^ 2 ∈ D :=
        fun x hx i => hSx_in_D x hx (i + r)
      have hp3 : w (3 + r) = (a0 - 1) ^ 2 := hpat 3
      have ha_D : a0 ∈ D := by rw [← hp0]; exact hw_in_D (0 + r)
      have hb_D : b0 ∈ D := by rw [← hp2]; exact hw_in_D (2 + r)
      have hq_D : (a0 - 1) ^ 2 ∈ D := by rw [← hp3]; exact hw_in_D (3 + r)
      have hS8 := hH3 A S hAnc hSA p' hp'A hp'nS hp'inj s hs a0 b0 ha0_b.1 ha0_b.2 hb0_b.1 hb0_b.2
        hab0 haq hbq hdist_sym D hD_card hD_bounds hSx'_in_D ha_D hb_D hq_D
      omega

end Erdos1082H4Proof

theorem OMA.solution :
    OMA.R_Erdos1082_erdos_1082_parts_i_R1_H2_R1_H2_R1_H3_R1_H3_R1.H4 :=
  Erdos1082H4Proof.main_proof
