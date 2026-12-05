import OMAReductions.R_Erdos101_erdos_101_R1_H1_R7
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R7.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R7
-- Credit: @futurum-dev
-- line_eq (cross-product normal of a line) and zero_collinear are adapted from the reduction Erdos101.erdos_101.R9
-- (homog_collinear_iff_cross_dot, homog_plane_collinear); four_points is copied from the merged reduction R5.

/-! Any centre o outside S works. For p ≠ o the inverted point u = (p - o) / |p - o|^2 satisfies |u|^2 = 1 / |p - o|^2,
so a * |u|^2 + b * u 0 + c * u 1 = 0 holds exactly when a + b * (p 0 - o 0) + c * (p 1 - o 1) = 0: origin circles with
(b, c) ≠ 0 pull back to lines. Inversion is injective away from o, so cardinalities are preserved, an origin circle
carries at most four inverted points (no five points of S are collinear), and each four-point line through p gives one
origin circle through u carrying exactly four inverted points; distinct lines give distinct coefficient triples. -/

namespace OMA101Inv

open EuclideanGeometry
open scoped Classical

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_eq {a b : ℝ²} (hab : a ≠ b) :
    ((a 1 - b 1 ≠ 0 ∨ b 0 - a 0 ≠ 0) ∧ ∀ p : ℝ², p ∈ line[ℝ, a, b] ↔
      (a 1 - b 1) * p 0 + (b 0 - a 0) * p 1 + (a 0 * b 1 - a 1 * b 0) = 0) := by
  have hdiff : b 0 - a 0 ≠ 0 ∨ b 1 - a 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hab
    ext i
    fin_cases i
    · change a 0 = b 0; linarith [h.1]
    · change a 1 = b 1; linarith [h.2]
  constructor
  · rcases hdiff with hx | hy
    · exact Or.inr hx
    · exact Or.inl (fun h => hy (by linarith))
  · intro p
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro hp
      rcases hdiff with hx | hy
      · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
        ext i
        fin_cases i
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 0 + ((p 0 - a 0) / (b 0 - a 0)) * b 0 = p 0
          field_simp [hx]; ring
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 0 - a 0) / (b 0 - a 0)) * a 1 + ((p 0 - a 0) / (b 0 - a 0)) * b 1 = p 1
          field_simp [hx]
          linarith
      · refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
        ext i
        fin_cases i
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 0 + ((p 1 - a 1) / (b 1 - a 1)) * b 0 = p 0
          field_simp [hy]
          linarith
        · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          change (1 - (p 1 - a 1) / (b 1 - a 1)) * a 1 + ((p 1 - a 1) / (b 1 - a 1)) * b 1 = p 1
          field_simp [hy]; ring

lemma zero_collinear (w0 w1 w2 : ℝ) (hne : w0 ≠ 0 ∨ w1 ≠ 0) :
    Collinear ℝ {p : ℝ² | w0 * p 0 + w1 * p 1 + w2 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rcases hne with hw0 | hw1
  · refine ⟨(-w2 / w0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
      (-w1 / w0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : w0 * p 0 + w1 * p 1 + w2 = 0 := hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp; field_simp [hw0]; linarith
    · simp
  · refine ⟨(-w2 / w1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (-w0 / w1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : w0 * p 0 + w1 * p 1 + w2 = 0 := hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp; field_simp [hw1]; linarith

lemma five_free {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²)) (w0 w1 w2 : ℝ)
    (hne : w0 ≠ 0 ∨ w1 ≠ 0) :
    (S.filter (fun p => w0 * p 0 + w1 * p 1 + w2 = 0)).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (S.filter (fun p => w0 * p 0 + w1 * p 1 + w2 = 0)).card)
  have hZS : (Z : Set ℝ²) ⊆ (S : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ S))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (zero_collinear w0 w1 w2 hne).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol

lemma r2_pos {p o : ℝ²} (h : p ≠ o) : 0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := by
  have hne : p 0 - o 0 ≠ 0 ∨ p 1 - o 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    ext i
    fin_cases i
    · change p 0 = o 0; linarith [hc.1]
    · change p 1 = o 1; linarith [hc.2]
  rcases hne with h0 | h1
  · have := pow_pos (abs_pos.mpr h0) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (p 1 - o 1)]
  · have := pow_pos (abs_pos.mpr h1) 2
    rw [sq_abs] at this
    nlinarith [sq_nonneg (p 0 - o 0)]

/-- An abstract inversion about `o`: a map with the two coordinate formulas. -/
lemma inv_sq {o : ℝ²} {f : ℝ² → ℝ²}
    (h0 : ∀ p, f p 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2))
    (h1 : ∀ p, f p 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2))
    {p : ℝ²} (hp : p ≠ o) :
    f p 0 ^ 2 + f p 1 ^ 2 = 1 / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
  have hr := (r2_pos hp).ne'
  rw [h0, h1]
  field_simp

lemma inv_circ {o : ℝ²} {f : ℝ² → ℝ²}
    (h0 : ∀ p, f p 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2))
    (h1 : ∀ p, f p 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2))
    {p : ℝ²} (hp : p ≠ o) (a b c : ℝ) :
    a * (f p 0 ^ 2 + f p 1 ^ 2) + b * f p 0 + c * f p 1 = 0 ↔
      b * p 0 + c * p 1 + (a - b * o 0 - c * o 1) = 0 := by
  have hr := (r2_pos hp).ne'
  rw [inv_sq h0 h1 hp, h0, h1]
  have e : a * (1 / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)) +
      b * ((p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)) +
      c * ((p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)) =
      (b * p 0 + c * p 1 + (a - b * o 0 - c * o 1)) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    field_simp
    ring
  rw [e, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h hr
  · exact Or.inl

lemma inv_inj {o : ℝ²} {f : ℝ² → ℝ²}
    (h0 : ∀ p, f p 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2))
    (h1 : ∀ p, f p 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2))
    {p q : ℝ²} (hp : p ≠ o) (hq : q ≠ o) (h : f p = f q) : p = q := by
  have hr := r2_pos hp
  have hs := r2_pos hq
  have e2 := inv_sq h0 h1 hp
  have e2' := inv_sq h0 h1 hq
  rw [h] at e2
  have ers : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = (q 0 - o 0) ^ 2 + (q 1 - o 1) ^ 2 := by
    have := e2.symm.trans e2'
    rw [one_div, one_div] at this
    exact inv_injective this
  have e0 : f p 0 = f q 0 := by rw [h]
  have e1 : f p 1 = f q 1 := by rw [h]
  rw [h0, h0, ers] at e0
  rw [h1, h1, ers] at e1
  have c0 : p 0 - o 0 = q 0 - o 0 := (div_left_inj' hs.ne').mp e0
  have c1 : p 1 - o 1 = q 1 - o 1 := (div_left_inj' hs.ne').mp e1
  ext i
  fin_cases i
  · change p 0 = q 0; linarith
  · change p 1 = q 1; linarith

end OMA101Inv

open EuclideanGeometry OMA101Inv in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R7.H1 := by
  intro τ hτ S T hTS hnc hT
  obtain ⟨o, ho⟩ := Infinite.exists_notMem_finset S
  have hSo : ∀ p ∈ S, p ≠ o := fun p hp hpo => ho (hpo ▸ hp)
  refine ⟨o, hSo, ?_⟩
  intro ιo Sinv Tinv
  have h0 : ∀ p, ιo p 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    intro p
    simp [ιo]
  have h1 : ∀ p, ιo p 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    intro p
    simp [ιo]
  have hinj : Set.InjOn ιo (S : Set ℝ²) := fun p hp q hq h =>
    inv_inj h0 h1 (hSo p hp) (hSo q hq) h
  have hfilt : ∀ a b c : ℝ,
      Sinv.filter (fun u => a * (u 0 ^ 2 + u 1 ^ 2) + b * u 0 + c * u 1 = 0) =
        (S.filter (fun p => b * p 0 + c * p 1 + (a - b * o 0 - c * o 1) = 0)).image ιo := by
    intro a b c
    ext v
    simp only [Sinv, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨p, hpS, rfl⟩, hv⟩
      exact ⟨p, ⟨hpS, (inv_circ h0 h1 (hSo p hpS) a b c).mp hv⟩, rfl⟩
    · rintro ⟨p, ⟨hpS, hp⟩, rfl⟩
      exact ⟨⟨p, hpS, rfl⟩, (inv_circ h0 h1 (hSo p hpS) a b c).mpr hp⟩
  have hScard : Sinv.card = S.card := Finset.card_image_of_injOn hinj
  refine ⟨hScard, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hTS)), ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hu
    rw [inv_sq h0 h1 (hSo p hpS)]
    exact (one_div_pos.mpr (r2_pos (hSo p hpS))).ne'
  · intro a b c hbc
    rw [hfilt]
    exact Finset.card_image_le.trans (five_free hnc b c _ hbc)
  · intro u hu
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hu
    have hpS := hTS hpT
    obtain ⟨A, hAcard, hA⟩ := hT p hpT
    have key : ∀ L : AffineSubspace ℝ ℝ², ∃ w : ℝ × ℝ × ℝ, L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
        ((w.1 ≠ 0 ∨ w.2.1 ≠ 0) ∧ ∀ q : ℝ², q ∈ L ↔ w.1 * q 0 + w.2.1 * q 1 + w.2.2 = 0) := by
      intro L
      by_cases hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)
      · obtain ⟨⟨a, -, b, -, hne, rfl⟩, -⟩ := hL
        exact ⟨(a 1 - b 1, b 0 - a 0, a 0 * b 1 - a 1 * b 0), fun _ => line_eq hne⟩
      · exact ⟨(0, 0, 0), fun h => absurd h hL⟩
    choose ν hν using key
    let g : AffineSubspace ℝ ℝ² → ℝ × ℝ × ℝ := fun L =>
      ((ν L).2.2 + (ν L).1 * o 0 + (ν L).2.1 * o 1, (ν L).1, (ν L).2.1)
    have hg : Set.InjOn g (A : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 h1L L2 h2L h12
      have e1 := hν L1 (hA L1 h1L).2
      have e2 := hν L2 (hA L2 h2L).2
      simp only [g, Prod.mk.injEq] at h12
      obtain ⟨ha, hb, hc⟩ := h12
      refine SetLike.ext fun q => ?_
      rw [e1.2, e2.2, hb, hc]
      have : (ν L1).2.2 = (ν L2).2.2 := by rw [hb, hc] at ha; linarith
      rw [this]
    refine ⟨A.image g, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hg, hScard]
      exact hAcard
    · intro abc habc
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp habc
      have e := hν L (hA L hL).2
      have hw : ∀ q : ℝ², (ν L).1 * q 0 + (ν L).2.1 * q 1 +
          ((ν L).2.2 + (ν L).1 * o 0 + (ν L).2.1 * o 1 - (ν L).1 * o 0 - (ν L).2.1 * o 1) = 0 ↔
          q ∈ L := by
        intro q
        rw [e.2 q]
        constructor <;> intro h <;> linarith
      refine ⟨e.1, ?_, ?_⟩
      · exact (inv_circ h0 h1 (hSo p hpS) _ _ _).mpr ((hw p).mpr (hA L hL).1)
      · rw [hfilt]
        have : S.filter (fun q => (ν L).1 * q 0 + (ν L).2.1 * q 1 +
            ((ν L).2.2 + (ν L).1 * o 0 + (ν L).2.1 * o 1 - (ν L).1 * o 0 - (ν L).2.1 * o 1) = 0) =
            S.filter (fun q => q ∈ L) := Finset.filter_congr (fun q _ => hw q)
        rw [this, Finset.card_image_of_injOn (hinj.mono (by
          intro q hq
          exact (Finset.mem_filter.mp hq).1))]
        exact four_points (hA L hL).2
