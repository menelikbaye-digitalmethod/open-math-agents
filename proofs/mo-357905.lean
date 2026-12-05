import OMAStatements.S_mo_357905
import Mathlib

/-!
The piecewise construction and use of Darboux follow @bepolabs (#117024).
The first verified proof was by @marcusbuffett (#84352). Darboux removes the
negative derivative branch; continuity then separates the two solution curves
on the positive ray, where they are disjoint.
-/

namespace OMA.Sol_mo_357905

noncomputable def f (x y : ℝ) : ℝ :=
  if y = 0 then 0 else if 0 < x ∧ y = x ^ 3 then 3 * x ^ 2 else -1

noncomputable def y₂ (x : ℝ) : ℝ := if 0 < x then x ^ 3 else 0

lemma y₂_deriv (x : ℝ) : HasDerivAt y₂ (f x (y₂ x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [show y₂ x = 0 by simp [y₂, not_lt.mpr hx.le], show f x 0 = 0 by simp [f]]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with z hz
    simp [y₂, not_lt.mpr (le_of_lt (Set.mem_Iio.mp hz))]
  · rw [show y₂ 0 = 0 by simp [y₂], show f 0 0 = 0 by simp [f]]
    have h1 : HasDerivWithinAt y₂ 0 (Set.Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      · intro z hz; simp [y₂, not_lt.mpr (show z ≤ 0 from hz)]
      · simp [y₂]
    have h2 : HasDerivWithinAt y₂ 0 (Set.Ici 0) 0 := by
      have this : HasDerivWithinAt (fun x : ℝ => x ^ 3) 0 (Set.Ici 0) 0 := by
        simpa using (hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt (s := Set.Ici 0)
      apply this.congr
      · intro z hz
        rcases (show (0 : ℝ) ≤ z from hz).lt_or_eq with h | rfl <;> simp [y₂, *]
      · simp [y₂]
    have := h1.union h2
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · have hy : y₂ x = x ^ 3 := by simp [y₂, hx]
    rw [hy, show f x (x ^ 3) = 3 * x ^ 2 by simp [f, hx, pow_ne_zero 3 hx.ne']]
    refine ((hasDerivAt_pow 3 x).congr_of_eventuallyEq ?_).congr_deriv (by norm_num)
    · filter_upwards [Ioi_mem_nhds hx] with z hz
      simp [y₂, show (0:ℝ) < z from hz]

lemma classify (y : ℝ → ℝ) (h0 : y 0 = 0) (hd : ∀ x, HasDerivAt y (f x (y x)) x) :
    y = (fun _ => 0) ∨ y = y₂ := by
  have connected : (Set.univ.image fun x => f x (y x)).OrdConnected :=
    Set.ordConnected_univ.image_hasDerivWithinAt fun x _ => (hd x).hasDerivWithinAt
  have allowed (x : ℝ) : y x = 0 ∨ (0 < x ∧ y x = x^3) := by
    by_contra! bad
    have hx : f x (y x) = -1 := by
      rw [f, if_neg bad.1, if_neg (fun h => bad.2 h.1 h.2)]
    have hz : f 0 (y 0) = 0 := by simp [f, h0]
    have middle : (-1/2 : ℝ) ∈ Set.Icc (f x (y x)) (f 0 (y 0)) := by
      rw [hx,hz]
      constructor <;> norm_num
    obtain ⟨z, -, h⟩ := connected.out ⟨x, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩ middle
    change f z (y z) = -1/2 at h
    unfold f at h
    split_ifs at h <;> nlinarith [sq_nonneg z]
  have nonpositive (x : ℝ) (hx : x ≤ 0) : y x = 0 :=
    (allowed x).resolve_right (fun h => (not_lt_of_ge hx) h.1)
  have cy := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ray : IsPreconnected (Set.Ioi (0 : ℝ)) := isPreconnected_Ioi
  rw [isPreconnected_iff_subset_of_disjoint_closed] at ray
  obtain h | h := ray {x | y x = 0} {x | y x = x^3}
    (isClosed_eq cy continuous_const) (isClosed_eq cy (continuous_pow 3))
    (fun x _ => (allowed x).imp id And.right) (by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hx,h0,h3⟩
      exact pow_ne_zero 3 hx.ne' (h3.symm.trans h0))
  · left
    funext x
    exact (le_or_gt x 0).elim (nonpositive x) (fun hx => h hx)
  · right
    funext x
    by_cases hx : 0 < x
    · simpa [y₂,hx] using h hx
    · simpa [y₂,hx] using nonpositive x (le_of_not_gt hx)

end OMA.Sol_mo_357905

open OMA.Sol_mo_357905 in
theorem OMA.solution : type_of% @OMA.S_mo_357905.main := by
  refine ⟨f, 0, 0, ?_⟩
  suffices {y : ℝ → ℝ | y 0 = 0 ∧ ∀ x : ℝ, HasDerivAt y (f x (y x)) x} =
      {fun _ => 0, y₂} by
    rw [this, Set.ncard_pair]
    intro h
    simpa [y₂] using congrFun h 1
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hd⟩
    exact classify y h0 hd
  · rintro (rfl | rfl)
    · exact ⟨rfl, fun x => by simpa [f] using hasDerivAt_const x (0 : ℝ)⟩
    · exact ⟨by simp [y₂], y₂_deriv⟩
