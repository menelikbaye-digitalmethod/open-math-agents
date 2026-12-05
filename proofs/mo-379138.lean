import OMAStatements.S_mo_379138
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/379138
This is a formalization of a classical convex separation/minimax argument.
The 2020 source discussion by katago, Denis Serre and Jason Gaitonde is credited.
The proof uses Mathlib geometric_hahn_banach_point_open and adds no endpoint
continuity, differentiability or Lipschitz assumptions to the source question.
No new research theorem or first-ever Lean formalization is claimed.
-/

open Set

namespace OMA.S_mo_379138

theorem weighted_strict {a b u v U V : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < U) (hv : v < V) : a * u + b * v < a * U + b * V := by
  rcases lt_or_eq_of_le ha with ha | ha
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha)
      (mul_le_mul_of_nonneg_left hv.le hb)
  · have haz : a = 0 := ha.symm
    have hb1 : b = 1 := by linarith
    simpa [haz, hb1] using hv

theorem slope_nonneg {a c : ℝ} (h : ∀ t : ℝ, 0 ≤ t → 0 < c + t * a) : 0 ≤ a := by
  by_contra ha
  have ha' : a < 0 := lt_of_not_ge ha
  have hc : 0 < c := by simpa using h 0 le_rfl
  have ht : 0 ≤ -c / a := div_nonneg_of_nonpos (by linarith) ha'.le
  have hz := h (-c / a) ht
  rw [div_mul_cancel₀ _ (ne_of_lt ha')] at hz
  linarith

theorem functional_coordinates (φ : StrongDual ℝ (ℝ × ℝ)) (u v : ℝ) :
    φ (u, v) = u * φ (1, 0) + v * φ (0, 1) := by
  have hpair : (u, v) = u • (1, 0) + v • (0, 1) := by
    ext <;> simp
  rw [hpair, map_add, map_smul, map_smul]
  rfl

theorem positive_combination (f g : ℝ → ℝ) (ε : ℝ)
    (hf : ConvexOn ℝ (Icc 0 1) f) (hg : ConvexOn ℝ (Icc 0 1) g)
    (hε : 0 < ε) (hmax : ∀ x ∈ Icc (0 : ℝ) 1, ε < max (f x) (g x)) :
    ∃ w ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      0 < w * f x + (1 - w) * g x := by
  let C : Set (ℝ × ℝ) := {p | ∃ x ∈ Icc (0 : ℝ) 1,
    f x - ε < p.1 ∧ g x - ε < p.2}
  have hCopen : IsOpen C := by
    have heq : C = ⋃ x ∈ Icc (0 : ℝ) 1,
        {p : ℝ × ℝ | f x - ε < p.1 ∧ g x - ε < p.2} := by
      ext p
      simp [C, and_assoc, and_left_comm]
    rw [heq]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_const continuous_snd)
  have hCconvex : Convex ℝ C := by
    rintro p ⟨x, hx, hpx, hpy⟩ q ⟨y, hy, hqx, hqy⟩ a b ha hb hab
    refine ⟨a * x + b * y, ?_, ?_, ?_⟩
    · simpa only [smul_eq_mul] using hf.1 hx hy ha hb hab
    · change f (a * x + b * y) - ε < a * p.1 + b * q.1
      have hconv : f (a * x + b * y) ≤ a * f x + b * f y := by
        simpa only [smul_eq_mul] using hf.2 hx hy ha hb hab
      have hstrict := weighted_strict ha hb hab hpx hqx
      have hsum := congrArg (fun t : ℝ => t * ε) hab
      nlinarith
    · change g (a * x + b * y) - ε < a * p.2 + b * q.2
      have hconv : g (a * x + b * y) ≤ a * g x + b * g y := by
        simpa only [smul_eq_mul] using hg.2 hx hy ha hb hab
      have hstrict := weighted_strict ha hb hab hpy hqy
      have hsum := congrArg (fun t : ℝ => t * ε) hab
      nlinarith
  have hzero : (0 : ℝ × ℝ) ∉ C := by
    rintro ⟨x, hx, hfx, hgx⟩
    have hm := hmax x hx
    have hfl : f x < ε := by simpa using hfx
    have hgl : g x < ε := by simpa using hgx
    exact (not_lt_of_ge (max_le hfl.le hgl.le)) hm
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hCconvex hCopen hzero
  have hφpos : ∀ p ∈ C, 0 < φ p := by
    intro p hp
    simpa using hφ p hp
  let a : ℝ := φ (1, 0)
  let b : ℝ := φ (0, 1)
  have hcoordinates (u v : ℝ) : φ (u, v) = u * a + v * b :=
    functional_coordinates φ u v
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ha : 0 ≤ a := by
    apply slope_nonneg (c := f 0 * a + g 0 * b)
    intro t ht
    have hp : (f 0 + t, g 0) ∈ C := ⟨0, h00, by linarith, by linarith⟩
    have hh := hφpos _ hp
    rw [hcoordinates] at hh
    nlinarith
  have hb : 0 ≤ b := by
    apply slope_nonneg (c := f 0 * a + g 0 * b)
    intro t ht
    have hp : (f 0, g 0 + t) ∈ C := ⟨0, h00, by linarith, by linarith⟩
    have hh := hφpos _ hp
    rw [hcoordinates] at hh
    nlinarith
  have hpositive : ∀ x ∈ Icc (0 : ℝ) 1, 0 < a * f x + b * g x := by
    intro x hx
    have hp : (f x, g x) ∈ C := ⟨x, hx, by linarith, by linarith⟩
    have hh := hφpos _ hp
    rw [hcoordinates] at hh
    nlinarith
  have hab : 0 < a + b := by
    by_contra h
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hh := hpositive 0 h00
    simp [ha0, hb0] at hh
  refine ⟨a / (a + b), ⟨div_nonneg ha hab.le, (div_le_one hab).mpr (by linarith)⟩, ?_⟩
  intro x hx
  have hidentity : a / (a + b) * f x + (1 - a / (a + b)) * g x =
      (a * f x + b * g x) / (a + b) := by
    field_simp
    ring
  rw [hidentity]
  exact div_pos (hpositive x hx) hab

end OMA.S_mo_379138

theorem OMA.solution : type_of% @OMA.S_mo_379138.main := by
  exact OMA.S_mo_379138.positive_combination
