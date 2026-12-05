import OMAStatements.S_mo_357697
import Mathlib

open Complex Set Polynomial
open OMA.S_mo_357697

namespace SquareQuadDisproof

private theorem corner_fourth {w v a b : ℂ}
    (ha : a ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ))
    (hb : b ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ)) :
    (a - b) ^ 4 = 0 ∨ (a - b) ^ 4 = 16 * v ^ 4 ∨ (a - b) ^ 4 = -4 * v ^ 4 := by
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  all_goals
    first
    | left; ring_nf; done
    | right; left; ring_nf <;> simp only [I_pow_four] <;> ring; done
    | right; right; ring_nf <;> simp only [I_sq, I_pow_three, I_pow_four] <;> ring

private def obstruction {R : Type*} [CommRing R] (a b c : R) : R :=
  let x := (a - b) ^ 4
  let y := (a - c) ^ 4
  x * y * (x - y) * (x + 4 * y) * (4 * x + y)

private theorem obstruction_zero (q : ℂ × ℂ × ℂ × ℂ) (hq : IsSquareQuad q) :
    obstruction q.1 q.2.1 q.2.2.1 = 0 := by
  rcases hq with ⟨w, v, h⟩
  have ha : q.1 ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by rw [← h]; simp
  have hb : q.2.1 ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by rw [← h]; simp
  have hc : q.2.2.1 ∈ ({w + v, w + I * v, w - v, w - I * v} : Set ℂ) := by rw [← h]; simp
  unfold obstruction
  dsimp only
  rcases corner_fourth ha hb with hb | hb | hb <;>
    rcases corner_fourth ha hc with hc | hc | hc <;> rw [hb, hc] <;> ring

private def reference : ℂ × ℂ × ℂ × ℂ := (0, 1, 3, 0)

private theorem reference_ne : obstruction reference.1 reference.2.1 reference.2.2.1 ≠ 0 := by
  norm_num [reference, obstruction]

private def line (q : ℂ × ℂ × ℂ × ℂ) (z : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (q.1 + z * (0 - q.1), q.2.1 + z * (1 - q.2.1),
   q.2.2.1 + z * (3 - q.2.2.1), q.2.2.2 + z * (0 - q.2.2.2))

private theorem line_zero (q : ℂ × ℂ × ℂ × ℂ) : line q 0 = q := by
  cases q with
  | mk a q => rcases q with ⟨b, c, d⟩; simp [line]

private theorem line_one (q : ℂ × ℂ × ℂ × ℂ) : line q 1 = reference := by
  simp [line, reference]

private theorem no_sign_change (f : (ℂ × ℂ × ℂ × ℂ) → ℝ) (hf : Continuous f)
    (hz : ∀ q, f q = 0 → IsSquareQuad q) (q : ℂ × ℂ × ℂ × ℂ) :
    ¬ f q * f reference < 0 := by
  intro hneg
  let P : ℂ[X] := obstruction (C q.1 + X * C (0 - q.1))
    (C q.2.1 + X * C (1 - q.2.1)) (C q.2.2.1 + X * C (3 - q.2.2.1))
  have hP (z : ℂ) : P.eval z =
      obstruction (line q z).1 (line q z).2.1 (line q z).2.2.1 := by
    simp [P, obstruction, line, mul_comm z q.1]
  have hP0 : P ≠ 0 := by
    intro h
    have he := hP 1
    rw [h, eval_zero, line_one] at he
    exact reference_ne he.symm
  let g : ℂ → ℝ := fun z => f (line q z)
  have hg : Continuous g := by
    unfold g line
    fun_prop
  let Z : Set ℂ := {z | g z = 0}
  have hsub : Z ⊆ {z | P.IsRoot z} := by
    intro z hz'
    change P.eval z = 0
    rw [hP]
    exact obstruction_zero (line q z) (hz _ hz')
  have hZ : Z.Countable := ((Polynomial.finite_setOfPred_isRoot hP0).subset hsub).countable
  have hc := hZ.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have hinterval := (hc.isPreconnected.image g hg.continuousOn).ordConnected
  have hq0 : f q ≠ 0 := by intro h; rw [h, zero_mul] at hneg; exact (lt_irrefl 0) hneg
  have href0 : f reference ≠ 0 := by
    intro h; rw [h, mul_zero] at hneg; exact (lt_irrefl 0) hneg
  have hq : f q ∈ g '' Zᶜ := by
    have hzero : g 0 = f q := by change f (line q 0) = _; rw [line_zero]
    exact ⟨0, by change g 0 ≠ 0; rwa [hzero], hzero⟩
  have href : f reference ∈ g '' Zᶜ := by
    have hone : g 1 = f reference := by change f (line q 1) = _; rw [line_one]
    exact ⟨1, by change g 1 ≠ 0; rwa [hone], hone⟩
  have hzero : (0 : ℝ) ∈ g '' Zᶜ := by
    rcases mul_neg_iff.mp hneg with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hinterval.out href hq ⟨hb.le, ha.le⟩
    · exact hinterval.out hq href ⟨ha.le, hb.le⟩
  obtain ⟨z, hn, he⟩ := hzero
  exact hn he

end SquareQuadDisproof

open SquareQuadDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357697.main) := by
  rintro ⟨f, hf, ⟨a, b, c, d, _, _, _, _, _, _, hsign⟩, hz⟩
  have hne : f reference ≠ 0 := fun h => reference_ne (obstruction_zero _ (hz _ h))
  have hcases := mul_neg_iff.mp hsign
  rcases lt_or_gt_of_ne hne with href | href
  · rcases hcases with ⟨hpos, _⟩ | ⟨_, hpos⟩
    · exact no_sign_change f hf hz (a, b, c, d) (mul_neg_of_pos_of_neg hpos href)
    · exact no_sign_change f hf hz (b, c, d, a) (mul_neg_of_pos_of_neg hpos href)
  · rcases hcases with ⟨_, hneg⟩ | ⟨hneg, _⟩
    · exact no_sign_change f hf hz (b, c, d, a) (mul_neg_of_neg_of_pos hneg href)
    · exact no_sign_change f hf hz (a, b, c, d) (mul_neg_of_neg_of_pos hneg href)
