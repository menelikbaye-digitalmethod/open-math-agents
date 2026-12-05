import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Spiders S(1^a, 2^b, 3^c, 4^d) with b odd and d = 2c + 1 are graceful

Credit: @mht77

Write b = 2r+1 and number the vertices breadth-first as in the reduction. The label `lab` of a
position is affine on thirteen ranges of positions whose ranges of values tile 0..m, so it is a
bijection with the centre at 0. Every block of labels is an interval read up or down. The edges
from the centre take 1..r and the top values (the leaves take the very top). Each other family of
edges takes every second value of an interval: with the relation d = 2c + 1 these runs fit together
into the even and the odd values from r+1 to 3r+2c+3d+1. The labeling is moved to the tree along
the numbering, and the tree has m edges because it has m+1 vertices.
-/

namespace OMA.SpiderGraceful4B

/-- x is the parent of y in the breadth-first numbering of S(1^a, 2^b, 3^c, 4^d). -/
def SpiderRel (a b c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + b + c + d) ∨ (a < x ∧ x ≤ a + b + c + d ∧ y = x + b + c + d) ∨
    (a + 2 * b + c + d < x ∧ x ≤ a + 2 * b + 2 * c + 2 * d ∧ y = x + c + d) ∨
    (a + 2 * b + 3 * c + 2 * d < x ∧ x ≤ a + 2 * b + 3 * c + 3 * d ∧ y = x + d)

/-- The label of position p, for b = 2r+1. -/
def lab (a r c d p : ℕ) : ℕ :=
  if p = 0 then 0
  else if p ≤ a then 4 * r + 2 + 3 * c + 4 * d + p
  else if p ≤ a + r + 1 then p + 3 * r + 3 * c + 4 * d + 1 - a
  else if p ≤ a + 2 * r + 1 then p - a - r - 1
  else if p ≤ a + 2 * r + 1 + c then p + r + 2 * c + 4 * d - a
  else if p ≤ a + 2 * r + 1 + c + d then p + r + c + 3 * d - a
  else if p ≤ a + 3 * r + 2 + c + d then a + 4 * r + 2 * c + 2 * d + 3 - p
  else if p ≤ a + 4 * r + 2 + c + d then a + 6 * r + 3 * c + 4 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 2 * c + d then a + 6 * r + 3 * c + 2 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 2 * c + 2 * d then a + 6 * r + 4 * c + 4 * d + 4 - p
  else if p ≤ a + 4 * r + 2 + 3 * c + 2 * d then p - a - 3 * r - 2 * c - d - 2
  else if p ≤ a + 4 * r + 2 + 3 * c + 3 * d then p - a - 3 * r - 3 * c - 2 * d - 2
  else a + 6 * r + 5 * c + 5 * d + 4 - p

lemma lab_s1 (a r c d p : ℕ) (h0 : p = 0) :
    lab a r c d p = 0 := by
  rw [lab, if_pos (by omega)]

lemma lab_s2 (a r c d p : ℕ) (h0 : 0 < p) (h1 : p ≤ a) :
    lab a r c d p = 4 * r + 2 + 3 * c + 4 * d + p := by
  rw [lab, if_neg (by omega), if_pos (by omega)]

lemma lab_s3 (a r c d p : ℕ) (h0 : a < p) (h1 : p ≤ a + r + 1) :
    lab a r c d p = p + 3 * r + 3 * c + 4 * d + 1 - a := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s4 (a r c d p : ℕ) (h0 : a + r + 1 < p) (h1 : p ≤ a + 2 * r + 1) :
    lab a r c d p = p - a - r - 1 := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s5 (a r c d p : ℕ) (h0 : a + 2 * r + 1 < p) (h1 : p ≤ a + 2 * r + 1 + c) :
    lab a r c d p = p + r + 2 * c + 4 * d - a := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s6 (a r c d p : ℕ) (h0 : a + 2 * r + 1 + c < p) (h1 : p ≤ a + 2 * r + 1 + c + d) :
    lab a r c d p = p + r + c + 3 * d - a := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s7 (a r c d p : ℕ) (h0 : a + 2 * r + 1 + c + d < p) (h1 : p ≤ a + 3 * r + 2 + c + d) :
    lab a r c d p = a + 4 * r + 2 * c + 2 * d + 3 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s8 (a r c d p : ℕ) (h0 : a + 3 * r + 2 + c + d < p) (h1 : p ≤ a + 4 * r + 2 + c + d) :
    lab a r c d p = a + 6 * r + 3 * c + 4 * d + 4 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s9 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + c + d < p) (h1 : p ≤ a + 4 * r + 2 + 2 * c + d) :
    lab a r c d p = a + 6 * r + 3 * c + 2 * d + 4 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s10 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 2 * c + d < p) (h1 : p ≤ a + 4 * r + 2 + 2 * c + 2 * d) :
    lab a r c d p = a + 6 * r + 4 * c + 4 * d + 4 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s11 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 2 * c + 2 * d < p) (h1 : p ≤ a + 4 * r + 2 + 3 * c + 2 * d) :
    lab a r c d p = p - a - 3 * r - 2 * c - d - 2 := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s12 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 3 * c + 2 * d < p) (h1 : p ≤ a + 4 * r + 2 + 3 * c + 3 * d) :
    lab a r c d p = p - a - 3 * r - 3 * c - 2 * d - 2 := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]

lemma lab_s13 (a r c d p : ℕ) (h0 : a + 4 * r + 2 + 3 * c + 3 * d < p) :
    lab a r c d p = a + 6 * r + 5 * c + 5 * d + 4 - p := by
  rw [lab, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma lab_cases (a r c d p : ℕ) :
    (p = 0 ∧ lab a r c d p = 0) ∨
    (0 < p ∧ p ≤ a ∧ lab a r c d p = 4 * r + 2 + 3 * c + 4 * d + p) ∨
    (a < p ∧ p ≤ a + r + 1 ∧ lab a r c d p = p + 3 * r + 3 * c + 4 * d + 1 - a) ∨
    (a + r + 1 < p ∧ p ≤ a + 2 * r + 1 ∧ lab a r c d p = p - a - r - 1) ∨
    (a + 2 * r + 1 < p ∧ p ≤ a + 2 * r + 1 + c ∧ lab a r c d p = p + r + 2 * c + 4 * d - a) ∨
    (a + 2 * r + 1 + c < p ∧ p ≤ a + 2 * r + 1 + c + d ∧ lab a r c d p = p + r + c + 3 * d - a) ∨
    (a + 2 * r + 1 + c + d < p ∧ p ≤ a + 3 * r + 2 + c + d ∧ lab a r c d p = a + 4 * r + 2 * c + 2 * d + 3 - p) ∨
    (a + 3 * r + 2 + c + d < p ∧ p ≤ a + 4 * r + 2 + c + d ∧ lab a r c d p = a + 6 * r + 3 * c + 4 * d + 4 - p) ∨
    (a + 4 * r + 2 + c + d < p ∧ p ≤ a + 4 * r + 2 + 2 * c + d ∧ lab a r c d p = a + 6 * r + 3 * c + 2 * d + 4 - p) ∨
    (a + 4 * r + 2 + 2 * c + d < p ∧ p ≤ a + 4 * r + 2 + 2 * c + 2 * d ∧ lab a r c d p = a + 6 * r + 4 * c + 4 * d + 4 - p) ∨
    (a + 4 * r + 2 + 2 * c + 2 * d < p ∧ p ≤ a + 4 * r + 2 + 3 * c + 2 * d ∧ lab a r c d p = p - a - 3 * r - 2 * c - d - 2) ∨
    (a + 4 * r + 2 + 3 * c + 2 * d < p ∧ p ≤ a + 4 * r + 2 + 3 * c + 3 * d ∧ lab a r c d p = p - a - 3 * r - 3 * c - 2 * d - 2) ∨
    (a + 4 * r + 2 + 3 * c + 3 * d < p ∧ lab a r c d p = a + 6 * r + 5 * c + 5 * d + 4 - p) := by
  by_cases g0 : p = 0
  · left
    exact ⟨by omega, lab_s1 a r c d p (by omega)⟩
  by_cases g1 : p ≤ a
  · iterate 1 right
    left
    exact ⟨by omega, by omega, lab_s2 a r c d p (by omega) (by omega)⟩
  by_cases g2 : p ≤ a + r + 1
  · iterate 2 right
    left
    exact ⟨by omega, by omega, lab_s3 a r c d p (by omega) (by omega)⟩
  by_cases g3 : p ≤ a + 2 * r + 1
  · iterate 3 right
    left
    exact ⟨by omega, by omega, lab_s4 a r c d p (by omega) (by omega)⟩
  by_cases g4 : p ≤ a + 2 * r + 1 + c
  · iterate 4 right
    left
    exact ⟨by omega, by omega, lab_s5 a r c d p (by omega) (by omega)⟩
  by_cases g5 : p ≤ a + 2 * r + 1 + c + d
  · iterate 5 right
    left
    exact ⟨by omega, by omega, lab_s6 a r c d p (by omega) (by omega)⟩
  by_cases g6 : p ≤ a + 3 * r + 2 + c + d
  · iterate 6 right
    left
    exact ⟨by omega, by omega, lab_s7 a r c d p (by omega) (by omega)⟩
  by_cases g7 : p ≤ a + 4 * r + 2 + c + d
  · iterate 7 right
    left
    exact ⟨by omega, by omega, lab_s8 a r c d p (by omega) (by omega)⟩
  by_cases g8 : p ≤ a + 4 * r + 2 + 2 * c + d
  · iterate 8 right
    left
    exact ⟨by omega, by omega, lab_s9 a r c d p (by omega) (by omega)⟩
  by_cases g9 : p ≤ a + 4 * r + 2 + 2 * c + 2 * d
  · iterate 9 right
    left
    exact ⟨by omega, by omega, lab_s10 a r c d p (by omega) (by omega)⟩
  by_cases g10 : p ≤ a + 4 * r + 2 + 3 * c + 2 * d
  · iterate 10 right
    left
    exact ⟨by omega, by omega, lab_s11 a r c d p (by omega) (by omega)⟩
  by_cases g11 : p ≤ a + 4 * r + 2 + 3 * c + 3 * d
  · iterate 11 right
    left
    exact ⟨by omega, by omega, lab_s12 a r c d p (by omega) (by omega)⟩
  iterate 12 right
  exact ⟨by omega, lab_s13 a r c d p (by omega)⟩

lemma lab_le (a r c d p : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) :
    lab a r c d p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d := by
  rcases lab_cases a r c d p with h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega

lemma lab_inj (a r c d p q : ℕ) (hp : p ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d)
    (hq : q ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (h : lab a r c d p = lab a r c d q) : p = q := by
  rcases lab_cases a r c d p with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
  rcases lab_cases a r c d q with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;> omega

lemma w0 (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : D ≤ r) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s1 a r c d 0 rfl
  have e2 := lab_s4 a r c d (a + r + 1 + D) (by omega) (by omega)
  refine ⟨0, a + r + 1 + D, ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w1 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j) (q6_0 : D ≤ r + 2 * c) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s9 a r c d (a + 4 * r + 3 + c + d + (c - j)) (by omega) (by omega)
  have e2 := lab_s11 a r c d (a + 4 * r + 3 + 2 * c + 2 * d + (c - j)) (by omega) (by omega)
  refine ⟨a + 4 * r + 3 + c + d + (c - j), a + 4 * r + 3 + 2 * c + 2 * d + (c - j), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w2 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j) (q6_0 : ¬ (D ≤ r + 2 * c)) (q6_1 : D ≤ r + 2 * c + 2 * d) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s12 a r c d (a + 4 * r + 3 + 3 * c + 2 * d + (c + d - j)) (by omega) (by omega)
  have e2 := lab_s13 a r c d (a + 4 * r + 3 + 3 * c + 3 * d + (c + d - j)) (by omega)
  refine ⟨a + 4 * r + 3 + 3 * c + 2 * d + (c + d - j), a + 4 * r + 3 + 3 * c + 3 * d + (c + d - j), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w3 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j) (q6_0 : ¬ (D ≤ r + 2 * c)) (q6_1 : ¬ (D ≤ r + 2 * c + 2 * d)) (q6_2 : D ≤ r + 3 * d + 2 * c - 1) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s5 a r c d (a + 2 * r + 2 + (j - 3 * c - 2)) (by omega) (by omega)
  have e2 := lab_s9 a r c d (a + 4 * r + 3 + c + d + (j - 3 * c - 2)) (by omega) (by omega)
  refine ⟨a + 2 * r + 2 + (j - 3 * c - 2), a + 4 * r + 3 + c + d + (j - 3 * c - 2), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w4 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j) (q6_0 : ¬ (D ≤ r + 2 * c)) (q6_1 : ¬ (D ≤ r + 2 * c + 2 * d)) (q6_2 : ¬ (D ≤ r + 3 * d + 2 * c - 1)) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s3 a r c d (a + 1 + (j - 4 * c - 2)) (by omega) (by omega)
  have e2 := lab_s7 a r c d (a + 2 * r + 2 + c + d + (j - 4 * c - 2)) (by omega) (by omega)
  refine ⟨a + 1 + (j - 4 * c - 2), a + 2 * r + 2 + c + d + (j - 4 * c - 2), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w5 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j + 1) (q6_0 : D ≤ r + 2 * d - 1) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s6 a r c d (a + 2 * r + 2 + c + j) (by omega) (by omega)
  have e2 := lab_s10 a r c d (a + 4 * r + 3 + 2 * c + d + j) (by omega) (by omega)
  refine ⟨a + 2 * r + 2 + c + j, a + 4 * r + 3 + 2 * c + d + j, ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w6 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j + 1) (q6_0 : ¬ (D ≤ r + 2 * d - 1)) (q6_1 : D ≤ r + 2 * c + 3 * d) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s10 a r c d (a + 4 * r + 3 + 2 * c + d + (4 * c + 1 - j)) (by omega) (by omega)
  have e2 := lab_s12 a r c d (a + 4 * r + 3 + 3 * c + 2 * d + (4 * c + 1 - j)) (by omega) (by omega)
  refine ⟨a + 4 * r + 3 + 2 * c + d + (4 * c + 1 - j), a + 4 * r + 3 + 3 * c + 2 * d + (4 * c + 1 - j), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w7 (a r c d D j : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1) (hj : D - r = 2 * j + 1) (q6_0 : ¬ (D ≤ r + 2 * d - 1)) (q6_1 : ¬ (D ≤ r + 2 * c + 3 * d)) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s4 a r c d (a + r + 2 + (r + 4 * c + 1 - j)) (by omega) (by omega)
  have e2 := lab_s8 a r c d (a + 3 * r + 3 + c + d + (r + 4 * c + 1 - j)) (by omega) (by omega)
  refine ⟨a + r + 2 + (r + 4 * c + 1 - j), a + 3 * r + 3 + c + d + (r + 4 * c + 1 - j), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w8 (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : ¬ (D ≤ 3 * r + 2 * c + 3 * d + 1)) (q2_2 : D ≤ 3 * r + 2 * c + 4 * d + 1) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s1 a r c d 0 rfl
  have e2 := lab_s6 a r c d (D + a - r - c - 3 * d) (by omega) (by omega)
  refine ⟨0, D + a - r - c - 3 * d, ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w9 (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : ¬ (D ≤ 3 * r + 2 * c + 3 * d + 1)) (q2_2 : ¬ (D ≤ 3 * r + 2 * c + 4 * d + 1)) (q2_3 : D ≤ 3 * r + 3 * c + 4 * d + 1) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s1 a r c d 0 rfl
  have e2 := lab_s5 a r c d (D + a - r - 2 * c - 4 * d) (by omega) (by omega)
  refine ⟨0, D + a - r - 2 * c - 4 * d, ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w10 (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : ¬ (D ≤ 3 * r + 2 * c + 3 * d + 1)) (q2_2 : ¬ (D ≤ 3 * r + 2 * c + 4 * d + 1)) (q2_3 : ¬ (D ≤ 3 * r + 3 * c + 4 * d + 1)) (q2_4 : D ≤ 4 * r + 2 + 3 * c + 4 * d) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s1 a r c d 0 rfl
  have e2 := lab_s3 a r c d (D + a - 3 * r - 3 * c - 4 * d - 1) (by omega) (by omega)
  refine ⟨0, D + a - 3 * r - 3 * c - 4 * d - 1, ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma w11 (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D)
    (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) (q2_0 : ¬ (D ≤ r)) (q2_1 : ¬ (D ≤ 3 * r + 2 * c + 3 * d + 1)) (q2_2 : ¬ (D ≤ 3 * r + 2 * c + 4 * d + 1)) (q2_3 : ¬ (D ≤ 3 * r + 3 * c + 4 * d + 1)) (q2_4 : ¬ (D ≤ 4 * r + 2 + 3 * c + 4 * d)) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  have e1 := lab_s1 a r c d 0 rfl
  have e2 := lab_s2 a r c d (D - (4 * r + 2 + 3 * c + 4 * d)) (by omega) (by omega)
  refine ⟨0, D - (4 * r + 2 + 3 * c + 4 * d), ?_, ?_⟩
  · unfold SpiderRel
    exact Or.inl ⟨by omega, by omega, by omega⟩
  · rw [e1, e2]
    unfold Nat.dist
    omega

lemma lab_cover (a r c d D : ℕ) (hd : d = 2 * c + 1) (h1 : 1 ≤ D) (h2 : D ≤ a + 2 * (2 * r + 1) + 3 * c + 4 * d) :
    ∃ x y, SpiderRel a (2 * r + 1) c d x y ∧ Nat.dist (lab a r c d x) (lab a r c d y) = D := by
  by_cases q2_0 : D ≤ r
  · exact w0 a r c d D hd h1 h2 q2_0
  by_cases q2_1 : D ≤ 3 * r + 2 * c + 3 * d + 1
  · rcases Nat.even_or_odd' (D - r) with ⟨j, hj | hj⟩
    · by_cases q6_0 : D ≤ r + 2 * c
      · exact w1 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0
      by_cases q6_1 : D ≤ r + 2 * c + 2 * d
      · exact w2 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0 q6_1
      by_cases q6_2 : D ≤ r + 3 * d + 2 * c - 1
      · exact w3 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0 q6_1 q6_2
      exact w4 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0 q6_1 q6_2
    · by_cases q6_0 : D ≤ r + 2 * d - 1
      · exact w5 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0
      by_cases q6_1 : D ≤ r + 2 * c + 3 * d
      · exact w6 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0 q6_1
      exact w7 a r c d D j hd h1 h2 q2_0 q2_1 hj q6_0 q6_1
  by_cases q2_2 : D ≤ 3 * r + 2 * c + 4 * d + 1
  · exact w8 a r c d D hd h1 h2 q2_0 q2_1 q2_2
  by_cases q2_3 : D ≤ 3 * r + 3 * c + 4 * d + 1
  · exact w9 a r c d D hd h1 h2 q2_0 q2_1 q2_2 q2_3
  by_cases q2_4 : D ≤ 4 * r + 2 + 3 * c + 4 * d
  · exact w10 a r c d D hd h1 h2 q2_0 q2_1 q2_2 q2_3 q2_4
  exact w11 a r c d D hd h1 h2 q2_0 q2_1 q2_2 q2_3 q2_4

/-- Positions form: the labeling of the positions 0..m is injective, bounded by m, has the
centre at 0, and its parent-child differences cover 1..m. -/
theorem spider_positions (a b c d : ℕ) (hb : Odd b) (hd : d = 2 * c + 1) :
    ∃ L : ℕ → ℕ, (∀ p ≤ a + 2 * b + 3 * c + 4 * d, L p ≤ a + 2 * b + 3 * c + 4 * d) ∧
      (∀ p ≤ a + 2 * b + 3 * c + 4 * d, ∀ q ≤ a + 2 * b + 3 * c + 4 * d, L p = L q → p = q) ∧
      ∀ D, 1 ≤ D → D ≤ a + 2 * b + 3 * c + 4 * d →
        ∃ x y, SpiderRel a b c d x y ∧ Nat.dist (L x) (L y) = D := by
  obtain ⟨r, rfl⟩ := hb
  exact ⟨lab a r c d, fun p hp => lab_le a r c d p hp,
    fun p hp q hq h => lab_inj a r c d p q hp hq h, fun D h1 h2 => lab_cover a r c d D hd h1 h2⟩

lemma card_eq {V : Type} [Fintype V] (φ : V → ℕ) (M : ℕ) (hinj : Function.Injective φ)
    (hle : ∀ v, φ v ≤ M) (hsurj : ∀ p ≤ M, ∃ v, φ v = p) : Fintype.card V = M + 1 := by
  rw [← Fintype.card_fin (M + 1)]
  refine Fintype.card_of_bijective (f := fun v => (⟨φ v, by have := hle v; omega⟩ : Fin (M + 1)))
    ⟨fun u v h => hinj (by simpa using congrArg Fin.val h), fun p => ?_⟩
  obtain ⟨v, hv⟩ := hsurj p (by omega)
  exact ⟨v, Fin.ext hv⟩

end OMA.SpiderGraceful4B

open SimpleGraph OMA.SpiderGraceful4B in
theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro V _ _ T _ hT hclass
  obtain ⟨a, b, c, d, φ, ⟨hb, hd⟩, hinj, hle, hsurj, hadj⟩ := hclass
  have hadj' : ∀ u v, T.Adj u v ↔ SpiderRel a b c d (φ u) (φ v) ∨ SpiderRel a b c d (φ v) (φ u) :=
    hadj
  have hm : T.edgeFinset.card = a + 2 * b + 3 * c + 4 * d := by
    have h1 := hT.card_edgeFinset
    have h2 := card_eq φ _ hinj hle hsurj
    omega
  intro m
  obtain ⟨L, hLle, hLinj, hcov⟩ := spider_positions a b c d hb hd
  refine ⟨fun v => L (φ v), fun u v h => hinj (hLinj _ (hle u) _ (hle v) h),
    fun v => (hLle _ (hle v)).trans_eq hm.symm, ?_⟩
  intro D hD
  rw [Finset.mem_Icc] at hD
  obtain ⟨x, y, hxy, hd'⟩ := hcov D hD.1 (hD.2.trans_eq hm)
  have hx : x ≤ a + 2 * b + 3 * c + 4 * d := by unfold SpiderRel at hxy; omega
  have hy : y ≤ a + 2 * b + 3 * c + 4 * d := by unfold SpiderRel at hxy; omega
  obtain ⟨u, rfl⟩ := hsurj x hx
  obtain ⟨v, rfl⟩ := hsurj y hy
  exact ⟨u, v, (hadj' u v).mpr (Or.inl hxy), hd'⟩
