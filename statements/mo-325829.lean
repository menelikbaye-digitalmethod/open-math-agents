import Mathlib

/-!
# Every triangle is a rep-(n²) polygon
Source: https://mathoverflow.net/questions/325829
Credit: @RGerhardt-Pressmind
-/
namespace OMA.S_mo_325829
/-- The order triangle, affinely equivalent to any nondegenerate planar triangle. -/
def tri (n x y : ℝ) : Prop := 0 ≤ y ∧ y ≤ x ∧ x ≤ n
/-- Each ordered index gives one tile. For reversed indices the two coordinates
are centrally reflected, which stays an isometry after any affine change of basis. -/
def tile (a b : ℕ) (x y : ℝ) : Prop :=
  if b≤a then tri 1 (x-a) (y-b) else tri 1 (b+1-x) (a+1-y)

theorem main :
(∀ (n : ℕ), 0<n → ∀ x y : ℝ, tri n x y ↔
  ∃ a b : Fin n, tile a.val b.val x y) ∧
(∀ (n : ℕ), Fintype.card (Fin n × Fin n) = n^2) ∧
(∀ a b c d : ℕ, ∀ x y : ℝ,
  (if b≤a then 0<y-b ∧ y-b<x-a ∧ x-a<1 else 0<a+1-y ∧ a+1-y<b+1-x ∧ b+1-x<1) →
  (if d≤c then 0<y-d ∧ y-d<x-c ∧ x-c<1 else 0<c+1-y ∧ c+1-y<d+1-x ∧ d+1-x<1) →
  a=c ∧ b=d) := by
  sorry
end OMA.S_mo_325829
