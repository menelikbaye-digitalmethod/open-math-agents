import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting points on weighted slices and maximizing the count

Source: https://mathoverflow.net/questions/143464 (Stanley Yao Xiao).
Credit: @davidNbreslauer

The equality fixes a weighted degree and the inequality bounds a positive real cost.
In dimension `d + 2`, eliminate the last coordinate to obtain a region in real
dimension `d + 1`. Dividing its volume by the last weight accounts for the
congruence that makes the eliminated coordinate integral.

The estimate is uniform in the degree, including slices on a cost boundary.
For each budget the least maximizing degree has a solution whose last coordinate
vanishes. The scaled degree of every maximizer is compared with the best value
of the continuous slice profile over all nonnegative real degrees.

Pietro Majer's answer to the source question treats weak convergence along fixed
rays. For quantitative estimates on nonparallel slices see Garcia and Udell,
Theorem A, https://arxiv.org/abs/2503.01027.
-/

namespace OMA.S_mo_143464

open MeasureTheory
open scoped BigOperators

/-- The two constraints on a tuple of nonnegative integer coordinates. -/
def Feasible {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (D : ℕ) (T : ℝ) (x : Fin n → ℕ) : Prop :=
  (∑ i, w i * x i) = D ∧ (∑ i, v i * (x i : ℝ)) ≤ T

/-- Number of integer solutions at degree `D` and budget `T`. -/
noncomputable def count {n : ℕ} (w : Fin n → ℕ) (v : Fin n → ℝ)
    (D : ℕ) (T : ℝ) : ℕ :=
  Nat.card {x : Fin n → ℕ // Feasible w v D T x}

/-- Value of the last coordinate after fixing the real weighted degree `s`. -/
noncomputable def lastCoordinate {d : ℕ} (w : Fin (d + 2) → ℕ) (s : ℝ)
    (y : Fin (d + 1) → ℝ) : ℝ :=
  (s - ∑ i, (w i.castSucc : ℝ) * y i) / (w (Fin.last (d+1)) : ℝ)

/-- Projection of the nonnegative real degree slice with unit cost budget. -/
def sectionRegion {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (s : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ 0 ≤ lastCoordinate w s y ∧
    (∑ i, v i.castSucc * y i) + v (Fin.last (d+1)) * lastCoordinate w s y ≤ 1}

/-- Product Lebesgue volume of the projection divided by the last weight. -/
noncomputable def profile {d : ℕ} (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ)
    (s : ℝ) : ℝ :=
  ((Measure.pi (fun _ : Fin (d + 1) => (volume : Measure ℝ))) (sectionRegion w v s)).toReal /
    (w (Fin.last (d+1)) : ℝ)

theorem main :
  ∀ (d : ℕ) (w : Fin (d + 2) → ℕ) (v : Fin (d + 2) → ℝ),
    (∀ i, 0 < w i) → (∀ i, 0 < v i) → Finset.univ.gcd w = 1 →
    (∀ T : ℝ, 0 ≤ T →
      ∃ D : ℕ, (∀ E : ℕ, count w v E T ≤ count w v D T) ∧
        (∀ E : ℕ, count w v E T = count w v D T → D ≤ E) ∧
        ∃ x : Fin (d + 2) → ℕ, Feasible w v D T x ∧ x (Fin.last (d+1)) = 0) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      (∀ D : ℕ, |(count w v D T : ℝ) - T^(d+1) * profile w v ((D : ℝ)/T)| ≤ C * T^d) ∧
      (∀ D : ℕ, (∀ E : ℕ, count w v E T ≤ count w v D T) →
        sSup (profile w v '' Set.Ici 0) - profile w v ((D : ℝ)/T) ≤ C/T) := by
  sorry

end OMA.S_mo_143464
