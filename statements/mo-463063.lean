import Mathlib

/-!
# Left–right balance for a freely expanding hard-disk gas

Source: https://mathoverflow.net/questions/463063

The initial centers are uniform over admissible configurations in the
left half of a rectangle. Initial velocities are independently uniform
on the sphere of total kinetic energy `Kn`. After the partition is
removed, the disks move by free flight and specular elastic collisions.
The admissible configurations use the wall clearance and center
separation `ε` from the source's displayed model.

The proposed balance is a joint limit in probability as particle count
and elapsed time grow, with `nε` bounded above and away from zero.
Centers exactly on the midline are counted on the left.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_463063

open Set MeasureTheory
open scoped InnerProductSpace

/-- Positions or velocities of all labelled particles, in Euclidean coordinates. -/
abbrev Config (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 2)

/-- Squared center separation of two particles. -/
noncomputable def separationSq {n : ℕ} (x : Config n) (i j : Fin n) : ℝ :=
  ∑ d : Fin 2, (x (i, d) - x (j, d)) ^ 2

/-- The constraints on centers after the partition has been removed. -/
def Admissible {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x : Config n) : Prop :=
  (∀ i d, |x (i, d)| ≤ R d - ε) ∧
    ∀ i j, i ≠ j → ε ^ 2 ≤ separationSq x i j

/-- The normal of a single wall contact or of a single pair contact. -/
def IsContactNormal {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x u : Config n) : Prop :=
  (∃ i : Fin n, ∃ d : Fin 2, |x (i, d)| = R d - ε ∧
    ∀ p : Fin n × Fin 2, u p = if p = (i, d) then 1 else 0) ∨
  (∃ i j : Fin n, i ≠ j ∧ separationSq x i j = ε ^ 2 ∧
    ∀ p : Fin n × Fin 2,
      u p = if p.1 = i then x (i, p.2) - x (j, p.2)
        else if p.1 = j then x (j, p.2) - x (i, p.2) else 0)

/-- A nonsingular trajectory up to time `T`, given by straight flight segments
and reflections of the full velocity in a single contact normal at each collision. -/
def Reaches {n : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) (x v y : Config n) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n)
    (w : Fin (m + 1) → Config n),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = T ∧
    q 0 = x ∧ q (Fin.last (m + 1)) = y ∧ w 0 = v ∧
    (∀ k : Fin (m + 1),
      q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
        ∀ s ∈ Icc (t k.castSucc) (t k.succ),
          Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
    ∀ k : Fin m, ∃ u : Config n,
      IsContactNormal R ε (q k.castSucc.succ) u ∧
      ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
      (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' →
        ∃ c : ℝ, u' = c • u) ∧
      w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u

/-- Normalize a finite measure by its total mass. -/
noncomputable def normalize {X : Type*} [MeasurableSpace X] (μ : Measure X) : Measure X :=
  (μ univ)⁻¹ • μ

/-- Independent uniform initial positions on the left and uniform directions
on the velocity sphere of squared radius `2Kn`. -/
noncomputable def initialLaw (n : ℕ) (R : Fin 2 → ℝ) (ε K : ℝ) :
    Measure (Config n × Config n) :=
  let positions := {x : Config n | Admissible R ε x ∧ ∀ i, x (i, 0) ≤ -ε}
  let velocities := Metric.sphere (0 : Config n) (Real.sqrt (2 * K * n))
  (normalize (volume.restrict positions)).prod
    (normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict velocities))

/-- Absolute difference in the two occupation counts, divided by particle count. -/
noncomputable def imbalance {n : ℕ} (x : Config n) : ℝ := by
  classical
  let left := (Finset.univ.filter (fun i : Fin n => x (i, 0) ≤ 0)).card
  exact |2 * (left : ℝ) - n| / n

/-- The occupation imbalance vanishes in probability in the joint large-time,
large-particle limit under Boltzmann–Grad scaling. -/
theorem main :
    ∀ (R : Fin 2 → ℝ) (K cMin cMax : ℝ),
      (∀ d, 0 < R d) → 0 < K → 0 < cMin → cMin ≤ cMax →
      ∀ η ∈ Ioo (0 : ℝ) 1, ∃ N : ℕ, ∃ T₀ > (0 : ℝ),
        ∀ (n : ℕ) (ε T : ℝ), N ≤ n → 0 < n →
          cMin ≤ (n : ℝ) * ε → (n : ℝ) * ε ≤ cMax → T₀ ≤ T →
          ENNReal.ofReal (1 - η) ≤ initialLaw n R ε K
            {z | ∃ y : Config n, Reaches R ε T z.1 z.2 y ∧ imbalance y ≤ η} := by
  sorry

end OMA.S_mo_463063
