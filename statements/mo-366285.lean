import Mathlib

/-!
# Do only f-divergences agree with Jeffrey's rule?

Source: https://mathoverflow.net/questions/366285
Credit: @t1c1

Minimizing an f-divergence of the posterior from the prior, subject to new probabilities for the
cells of a partition, gives Jeffrey's rule (Diaconis and Zabell). The asker asks whether only
f-divergences agree with Jeffrey's rule. `main` states that claim on every finite space `Fin n`:
a divergence `D` (nonnegative, zero on the diagonal) that agrees with Jeffrey's rule is an
f-divergence. Points are the atoms of the finite algebra, partitions are the fibres of a surjection
`cell`, priors are strictly positive, and the f-divergence form is only required on positive `q`.
-/

namespace OMA.S_mo_366285

open Finset

/-- `p` is a probability vector on `Fin n`. -/
def IsProb {n : ℕ} (p : Fin n → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The Jeffrey posterior `p x * k i / p(E_i)`, where `E_i` is the cell of `x` (the fibre of
`cell` through `x`) and `k i` is the new probability of that cell. -/
noncomputable def jeffrey {n m : ℕ} (cell : Fin n → Fin m) (p : Fin n → ℝ) (k : Fin m → ℝ) :
    Fin n → ℝ :=
  fun x => p x * k (cell x) / ∑ y ∈ univ.filter (fun y => cell y = cell x), p y

/-- `D` agrees with Jeffrey's rule: for every partition of `Fin n` into the fibres of a surjection
`cell`, every strictly positive prior `p` and every new distribution `k` on the cells, the
Jeffrey posterior is the unique minimizer of `q => D q p` over the probability vectors `q` with
`q(E_i) = k i` for every cell `E_i`. -/
def AgreesWithJeffrey (n : ℕ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (m : ℕ) (cell : Fin n → Fin m), Function.Surjective cell →
    ∀ (p : Fin n → ℝ) (k : Fin m → ℝ), IsProb p → (∀ x, 0 < p x) → IsProb k →
      ∀ q : Fin n → ℝ, IsProb q → (∀ i, ∑ x ∈ univ.filter (fun x => cell x = i), q x = k i) →
        D (jeffrey cell p k) p ≤ D q p ∧ (D q p = D (jeffrey cell p k) p → q = jeffrey cell p k)

/-- `D` is an f-divergence: there is `f`, convex on `(0, oo)` with `f 1 = 0`, such that
`D q p = sum_x p x * f (q x / p x)` for all strictly positive probability vectors `p` and `q`. -/
def IsFDivergence (n : ℕ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∃ f : ℝ → ℝ, ConvexOn ℝ (Set.Ioi 0) f ∧ f 1 = 0 ∧
    ∀ p q : Fin n → ℝ, IsProb p → (∀ x, 0 < p x) → IsProb q → (∀ x, 0 < q x) →
      D q p = ∑ x, p x * f (q x / p x)

theorem main : ∀ (n : ℕ) (D : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
    (∀ p q, IsProb p → (∀ x, 0 < p x) → IsProb q → 0 ≤ D q p) →
    (∀ p, IsProb p → (∀ x, 0 < p x) → D p p = 0) →
    AgreesWithJeffrey n D → IsFDivergence n D := by
  sorry

end OMA.S_mo_366285
