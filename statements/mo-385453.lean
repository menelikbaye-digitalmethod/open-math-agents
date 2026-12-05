import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Meeting Time of Two Independent Continuous-Time Random Walks on Bounded-Degree Graphs

Source: https://mathoverflow.net/questions/385453
Credit: Ron P

Let `X_t` and `Y_t` be independent continuous-time simple random walks (each jumping at unit rate
to a uniformly random neighbor) on a finite connected simple graph `G = (V, E)` with `|V| = n ≥ 2`
and maximum degree `≤ d`. Let `T = inf {t > 0 : X_t = Y_t, X_{t-} ≠ Y_{t-}}` be the first
meeting/return time starting from `X_0 = Y_0 = x`. MathOverflow 385453 asks for a lower bound on
`min_{x ∈ V} 𝔼[T | X_0 = Y_0 = x]` as a function of `n` and `d`, hoping it is linear in `n`.

## What is stated

We model the exact expected meeting times via the continuous-time Markov generator `ℒ_G` on `V × V`
(`h(u, u) = 0`, `(ℒ_G h)(u, v) = -1` for `u ≠ v`) and the diagonal return time
`r_G(x) = 1/2 + (1 / deg(x)) ∑_{y ~ x} h(x, y)`:

1. **Existence, Uniqueness, Non-Negativity, Symmetry, and Discrete Maximum Principle** for `h`.
2. **Kac's Exact Diagonal Return-Time Identity**:
   `∑_x deg(x)^2 r_G(x) = (1 / 2) (∑_v deg(v))^2`, yielding the linear lower bound
   `(n - 1) / d` on the stationary diagonal average and on `max_x r_G(x)`, and exact value
   `r_{C_n}(x) = n / 2` for every vertex of the cycle graph `C_n` (`n ≥ 3`).
3. **Sharp Refutation of the Linear-in-`n` Conjecture for `min_x r_G(x)` (even at `d = 2`)**:
   On the path graph `P_n` (`n ≥ 2`, connected, max degree `≤ 2`), the endpoint return time
   satisfies `r_{P_n}(0) ≤ 1 / 2 + (8 / π) log n + 10`, refuting any linear lower bound `c * n`
   on `min_x r_G(x)`.
4. **Universal Lower Bound**: For every connected graph `G` with `n ≥ 2` vertices and every `x`,
   `1 ≤ r_G(x)`.
-/

namespace OMA.S_mo_385453

/-- Continuous-time Markov generator `ℒ_G` for two independent unit-rate simple random walks
on `G`, acting on functions `f : V × V → ℝ`. -/
noncomputable def walkGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V × V → ℝ) (p : V × V) : ℝ :=
  (1 / (G.degree p.1 : ℝ)) * (∑ w ∈ G.neighborFinset p.1, (f (w, p.2) - f p)) +
  (1 / (G.degree p.2 : ℝ)) * (∑ w ∈ G.neighborFinset p.2, (f (p.1, w) - f p))

/-- `h : V × V → ℝ` is the expected meeting time of two independent unit-rate continuous-time
simple random walks on `G`: `h(u, u) = 0` on the diagonal and `(ℒ_G h)(u, v) = -1` for `u ≠ v`. -/
def IsMeetingTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V × V → ℝ) : Prop :=
  (∀ u : V, h (u, u) = 0) ∧ (∀ u v : V, u ≠ v → walkGenerator G h (u, v) = -1)

/-- Expected return/meeting time `r_G(x) = 1/2 + (1 / deg(x)) ∑_{y ~ x} h(x, y)` starting from
`X_0 = Y_0 = x`, given the meeting-time function `h`. -/
noncomputable def returnTime {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : V × V → ℝ) (x : V) : ℝ :=
  1 / 2 + (1 / (G.degree x : ℝ)) * (∑ y ∈ G.neighborFinset x, h (x, y))

/-- Path graph `P_n` on `Fin n` (`i ~ j` iff `|i - j| = 1`). -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by omega⟩

instance instDecidableRelPathGraph (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun i j => inferInstanceAs (Decidable (i.val + 1 = j.val ∨ j.val + 1 = i.val))

/-- Cycle graph `C_n` on `Fin n` (`i ~ j` iff `i ≠ j` and `j ≡ i ± 1 (mod n)`). -/
def cycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelCycleGraph (n : ℕ) : DecidableRel (cycleGraph n).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val)))

/-- **MathOverflow #385453**: Complete characterization of expected meeting/return times of two
independent unit-rate continuous-time random walks on finite connected bounded-degree graphs:
maximum principle & well-posedness, Kac's exact diagonal identity & cycle evaluation, sharp
`O(log n)` upper bound on `P_n` refuting a linear-in-`n` lower bound on `min_x r_G(x)`, and
universal lower bound `r_G(x) ≥ 1`. -/
theorem main :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V →
      (∀ f : V × V → ℝ, (∀ u : V, f (u, u) ≤ 0) →
        (∀ u v : V, u ≠ v → 0 ≤ walkGenerator G f (u, v)) →
        ∀ u v : V, f (u, v) ≤ 0) ∧
      (∃! h : V × V → ℝ, IsMeetingTime G h) ∧
      (∀ h : V × V → ℝ, IsMeetingTime G h →
        (∀ u v : V, 0 ≤ h (u, v)) ∧
        (∀ u v : V, h (u, v) = h (v, u)) ∧
        (∀ x : V, 1 ≤ returnTime G h x) ∧
        (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x =
          (1 / 2 : ℝ) * (∑ v : V, (G.degree v : ℝ)) ^ 2) ∧
        (∀ d : ℕ, (∀ v : V, G.degree v ≤ d) →
          ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤
            (∑ x : V, (G.degree x : ℝ) ^ 2 * returnTime G h x) /
              (∑ x : V, (G.degree x : ℝ) ^ 2) ∧
          ∃ x : V, ((Fintype.card V : ℝ) - 1) / (d : ℝ) ≤ returnTime G h x))) ∧
    (∀ n : ℕ, 3 ≤ n →
      (cycleGraph n).Connected ∧
      (∀ x : Fin n, (cycleGraph n).degree x = 2) ∧
      ∀ h : Fin n × Fin n → ℝ, IsMeetingTime (cycleGraph n) h →
        ∀ x : Fin n, returnTime (cycleGraph n) h x = (n : ℝ) / 2) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (pathGraph n).Connected ∧
      (∀ x : Fin n, (pathGraph n).degree x ≤ 2) ∧
      ∀ h : Fin n × Fin n → ℝ, IsMeetingTime (pathGraph n) h →
        returnTime (pathGraph n) h ⟨0, by omega⟩ ≤ 1 / 2 + (8 / Real.pi) * Real.log (n : ℝ) + 10) ∧
    (∀ c : ℝ, 0 < c →
      ∃ (n : ℕ) (hn : 2 ≤ n) (h : Fin n × Fin n → ℝ),
        IsMeetingTime (pathGraph n) h ∧
        returnTime (pathGraph n) h ⟨0, by omega⟩ < c * (n : ℝ)) := by
  sorry

end OMA.S_mo_385453
