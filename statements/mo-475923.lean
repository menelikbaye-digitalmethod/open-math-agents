import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# One step forward, one step back

Nate River asks for optimal coordinated predictions and the minimum expected
time for one player to reach a positive target. Every turn reveals one
independent fair bit. Players choose their predictions jointly before the
revelation and start at zero. They know each other's scores. A joint strategy
can randomize and use the entire history of predictions and outcomes.

For any number of players, the theorem computes both sides of a certified
interval for the optimal expected time. Its width can be made arbitrarily
small by increasing the depth. A stationary rule minimizes the expected
continuation cost and attains the optimum. Two players can always answer oppositely and attain
the exact optimum K². For three players, giving a
leading player one answer and the other two the opposite answer is optimal.
The theorem gives its expected duration for every positive target.

Ziv's answer introduces the two-player product potential. The source
discussion also gives the exact time K when there are at least 2^K players.

https://mathoverflow.net/questions/475923/one-step-forward-one-step-back
-/
namespace OMA.S_mo_475923
namespace MO475923Bellman
open scoped ENNReal BigOperators
variable {S A : Type*} [Fintype A] [Nonempty A]

structure Model (S A : Type*) where
  terminal : S → Bool
  move : S → A → Bool → S

abbrev History (A : Type*) := List (A × Bool)

/-- The weights describe a joint distribution over all players’ answers. The most recent action and revealed bit come first in the history. -/
structure Strategy (S A : Type*) [Fintype A] where
  weight : History A → S → A → ℝ≥0∞
  normalized : ∀ h x, ∑ a, weight h x a = 1

noncomputable def fair (x y : ℝ≥0∞) := 1 + (2:ℝ≥0∞)⁻¹ * (x + y)

/-- Expected number of turns played up to the finite horizon. An arrival ends play immediately. -/
noncomputable def truncated (g : Model S A) (p : Strategy S A) : ℕ → History A → S → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, h, x => if g.terminal x then 0 else ∑ a, p.weight h x a *
      fair (truncated g p n ((a,true)::h) (g.move x a true))
        (truncated g p n ((a,false)::h) (g.move x a false))

/-- The expected hitting time is the increasing limit of the truncated expectations. Infinity is allowed for an arbitrary strategy. -/
noncomputable def expected (g : Model S A) (p : Strategy S A) (x : S) :=
  ⨆ n, truncated g p n [] x

noncomputable def stationary (f : S → A) : Strategy S A := by
  classical
  exact ⟨fun _ x a => if a = f x then 1 else 0, by simp⟩

abbrev Position (n : ℕ) := Fin n → ℤ

abbrev Answers (n : ℕ) := Fin n → Bool

def firstArrival (n K : ℕ) : Model (Position n) (Answers n) where
  terminal x := decide (∃ i, (K : ℤ) ≤ x i)
  move x u bit i := if u i = bit then x i + 1 else x i - 1

/-- Minimum expected first arrival time, allowing all randomized history-dependent strategies. -/
noncomputable def optimum {n : ℕ} (K : ℕ) (x : Position n) : ℝ≥0∞ :=
  ⨅ p : Strategy (Position n) (Answers n), expected (firstArrival n K) p x

/-- Expected time for one prediction vector followed by optimal play, used
to compare actions at a live state. -/
noncomputable def predictionCost {n : ℕ} (K : ℕ) (x : Position n) (u : Answers n) : ℝ≥0∞ :=
  fair (optimum K ((firstArrival n K).move x u true))
    (optimum K ((firstArrival n K).move x u false))

end MO475923Bellman

namespace MO475923Brackets
open MO475923Bellman
variable {S A : Type*} [Fintype A] [Nonempty A]

/-- Upper endpoint at depth zero, using two fixed players who answer oppositely. -/
def fallbackNat {n : ℕ} (K : ℕ) (i j : Fin n) (x : Position n) : ℕ :=
  if (firstArrival n K).terminal x then 0 else
  ((K:ℤ)-x i).toNat * ((K:ℤ)-x j).toNat

/-- The integer numerator at horizon d has denominator 2^d. -/
def numerator (g : Model S A) (B : S → ℕ) : ℕ → S → ℕ
  | 0,x => B x
  | d+1,x => if g.terminal x then 0 else Finset.univ.inf' Finset.univ_nonempty
      (fun a => 2^(d+1)+numerator g B d (g.move x a true)+numerator g B d (g.move x a false))

noncomputable def decode (d z : ℕ) : ℝ := (z:ℝ)/(2:ℝ)^d

end MO475923Brackets

open MO475923Bellman MO475923Brackets
open scoped ENNReal

theorem main :
    (∀ n K : ℕ, 2 ≤ n → 0 < K →
      ∃ f : Position n → Answers n,
        (∀ x, expected (firstArrival n K) (stationary f) x = optimum K x) ∧
        (∀ x u, predictionCost K x (f x) ≤ predictionCost K x u) ∧
        (K:ℝ≥0∞) ≤ optimum K (fun _ : Fin n => 0) ∧
        optimum K (fun _ : Fin n => 0) ≤ (K : ℝ≥0∞)^2 ∧
        ∀ (i j : Fin n), i ≠ j → ∀ (x : Position n) (ε : ℝ), 0 < ε → ∃ d : ℕ,
          let g := firstArrival n K
          let lo := decode d (numerator g (fun _ => 0) d x)
          let hi := decode d (numerator g (fallbackNat K i j) d x)
          lo ≤ (optimum K x).toReal ∧ (optimum K x).toReal ≤ hi ∧ hi-lo < ε) ∧
    (∀ K : ℕ,
      let f : Position 2 → Answers 2 := fun _ i => decide (i=0)
      expected (firstArrival 2 K) (stationary f) (fun _ => 0) = optimum K (fun _ : Fin 2 => 0) ∧
      optimum K (fun _ : Fin 2 => 0) = (K:ℝ≥0∞)^2) ∧
    (∀ K : ℕ, 0 < K → ∃ f : Position 3 → Answers 3,
      (∀ x, ∃ i : Fin 3, (∀ j, x j ≤ x i) ∧ ∀ j, j ≠ i → f x i ≠ f x j) ∧
      expected (firstArrival 3 K) (stationary f) (fun _ => 0) = optimum K (fun _ : Fin 3 => 0) ∧
      optimum K (fun _ : Fin 3 => 0) =
        if K=1 then 1 else ENNReal.ofReal ((9*(K:ℝ)^2+4)/15)) := by
  sorry

end OMA.S_mo_475923
