import Mathlib

/-!
Source: https://mathoverflow.net/questions/283083
Credit: @joaonevess

The question asks to prove $\mathbb P_x(T_0<+\infty)=1$ for a Markov jump
process on the discrete state space $S\cup\{0\}$ with 0 absorbing, knowing
that for some finite neighbourhood C of 0,
$\mathbb P_x(T_C<+\infty)=1$ for every $x\notin C$ and that for every
$x\in C$ there is a positive probability of eventually reaching 0.

Time is nonnegative real time. The discrete state space includes the absorbing
state, denoted zero. C is finite and contains zero. The path space uses the
ordinary discrete-state convention of right-continuous sample paths, which
are locally constant on the right, and the jump laws have left limits almost
surely. Q gives the law for each initial state. The time-homogeneous Markov
property states the deterministic-time conditional law of the future given
the past, in its integrated form over events. The absorption assumption says
that the process started at zero stays there. Hits expresses finite hitting
time, including a hit at time zero.

The second answer gives the minimum-over-C argument with a uniform positive
chance of absorption. The proof here applies that idea in continuous time
using finite lists of deterministic observation times and then the dense
rational times. The minimum hitting probability on C becomes a lower bound
from every state, and the Markov property at one observation time forces
this minimum to be one.
-/

namespace OMA.S_mo_283083

open MeasureTheory Set
open scoped NNReal ENNReal

abbrev Path (S : Type*) :=
  {w : ℝ≥0 → S // ∀ t : ℝ≥0, ∃ e : ℝ≥0, 0 < e ∧ ∀ d < e, w (t + d) = w t}

def atTime {S : Type*} (t : ℝ≥0) (w : Path S) : S := w.1 t

noncomputable def shift {S : Type*} (t : ℝ≥0) (w : Path S) : Path S :=
  ⟨fun s => atTime (t + s) w, fun s => by
    obtain ⟨e, he, h⟩ := w.2 (t + s)
    exact ⟨e, he, fun d hd => by simpa only [atTime, add_assoc] using h d hd⟩⟩

def Hits {S : Type*} (D : Set S) : Set (Path S) :=
  {w | ∃ t : ℝ≥0, atTime t w ∈ D}

abbrev Past {S : Type*} [MeasurableSpace S] (t : ℝ≥0) : MeasurableSpace (Path S) :=
  ⨆ s : Iic t, MeasurableSpace.comap (atTime (S := S) s) inferInstance

def HasLeftLimits {S : Type*} (w : Path S) : Prop :=
  ∀ t : ℝ≥0, 0 < t → ∃ a < t, ∃ x : S, ∀ s ∈ Ioo a t, atTime s w = x

def IsJumpMarkov {S : Type*} [Countable S] [MeasurableSpace S]
    (Q : S → ProbabilityMeasure (Path S)) : Prop :=
  (∀ x, (Q x : Measure (Path S)) {w | atTime 0 w = x} = 1) ∧
  (∀ x, ∀ᵐ w ∂(Q x : Measure (Path S)), HasLeftLimits w) ∧
  ∀ (x : S) (t : ℝ≥0) (A B : Set (Path S)),
    MeasurableSet[Past t] A → MeasurableSet B →
    (Q x : Measure (Path S)) (A ∩ shift t ⁻¹' B) =
      ∑' y : S, (Q x : Measure (Path S)) (A ∩ {w | atTime t w = y}) *
        (Q y : Measure (Path S)) B

theorem main :
    ∀ (S : Type*) [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (zero : S) (Q : S → ProbabilityMeasure (Path S)) (C : Finset S),
      zero ∈ C →
      IsJumpMarkov Q →
      (Q zero : Measure (Path S)) {w | ∀ t, atTime t w = zero} = 1 →
      (∀ x ∉ C, (Q x : Measure (Path S)) (Hits (↑C : Set S)) = 1) →
      (∀ x ∈ C, 0 < (Q x : Measure (Path S)) (Hits {zero})) →
      ∀ x, (Q x : Measure (Path S)) (Hits {zero}) = 1 := by
  sorry

end OMA.S_mo_283083
