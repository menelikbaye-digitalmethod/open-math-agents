import Mathlib

/-!
Source: https://mathoverflow.net/questions/371123
Credit: @joaonevess

The question asks whether finitely many forward or inverse queries
suffice to find a point with g(x+s) − g(x) < t. The post recalls the
affirmative result under the existence promise, then asks “what will
happen without the assumption that ‘such $x$ exists’.”

The interval includes its endpoints. Increasing means strictly
increasing, as in the answers and the use of an inverse. For a point
outside the image, an inverse query reports that there is no preimage.
A strategy can choose its next query or stop based on the entire
transcript. The number of queries can depend on the input. On stopping
it must return an actual witness in [0,1−s], or report absence when no
witness exists.

The answer treating adaptive queries gives the finite-transcript
adversary argument. Here s = t = 1/2 and the initial input is the identity
function. A continuous, strictly increasing tent perturbation of the
identity avoids every point in the finite transcript while creating
a witness. At a fixed point both forward and inverse replies are
unchanged, so the strategy returns the same answer on both inputs.
-/

namespace OMA.S_mo_371123

open Set

abbrev I := Set.Icc (0 : ℝ) 1

structure Input where
  eval : I → I
  continuous_eval : Continuous eval
  increasing : StrictMono eval

inductive Query where
  | forward (x : I)
  | inverse (y : I)

abbrev Transcript := List (Query × Option I)
abbrev Strategy := Transcript → Sum Query (Option I)

noncomputable def response (g : Input) : Query → Option I
  | .forward x => some (g.eval x)
  | .inverse y => by
      classical
      exact if h : ∃ x, g.eval x = y then some (Classical.choose h) else none

noncomputable def run (A : Strategy) (g : Input) : ℕ → Transcript → Option (Option I)
  | 0, tr => match A tr with
    | .inl _ => none
    | .inr out => some out
  | n + 1, tr => match A tr with
    | .inl q => run A g n ((q, response g q) :: tr)
    | .inr out => some out

def IsWitness (g : Input) (s t : ℝ) (x : I) : Prop :=
  ∃ hx : (x : ℝ) + s ∈ I, (g.eval ⟨(x : ℝ) + s, hx⟩ : ℝ) - (g.eval x : ℝ) < t

def Correct (g : Input) (s t : ℝ) : Option I → Prop
  | some x => IsWitness g s t x
  | none => ∀ x, ¬ IsWitness g s t x

theorem main : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    ∃ A : Strategy, ∀ g : Input, ∃ n out, run A g n [] = some out ∧ Correct g s t out := by
  sorry

end OMA.S_mo_371123
