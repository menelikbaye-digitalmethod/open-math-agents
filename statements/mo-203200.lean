import Mathlib
/-! # Is there an action functional for the s-dependent Floer equation?
Source: https://mathoverflow.net/questions/203200

Counterexample in flat coordinates on R²/Z², with H=0, standard J,
and G=sin(2πx)/(2π), using the convention X_G=(0,cos(2πx)).
Loops below are smooth periodic lifts; this already includes all constant
loops. A torus action must be invariant under integer changes of lift.
The displayed first variation is precisely the L² metric pairing with
X_G+J∂t u. It is required along all smooth families of lifted loops.
Nonexistence on this subspace rules out a global action, even an
s-dependent one (apply the obstruction at any fixed s).
-/
namespace OMA.S_mo_203200
abbrev Loop := ℝ → ℝ × ℝ
def IsLoop (u : Loop) : Prop := ContDiff ℝ ⊤ u ∧ Function.Periodic u 1
noncomputable def Field (u : Loop) (t : ℝ) : ℝ × ℝ :=
  (-(deriv (fun z => (u z).2) t),
   deriv (fun z => (u z).1) t + Real.cos (2 * Real.pi * (u t).1))
def Action (A : Loop → ℝ) : Prop :=
  (∀ (u : Loop), IsLoop u → ∀ (m n : ℤ),
    A (fun t => ((u t).1 + m, (u t).2 + n)) = A u) ∧
  (∀ (v : ℝ → Loop), ContDiff ℝ ⊤ (fun p : ℝ × ℝ => v p.1 p.2) →
    (∀ r, IsLoop (v r)) → ∀ r,
    HasDerivAt (fun q => A (v q))
      (∫ t in (0 : ℝ)..1,
        (Field (v r) t).1 * deriv (fun q => (v q t).1) r +
        (Field (v r) t).2 * deriv (fun q => (v q t).2) r) r)
theorem main : ¬ ∃ A : Loop → ℝ, Action A := by sorry
end OMA.S_mo_203200
