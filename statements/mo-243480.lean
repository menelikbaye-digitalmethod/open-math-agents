import Mathlib

/-!
# Distribution of the first hitting time of an autoregression

Minkov, MathOverflow 243480, https://mathoverflow.net/questions/243480 .
The walk starts at 0 and has independent fair signs. A Boolean list stores the
latest sign first; its endpoint is the signed geometric sum in Horner form.
The mass function at all positive times determines the law (including the
possible residual atom at infinity). For literal hitting of either boundary,
only two marginal endpoint probabilities are needed, with no first-passage
constraint in either one. For reaching or crossing a boundary the cumulative
probability is already a single marginal tail probability.
-/
namespace OMA.S_mo_243480

noncomputable def endpt (η : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: bs => (1 + η) * endpt η bs + (if b then η else -η)

/-- Some suffix (past time, including the present) satisfies the predicate. -/
def hasHit (q : ℝ → Prop) (η : ℝ) : List Bool → Prop
  | [] => q 0
  | b :: bs => q (endpt η (b :: bs)) ∨ hasHit q η bs

/-- Product expectation of an observable on n independent fair signs. -/
noncomputable def avg : ℕ → (List Bool → ℝ) → ℝ
  | 0, F => F []
  | n+1, F => avg n (fun bs => (F (true :: bs) + F (false :: bs)) / 2)

noncomputable def indicator (P : Prop) : ℝ := by classical exact if P then 1 else 0

/-- One-time marginal boundary mass, not a stopped path probability. -/
noncomputable def boundary (η : ℝ) (n : ℕ) : ℝ :=
  avg n (fun bs => indicator (|endpt η bs| = 1))

theorem main : ∀ (η : ℝ), 0 < η → ∀ n : ℕ,
    (avg (n+1) (fun bs => indicator (|endpt η bs| = 1 ∧
      ¬ hasHit (fun x => |x| = 1) η bs.tail)) = boundary η (n+1) - boundary η n / 2) ∧
    (avg n (fun bs => indicator (hasHit (fun x => 1 ≤ |x|) η bs)) =
      avg n (fun bs => indicator (1 ≤ |endpt η bs|))) := by
  sorry

end OMA.S_mo_243480
