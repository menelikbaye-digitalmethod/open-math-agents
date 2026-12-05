import Mathlib
/-! # Metrics ordered initially need not stay ordered under Ricci flow
https://mathoverflow.net/questions/283223

We exhibit the failure on the real affine group (positive slope), a boundaryless
Lie group. Use its global left-invariant basis X,Y with [X,Y]=X. All positive
left-invariant metrics are complete. For a diagonal metric diag(a,b),
`conn` is the Levi-Civita connection on invariant fields, as certified by the
Koszul formula in the statement. `ric` traces R(w,u)v in this frame.
-/
namespace OMA.S_mo_283223
noncomputable section
abbrev V := ℝ × ℝ
def bracket (u v : V) : V := (u.1*v.2-v.1*u.2,0)
def conn (a b : ℝ) (u v : V) : V := (u.1*v.2,-(a/b)*u.1*v.1)
def curv (a b : ℝ) (w u v : V) : V := conn a b w (conn a b u v) - conn a b u (conn a b w v) - conn a b (bracket w u) v
def ric (a b : ℝ) (u v : V) : ℝ := (curv a b (1,0) u v).1 + (curv a b (0,1) u v).2
def metric (p : V) (u v : V) : ℝ := p.1*u.1*v.1+p.2*u.2*v.2
def Flow (p : ℝ → V) : Prop := ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < (p t).1 ∧ 0 < (p t).2 ∧ ∀ u v, HasDerivAt (fun s => metric (p s) u v) (-2*ric (p t).1 (p t).2 u v) t
def Ordered (p q : V) : Prop := ∀ u, metric p u u ≤ metric q u u
/-- Two complete homogeneous Ricci flows initially ordered but not ordered at time one. -/
theorem main : (∀ (a b : ℝ), 0 < a → 0 < b → ∀ u v w,
      2 * metric (a,b) (conn a b u v) w = metric (a,b) (bracket u v) w -
        metric (a,b) (bracket v w) u + metric (a,b) (bracket w u) v) ∧
    ∃ p q, Flow p ∧ Flow q ∧ Ordered (p 0) (q 0) ∧ ¬ Ordered (p 1) (q 1) := by sorry
end
end OMA.S_mo_283223
