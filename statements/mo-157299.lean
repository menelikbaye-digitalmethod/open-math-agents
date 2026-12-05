import Mathlib
/-! # Existence and uniqueness of heteroclinic orbits
https://mathoverflow.net/questions/157299 -/
namespace OMA.S_mo_157299
open Set Filter Topology
/-- A complete, order-preserving real-line flow solving the autonomous equation. -/
structure Flow (F : ℝ → ℝ) where
  run : ℝ → ℝ → ℝ
  zero_time : ∀ x, run 0 x = x
  add_time : ∀ s t x, run (s+t) x = run s (run t x)
  ordered : ∀ t, StrictMono (run t)
  ode : ∀ t x, HasDerivAt (fun u => run u x) (F (run t x)) t
  space_cont : ∀ t, Continuous (run t)
def Basin {F} (p : Flow F) (b : ℝ) := {x | Tendsto (fun t => p.run t x) atTop (𝓝 b)}
def Connect {F} (p : Flow F) (a b x : ℝ) := Tendsto (fun t => p.run t x) atBot (𝓝 a) ∧ x ∈ Basin p b
/-- Sufficient conditions: consecutive equilibria of a scalar flow, positive drift
between them, with a stable attracting right endpoint. -/
theorem main : ∀ (F : ℝ → ℝ) (p : Flow F) (a b : ℝ), a < b →
    (∀ t, p.run t a = a) → (∀ t, p.run t b = b) →
    (∀ x ∈ Ioo a b, 0 < F x) → Basin p b ∈ 𝓝 b →
    (∀ U ∈ 𝓝 b, ∃ V ∈ 𝓝 b, ∀ t : ℝ, 0 ≤ t → p.run t '' V ⊆ U) →
    a ∈ frontier (Basin p b) ∧ ∃ x, Connect p a b x ∧ ∀ y, Connect p a b y → ∃ t, p.run t x = y := by sorry
end OMA.S_mo_157299
