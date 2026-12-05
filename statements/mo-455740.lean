import Mathlib
/-! # A specific question in G₂ geometry
https://mathoverflow.net/questions/455740

Coordinate specialization for a counterexample on the smooth seven-torus
(angles of period 2π, not assuming the induced metric flat).
Write u=dx¹², v=dx³⁴, w=dx⁵⁶ and t=x⁰. Use the positive form
Φ=dt∧ω + Re[(dx¹+i dx²)∧(dx³+i dx⁴)∧(dx⁵+i dx⁶)], ω=A u+B v+C w.
Positive A,B,C with ABC=1 give the standard G₂ expression in the coframe
obtained by scaling the three pairs by √A,√B,√C. The real-part term is
unchanged, and d(dt∧ω)=0 since the weights depend only on t. Thus dΦ=0.
Test with the closed form θ=p u+q v+r w.
Among the seven mutually orthogonal contractions of Φ by unit frame vectors,
only ι₀Φ=ω can pair nontrivially with θ; its squared norm is 3. The projected
form is s ω. The spatial part of *Φ is ω²/2; its dt part drops out against
d(s ω). The assertion below is the necessary coordinate instance of the
proposed vanishing, testing the full top-degree coefficient.
-/
namespace OMA.S_mo_455740
def Weight (A : ℝ → ℝ) : Prop := ContDiff ℝ ⊤ A ∧ Function.Periodic A (2*Real.pi) ∧ ∀ t, 0 < A t

noncomputable def scalar (A B C : ℝ → ℝ) (p q r t : ℝ) := (p/A t + q/B t + r/C t)/3

theorem main : ∀ A B C : ℝ → ℝ, Weight A → Weight B → Weight C → (∀ t, A t * B t * C t = 1) → ∀ p q r t : ℝ,
  let s := scalar A B C p q r
  deriv (fun x => s x * A x) t * B t * C t + deriv (fun x => s x * B x) t * A t * C t + deriv (fun x => s x * C x) t * A t * B t = 0 := by sorry
end OMA.S_mo_455740
