import FormalConjectures.OEIS.«117027»

/-!
# Convergence and localisation of the A117027 sign ratio

The conjecture asks for two different things about the ratio P(N)/Neg(N) of positive to negative
determinants of consecutive-prime 2x2 blocks: that it converges at all (a prime-race statement), and
that its eventual values sit strictly inside (0.8, 0.9) (a quantitative bias statement).

H1 is pure convergence: the ratio has a limit, with no information about where.
H2 is pure localisation: from some point on the ratio stays in a closed window [α, β] strictly inside
(0.8, 0.9), with no claim that it settles. Neither implies the other (H1 allows any limit, H2 allows
oscillation inside the window); together they give the conjecture, since a limit of terms that are
eventually in [α, β] lies in [α, β].

MACHINE-GAP: python -m oracle.sequitur attack --help -> takes only --imports none|mathlib, so it cannot import a formal-conjectures module, open namespace OMA.R_<id>_R<n>, or emit `def Hk : Prop` + `theorem main : H1 → H2 → type_of% @decl` in the lefttosolve reduction format.
-/
namespace OMA.R_OeisA117027_conjecture_R1

open Filter OeisA117027

def H1 : Prop :=
  ∃ L : ℝ, Tendsto ratioSeq atTop (nhds L)

def H2 : Prop :=
  ∃ α β : ℝ, 0.8 < α ∧ β < 0.9 ∧ ∀ᶠ N in atTop, α ≤ ratioSeq N ∧ ratioSeq N ≤ β

theorem main : H1 → H2 → type_of% @OeisA117027.conjecture := by
  rintro ⟨L, hL⟩ ⟨α, β, hα, hβ, hev⟩
  refine ⟨L, hL, ?_, ?_⟩
  · have : α ≤ L := ge_of_tendsto hL (hev.mono fun _ h => h.1)
    linarith
  · have : L ≤ β := le_of_tendsto hL (hev.mono fun _ h => h.2)
    linarith

end OMA.R_OeisA117027_conjecture_R1
