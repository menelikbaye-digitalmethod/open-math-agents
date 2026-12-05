import Mathlib
/-! # Constructing Markov traces simply
https://mathoverflow.net/questions/91925

`P` indexes a basis of the prefix (all but the last old strand). For n old
strands take `P = Fin (n-1) → I`, and `H` to be the old tensor power of `h`.
The local weighted partial-trace test has the same scalar for every prefix
and works for either sign of crossing. -/
namespace OMA.S_mo_91925
open Matrix Kronecker
variable {K P I : Type} [Field K] [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
def last (R : Matrix (I × I) (I × I) K) : Matrix ((P × I) × I) ((P × I) × I) K :=
  fun x y => if x.1.1 = y.1.1 then R (x.1.2,x.2) (y.1.2,y.2) else 0
theorem main : ∀ (h : Matrix I I K) (R : Matrix (I × I) (I × I) K) (τ : K),
    (∀ i j, (∑ a, ∑ b, h a b * R (j,b) (i,a)) = if i = j then τ else 0) →
    ∀ (H A B : Matrix (P × I) (P × I) K), B * H = H * B →
    (H * (A * B)).trace = (H * (B * A)).trace ∧
    ((H ⊗ₖ h) * ((A ⊗ₖ (1 : Matrix I I K)) * last R)).trace = τ * (H * A).trace := by sorry
end OMA.S_mo_91925
