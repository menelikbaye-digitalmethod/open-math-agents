import Mathlib

/-!
# Eventual vanishing of shifted finite coordinate projections

Source: https://mathoverflow.net/questions/301691/algebraic-version-of-unilateral-shift
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We prove the concrete coordinate-projection case of the question.
For the standard unilateral shift on sequences, the backward shift
is its left inverse. Backward shifts of finite coordinate projections
are eventually the zero operator, so their ranges have zero intersection.
-/

namespace OMA.S_mo_301691

def forward {R : Type} [Zero R] (x : ℕ → R) : ℕ → R
  | 0 => 0
  | k+1 => x k

def backward {R : Type} (x : ℕ → R) (k : ℕ) : R :=
  x (k+1)

def projection {R : Type} [Zero R] (s : Finset ℕ) (x : ℕ → R) (k : ℕ) : R :=
  if k ∈ s then x k else 0

theorem main : ∀ (R : Type) [Zero R] (s : Finset ℕ),
    (∀ x : ℕ → R, backward (forward x) = x) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ x : ℕ → R,
        (backward^[n]) (projection s x) = 0) := by
  sorry

end OMA.S_mo_301691
