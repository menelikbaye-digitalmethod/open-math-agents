import Mathlib

/-! # Friedrichs Inequality
Source: https://mathoverflow.net/questions/407582

The cutoff argument relative to the standard Sobolev differentiation,
multiplication and interior elliptic estimates used in the question.
`N i t` denotes the Sobolev norm of order `t` on patch `i`. `D` consists of
coordinate derivatives, `M` is multiplication by a smooth coefficient,
and `P` is a finite sum of coefficients times words of length at most `m`
in the derivatives. `χ i` is a cutoff equal to one on patch `i+1`, and
`inside` is the corresponding restriction bound. The source term is
included explicitly and vanishes when `Pu = 0`.
-/
namespace OMA.S_mo_407582
variable {A V : Type*} [CommRing A] [AddCommGroup V]
def word (D : ℕ → V →+ V) : List ℕ → V → V
  | [], u => u
  | d :: w, u => D d (word D w u)
def operator (D : ℕ → V →+ V) (M : A → V →+ V)
    (terms : List (A × List ℕ)) (u : V) : V :=
  (terms.map fun (a,w) => M a (word D w u)).sum

theorem main : ∀ {A V : Type*} [CommRing A] [AddCommGroup V],
    ∀ (D : ℕ → V →+ V) (δ : ℕ → A → A) (M : A → V →+ V)
    (G : Set A) (terms : List (A × List ℕ)) (m : ℕ) (_ : 1 ≤ m)
    (N : ℕ → ℤ → V → ℝ) (χ : ℕ → A) (s₀ : ℤ) (k : ℕ),
    (∀ d a, a ∈ G → δ d a ∈ G) →
    (∀ p ∈ terms, p.1 ∈ G ∧ p.2.length ≤ m) →
    (∀ i < k, χ i ∈ G) →
    (∀ d a u, D d (M a u) = M a (D d u) + M (δ d a) u) →
    (∀ a b u, M (a*b) u = M a (M b u)) →
    (∀ i t u, 0 ≤ N i t u) → (∀ i t, N i t 0 = 0) →
    (∀ i t u v, N i t (u+v) ≤ N i t u + N i t v) →
    (∀ i (r t : ℤ), r ≤ t → ∃ C : ℝ, 0 ≤ C ∧ ∀ u, N i r u ≤ C * N i t u) →
    (∀ i t d, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, N i t (D d u) ≤ C * N i (t+1) u) →
    (∀ i t a, a ∈ G → ∃ C : ℝ, 0 ≤ C ∧ ∀ u, N i t (M a u) ≤ C * N i t u) →
    (∀ i < k, ∀ t u, N (i+1) t u ≤ N i t (M (χ i) u)) →
    (∀ i < k, ∀ t : ℤ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u,
      N i t (M (χ i) u) ≤ C * (N i (t-m) (M (χ i) u) +
        N i (t-m) (operator D M terms (M (χ i) u)))) →
    (∀ i < k, ∀ s : ℤ, ∀ C : ℝ, 0 ≤ C → ∃ C' : ℝ, 0 ≤ C' ∧ ∀ u,
      C * (N i (s-m) (M (χ i) u) + N i (s-m) (operator D M terms (M (χ i) u))) ≤
        C' * (N i (s-1) u + N i (s-m) (operator D M terms u))) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ u, operator D M terms u = 0 →
      N k (s₀ + k) u ≤ C * N 0 s₀ u) := by sorry
end OMA.S_mo_407582
