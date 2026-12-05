import Mathlib

/-!
# Weighted objectives after successive coordinate minimization

Question by Sean M. Cook: https://mathoverflow.net/questions/348458
Credit: @strickvl

For the question set t = 101/100. OrderedMin minimizes the current coordinate
on the face where the preceding coordinates already have their returned values.
The lower bound uses an explicit polytope and all six orders of its coordinates.
-/

namespace OMA.S_mo_348458

def OrderedMin {n : ℕ} (S : Set (Fin n → ℝ)) (σ : Equiv.Perm (Fin n))
    (x : Fin n → ℝ) : Prop :=
  x ∈ S ∧ ∀ (i : Fin n) (z : Fin n → ℝ), z ∈ S →
    (∀ j < i, z (σ j) = x (σ j)) → x (σ i) ≤ z (σ i)

namespace LexTriangle


abbrev Point := Fin 3 → ℝ
def A (t : ℝ) : Point := ![t,0,0]
def B (t : ℝ) : Point := ![0,t,0]
def D (u : ℝ) : Point := ![u,u,1-2*u]
noncomputable def P (t u : ℝ) : Set Point := convexHull ℝ {A t,B t,D u}

abbrev LexMin (S : Set Point) (σ : Equiv.Perm (Fin 3)) (x : Point) : Prop :=
  OrderedMin S σ x

end LexTriangle

namespace LexSharp

open LexTriangle

def weights (b K M : ℝ) : Point := ![M,K,b]

noncomputable def cost (w x : Point) : ℝ := ∑ i, w i*x i

end LexSharp

open LexTriangle LexSharp

theorem main :
    (∀ (n : ℕ) (S : Set (Fin (n+1) → ℝ)) (c : Fin (n+1) → ℝ) (b K t : ℝ),
      0 < b → b ≤ K → 1 ≤ t → (∀ z ∈ S, ∀ i, 0 ≤ z i) →
      (∀ i, b ≤ c i) →
      (∀ (π : Equiv.Perm (Fin (n+1))) x, OrderedMin S π x →
        ∀ z ∈ S, ∑ i, x i ≤ t * ∑ i, z i) →
      ∀ (σ : Equiv.Perm (Fin (n+1))), K ≤ c (σ 0) → (∀ i, i ≠ σ 0 → c i ≤ K) →
        ∀ x, OrderedMin S σ x → ∀ z ∈ S,
          b * (∑ i, c i*x i) ≤ (t*K) * ∑ i, c i*z i) ∧
    (∀ b K M t C : ℝ, 0 < b → b ≤ K → K ≤ M → 1 ≤ t → 0 ≤ C → C*b < t*K →
      ∃ u : ℝ, 0 < u ∧ u < 1/2 ∧
        (∀ x ∈ P t u, ∀ i, 0 ≤ x i) ∧
        D u ∈ P t u ∧ (∑ i, D u i) = 1 ∧ (∀ z ∈ P t u, 1 ≤ ∑ i, z i) ∧
        0 < cost (weights b K M) (D u) ∧
        (∀ σ, ∃! x, LexMin (P t u) σ x) ∧
        (∀ σ x, LexMin (P t u) σ x →
          (∑ i, x i) = t ∧ C * cost (weights b K M) (D u) < cost (weights b K M) x)) := by
  sorry

end OMA.S_mo_348458
