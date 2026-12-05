import Mathlib

/-!
Lodato, Shekatkar and Wong, Conjecture 5.1, equations (5.16), (5.19)
and (5.20). A placement is a uniform injection from prisoners to boxes.
A schedule gives the zero-based inspection time of every box. Its locality
clause says that identical observations before time a prescribe the same
next box. A player may finish the schedule after finding their key without
affecting any winner counts. Randomized protocols mix deterministic plans
independently of the placement, and the error is convex in the resulting
probabilities, so a uniform bound on deterministic plans suffices.
In (5.19) the error is at most 2/(n+1) for every strategy by (5.18), even
the excluded cycle strategy. For n<N that unmodified strategy stops at an
empty box and is not properly bounded. We use the uniform epsilon-delta
form since the strategy itself may vary with the population sizes.

Source: https://arxiv.org/abs/2012.13484
Credit: @marcusbuffett
-/
namespace OMA.S_arxiv_2012_13484
noncomputable section
open Classical


structure Plan (n : ℕ) (B : Type) [Fintype B] where
  time : Fin n → (Fin n ↪ B) → B → ℕ
  bounded : ∀ i f b, time i f b < Fintype.card B
  separate : ∀ i f, Function.Injective (time i f)
  localChoice : ∀ i f g a, (∀ j, time i f (f j) < a ∨ time i f (g j) < a → f j = g j) →
    ∀ b, time i f b = a ↔ time i g b = a

def winners {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) (f : Fin n ↪ B) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => p.time i f (f i) < a)).card

def mass {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) (a w : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : Fin n ↪ B => winners p f a = w)).card : ℝ) /
    (Fintype.card (Fin n ↪ B) : ℝ)

def randomMass (N n a w : ℕ) : ℝ :=
  (n.choose w : ℝ) * ((a:ℝ)/N)^w * (1-(a:ℝ)/N)^(n-w)

def error {n : ℕ} {B : Type} [Fintype B] (p : Plan n B) : ℝ :=
  (∑ a ∈ Finset.Icc 1 (Fintype.card B), ∑ w ∈ Finset.range (n+1),
    |mass p a w - randomMass (Fintype.card B) n a w|) /
      ((n+1:ℕ) * (Fintype.card B : ℝ))

theorem main : (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ n ≥ M, ∀ p : Plan n (Fin n), error p < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (B : Type) [Fintype B], 0 < n → n < Fintype.card B →
        (n:ℝ) / Fintype.card B < δ → ∀ p : Plan n B, error p < ε) := by sorry

end
end OMA.S_arxiv_2012_13484
