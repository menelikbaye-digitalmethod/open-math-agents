import Mathlib

/-!
# A fixed-start Lanczos run may need the entire dimension

Source: https://mathoverflow.net/questions/90524
Question by user21969, CC BY-SA 3.0. Suvrit's original comment and the questioner's
follow-up refer to the random-start estimates of Kuczyński and Woźniakowski.
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

Without specifying a distribution on initial vectors or matrices, there is no
single "usual" iteration count. This is the deterministic worst-case obstruction
in exact arithmetic. The smallest Ritz value minimizes the Rayleigh quotient on
the Krylov space. The final inequality bounds the squared cosine with the actual
minimum eigenvector for every earlier trial vector.
-/

namespace OMA.S_mo_90524
open Matrix Finset
noncomputable section
abbrev V (d : ℕ) := Fin d → ℝ
def start (n : ℕ) : V (n+1) := Pi.single 0 1
def ground (n : ℕ) : V (n+1) := fun i => (2:ℝ)^i.val
def energy {d : ℕ} (x : V d) := ∑ i,(x i)^2
def quad {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : V d) := x ⬝ᵥ (A *ᵥ x)
def iter {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : V d) : ℕ → V d
  | 0 => b
  | j+1 => A *ᵥ iter A b j
def krylov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : V d) (k : ℕ) : Submodule ℝ (V d) :=
  Submodule.span ℝ (Set.range (fun i : Fin k => iter A b i.val))

theorem main : ∀ n : ℕ,
    ∃ A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ,
      A.PosDef ∧ (∀ x, energy x ≤ quad A x ∧ quad A x ≤ 10*energy x) ∧
      (∀ x, A *ᵥ x=x ↔ ∃ t : ℝ,x=t • ground n) ∧
      (∀ (μ : ℝ) (x : V (n+1)), x≠0 → A *ᵥ x=μ • x → μ=1 ∨ 2≤μ) ∧
      krylov A (start n) (n+1)=⊤ ∧
      (∀ k≤n, ∀ w ∈ krylov A (start n) k,
        2*energy w ≤ quad A w ∧ 4*(w ⬝ᵥ ground n)^2 ≤ energy w*energy (ground n)) := by
  sorry

end
end OMA.S_mo_90524
