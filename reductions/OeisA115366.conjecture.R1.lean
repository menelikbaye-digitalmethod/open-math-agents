import FormalConjectures.OEIS.«115366»

/-!
# Frontier-reducer split of OeisA115366.conjecture (template a)

H1 is pure convergence (any limit); H2 is pure localisation (eventually inside a window within the target bounds, oscillation allowed). Neither implies the other.
-/
namespace OMA.R_OeisA115366_conjecture_R1

open Filter Asymptotics OeisA115366


def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) atTop (nhds L)

def H2 : Prop :=
  ∃ α β : ℝ, 1.77 ≤ α ∧ β ≤ 1.78 ∧ ∀ᶠ N in atTop, α ≤ (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) N ∧ (fun n : ℕ => (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)) N ≤ β

theorem main : H1 → H2 → type_of% @OeisA115366.conjecture := by
  rintro ⟨L, hL⟩ ⟨α, β, hα, hβ, hev⟩
  refine ⟨L, hL, ?_, ?_⟩
  · have : α ≤ L := ge_of_tendsto hL (hev.mono fun _ h => h.1)
    linarith
  · have : L ≤ β := le_of_tendsto hL (hev.mono fun _ h => h.2)
    linarith

end OMA.R_OeisA115366_conjecture_R1
