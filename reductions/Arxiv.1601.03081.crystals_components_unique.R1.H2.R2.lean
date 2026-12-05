import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1

/-!
# Square classes of shifted products in the crystal uniqueness problem

For a crystal with sorted components a,b, the parameter w satisfies
(a+b)² = w (a+1)(b+1). Thus w and the shifted product have the same
squarefree part. The first step recovers the entire pair from that part
and n. The second asks for a square-product obstruction for two
factorizations having a common divisor of their smaller components.
-/
-- Credit: @Cameron-Lyons
namespace OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2
open Arxiv.«1601.03081»

def H1 : Prop :=
  ∀ n a b c e : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →
    a ≤ b → c ≤ e → (∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2) →
    a = c ∧ b = e

def H2 : Prop :=
  ∀ n a b c e : ℕ, IsCrystalWithComponents n a b → IsCrystalWithComponents n c e →
    a ≤ b → c ≤ e → ¬ a.Coprime c →
    ∃ t : ℕ, ((a+1)*(b+1))*((c+1)*(e+1)) = t^2

theorem main : H1 → H2 → OMA.R_Arxiv_1601_03081_crystals_components_unique_R1.H2 := by
  intro recover square n a b c e hab hce hs ht hcop
  obtain ⟨rfl,rfl⟩ := recover n a b c e hab hce hs ht (square n a b c e hab hce hs ht hcop)
  rfl

end OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R2
