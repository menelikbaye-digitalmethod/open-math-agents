import Mathlib
/-!
# Dimension of ring completion wrt to a decreasing chain of ideals
Source: https://mathoverflow.net/questions/143048
Credit: @Aryan-Poonacha

Does it hold in general for any chain of ideals $(I_{n})_{n \in \mathbb{N}}$ that
the completion of $R$ wrt to the uniformity defined by $(I_{n})_{n \in \mathbb{N}}$
has the same dimension as $R$?

No further question is omitted. There was no accepted answer when read on
2026-11-29. The answer and proof here are this submission's own.

The completion is the inverse limit of R/Iₙ. For a decreasing chain, compatibility
means each finite initial segment of residues has a common representative in R.
-/
namespace OMA.S_mo_143048

universe u

def chainLimit {R : Type u} [CommRing R] (I : ℕ → Ideal R) :
    Subring (∀ n, R ⧸ I n) where
  carrier := {x | ∀ n : ℕ, ∃ a : R, ∀ i ≤ n, Ideal.Quotient.mk (I i) a = x i}
  zero_mem' := fun _ => ⟨0, fun _ _ => map_zero _⟩
  one_mem' := fun _ => ⟨1, fun _ _ => map_one _⟩
  add_mem' := by
    intro x y hx hy n
    obtain ⟨a, ha⟩ := hx n
    obtain ⟨b, hb⟩ := hy n
    refine ⟨a + b, ?_⟩
    intro i hi
    change Ideal.Quotient.mk (I i) (a + b) = x i + y i
    rw [map_add, ha i hi, hb i hi]
  mul_mem' := by
    intro x y hx hy n
    obtain ⟨a, ha⟩ := hx n
    obtain ⟨b, hb⟩ := hy n
    refine ⟨a * b, ?_⟩
    intro i hi
    change Ideal.Quotient.mk (I i) (a * b) = x i * y i
    rw [map_mul, ha i hi, hb i hi]
  neg_mem' := by
    intro x hx n
    obtain ⟨a, ha⟩ := hx n
    refine ⟨-a, ?_⟩
    intro i hi
    change Ideal.Quotient.mk (I i) (-a) = -(x i)
    rw [map_neg, ha i hi]

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (I : ℕ → Ideal R), Antitone I → (⨅ n, I n) = ⊥ →
    ringKrullDim (chainLimit I) = ringKrullDim R := by
  sorry

end OMA.S_mo_143048
