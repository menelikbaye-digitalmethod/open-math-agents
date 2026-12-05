import OMAStatements.S_mo_429329

/-!
# Reduction of MathOverflow 429329: well-definedness vs faithfulness of the mod-p LKB representation

The Lawrence-Krammer-Bigelow representation of the braid group `B_n` is given on the Artin
generators by explicit matrices `generatorMatrix p i` over the two-variable Laurent polynomial
ring `F_p[q^{\pm 1}, t^{\pm 1}]`. This reduction separates Bigelow's theorem that these matrices
define a group homomorphism `ρ : B_n → GL(n(n-1)/2, F_p[q^{\pm 1}, t^{\pm 1}])` for every `n > 0`
and every prime `p` (`H1`) from the open faithfulness problem (`H2`).

Credit: @IvanWest33
-/

namespace OMA.R_mo_429329_R1

open OMA.S_mo_429329

/-- For every `n > 0` and every prime `p`, the Lawrence-Krammer-Bigelow generator matrices are
invertible and satisfy the Artin braid relations, yielding a group homomorphism from `BraidGroup n`
into `(Matrices n p)ˣ`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime →
    ∃ ρ : BraidGroup n →* (Matrices n p)ˣ,
      ∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i

/-- Every group homomorphism `BraidGroup n →* (Matrices n p)ˣ` sending the Artin generators to
`generatorMatrix p i` is injective. -/
def H2 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

theorem main : H1 → H2 → type_of% @OMA.S_mo_429329.main := by
  intro h1 h2 n p hn hp
  obtain ⟨ρ, hρ⟩ := h1 n p hn hp
  exact ⟨ρ, hρ, h2 n p hn hp ρ hρ⟩

end OMA.R_mo_429329_R1
