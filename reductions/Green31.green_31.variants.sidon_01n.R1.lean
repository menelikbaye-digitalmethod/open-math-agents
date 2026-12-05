import FormalConjectures.GreensOpenProblems.«31»

/-!
# Green's problem 31 (binary Sidon sets): an integer core for `|S_n| ≥ (2^n)^0.51`

The target bound `(2^n)^0.51 ≤ |S_n|` uses a real power. `H2` is the integer core: binary Sidon
sets `S_n` with eventually `2^(51 n) ≤ |S_n|^100` (natural powers only). `H1` is the bridge:
`((2^n)^0.51)^100 = 2^(51 n)`, and 100th roots are monotone.
-/

-- Credit: @dogaozden

namespace OMA.R_Green31_green_31_variants_sidon_01n_R1

open Filter

/-- Bridge: the integer 100th-power bound gives the real `(2^n)^0.51` bound. -/
def H1 : Prop :=
  (∃ S : (n : ℕ) → Finset (𝔽₂ n),
      (∀ n, Green31.IsBinarySidon (S n : Set (𝔽₂ n))) ∧
      ∀ᶠ n in atTop, 2 ^ (51 * n) ≤ (S n).card ^ 100) →
    ∃ S : (n : ℕ) → Finset (𝔽₂ n),
      (∀ n, Green31.IsBinarySidon (S n : Set (𝔽₂ n))) ∧
      ∀ᶠ n in atTop, ((2 : ℝ) ^ n) ^ (0.51 : ℝ) ≤ (S n).card

/-- Integer core: binary Sidon sets with eventually `2^(51 n) ≤ |S_n|^100`. -/
def H2 : Prop :=
  ∃ S : (n : ℕ) → Finset (𝔽₂ n),
    (∀ n, Green31.IsBinarySidon (S n : Set (𝔽₂ n))) ∧
    ∀ᶠ n in atTop, 2 ^ (51 * n) ≤ (S n).card ^ 100

theorem main : H1 → H2 → type_of% @Green31.green_31.variants.sidon_01n := fun h1 h2 => h1 h2

end OMA.R_Green31_green_31_variants_sidon_01n_R1
