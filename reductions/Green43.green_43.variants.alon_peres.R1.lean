import FormalConjectures.GreensOpenProblems.«43»

/-!
# Green's problem 43 (Alon–Peres form): an integer core for the gap threshold `p^0.49 < L`

The hypothesis `p^0.49 < L` uses a real power. `H2` is the integer core with the hypothesis
`p^49 < L^100` (natural powers only). `H1` is the bridge: raising `p^0.49 < L` to the 100th
power gives `p^49 < L^100`, since `(p^0.49)^100 = p^49`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green43_green_43_variants_alon_peres_R1

open Filter Topology

/-- Bridge: the statement with the integer threshold gives the statement with the real threshold. -/
def H1 : Prop :=
  (∀ᶠ p : ℕ in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = p / 2 →
      ∃ n : ZMod p, ∀ L : ℕ, p ^ 49 < L ^ 100 → ¬ Green43.HasGap (Green43.Dilate n A) L) →
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = p / 2 →
      ∃ n : ZMod p, ∀ L : ℕ, (p : ℝ) ^ (0.49 : ℝ) < (L : ℝ) →
        ¬ Green43.HasGap (Green43.Dilate n A) L

/-- Integer core: eventually every `A ⊆ ℤ/p` with `|A| = p/2` has a dilate with no gap of length
`L` whenever `p^49 < L^100`. -/
def H2 : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → ∀ A : Finset (ZMod p), A.card = p / 2 →
    ∃ n : ZMod p, ∀ L : ℕ, p ^ 49 < L ^ 100 → ¬ Green43.HasGap (Green43.Dilate n A) L

theorem main : H1 → H2 → type_of% @Green43.green_43.variants.alon_peres := fun h1 h2 => h1 h2

end OMA.R_Green43_green_43_variants_alon_peres_R1
