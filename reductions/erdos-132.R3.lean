import OMAStatements.S_erdos_132

/-!
# Erdős 132: a uniform core for `minRareCount n → ∞`

The target asks (i) that every set of at least five points has at least two rare distances and (ii) that the
least number of rare distances of an `n`-point set tends to infinity. `H2` keeps (i) and states (ii) uniformly:
for every `M`, eventually every `n`-point set has at least `M` rare distances. `H1` is the bridge: `n`-point sets
exist in the plane, so the infimum `minRareCount n` is at least `M`, and a natural sequence that eventually
exceeds every `M` tends to infinity over the reals.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_132_R3

open Filter Asymptotics

/-- Bridge: the uniform bound over all `n`-point sets gives `minRareCount n → ∞` in `ℝ`. -/
def H1 : Prop :=
  ((∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → 2 ≤ (OMA.S_erdos_132.rareDistances A).card) ∧
    ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → M ≤ (OMA.S_erdos_132.rareDistances A).card) →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → 2 ≤ (OMA.S_erdos_132.rareDistances A).card) ∧
    Filter.Tendsto (fun n : ℕ => (OMA.S_erdos_132.minRareCount n : ℝ)) Filter.atTop Filter.atTop

/-- Uniform core: (i), and for every `M`, eventually every `n`-point set has at least `M` rare distances. -/
def H2 : Prop :=
  (∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → 2 ≤ (OMA.S_erdos_132.rareDistances A).card) ∧
    ∀ M : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n → M ≤ (OMA.S_erdos_132.rareDistances A).card

theorem main : H1 → H2 → type_of% @OMA.S_erdos_132.main := fun h1 h2 => h1 h2

end OMA.R_erdos_132_R3
