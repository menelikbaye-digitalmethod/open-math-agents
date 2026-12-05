import FormalConjectures.Paper.PartitionParity

/-!
# Parkin–Shanks: integer cores for even and odd partition-number densities `1/2`

The target asks that `{n : p(n) even}` and `{n : p(n) odd}` both have natural density `1/2`. `H2` is the pair of
integer cores: for every natural `k`, eventually `(k+1)·|2·#(S ∩ [0,b)) - b| < 2b` for `S` each of the two sets.
`H1` is the bridge: each partial density `#(S ∩ [0,b))/b` is then within `1/(k+1)` of `1/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_PartitionParity_parkin_shanks_R2

open Filter Asymptotics

/-- Bridge: the two integer cores give both densities `1/2`. -/
def H1 : Prop :=
  ((∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((((open Nat in {n : ℕ | Even (partitionNumber n)}) ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((((open Nat in {n : ℕ | Odd (partitionNumber n)}) ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ))) →
    (open Nat in {n : ℕ | Even (partitionNumber n)}).HasDensity (1 / 2) ∧ (open Nat in {n : ℕ | Odd (partitionNumber n)}).HasDensity (1 / 2)

/-- Integer cores: for each `k`, eventually `(k+1)|2·#(S ∩ [0,b)) - b| < 2b` for the even and the odd set. -/
def H2 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((((open Nat in {n : ℕ | Even (partitionNumber n)}) ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((((open Nat in {n : ℕ | Odd (partitionNumber n)}) ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ))

theorem main : H1 → H2 → type_of% @PartitionParity.parkin_shanks := fun h1 h2 => h1 h2

end OMA.R_PartitionParity_parkin_shanks_R2
