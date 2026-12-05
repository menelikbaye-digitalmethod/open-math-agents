import FormalConjectures.OEIS.«2»

/-!
# A000002 (Kolakoski): an integer core for density of ones `1/2`

The target asks that the set of `n` with `a(n) = 1` has natural density `1/2`. `H2` is the integer core: for every
natural `k` there is `N` with `(k+1)·|2·#({a = 1} ∩ [0,b)) - b| < 2b` for all `b ≥ N`. `H1` is the bridge: the partial
density is `#({a = 1} ∩ [0,b))/b`, which is then within `1/(k+1)` of `1/2`.
-/

-- Credit: @dogaozden

namespace OMA.R_OeisA2_density_one_R2

open Filter Asymptotics

/-- Bridge: the integer bounds give density `1/2` for the ones of the Kolakoski sequence. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)) →
    {n : ℕ | OeisA2.a n = 1}.HasDensity (1 / 2 : ℝ)

/-- Integer core: for each `k`, eventually `(k+1)|2·#({a = 1} ∩ [0,b)) - b| < 2b`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N,
      ((k : ℤ) + 1) * |2 * ((({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ)| < 2 * (b : ℤ)

theorem main : H1 → H2 → type_of% @OeisA2.density_one := fun h1 h2 => h1 h2

end OMA.R_OeisA2_density_one_R2
