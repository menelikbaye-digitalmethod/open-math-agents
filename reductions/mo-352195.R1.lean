import OMAStatements.S_mo_352195

/-!
# MO 352195: an integer core for density `1/2`

The target asks that `S` has asymptotic density `1/2`. `H2` is the integer core: for every natural `k` there is
`N₀` with `(k+1)·|2·#(S ∩ [1,N]) - N| < 2N` for all `N ≥ N₀`. `H1` is the bridge:
`|#(S ∩ [1,N])/N - 1/2| = |2·# - N|/(2N) < 1/(k+1)`, and every `ε > 0` exceeds some `1/(k+1)`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_352195_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `(k+1)|2·#(S ∩ [1,N]) - N| < 2N` give density `1/2`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℤ) - 1 * N| < 2 * N) →
    Filter.Tendsto (fun N : ℕ => (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℝ) / N) Filter.atTop (nhds (1 / 2))

/-- Integer core: for each `k`, eventually `(k+1)|2·#(S ∩ [1,N]) - N| < 2N`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |2 * (((OMA.S_mo_352195.S ∩ Set.Icc 1 N).ncard : ℕ) : ℤ) - 1 * N| < 2 * N

theorem main : H1 → H2 → type_of% @OMA.S_mo_352195.main := fun h1 h2 => h1 h2

end OMA.R_mo_352195_R1
