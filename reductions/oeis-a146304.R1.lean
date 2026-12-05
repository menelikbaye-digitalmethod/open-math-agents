import OMAStatements.S_oeis_a146304

/-!
# A146304: a natural-constant core for `a(n) = O(n^(n-1))`

The target asks that `a(n) = O(n^(n-1))`. `H2` is the natural-number core: there are naturals `C, N` with
`a(n) ≤ C·n^(n-1)` for all `n ≥ N`. `H1` is the bridge: casting this bound to `ℝ` gives `IsBigO.of_bound C`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a146304_R1

open Filter Asymptotics

/-- Bridge: an eventual natural bound `a(n) ≤ C·n^(n-1)` gives `a(n) = O(n^(n-1))`. -/
def H1 : Prop :=
  (∃ C N : ℕ, ∀ n ≥ N, OMA.S_oeis_a146304.a n ≤ C * n ^ (n - 1)) →
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ => (OMA.S_oeis_a146304.a n : ℝ)) (fun n : ℕ => (n : ℝ) ^ (n - 1))

/-- Natural core: naturals `C, N` with `a(n) ≤ C·n^(n-1)` for `n ≥ N`. -/
def H2 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, OMA.S_oeis_a146304.a n ≤ C * n ^ (n - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a146304.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a146304_R1
