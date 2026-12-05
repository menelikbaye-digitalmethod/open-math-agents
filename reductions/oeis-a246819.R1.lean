import OMAStatements.S_oeis_a246819

/-!
# A246819: an integer core for `a(n) = o(prime(n))`

The target asks that `a(n) = o(prime(n))`. `H2` is the integer core: for every natural `k` there is `N` with
`(k+1)·|a(n)| ≤ prime(n)` for all `n ≥ N`. `H1` is the bridge: every `c > 0` exceeds some `1/(k+1)`, so eventually
`|a(n)| ≤ prime(n)/(k+1) ≤ c·prime(n)`, which is `isLittleO_iff`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a246819_R1

open Filter Asymptotics

/-- Bridge: the integer bounds `(k+1)|a(n)| ≤ prime(n)` give `a(n) = o(prime(n))`. -/
def H1 : Prop :=
  (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) * |OMA.S_oeis_a246819.a n| ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℤ)) →
    Asymptotics.IsLittleO Filter.atTop (fun n : ℕ => (OMA.S_oeis_a246819.a n : ℝ)) (fun n : ℕ => (OMA.S_oeis_a246819.p n : ℝ))

/-- Integer core: for each `k`, eventually `(k+1)|a(n)| ≤ prime(n)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ((k : ℤ) + 1) * |OMA.S_oeis_a246819.a n| ≤ ((OMA.S_oeis_a246819.p n : ℕ) : ℤ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246819.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a246819_R1
