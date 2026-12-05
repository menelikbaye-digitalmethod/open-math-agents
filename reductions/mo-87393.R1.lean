import OMAStatements.S_mo_87393

/-!
# MO 87393: a natural-base core for the exponential bound

The target asks for a real `C > 0` with `count(N) ≤ Cᴺ` for every `N`. `H2` is the natural-base core: a natural
`C` with `count(N) ≤ Cᴺ` in `ℕ`. `H1` is the bridge: cast to `ℝ` and use the positive base `C + 1 ≥ C`.
-/

-- Credit: @dogaozden

namespace OMA.R_mo_87393_R1

open Filter Asymptotics

/-- Bridge: a natural base `C` gives the real statement with the positive base `C + 1`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ N : ℕ, OMA.S_mo_87393.count N ≤ C ^ N) →
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, (OMA.S_mo_87393.count N : ℝ) ≤ C ^ N

/-- Natural-base core: some natural `C` with `count(N) ≤ Cᴺ` for every `N`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ N : ℕ, OMA.S_mo_87393.count N ≤ C ^ N

theorem main : H1 → H2 → type_of% @OMA.S_mo_87393.main := fun h1 h2 => h1 h2

end OMA.R_mo_87393_R1
