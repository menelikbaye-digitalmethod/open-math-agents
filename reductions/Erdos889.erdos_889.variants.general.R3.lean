import FormalConjectures.ErdosProblems.«889»

/-!
# Erdős 889 (general): a natural witness core for `v_l(n) → ∞`

The target asks that `v_l(n) = sup_{k ≥ l} v(n,k)` tends to `⊤` in `ℕ∞` for every `l`. `H2` is the natural witness
core: for every `l` and `M`, eventually there is `k ≥ l` with `M ≤ v(n,k)`. `H1` is the bridge: every neighbourhood
of `⊤` contains some `Ioi m` with `m` natural; the witness for `M = m + 1` puts `v_l(n)` above `m`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos889_erdos_889_variants_general_R3

open Filter Asymptotics

/-- Bridge: eventual witnesses `k ≥ l` with `M ≤ v(n,k)` for every `M` give `v_l(n) → ⊤`. -/
def H1 : Prop :=
  (∀ l M : ℕ, ∀ᶠ n in Filter.atTop, ∃ k ≥ l, M ≤ Erdos889.v n k) →
    ∀ l, Filter.Tendsto (Erdos889.v_l l) Filter.atTop (nhds ⊤)

/-- Witness core: for all `l, M`, eventually some `k ≥ l` has `M ≤ v(n,k)`. -/
def H2 : Prop :=
  ∀ l M : ℕ, ∀ᶠ n in Filter.atTop, ∃ k ≥ l, M ≤ Erdos889.v n k

theorem main : H1 → H2 → type_of% @Erdos889.erdos_889.variants.general := fun h1 h2 => h1 h2

end OMA.R_Erdos889_erdos_889_variants_general_R3
