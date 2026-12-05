import FormalConjectures.GreensOpenProblems.«39»

/-!
# Green Problem 39: an integer core for "almost all `√p`-sets cover with `100√p` translates"

The target says the proportion of `k`-subsets of `ℤ/pℤ` (`k = ⌊√p⌋`) coverable by at most `100k`
translates tends to `1` along the primes. `H2` is the integer core: for every `m ≥ 1`, for all
large primes `p`, the number of non-coverable `k`-subsets is at most `C(p, k) / m`. `H1` is the
bridge: unfolding `proportionCoverable`, the coverable and non-coverable subsets partition the
`C(p, k)` subsets of size `k ≤ p`, so `|proportion - 1| = bad / C(p, k) ≤ 1/m`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green39_green_39_R1

open Filter Topology
open scoped Pointwise

/-- Bridge: few non-coverable `⌊√p⌋`-subsets give proportion `→ 1`. -/
def H1 : Prop :=
  (∀ m : ℕ, 0 < m → ∃ P : ℕ, ∀ p : ℕ, (hp : p.Prime) → P ≤ p →
      haveI : NeZero p := ⟨hp.ne_zero⟩
      m * ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
        (fun A => ¬ ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card
        ≤ p.choose (Nat.sqrt p)) →
    Tendsto
      (fun p : {q : ℕ // q.Prime} ↦
        let k := Nat.sqrt p
        let c := 100 * k
        (Green39.proportionCoverable p k c : ℝ))
      atTop (𝓝 1)

/-- Integer core: for large primes, at most `C(p, ⌊√p⌋)/m` of the `⌊√p⌋`-subsets of `ℤ/pℤ` need
more than `100⌊√p⌋` translates to cover. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ P : ℕ, ∀ p : ℕ, (hp : p.Prime) → P ≤ p →
    haveI : NeZero p := ⟨hp.ne_zero⟩
    m * ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
      (fun A => ¬ ∃ T : Finset (ZMod p), T.card ≤ 100 * Nat.sqrt p ∧ A + T = Finset.univ)).card
      ≤ p.choose (Nat.sqrt p)

theorem main : H1 → H2 → type_of% @Green39.green_39 :=
  fun h1 h2 => h1 h2

end OMA.R_Green39_green_39_R1
