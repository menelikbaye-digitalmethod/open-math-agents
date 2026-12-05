import Mathlib

/-!
# The expected randomness of a random word has a limit

Source: https://mathoverflow.net/questions/373082
Credit: Sudharsan Rajendiran

MathOverflow 373082 defines, for a word `w` over a finite alphabet `A`: a nonempty word `u` is
`w`-fixed if `u` occurs exactly once as a (contiguous) subword of `w`; the dictionary `D(w)` is the
set of minimal `w`-fixed subwords of `w`; and the randomness of `w` is `ρ(w) = |D(w)| / |w|`.
(The question's examples: `D(mathoverflow)` has 10 elements, `D(stackexchange)` has the 8
elements `s, t, k, x, h, n, g, ac`; our definitions reproduce both.) Problem 1 asks for the expected
value `ρ_n(|A|)` of `ρ(w)` for a uniformly random word of length `n`, and for the value of
`lim_{n→∞} ρ_n(|A|)`, adding: I hope that this limit does exist. We state the existence of the
limit (the asker's stated expectation) for every nonempty finite alphabet; its value is not claimed.

Conventions: the alphabet is `Fin k` with `k ≥ 1`; words are lists; subwords are contiguous
factors, enumerated as the prefixes of the suffixes of `w`; the number of occurrences of `u` in `w`
counts the starting positions `i` with `(w.drop i).take |u| = u`; `u ∈ D(w)` means `u` is a
`w`-fixed subword of `w` and no other subword of `u` is `w`-fixed (minimality for the subword
order). `ρ_n` is the average of `ρ` over all `k^n` words of length `n`, and `ρ` of the empty word
is `0` (irrelevant for the limit).
-/

namespace OMA.S_mo_373082

open Filter Topology

/-- All contiguous subwords (factors) of `w`, with repetitions. -/
def factors {α : Type} (w : List α) : List (List α) :=
  w.tails.flatMap List.inits

/-- The number of occurrences of `u` as a contiguous subword of `w`. -/
def occ {α : Type} [DecidableEq α] (w u : List α) : ℕ :=
  ((List.range (w.length + 1)).filter (fun i => (w.drop i).take u.length = u)).length

/-- `u` is `w`-fixed: nonempty and occurring exactly once in `w`. -/
def IsFixed {α : Type} [DecidableEq α] (w u : List α) : Prop :=
  u ≠ [] ∧ occ w u = 1

instance {α : Type} [DecidableEq α] (w u : List α) : Decidable (IsFixed w u) := by
  unfold IsFixed; infer_instance

/-- The dictionary `D(w)`: the minimal `w`-fixed subwords of `w`. -/
def dict {α : Type} [DecidableEq α] (w : List α) : Finset (List α) :=
  (factors w).toFinset.filter
    (fun u => IsFixed w u ∧ ∀ v ∈ factors u, v ≠ u → ¬ IsFixed w v)

/-- The randomness `ρ(w) = |D(w)| / |w|`. -/
noncomputable def rho {α : Type} [DecidableEq α] (w : List α) : ℝ :=
  ((dict w).card : ℝ) / w.length

/-- `ρ_n(k)`: the expected randomness of a uniformly random word of length `n` over `Fin k`. -/
noncomputable def expRho (k n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin k, rho (List.ofFn w)) / (k : ℝ) ^ n

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ L : ℝ, Tendsto (fun n => expRho k n) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_373082
