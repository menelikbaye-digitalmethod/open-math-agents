import Mathlib

/-!
# Descent sets and inverse descent sets of a permutation

Source: https://mathoverflow.net/questions/486548
Credit: @JeremyDevs

Question (MathOverflow 486548, 2025). Let `w = a_1 a_2 ⋯ a_n ∈ S_n`. The
descent set `D(w)` is `{1 ≤ i ≤ n-1 : a_i > a_{i+1}}`. Let `f(n)` be the number of distinct
pairs `(S, T)` of subsets of `{1, …, n-1}` for which there exists `w ∈ S_n` with `D(w) = S`
and `D(w^{-1}) = T`. What is `L := lim_{n→∞} f(n)^{1/n}`, assuming that this limit exists?

`main` states the answer given on the page: the limit exists and equals `4`.

Conventions:
* Positions and values are `0, …, n-1` (`Fin n`); the descent set of `w` is the finset of
  `i : Fin n` with `i + 1 < n` and `w i > w (i + 1)`, which is `D(w)` shifted down by one.
* `f n` is the cardinality of the image of `w ↦ (D(w), D(w⁻¹))` over all `w : Equiv.Perm (Fin n)`.
* The limit is stated for `f(n)^{1/n}` as a real number, `n → ∞`.
-/

namespace OMA.S_mo_486548

/-- The descent set of a permutation of `Fin n` (0-indexed). -/
def descents {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ h : i.val + 1 < n, w ⟨i.val + 1, h⟩ < w i)

/-- The number of pairs `(D(w), D(w⁻¹))` realized by permutations of `Fin n`. -/
def f (n : ℕ) : ℕ :=
  (Finset.univ.image (fun w : Equiv.Perm (Fin n) => (descents w, descents w⁻¹))).card

/-- `lim_{n→∞} f(n)^{1/n} = 4`. -/
theorem main : Filter.Tendsto (fun n : ℕ => ((f n : ℝ)) ^ ((1 : ℝ) / n)) Filter.atTop
    (nhds 4) := by
  sorry

end OMA.S_mo_486548
