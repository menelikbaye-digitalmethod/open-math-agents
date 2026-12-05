import OMAStatements.S_oeis_a259544

/-!
Reduction `oeis-a259544.R2` of OEIS A259544 (distinct subset means).

The target is the conjunction

* (B) `a 4 = 7`, the value at the single exceptional index;
* (H1) `∀ n > 0, a n < 2 ^ (n - 1) ↔ n = 4`;
* (H2) `a n / 2 ^ n → ∞`.

This file PROVES (B) outright and leaves (H1), (H2), unchanged, as hypotheses.  (B) is the finite
part of the entry: the 4-element set `{1, 2, 5, 7}` has distinct subset means, and no 4-element set
with all elements `≤ 6` does (a 15-row finite table, discharged below by kernel evaluation).

The argument:
* `hasDistinctMeans s` is `∀ u v, u ⊆ s → v ⊆ s → Nonempty → Nonempty → mean u = mean v → u = v`;
  for a concrete `s` it is rewritten over `s.powerset`, where it is decidable;
* `a 4` is `sInf` of the set of admissible bounds `m`, so `a 4 = 7` follows from
  `7` admissible by `{1,2,5,7}` and no admissible `m ≤ 6` (every witness there would be a
  4-subset of `{1, …, 6}`).

Credit: the value `a 4 = 7` and the witness `{1,2,5,7}` were carried by the earlier teams
(sw-tng.10.3) and re-derived by sw-pml.9.1.2; this reduction packages the finite fact inside the
reduction, which is what the desk accepts (cf. `oeis-a023108.R2`), instead of splitting it off.
-/

namespace OMA.R_oeis_a259544_R2

open OMA.S_oeis_a259544

/-- The admissible bounds for `a n`. -/
private def good (n m : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = n ∧ (∀ x ∈ s, 0 < x ∧ x ≤ m) ∧ hasDistinctMeans s

/-- `hasDistinctMeans` restricted to subsets, i.e. the decidable form over `s.powerset`. -/
private abbrev hdmOnPowerset (s : Finset ℕ) : Prop :=
  ∀ u ∈ s.powerset, ∀ v ∈ s.powerset, u.Nonempty → v.Nonempty →
    (∑ x ∈ u, x) * v.card = (∑ x ∈ v, x) * u.card → u = v

private lemma hdm_of_hdmOnPowerset {s : Finset ℕ} (h : hdmOnPowerset s) :
    hasDistinctMeans s := by
  intro u v hu hv hune hvne heq
  exact h u (Finset.mem_powerset.mpr hu) v (Finset.mem_powerset.mpr hv) hune hvne heq

private lemma hdmOnPowerset_of_hdm {s : Finset ℕ} (h : hasDistinctMeans s) :
    hdmOnPowerset s := by
  intro u hu v hv hune hvne heq
  exact h u v (Finset.mem_powerset.mp hu) (Finset.mem_powerset.mp hv) hune hvne heq

/-- `{1, 2, 5, 7}` has distinct subset means: the 15 nonempty subset means
`1, 2, 5, 7, 3/2, 3/1, 4, 7/2, 9/2, 6, 8/3, 10/3, 13/3, 14/3, 15/4` are pairwise different. -/
private lemma seven_admissible : good 4 7 := by
  refine ⟨({1, 2, 5, 7} : Finset ℕ), by decide, by decide, ?_⟩
  exact hdm_of_hdmOnPowerset (by decide)

/-- No four elements all `≤ 6` have distinct subset means (the finite table). -/
private lemma no_admissible_le_six : ∀ s ∈ (Finset.Icc 1 6).powerset, s.card = 4 →
    ¬ hdmOnPowerset s := by
  decide

/-- No bound `m ≤ 6` is admissible for `n = 4`. -/
private lemma not_good_le_six {m : ℕ} (hm : m ≤ 6) : ¬ good 4 m := by
  rintro ⟨s, hcard, hbound, hhdm⟩
  have hsub : s ⊆ Finset.Icc 1 6 := by
    intro x hx
    obtain ⟨h0, hle⟩ := hbound x hx
    exact Finset.mem_Icc.mpr ⟨h0, le_trans hle hm⟩
  exact (no_admissible_le_six s (Finset.mem_powerset.mpr hsub) hcard)
    (hdmOnPowerset_of_hdm hhdm)

/-- The finite conjunct of the target: `a 4 = 7`. -/
theorem a_four : OMA.S_oeis_a259544.a 4 = 7 := by
  have hmem : (7 : ℕ) ∈ {m : ℕ | good 4 m} := seven_admissible
  have hne : {m : ℕ | good 4 m}.Nonempty := ⟨7, hmem⟩
  change sInf {m : ℕ | good 4 m} = 7
  refine le_antisymm (Nat.sInf_le hmem) ?_
  by_contra h
  have hlt : sInf {m : ℕ | good 4 m} < 7 := Nat.lt_of_not_le h
  exact not_good_le_six (by omega) (Nat.sInf_mem hne)

/-- (H1) the growth comparison with `2 ^ (n - 1)`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → (a n < 2 ^ (n - 1) ↔ n = 4)

/-- (H2) the growth conjecture `a n / 2 ^ n → ∞`. -/
def H2 : Prop :=
  Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (2 : ℝ) ^ n) Filter.atTop Filter.atTop

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259544.main := by
  intro h1 h2
  exact ⟨⟨a_four, h1⟩, h2⟩

end OMA.R_oeis_a259544_R2
