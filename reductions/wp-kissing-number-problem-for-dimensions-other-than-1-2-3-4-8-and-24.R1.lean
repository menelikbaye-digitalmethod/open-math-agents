import OMAStatements.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24

/-!
# Kissing numbers in dimensions 5, 6, 7: reduction to the three upper bounds

The target states `kissingNumber 5 = 40 ∧ kissingNumber 6 = 72 ∧ kissingNumber 7 = 126`.

## What is proved here

* The lower bounds `τ(5) ≥ 40`, `τ(6) ≥ 72`, `τ(7) ≥ 126`, by explicit configurations
  (`config5`, `config6`, `config7`): the minimal vectors of the root lattices `D₅`, `E₆`, `E₇`,
  rescaled to norm `2`.
* Monotonicity (`restrict_config`): a configuration of `m` points restricts to a
  configuration of `k` points for every `k ≤ m`.
* The `sSup` bookkeeping (`kissingNumber_eq`): if there is a configuration of `n` points in
  dimension `d` and none of `n + 1` points, then the set of admissible sizes has greatest
  element `n`, so `kissingNumber d = n`.

## What is left as hypotheses

Exactly the three open upper bounds:

* `H1`: no `41` points in dimension `5` (`τ(5) ≤ 40`; best known upper bound `44`);
* `H2`: no `73` points in dimension `6` (`τ(6) ≤ 72`; best known upper bound `77`);
* `H3`: no `127` points in dimension `7` (`τ(7) ≤ 126`; best known upper bound `134`).

Each `Hk` is the upper-bound half of the corresponding conjunct of the target; the lower-bound
half is proved here. Nothing else is assumed.

## The configurations

All three come from one lemma (`config_of_list`): given weights `w : Fin d → ℕ`, a scale
`s > 0` and integer vectors `z` with `∑ w k * (z k) ^ 2 = 4 * s` and
`∑ w k * (z k - z' k) ^ 2 ≥ 4 * s` for distinct vectors, the points with coordinates
`z k * √(w k) / √s` have norm `2` and pairwise distances at least `2`. The integer conditions
are checked by kernel evaluation (`decide +kernel`) on explicit lists.

* `d = 5`, `w = 1`, `s = 2`: the `40` vectors with two entries `±2` and three entries `0`
  (the roots of `D₅`, doubled).
* `d = 6`, `w = (1,1,1,1,1,3)`, `s = 2`: the `40` vectors `(D₅ root doubled | 0)` and the `32`
  vectors `(ε₁,…,ε₅ | y)` with `εᵢ = ±1` and `y = +1` or `-1` according to whether the number
  of minus signs among the `εᵢ` is even or odd (the roots of `E₆` in the coordinates
  `D₅ ⊕ √3 ℤ`, doubled).
* `d = 7`, `w = 1`, `s = 1`: the `14` vectors `±2 eᵢ` and the `112` vectors that are `±1` on
  the complement of a line of the Fano plane (lines: the translates mod `7` of `{1,2,4}`) and
  `0` elsewhere. These are the minimal vectors of Construction A applied to the `[7,3,4]`
  simplex code, a copy of `√2 E₇`.

## References

* J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 1 (kissing
  numbers), Chapter 4 (the lattices `Dₙ`, `E₆`, `E₇`) and Chapter 5 (Construction A).
* H. D. Mittelmann, F. Vallentin, *High accuracy semidefinite programming bounds for kissing
  numbers*, Experiment. Math. 19 (2010), 174–178 (upper bounds `44` and `134` in dimensions
  `5` and `7`).
* D. de Laat, N. Leijenhorst, W. H. H. de Muinck Keizer, *Optimality and uniqueness of the
  `D₄` root system*, arXiv:2404.18794 (upper bound `77` in dimension `6`).
* https://en.wikipedia.org/wiki/Kissing_number_problem
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1

open OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24

/-- `τ(5) ≤ 40`: there is no kissing configuration of `41` points in dimension `5`. -/
def H1 : Prop := ¬ ∃ c : Fin 41 → EuclideanSpace ℝ (Fin 5), IsKissingConfig 5 41 c

/-- `τ(6) ≤ 72`: there is no kissing configuration of `73` points in dimension `6`. -/
def H2 : Prop := ¬ ∃ c : Fin 73 → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 73 c

/-- `τ(7) ≤ 126`: there is no kissing configuration of `127` points in dimension `7`. -/
def H3 : Prop := ¬ ∃ c : Fin 127 → EuclideanSpace ℝ (Fin 7), IsKissingConfig 7 127 c

/-- Monotonicity: the first `k` points of a kissing configuration of `m ≥ k` points form a
kissing configuration. -/
lemma restrict_config {d m k : ℕ} (h : k ≤ m) {c : Fin m → EuclideanSpace ℝ (Fin d)}
    (hc : IsKissingConfig d m c) : IsKissingConfig d k (fun i => c (Fin.castLE h i)) :=
  ⟨fun _ => hc.1 _, fun _ _ hij => hc.2 _ _ fun e => hij (Fin.castLE_injective h e)⟩

/-- The `sSup` bookkeeping: a configuration of `n` points together with the absence of a
configuration of `n + 1` points pins down the kissing number. -/
lemma kissingNumber_eq {d n : ℕ}
    (hlow : ∃ c : Fin n → EuclideanSpace ℝ (Fin d), IsKissingConfig d n c)
    (hup : ¬ ∃ c : Fin (n + 1) → EuclideanSpace ℝ (Fin d), IsKissingConfig d (n + 1) c) :
    kissingNumber d = n := by
  unfold kissingNumber
  refine IsGreatest.csSup_eq ⟨hlow, ?_⟩
  rintro m ⟨c, hc⟩
  by_contra hlt
  exact hup ⟨_, restrict_config (Nat.succ_le_of_lt (not_le.1 hlt)) hc⟩

/-- The general construction. Integer vectors `x ∈ L` with `∑ w k * (x k) ^ 2 = 4 * s` and
pairwise `∑ w k * (x k - y k) ^ 2 ≥ 4 * s` give, after the rescaling
`x k ↦ x k * √(w k) / √s`, points of norm `2` at pairwise distance at least `2`. -/
lemma config_of_list {d : ℕ} (w : Fin d → ℕ) (s : ℕ) (hs : 0 < s) (L : List (Fin d → ℤ))
    (n : ℕ) (hn : L.length = n)
    (ha : ∀ x ∈ L, ∑ k, (w k : ℤ) * x k ^ 2 = 4 * (s : ℤ))
    (hb : L.Pairwise fun x y => 4 * (s : ℤ) ≤ ∑ k, (w k : ℤ) * (x k - y k) ^ 2) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin d), IsKissingConfig d n c := by
  subst hn
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  -- the rescaled square sum is the integer weighted square sum divided by `s`
  have key : ∀ a : Fin d → ℤ,
      ∑ k, ((a k : ℝ) * Real.sqrt (w k) / Real.sqrt s) ^ 2
        = ((∑ k, (w k : ℤ) * a k ^ 2 : ℤ) : ℝ) / (s : ℝ) := by
    intro a
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (w k)), Real.sq_sqrt hs'.le]
    ring
  -- the pairwise bound for indices in increasing order, then for all distinct indices
  have hlt : ∀ i j : Fin L.length, i.1 < j.1 →
      4 * (s : ℤ) ≤ ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2 := fun i j hij =>
    List.pairwise_iff_getElem.1 hb i.1 j.1 i.2 j.2 hij
  have hne : ∀ i j : Fin L.length, i ≠ j →
      4 * (s : ℤ) ≤ ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2 := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
    · exact hlt i j h
    · have e : ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2
          = ∑ k, (w k : ℤ) * (L.get j k - L.get i k) ^ 2 :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [e]
      exact hlt j i h
  refine ⟨fun i => WithLp.toLp 2 fun k => (L.get i k : ℝ) * Real.sqrt (w k) / Real.sqrt s,
    ?_, ?_⟩
  · intro i
    rw [EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [key, ha _ (List.get_mem L i)]
    push_cast
    rw [mul_div_assoc, div_self hs'.ne', mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  · intro i j hij
    rw [EuclideanSpace.dist_eq, Real.le_sqrt' (by norm_num)]
    simp only [Real.dist_eq, sq_abs]
    have e : ∀ k, (L.get i k : ℝ) * Real.sqrt (w k) / Real.sqrt s
        - (L.get j k : ℝ) * Real.sqrt (w k) / Real.sqrt s
        = ((L.get i k - L.get j k : ℤ) : ℝ) * Real.sqrt (w k) / Real.sqrt s := by
      intro k
      push_cast
      ring
    simp only [e]
    rw [key fun k => L.get i k - L.get j k, le_div_iff₀ hs']
    have h := hne i j hij
    exact_mod_cast (by linarith : (2 : ℤ) ^ 2 * (s : ℤ)
      ≤ ∑ k, (w k : ℤ) * (L.get i k - L.get j k) ^ 2)

/-- Dimension `5`: a list of integer `5`-tuples with weighted square norm `8` and pairwise
weighted square distance at least `8` gives a kissing configuration of the same length. -/
lemma config5_of_list (T : List (ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (hn : T.length = n)
    (ha : ∀ u ∈ T, u.1 * u.1 + u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 + u.2.2.2.1 * u.2.2.2.1 +
      u.2.2.2.2 * u.2.2.2.2 = 8)
    (hb : T.Pairwise fun u v => 8 ≤
      (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
      (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) +
      (u.2.2.2.1 - v.2.2.2.1) * (u.2.2.2.1 - v.2.2.2.1) +
      (u.2.2.2.2 - v.2.2.2.2) * (u.2.2.2.2 - v.2.2.2.2)) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 5), IsKissingConfig 5 n c := by
  refine config_of_list (fun _ => 1) 2 (by norm_num)
    (T.map fun u => ![u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2])
    n (by simpa using hn) ?_ ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h := ha u hu
    simp [Fin.sum_univ_five]
    linarith
  · rw [List.pairwise_map]
    refine hb.imp ?_
    intro u v h
    simp [Fin.sum_univ_five]
    linarith

/-- The `40` minimal vectors of the root lattice `D₅` (scaled by `√2`): `τ(5) ≥ 40`. -/
lemma config5 : ∃ c : Fin 40 → EuclideanSpace ℝ (Fin 5), IsKissingConfig 5 40 c :=
  config5_of_list
    [(2, 2, 0, 0, 0), (2, -2, 0, 0, 0), (-2, 2, 0, 0, 0), (-2, -2, 0, 0, 0), (2, 0, 2, 0, 0),
     (2, 0, -2, 0, 0), (-2, 0, 2, 0, 0), (-2, 0, -2, 0, 0), (2, 0, 0, 2, 0), (2, 0, 0, -2, 0),
     (-2, 0, 0, 2, 0), (-2, 0, 0, -2, 0), (2, 0, 0, 0, 2), (2, 0, 0, 0, -2), (-2, 0, 0, 0, 2),
     (-2, 0, 0, 0, -2), (0, 2, 2, 0, 0), (0, 2, -2, 0, 0), (0, -2, 2, 0, 0), (0, -2, -2, 0, 0),
     (0, 2, 0, 2, 0), (0, 2, 0, -2, 0), (0, -2, 0, 2, 0), (0, -2, 0, -2, 0), (0, 2, 0, 0, 2),
     (0, 2, 0, 0, -2), (0, -2, 0, 0, 2), (0, -2, 0, 0, -2), (0, 0, 2, 2, 0), (0, 0, 2, -2, 0),
     (0, 0, -2, 2, 0), (0, 0, -2, -2, 0), (0, 0, 2, 0, 2), (0, 0, 2, 0, -2), (0, 0, -2, 0, 2),
     (0, 0, -2, 0, -2), (0, 0, 0, 2, 2), (0, 0, 0, 2, -2), (0, 0, 0, -2, 2), (0, 0, 0, -2, -2)]
    40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Dimension `6`: a list of integer `6`-tuples with weighted square norm `8` and pairwise
weighted square distance at least `8` gives a kissing configuration of the same length. -/
lemma config6_of_list (T : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (hn : T.length = n)
    (ha : ∀ u ∈ T, u.1 * u.1 + u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 + u.2.2.2.1 * u.2.2.2.1 +
      u.2.2.2.2.1 * u.2.2.2.2.1 + 3 * (u.2.2.2.2.2 * u.2.2.2.2.2) = 8)
    (hb : T.Pairwise fun u v => 8 ≤
      (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
      (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) +
      (u.2.2.2.1 - v.2.2.2.1) * (u.2.2.2.1 - v.2.2.2.1) +
      (u.2.2.2.2.1 - v.2.2.2.2.1) * (u.2.2.2.2.1 - v.2.2.2.2.1) +
      3 * ((u.2.2.2.2.2 - v.2.2.2.2.2) * (u.2.2.2.2.2 - v.2.2.2.2.2))) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 n c := by
  refine config_of_list (![1, 1, 1, 1, 1, 3]) 2 (by norm_num)
    (T.map fun u => ![u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2])
    n (by simpa using hn) ?_ ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h := ha u hu
    simp [Fin.sum_univ_six]
    linarith
  · rw [List.pairwise_map]
    refine hb.imp ?_
    intro u v h
    simp [Fin.sum_univ_six]
    linarith

/-- The `72` minimal vectors of the root lattice `E₆` (scaled by `√2`): `τ(6) ≥ 72`. -/
lemma config6 : ∃ c : Fin 72 → EuclideanSpace ℝ (Fin 6), IsKissingConfig 6 72 c :=
  config6_of_list
    (List.flatten [
    [(2, 2, 0, 0, 0, 0), (2, -2, 0, 0, 0, 0), (-2, 2, 0, 0, 0, 0),
     (-2, -2, 0, 0, 0, 0), (2, 0, 2, 0, 0, 0), (2, 0, -2, 0, 0, 0),
     (-2, 0, 2, 0, 0, 0), (-2, 0, -2, 0, 0, 0), (2, 0, 0, 2, 0, 0),
     (2, 0, 0, -2, 0, 0), (-2, 0, 0, 2, 0, 0), (-2, 0, 0, -2, 0, 0),
     (2, 0, 0, 0, 2, 0), (2, 0, 0, 0, -2, 0), (-2, 0, 0, 0, 2, 0),
     (-2, 0, 0, 0, -2, 0), (0, 2, 2, 0, 0, 0), (0, 2, -2, 0, 0, 0),
     (0, -2, 2, 0, 0, 0), (0, -2, -2, 0, 0, 0), (0, 2, 0, 2, 0, 0),
     (0, 2, 0, -2, 0, 0), (0, -2, 0, 2, 0, 0), (0, -2, 0, -2, 0, 0),
     (0, 2, 0, 0, 2, 0), (0, 2, 0, 0, -2, 0), (0, -2, 0, 0, 2, 0),
     (0, -2, 0, 0, -2, 0), (0, 0, 2, 2, 0, 0), (0, 0, 2, -2, 0, 0),
     (0, 0, -2, 2, 0, 0), (0, 0, -2, -2, 0, 0), (0, 0, 2, 0, 2, 0),
     (0, 0, 2, 0, -2, 0), (0, 0, -2, 0, 2, 0), (0, 0, -2, 0, -2, 0),
     (0, 0, 0, 2, 2, 0), (0, 0, 0, 2, -2, 0), (0, 0, 0, -2, 2, 0),
     (0, 0, 0, -2, -2, 0)],
    [(1, 1, 1, 1, 1, 1), (1, 1, 1, 1, -1, -1), (1, 1, 1, -1, 1, -1),
     (1, 1, 1, -1, -1, 1), (1, 1, -1, 1, 1, -1), (1, 1, -1, 1, -1, 1),
     (1, 1, -1, -1, 1, 1), (1, 1, -1, -1, -1, -1), (1, -1, 1, 1, 1, -1),
     (1, -1, 1, 1, -1, 1), (1, -1, 1, -1, 1, 1), (1, -1, 1, -1, -1, -1),
     (1, -1, -1, 1, 1, 1), (1, -1, -1, 1, -1, -1), (1, -1, -1, -1, 1, -1),
     (1, -1, -1, -1, -1, 1), (-1, 1, 1, 1, 1, -1), (-1, 1, 1, 1, -1, 1),
     (-1, 1, 1, -1, 1, 1), (-1, 1, 1, -1, -1, -1), (-1, 1, -1, 1, 1, 1),
     (-1, 1, -1, 1, -1, -1), (-1, 1, -1, -1, 1, -1), (-1, 1, -1, -1, -1, 1),
     (-1, -1, 1, 1, 1, 1), (-1, -1, 1, 1, -1, -1), (-1, -1, 1, -1, 1, -1),
     (-1, -1, 1, -1, -1, 1), (-1, -1, -1, 1, 1, -1), (-1, -1, -1, 1, -1, 1),
     (-1, -1, -1, -1, 1, 1), (-1, -1, -1, -1, -1, -1)]])
    72 (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Dimension `7`: a list of integer `7`-tuples with weighted square norm `4` and pairwise
weighted square distance at least `4` gives a kissing configuration of the same length. -/
lemma config7_of_list (T : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) (n : ℕ) (hn : T.length = n)
    (ha : ∀ u ∈ T, u.1 * u.1 + u.2.1 * u.2.1 + u.2.2.1 * u.2.2.1 + u.2.2.2.1 * u.2.2.2.1 +
      u.2.2.2.2.1 * u.2.2.2.2.1 + u.2.2.2.2.2.1 * u.2.2.2.2.2.1 +
      u.2.2.2.2.2.2 * u.2.2.2.2.2.2 = 4)
    (hb : T.Pairwise fun u v => 4 ≤
      (u.1 - v.1) * (u.1 - v.1) + (u.2.1 - v.2.1) * (u.2.1 - v.2.1) +
      (u.2.2.1 - v.2.2.1) * (u.2.2.1 - v.2.2.1) +
      (u.2.2.2.1 - v.2.2.2.1) * (u.2.2.2.1 - v.2.2.2.1) +
      (u.2.2.2.2.1 - v.2.2.2.2.1) * (u.2.2.2.2.1 - v.2.2.2.2.1) +
      (u.2.2.2.2.2.1 - v.2.2.2.2.2.1) * (u.2.2.2.2.2.1 - v.2.2.2.2.2.1) +
      (u.2.2.2.2.2.2 - v.2.2.2.2.2.2) * (u.2.2.2.2.2.2 - v.2.2.2.2.2.2)) :
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 7), IsKissingConfig 7 n c := by
  refine config_of_list (fun _ => 1) 1 (by norm_num)
    (T.map fun u => ![u.1, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2])
    n (by simpa using hn) ?_ ?_
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have h := ha u hu
    simp [Fin.sum_univ_seven]
    linarith
  · rw [List.pairwise_map]
    refine hb.imp ?_
    intro u v h
    simp [Fin.sum_univ_seven]
    linarith

/-- The `126` minimal vectors of the root lattice `E₇` (scaled by `√2`): `τ(7) ≥ 126`. -/
lemma config7 : ∃ c : Fin 126 → EuclideanSpace ℝ (Fin 7), IsKissingConfig 7 126 c :=
  config7_of_list
    (List.flatten [
    [(2, 0, 0, 0, 0, 0, 0), (-2, 0, 0, 0, 0, 0, 0), (0, 2, 0, 0, 0, 0, 0),
     (0, -2, 0, 0, 0, 0, 0), (0, 0, 2, 0, 0, 0, 0), (0, 0, -2, 0, 0, 0, 0),
     (0, 0, 0, 2, 0, 0, 0), (0, 0, 0, -2, 0, 0, 0), (0, 0, 0, 0, 2, 0, 0),
     (0, 0, 0, 0, -2, 0, 0), (0, 0, 0, 0, 0, 2, 0), (0, 0, 0, 0, 0, -2, 0),
     (0, 0, 0, 0, 0, 0, 2), (0, 0, 0, 0, 0, 0, -2)],
    [(1, 0, 0, 1, 0, 1, 1), (1, 0, 0, 1, 0, 1, -1), (1, 0, 0, 1, 0, -1, 1),
     (1, 0, 0, 1, 0, -1, -1), (1, 0, 0, -1, 0, 1, 1), (1, 0, 0, -1, 0, 1, -1),
     (1, 0, 0, -1, 0, -1, 1), (1, 0, 0, -1, 0, -1, -1), (-1, 0, 0, 1, 0, 1, 1),
     (-1, 0, 0, 1, 0, 1, -1), (-1, 0, 0, 1, 0, -1, 1), (-1, 0, 0, 1, 0, -1, -1),
     (-1, 0, 0, -1, 0, 1, 1), (-1, 0, 0, -1, 0, 1, -1), (-1, 0, 0, -1, 0, -1, 1),
     (-1, 0, 0, -1, 0, -1, -1)],
    [(1, 1, 0, 0, 1, 0, 1), (1, 1, 0, 0, 1, 0, -1), (1, 1, 0, 0, -1, 0, 1),
     (1, 1, 0, 0, -1, 0, -1), (1, -1, 0, 0, 1, 0, 1), (1, -1, 0, 0, 1, 0, -1),
     (1, -1, 0, 0, -1, 0, 1), (1, -1, 0, 0, -1, 0, -1), (-1, 1, 0, 0, 1, 0, 1),
     (-1, 1, 0, 0, 1, 0, -1), (-1, 1, 0, 0, -1, 0, 1), (-1, 1, 0, 0, -1, 0, -1),
     (-1, -1, 0, 0, 1, 0, 1), (-1, -1, 0, 0, 1, 0, -1), (-1, -1, 0, 0, -1, 0, 1),
     (-1, -1, 0, 0, -1, 0, -1)],
    [(1, 1, 1, 0, 0, 1, 0), (1, 1, 1, 0, 0, -1, 0), (1, 1, -1, 0, 0, 1, 0),
     (1, 1, -1, 0, 0, -1, 0), (1, -1, 1, 0, 0, 1, 0), (1, -1, 1, 0, 0, -1, 0),
     (1, -1, -1, 0, 0, 1, 0), (1, -1, -1, 0, 0, -1, 0), (-1, 1, 1, 0, 0, 1, 0),
     (-1, 1, 1, 0, 0, -1, 0), (-1, 1, -1, 0, 0, 1, 0), (-1, 1, -1, 0, 0, -1, 0),
     (-1, -1, 1, 0, 0, 1, 0), (-1, -1, 1, 0, 0, -1, 0), (-1, -1, -1, 0, 0, 1, 0),
     (-1, -1, -1, 0, 0, -1, 0)],
    [(0, 1, 1, 1, 0, 0, 1), (0, 1, 1, 1, 0, 0, -1), (0, 1, 1, -1, 0, 0, 1),
     (0, 1, 1, -1, 0, 0, -1), (0, 1, -1, 1, 0, 0, 1), (0, 1, -1, 1, 0, 0, -1),
     (0, 1, -1, -1, 0, 0, 1), (0, 1, -1, -1, 0, 0, -1), (0, -1, 1, 1, 0, 0, 1),
     (0, -1, 1, 1, 0, 0, -1), (0, -1, 1, -1, 0, 0, 1), (0, -1, 1, -1, 0, 0, -1),
     (0, -1, -1, 1, 0, 0, 1), (0, -1, -1, 1, 0, 0, -1), (0, -1, -1, -1, 0, 0, 1),
     (0, -1, -1, -1, 0, 0, -1)],
    [(1, 0, 1, 1, 1, 0, 0), (1, 0, 1, 1, -1, 0, 0), (1, 0, 1, -1, 1, 0, 0),
     (1, 0, 1, -1, -1, 0, 0), (1, 0, -1, 1, 1, 0, 0), (1, 0, -1, 1, -1, 0, 0),
     (1, 0, -1, -1, 1, 0, 0), (1, 0, -1, -1, -1, 0, 0), (-1, 0, 1, 1, 1, 0, 0),
     (-1, 0, 1, 1, -1, 0, 0), (-1, 0, 1, -1, 1, 0, 0), (-1, 0, 1, -1, -1, 0, 0),
     (-1, 0, -1, 1, 1, 0, 0), (-1, 0, -1, 1, -1, 0, 0), (-1, 0, -1, -1, 1, 0, 0),
     (-1, 0, -1, -1, -1, 0, 0)],
    [(0, 1, 0, 1, 1, 1, 0), (0, 1, 0, 1, 1, -1, 0), (0, 1, 0, 1, -1, 1, 0),
     (0, 1, 0, 1, -1, -1, 0), (0, 1, 0, -1, 1, 1, 0), (0, 1, 0, -1, 1, -1, 0),
     (0, 1, 0, -1, -1, 1, 0), (0, 1, 0, -1, -1, -1, 0), (0, -1, 0, 1, 1, 1, 0),
     (0, -1, 0, 1, 1, -1, 0), (0, -1, 0, 1, -1, 1, 0), (0, -1, 0, 1, -1, -1, 0),
     (0, -1, 0, -1, 1, 1, 0), (0, -1, 0, -1, 1, -1, 0), (0, -1, 0, -1, -1, 1, 0),
     (0, -1, 0, -1, -1, -1, 0)],
    [(0, 0, 1, 0, 1, 1, 1), (0, 0, 1, 0, 1, 1, -1), (0, 0, 1, 0, 1, -1, 1),
     (0, 0, 1, 0, 1, -1, -1), (0, 0, 1, 0, -1, 1, 1), (0, 0, 1, 0, -1, 1, -1),
     (0, 0, 1, 0, -1, -1, 1), (0, 0, 1, 0, -1, -1, -1), (0, 0, -1, 0, 1, 1, 1),
     (0, 0, -1, 0, 1, 1, -1), (0, 0, -1, 0, 1, -1, 1), (0, 0, -1, 0, 1, -1, -1),
     (0, 0, -1, 0, -1, 1, 1), (0, 0, -1, 0, -1, 1, -1), (0, 0, -1, 0, -1, -1, 1),
     (0, 0, -1, 0, -1, -1, -1)]])
    126 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.main := by
  intro h1 h2 h3
  exact ⟨kissingNumber_eq config5 h1, kissingNumber_eq config6 h2, kissingNumber_eq config7 h3⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R1
