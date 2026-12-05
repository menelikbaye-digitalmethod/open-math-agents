import FormalConjectures.Books.UniformDistributionOfSequences.Equidistribution

-- Problem: Equidistributed Sequences — isAccumulationPoint three halves pow infinite
-- Upstream: formal-conjectures FormalConjectures/Books/UniformDistributionOfSequences/Equidistribution.lean:104 (declaration Equidistribution.isAccumulationPoint_three_halves_pow_infinite)
-- Credit: @rorcores (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# `(3/2)^n` has infinitely many accumulation points modulo `1` (Vijayaraghavan)

Write `f n` for the fractional part of `(3/2)^n` and `S` for its set of accumulation points.
Suppose `S` is finite.

* Compactness: for every `ε > 0`, all but finitely many `f n` are within `ε` of some point of
  `S`. Otherwise infinitely many `f n` (pairwise distinct, in `[0, 1]`) stay `ε` away from
  `S`; they have an accumulation point, which lies in `S` and is within `ε` of one of them.
* Arithmetic: `2 * f (n + 1) - 3 * f n` is an integer. The finitely many numbers
  `2 * β - 3 * α` with `α, β ∈ S` are uniformly separated from the integers they are not
  equal to. So if `s n ∈ S` is within a small `ε` of `f n`, the integer
  `2 * f (n + 1) - 3 * f n` must equal `2 * s (n + 1) - 3 * s n`, that is
  `f (n + 1) - s (n + 1) = 3 / 2 * (f n - s n)` for all large `n`.
* The error `f n - s n` is bounded and is multiplied by `3 / 2` at each step, so it is `0`
  from some point on: `f n ∈ S` for all large `n`. But the `f n` are pairwise distinct and
  `S` is finite, a contradiction.
-/

noncomputable def Q (n : ℕ) : ℝ := Int.fract ((3 / 2 : ℝ) ^ n)

lemma sep_one (d : ℝ) : ∃ δ > 0, ∀ m : ℤ, |(m : ℝ) - d| < δ → (m : ℝ) = d := by
  by_cases h : (round d : ℝ) = d
  · obtain ⟨r, rfl⟩ : ∃ r : ℤ, (r : ℝ) = d := ⟨_, h⟩
    refine ⟨1, one_pos, fun m hm => ?_⟩
    have := Int.abs_lt_one_iff.1 (by exact_mod_cast hm : |m - r| < 1)
    exact_mod_cast (by omega : m = r)
  · exact ⟨|round d - d|, abs_pos.2 (sub_ne_zero.2 h), fun m hm => absurd hm (not_lt.2 (by
      rw [abs_sub_comm, abs_sub_comm (m : ℝ)]; exact round_le d m))⟩

lemma exists_sep (T : Finset ℝ) :
    ∃ δ > 0, ∀ d ∈ T, ∀ m : ℤ, |(m : ℝ) - d| < δ → (m : ℝ) = d := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    obtain ⟨δa, hδa, ha'⟩ := sep_one a
    refine ⟨min δ δa, lt_min hδ hδa, fun d hd m hm => ?_⟩
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ha' m (hm.trans_le (min_le_right _ _))
    · exact h d hd m (hm.trans_le (min_le_left _ _))

lemma en (hinj : Function.Injective Q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ s, Equidistribution.IsAccumulationPoint s Q ∧ |Q n - s| < ε := by
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨x, -, hx⟩ := ((Nat.frequently_atTop_iff_infinite.1 hcon).image hinj.injOn
    ).exists_accPt_of_subset_isCompact isCompact_Icc
    (by rintro _ ⟨n, -, rfl⟩; exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have hx' := mem_closure_iff_clusterPt.2 (accPt_principal_iff_clusterPt.1 hx)
  obtain ⟨b, ⟨⟨n, hn, rfl⟩, -⟩, hb⟩ := Metric.mem_closure_iff.1 hx' ε hε
  exact hn ⟨x, closure_mono (Set.sdiff_subset_sdiff_left (Set.image_subset_range Q _)) hx',
    by rw [← Real.dist_eq, dist_comm]; exact hb⟩

lemma tm (n : ℕ) : ∃ m : ℤ, 2 * Q (n + 1) - 3 * Q n = m :=
  ⟨3 * ⌊(3 / 2 : ℝ) ^ n⌋ - 2 * ⌊(3 / 2 : ℝ) ^ (n + 1)⌋, by
    simp only [Q, Int.fract, pow_succ]; push_cast; ring⟩

theorem OMA.solution :
    type_of% @Equidistribution.isAccumulationPoint_three_halves_pow_infinite := by
  by_contra hfin'
  have hfin : {x | Equidistribution.IsAccumulationPoint x Q}.Finite := Set.not_infinite.1 hfin'
  have hinj : Function.Injective Q := Equidistribution.fract_three_halves_pow_injective
  let T : Finset ℝ := (hfin.toFinset ×ˢ hfin.toFinset).image fun p : ℝ × ℝ => 2 * p.2 - 3 * p.1
  obtain ⟨δ, hδ, hsep⟩ := exists_sep T
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (en hinj (δ / 5) (by positivity))
  choose! s hs using hN
  have hrec : ∀ n, N ≤ n → Q (n + 1) - s (n + 1) = 3 / 2 * (Q n - s n) := by
    intro n hn
    obtain ⟨m, hm⟩ := tm n
    have h1 := hs n hn
    have h2 := hs (n + 1) (by omega)
    have hd : 2 * s (n + 1) - 3 * s n ∈ T := Finset.mem_image.2 ⟨(s n, s (n + 1)),
      Finset.mem_product.2 ⟨hfin.mem_toFinset.2 h1.1, hfin.mem_toFinset.2 h2.1⟩, rfl⟩
    have := hsep _ hd m (by
      have t1 := abs_lt.1 h1.2
      have t2 := abs_lt.1 h2.2
      rw [abs_lt]
      constructor <;> linarith)
    linarith
  have hpow : ∀ j : ℕ, Q (N + j) - s (N + j) = (3 / 2) ^ j * (Q N - s N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [← add_assoc, hrec (N + j) (by omega), ih, pow_succ]; ring
  have hzero : Q N - s N = 0 := by
    by_contra hne
    have hpos : 0 < |Q N - s N| := abs_pos.2 hne
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (δ / 5 / |Q N - s N|) (by norm_num : (1 : ℝ) < 3 / 2)
    have h3 := (hs (N + j) (by omega)).2
    rw [hpow j, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (3 / 2) ^ j)] at h3
    rw [div_lt_iff₀ hpos] at hj
    linarith
  have hmem (j : ℕ) : Q (N + j) ∈ {x | Equidistribution.IsAccumulationPoint x Q} := by
    have h := hpow j
    rw [hzero, mul_zero] at h
    rw [show Q (N + j) = s (N + j) by linarith]
    exact (hs (N + j) (by omega)).1
  exact Set.infinite_of_injective_forall_mem (f := fun j : ℕ => Q (N + j))
    (fun a b hab => by have := hinj hab; omega) hmem hfin
