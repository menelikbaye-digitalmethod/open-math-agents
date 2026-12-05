import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.R1
-- Credit: @ancientastronauttheorist
-- Architecture: Corollary 1.2 of [Smith2025] (BSD for the twist family implies Goldfeld), with only the
-- parity part of BSD kept as the open hypothesis.
-- H1 (theorem, Smith 2025 Thm 1.1 + rank ≤ 2^∞-Selmer corank): twists of rank ≥ 2 have density 0,
--     uniformly in the rank (the catalogue variant two_le is the same statement one rank at a time).
-- H2 (open): analytic parity conjecture for every twist: some meromorphic continuation of L(E^d, s) has
--     natural order at s = 1 of the same parity as the Mordell-Weil rank.
-- H3 (theorem, modularity + functional equation + root numbers in twist families): for b = 0, 1 the twists
--     all of whose continuations have order ≡ b mod 2 at s = 1 have density 1/2.
-- main: counting. Parity sends the order-parity-b set into {rank = b} ∪ {rank ≥ 2}; the two rank sets are
--     disjoint inside the index set; squeeze.

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve

def H1 : Prop :=
  ∀ E : EllipticCurveRank.RatEllipticCurve,
    Filter.Tendsto
      (fun H : ℕ ↦ ({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H | 2 ≤ E.twistRank d}.ncard /
        (EllipticCurveRank.RatEllipticCurve.twistIndexLE H).ncard : ℝ))
      Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ (E : EllipticCurveRank.RatEllipticCurve) (d : ℤ), d ≠ 0 →
    ∃ (L : ℂ → ℂ) (a : ℕ),
      (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) ∧
      meromorphicOrderAt L 1 = a ∧ a % 2 = E.twistRank d % 2

def H3 : Prop :=
  ∀ (E : EllipticCurveRank.RatEllipticCurve) (b : ℕ), b < 2 →
    Filter.Tendsto
      (fun H : ℕ ↦ ({d ∈ EllipticCurveRank.RatEllipticCurve.twistIndexLE H |
          ∀ L : ℂ → ℂ,
            (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) →
            ∃ k : ℕ, meromorphicOrderAt L 1 = ((2 * k + b : ℕ) : WithTop ℤ)}.ncard /
        (EllipticCurveRank.RatEllipticCurve.twistIndexLE H).ncard : ℝ))
      Filter.atTop (nhds (1 / 2))

lemma finite_twistIndexLE (H : ℕ) : (twistIndexLE H).Finite :=
  (Set.finite_Icc (-(H : ℤ)) H).subset fun d hd ↦ by
    have := hd.2
    exact abs_le.1 this

/-- Parity (H2) puts the order-parity-`b` twists inside `{rank = b} ∪ {rank ≥ 2}`. -/
lemma ncard_parity_le (h2 : H2) (E : RatEllipticCurve) (b : ℕ) (hb : b < 2) (H : ℕ) :
    {d ∈ twistIndexLE H | ∀ L : ℂ → ℂ,
        (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) →
        ∃ k : ℕ, meromorphicOrderAt L 1 = ((2 * k + b : ℕ) : WithTop ℤ)}.ncard ≤
      {d ∈ twistIndexLE H | E.twistRank d = b}.ncard +
        {d ∈ twistIndexLE H | 2 ≤ E.twistRank d}.ncard := by
  refine le_trans (Set.ncard_le_ncard ?_ ?_) (Set.ncard_union_le _ _)
  · rintro d ⟨hdT, hd⟩
    obtain ⟨L, a, hL, ha, hpar⟩ := h2 E d hdT.1
    obtain ⟨k, hk⟩ := hd L hL
    have hak : a = 2 * k + b := by
      have := ha.symm.trans hk
      exact_mod_cast this
    by_cases h : E.twistRank d = b
    · exact Or.inl ⟨hdT, h⟩
    · refine Or.inr ⟨hdT, ?_⟩
      omega
  · exact ((finite_twistIndexLE H).subset fun d hd ↦ hd.1).union
      ((finite_twistIndexLE H).subset fun d hd ↦ hd.1)

/-- The rank-0 and rank-1 twists are disjoint subsets of the index set. -/
lemma ncard_rank_zero_add_one_le (E : RatEllipticCurve) (H : ℕ) :
    {d ∈ twistIndexLE H | E.twistRank d = 0}.ncard +
      {d ∈ twistIndexLE H | E.twistRank d = 1}.ncard ≤ (twistIndexLE H).ncard := by
  have hs : {d ∈ twistIndexLE H | E.twistRank d = 0}.Finite :=
    (finite_twistIndexLE H).subset fun d hd ↦ hd.1
  have ht : {d ∈ twistIndexLE H | E.twistRank d = 1}.Finite :=
    (finite_twistIndexLE H).subset fun d hd ↦ hd.1
  have hdis : Disjoint {d ∈ twistIndexLE H | E.twistRank d = 0}
      {d ∈ twistIndexLE H | E.twistRank d = 1} :=
    Set.disjoint_left.2 fun d h0 h1 ↦ by
      have a := h0.2
      have b := h1.2
      omega
  rw [← Set.ncard_union_eq hdis hs ht]
  exact Set.ncard_le_ncard (fun d hd ↦ hd.elim (fun h ↦ h.1) (fun h ↦ h.1)) (finite_twistIndexLE H)

theorem main : H1 → H2 → H3 → type_of% @EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture := by
  intro h1 h2 h3 E r hr
  have hr2 : r < 2 := by omega
  have hr2c : 1 - r < 2 := by omega
  have hA := h3 E r hr2
  have hB := h3 E (1 - r) hr2c
  have hG := h1 E
  have lower := hA.sub hG
  have upper := (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop (α := ℕ))).sub (hB.sub hG)
  have e1 : (1 / 2 - 0 : ℝ) = 1 / 2 := by norm_num
  have e2 : (1 - (1 / 2 - 0) : ℝ) = 1 / 2 := by norm_num
  rw [e1] at lower
  rw [e2] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower upper (fun H ↦ ?_) (fun H ↦ ?_)
  · have key := ncard_parity_le h2 E r hr2 H
    have key' : (({d ∈ twistIndexLE H | ∀ L : ℂ → ℂ,
        (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) →
        ∃ k : ℕ, meromorphicOrderAt L 1 = ((2 * k + r : ℕ) : WithTop ℤ)}.ncard : ℕ) : ℝ) ≤
      ({d ∈ twistIndexLE H | E.twistRank d = r}.ncard : ℝ) +
        ({d ∈ twistIndexLE H | 2 ≤ E.twistRank d}.ncard : ℝ) := by exact_mod_cast key
    beta_reduce
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · have key := ncard_parity_le h2 E (1 - r) hr2c H
    have key' : (({d ∈ twistIndexLE H | ∀ L : ℂ → ℂ,
        (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = (E.quadraticTwist d).LSeries s) →
        ∃ k : ℕ, meromorphicOrderAt L 1 = ((2 * k + (1 - r) : ℕ) : WithTop ℤ)}.ncard : ℕ) : ℝ) ≤
      ({d ∈ twistIndexLE H | E.twistRank d = 1 - r}.ncard : ℝ) +
        ({d ∈ twistIndexLE H | 2 ≤ E.twistRank d}.ncard : ℝ) := by exact_mod_cast key
    have sum := ncard_rank_zero_add_one_le E H
    have sum' : ({d ∈ twistIndexLE H | E.twistRank d = r}.ncard : ℝ) +
        ({d ∈ twistIndexLE H | E.twistRank d = 1 - r}.ncard : ℝ) ≤ ((twistIndexLE H).ncard : ℝ) := by
      rcases hr with rfl | rfl
      · exact_mod_cast sum
      · rw [add_comm]; exact_mod_cast sum
    beta_reduce
    set t : ℝ := ((twistIndexLE H).ncard : ℝ) with ht
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    rcases ht0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [← sub_div, le_sub_iff_add_le, ← add_div, div_le_one hpos]
      linarith

end OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1
