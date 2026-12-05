import FormalConjectures.ErdosProblems.«501»

/-! Finite independent sets, following @Genbox (#711) and @joshuadc11 (#14696). -/

open Set MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @Erdos501.erdos_501.variants.erdosHajnal_finite := by
  intro n A hBnd hMeas
  let B (t : ℝ) (m : ℕ) : Set ℝ := {x | t < x ∧ x < m ∧ ∀ z ∈ A x, z < m}
  have monoB t : Monotone (B t) := fun i j hij x hx =>
    have h : (i : ℝ) ≤ j := Nat.mono_cast hij
    ⟨hx.1, hx.2.1.trans_le h, fun z hz => (hx.2.2 z hz).trans_le h⟩
  have unionB t : (⋃ m, B t m) = Ioi t := ext fun x =>
    ⟨fun hx => (mem_iUnion.1 hx).choose_spec.1, fun hx => by
      obtain ⟨R, hR⟩ := (hBnd x).bddAbove
      obtain ⟨m, hm⟩ := exists_nat_gt (max x R)
      exact mem_iUnion.2 ⟨m, hx, (le_max_left x R).trans_lt hm, fun z hz =>
        (hR hz).trans_lt
          ((le_max_right x R).trans_lt hm)⟩⟩
  have above (k : ℕ) (t : ℝ) : ∃ X : Finset ℝ, X.card = k ∧
      (∀ x ∈ X, t < x) ∧ (X : Set ℝ).Pairwise fun x y => x ∉ A y := by
    induction k generalizing t with
    | zero => exact ⟨∅, by simp⟩
    | succ k ih =>
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (k : ℝ≥0∞) < volume (B t m) := by
        apply lt_iSup_iff.1
        rw [← (monoB t).measure_iUnion, unionB, Real.volume_Ioi]
        simp
      obtain ⟨Y, hYc, hYa, hYi⟩ := ih m
      have hU : volume (⋃ y ∈ Y, A y) ≤ k := (measure_biUnion_finset_le Y A).trans <|
        (Finset.sum_le_sum fun y _ => (hMeas y).le).trans_eq (by simp [hYc])
      obtain ⟨x, hx, hxA⟩ := not_subset.1 fun hSub => hm.not_ge ((measure_mono hSub).trans hU)
      refine ⟨insert x Y, by rw [Finset.card_insert_of_notMem fun h => (hYa x h).asymm hx.2.1, hYc], (Finset.forall_mem_insert ..).2 ⟨hx.1, fun z hz => hx.1.trans (hx.2.1.trans (hYa z hz))⟩, ?_⟩
      rw [Finset.coe_insert, pairwise_insert]
      exact ⟨hYi, fun y hy _ => ⟨fun hxy => hxA (mem_iUnion₂.2 ⟨y, hy, hxy⟩),
        fun hyx => (hYa y hy).asymm (hx.2.2 y hyx)⟩⟩
  exact (above n 0).imp fun X h => ⟨h.1.ge, h.2.2⟩
