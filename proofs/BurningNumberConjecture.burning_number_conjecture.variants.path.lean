import FormalConjectures.Paper.BurningNumberConjecture

/-! Uses the square-block covering and interval count in jacklarmer’s proof. -/

open SimpleGraph BurningNumberConjecture Finset

theorem OMA.solution : type_of% @BurningNumberConjecture.burning_number_conjecture.variants.path := by
  intro n hn
  let P := pathGraph n
  have hdl (a b : Fin n) : a.1 ≤ b.1 + P.dist a b ∧ b.1 ≤ a.1 + P.dist a b := by
    obtain ⟨p, hp⟩ := (pathGraph_preconnected n a b).exists_walk_length_eq_dist
    rw [← hp]; clear hp
    induction p with | nil => simp | cons h _ ih => have := pathGraph_adj.mp h; simp; omega
  have upper (r : ℕ) (a b : Fin n) (h : a.1 ≤ b.1 + r ∧ b.1 ≤ a.1 + r) : P.dist a b ≤ r := by
    induction r generalizing b with
    | zero => simp [Fin.ext (by omega : a.1 = b.1)]
    | succ r ih =>
      by_cases e : a.1 = b.1
      · simp [Fin.ext e]
      let c : Fin n := ⟨if b < a then b.1 + 1 else b.1 - 1, by split <;> omega⟩
      have adj : P.Adj c b := pathGraph_adj.mpr (by dsimp [c]; split <;> omega)
      have := ih c (by dsimp [c]; split <;> omega)
      have := adj.diff_dist_adj (u := a)
      omega
  let k := ⌈Real.sqrt n⌉₊
  have hc (t : ℕ) : k ≤ t ↔ n ≤ t ^ 2 := by
    rw [Nat.ceil_le, Real.sqrt_le_left t.cast_nonneg]; norm_cast
  have hcov : k ∈ {j | ∃ x : Fin j → Fin n, IsBurningSequence P x} := by
    let c (i : Fin k) : Fin n := ⟨min (i.rev.1 ^ 2 + i.rev.1) (n - 1), by omega⟩
    use c; intro v
    let r : Fin k := ⟨Nat.sqrt v.1, Nat.sqrt_lt'.mpr (v.2.trans_le ((hc k).1 le_rfl))⟩
    refine ⟨r.rev, pathGraph_preconnected n _ _, ?_⟩
    have : r.1 ^ 2 ≤ v.1 := Nat.sqrt_le' _
    have : v.1 ≤ r.1 ^ 2 + 2 * r.1 := by have := Nat.lt_succ_sqrt' v.1; dsimp [r]; nlinarith
    have : (c r.rev).1 = min (r.1 ^ 2 + r.1) (n - 1) := by simp [c]
    have := upper r (c r.rev) v (by omega)
    have := Fin.val_rev r; omega
  refine le_antisymm (Nat.sInf_le hcov) ((hc _).2 ?_)
  let m := burningNumber P
  obtain ⟨x, hx⟩ : ∃ x : Fin m → Fin n, IsBurningSequence P x := Nat.sInf_mem ⟨k, hcov⟩
  let I (r : Fin m) := Icc ((x r.rev).1 - r.1) ((x r.rev).1 + r.1)
  have hsub : range n ⊆ univ.biUnion I := fun v hv => by
    rw [mem_range] at hv
    obtain ⟨i, _, hi⟩ := hx ⟨v, hv⟩
    have h := hdl (x i) ⟨v, hv⟩; dsimp at h; have := Fin.val_rev i
    exact mem_biUnion.mpr ⟨i.rev, mem_univ _, by simp [I]; omega⟩
  have hsum (t : ℕ) : ∑ j : Fin t, (2 * j.1 + 1) = t ^ 2 := by
    induction t <;> simp_all [Fin.sum_univ_castSucc]; ring
  exact (card_range n ▸ card_le_card hsub).trans <| card_biUnion_le.trans <|
    (sum_le_sum fun r _ => by simp [I]; omega).trans (hsum m).le
