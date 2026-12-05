import OMAStatements.S_arxiv_2011_07582

open OMA.S_arxiv_2011_07582 Finset

private theorem fixed_positions (n M : ℕ) (y : Fin M) (S : Finset (Fin n)) :
    (univ.filter fun f : Fin n → Fin M => fiber f y = S).card =
      (M-1)^(n-S.card) := by
  classical
  let allowed (i : Fin n) : Finset (Fin M) := if i ∈ S then {y} else univ.erase y
  have he : (univ.filter fun f : Fin n → Fin M => fiber f y = S) =
      Fintype.piFinset allowed := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      have hi : i ∈ S ↔ f i = y := by rw [← hf]; simp [fiber]
      by_cases h : i ∈ S
      · simp [allowed, h, hi.mp h]
      · simpa [allowed, h, eq_comm] using mt hi.mpr h
    · intro hf
      ext i
      simp only [fiber, mem_filter, mem_univ, true_and]
      have hm := hf i
      by_cases h : i ∈ S <;> simpa [allowed, h, eq_comm] using hm
  rw [he, Fintype.card_piFinset]
  have hc (i : Fin n) : (allowed i).card = if i ∈ S then 1 else M-1 := by
    by_cases h : i ∈ S <;> simp [allowed, h, card_erase_of_mem]
  simp_rw [hc]
  rw [prod_ite]
  have hnot : (univ.filter fun i : Fin n => i ∉ S) = Sᶜ := by ext i; simp
  rw [hnot, prod_const, prod_const, one_pow, one_mul, Finset.card_compl, Fintype.card_fin]

private theorem fixed_symbol (n M k : ℕ) (y : Fin M) :
    (univ.filter fun f : Fin n → Fin M => (fiber f y).card = k).card =
      n.choose k * (M-1)^(n-k) := by
  classical
  let W := univ.filter fun f : Fin n → Fin M => (fiber f y).card = k
  let T := (univ : Finset (Fin n)).powersetCard k
  have hmap : (W : Set (Fin n → Fin M)).MapsTo (fun f => fiber f y) T := by
    intro f hf
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hf).2⟩
  change W.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ = ∑ S ∈ T, (M-1)^(n-k) := by
      apply sum_congr rfl
      intro S hS
      have hc := (mem_powersetCard.mp hS).2
      have he : W.filter (fun f => fiber f y = S) =
          univ.filter (fun f => fiber f y = S) := by
        ext f
        simp only [W, mem_filter, mem_univ, true_and]
        exact ⟨And.right, fun hf => ⟨hf ▸ hc, hf⟩⟩
      rw [he, fixed_positions, hc]
    _ = _ := by simp [T, card_powersetCard]

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07582.main := by
  intro n M k s hs
  classical
  have htotal : (∑ f : Fin n → Fin M, observed f s k) =
      s.card * (n.choose k * (M-1)^(n-k)) := by
    have hcount (f : Fin n → Fin M) :
        observed f s k = ∑ y ∈ s, if (fiber f y).card = k then 1 else 0 := by
      simp only [observed, Finset.sum_boole, Nat.cast_id]
    simp_rw [hcount]
    rw [sum_comm]
    simp only [Finset.sum_boole, Nat.cast_id, fixed_symbol, sum_const, nsmul_eq_mul]
  rw [htotal]
  push_cast
  have hs' : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  field_simp
