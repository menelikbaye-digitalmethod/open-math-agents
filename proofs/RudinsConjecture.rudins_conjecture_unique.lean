import FormalConjectures.Wikipedia.RudinsConjecture

/-! Disproof of `RudinsConjecture.rudins_conjecture_unique` via the progression `(120, 49)` achieving `Q 6 120 49 = 4`. -/

open RudinsConjecture Finset

theorem OMA.disproof : ¬ (type_of% @RudinsConjecture.rudins_conjecture_unique) := by
  intro hu; classical
  have hQ (q a) : Q 6 q a = ((range 6).filter (IsSquare <| q * · + a)).card := by
    rw [Q, ← Set.ncard_coe_finset]; congr 1; ext; simp
  have h1 : IsNontrivial 120 49 := by unfold IsNontrivial; decide +kernel
  have h4 : Q 6 120 49 = 4 := by rw [hQ]; decide +kernel
  let S := {m | ∃ q a, IsNontrivial q a ∧ Q 6 q a = m}
  have hb : BddAbove S :=
    ⟨6, by rintro _ ⟨q, a, -, rfl⟩; rw [hQ]; exact (card_filter_le ..).trans_eq (card_range 6)⟩
  obtain ⟨q, a, hqa, hm⟩ := Nat.sSup_mem (⟨4, 120, 49, h1, h4⟩ : S.Nonempty) hb
  have hq := hu 6 (by decide) q a hqa hm
  have hle : Q 6 24 a ≤ 4 := by
    rw [hQ]; by_cases ha : a < 144
    · interval_cases a <;> decide +kernel
    · have ns {b} (hb : 144 ≤ b) : ¬(IsSquare b ∧ IsSquare (b + 24)) := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have : 12 ≤ x := by nlinarith
        have : x + 1 ≤ y := by nlinarith
        nlinarith [sq_nonneg ((y : ℤ) - x - 1)]
      have ex (k : ℕ) : ∃ i ∈ Ico k (k + 2), ¬IsSquare (24 * i + a) :=
        if h : IsSquare (24 * k + a) then ⟨k + 1, by simp, fun h' =>
          ns (by omega) ⟨h, by rwa [show 24 * k + a + 24 = 24 * (k + 1) + a by omega]⟩⟩
        else ⟨k, by simp, h⟩
      obtain ⟨i, hi, hni⟩ := ex 0; obtain ⟨j, hj, hnj⟩ := ex 2
      simp only [mem_Ico] at hi hj
      refine (card_le_card (t := ((range 6).erase i).erase j) fun n hn => ?_).trans ?_
      · simp only [mem_filter, mem_range, mem_erase] at hn ⊢
        exact ⟨fun e => hnj (e ▸ hn.2), fun e => hni (e ▸ hn.2), hn.1⟩
      · rw [card_erase_of_mem (by simp; omega), card_erase_of_mem (mem_range.2 (by omega))]; decide
  have hlo : 4 ≤ Qmax 6 := le_csSup hb ⟨120, 49, h1, h4⟩
  have := hu 6 (by decide) 120 49 h1 (by change Q 6 q a = Qmax 6 at hm; rw [← hm, hq] at hlo ⊢; omega)
  omega
