import OMAStatements.S_arxiv_2112_05316

/-! Source: https://arxiv.org/abs/2112.05316, Section 3. -/

namespace OMA.P_arxiv_2112_05316

open OMA.S_arxiv_2112_05316
open scoped BigOperators

private theorem spare (x y z : Color) :
    ∃ d : Color, d ≠ x ∧ d ≠ y ∧ d ≠ z :=
  (by decide : ∀ x y z : Color, ∃ d : Color, d ≠ x ∧ d ≠ y ∧ d ≠ z) x y z

private theorem twoSpare {x y z : Color} (h : x = y ∨ x = z ∨ y = z) :
    ∃ d e : Color, (d ≠ x ∧ d ≠ y ∧ d ≠ z) ∧ (e ≠ x ∧ e ≠ y ∧ e ≠ z) ∧ d ≠ e :=
  (by decide : ∀ x y z : Color, x = y ∨ x = z ∨ y = z →
    ∃ d e : Color, (d ≠ x ∧ d ≠ y ∧ d ≠ z) ∧
    (e ≠ x ∧ e ≠ y ∧ e ≠ z) ∧ d ≠ e) x y z h

private theorem extendTriangle (s : BaseMatching) (e : Edge) (w v u : Color)
    (hv : v ≠ w) (hu : u ≠ w) (huv : u ≠ s e v) :
    ∃ c ∈ baseColorings s, c.1 = w ∧ c.2.1 e.1 = v ∧ c.2.2 e.2 = u := by
  classical
  have hV (i : Fin 2) : ∃ x : Color, x ≠ w ∧ u ≠ s (i, e.2) x ∧ (i = e.1 → x = v) := by
    by_cases h : i = e.1
    · subst i
      exact ⟨v, hv, huv, fun _ => rfl⟩
    · obtain ⟨x, hx, hx', _⟩ := spare w ((s (i, e.2)).symm u) w
      refine ⟨x, hx, ?_, fun hi => (h hi).elim⟩
      intro heq
      exact hx' (by simpa using congrArg (s (i, e.2)).symm heq.symm)
  choose V hVw hVu hVe using hV
  have hU (j : Fin 3) : ∃ y : Color,
      y ≠ w ∧ (∀ i, y ≠ s (i, j) (V i)) ∧ (j = e.2 → y = u) := by
    by_cases h : j = e.2
    · subst j
      exact ⟨u, hu, hVu, fun _ => rfl⟩
    · obtain ⟨y, hy, hy₀, hy₁⟩ := spare w (s (0, j) (V 0)) (s (1, j) (V 1))
      refine ⟨y, hy, ?_, fun hj => (h hj).elim⟩
      intro i
      fin_cases i
      · exact hy₀
      · exact hy₁
  choose U hUw hUV hUe using hU
  refine ⟨(w, V, U), ?_, rfl, hVe _ rfl, hUe _ rfl⟩
  simp only [baseColorings, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hVw, hUw, fun ij => hUV ij.2 ij.1⟩

private theorem twistedTriangle (s b₀ b₁ b₂ : Equiv.Perm Color)
    (hs : s ≠ Equiv.refl Color) :
    ∃ w v u : Color, v ≠ w ∧ u ≠ w ∧ u ≠ s v ∧
      (b₀ w = b₁ v ∨ b₀ w = b₂ u ∨ b₁ v = b₂ u) := by
  classical
  by_cases h₁ : b₀ = b₁
  · by_cases h₂ : b₀ = b₂
    · subst b₁
      subst b₂
      obtain ⟨v, hv⟩ : ∃ v : Color, s v ≠ v := by
        by_contra! h
        exact hs (Equiv.ext h)
      obtain ⟨w, hw, _, _⟩ := spare v v v
      exact ⟨w, v, v, Ne.symm hw, Ne.symm hw, Ne.symm hv, Or.inr (Or.inr rfl)⟩
    · obtain ⟨w, hw⟩ : ∃ w : Color, b₀ w ≠ b₂ w := by
        by_contra! h
        exact h₂ (Equiv.ext h)
      let u := b₂.symm (b₀ w)
      have hu : b₂ u = b₀ w := Equiv.apply_symm_apply b₂ _
      obtain ⟨v, hv, hv', _⟩ := spare w (s.symm u) w
      refine ⟨w, v, u, hv, ?_, ?_, Or.inr (Or.inl hu.symm)⟩
      · intro heq
        exact hw (by simpa [heq] using hu.symm)
      · intro heq
        exact hv' (by simpa using congrArg s.symm heq.symm)
  · obtain ⟨w, hw⟩ : ∃ w : Color, b₀ w ≠ b₁ w := by
      by_contra! h
      exact h₁ (Equiv.ext h)
    let v := b₁.symm (b₀ w)
    have hv : b₁ v = b₀ w := Equiv.apply_symm_apply b₁ _
    obtain ⟨u, hu, huv, _⟩ := spare w (s v) w
    refine ⟨w, v, u, ?_, hu, huv, Or.inl hv.symm⟩
    intro heq
    exact hw (by simpa [heq] using hv.symm)

private theorem extensionPos (a : AddedMatching) (e : Edge) (c : BaseColoring) :
    0 < (extensionColors a e c).card := by
  obtain ⟨d, hd⟩ := spare (a e 0 c.1) (a e 1 (c.2.1 e.1)) (a e 2 (c.2.2 e.2))
  exact Finset.card_pos.mpr ⟨d, by simpa [extensionColors] using hd⟩

private theorem extensionLarge (a : AddedMatching) (e : Edge) (c : BaseColoring)
    (h : a e 0 c.1 = a e 1 (c.2.1 e.1) ∨ a e 0 c.1 = a e 2 (c.2.2 e.2) ∨
      a e 1 (c.2.1 e.1) = a e 2 (c.2.2 e.2)) :
    1 < (extensionColors a e c).card := by
  obtain ⟨d, f, hd, hf, hdf⟩ := twoSpare h
  exact Finset.one_lt_card.mpr ⟨d, by simpa [extensionColors] using hd,
    f, by simpa [extensionColors] using hf, hdf⟩

private def canonical : BaseMatching := fun _ => Equiv.refl Color

private def shifted : BaseMatching := fun e =>
  if e.1 = 0 then (Equiv.addRight (Fin.castLE (by decide : 3 ≤ 4) e.2)) else Equiv.refl Color

private theorem coverCountAsSum (s : BaseMatching) (a : AddedMatching) :
    coverCount 0 s a = (baseColorings s).card := by
  have h : stages 0 = ∅ := by ext; simp [stages]
  simp [coverCount, h]

private theorem initialBound : dpColorCount 0 ≤ 104 := by
  apply le_trans (Nat.sInf_le (Set.mem_range_self (shifted, fun _ _ => Equiv.refl Color)))
  rw [coverCountAsSum]
  exact (by decide +kernel : (baseColorings shifted).card ≤ 104)

private theorem stageSix (s : BaseMatching) (a : AddedMatching) :
    dpColorCount 0 < coverCount 6 s a := by
  classical
  have hpos (c : BaseColoring) : 0 < ∏ e ∈ stages 6, (extensionColors a e c).card :=
    Finset.prod_pos fun e _ => extensionPos a e c
  by_cases hs : s = canonical
  · subst s
    have hcard : (baseColorings canonical).card = 120 := by decide +kernel
    apply lt_of_lt_of_le (b := (baseColorings canonical).card)
    · rw [hcard]
      exact lt_of_le_of_lt initialBound (by decide)
    · have hsum : (∑ _ ∈ baseColorings canonical, (1 : ℕ)) ≤ coverCount 6 canonical a :=
        Finset.sum_le_sum fun c _ => Nat.succ_le_of_lt (hpos c)
      rwa [Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at hsum
  · obtain ⟨e, he⟩ : ∃ e, s e ≠ Equiv.refl Color := by
      by_contra! hall
      exact hs (funext hall)
    obtain ⟨w, v, u, hv, hu, huv, htwist⟩ := twistedTriangle (s e) (a e 0) (a e 1) (a e 2) he
    obtain ⟨c, hc, hwc, hvc, huc⟩ := extendTriangle s e w v u hv hu huv
    have he₆ : e ∈ stages 6 := by
      obtain ⟨i, j⟩ := e
      simp only [stages, Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.isLt
      have := j.isLt
      omega
    have hci : 1 < (extensionColors a e c).card := by
      apply extensionLarge
      rw [hwc, hvc, huc]
      exact htwist
    have hstrict : 1 < ∏ j ∈ stages 6, (extensionColors a j c).card := by
      refine hci.trans_le (Finset.single_le_prod' (f := fun j => (extensionColors a j c).card)
        (fun j _ => ?_) he₆)
      exact Nat.succ_le_of_lt (extensionPos a j c)
    have hsum : (baseColorings s).card < coverCount 6 s a := by
      have ht : (∑ _ ∈ baseColorings s, (1 : ℕ)) < coverCount 6 s a :=
        Finset.sum_lt_sum (fun x _ => Nat.succ_le_of_lt (hpos x)) ⟨c, hc, hstrict⟩
      rwa [Finset.sum_const, nsmul_eq_mul, Nat.mul_one] at ht
    refine lt_of_le_of_lt ?_ hsum
    have h := Nat.sInf_le (Set.mem_range_self (s, a) :
      coverCount 0 s a ∈ Set.range fun p : BaseMatching × AddedMatching => coverCount 0 p.1 p.2)
    simpa [dpColorCount, coverCountAsSum] using h

private theorem main : ∃ k : Fin 6, dpColorCount k.val < dpColorCount (k.val + 1) := by
  have hmin : dpColorCount 6 ∈ Set.range
      (fun p : BaseMatching × AddedMatching => coverCount 6 p.1 p.2) :=
    Nat.sInf_mem (Set.range_nonempty _)
  obtain ⟨⟨s, a⟩, hsa⟩ := hmin
  have hl : dpColorCount 0 < dpColorCount 6 := by
    change coverCount 6 s a = dpColorCount 6 at hsa
    rw [← hsa]
    exact stageSix s a
  by_contra! hn
  have hle (k : ℕ) (hk : k ≤ 6) : dpColorCount k ≤ dpColorCount 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact (hn ⟨k, hk⟩).trans (ih (by omega))
  exact (not_le_of_gt hl) (hle 6 le_rfl)

end OMA.P_arxiv_2112_05316

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_05316.main :=
  OMA.P_arxiv_2112_05316.main
