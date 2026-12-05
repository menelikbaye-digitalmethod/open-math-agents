import OMAStatements.S_arxiv_2209_08507

namespace OMA.P_arxiv_2209_08507

open OMA.S_arxiv_2209_08507

variable {α : Type}

/-- Square-freeness by indices: no block of length `l` starting at `s` is repeated
immediately after itself. -/
def SFi (w : List α) : Prop :=
  ∀ s l : ℕ, 0 < l → s + 2 * l ≤ w.length → ¬ ∀ i < l, w[s + i]? = w[s + l + i]?

lemma sf_of_sfi {w : List α} (h : SFi w) : SquareFree w := by
  rintro ⟨u, x, v, hx, rfl⟩
  have hl : 0 < x.length := List.length_pos_iff.mpr hx
  refine h u.length x.length hl (by simp; omega) ?_
  intro i hi
  have e1 : (u ++ (x ++ (x ++ v)))[u.length + i]? = x[i]? := by
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  have e2 : (u ++ (x ++ (x ++ v)))[u.length + x.length + i]? = x[i]? := by
    rw [List.getElem?_append_right (by omega),
      show u.length + x.length + i - u.length = x.length + i by omega,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  simp only [List.append_assoc]
  rw [e1, e2]

lemma sfi_of_sf {w : List α} (h : SquareFree w) : SFi w := by
  intro s l hl hlen hsq
  apply h
  refine ⟨w.take s, (w.drop s).take l, w.drop (s + 2 * l), ?_, ?_⟩
  · rw [← List.length_pos_iff]; simp; try omega
  · have e1 : (w.drop s).take l = (w.drop (s + l)).take l := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_take, List.getElem?_take, List.getElem?_drop, List.getElem?_drop]
      split_ifs with hi
      · rw [hsq i hi]
      · rfl
    have e2 : w = w.take s ++ (w.drop s).take l ++ (w.drop (s + l)).take l ++
        w.drop (s + 2 * l) := by
      conv_lhs => rw [← List.take_append_drop s w]
      rw [List.append_assoc, List.append_assoc]
      congr 1
      conv_lhs => rw [← List.take_append_drop l (w.drop s)]
      congr 1
      rw [List.drop_drop]
      conv_lhs => rw [← List.take_append_drop l (w.drop (s + l))]
      rw [List.drop_drop]
      congr 2; omega
    conv_lhs => rw [e2]
    rw [← e1]

lemma sf_iff (w : List α) : SquareFree w ↔ SFi w := ⟨sfi_of_sf, sf_of_sfi⟩

/-- The core of the proof: inserting the letter `W[j+1]` just before position `j`
of a steady word gives a square-free word. -/
lemma core (W : List α) (j : ℕ) (hj : j + 2 ≤ W.length) (c : α) (hc : W[j + 1]? = some c)
    (hst : Steady W) : SquareFree (W.take j ++ c :: W.drop j) := by
  set n := W.length with hn
  have sfW := sfi_of_sf hst.1
  have sfE : ∀ k < n, ∀ s l : ℕ, 0 < l → s + 2 * l ≤ n - 1 →
      ¬ ∀ i < l, (if s + i < k then W[s + i]? else W[s + i + 1]?) =
        (if s + l + i < k then W[s + l + i]? else W[s + l + i + 1]?) := by
    intro k hk s l hl hlen hsq
    have := sfi_of_sf (hst.2 k hk) s l hl (by rw [List.length_eraseIdx, if_pos hk]; omega)
    apply this
    intro i hi
    rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx]
    exact hsq i hi
  have nobb : ∀ i, i + 1 < n → W[i]? ≠ W[i + 1]? := by
    intro i hi he
    exact sfW i 1 (by omega) (by omega) (fun t ht => by
      rw [show t = 0 by omega]; simpa using he)
  have noxyx : ∀ i, i + 2 < n → W[i]? ≠ W[i + 2]? := by
    intro i hi he
    refine sfE (i + 1) (by omega) i 1 (by omega) (by omega) (fun t ht => ?_)
    rw [show t = 0 by omega, if_pos (by omega), if_neg (by omega)]
    simpa using he
  set Z := W.take j ++ c :: W.drop j with hZ
  have hlenZ : Z.length = n + 1 := by simp [hZ]; omega
  have zl : ∀ i, i < j → Z[i]? = W[i]? := by
    intro i hi
    rw [hZ, List.getElem?_append_left (by simp; try omega), List.getElem?_take, if_pos hi]
  have ze : Z[j]? = W[j + 1]? := by
    rw [hc, hZ, List.getElem?_append_right (by simp), List.length_take,
      show j - min j W.length = 0 by omega, List.getElem?_cons_zero]
  have ze' : ∀ i, i = j → Z[i]? = W[j + 1]? := fun i hi => hi ▸ ze
  have zg : ∀ i, j < i → Z[i]? = W[i - 1]? := by
    intro i hi
    rw [hZ, List.getElem?_append_right (by simp; try omega)]
    simp only [List.length_take]
    rw [show i - min j n = (i - 1 - j) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_drop]
    congr 1; omega
  have key : ∀ a b : ℕ, a = b → W[a]? = W[b]? := fun a b h => by rw [h]
  have noxyx' : ∀ a b, b = a + 2 → b < n → W[a]? = W[b]? → False :=
    fun a b hb hbn he => noxyx a (by omega) (he.trans (key _ _ hb))
  rw [sf_iff]
  intro s l hl hlen hsq
  rw [hlenZ] at hlen
  -- Case: the square lies after the inserted letter.
  by_cases h0 : j < s
  · refine sfW (s - 1) l hl (by omega) (fun i hi => ?_)
    have := hsq i hi
    simp (disch := omega) only [zl, ze', zg] at this
    exact (key _ _ (by omega)).trans (this.trans (key _ _ (by omega)))
  -- Case: the square lies before the inserted letter.
  by_cases h00 : s + 2 * l ≤ j
  · refine sfW s l hl (by omega) (fun i hi => ?_)
    have := hsq i hi
    simp (disch := omega) only [zl, ze', zg] at this
    exact this
  by_cases h1 : s = j
  · subst h1
    by_cases hl1 : l = 1
    · subst hl1
      have := hsq 0 (by omega)
      simp (disch := omega) only [zl, ze', zg] at this
      exact nobb s (by omega) ((key _ _ (by omega)).trans (this.symm.trans (key _ _ (by omega))))
    by_cases hl2 : l = 2
    · subst hl2
      have := hsq 1 (by omega)
      simp (disch := omega) only [zl, ze', zg] at this
      exact noxyx' s (s + 2) rfl (by omega)
        ((key _ _ (by omega)).trans (this.trans (key _ _ (by omega))))
    · have h0' := hsq 0 (by omega)
      have h2' := hsq 2 (by omega)
      simp (disch := omega) only [zl, ze', zg] at h0'
      simp (disch := omega) only [zl, ze', zg] at h2'
      exact noxyx' (s + l - 1) (s + l + 1) (by omega) (by omega)
        ((key _ _ (by omega)).trans (h0'.symm.trans ((key _ _ (by omega)).trans
          (h2'.trans (key _ _ (by omega))))))
  -- Now s < j ≤ s + 2 l - 1.
  have hsj : s < j := by omega
  by_cases hA : s + 2 * l - 1 = j
  · by_cases hl1 : l = 1
    · subst hl1
      have := hsq 0 (by omega)
      simp (disch := omega) only [zl, ze', zg] at this
      exact noxyx' s (s + 2) rfl (by omega) (this.trans (key _ _ (by omega)))
    · refine sfE (s + l - 1) (by omega) s (l - 1) (by omega) (by omega) (fun i hi => ?_)
      rw [if_pos (by omega), if_neg (by omega)]
      have := hsq i (by omega)
      simp (disch := omega) only [zl, ze', zg] at this
      exact this.trans (key _ _ (by omega))
  by_cases hB : s + 2 * l - 1 = j + 1
  · refine sfE (s + l - 2) (by omega) s (l - 1) (by omega) (by omega) (fun i hi => ?_)
    rw [if_neg (show ¬ (s + (l - 1) + i < s + l - 2) by omega)]
    by_cases hi2 : i < l - 2
    · rw [if_pos (by omega)]
      have := hsq i (by omega)
      simp (disch := omega) only [zl, ze', zg] at this
      exact this.trans (key _ _ (by omega))
    · rw [if_neg (by omega)]
      have := hsq (l - 1) (by omega)
      simp (disch := omega) only [zl, ze', zg] at this
      exact (key _ _ (by omega)).trans (this.trans (key _ _ (by omega)))
  -- The square contains the whole factor c b c.
  by_cases hC1 : j + 3 ≤ s + l
  · have ha := hsq (j - s) (by omega)
    have hb := hsq (j - s + 2) (by omega)
    simp (disch := omega) only [zl, ze', zg] at ha
    simp (disch := omega) only [zl, ze', zg] at hb
    exact noxyx' (j + l - 1) (j + l + 1) (by omega) (by omega)
      ((key _ _ (by omega)).trans (ha.symm.trans ((key _ _ (by omega)).trans
        (hb.trans (key _ _ (by omega))))))
  by_cases hC2 : s + l ≤ j
  · have ha := hsq (j - s - l) (by omega)
    have hb := hsq (j - s - l + 2) (by omega)
    simp (disch := omega) only [zl, ze', zg] at ha
    simp (disch := omega) only [zl, ze', zg] at hb
    exact noxyx' (j - l) (j - l + 2) rfl (by omega)
      ((key _ _ (by omega)).trans (ha.trans ((key _ _ (by omega)).trans
        (hb.symm.trans (key _ _ (by omega))))))
  by_cases hC3 : s + l = j + 1
  · refine sfW s (l - 1) (by omega) (by omega) (fun i hi => ?_)
    have := hsq i (by omega)
    simp (disch := omega) only [zl, ze', zg] at this
    exact this.trans (key _ _ (by omega))
  · refine sfE j (by omega) s (l - 2) (by omega) (by omega) (fun i hi => ?_)
    rw [if_pos (by omega), if_neg (by omega)]
    have := hsq i (by omega)
    simp (disch := omega) only [zl, ze', zg] at this
    exact this.trans (key _ _ (by omega))

lemma sf_reverse {w : List α} (h : SquareFree w) : SquareFree w.reverse := by
  rintro ⟨u, x, v, hx, he⟩
  apply h
  refine ⟨v.reverse, x.reverse, u.reverse, by simpa using hx, ?_⟩
  have := congrArg List.reverse he
  simpa [List.reverse_append, List.append_assoc] using this

lemma eraseIdx_reverse (w : List α) (k : ℕ) (hk : k < w.length) :
    w.reverse.eraseIdx k = (w.eraseIdx (w.length - 1 - k)).reverse := by
  apply List.ext_getElem?
  intro i
  have hlen : (w.eraseIdx (w.length - 1 - k)).length = w.length - 1 := by
    rw [List.length_eraseIdx, if_pos (by omega)]
  rw [List.getElem?_eraseIdx]
  by_cases hi : i < w.length - 1
  · rw [show (w.eraseIdx (w.length - 1 - k)).reverse[i]? =
        (w.eraseIdx (w.length - 1 - k))[w.length - 1 - 1 - i]? from by
          rw [List.getElem?_reverse (by omega), hlen], List.getElem?_eraseIdx]
    by_cases hik : i < k
    · rw [if_pos hik, if_neg (by omega), List.getElem?_reverse (by omega)]
      congr 1; omega
    · rw [if_neg hik, if_pos (by omega), List.getElem?_reverse (by omega)]
      congr 1; omega
  · rw [if_neg (by omega), List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by simp [hlen]; omega)]

lemma steady_reverse {w : List α} (h : Steady w) : Steady w.reverse := by
  refine ⟨sf_reverse h.1, fun k hk => ?_⟩
  rw [List.length_reverse] at hk
  rw [eraseIdx_reverse w k hk]
  exact sf_reverse (h.2 _ (by omega))

lemma insert_reverse (w : List α) (i : ℕ) (hi : i ≤ w.length) (x : α) :
    (w.take i ++ x :: w.drop i).reverse =
      w.reverse.take (w.length - i) ++ x :: w.reverse.drop (w.length - i) := by
  rw [List.take_reverse, List.drop_reverse, show w.length - (w.length - i) = i by omega]
  simp

lemma sf_small (z : List α) (hz : z.length ≤ 3)
    (hadj : ∀ i, i + 1 < z.length → z[i]? ≠ z[i + 1]?) : SquareFree z := by
  rw [sf_iff]
  intro s l hl hlen hsq
  have hl1 : l = 1 := by omega
  subst hl1
  exact hadj s (by omega) (hsq 0 (by omega))

theorem main_proof : type_of% @OMA.S_arxiv_2209_08507.main := by
  intro α A hA w hwA hst
  classical
  refine ⟨hst.1, fun i hi => ?_⟩
  set n := w.length with hn
  by_cases hcore : i + 2 ≤ n
  · obtain ⟨c, hc⟩ : ∃ c, w[i + 1]? = some c :=
      ⟨w[i + 1], List.getElem?_eq_getElem (by omega)⟩
    exact ⟨c, hwA c (List.mem_of_getElem? hc), core w i hcore c hc hst⟩
  by_cases hrev : 2 ≤ i
  · set w' := w.reverse
    have hn' : w'.length = n := by simp [w', hn]
    obtain ⟨c, hc⟩ : ∃ c, w'[n - i + 1]? = some c :=
      ⟨w'[n - i + 1], List.getElem?_eq_getElem (by omega)⟩
    have hcA : c ∈ A := hwA c (List.mem_reverse.mp (List.mem_of_getElem? hc))
    have hZ := core w' (n - i) (by omega) c hc (steady_reverse hst)
    refine ⟨c, hcA, ?_⟩
    have e := insert_reverse w i hi c
    rw [← hn] at e
    have := sf_reverse hZ
    rwa [← e, List.reverse_reverse] at this
  -- the remaining positions occur only in words of length at most two
  have hn2 : n ≤ 2 := by omega
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, ∀ y ∈ w, x ≠ y := by
    have hcard : (w.toFinset).card < A.card := by
      have := List.toFinset_card_le w
      omega
    obtain ⟨x, hxA, hxw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    exact ⟨x, hxA, fun y hy e => hxw (by simpa [e] using hy)⟩
  have hi' : i ≤ w.length := hn ▸ hi
  have hn2' : w.length ≤ 2 := hn ▸ hn2
  have hcore' : w.length < i + 2 := by omega
  clear_value n
  subst hn
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨d, w⟩⟩⟩
  · simp at hi'; subst hi'
    exact ⟨x, hxA, sf_small _ (by simp) (by simp)⟩
  · simp at hi'
    have ha := hx a (by simp)
    interval_cases i
    · refine ⟨x, hxA, sf_small _ (by simp) (fun k hk => ?_)⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simpa using ha
    · refine ⟨x, hxA, sf_small _ (by simp) (fun k hk => ?_)⟩
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simpa using Ne.symm ha
  · simp at hi' hcore'
    have ha := hx a (by simp)
    have hb := hx b (by simp)
    have hi1 : i = 1 := by omega
    subst hi1
    refine ⟨x, hxA, sf_small _ (by simp) (fun k hk => ?_)⟩
    have hk2 : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases hk2 with rfl | rfl
    · simpa using Ne.symm ha
    · simp; exact hb
  · simp at hn2'

end OMA.P_arxiv_2209_08507

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_08507.main :=
  OMA.P_arxiv_2209_08507.main_proof
