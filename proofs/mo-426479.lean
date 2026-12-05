import OMAStatements.S_mo_426479
import Mathlib

/-!
# First returns of the two-step walk on the honeycomb graph

* Part 1 is the first-return decomposition: a loop of length `n + 1` is uniquely a first-return
  loop of length `j + 1` followed by a loop of length `n - j`.
* `first n` is a set of words of length `n`, so it has at most `9^n` elements.
* Lower bound. A word is a pair of words over three letters, and it is a loop exactly when the
  two have the same content. By the Cauchy-Schwarz inequality over the at most `(n + 1)^2`
  contents, `9^n ≤ (n + 1)^2 * #loops n` (`loops_lower`).
  Every loop has a rotation whose prefixes all have a nonnegative first coordinate (rotate to
  a minimum), so `#loops n ≤ (n + 1) * #nonnegative loops` (`loops_le_nn`).
  Putting the move with displacement `(1, 0)` in front of a nonnegative loop and the move with
  displacement `(-1, 0)` behind it gives a first-return loop of length `n + 2` (`nn_le_first`).
-/

namespace OMA.B426479

open OMA.S_mo_426479 Finset

theorem mem_words (n : ℕ) (w : List Move) : w ∈ words n ↔ w.length = n := by
  unfold words
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · intro h
    subst h
    exact ⟨fun i => w.get i, Finset.mem_univ _, List.ofFn_get w⟩

theorem mem_loops (n : ℕ) (w : List Move) : w ∈ loops n ↔ w.length = n ∧ pos w = 0 := by
  unfold loops
  rw [Finset.mem_filter, mem_words]

theorem mem_first (n : ℕ) (w : List Move) :
    w ∈ first n ↔ (w.length = n ∧ pos w = 0) ∧ ∀ j ∈ Finset.Ico 1 n, pos (w.take j) ≠ 0 := by
  unfold first
  simp only [Finset.mem_filter, mem_loops]

theorem pos_append (u v : List Move) : pos (u ++ v) = pos u + pos v := by
  simp [pos]

theorem pos_cons (a : Move) (l : List Move) : pos (a :: l) = delta a + pos l := by
  simp [pos]

theorem pos_take_drop (k : ℕ) (w : List Move) : pos (w.take k) + pos (w.drop k) = pos w := by
  rw [← pos_append, List.take_append_drop]

theorem first_prefix_aux {j j' : ℕ} {u v u' v' : List Move} (hu : u ∈ first (j + 1))
    (hu' : u' ∈ first (j' + 1)) (h : u ++ v = u' ++ v') (hlt : j < j') : False := by
  rw [mem_first] at hu hu'
  have h1 : (u ++ v).take (j + 1) = u := List.take_left' hu.1.1
  have h2 : (u' ++ v').take (j + 1) = u'.take (j + 1) :=
    List.take_append_of_le_length (by rw [hu'.1.1]; omega)
  have h3 : u'.take (j + 1) = u := by rw [← h2, ← h, h1]
  exact hu'.2 (j + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (by rw [h3]; exact hu.1.2)

theorem first_prefix_unique {j j' : ℕ} {u v u' v' : List Move} (hu : u ∈ first (j + 1))
    (hu' : u' ∈ first (j' + 1)) (h : u ++ v = u' ++ v') : j = j' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact first_prefix_aux hu hu' h hlt
  · exact first_prefix_aux hu' hu h.symm hlt

theorem part1 (n : ℕ) : (loops (n + 1)).card =
    ∑ j ∈ range (n + 1), (first (j + 1)).card * (loops (n - j)).card := by
  classical
  have hunion : loops (n + 1) = (range (n + 1)).biUnion
      (fun j => ((first (j + 1)) ×ˢ (loops (n - j))).image (fun p => p.1 ++ p.2)) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    constructor
    · intro hw
      rw [mem_loops] at hw
      obtain ⟨hlen, hpos⟩ := hw
      have hfull : pos (w.take (n + 1)) = 0 := by
        rw [← hlen, List.take_length]
        exact hpos
      have hex : ∃ t, 1 ≤ t ∧ pos (w.take t) = 0 := ⟨n + 1, by omega, hfull⟩
      have ht1 : 1 ≤ Nat.find hex ∧ pos (w.take (Nat.find hex)) = 0 := Nat.find_spec hex
      have htmin : ∀ i, i < Nat.find hex → ¬ (1 ≤ i ∧ pos (w.take i) = 0) :=
        fun i hi => Nat.find_min hex hi
      have htle : Nat.find hex ≤ n + 1 := Nat.find_min' hex ⟨by omega, hfull⟩
      generalize Nat.find hex = t at ht1 htmin htle
      refine ⟨t - 1, by omega, w.take t, w.drop t, ⟨?_, ?_⟩, List.take_append_drop t w⟩
      · rw [mem_first]
        have e : t - 1 + 1 = t := by omega
        rw [e]
        refine ⟨⟨by rw [List.length_take]; omega, ht1.2⟩, ?_⟩
        intro i hi
        rw [Finset.mem_Ico] at hi
        rw [List.take_take, min_eq_left hi.2.le]
        intro h0
        exact htmin i hi.2 ⟨hi.1, h0⟩
      · rw [mem_loops]
        refine ⟨by rw [List.length_drop]; omega, ?_⟩
        have h3 := pos_take_drop t w
        rw [ht1.2, hpos, zero_add] at h3
        exact h3
    · rintro ⟨j, hj, u, v, ⟨hu, hv⟩, rfl⟩
      rw [mem_first] at hu
      rw [mem_loops] at hv ⊢
      refine ⟨by rw [List.length_append, hu.1.1, hv.1]; omega, ?_⟩
      rw [pos_append, hu.1.2, hv.2, add_zero]
  rw [hunion, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.card_image_of_injOn, Finset.card_product]
    intro p hp q hq h
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have hpl : p.1.length = j + 1 := ((mem_first _ _).mp hp.1).1.1
    have hql : q.1.length = j + 1 := ((mem_first _ _).mp hq.1).1.1
    have h' : p.1 ++ p.2 = q.1 ++ q.2 := h
    obtain ⟨e1, e2⟩ := List.append_inj h' (by rw [hpl, hql])
    exact Prod.ext e1 e2
  · intro j hj j' hj' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    rw [Finset.mem_image] at hw hw'
    obtain ⟨p, hp, rfl⟩ := hw
    obtain ⟨q, hq, hqe⟩ := hw'
    rw [Finset.mem_product] at hp hq
    exact hne (first_prefix_unique hp.1 hq.1 hqe.symm)

theorem card_words (n : ℕ) : (words n).card = 9 ^ n := by
  unfold words
  rw [Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ]
  simp [Move]

theorem first_le (n : ℕ) : (first n).card ≤ 9 ^ n := by
  rw [← card_words n]
  apply Finset.card_le_card
  intro w hw
  rw [mem_first] at hw
  rw [mem_words]
  exact hw.1.1

theorem pos_nil : pos ([] : List Move) = 0 := rfl

theorem delta_up : delta ((1, 0) : Move) = (1, 0) := by decide

theorem delta_dn : delta ((0, 1) : Move) = (-1, 0) := by decide

theorem nn_le_first (n : ℕ) (NNs : Finset (List Move))
    (hmem : ∀ w, w ∈ NNs ↔
      (w.length = n ∧ pos w = 0) ∧ ∀ j ∈ range (n + 1), 0 ≤ (pos (w.take j)).1) :
    NNs.card ≤ (first (n + 2)).card := by
  apply Finset.card_le_card_of_injOn (fun v => ((1, 0) : Move) :: (v ++ [((0, 1) : Move)]))
  · intro v hv
    have hv' : v ∈ NNs := hv
    obtain ⟨⟨hlen, hpos⟩, hnn⟩ := (hmem v).mp hv'
    show ((1, 0) : Move) :: (v ++ [((0, 1) : Move)]) ∈ first (n + 2)
    rw [mem_first]
    refine ⟨⟨by simp [hlen], ?_⟩, ?_⟩
    · rw [pos_cons, pos_append, hpos, pos_cons, delta_up, delta_dn, pos_nil]
      decide
    · intro j hj
      rw [Finset.mem_Ico] at hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [List.take_succ_cons, List.take_append_of_le_length (by rw [hlen]; omega), pos_cons,
        delta_up]
      intro h0
      have h1 := hnn i (Finset.mem_range.mpr (by omega))
      have h2 := congrArg Prod.fst h0
      simp only [Prod.fst_add, Prod.fst_zero] at h2
      omega
  · intro v hv v' hv' h
    have h' : ((1, 0) : Move) :: (v ++ [((0, 1) : Move)]) =
        ((1, 0) : Move) :: (v' ++ [((0, 1) : Move)]) := h
    exact List.append_cancel_right (List.cons.inj h').2

theorem loops_le_nn (n : ℕ) (NNs : Finset (List Move))
    (hmem : ∀ w, w ∈ NNs ↔
      (w.length = n ∧ pos w = 0) ∧ ∀ j ∈ range (n + 1), 0 ≤ (pos (w.take j)).1) :
    (loops n).card ≤ (n + 1) * NNs.card := by
  classical
  have H : ∀ w : List Move, ∃ k ∈ range (n + 1), ∀ j ∈ range (n + 1),
      (pos (w.take k)).1 ≤ (pos (w.take j)).1 := fun w =>
    Finset.exists_min_image (range (n + 1)) (fun k => (pos (w.take k)).1)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  choose kf hk hmin using H
  have hcard : (NNs ×ˢ (range (n + 1))).card = (n + 1) * NNs.card := by
    rw [Finset.card_product, Finset.card_range, mul_comm]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun w => (w.rotate (kf w), kf w))
  · intro w hw
    have hw' : w ∈ loops n := hw
    obtain ⟨hlen, hpos⟩ := (mem_loops n w).mp hw'
    show (w.rotate (kf w), kf w) ∈ NNs ×ˢ (range (n + 1))
    rw [Finset.mem_product]
    refine ⟨?_, hk w⟩
    have hkn : kf w ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk w))
    have hm := hmin w
    generalize kf w = k at hkn hm ⊢
    rw [List.rotate_eq_drop_append_take (by rw [hlen]; exact hkn), hmem]
    have hm0 : (pos (w.take k)).1 ≤ 0 := by
      have h0 := hm 0 (Finset.mem_range.mpr (Nat.succ_pos n))
      rw [List.take_zero, pos_nil] at h0
      exact h0
    have hext : ∀ i, (pos (w.take k)).1 ≤ (pos (w.take i)).1 := by
      intro i
      rcases Nat.lt_or_ge i (n + 1) with hi | hi
      · exact hm i (Finset.mem_range.mpr hi)
      · rw [List.take_of_length_le (l := w) (i := i) (by rw [hlen]; omega), hpos]
        exact hm0
    have hsplit := pos_take_drop k w
    have hl : (w.drop k).length = n - k := by rw [List.length_drop, hlen]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.length_append, List.length_drop, List.length_take, hlen]
      omega
    · rw [pos_append, add_comm, hsplit, hpos]
    · intro j hj
      rcases Nat.lt_or_ge (n - k) j with hjl | hjl
      · rw [List.take_append, List.take_of_length_le (l := w.drop k) (i := j) (by rw [hl]; omega),
          pos_append, List.take_take]
        have h3 := hext (min (j - (w.drop k).length) k)
        have h4 := congrArg Prod.fst hsplit
        rw [hpos] at h4
        simp only [Prod.fst_add, Prod.fst_zero] at h4 ⊢
        omega
      · rw [List.take_append_of_le_length (by rw [hl]; exact hjl)]
        have h1 : pos (w.take (k + j)) = pos (w.take k) + pos ((w.drop k).take j) := by
          rw [List.take_add, pos_append]
        have h2 := hext (k + j)
        rw [h1] at h2
        simp only [Prod.fst_add] at h2
        omega
  · intro w hw w' hw' h
    have h' : (w.rotate (kf w), kf w) = (w'.rotate (kf w'), kf w') := h
    have hk' : kf w = kf w' := congrArg Prod.snd h'
    have hr : w.rotate (kf w) = w'.rotate (kf w') := congrArg Prod.fst h'
    rw [← hk'] at hr
    exact List.rotate_injective (kf w) hr

/-- Cauchy-Schwarz over the contents: `9^n ≤ (n+1)^2 * #loops n`. -/
theorem loops_lower (n : ℕ) : 9 ^ n ≤ (n + 1) ^ 2 * (loops n).card := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : (Fin n → Fin 3) → ℤ × ℤ, ∀ g, S g = ∑ i, offset (g i) :=
    ⟨fun g => ∑ i, offset (g i), fun g => rfl⟩
  have h1 : (loops n).card =
      ((univ : Finset (Fin n → Move)).filter (fun f => pos (List.ofFn f) = 0)).card := by
    unfold loops words
    rw [Finset.filter_image, Finset.card_image_of_injective _ List.ofFn_injective]
  have h2 : ∀ f : Fin n → Move,
      pos (List.ofFn f) = S (fun i => (f i).1) - S (fun i => (f i).2) := by
    intro f
    rw [hS, hS, ← Finset.sum_sub_distrib]
    show ((List.ofFn f).map delta).sum = _
    rw [List.map_ofFn, List.sum_ofFn]
    rfl
  obtain ⟨M, hM⟩ : ∃ M : ℤ × ℤ → ℕ, ∀ c,
      M c = ((univ : Finset (Fin n → Fin 3)).filter (fun h => S h = c)).card :=
    ⟨fun c => ((univ : Finset (Fin n → Fin 3)).filter (fun h => S h = c)).card, fun c => rfl⟩
  have h3 : ((univ : Finset (Fin n → Move)).filter (fun f => pos (List.ofFn f) = 0)).card =
      ∑ g : Fin n → Fin 3, M (S g) := by
    rw [Finset.card_filter]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3)
      (fun _ => Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    rw [hM, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro h _
    have e : pos (List.ofFn ((Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 3)
        (fun _ => Fin 3)).symm (g, h))) = S g - S h := h2 _
    rw [e]
    by_cases hc : S h = S g
    · rw [if_pos hc, if_pos (by rw [hc, sub_self])]
    · rw [if_neg hc, if_neg (fun h0 => hc (sub_eq_zero.mp h0).symm)]
  have h4 : ∑ g : Fin n → Fin 3, M (S g) = ∑ c ∈ univ.image S, M c ^ 2 := by
    rw [Finset.sum_comp M S]
    apply Finset.sum_congr rfl
    intro c _
    rw [smul_eq_mul, ← hM, sq]
  have h5 : ∑ c ∈ univ.image S, M c = 3 ^ n := by
    have h := Finset.card_eq_sum_card_image S (univ : Finset (Fin n → Fin 3))
    rw [Finset.card_univ] at h
    simp only [← hM] at h
    rw [← h]
    simp
  have h6 : (∑ c ∈ univ.image S, M c) ^ 2 ≤
      (univ.image S).card * ∑ c ∈ univ.image S, M c ^ 2 := by
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := univ.image S) (f := M)
  have h7 : (univ.image S).card ≤ (n + 1) ^ 2 := by
    have hsub : univ.image S ⊆ ((range (n + 1)) ×ˢ (range (n + 1))).image
        (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) := by
      intro c hc
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hc
      rw [Finset.mem_image]
      have b1 : (univ.filter (fun i : Fin n => g i = 1)).card ≤ n := by
        calc (univ.filter (fun i : Fin n => g i = 1)).card
            ≤ (univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      have b2 : (univ.filter (fun i : Fin n => g i = 2)).card ≤ n := by
        calc (univ.filter (fun i : Fin n => g i = 2)).card
            ≤ (univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := by simp
      refine ⟨((univ.filter (fun i : Fin n => g i = 1)).card,
        (univ.filter (fun i : Fin n => g i = 2)).card), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      · rw [hS]
        refine Prod.ext ?_ ?_
        · simp [Prod.fst_sum, offset, Finset.sum_boole]
        · simp [Prod.snd_sum, offset, Finset.sum_boole]
    calc (univ.image S).card
        ≤ (((range (n + 1)) ×ˢ (range (n + 1))).image
          (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ)))).card := Finset.card_le_card hsub
      _ ≤ ((range (n + 1)) ×ˢ (range (n + 1))).card := Finset.card_image_le
      _ = (n + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range, sq]
  calc 9 ^ n = (3 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ = (∑ c ∈ univ.image S, M c) ^ 2 := by rw [h5]
    _ ≤ (univ.image S).card * ∑ c ∈ univ.image S, M c ^ 2 := h6
    _ ≤ (n + 1) ^ 2 * ∑ c ∈ univ.image S, M c ^ 2 := Nat.mul_le_mul_right _ h7
    _ = (n + 1) ^ 2 * (loops n).card := by rw [h1, h3, h4]

theorem lower (n : ℕ) : 9 ^ n ≤ (n + 1) ^ 3 * (first (n + 2)).card := by
  classical
  have hmem : ∀ w, w ∈ (loops n).filter
      (fun w => ∀ j ∈ range (n + 1), 0 ≤ (pos (w.take j)).1) ↔
      (w.length = n ∧ pos w = 0) ∧ ∀ j ∈ range (n + 1), 0 ≤ (pos (w.take j)).1 := by
    intro w
    simp only [Finset.mem_filter, mem_loops]
  have a := loops_lower n
  have b := loops_le_nn n _ hmem
  have c := nn_le_first n _ hmem
  calc 9 ^ n ≤ (n + 1) ^ 2 * (loops n).card := a
    _ ≤ (n + 1) ^ 2 * ((n + 1) * ((loops n).filter
          (fun w => ∀ j ∈ range (n + 1), 0 ≤ (pos (w.take j)).1)).card) :=
        Nat.mul_le_mul_left _ b
    _ ≤ (n + 1) ^ 2 * ((n + 1) * (first (n + 2)).card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ c)
    _ = (n + 1) ^ 3 * (first (n + 2)).card := by ring

end OMA.B426479

open OMA.S_mo_426479 OMA.B426479 in
theorem OMA.solution : type_of% @OMA.S_mo_426479.main :=
  ⟨part1, fun n => ⟨lower n, first_le n⟩⟩
