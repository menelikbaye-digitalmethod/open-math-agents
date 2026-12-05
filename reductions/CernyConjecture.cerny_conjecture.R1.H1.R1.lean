import OMAReductions.R_CernyConjecture_cerny_conjecture_R1

/-!
Reduce the strongly connected hard-pair step of the Černý conjecture.
The small case retains all parent assumptions. For seven or more states, it
suffices to consider letters of rank at least four. The three-image case
is discharged here by counting pairs in different fibers of a letter.

The shortest-path argument adapts the merged proof of R1.H3. The resulting
special case also follows from Berlinkov and Szykuła (arXiv:1412.8363).
-/

namespace OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1

/-- The parent step restricted to at most six states. -/
def H1 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), Fintype.card σ ≤ 6 → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y : σ), ∀ q, M.step q a = x ∨ M.step q a = y) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

/-- On seven or more states, only automata whose letters all have rank at least four remain. -/
def H2 : Prop :=
  ∀ {α σ : Type} [Fintype σ] (M : DFA α σ), 7 ≤ Fintype.card σ → M.IsSynchronizing →
    (∀ x y, ∃ w : List α, M.evalFrom x w = y) →
    (¬ ∀ x y, ∃ w : List α, M.evalFrom x w = M.evalFrom y w ∧ w.length ≤ Fintype.card σ) →
    (¬ ∃ (a : α) (x y z : σ), ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z) →
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2

variable {α σ : Type*} [DecidableEq σ] (M : DFA α σ)

/-- A pair merges within one more step than the number of candidate pairs
that survive the designated letter. The finite set may overestimate these pairs. -/
theorem pair_bound (hsync : M.IsSynchronizing) (a : α) (pairs : Finset (Finset σ))
    (covers : ∀ x y, M.step x a ≠ M.step y a → {x, y} ∈ pairs) (x y : σ) :
    ∃ v : List α, M.evalFrom x v = M.evalFrom y v ∧ v.length ≤ pairs.card + 1 := by
  classical
  obtain ⟨r, z, hreset⟩ := hsync
  let P (k : ℕ) : Prop := ∃ v : List α, v.length = k ∧ M.evalFrom x v = M.evalFrom y v
  have hex : ∃ k, P k := ⟨r.length, r, rfl, (hreset x).trans (hreset y).symm⟩
  obtain ⟨v, hvlen, hmerge⟩ := Nat.find_spec hex
  have hmin : ∀ u : List α, M.evalFrom x u = M.evalFrom y u → v.length ≤ u.length := by
    intro u hu
    rw [hvlen]
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  let pair (i : ℕ) : Finset σ := {M.evalFrom x (v.take i), M.evalFrom y (v.take i)}
  have hne : ∀ i < v.length, M.evalFrom x (v.take i) ≠ M.evalFrom y (v.take i) := by
    intro i hi heq
    have hl := hmin (v.take i) heq
    simp only [List.length_take, Nat.min_eq_left hi.le] at hl
    omega
  have hdist : ∀ i j : ℕ, i < j → j < v.length → pair i ≠ pair j := by
    intro i j hij hj heq
    have hxi : M.evalFrom x (v.take i) ∈ pair j := by
      rw [← heq]
      simp [pair]
    have hyi : M.evalFrom y (v.take i) ∈ pair j := by
      rw [← heq]
      simp [pair]
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxi hyi
    let u : List α := v.take i ++ v.drop j
    have hulen : u.length < v.length := by
      simp only [u, List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (hij.trans hj).le]
      omega
    have hxu_eq_hyu : M.evalFrom x u = M.evalFrom y u := by
      have h1 : M.evalFrom (M.evalFrom x (v.take j)) (v.drop j) =
          M.evalFrom (M.evalFrom y (v.take j)) (v.drop j) := by
        rw [← DFA.evalFrom_of_append, ← DFA.evalFrom_of_append, List.take_append_drop]
        exact hmerge
      simp only [u, DFA.evalFrom_of_append]
      rcases hxi with hxx | hxy <;> rcases hyi with hyx | hyy
      · exact absurd (hxx.trans hyx.symm) (hne i (hij.trans hj))
      · rw [hxx, hyy]; exact h1
      · rw [hxy, hyx]; exact h1.symm
      · exact absurd (hxy.trans hyy.symm) (hne i (hij.trans hj))
    have hl := hmin u hxu_eq_hyu
    omega
  have hinj : Set.InjOn pair ↑(Finset.range v.length) := by
    intro i hi j hj heq
    have hi' : i < v.length := Finset.mem_range.mp hi
    have hj' : j < v.length := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (hdist i j h hj')
    · exact h
    · exact absurd heq.symm (hdist j i h hi')
  have hmem : ∀ i ∈ Finset.range (v.length - 1), pair i ∈ pairs := by
    intro i hi
    apply covers
    intro heq
    have hl := hmin (v.take i ++ [a]) (by simpa [DFA.evalFrom_of_append] using heq)
    have hi' := Finset.mem_range.mp hi
    simp only [List.length_append, List.length_take, Nat.min_eq_left (show i ≤ v.length by omega),
      List.length_cons, List.length_nil] at hl
    omega
  have sub : Finset.range (v.length - 1) ⊆ Finset.range v.length :=
    Finset.range_mono (Nat.sub_le _ _)
  have bound := Finset.card_le_card_of_injOn pair hmem (hinj.mono sub)
  rw [Finset.card_range] at bound
  exact ⟨v, hmerge, by omega⟩

/-- Apply the letter and merge two pairs in succession. -/
theorem three_image_bound (hsync : M.IsSynchronizing) (a : α) (x y z : σ)
    (rank : ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z)
    (pairs : Finset (Finset σ))
    (covers : ∀ i j, M.step i a ≠ M.step j a → {i, j} ∈ pairs) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ 2 * pairs.card + 3 := by
  obtain ⟨u, hu, hlu⟩ := pair_bound M hsync a pairs covers x y
  obtain ⟨v, hv, hlv⟩ := pair_bound M hsync a pairs covers (M.evalFrom y u) (M.evalFrom z u)
  refine ⟨a :: (u ++ v), ⟨M.evalFrom (M.evalFrom z u) v, fun q => ?_⟩, ?_⟩
  · rw [DFA.evalFrom_cons, DFA.evalFrom_of_append]
    rcases rank q with h | h | h
    · rw [h, hu, hv]
    · rw [h, hv]
    · rw [h]
  · simp only [List.length_cons, List.length_append]
    omega

/-- For a three-image letter the separated pairs form a complete tripartite graph.
Its edge count is at most n²/3, which suffices for the conjectured bound at n ≥ 7. -/
theorem cerny_of_three_images [Fintype σ] (hsync : M.IsSynchronizing) (a : α) (x y z : σ)
    (rank : ∀ q, M.step q a = x ∨ M.step q a = y ∨ M.step q a = z)
    (hn : 7 ≤ Fintype.card σ) :
    ∃ w : List α, M.IsSynchronizingWord w ∧ w.length ≤ (Fintype.card σ - 1)^2 := by
  classical
  let A := Finset.univ.filter fun q => M.step q a = x
  let rest := Finset.univ.filter fun q => M.step q a ≠ x
  let B := rest.filter fun q => M.step q a = y
  let C := rest.filter fun q => M.step q a ≠ y
  have partition (q : σ) :
      (q ∈ A ∧ M.step q a = x) ∨ (q ∈ B ∧ M.step q a = y) ∨ (q ∈ C ∧ M.step q a = z) := by
    by_cases hx : M.step q a = x
    · exact Or.inl ⟨by simp [A, hx], hx⟩
    by_cases hy : M.step q a = y
    · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, hy⟩, hy⟩)
    exact Or.inr (Or.inr ⟨by simp [C, rest, hx, hy], (rank q).resolve_left hx |>.resolve_left hy⟩)
  let cross := Finset.image₂ (fun (i j : σ) => ({i, j} : Finset σ))
  let pairs := cross A B ∪ cross B C ∪ cross C A
  have edge {S T : Finset σ} {i j : σ} (hi : i ∈ S) (hj : j ∈ T) : {i,j} ∈ cross S T :=
    Finset.mem_image₂.mpr ⟨i, hi, j, hj, rfl⟩
  have reverse {S T : Finset σ} {i j : σ} (hi : i ∈ T) (hj : j ∈ S) : {i,j} ∈ cross S T := by
    rw [Finset.pair_comm]
    exact edge hj hi
  have covers (i j : σ) (h : M.step i a ≠ M.step j a) : {i,j} ∈ pairs := by
    simp only [pairs, Finset.mem_union]
    rcases partition i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨hi, ei⟩ <;>
      rcases partition j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨hj, ej⟩
    · exact (h (ei.trans ej.symm)).elim
    · exact Or.inl (Or.inl (edge hi hj))
    · exact Or.inr (reverse hi hj)
    · exact Or.inl (Or.inl (reverse hi hj))
    · exact (h (ei.trans ej.symm)).elim
    · exact Or.inl (Or.inr (edge hi hj))
    · exact Or.inr (edge hi hj)
    · exact Or.inl (Or.inr (reverse hi hj))
    · exact (h (ei.trans ej.symm)).elim
  obtain ⟨w, hw, hl⟩ := three_image_bound M hsync a x y z rank pairs covers
  have bound : pairs.card ≤ A.card * B.card + B.card * C.card + C.card * A.card := by
    have h₁ := Finset.card_union_le (cross A B) (cross B C)
    have h₂ := Finset.card_union_le (cross A B ∪ cross B C) (cross C A)
    have count (S T : Finset σ) : (cross S T).card ≤ S.card * T.card :=
      Finset.card_image₂_le _ _ _
    dsimp only [pairs]
    linarith only [h₁, h₂, count A B, count B C, count C A]
  have split₁ : A.card + rest.card = Fintype.card σ := by
    simpa [A, rest] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun q => M.step q a = x)
  have split₂ : B.card + C.card = rest.card :=
    Finset.card_filter_add_card_filter_not (s := rest) (fun q => M.step q a = y)
  have sum : (A.card : ℤ) + B.card + C.card = Fintype.card σ := by omega
  have edges : 3 * (A.card * B.card + B.card * C.card + C.card * A.card : ℕ) ≤ (Fintype.card σ)^2 := by
    zify
    rw [← sum]
    nlinarith only [sq_nonneg ((A.card : ℤ) - B.card), sq_nonneg ((B.card : ℤ) - C.card),
      sq_nonneg ((C.card : ℤ) - A.card)]
  refine ⟨w, hw, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card σ = k + 7 := ⟨Fintype.card σ - 7, by omega⟩
  rw [hk] at edges ⊢
  rw [show k + 7 - 1 = k + 6 by omega]
  have hexpand : 2 * (k + 7)^2 + 9 ≤ 3 * (k + 6)^2 := by nlinarith only [Nat.zero_le (k*k), Nat.zero_le k]
  omega

theorem main : H1 → H2 → OMA.R_CernyConjecture_cerny_conjecture_R1.H1 := by
  intro small large α σ inst M sync connected hard noTwo
  classical
  by_cases few : Fintype.card σ ≤ 6
  · exact small M few sync connected hard noTwo
  have many : 7 ≤ Fintype.card σ := by omega
  by_cases three : ∃ (a : α) (x y z : σ), ∀ q,
      M.step q a = x ∨ M.step q a = y ∨ M.step q a = z
  · obtain ⟨a, x, y, z, images⟩ := three
    exact cerny_of_three_images M sync a x y z images many
  · exact large M many sync connected hard three

end OMA.R_CernyConjecture_cerny_conjecture_R1_H1_R1
