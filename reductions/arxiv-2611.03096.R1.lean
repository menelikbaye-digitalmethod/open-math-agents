import OMAStatements.S_arxiv_2611_03096

namespace OMA.R_arxiv_2611_03096_R1

open OMA.S_arxiv_2611_03096
open scoped BigOperators

/-- Perturbation principle for crossings of multiplicity at least 5
(Roudneff 1996; Furedi-Palasti 1984; Parpalak-Utkin arXiv:2611.03096, Lemma 3.8):
any crossing of width at least 5 in an even complete sweep word can be locally
perturbed into a complete word with strictly more crossings without decreasing
the number of bounded triangles. -/
def H1 : Prop :=
  ∀ (n : ℕ) (word : List Crossing), 6 ≤ n → Even n → Complete n word →
    (∃ j : Fin word.length, 5 ≤ (word.get j).width) →
    ∃ word' : List Crossing, Complete n word' ∧ word.length < word'.length ∧
      triangleCount n word ≤ triangleCount n word'

/-- Blanc's unused-segment bound for simple even arrangements
(Blanc 2011, Proposition 2.3 and Corollary 2.4; Parpalak-Utkin arXiv:2611.03096, Display (4)):
in any simple complete sweep word with even n ≥ 6, at least n / 2 bounded segments
border no triangular face. -/
def H2 : Prop :=
  ∀ (n : ℕ) (word : List Crossing), 6 ≤ n → Even n → Complete n word →
    (∀ j : Fin word.length, (word.get j).width = 2) →
    n / 2 ≤ {e : Fin n × Fin word.length × Fin word.length |
      e.2.1 < e.2.2 ∧
      (word.get e.2.1).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
      (word.get e.2.2).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
      (∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
        ¬ ((word.get k).startSlot ≤ e.1.val ∧
          e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
      ∀ (g : ℕ) (f l : Fin word.length), g < n - 1 → Triangle word g f l →
        ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)}.ncard

/-- Segment-charge lower bound for non-simple even arrangements of multiplicity 3 and 4
(Parpalak-Utkin arXiv:2611.03096, Conjecture 5.1, Display (16), and Lemma C.1):
for any non-simple complete word with even n ≥ 6 and crossing widths at most 4,
the net waste from unused segments and multiple-crossing charges minus double segments
is at least n / 2 - 1. -/
def H3 : Prop :=
  ∀ (n : ℕ) (word : List Crossing), 6 ≤ n → Even n → Complete n word →
    (∀ j : Fin word.length, (word.get j).width ≤ 4) →
    (∃ j : Fin word.length, 3 ≤ (word.get j).width) →
    let isSeg (e : Fin n × Fin word.length × Fin word.length) : Prop :=
      e.2.1 < e.2.2 ∧
      (word.get e.2.1).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
      (word.get e.2.2).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
      ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
        ¬ ((word.get k).startSlot ≤ e.1.val ∧
          e.1.val < (word.get k).startSlot + (word.get k).width)
    let unused := {e | isSeg e ∧ ∀ (g : ℕ) (f l : Fin word.length),
      g < n - 1 → Triangle word g f l →
      ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)}.ncard
    let double := {e | isSeg e ∧ 0 < e.1.val ∧ e.1.val < n - 1 ∧
      (∃ f1 l1 : Fin word.length, Triangle word (e.1.val - 1) f1 l1 ∧ f1 ≤ e.2.1 ∧ e.2.2 ≤ l1) ∧
      (∃ f2 l2 : Fin word.length, Triangle word e.1.val f2 l2 ∧ f2 ≤ e.2.1 ∧ e.2.2 ≤ l2)}.ncard
    let multCharge := ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 2)
    double + (n / 2 - 1) ≤ unused + multCharge

/-! ### Section 1: Block-reversal permutations, slot indexing, and pairwise crossing conservation -/

lemma reverseBlock_perm (order : List ℕ) (c : Crossing) :
    (reverseBlock order c).Perm order := by
  unfold reverseBlock
  have hd : order.drop (c.startSlot + c.width) = (order.drop c.startSlot).drop c.width := by
    rw [List.drop_drop, Nat.add_comm]
  rw [hd, List.append_assoc]
  have h1 : (((order.drop c.startSlot).take c.width).reverse ++
      (order.drop c.startSlot).drop c.width).Perm (order.drop c.startSlot) := by
    simpa [List.take_append_drop] using
      (List.reverse_perm ((order.drop c.startSlot).take c.width)).append_right
        ((order.drop c.startSlot).drop c.width)
  simpa [List.take_append_drop] using h1.append_left (order.take c.startSlot)

lemma reverseBlock_getD (order : List ℕ) (c : Crossing) {n : ℕ}
    (hlen : order.length = n) (hc : c.startSlot + c.width ≤ n) {i : ℕ} (_hi : i < n) :
    (reverseBlock order c).getD i 0 =
      if c.startSlot ≤ i ∧ i < c.startSlot + c.width then
        order.getD (2 * c.startSlot + c.width - 1 - i) 0
      else
        order.getD i 0 := by
  unfold reverseBlock
  have hlen_take : (order.take c.startSlot).length = c.startSlot := by
    rw [List.length_take]; omega
  have hlen_tk : ((order.drop c.startSlot).take c.width).length = c.width := by
    rw [List.length_take, List.length_drop]; omega
  have hlen_mid : (((order.drop c.startSlot).take c.width).reverse).length = c.width := by
    rw [List.length_reverse, hlen_tk]
  have hlen12 : (order.take c.startSlot ++ ((order.drop c.startSlot).take c.width).reverse).length =
      c.startSlot + c.width := by
    rw [List.length_append, hlen_take, hlen_mid]
  by_cases h1 : i < c.startSlot
  · have hcond : ¬ (c.startSlot ≤ i ∧ i < c.startSlot + c.width) := by omega
    rw [if_neg hcond, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
    rw [List.getElem?_take_of_lt h1]
  · by_cases h2 : i < c.startSlot + c.width
    · have hcond : c.startSlot ≤ i ∧ i < c.startSlot + c.width := by omega
      rw [if_pos hcond, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega)]
      rw [hlen_take, List.getElem?_reverse (by omega), hlen_tk]
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      congr 2
      omega
    · have hcond : ¬ (c.startSlot ≤ i ∧ i < c.startSlot + c.width) := by omega
      rw [if_neg hcond, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), hlen12, List.getElem?_drop]
      congr 2
      omega

lemma foldl_reverseBlock_perm (n : ℕ) (l : List Crossing) :
    (l.foldl reverseBlock (List.range n)).Perm (List.range n) := by
  induction l using List.reverseRecOn with
  | nil => exact List.Perm.refl _
  | append_singleton xs x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (reverseBlock_perm _ x).trans ih

lemma foldl_reverseBlock_length (n : ℕ) (l : List Crossing) :
    (l.foldl reverseBlock (List.range n)).length = n := by
  simpa using (foldl_reverseBlock_perm n l).length_eq

lemma two_dvd_mul_sub_one (m : ℕ) : 2 ∣ m * (m - 1) := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp; ring⟩

lemma card_lt_pairs (m : ℕ) :
    ((Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ => p.1 < p.2)).card =
      m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p : ℕ × ℕ => p.1 < p.2)) =
        ((Finset.range k ×ˢ Finset.range k).filter (fun p : ℕ × ℕ => p.1 < p.2)) ∪
        ((Finset.range k).image (fun i => (i, k))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_union,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hbk | rfl
        · exact Or.inl ⟨⟨by omega, hbk⟩, hab⟩
        · exact Or.inr ⟨a, hab, rfl, rfl⟩
      · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨i, hi, rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hab⟩
        · exact ⟨⟨by omega, by omega⟩, hi⟩
    have hdisj : Disjoint
        ((Finset.range k ×ˢ Finset.range k).filter (fun p : ℕ × ℕ => p.1 < p.2))
        ((Finset.range k).image (fun i => (i, k))) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq] at h2
      rcases h2 with ⟨i, _, _, rfl⟩
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih, Finset.card_image_of_injective]
    · rw [Finset.card_range]
      rcases two_dvd_mul_sub_one k with ⟨q1, hq1⟩
      rcases two_dvd_mul_sub_one (k + 1) with ⟨q2, hq2⟩
      have h3 : (k + 1) * (k + 1 - 1) = k * (k - 1) + 2 * k := by
        cases k with
        | zero => simp
        | succ m => simp; ring
      omega
    · intro x y hxy; exact (Prod.mk.inj hxy).1

lemma inv_step (order : List ℕ) (c : Crossing) {n : ℕ}
    (hlen : order.length = n) (hc : c.startSlot + c.width ≤ n)
    (hinc : ∀ a b : ℕ, c.startSlot ≤ a → a < b → b < c.startSlot + c.width →
      order.getD a 0 < order.getD b 0) :
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ (reverseBlock order c).getD p.2 0 < (reverseBlock order c).getD p.1 0)).card =
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ order.getD p.2 0 < order.getD p.1 0)).card +
      c.width * (c.width - 1) / 2 := by
  let s := c.startSlot
  let w := c.width
  let τ : ℕ → ℕ := fun i => if s ≤ i ∧ i < s + w then 2 * s + w - 1 - i else i
  have hgetD_τ : ∀ i < n, (reverseBlock order c).getD i 0 = order.getD (τ i) 0 := by
    intro i hi
    rw [reverseBlock_getD order c hlen hc hi]
    dsimp [τ, s, w]
    split_ifs <;> rfl
  let S2 := ((Finset.range n ×ˢ Finset.range n).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ (reverseBlock order c).getD p.2 0 < (reverseBlock order c).getD p.1 0))
  let S1 := ((Finset.range n ×ˢ Finset.range n).filter
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ order.getD p.2 0 < order.getD p.1 0))
  let InB : ℕ × ℕ → Prop := fun p => s ≤ p.1 ∧ p.2 < s + w
  have hpart : S2.card = (S2.filter InB).card + (S2.filter (fun p => ¬ InB p)).card :=
    (Finset.card_filter_add_card_filter_not InB).symm
  rw [hpart, Nat.add_comm]
  congr 1
  · have hS1_out : ∀ p ∈ S1, ¬ InB p := by
      rintro ⟨a, b⟩ hp hin
      simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      have := hinc a b hin.1 hp.2.1 hin.2
      omega
    refine Finset.card_bij (fun p _ => (τ p.1, τ p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, S2, Finset.mem_product, Finset.mem_range, InB] at hp
      rcases hp with ⟨⟨⟨ha, hb⟩, hab, hrev⟩, hnot⟩
      rw [hgetD_τ b hb, hgetD_τ a ha] at hrev
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_, hrev⟩
      · dsimp [τ]; split_ifs <;> omega
      · dsimp [τ]; split_ifs <;> omega
      · dsimp [τ]; split_ifs <;> omega
    · rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ heq
      have h1 := Prod.mk.inj heq
      dsimp [τ] at h1
      rcases h1 with ⟨ha, hb⟩
      ext <;> (split_ifs at ha hb <;> omega)
    · rintro ⟨a, b⟩ hp
      have hnot : ¬ InB (a, b) := hS1_out (a, b) hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rcases hp with ⟨⟨ha, hb⟩, hab, hord⟩
      refine ⟨(τ a, τ b), ?_, ?_⟩
      · simp only [Finset.mem_filter, S2, Finset.mem_product, Finset.mem_range, InB]
        have hτa : τ a < n := by dsimp [τ]; split_ifs <;> omega
        have hτb : τ b < n := by dsimp [τ]; split_ifs <;> omega
        have hτab : τ a < τ b := by dsimp [InB] at hnot; dsimp [τ]; split_ifs <;> omega
        have hτnot : ¬ (s ≤ τ a ∧ τ b < s + w) := by
          dsimp [InB] at hnot; dsimp [τ]; split_ifs <;> omega
        have hττa : τ (τ a) = a := by dsimp [τ]; split_ifs <;> omega
        have hττb : τ (τ b) = b := by dsimp [τ]; split_ifs <;> omega
        refine ⟨⟨⟨hτa, hτb⟩, hτab, ?_⟩, hτnot⟩
        rw [hgetD_τ (τ b) hτb, hgetD_τ (τ a) hτa, hττb, hττa]
        exact hord
      · ext <;> (dsimp [τ]; split_ifs <;> omega)
  · have heq_in : S2.filter InB =
        (((Finset.range w ×ˢ Finset.range w).filter (fun p : ℕ × ℕ => p.1 < p.2)).image
          (fun p : ℕ × ℕ => (s + p.1, s + p.2))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, S2, Finset.mem_product, Finset.mem_range, InB,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab, _⟩, hsa, hbs⟩
        exact ⟨(a - s, b - s), ⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
      · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, hij⟩, rfl, rfl⟩
        have ha : s + i < n := by omega
        have hb : s + j < n := by omega
        refine ⟨⟨⟨ha, hb⟩, by omega, ?_⟩, by omega, by omega⟩
        rw [reverseBlock_getD order c hlen hc hb, reverseBlock_getD order c hlen hc ha]
        rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
        exact hinc _ _ (by omega) (by omega) (by omega)
    rw [heq_in, Finset.card_image_of_injective, card_lt_pairs]
    intro ⟨i1, j1⟩ ⟨i2, j2⟩ h
    have := Prod.mk.inj h
    ext <;> omega

lemma complete_sum_pairs {n : ℕ} {word : List Crossing} (hC : Complete n word) :
    ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 1) / 2 =
      n * (n - 1) / 2 := by
  let invOf (ord : List ℕ) : ℕ :=
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ ord.getD p.2 0 < ord.getD p.1 0)).card
  have hprefix : ∀ k : ℕ, k ≤ word.length →
      invOf ((word.take k).foldl reverseBlock (List.range n)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin word.length => j.val < k),
        (word.get j).width * ((word.get j).width - 1) / 2 := by
    intro k hk
    induction k with
    | zero =>
      have h0 : Finset.univ.filter (fun j : Fin word.length => j.val < 0) = ∅ := by
        ext j; simp
      rw [List.take_zero, List.foldl_nil, h0, Finset.sum_empty]
      dsimp [invOf]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a, b⟩ hp ⟨hab, hba⟩
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_range hp.2, List.getElem?_range hp.1] at hba
      simp only [Option.getD_some] at hba
      omega
    | succ m ih =>
      have hm_lt : m < word.length := by omega
      have htake : word.take (m + 1) = word.take m ++ [word.get ⟨m, hm_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hj := hC.1 ⟨m, hm_lt⟩
      dsimp only at hj
      dsimp only [invOf]
      rw [inv_step _ _ (foldl_reverseBlock_length n _) hj.2.1 hj.2.2]
      change invOf ((word.take m).foldl reverseBlock (List.range n)) +
          (word.get ⟨m, hm_lt⟩).width * ((word.get ⟨m, hm_lt⟩).width - 1) / 2 = _
      rw [ih (by omega)]
      have hf : Finset.univ.filter (fun j : Fin word.length => j.val < m + 1) =
          insert (⟨m, hm_lt⟩ : Fin word.length)
            (Finset.univ.filter (fun j : Fin word.length => j.val < m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hf, Finset.sum_insert]
      · ring
      · simp
  have hfull := hprefix word.length (le_refl _)
  rw [List.take_length, hC.2] at hfull
  have hfilt : Finset.univ.filter (fun j : Fin word.length => j.val < word.length) = Finset.univ := by
    ext j; simp
  rw [hfilt] at hfull
  rw [← hfull]
  dsimp [invOf]
  have hrev : ((Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ =>
      p.1 < p.2 ∧ (List.range n).reverse.getD p.2 0 < (List.range n).reverse.getD p.1 0)) =
      (Finset.range n ×ˢ Finset.range n).filter (fun p : ℕ × ℕ => p.1 < p.2) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun ⟨⟨ha, hb⟩, hab⟩ => ⟨⟨ha, hb⟩, hab, ?_⟩⟩
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_reverse (by rw [List.length_range]; exact hb),
      List.getElem?_reverse (by rw [List.length_range]; exact ha)]
    simp only [List.length_range, List.getElem?_range (by omega : n - 1 - b < n),
      List.getElem?_range (by omega : n - 1 - a < n), Option.getD_some]
    omega
  rw [hrev, card_lt_pairs]

lemma complete_sum_mul_pred {n : ℕ} {word : List Crossing} (hC : Complete n word) :
    ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 1) = n * (n - 1) := by
  have h1 := congrArg (2 * ·) (complete_sum_pairs hC)
  rw [Finset.mul_sum] at h1
  have h2 : ∀ j : Fin word.length,
      2 * ((word.get j).width * ((word.get j).width - 1) / 2) =
        (word.get j).width * ((word.get j).width - 1) := by
    intro j
    rcases two_dvd_mul_sub_one (word.get j).width with ⟨q, hq⟩
    omega
  simp_rw [h2] at h1
  rcases two_dvd_mul_sub_one n with ⟨qn, hqn⟩
  omega

lemma complete_length_le {n : ℕ} {word : List Crossing} (hC : Complete n word) :
    word.length ≤ n * (n - 1) / 2 := by
  rw [← complete_sum_pairs hC]
  have hle : ∑ _j : Fin word.length, 1 ≤
      ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 1) / 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hC.1 j).1
    have hmul : 2 ≤ (word.get j).width * ((word.get j).width - 1) := by
      rw [hd]; simp; nlinarith
    omega
  simpa using hle

/-! ### Section 2: Consecutive crossing intervals, Euler face ceiling, and bounded segment count -/

lemma card_consec_of_pred {L : ℕ} (P : Fin L → Prop) [DecidablePred P]
    (hne : (Finset.univ.filter P).Nonempty) :
    ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p =>
      p.1 < p.2 ∧ P p.1 ∧ P p.2 ∧ ∀ k : Fin L, p.1 < k → k < p.2 → ¬ P k)).card + 1 =
      (Finset.univ.filter P).card := by
  let F := Finset.univ.filter P
  let m := F.max' hne
  have hm_mem : m ∈ F := Finset.max'_mem F hne
  have hbij : ((Finset.univ : Finset (Fin L × Fin L)).filter (fun p =>
      p.1 < p.2 ∧ P p.1 ∧ P p.2 ∧ ∀ k : Fin L, p.1 < k → k < p.2 → ¬ P k)).card =
      (F.erase m).card := by
    symm
    refine Finset.card_bij
      (fun a ha => (a, (F.filter (fun b => a < b)).min' ⟨m, Finset.mem_filter.mpr
        ⟨hm_mem, lt_of_le_of_ne (Finset.le_max' F a (Finset.mem_of_mem_erase ha))
          (Finset.ne_of_mem_erase ha)⟩⟩)) ?_ ?_ ?_
    · intro a ha
      set S := F.filter (fun b => a < b)
      have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr
        ⟨hm_mem, lt_of_le_of_ne (Finset.le_max' F a (Finset.mem_of_mem_erase ha))
          (Finset.ne_of_mem_erase ha)⟩⟩
      have hmin := Finset.min'_mem S hSne
      simp only [S, Finset.mem_filter, F, Finset.mem_univ, true_and] at hmin
      have haP : P a := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hmin.2, haP, hmin.1, fun k h1 h2 hkP => ?_⟩
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkP⟩, h1⟩
      exact not_le_of_gt h2 (Finset.min'_le S k hkS)
    · intro a1 _ a2 _ heq
      exact (Prod.mk.inj heq).1
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hab, haP, hbP, hno⟩
      have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haP⟩
      have hbF : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbP⟩
      have ham : a ≠ m := by
        intro heq; subst heq
        exact not_le_of_gt hab (Finset.le_max' F b hbF)
      refine ⟨a, Finset.mem_erase.mpr ⟨ham, haF⟩, ?_⟩
      ext
      · rfl
      · dsimp only
        set S := F.filter (fun x => a < x)
        have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr
          ⟨hm_mem, lt_of_le_of_ne (Finset.le_max' F a haF) ham⟩⟩
        have hbS : b ∈ S := Finset.mem_filter.mpr ⟨hbF, hab⟩
        have hle : S.min' hSne ≤ b := Finset.min'_le S b hbS
        have hmin_mem := Finset.min'_mem S hSne
        simp only [S, Finset.mem_filter, F, Finset.mem_univ, true_and] at hmin_mem
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact False.elim (hno _ hmin_mem.2 hlt hmin_mem.1)
        · exact congrArg Fin.val heq
  rw [hbij, Finset.card_erase_add_one hm_mem]

lemma slot_hit_of_even {n : ℕ} {word : List Crossing} (heven : Even n) (hC : Complete n word)
    {s : ℕ} (hs : s < n) :
    ∃ j : Fin word.length,
      (word.get j).startSlot ≤ s ∧ s < (word.get j).startSlot + (word.get j).width := by
  by_contra hno
  push Not at hno
  have hinv : ∀ k : ℕ, k ≤ word.length →
      ((word.take k).foldl reverseBlock (List.range n)).getD s 0 = s := by
    intro k hk
    induction k with
    | zero =>
      rw [List.take_zero, List.foldl_nil, List.getD_eq_getElem?_getD, List.getElem?_range hs]
      rfl
    | succ m ih =>
      have hm_lt : m < word.length := by omega
      have htake : word.take (m + 1) = word.take m ++ [word.get ⟨m, hm_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hj := hC.1 ⟨m, hm_lt⟩
      rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hj.2.1 hs]
      have hnot : ¬ ((word.get ⟨m, hm_lt⟩).startSlot ≤ s ∧
          s < (word.get ⟨m, hm_lt⟩).startSlot + (word.get ⟨m, hm_lt⟩).width) := by
        intro hc; exact absurd hc.2 (not_lt.mpr (hno ⟨m, hm_lt⟩ hc.1))
      rw [if_neg hnot, ih (by omega)]
  have hend := hinv word.length (le_refl _)
  rw [List.take_length, hC.2, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by rw [List.length_range]; exact hs),
    List.length_range, List.getElem?_range (by omega : n - 1 - s < n)] at hend
  simp only [Option.getD_some] at hend
  rcases heven with ⟨q, rfl⟩
  omega

lemma gap_closed_of_complete {n : ℕ} {word : List Crossing} (hC : Complete n word)
    {g : ℕ} (hg : g < n - 1) :
    ∃ j : Fin word.length, ClosesFace (word.get j) g := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (ord : List ℕ) (c : Crossing), ord.length = n → c.startSlot + c.width ≤ n →
      ¬ ClosesFace c g →
      ∑ i ∈ Finset.range (g + 1), (reverseBlock ord c).getD i 0 =
        ∑ i ∈ Finset.range (g + 1), ord.getD i 0 := by
    intro ord c hlen hc hnc
    unfold ClosesFace at hnc
    by_cases hleft : c.startSlot + c.width ≤ g + 1
    · let τ : ℕ → ℕ := fun i =>
        if c.startSlot ≤ i ∧ i < c.startSlot + c.width then 2 * c.startSlot + c.width - 1 - i else i
      refine Finset.sum_bij (fun i _ => τ i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi ⊢
        dsimp [τ]; split_ifs <;> omega
      · intro i1 _ i2 _ heq
        dsimp [τ] at heq; split_ifs at heq <;> omega
      · intro b hb
        simp only [Finset.mem_range] at hb
        refine ⟨τ b, ?_, ?_⟩
        · simp only [Finset.mem_range]; dsimp [τ]; split_ifs <;> omega
        · dsimp [τ]; split_ifs <;> omega
      · intro i hi
        simp only [Finset.mem_range] at hi
        rw [reverseBlock_getD ord c hlen hc (by omega)]
        dsimp [τ]; split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [reverseBlock_getD ord c hlen hc (by omega), if_neg (by omega)]
  have hinv : ∀ k : ℕ, k ≤ word.length →
      ∑ i ∈ Finset.range (g + 1), ((word.take k).foldl reverseBlock (List.range n)).getD i 0 =
        ∑ i ∈ Finset.range (g + 1), i := by
    intro k hk
    induction k with
    | zero =>
      rw [List.take_zero, List.foldl_nil]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_range (by omega : i < n)]
      rfl
    | succ m ih =>
      have hm_lt : m < word.length := by omega
      have htake : word.take (m + 1) = word.take m ++ [word.get ⟨m, hm_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm_lt]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hj := hC.1 ⟨m, hm_lt⟩
      rw [hstep _ _ (foldl_reverseBlock_length n _) hj.2.1 (hno ⟨m, hm_lt⟩), ih (by omega)]
  have hend := hinv word.length (le_refl _)
  rw [List.take_length, hC.2] at hend
  have hrev : ∑ i ∈ Finset.range (g + 1), (List.range n).reverse.getD i 0 =
      ∑ i ∈ Finset.range (g + 1), (n - 1 - g + i) := by
    have h1 : ∑ i ∈ Finset.range (g + 1), (List.range n).reverse.getD i 0 =
        ∑ i ∈ Finset.range (g + 1), (n - 1 - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_reverse (by rw [List.length_range]; omega),
        List.length_range, List.getElem?_range (by omega : n - 1 - i < n)]
      rfl
    rw [h1, ← Finset.sum_range_reflect (fun x => n - 1 - x) (g + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    omega
  rw [hrev] at hend
  have hlt : ∑ i ∈ Finset.range (g + 1), i <
      ∑ i ∈ Finset.range (g + 1), (n - 1 - g + i) := by
    refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ fun i _ => ?_
    omega
  omega

lemma euler_face_bound {n : ℕ} {word : List Crossing} (hn : 2 ≤ n) (hC : Complete n word) :
    triangleCount n word +
      ∑ j : Fin word.length, ((word.get j).width - 1) * ((word.get j).width - 2) / 2 ≤
      (n - 1) * (n - 2) / 2 := by
  classical
  let T := (Finset.univ : Finset (Fin (n - 1) × Fin word.length × Fin word.length)).filter
    (fun t => Triangle word t.1.val t.2.1 t.2.2)
  have hTcard : triangleCount n word = T.card := by
    unfold triangleCount
    rw [← Set.ncard_coe_finset T]
    congr 1; ext t
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hTcard]
  have hfib : T.card = ∑ g : Fin (n - 1),
      ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
        (fun p => Triangle word g.val p.1 p.2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ => ?_
    refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
    · rintro ⟨g', f, l⟩ ht
      simp only [Finset.mem_filter, T, Finset.mem_univ, true_and] at ht ⊢
      rcases ht with ⟨htri, rfl⟩; exact htri
    · rintro ⟨g1, f1, l1⟩ ht1 ⟨g2, f2, l2⟩ ht2 heq
      simp only [Finset.mem_filter] at ht1 ht2
      rcases ht1 with ⟨_, rfl⟩; rcases ht2 with ⟨_, rfl⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨f, l⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(g, f, l), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩, rfl⟩
  have hgap_le : ∀ g : Fin (n - 1),
      ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
        (fun p => Triangle word g.val p.1 p.2)).card + 1 ≤
        (Finset.univ.filter (fun j : Fin word.length => ClosesFace (word.get j) g.val)).card := by
    intro g
    obtain ⟨j0, hj0⟩ := gap_closed_of_complete hC g.isLt
    rw [← card_consec_of_pred (fun j : Fin word.length => ClosesFace (word.get j) g.val)
      ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩]
    refine Nat.add_le_add_right (Finset.card_le_card fun p hp => ?_) 1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hsum_le : T.card + (n - 1) ≤
      ∑ g : Fin (n - 1),
        (Finset.univ.filter (fun j : Fin word.length => ClosesFace (word.get j) g.val)).card := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n - 1)))) (fun g _ => hgap_le g)
    rw [Finset.sum_add_distrib, ← hfib] at h1
    simpa using h1
  have hswap : ∑ g : Fin (n - 1),
      (Finset.univ.filter (fun j : Fin word.length => ClosesFace (word.get j) g.val)).card =
      ∑ j : Fin word.length, ((word.get j).width - 1) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter]
    have hj := hC.1 j
    dsimp only at hj
    have hw : 2 ≤ (word.get j).width := hj.1
    have hbound : (word.get j).startSlot + (word.get j).width ≤ n := hj.2.1
    have hbij : (Finset.univ.filter (fun g : Fin (n - 1) => ClosesFace (word.get j) g.val)).card =
        (Finset.range ((word.get j).width - 1)).card := by
      symm
      refine Finset.card_bij
        (fun k hk => ⟨(word.get j).startSlot + k, by
          simp only [Finset.mem_range] at hk; omega⟩) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold ClosesFace
        change (word.get j).startSlot ≤ (word.get j).startSlot + k ∧
          (word.get j).startSlot + k + 1 < (word.get j).startSlot + (word.get j).width
        omega
      · intro k1 _ k2 _ heq
        have := Fin.mk.inj heq; omega
      · intro g hg
        rw [Finset.mem_filter] at hg
        have hgC : ClosesFace (word.get j) g.val := hg.2
        unfold ClosesFace at hgC
        refine ⟨g.val - (word.get j).startSlot, Finset.mem_range.mpr (by omega), ?_⟩
        apply Fin.ext
        change (word.get j).startSlot + (g.val - (word.get j).startSlot) = g.val
        omega
    rw [hbij, Finset.card_range]
  rw [hswap] at hsum_le
  have hident : ∀ j : Fin word.length,
      ((word.get j).width - 1) + ((word.get j).width - 1) * ((word.get j).width - 2) / 2 =
        (word.get j).width * ((word.get j).width - 1) / 2 := by
    intro j
    have hj := hC.1 j
    dsimp only at hj
    have hw : 2 ≤ (word.get j).width := hj.1
    rcases two_dvd_mul_sub_one ((word.get j).width - 1) with ⟨q1, hq1⟩
    rcases two_dvd_mul_sub_one (word.get j).width with ⟨q2, hq2⟩
    have hmul : (word.get j).width * ((word.get j).width - 1) =
        2 * ((word.get j).width - 1) + ((word.get j).width - 1) * ((word.get j).width - 2) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hw
      rw [hd]; simp; ring
    omega
  have htot : (∑ j : Fin word.length, ((word.get j).width - 1)) +
      (∑ j : Fin word.length, ((word.get j).width - 1) * ((word.get j).width - 2) / 2) =
      n * (n - 1) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hident j), complete_sum_pairs hC]
  rcases two_dvd_mul_sub_one n with ⟨qn, hqn⟩
  rcases two_dvd_mul_sub_one (n - 1) with ⟨qm, hqm⟩
  have hn_ident : n * (n - 1) = 2 * (n - 1) + (n - 1) * (n - 2) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp; ring
  omega

/-! ### Section 3: Segment balance (Lemma C.1) -/

lemma card_segments_add_n {n : ℕ} {word : List Crossing} (heven : Even n) (hC : Complete n word) :
    ((Finset.univ : Finset (Fin n × Fin word.length × Fin word.length)).filter (fun e =>
      e.2.1 < e.2.2 ∧
      (word.get e.2.1).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
      (word.get e.2.2).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
      ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
        ¬ ((word.get k).startSlot ≤ e.1.val ∧
          e.1.val < (word.get k).startSlot + (word.get k).width))).card + n =
      ∑ j : Fin word.length, (word.get j).width := by
  classical
  let isSegP (s : ℕ) (p : Fin word.length × Fin word.length) : Prop :=
    p.1 < p.2 ∧
    (word.get p.1).startSlot ≤ s ∧
    s < (word.get p.1).startSlot + (word.get p.1).width ∧
    (word.get p.2).startSlot ≤ s ∧
    s < (word.get p.2).startSlot + (word.get p.2).width ∧
    ∀ k : Fin word.length, p.1 < k → k < p.2 →
      ¬ ((word.get k).startSlot ≤ s ∧
        s < (word.get k).startSlot + (word.get k).width)
  let S := (Finset.univ : Finset (Fin n × Fin word.length × Fin word.length)).filter
    (fun e => isSegP e.1.val e.2)
  change S.card + n = _
  have hfib : S.card = ∑ s : Fin n,
      ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
        (fun p => isSegP s.val p)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · rintro ⟨s', i, j⟩ he
      simp only [Finset.mem_filter, S, Finset.mem_univ, true_and] at he ⊢
      rcases he with ⟨hseg, rfl⟩; exact hseg
    · rintro ⟨s1, i1, j1⟩ he1 ⟨s2, i2, j2⟩ he2 heq
      simp only [Finset.mem_filter] at he1 he2
      rcases he1 with ⟨_, rfl⟩; rcases he2 with ⟨_, rfl⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨(s, i, j), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩, rfl⟩
  let inB (c : Crossing) (s : ℕ) : Prop := c.startSlot ≤ s ∧ s < c.startSlot + c.width
  have hslot : ∀ s : Fin n,
      ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
        (fun p => isSegP s.val p)).card + 1 =
        (Finset.univ.filter (fun j : Fin word.length => inB (word.get j) s.val)).card := by
    intro s
    obtain ⟨j0, hj0⟩ := slot_hit_of_even heven hC s.isLt
    have hpred : ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
        (fun p => isSegP s.val p)) =
      ((Finset.univ : Finset (Fin word.length × Fin word.length)).filter (fun p =>
        p.1 < p.2 ∧ inB (word.get p.1) s.val ∧ inB (word.get p.2) s.val ∧
          ∀ k : Fin word.length, p.1 < k → k < p.2 → ¬ inB (word.get k) s.val)) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSegP, inB]; tauto
    rw [hpred]
    exact card_consec_of_pred (fun j : Fin word.length => inB (word.get j) s.val)
      ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  have hsum1 : (∑ s : Fin n,
      (((Finset.univ : Finset (Fin word.length × Fin word.length)).filter
        (fun p => isSegP s.val p)).card + 1)) = S.card + n := by
    rw [Finset.sum_add_distrib, ← hfib]
    simp
  rw [← hsum1]
  simp_rw [hslot, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.card_filter]
  have hj := hC.1 j
  dsimp only at hj
  have hbound : (word.get j).startSlot + (word.get j).width ≤ n := hj.2.1
  have hbij : (Finset.univ.filter (fun s : Fin n => inB (word.get j) s.val)).card =
      (Finset.range (word.get j).width).card := by
    symm
    refine Finset.card_bij
      (fun k hk => ⟨(word.get j).startSlot + k, by simp only [Finset.mem_range] at hk; omega⟩)
      ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range] at hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only [inB]
      omega
    · intro k1 _ k2 _ heq; have := Fin.mk.inj heq; omega
    · intro s hs
      rw [Finset.mem_filter] at hs
      have hsB : inB (word.get j) s.val := hs.2
      dsimp only [inB] at hsB
      refine ⟨s.val - (word.get j).startSlot, Finset.mem_range.mpr (by omega), ?_⟩
      apply Fin.ext
      change (word.get j).startSlot + (s.val - (word.get j).startSlot) = s.val
      omega
  rw [hbij, Finset.card_range]

lemma triangle_closing_unique {word : List Crossing} {g : ℕ}
    {f1 l1 f2 l2 i j : Fin word.length}
    (ht1 : Triangle word g f1 l1) (ht2 : Triangle word g f2 l2)
    (hij : i < j) (h1i : f1 ≤ i) (hj1 : j ≤ l1) (h2i : f2 ≤ i) (hj2 : j ≤ l2) :
    f1 = f2 ∧ l1 = l2 := by
  have hf : f1 = f2 := by
    rcases lt_trichotomy f1 f2 with hlt | heq | hgt
    · exact False.elim (ht1.2.2.2.1 f2 hlt (lt_of_le_of_lt h2i (lt_of_lt_of_le hij hj1)) ht2.2.1)
    · exact heq
    · exact False.elim (ht2.2.2.2.1 f1 hgt (lt_of_le_of_lt h1i (lt_of_lt_of_le hij hj2)) ht1.2.1)
  subst hf
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy l1 l2 with hlt | heq | hgt
  · exact False.elim (ht2.2.2.2.1 l1 (lt_of_le_of_lt h1i (lt_of_lt_of_le hij hj1)) hlt ht1.2.2.1)
  · exact heq
  · exact False.elim (ht1.2.2.2.1 l2 (lt_of_le_of_lt h2i (lt_of_lt_of_le hij hj2)) hgt ht2.2.2.1)

set_option maxHeartbeats 400000 in
lemma triangle_incident_segments_card {n : ℕ} {word : List Crossing} (hC : Complete n word)
    {g : ℕ} (hg : g < n - 1) {f l : Fin word.length} (htri : Triangle word g f l) :
    ((Finset.univ : Finset (Fin n × Fin word.length × Fin word.length)).filter (fun e =>
      (e.2.1 < e.2.2 ∧
        (word.get e.2.1).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
        (word.get e.2.2).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
        ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
          ¬ ((word.get k).startSlot ≤ e.1.val ∧
            e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
      (e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)).card = 3 := by
  classical
  obtain ⟨hfl, hfC, hlC, hnoC, m, ⟨hfm, hml, hmT⟩, hm_uniq⟩ := htri
  unfold ClosesFace at hfC hlC
  have hmw : 2 ≤ (word.get m).width := by have hm := hC.1 m; dsimp only at hm; exact hm.1
  let g0 : Fin n := ⟨g, by omega⟩
  let g1 : Fin n := ⟨g + 1, by omega⟩
  have hg0 : g0.val = g := rfl
  have hg1 : g1.val = g + 1 := rfl
  have hinB_g0 : ∀ k : Fin word.length, f < k → k < l →
      ((word.get k).startSlot ≤ g ∧ g < (word.get k).startSlot + (word.get k).width) →
      k = m ∧ (word.get m).startSlot + (word.get m).width = g + 1 := by
    intro k hfk hkl hkB
    have hnc := hnoC k hfk hkl
    unfold ClosesFace at hnc
    have hkeq : (word.get k).startSlot + (word.get k).width = g + 1 := by omega
    have hk_eq_m : k = m := hm_uniq k ⟨hfk, hkl, Or.inr hkeq⟩
    subst hk_eq_m
    exact ⟨rfl, hkeq⟩
  have hinB_g1 : ∀ k : Fin word.length, f < k → k < l →
      ((word.get k).startSlot ≤ g + 1 ∧ g + 1 < (word.get k).startSlot + (word.get k).width) →
      k = m ∧ (word.get m).startSlot = g + 1 := by
    intro k hfk hkl hkB
    have hnc := hnoC k hfk hkl
    unfold ClosesFace at hnc
    have hkeq : (word.get k).startSlot = g + 1 := by omega
    have hk_eq_m : k = m := hm_uniq k ⟨hfk, hkl, Or.inl hkeq⟩
    subst hk_eq_m
    exact ⟨rfl, hkeq⟩
  rcases hmT with hm_top | hm_bot
  · have hSt_eq : ((Finset.univ : Finset (Fin n × Fin word.length × Fin word.length)).filter (fun e =>
        (e.2.1 < e.2.2 ∧
          (word.get e.2.1).startSlot ≤ e.1.val ∧
          e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
          (word.get e.2.2).startSlot ≤ e.1.val ∧
          e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
          ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
            ¬ ((word.get k).startSlot ≤ e.1.val ∧
              e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
        (e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)) =
        ({(g0, f, l), (g1, f, m), (g1, m, l)} : Finset _) := by
      ext ⟨s, i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hij, hi1, hi2, hj1, hj2, hmid⟩, hor, hfi, hjl⟩
        rcases hor with hs0 | hs1
        · have hsg0 : s = g0 := Fin.ext hs0
          have hif : i = f := by
            rcases eq_or_lt_of_le hfi with rfl | hlt
            · rfl
            · obtain ⟨_, hbad⟩ := hinB_g0 i hlt (lt_of_lt_of_le hij hjl) ⟨by omega, by omega⟩
              omega
          have hjl_eq : j = l := by
            rcases eq_or_lt_of_le hjl with rfl | hlt
            · rfl
            · obtain ⟨_, hbad⟩ := hinB_g0 j (lt_of_le_of_lt hfi hij) hlt ⟨by omega, by omega⟩
              omega
          exact Or.inl (by subst hsg0 hif hjl_eq; rfl)
        · have hsg1 : s = g1 := Fin.ext hs1
          rcases eq_or_lt_of_le hfi with rfl | hfi_lt
          · rcases eq_or_lt_of_le hjl with rfl | hjl_lt
            · exfalso
              exact hmid m hfm hml ⟨by omega, by omega⟩
            · obtain ⟨rfl, _⟩ := hinB_g1 j hij hjl_lt ⟨by omega, by omega⟩
              exact Or.inr (Or.inl (by subst hsg1; rfl))
          · obtain ⟨rfl, _⟩ := hinB_g1 i hfi_lt (lt_of_lt_of_le hij hjl) ⟨by omega, by omega⟩
            rcases eq_or_lt_of_le hjl with rfl | hjl_lt
            · exact Or.inr (Or.inr (by subst hsg1; rfl))
            · obtain ⟨hjm, _⟩ := hinB_g1 j (lt_trans hfi_lt hij) hjl_lt ⟨by omega, by omega⟩
              subst hjm
              exact absurd hij (lt_irrefl _)
      · rintro (heq | heq | heq) <;> cases heq
        · refine ⟨⟨hfl, by rw [hg0]; omega, by rw [hg0]; omega, by rw [hg0]; omega,
            by rw [hg0]; omega, fun k h1 h2 hkB => ?_⟩, Or.inl hg0, le_refl _, le_refl _⟩
          rw [hg0] at hkB
          obtain ⟨_, hbad⟩ := hinB_g0 k h1 h2 hkB
          omega
        · refine ⟨⟨hfm, by rw [hg1]; omega, by rw [hg1]; omega, by rw [hg1]; omega,
            by rw [hg1]; omega, fun k h1 h2 hkB => ?_⟩, Or.inr hg1, le_refl _, le_of_lt hml⟩
          rw [hg1] at hkB
          obtain ⟨rfl, _⟩ := hinB_g1 k h1 (lt_trans h2 hml) hkB
          exact lt_irrefl _ h2
        · refine ⟨⟨hml, by rw [hg1]; omega, by rw [hg1]; omega, by rw [hg1]; omega,
            by rw [hg1]; omega, fun k h1 h2 hkB => ?_⟩, Or.inr hg1, le_of_lt hfm, le_refl _⟩
          rw [hg1] at hkB
          obtain ⟨rfl, _⟩ := hinB_g1 k (lt_trans hfm h1) h2 hkB
          exact lt_irrefl _ h1
    rw [hSt_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro hmem
      have heq := Finset.mem_singleton.mp hmem
      have : f = m := (Prod.mk.inj (Prod.mk.inj heq).2).1
      exact absurd this (ne_of_lt hfm)
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (heq | heq) <;>
        { have : g0.val = g1.val := congrArg Fin.val (Prod.mk.inj heq).1; dsimp [g0, g1] at this; omega }
  · have hSt_eq : ((Finset.univ : Finset (Fin n × Fin word.length × Fin word.length)).filter (fun e =>
        (e.2.1 < e.2.2 ∧
          (word.get e.2.1).startSlot ≤ e.1.val ∧
          e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
          (word.get e.2.2).startSlot ≤ e.1.val ∧
          e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
          ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
            ¬ ((word.get k).startSlot ≤ e.1.val ∧
              e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
        (e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)) =
        ({(g0, f, m), (g0, m, l), (g1, f, l)} : Finset _) := by
      ext ⟨s, i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hij, hi1, hi2, hj1, hj2, hmid⟩, hor, hfi, hjl⟩
        rcases hor with hs0 | hs1
        · have hsg0 : s = g0 := Fin.ext hs0
          rcases eq_or_lt_of_le hfi with rfl | hfi_lt
          · rcases eq_or_lt_of_le hjl with rfl | hjl_lt
            · exfalso
              exact hmid m hfm hml ⟨by omega, by omega⟩
            · obtain ⟨rfl, _⟩ := hinB_g0 j hij hjl_lt ⟨by omega, by omega⟩
              exact Or.inl (by subst hsg0; rfl)
          · obtain ⟨rfl, _⟩ := hinB_g0 i hfi_lt (lt_of_lt_of_le hij hjl) ⟨by omega, by omega⟩
            rcases eq_or_lt_of_le hjl with rfl | hjl_lt
            · exact Or.inr (Or.inl (by subst hsg0; rfl))
            · obtain ⟨hjm, _⟩ := hinB_g0 j (lt_trans hfi_lt hij) hjl_lt ⟨by omega, by omega⟩
              subst hjm
              exact absurd hij (lt_irrefl _)
        · have hsg1 : s = g1 := Fin.ext hs1
          have hif : i = f := by
            rcases eq_or_lt_of_le hfi with rfl | hlt
            · rfl
            · obtain ⟨_, hbad⟩ := hinB_g1 i hlt (lt_of_lt_of_le hij hjl) ⟨by omega, by omega⟩
              omega
          have hjl_eq : j = l := by
            rcases eq_or_lt_of_le hjl with rfl | hlt
            · rfl
            · obtain ⟨_, hbad⟩ := hinB_g1 j (lt_of_le_of_lt hfi hij) hlt ⟨by omega, by omega⟩
              omega
          exact Or.inr (Or.inr (by subst hsg1 hif hjl_eq; rfl))
      · rintro (heq | heq | heq) <;> cases heq
        · refine ⟨⟨hfm, by rw [hg0]; omega, by rw [hg0]; omega, by rw [hg0]; omega,
            by rw [hg0]; omega, fun k h1 h2 hkB => ?_⟩, Or.inl hg0, le_refl _, le_of_lt hml⟩
          rw [hg0] at hkB
          obtain ⟨rfl, _⟩ := hinB_g0 k h1 (lt_trans h2 hml) hkB
          exact lt_irrefl _ h2
        · refine ⟨⟨hml, by rw [hg0]; omega, by rw [hg0]; omega, by rw [hg0]; omega,
            by rw [hg0]; omega, fun k h1 h2 hkB => ?_⟩, Or.inl hg0, le_of_lt hfm, le_refl _⟩
          rw [hg0] at hkB
          obtain ⟨rfl, _⟩ := hinB_g0 k (lt_trans hfm h1) h2 hkB
          exact lt_irrefl _ h1
        · refine ⟨⟨hfl, by rw [hg1]; omega, by rw [hg1]; omega, by rw [hg1]; omega,
            by rw [hg1]; omega, fun k h1 h2 hkB => ?_⟩, Or.inr hg1, le_refl _, le_refl _⟩
          rw [hg1] at hkB
          obtain ⟨_, hbad⟩ := hinB_g1 k h1 h2 hkB
          omega
    rw [hSt_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro hmem
      have heq := Finset.mem_singleton.mp hmem
      have : g0.val = g1.val := congrArg Fin.val (Prod.mk.inj heq).1
      dsimp [g0, g1] at this; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (heq | heq)
      · have : f = m := (Prod.mk.inj (Prod.mk.inj heq).2).1
        exact absurd this (ne_of_lt hfm)
      · have : g0.val = g1.val := congrArg Fin.val (Prod.mk.inj heq).1
        dsimp [g0, g1] at this; omega

set_option maxHeartbeats 400000 in
lemma segment_balance {n : ℕ} {word : List Crossing} (hn : 2 ≤ n) (heven : Even n)
    (hC : Complete n word) :
    let isSeg (e : Fin n × Fin word.length × Fin word.length) : Prop :=
      e.2.1 < e.2.2 ∧
      (word.get e.2.1).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
      (word.get e.2.2).startSlot ≤ e.1.val ∧
      e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
      ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
        ¬ ((word.get k).startSlot ≤ e.1.val ∧
          e.1.val < (word.get k).startSlot + (word.get k).width)
    let unused := {e | isSeg e ∧ ∀ (g : ℕ) (f l : Fin word.length),
      g < n - 1 → Triangle word g f l →
      ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)}.ncard
    let double := {e | isSeg e ∧ 0 < e.1.val ∧ e.1.val < n - 1 ∧
      (∃ f1 l1 : Fin word.length, Triangle word (e.1.val - 1) f1 l1 ∧ f1 ≤ e.2.1 ∧ e.2.2 ≤ l1) ∧
      (∃ f2 l2 : Fin word.length, Triangle word e.1.val f2 l2 ∧ f2 ≤ e.2.1 ∧ e.2.2 ≤ l2)}.ncard
    let multCharge := ∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 2)
    3 * triangleCount n word + unused + multCharge = n * (n - 2) + double := by
  classical
  intro isSeg unused double multCharge
  let S := (Finset.univ : Finset (Fin n × Fin word.length × Fin word.length)).filter isSeg
  let topP (e : Fin n × Fin word.length × Fin word.length) : Prop :=
    0 < e.1.val ∧ ∃ f1 l1 : Fin word.length, Triangle word (e.1.val - 1) f1 l1 ∧ f1 ≤ e.2.1 ∧ e.2.2 ≤ l1
  let botP (e : Fin n × Fin word.length × Fin word.length) : Prop :=
    e.1.val < n - 1 ∧ ∃ f2 l2 : Fin word.length, Triangle word e.1.val f2 l2 ∧ f2 ≤ e.2.1 ∧ e.2.2 ≤ l2
  let A := S.filter topP
  let B := S.filter botP
  let U := S.filter (fun e => ¬ topP e ∧ ¬ botP e)
  let D := S.filter (fun e => topP e ∧ botP e)
  have hU_eq : unused = U.card := by
    dsimp [unused, U, S]
    rw [← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    change (isSeg e ∧ ∀ (g : ℕ) (f l : Fin word.length),
      g < n - 1 → Triangle word g f l →
      ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)) ↔
      isSeg e ∧ ¬ topP e ∧ ¬ botP e
    refine ⟨fun ⟨hs, hall⟩ => ⟨hs, ?_, ?_⟩, fun ⟨hs, hnt, hnb⟩ => ⟨hs, ?_⟩⟩
    · rintro ⟨hpos, f1, l1, htri, hf1, hl1⟩
      exact hall (e.1.val - 1) f1 l1 (by have := e.1.isLt; omega) htri ⟨Or.inr (by omega), hf1, hl1⟩
    · rintro ⟨hlt, f2, l2, htri, hf2, hl2⟩
      exact hall e.1.val f2 l2 hlt htri ⟨Or.inl rfl, hf2, hl2⟩
    · intro g f l hg htri ⟨hor, hf, hl⟩
      rcases hor with rfl | heq
      · exact hnb ⟨hg, f, l, htri, hf, hl⟩
      · exact hnt ⟨by omega, f, l, by rwa [heq, Nat.add_sub_cancel], hf, hl⟩
  have hD_eq : double = D.card := by
    dsimp [double, D, S]
    rw [← Set.ncard_coe_finset]
    congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    change (isSeg e ∧ 0 < e.1.val ∧ e.1.val < n - 1 ∧
      (∃ f1 l1 : Fin word.length, Triangle word (e.1.val - 1) f1 l1 ∧ f1 ≤ e.2.1 ∧ e.2.2 ≤ l1) ∧
      (∃ f2 l2 : Fin word.length, Triangle word e.1.val f2 l2 ∧ f2 ≤ e.2.1 ∧ e.2.2 ≤ l2)) ↔
      isSeg e ∧ topP e ∧ botP e
    dsimp [topP, botP]
    tauto
  have hABUD : A.card + B.card + U.card = S.card + D.card := by
    have h1 : (A ∪ B).card + (A ∩ B).card = A.card + B.card := Finset.card_union_add_card_inter A B
    have hD_inter : D = A ∩ B := by
      ext e; simp only [D, A, B, Finset.mem_inter, Finset.mem_filter]; tauto
    have hU_sdiff : U = S \ (A ∪ B) := by
      ext e
      simp only [U, A, B, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
      by_cases he : e ∈ S <;> simp [he, not_or]
    have hsub : A ∪ B ⊆ S := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have h2 : (A ∪ B).card + (S \ (A ∪ B)).card = S.card := by
      rw [Nat.add_comm, Finset.card_sdiff_add_card_eq_card hsub]
    rw [hD_inter, hU_sdiff]; omega
  let T := (Finset.univ : Finset (Fin (n - 1) × Fin word.length × Fin word.length)).filter
    (fun t => Triangle word t.1.val t.2.1 t.2.2)
  have hT_eq : triangleCount n word = T.card := by
    unfold triangleCount
    rw [← Set.ncard_coe_finset T]
    congr 1; ext t
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  let incA (t : Fin (n - 1) × Fin word.length × Fin word.length)
      (e : Fin n × Fin word.length × Fin word.length) : Prop :=
    e.1.val = t.1.val + 1 ∧ t.2.1 ≤ e.2.1 ∧ e.2.2 ≤ t.2.2
  let incB (t : Fin (n - 1) × Fin word.length × Fin word.length)
      (e : Fin n × Fin word.length × Fin word.length) : Prop :=
    e.1.val = t.1.val ∧ t.2.1 ≤ e.2.1 ∧ e.2.2 ≤ t.2.2
  have hA_sum : A.card = ∑ t ∈ T, (S.filter (fun e => incA t e)).card := by
    have h1 : A.card = ∑ e ∈ S, (if topP e then 1 else 0) := by
      dsimp [A]; rw [Finset.card_filter]
    rw [h1]
    have h2 : ∀ e ∈ S, (if topP e then 1 else 0) = (T.filter (fun t => incA t e)).card := by
      intro e he
      have hij : e.2.1 < e.2.2 := ((Finset.mem_filter.mp he).2).1
      by_cases htop : topP e
      · rw [if_pos htop]
        rcases htop with ⟨hpos, f1, l1, htri, hf1, hl1⟩
        let t0 : Fin (n - 1) × Fin word.length × Fin word.length :=
          (⟨e.1.val - 1, by have := e.1.isLt; omega⟩, f1, l1)
        have hsing : T.filter (fun t => incA t e) = {t0} := by
          ext ⟨g, f, l⟩
          simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, Finset.mem_singleton, incA]
          constructor
          · rintro ⟨ht, hval, hf, hl⟩
            have hg : g.val = e.1.val - 1 := by omega
            have ht' : Triangle word (e.1.val - 1) f l := by rwa [← hg]
            obtain ⟨rfl, rfl⟩ := triangle_closing_unique htri ht' hij hf1 hl1 hf hl
            exact Prod.ext (Fin.ext hg) rfl
          · intro heq
            rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            exact ⟨htri, by change e.1.val = e.1.val - 1 + 1; omega, hf1, hl1⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg htop, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨g, f, l⟩ ht ⟨hval, hf, hl⟩
        have htri : Triangle word g.val f l := (Finset.mem_filter.mp ht).2
        exact htop ⟨by omega, f, l, by rw [hval, Nat.add_sub_cancel]; exact htri, hf, hl⟩
    rw [Finset.sum_congr rfl h2]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hB_sum : B.card = ∑ t ∈ T, (S.filter (fun e => incB t e)).card := by
    have h1 : B.card = ∑ e ∈ S, (if botP e then 1 else 0) := by
      dsimp [B]; rw [Finset.card_filter]
    rw [h1]
    have h2 : ∀ e ∈ S, (if botP e then 1 else 0) = (T.filter (fun t => incB t e)).card := by
      intro e he
      have hij : e.2.1 < e.2.2 := ((Finset.mem_filter.mp he).2).1
      by_cases hbot : botP e
      · rw [if_pos hbot]
        rcases hbot with ⟨hlt, f2, l2, htri, hf2, hl2⟩
        let t0 : Fin (n - 1) × Fin word.length × Fin word.length := (⟨e.1.val, hlt⟩, f2, l2)
        have hsing : T.filter (fun t => incB t e) = {t0} := by
          ext ⟨g, f, l⟩
          simp only [Finset.mem_filter, T, Finset.mem_univ, true_and, Finset.mem_singleton, incB]
          constructor
          · rintro ⟨ht, hval, hf, hl⟩
            have hg : g.val = e.1.val := hval.symm
            have ht' : Triangle word e.1.val f l := by rwa [← hg]
            obtain ⟨rfl, rfl⟩ := triangle_closing_unique htri ht' hij hf2 hl2 hf hl
            exact Prod.ext (Fin.ext hg) rfl
          · intro heq
            rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
            rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            exact ⟨htri, rfl, hf2, hl2⟩
        rw [hsing, Finset.card_singleton]
      · rw [if_neg hbot, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨g, f, l⟩ ht ⟨hval, hf, hl⟩
        have htri : Triangle word g.val f l := (Finset.mem_filter.mp ht).2
        exact hbot ⟨by rw [hval]; exact g.isLt, f, l, by rwa [hval], hf, hl⟩
    rw [Finset.sum_congr rfl h2]
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hAB_three : A.card + B.card = 3 * T.card := by
    rw [hA_sum, hB_sum, ← Finset.sum_add_distrib]
    have h3 : ∀ t ∈ T, (S.filter (fun e => incA t e)).card + (S.filter (fun e => incB t e)).card = 3 := by
      rintro ⟨g, f, l⟩ ht
      have htri : Triangle word g.val f l := (Finset.mem_filter.mp ht).2
      have hdisj : Disjoint (S.filter (fun e => incA (g, f, l) e))
          (S.filter (fun e => incB (g, f, l) e)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have ha := (Finset.mem_filter.mp h1).2.1
        have hb := (Finset.mem_filter.mp h2).2.1
        dsimp at ha hb; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion : S.filter (fun e => incA (g, f, l) e) ∪ S.filter (fun e => incB (g, f, l) e) =
          Finset.univ.filter (fun e => isSeg e ∧
            (e.1.val = g.val ∨ e.1.val = g.val + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, S, Finset.mem_univ, true_and, incA, incB]
        tauto
      rw [hunion]
      exact triangle_incident_segments_card hC g.isLt htri
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hScard : S.card + n = ∑ j : Fin word.length, (word.get j).width :=
    card_segments_add_n heven hC
  have hw_ident : ∀ j : Fin word.length,
      (word.get j).width + (word.get j).width * ((word.get j).width - 2) =
        (word.get j).width * ((word.get j).width - 1) := by
    intro j
    have hj := hC.1 j
    dsimp only at hj
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj.1
    rw [hd]; simp; ring
  have hsum_mc : (∑ j : Fin word.length, (word.get j).width) + multCharge = n * (n - 1) := by
    change (∑ j : Fin word.length, (word.get j).width) +
      (∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 2)) = n * (n - 1)
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun j _ => hw_ident j), complete_sum_mul_pred hC]
  have hn_mul : n * (n - 1) = n + n * (n - 2) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp; ring
  rw [hT_eq, hU_eq, hD_eq]
  omega

/-! ### Section 4: Double segments require a multiple endpoint (Lemma C.2) -/

lemma foldl_take_succ (n : ℕ) (word : List Crossing) (k : Fin word.length) :
    (word.take (k.val + 1)).foldl reverseBlock (List.range n) =
      reverseBlock ((word.take k.val).foldl reverseBlock (List.range n)) (word.get k) := by
  have htake : word.take (k.val + 1) = word.take k.val ++ [word.get k] := by
    rw [List.take_add_one, List.getElem?_eq_getElem k.isLt]
    simp
  rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma foldl_getD_eq_of_no_inB {n : ℕ} {word : List Crossing} (hC : Complete n word)
    {s a b : ℕ} (hs : s < n) (hab : a ≤ b) (hb : b ≤ word.length)
    (hno : ∀ k : Fin word.length, a ≤ k.val → k.val < b →
      ¬ ((word.get k).startSlot ≤ s ∧ s < (word.get k).startSlot + (word.get k).width)) :
    ((word.take b).foldl reverseBlock (List.range n)).getD s 0 =
      ((word.take a).foldl reverseBlock (List.range n)).getD s 0 := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hm_lt : m < word.length := by omega
      rw [foldl_take_succ n word ⟨m, hm_lt⟩]
      have hj := hC.1 ⟨m, hm_lt⟩
      dsimp only at hj
      rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hj.2.1 hs]
      rw [if_neg (hno ⟨m, hm_lt⟩ (by dsimp; omega) (by dsimp; omega))]
      exact ih (by omega) (by omega) (fun k hk1 hk2 => hno k hk1 (by omega))

lemma ord_before_closes {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (k : Fin word.length) {g : ℕ} (hc : ClosesFace (word.get k) g) :
    ((word.take k.val).foldl reverseBlock (List.range n)).getD g 0 <
      ((word.take k.val).foldl reverseBlock (List.range n)).getD (g + 1) 0 := by
  have hk := hC.1 k
  dsimp only at hk
  unfold ClosesFace at hc
  exact hk.2.2 g (g + 1) hc.1 (by omega) hc.2

lemma ord_after_closes {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (k : Fin word.length) {g : ℕ} (hc : ClosesFace (word.get k) g) :
    ((word.take (k.val + 1)).foldl reverseBlock (List.range n)).getD (g + 1) 0 <
      ((word.take (k.val + 1)).foldl reverseBlock (List.range n)).getD g 0 := by
  have hk := hC.1 k
  dsimp only at hk
  unfold ClosesFace at hc
  rw [foldl_take_succ n word k]
  rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hk.2.1 (by omega : g + 1 < n)]
  rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hk.2.1 (by omega : g < n)]
  rw [if_pos ⟨by omega, hc.2⟩, if_pos ⟨hc.1, by omega⟩]
  exact hk.2.2 _ _ (by omega) (by omega) (by omega)

lemma ord_after_width_two {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (k : Fin word.length) {u : ℕ} (hs : (word.get k).startSlot = u) (hw : (word.get k).width = 2) :
    ((word.take (k.val + 1)).foldl reverseBlock (List.range n)).getD u 0 =
      ((word.take k.val).foldl reverseBlock (List.range n)).getD (u + 1) 0 ∧
    ((word.take (k.val + 1)).foldl reverseBlock (List.range n)).getD (u + 1) 0 =
      ((word.take k.val).foldl reverseBlock (List.range n)).getD u 0 := by
  have hk := hC.1 k
  dsimp only at hk
  have hbound : u + 2 ≤ n := by have := hk.2.1; omega
  rw [foldl_take_succ n word k]
  constructor
  · rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hk.2.1 (by omega : u < n)]
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2; omega
  · rw [reverseBlock_getD _ _ (foldl_reverseBlock_length n _) hk.2.1 (by omega : u + 1 < n)]
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2; omega

set_option maxHeartbeats 800000 in
lemma no_double_of_width_two {n : ℕ} {word : List Crossing} (hC : Complete n word)
    {s : ℕ} {i j f1 l1 f2 l2 : Fin word.length}
    (hs0 : 0 < s) (hsn : s < n - 1) (hij : i < j)
    (hiB : (word.get i).startSlot ≤ s ∧ s < (word.get i).startSlot + (word.get i).width)
    (hjB : (word.get j).startSlot ≤ s ∧ s < (word.get j).startSlot + (word.get j).width)
    (hiw : (word.get i).width = 2) (hjw : (word.get j).width = 2)
    (ht1 : Triangle word (s - 1) f1 l1) (h1i : f1 ≤ i) (hj1 : j ≤ l1)
    (ht2 : Triangle word s f2 l2) (h2i : f2 ≤ i) (hj2 : j ≤ l2) : False := by
  obtain ⟨_, hf1C, hl1C, hno1, m1, ⟨hfm1, hml1, hm1T⟩, hm1_uniq⟩ := ht1
  obtain ⟨_, hf2C, hl2C, hno2, m2, ⟨hfm2, hml2, hm2T⟩, hm2_uniq⟩ := ht2
  have hi_cases : (word.get i).startSlot = s - 1 ∨ (word.get i).startSlot = s := by omega
  have hj_cases : (word.get j).startSlot = s - 1 ∨ (word.get j).startSlot = s := by omega
  rcases hi_cases with his | his <;> rcases hj_cases with hjs | hjs
  · -- Both (s - 1, 2): both touch s strictly inside (f2, l2)
    have hf2i : f2 < i := lt_of_le_of_ne h2i fun heq => by
      subst heq; unfold ClosesFace at hf2C; omega
    have hjl2 : j < l2 := lt_of_le_of_ne hj2 fun heq => by
      subst heq; unfold ClosesFace at hl2C; omega
    have him2 : i = m2 := hm2_uniq i ⟨hf2i, lt_trans hij hjl2, Or.inr (by omega)⟩
    have hjm2 : j = m2 := hm2_uniq j ⟨lt_trans hf2i hij, hjl2, Or.inr (by omega)⟩
    exact absurd (him2.trans hjm2.symm) (ne_of_lt hij)
  · -- i = (s - 1, 2), j = (s, 2)
    have hif1 : i = f1 := by
      rcases eq_or_lt_of_le h1i with rfl | hlt
      · rfl
      · exact False.elim (hno1 i hlt (lt_of_lt_of_le hij hj1) ⟨by omega, by omega⟩)
    have hjl2 : j = l2 := by
      rcases eq_or_lt_of_le hj2 with rfl | hlt
      · rfl
      · exact False.elim (hno2 j (lt_of_le_of_lt h2i hij) hlt ⟨by omega, by omega⟩)
    subst hif1 hjl2
    have hf2i : f2 < i := lt_of_le_of_ne h2i fun heq => by
      subst heq; unfold ClosesFace at hf2C; omega
    have hjl1 : j < l1 := lt_of_le_of_ne hj1 fun heq => by
      subst heq; unfold ClosesFace at hl1C; omega
    have him2 : i = m2 := hm2_uniq i ⟨hf2i, hij, Or.inr (by omega)⟩
    have hjm1 : j = m1 := hm1_uniq j ⟨hij, hjl1, Or.inl (by omega)⟩
    subst him2 hjm1
    have hxy : ((word.take (f2.val + 1)).foldl reverseBlock (List.range n)).getD (s + 1) 0 <
        ((word.take (f2.val + 1)).foldl reverseBlock (List.range n)).getD s 0 :=
      ord_after_closes hC f2 hf2C
    have hy1 : ((word.take i.val).foldl reverseBlock (List.range n)).getD s 0 =
        ((word.take (f2.val + 1)).foldl reverseBlock (List.range n)).getD s 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt i.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno2 k (by omega) (lt_trans (show k < i from hk2) hij)
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot + (word.get k).width = s + 1 := by omega
      have hkm : k = i := hm2_uniq k ⟨by omega, lt_trans (show k < i from hk2) hij, Or.inr hkeq⟩
      subst hkm; exact Nat.lt_irrefl _ hk2
    have hy2 : ((word.take (i.val + 1)).foldl reverseBlock (List.range n)).getD (s - 1) 0 =
        ((word.take i.val).foldl reverseBlock (List.range n)).getD s 0 := by
      have hsw := ord_after_width_two hC i his hiw
      simpa [Nat.sub_add_cancel hs0] using hsw.1
    have hy3 : ((word.take l1.val).foldl reverseBlock (List.range n)).getD (s - 1) 0 =
        ((word.take (i.val + 1)).foldl reverseBlock (List.range n)).getD (s - 1) 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt l1.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno1 k (by omega) hk2
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot + (word.get k).width = s := by omega
      have hkm : k = j := hm1_uniq k ⟨by omega, hk2, Or.inr (by omega)⟩
      subst hkm; omega
    have hx1 : ((word.take j.val).foldl reverseBlock (List.range n)).getD (s + 1) 0 =
        ((word.take (f2.val + 1)).foldl reverseBlock (List.range n)).getD (s + 1) 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt j.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno2 k (by omega) hk2
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot = s + 1 := by omega
      have hkm : k = i := hm2_uniq k ⟨by omega, hk2, Or.inl hkeq⟩
      subst hkm; omega
    have hx2 : ((word.take (j.val + 1)).foldl reverseBlock (List.range n)).getD s 0 =
        ((word.take j.val).foldl reverseBlock (List.range n)).getD (s + 1) 0 :=
      (ord_after_width_two hC j hjs hjw).1
    have hx3 : ((word.take l1.val).foldl reverseBlock (List.range n)).getD s 0 =
        ((word.take (j.val + 1)).foldl reverseBlock (List.range n)).getD s 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt l1.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno1 k (lt_trans hij (show j < k by omega)) hk2
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot = s := by omega
      have hkm : k = j := hm1_uniq k ⟨lt_trans hij (show j < k by omega), hk2, Or.inl (by omega)⟩
      subst hkm; omega
    have hyx : ((word.take l1.val).foldl reverseBlock (List.range n)).getD (s - 1) 0 <
        ((word.take l1.val).foldl reverseBlock (List.range n)).getD s 0 := by
      simpa [Nat.sub_add_cancel hs0] using ord_before_closes hC l1 hl1C
    omega
  · -- i = (s, 2), j = (s - 1, 2)
    have hif2 : i = f2 := by
      rcases eq_or_lt_of_le h2i with rfl | hlt
      · rfl
      · exact False.elim (hno2 i hlt (lt_of_lt_of_le hij hj2) ⟨by omega, by omega⟩)
    have hjl1 : j = l1 := by
      rcases eq_or_lt_of_le hj1 with rfl | hlt
      · rfl
      · exact False.elim (hno1 j (lt_of_le_of_lt h1i hij) hlt ⟨by omega, by omega⟩)
    subst hif2 hjl1
    have hf1i : f1 < i := lt_of_le_of_ne h1i fun heq => by
      subst heq; unfold ClosesFace at hf1C; omega
    have hjl2 : j < l2 := lt_of_le_of_ne hj2 fun heq => by
      subst heq; unfold ClosesFace at hl2C; omega
    have him1 : i = m1 := hm1_uniq i ⟨hf1i, hij, Or.inl (by omega)⟩
    have hjm2 : j = m2 := hm2_uniq j ⟨hij, hjl2, Or.inr (by omega)⟩
    subst him1 hjm2
    have hxy : ((word.take (f1.val + 1)).foldl reverseBlock (List.range n)).getD s 0 <
        ((word.take (f1.val + 1)).foldl reverseBlock (List.range n)).getD (s - 1) 0 := by
      simpa [Nat.sub_add_cancel hs0] using ord_after_closes hC f1 hf1C
    have hy1 : ((word.take j.val).foldl reverseBlock (List.range n)).getD (s - 1) 0 =
        ((word.take (f1.val + 1)).foldl reverseBlock (List.range n)).getD (s - 1) 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt j.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno1 k (by omega) hk2
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot + (word.get k).width = s := by omega
      have hkm : k = i := hm1_uniq k ⟨by omega, hk2, Or.inr (by omega)⟩
      subst hkm; omega
    have hy2 : ((word.take (j.val + 1)).foldl reverseBlock (List.range n)).getD s 0 =
        ((word.take j.val).foldl reverseBlock (List.range n)).getD (s - 1) 0 := by
      have hsw := ord_after_width_two hC j hjs hjw
      simpa [Nat.sub_add_cancel hs0] using hsw.2
    have hy3 : ((word.take l2.val).foldl reverseBlock (List.range n)).getD s 0 =
        ((word.take (j.val + 1)).foldl reverseBlock (List.range n)).getD s 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt l2.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno2 k (lt_trans hij (show j < k by omega)) hk2
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot + (word.get k).width = s + 1 := by omega
      have hkm : k = j := hm2_uniq k ⟨lt_trans hij (show j < k by omega), hk2, Or.inr hkeq⟩
      subst hkm; omega
    have hx1 : ((word.take i.val).foldl reverseBlock (List.range n)).getD s 0 =
        ((word.take (f1.val + 1)).foldl reverseBlock (List.range n)).getD s 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt i.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno1 k (by omega) (lt_trans (show k < i from hk2) hij)
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot = s := by omega
      have hkm : k = i := hm1_uniq k ⟨by omega, lt_trans (show k < i from hk2) hij, Or.inl (by omega)⟩
      subst hkm; exact Nat.lt_irrefl _ hk2
    have hx2 : ((word.take (i.val + 1)).foldl reverseBlock (List.range n)).getD (s + 1) 0 =
        ((word.take i.val).foldl reverseBlock (List.range n)).getD s 0 :=
      (ord_after_width_two hC i his hiw).2
    have hx3 : ((word.take l2.val).foldl reverseBlock (List.range n)).getD (s + 1) 0 =
        ((word.take (i.val + 1)).foldl reverseBlock (List.range n)).getD (s + 1) 0 := by
      refine foldl_getD_eq_of_no_inB hC (by omega) (by omega) (le_of_lt l2.isLt) fun k hk1 hk2 hkB => ?_
      have hnc := hno2 k (by omega) hk2
      unfold ClosesFace at hnc
      have hkeq : (word.get k).startSlot = s + 1 := by omega
      have hkm : k = j := hm2_uniq k ⟨by omega, hk2, Or.inl hkeq⟩
      subst hkm; omega
    have hyx : ((word.take l2.val).foldl reverseBlock (List.range n)).getD s 0 <
        ((word.take l2.val).foldl reverseBlock (List.range n)).getD (s + 1) 0 :=
      ord_before_closes hC l2 hl2C
    omega
  · -- Both (s, 2): both touch (s - 1) strictly inside (f1, l1)
    have hf1i : f1 < i := lt_of_le_of_ne h1i fun heq => by
      subst heq; unfold ClosesFace at hf1C; omega
    have hjl1 : j < l1 := lt_of_le_of_ne hj1 fun heq => by
      subst heq; unfold ClosesFace at hl1C; omega
    have him1 : i = m1 := hm1_uniq i ⟨hf1i, lt_trans hij hjl1, Or.inl (by omega)⟩
    have hjm1 : j = m1 := hm1_uniq j ⟨lt_trans hf1i hij, hjl1, Or.inl (by omega)⟩
    exact absurd (him1.trans hjm1.symm) (ne_of_lt hij)

lemma double_eq_zero_of_simple {n : ℕ} {word : List Crossing} (hC : Complete n word)
    (hsimple : ∀ j : Fin word.length, (word.get j).width = 2) :
    {e : Fin n × Fin word.length × Fin word.length |
      (e.2.1 < e.2.2 ∧
        (word.get e.2.1).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
        (word.get e.2.2).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
        ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
          ¬ ((word.get k).startSlot ≤ e.1.val ∧
            e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
      0 < e.1.val ∧ e.1.val < n - 1 ∧
      (∃ f1 l1 : Fin word.length, Triangle word (e.1.val - 1) f1 l1 ∧ f1 ≤ e.2.1 ∧ e.2.2 ≤ l1) ∧
      (∃ f2 l2 : Fin word.length, Triangle word e.1.val f2 l2 ∧ f2 ≤ e.2.1 ∧ e.2.2 ≤ l2)}.ncard = 0 := by
  suffices h : {e : Fin n × Fin word.length × Fin word.length |
      (e.2.1 < e.2.2 ∧
        (word.get e.2.1).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
        (word.get e.2.2).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
        ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
          ¬ ((word.get k).startSlot ≤ e.1.val ∧
            e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
      0 < e.1.val ∧ e.1.val < n - 1 ∧
      (∃ f1 l1 : Fin word.length, Triangle word (e.1.val - 1) f1 l1 ∧ f1 ≤ e.2.1 ∧ e.2.2 ≤ l1) ∧
      (∃ f2 l2 : Fin word.length, Triangle word e.1.val f2 l2 ∧ f2 ≤ e.2.1 ∧ e.2.2 ≤ l2)} = ∅ by
    rw [h, Set.ncard_empty]
  ext e
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨hij, hi1, hi2, hj1, hj2, _⟩, hs0, hsn, ⟨f1, l1, ht1, h1i, hj1'⟩, ⟨f2, l2, ht2, h2i, hj2'⟩⟩
  exact no_double_of_width_two hC hs0 hsn hij ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
    (hsimple e.2.1) (hsimple e.2.2) ht1 h1i hj1' ht2 h2i hj2'

/-! ### Section 5: Unconditional small-n settlement (n ≤ 4), perturbation descent, and main reduction -/

lemma main_small_n {n : ℕ} {word : List Crossing} (hlt : n < 6) (heven : Even n)
    (hC : Complete n word) :
    triangleCount n word ≤ n * (n - 2) / 3 - n / 6 := by
  rcases heven with ⟨k, rfl⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · -- n = 0
    have hemp : {t : Fin (0 - 1) × Fin word.length × Fin word.length |
        Triangle word t.1.val t.2.1 t.2.2} = ∅ := by
      ext t; exact Fin.elim0 t.1
    unfold triangleCount
    rw [hemp, Set.ncard_empty]
  · -- n = 2
    have heul := euler_face_bound (by omega : 2 ≤ 1 + 1) hC
    omega
  · -- n = 4
    change triangleCount 4 word ≤ 4 * (4 - 2) / 3 - 4 / 6
    by_cases hex : ∃ j : Fin word.length, 3 ≤ (word.get j).width
    · obtain ⟨j0, hj0⟩ := hex
      have heul := euler_face_bound (by omega : 2 ≤ 4) hC
      have hterm : 1 ≤ ((word.get j0).width - 1) * ((word.get j0).width - 2) / 2 := by
        have hmul : 2 * 1 ≤ ((word.get j0).width - 1) * ((word.get j0).width - 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      have hsum : 1 ≤ ∑ j : Fin word.length,
          ((word.get j).width - 1) * ((word.get j).width - 2) / 2 :=
        le_trans hterm (Finset.single_le_sum
          (f := fun j : Fin word.length => ((word.get j).width - 1) * ((word.get j).width - 2) / 2)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
      omega
    · push Not at hex
      have hsimple : ∀ j : Fin word.length, (word.get j).width = 2 := by
        intro j
        have hj := hC.1 j; dsimp only at hj
        have := hex j; omega
      have hbal := segment_balance (by omega : 2 ≤ 4) ⟨2, rfl⟩ hC
      dsimp only at hbal
      have hd0 := double_eq_zero_of_simple hC hsimple
      have hmc0 : (∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 2)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [hsimple j]; rfl
      rw [hd0, hmc0] at hbal
      omega

lemma waste_to_bound {n a3 : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hw : 3 * a3 + (n / 2 - 1) ≤ n * (n - 2)) :
    a3 ≤ n * (n - 2) / 3 - n / 6 := by
  rcases heven with ⟨k, rfl⟩
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  have hdiv : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  set q := k / 3
  rcases hmod with hr | hr | hr
  · obtain ⟨d, hd⟩ : ∃ d, q = d + 1 := ⟨q - 1, by omega⟩
    have hk1 : k + k = 6 * d + 6 := by omega
    have hk2 : k + k - 2 = 6 * d + 4 := by omega
    have hmul : (k + k) * (k + k - 2) = 3 * (12 * d * d + 20 * d + 8) := by
      rw [hk2, hk1]; ring
    omega
  · have hk1 : k + k = 6 * q + 2 := by omega
    have hk2 : k + k - 2 = 6 * q := by omega
    have hmul : (k + k) * (k + k - 2) = 3 * (12 * q * q + 4 * q) := by
      rw [hk2, hk1]; ring
    omega
  · have hk1 : k + k = 6 * q + 4 := by omega
    have hk2 : k + k - 2 = 6 * q + 2 := by omega
    have hmul : (k + k) * (k + k - 2) = 3 * (12 * q * q + 12 * q + 2) + 2 := by
      rw [hk2, hk1]; ring
    omega

lemma main_le_four (hH2 : H2) (hH3 : H3) {n : ℕ} (hn : 6 ≤ n) (heven : Even n)
    {word : List Crossing} (hC : Complete n word)
    (hle4 : ∀ j : Fin word.length, (word.get j).width ≤ 4) :
    triangleCount n word ≤ n * (n - 2) / 3 - n / 6 := by
  by_cases hex3 : ∃ j : Fin word.length, 3 ≤ (word.get j).width
  · have h3 := hH3 n word hn heven hC hle4 hex3
    dsimp only at h3
    have hbal := segment_balance (by omega : 2 ≤ n) heven hC
    dsimp only at hbal
    exact waste_to_bound hn heven (by omega)
  · push Not at hex3
    have hsimple : ∀ j : Fin word.length, (word.get j).width = 2 := fun j => by
      have hj := hC.1 j; dsimp only at hj
      have := hex3 j; omega
    have h2 := hH2 n word hn heven hC hsimple
    have hbal := segment_balance (by omega : 2 ≤ n) heven hC
    dsimp only at hbal
    have hd0 := double_eq_zero_of_simple hC hsimple
    have hmc0 : (∑ j : Fin word.length, (word.get j).width * ((word.get j).width - 2)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hsimple j]; rfl
    have hunused_eq : {e : Fin n × Fin word.length × Fin word.length |
        (e.2.1 < e.2.2 ∧
          (word.get e.2.1).startSlot ≤ e.1.val ∧
          e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
          (word.get e.2.2).startSlot ≤ e.1.val ∧
          e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
          ∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
            ¬ ((word.get k).startSlot ≤ e.1.val ∧
              e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
        ∀ (g : ℕ) (f l : Fin word.length),
          g < n - 1 → Triangle word g f l →
          ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)}.ncard =
      {e : Fin n × Fin word.length × Fin word.length |
        e.2.1 < e.2.2 ∧
        (word.get e.2.1).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.1).startSlot + (word.get e.2.1).width ∧
        (word.get e.2.2).startSlot ≤ e.1.val ∧
        e.1.val < (word.get e.2.2).startSlot + (word.get e.2.2).width ∧
        (∀ k : Fin word.length, e.2.1 < k → k < e.2.2 →
          ¬ ((word.get k).startSlot ≤ e.1.val ∧
            e.1.val < (word.get k).startSlot + (word.get k).width)) ∧
        ∀ (g : ℕ) (f l : Fin word.length),
          g < n - 1 → Triangle word g f l →
          ¬ ((e.1.val = g ∨ e.1.val = g + 1) ∧ f ≤ e.2.1 ∧ e.2.2 ≤ l)}.ncard := by
      congr 1; ext e
      change ((_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
      tauto
    rw [hd0, hmc0, hunused_eq] at hbal
    exact waste_to_bound hn heven (by omega)

lemma main_ge_six (hH1 : H1) (hH2 : H2) (hH3 : H3) {n : ℕ} (hn : 6 ≤ n) (heven : Even n) :
    ∀ (fuel : ℕ) (word : List Crossing), Complete n word →
      n * (n - 1) / 2 - word.length ≤ fuel →
      triangleCount n word ≤ n * (n - 2) / 3 - n / 6 := by
  intro fuel
  induction fuel with
  | zero =>
    intro word hC hfuel
    by_cases hex5 : ∃ j : Fin word.length, 5 ≤ (word.get j).width
    · obtain ⟨word', hC', hlen, _⟩ := hH1 n word hn heven hC hex5
      have hle := complete_length_le hC'
      omega
    · push Not at hex5
      exact main_le_four hH2 hH3 hn heven hC (fun j => by have := hex5 j; omega)
  | succ m ih =>
    intro word hC hfuel
    by_cases hex5 : ∃ j : Fin word.length, 5 ≤ (word.get j).width
    · obtain ⟨word', hC', hlen, htri⟩ := hH1 n word hn heven hC hex5
      have hle' := complete_length_le hC'
      exact le_trans htri (ih word' hC' (by omega))
    · push Not at hex5
      exact main_le_four hH2 hH3 hn heven hC (fun j => by have := hex5 j; omega)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2611_03096.main := by
  intro hH1 hH2 hH3 n word heven hC
  by_cases hn : n < 6
  · exact main_small_n hn heven hC
  · exact main_ge_six hH1 hH2 hH3 (by omega) heven (n * (n - 1) / 2 - word.length) word hC (le_refl _)

end OMA.R_arxiv_2611_03096_R1
