import OMAReductions.R_mo_490051_R1

/-!
This reduction proves the weighted inequality on every ground set of size
at most eight. A singleton or a two-element member also gives a witness on
an arbitrary ground set. So does the condition that all nonempty members
have size greater than half the ground set.

For a family containing a triple, group the members by their part outside
that triple. Each group is union-closed on three points and contains the
full triple after restriction. Give each point of the triple weight six and
each outside point weight one. Every group has nonnegative weighted balance
when there are at most five outside points. The local arithmetic is checked
on families on three points.

For eight points and minimum nonempty size four, count incidences of
four-element members in five-element sets. An absent five-element set
contains at most one four-element member. The resulting inequality offsets
the size-four contributions to the sum of the balances.
-/

open Finset

namespace OMA.R_mo_490051_R1_H2_R1

private theorem sum_le_join_image {α : Type*} [DecidableEq α]
    (S T : Finset (Finset α)) (B : Finset α)
    (disjoint : ∀ A ∈ S, Disjoint A B)
    (closed : ∀ A ∈ S, A ∪ B ∈ T) (f g : Finset α → ℕ)
    (weight : ∀ A ∈ S, f A ≤ g (A ∪ B)) :
    ∑ A ∈ S, f A ≤ ∑ C ∈ T, g C := by
  let join (A : Finset α) := A ∪ B
  have recover {A : Finset α} (hA : A ∈ S) : join A \ B = A := by
    ext x
    simp only [join, mem_sdiff, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact hx
      · exact (hb hx).elim
    · intro hx
      exact ⟨Or.inl hx, fun hb => disjoint_left.mp (disjoint A hA) hx hb⟩
  have hinj : Set.InjOn join (↑S : Set (Finset α)) := by
    intro A hA C hC h
    rw [← recover hA, ← recover hC, h]
  have hsub : S.image join ⊆ T := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
    exact closed A hA
  calc
    ∑ A ∈ S, f A ≤ ∑ A ∈ S, g (join A) := sum_le_sum weight
    _ = ∑ C ∈ S.image join, g C := (sum_image hinj).symm
    _ ≤ ∑ C ∈ T, g C := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

private def balance {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) : ℤ :=
  ∑ A ∈ F, if a ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)

private theorem balance_iff {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : α) :
    0 ≤ balance F a ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card := by
  have eq : balance F a =
      (∑ A ∈ F.filter (a ∈ ·), (A.card : ℤ)) -
      ∑ A ∈ F.filter (a ∉ ·), ((A.card : ℤ) + 1) := by
    simp only [balance, sum_filter, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases h : a ∈ A <;> simp [h]
  rw [eq, sub_nonneg]
  exact_mod_cast (Iff.rfl :
    (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card ↔
      (∑ A ∈ F.filter (a ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (a ∈ ·), A.card)

private theorem pair_witness {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {a b : α} (hne : a ≠ b)
    (hp : ({a, b} : Finset α) ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let both := F.filter fun A => a ∈ A ∧ b ∈ A
  let neither := F.filter fun A => a ∉ A ∧ b ∉ A
  let justA := F.filter fun A => a ∈ A ∧ b ∉ A
  let justB := F.filter fun A => a ∉ A ∧ b ∈ A
  have pair_size : ({a, b} : Finset α).card = 2 := by simp [hne]

  have add_neither : ∑ A ∈ neither, (A.card + 1) ≤ ∑ A ∈ both, (A.card - 1) := by
    have hdis (A) (hA : A ∈ neither) : Disjoint A ({a, b} : Finset α) := by
      have h := (mem_filter.mp hA).2
      refine disjoint_left.mpr (fun x hx hmem => ?_)
      rcases (mem_insert.mp hmem) with rfl | hmem
      · exact h.1 hx
      · exact h.2 (mem_singleton.mp hmem ▸ hx)
    refine sum_le_join_image neither both {a, b} hdis ?_ _ _ ?_
    · intro A hA
      exact mem_filter.mpr ⟨closed A (mem_filter.mp hA).1 _ hp, by simp, by simp⟩
    · intro A hA
      rw [card_union_of_disjoint (hdis A hA), pair_size]
      omega

  have count_justA : justA.card ≤ both.card := by
    have bound := sum_le_join_image justA both ({b} : Finset α)
      (fun A hA => by simpa using (mem_filter.mp hA).2.2)
      (fun A hA => by
        have joined := closed A (mem_filter.mp hA).1 _ hp
        have hmem := (mem_filter.mp hA).2.1
        have eq : A ∪ ({b} : Finset α) = A ∪ {a, b} := by
          ext x
          simp only [mem_union, mem_singleton, mem_insert]
          constructor
          · tauto
          · rintro (hx | rfl | hx)
            · exact Or.inl hx
            · exact Or.inl hmem
            · exact Or.inr hx
        exact mem_filter.mpr ⟨eq ▸ joined, by simp [hmem], by simp⟩)
      (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl)
    simpa using bound

  have count_justB : justB.card ≤ both.card := by
    have bound := sum_le_join_image justB both ({a} : Finset α)
      (fun A hA => by simpa using (mem_filter.mp hA).2.1)
      (fun A hA => by
        have joined := closed A (mem_filter.mp hA).1 _ hp
        have hmem := (mem_filter.mp hA).2.2
        have eq : A ∪ ({a} : Finset α) = A ∪ {a, b} := by
          ext x
          simp only [mem_union, mem_singleton, mem_insert]
          constructor
          · tauto
          · rintro (hx | hx | rfl)
            · exact Or.inl hx
            · exact Or.inr hx
            · exact Or.inl hmem
        exact mem_filter.mpr ⟨eq ▸ joined, by simp, by simp [hmem]⟩)
      (fun _ => 1) (fun _ => 1) (fun _ _ => le_rfl)
    simpa using bound

  have sum_sub_one : (∑ A ∈ both, (A.card - 1)) + both.card = ∑ A ∈ both, A.card := by
    calc
      _ = (∑ A ∈ both, (A.card - 1)) + (∑ _A ∈ both, 1) := by simp
      _ = _ := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro A hA
        have hpos : 0 < A.card := card_pos.mpr ⟨a, (mem_filter.mp hA).2.1⟩
        omega

  have balance_add : balance F a + balance F b =
      2 * (∑ A ∈ both, (A.card : ℤ)) - 2 * (∑ A ∈ neither, ((A.card : ℤ) + 1))
        - (justA.card : ℤ) - (justB.card : ℤ) := by
    have one_sum (S : Finset (Finset α)) : (∑ _A ∈ S, (1 : ℤ)) = S.card := by simp
    rw [← one_sum justA, ← one_sum justB]
    simp only [balance, both, neither, justA, justB, sum_filter, mul_sum,
      ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp [ha, hb] <;> ring

  have lower : 2 * (∑ A ∈ neither, (A.card + 1)) + justA.card + justB.card ≤
      2 * (∑ A ∈ both, A.card) := by omega
  have lowerZ : 2 * (∑ A ∈ neither, ((A.card : ℤ) + 1)) + justA.card + justB.card ≤
      2 * (∑ A ∈ both, (A.card : ℤ)) := by exact_mod_cast lower
  have nonneg : 0 ≤ balance F a + balance F b := by rw [balance_add]; omega
  by_cases ha : 0 ≤ balance F a
  · exact ⟨a, (balance_iff F a).mp ha⟩
  · exact ⟨b, (balance_iff F b).mp (by omega)⟩

private theorem singleton_witness {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {a : α} (hmem : ({a} : Finset α) ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  refine ⟨a, ?_⟩
  refine sum_le_join_image _ _ ({a} : Finset α) ?_ ?_ _ _ ?_
  · intro A hA
    simpa using (mem_filter.mp hA).2
  · intro A hA
    exact mem_filter.mpr ⟨closed A (mem_filter.mp hA).1 _ hmem, by simp⟩
  · intro A hA
    have hdis : Disjoint A ({a} : Finset α) := by simpa using (mem_filter.mp hA).2
    rw [card_union_of_disjoint hdis]
    simp

private theorem top_mem {n : ℕ} {F : Finset (Finset (Fin n))} (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) : univ ∈ F := by
  obtain ⟨A, hA, _⟩ := cover ⟨0, hn⟩
  obtain ⟨S, hS, hmax⟩ := exists_max_image F card ⟨A, hA⟩
  have eq : (univ : Finset (Fin n)) = S := by
    ext k
    simp only [mem_univ, true_iff]
    obtain ⟨U, hU, hk⟩ := cover k
    have hu : S = S ∪ U := eq_of_subset_of_card_le subset_union_left (hmax _ (closed S hS U hU))
    rw [hu]
    exact mem_union.mpr (Or.inr hk)
  exact eq.symm ▸ hS

/-- Summing all the weighted balances counts a set once per element of the universe. -/
private theorem sum_balance {n : ℕ} (F : Finset (Finset (Fin n))) :
    (∑ k : Fin n, balance F k) =
      ∑ A ∈ F, ((2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) + 1) := by
  classical
  unfold balance
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  calc
    _ = (∑ k : Fin n, if k ∈ A then (A.card : ℤ) else 0) -
          ∑ k : Fin n, if k ∉ A then ((A.card : ℤ) + 1) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases h : k ∈ A <;> simp [h]
    _ = _ := by
      rw [← sum_filter, ← sum_filter]
      have hpart : (univ.filter fun k : Fin n => k ∈ A) = A := by
        ext k
        simp
      have hrest : (univ.filter fun k : Fin n => k ∉ A) = univ \ A := by
        ext k
        simp
      rw [hpart, hrest, sum_const, sum_const, card_sdiff_of_subset (subset_univ A), card_univ,
        Fintype.card_fin]
      have hsize : A.card ≤ n := by simpa using (card_le_univ A)
      simp only [nsmul_eq_mul, Nat.cast_sub hsize]
      ring

private theorem large_members_witness {n : ℕ} (F : Finset (Finset (Fin n))) (hn : 0 < n)
    (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (large : ∀ A ∈ F, A.Nonempty → n < 2 * A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  classical
  let w (A : Finset (Fin n)) : ℤ :=
    (2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) + 1
  have hw {A : Finset (Fin n)} (hA : A ∈ F) (hne : A ≠ ∅) : 0 ≤ w A := by
    have hgap : (n : ℤ) < 2 * (A.card : ℤ) := by
      exact_mod_cast large A hA (nonempty_iff_ne_empty.mpr hne)
    unfold w
    have hmul : 0 ≤ (2 * (A.card : ℤ) - n - 1) * ((A.card : ℤ) + 1) := by
      apply mul_nonneg
      · omega
      · positivity
    omega
  have hempty : w ∅ = -(n : ℤ) := by simp [w]
  have htop : w univ = (n : ℤ) ^ 2 := by simp [w]; ring
  have hdominates : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have sum_nonneg' : 0 ≤ ∑ A ∈ F, w A := by
    by_cases he : (∅ : Finset (Fin n)) ∈ F
    · have hne : (univ : Finset (Fin n)) ≠ ∅ := by
        exact nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, mem_univ _⟩
      have ht : (univ : Finset (Fin n)) ∈ F.erase (∅ : Finset (Fin n)) :=
        mem_erase.mpr ⟨hne, top_mem hn cover closed⟩
      have hrest : 0 ≤ ∑ A ∈ (F.erase (∅ : Finset (Fin n))).erase univ, w A := by
        apply sum_nonneg
        intro A hA
        obtain ⟨ha, hb⟩ := mem_erase.mp (mem_erase.mp hA).2
        exact hw hb ha
      rw [← sum_erase_add _ _ he, ← sum_erase_add _ _ ht, hempty, htop]
      omega
    · apply sum_nonneg
      intro A hA
      exact hw hA (fun h => he (h ▸ hA))
  by_contra! failure
  have hneg (k : Fin n) : balance F k < 0 := by
    exact lt_of_not_ge (fun h => (failure k).not_ge ((balance_iff F k).mp h))
  have hall : (∑ k : Fin n, balance F k) < 0 := by
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    exact sum_neg (fun k _ => hneg k) hne
  rw [sum_balance] at hall
  exact hall.not_ge sum_nonneg'

theorem small_universe_witness {n : ℕ} (F : Finset (Finset (Fin n))) (hn : 0 < n)
    (hsmall : n ≤ 5) (cover : ∀ i : Fin n, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  by_cases hs : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hs
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hp : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hp
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  apply large_members_witness F hn cover closed
  intro A hA hne
  have hpos := card_pos.mpr hne
  have h1 : A.card ≠ 1 := fun h => hs ⟨A, hA, h⟩
  have h2 : A.card ≠ 2 := fun h => hp ⟨A, hA, h⟩
  omega

/-- Contribution to the balances when the three chosen points have weight six. -/
private def tripleFiberScore (r b : ℕ) : ℤ :=
  let k : ℤ := r
  let j : ℤ := b
  let a := k + j
  6 * (k * a - (3 - k) * (a + 1)) + (j * a - (5 - j) * (a + 1))

/-- Each nonempty fibre of deletion of the distinguished triple is union-closed
on three points and contains the full triple. -/
private theorem triple_fiber_nonnegative (b : Fin 6) :
    ∀ G : Finset (Finset (Fin 3)),
      univ ∈ G → (∀ A ∈ G, ∀ D ∈ G, A ∪ D ∈ G) →
      (∀ A ∈ G, A.card + b.val ≠ 1 ∧ A.card + b.val ≠ 2) →
      0 ≤ ∑ A ∈ G, tripleFiberScore A.card b.val := by
  fin_cases b <;> decide +kernel

private def partialBalance {α : Type*} [DecidableEq α] (C A : Finset α) : ℤ :=
  ∑ k ∈ C, if k ∈ A then (A.card : ℤ) else -((A.card : ℤ) + 1)

private theorem partial_balance_formula {α : Type*} [DecidableEq α] (C A : Finset α) :
    partialBalance C A = (↑(C ∩ A).card : ℤ) * A.card -
      ((C.card : ℤ) - (C ∩ A).card) * ((A.card : ℤ) + 1) := by
  have hit : C.filter (· ∈ A) = C ∩ A := by ext k; simp
  have miss : C.filter (· ∉ A) = C \ A := filter_notMem_eq_sdiff
  have missing : (C \ A).card = C.card - (C ∩ A).card := by
    have e := card_sdiff_add_card_inter C A
    omega
  have bound : (C ∩ A).card ≤ C.card := card_le_card inter_subset_left
  calc
    _ = (∑ k ∈ C, if k ∈ A then (A.card : ℤ) else 0) -
          ∑ k ∈ C, if k ∉ A then ((A.card : ℤ) + 1) else 0 := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro k _
      by_cases hk : k ∈ A <;> simp [hk]
    _ = _ := by
      rw [← sum_filter, ← sum_filter, hit, miss, sum_const, sum_const, missing]
      simp only [nsmul_eq_mul, Nat.cast_sub bound]

private theorem triple_member_through_eight {n : ℕ} (F : Finset (Finset (Fin n)))
    (hn : n ≤ 8) (W : Finset (Fin n)) (hW : W.card = 3) (hWF : W ∈ F)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (noSmall : ∀ A ∈ F, A.card ≠ 1 ∧ A.card ≠ 2) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  classical
  let O := (univ : Finset (Fin n)) \ W
  have outside_bound : O.card ≤ 5 := by
    change ((univ : Finset (Fin n)) \ W).card ≤ 5
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
    omega
  let e := (W.equivFinOfCardEq hW).symm
  let emb : Fin 3 ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let trace (A : Finset (Fin n)) : Finset (Fin 3) := univ.filter fun i => emb i ∈ A
  have trace_maps (A : Finset (Fin n)) : (trace A).map emb = A ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2, (e i).property⟩
    · intro hx
      obtain ⟨ha, hw⟩ := mem_inter.mp hx
      let i := e.symm ⟨x, hw⟩
      have eq : emb i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hw⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ ha⟩, eq⟩
  have size_trace (A : Finset (Fin n)) : (trace A).card = (A ∩ W).card := by
    rw [← trace_maps A, card_map]
  have trace_union (A D : Finset (Fin n)) : trace (A ∪ D) = trace A ∪ trace D := by
    ext x
    simp [trace]
  have trace_W : trace W = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
  let parts := F.image fun A => A \ W
  let weighted (A : Finset (Fin n)) : ℤ := 6 * partialBalance W A + partialBalance O A
  have fiber_nonneg (B : Finset (Fin n)) (hB : B ∈ parts) :
      0 ≤ ∑ A ∈ F.filter (fun A => A \ W = B), weighted A := by
    let fiber := F.filter (fun A => A \ W = B)
    let G := fiber.image trace
    obtain ⟨A0, hA0, eq0⟩ := mem_image.mp hB
    have Bsub : B ⊆ O := by
      rw [← eq0]
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    have bbound := (card_le_card Bsub).trans outside_bound
    have all : univ ∈ G := by
      have mem : A0 ∪ W ∈ fiber := mem_filter.mpr ⟨closed A0 hA0 W hWF, by
        simp [union_sdiff_distrib, eq0]⟩
      exact mem_image.mpr ⟨A0 ∪ W, mem, by simp [trace_union, trace_W]⟩
    have join : ∀ C ∈ G, ∀ D ∈ G, C ∪ D ∈ G := by
      intro C hC D hD
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hD
      obtain ⟨ha, aeq⟩ := mem_filter.mp hA
      obtain ⟨hx, xeq⟩ := mem_filter.mp hX
      have mem : A ∪ X ∈ fiber := mem_filter.mpr ⟨closed A ha X hx, by
        rw [union_sdiff_distrib, aeq, xeq, union_idempotent]⟩
      exact mem_image.mpr ⟨A ∪ X, mem, trace_union A X⟩
    have total (A : Finset (Fin n)) (hA : A ∈ fiber) : A.card = (trace A).card + B.card := by
      have eq := card_sdiff_add_card_inter A W
      rw [(mem_filter.mp hA).2, ← size_trace A] at eq
      omega
    have size : ∀ C ∈ G, C.card + B.card ≠ 1 ∧ C.card + B.card ≠ 2 := by
      intro C hC
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hC
      rw [← total A hA]
      exact noSmall A (mem_filter.mp hA).1
    have injection : Set.InjOn trace (↑fiber : Set (Finset (Fin n))) := by
      intro A hA X hX eq
      have same : A ∩ W = X ∩ W := by rw [← trace_maps A, eq, trace_maps X]
      calc
        A = (A \ W) ∪ (A ∩ W) := (sdiff_union_inter A W).symm
        _ = (X \ W) ∪ (X ∩ W) := by
          rw [(mem_filter.mp hA).2, (mem_filter.mp hX).2, same]
        _ = X := sdiff_union_inter X W
    have contribution (A : Finset (Fin n)) (hA : A ∈ fiber) :
        tripleFiberScore (trace A).card B.card ≤ weighted A := by
      have eqB : O ∩ A = B := by
        rw [← (mem_filter.mp hA).2]
        ext k
        simp [O, and_comm]
      have rel := mul_le_mul_of_nonneg_right
        (show (O.card : ℤ) - B.card ≤ 5 - B.card by omega)
        (show 0 ≤ (A.card : ℤ) + 1 by positivity)
      simp only [weighted, partial_balance_formula, inter_comm W A, ← size_trace, hW,
        Nat.cast_ofNat, eqB, tripleFiberScore]
      rw [total A hA, Nat.cast_add] at rel ⊢
      linarith
    have nonneg : 0 ≤ ∑ C ∈ G, tripleFiberScore C.card B.card :=
      triple_fiber_nonnegative ⟨B.card, by omega⟩ G all join size
    change 0 ≤ ∑ A ∈ fiber, weighted A
    calc
      _ ≤ ∑ C ∈ G, tripleFiberScore C.card B.card := nonneg
      _ = ∑ A ∈ fiber, tripleFiberScore (trace A).card B.card := sum_image injection
      _ ≤ _ := sum_le_sum contribution
  have fiber_sum : (∑ B ∈ parts, ∑ A ∈ F.filter (fun A => A \ W = B), weighted A) =
      ∑ A ∈ F, weighted A := sum_fiberwise_of_maps_to (fun A hA => mem_image_of_mem _ hA) weighted
  have nonnegative : (0 : ℤ) ≤ ∑ A ∈ F, weighted A := by
    rw [← fiber_sum]
    exact sum_nonneg fiber_nonneg
  have sum_partial (C : Finset (Fin n)) : (∑ A ∈ F, partialBalance C A) =
      ∑ k ∈ C, balance F k := sum_comm
  simp only [weighted, sum_add_distrib, ← mul_sum, sum_partial] at nonnegative
  by_contra! noWitness
  have negative (k : Fin n) : balance F k < 0 :=
    lt_of_not_ge (fun h => (noWitness k).not_ge ((balance_iff F k).mp h))
  have first : (∑ k ∈ W, balance F k) < 0 :=
    sum_neg (fun k _ => negative k) (card_pos.mp (by omega))
  have second : (∑ k ∈ O, balance F k) ≤ 0 :=
    sum_nonpos (fun k _ => (negative k).le)
  omega

private theorem four_to_five_count (F : Finset (Finset (Fin 8)))
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    4 * (F.filter (fun A => A.card = 4)).card ≤ 56 + 4 * (F.filter (fun A => A.card = 5)).card := by
  let fours := F.filter (fun A => A.card = 4)
  let fives := (univ : Finset (Fin 8)).powersetCard 5
  let inside (U : Finset (Fin 8)) := fours.filter (· ⊆ U)
  have size_fives : fives.card = 56 := by
    simp [fives, card_powersetCard]
    decide
  have present : fives.filter (· ∈ F) = F.filter (fun A => A.card = 5) := by
    ext U
    simp [fives, and_comm]
  have local_bound {U : Finset (Fin 8)} (hU : U ∈ fives) :
      (inside U).card ≤ 1 + (if U ∈ F then 4 else 0) := by
    have h5 := (mem_powersetCard.mp hU).2
    have sub : inside U ⊆ U.powersetCard 4 := fun A hA =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp (mem_filter.mp hA).1).2⟩
    by_cases hu : U ∈ F
    · have h := card_le_card sub
      rw [card_powersetCard, h5] at h
      simp only [if_pos hu]
      exact h
    · simp only [if_neg hu, Nat.add_zero]
      by_contra! big
      obtain ⟨A, hA, B, hB, nab⟩ := one_lt_card.mp big
      obtain ⟨au, a4⟩ := mem_powersetCard.mp (sub hA)
      obtain ⟨bu, b4⟩ := mem_powersetCard.mp (sub hB)
      have un : A ∪ B = U := by
        apply eq_of_subset_of_card_le (union_subset au bu)
        by_contra! small
        have h := card_le_card (subset_union_left : A ⊆ A ∪ B)
        have h4 : (A ∪ B).card = 4 := by omega
        exact nab ((eq_of_subset_of_card_le subset_union_left (by rw [a4, h4])).trans
          (eq_of_subset_of_card_le subset_union_right (by rw [b4, h4])).symm)
      exact hu (un ▸ closed A (mem_filter.mp (mem_filter.mp hA).1).1
        B (mem_filter.mp (mem_filter.mp hB).1).1)
  have exact_count : (∑ U ∈ fives, (inside U).card) = 4 * fours.card := by
    calc
      _ = ∑ U ∈ fives, ∑ A ∈ fours, if A ⊆ U then (1 : ℕ) else 0 := by
        simp only [inside, ← sum_filter]
        simp
      _ = ∑ A ∈ fours, ∑ U ∈ fives, if A ⊆ U then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _A ∈ fours, 4 := by
        apply sum_congr rfl
        intro A hA
        have ha := (mem_filter.mp hA).2
        rw [← sum_filter]
        simpa [fives, ha] using card_filter_powersetCard_subset A (univ : Finset (Fin 8)) 5
          (subset_univ A) (by omega)
      _ = _ := by simp [Nat.mul_comm]
  have bound_count : (∑ U ∈ fives, (1 + if U ∈ F then (4 : ℕ) else 0)) =
      56 + 4 * (F.filter (fun A => A.card = 5)).card := by
    rw [sum_add_distrib, ← sum_filter, present]
    simp [size_fives, Nat.mul_comm]
  rw [← exact_count, ← bound_count]
  exact sum_le_sum (fun U hU => local_bound hU)

private theorem eight_universe_large_members (F : Finset (Finset (Fin 8)))
    (cover : ∀ i : Fin 8, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.Nonempty → 4 ≤ A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let w (A : Finset (Fin 8)) : ℤ := (2 * (A.card : ℤ) - 8 - 1) * ((A.card : ℤ) + 1) + 1
  let indicator (k : ℕ) (A : Finset (Fin 8)) : ℤ := if A.card = k then 1 else 0
  let count (k : ℕ) := (F.filter (fun A => A.card = k)).card
  have count_eq (k : ℕ) : (∑ A ∈ F, indicator k A) = (count k : ℤ) := by
    simp only [indicator, ← sum_filter]
    simp [count]
  let score (A : Finset (Fin 8)) : ℤ := 64 * indicator 8 A + 7 * indicator 5 A -
    4 * indicator 4 A - 8 * indicator 0 A
  have scores (A) (hA : A ∈ F) : score A ≤ w A := by
    have hcap : A.card ≤ 8 := by simpa using card_le_univ A
    have hmin : A.card = 0 ∨ 4 ≤ A.card := by
      by_cases h : A.Nonempty
      · exact Or.inr (minimum A hA h)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
    rcases (by omega : A.card = 0 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 ∨
        A.card = 7 ∨ A.card = 8) with h | h | h | h | h | h <;>
      simp only [score, indicator, w, h] <;> norm_num
  have score_sum : (∑ A ∈ F, score A) = 64 * (count 8 : ℤ) + 7 * (count 5 : ℤ) -
      4 * (count 4 : ℤ) - 8 * (count 0 : ℤ) := by
    simp only [score, sum_sub_distrib, sum_add_distrib]
    rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [count_eq]
  have zero_le : count 0 ≤ 1 := by
    have sub : F.filter (fun A => A.card = 0) ⊆ {∅} :=
      fun A h => mem_singleton.mpr (card_eq_zero.mp (mem_filter.mp h).2)
    simpa only [count, card_singleton] using card_le_card sub
  have eight_ge : 1 ≤ count 8 :=
    card_pos.mpr ⟨univ, mem_filter.mpr ⟨top_mem (by decide) cover closed, by simp⟩⟩
  have bound : 4 * count 4 ≤ 56 + 4 * count 5 := four_to_five_count F closed
  have lower : 0 ≤ ∑ A ∈ F, w A := by
    apply le_trans _ (sum_le_sum scores)
    rw [score_sum]
    omega
  by_contra! failure
  have hneg (k : Fin 8) : balance F k < 0 :=
    lt_of_not_ge (fun h => (failure k).not_ge ((balance_iff F k).mp h))
  have hall : (∑ k : Fin 8, balance F k) < 0 :=
    sum_neg (fun k _ => hneg k) ⟨0, mem_univ _⟩
  rw [sum_balance] at hall
  exact hall.not_ge lower

/-- The remaining case with a member of size three. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 9 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∃ B ∈ F, B.card = 3) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

/-- The remaining case with minimum nonempty member size at least four. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 9 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → OMA.R_mo_490051_R1.H2 := by
  intro h1 h2 n F hn cover closed noDisjoint
  by_cases hs : ∃ B ∈ F, B.card = 1
  · obtain ⟨B, hB, hcard⟩ := hs
    obtain ⟨a, rfl⟩ := card_eq_one.mp hcard
    exact singleton_witness F closed hB
  by_cases hp : ∃ B ∈ F, B.card = 2
  · obtain ⟨B, hB, hcard⟩ := hp
    obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hcard
    exact pair_witness F closed hne hB
  have noSmall (A) (hA : A ∈ F) : A.card ≠ 1 ∧ A.card ≠ 2 :=
    ⟨fun h => hs ⟨A, hA, h⟩, fun h => hp ⟨A, hA, h⟩⟩
  by_cases large : ∀ A ∈ F, A.Nonempty → n < 2 * A.card
  · exact large_members_witness F hn cover closed large
  by_cases ht : ∃ B ∈ F, B.card = 3
  · by_cases small : n ≤ 8
    · obtain ⟨W, hWF, hW⟩ := ht
      exact triple_member_through_eight F small W hW hWF closed noSmall
    apply h1 n F (by omega) cover closed noDisjoint ?_ ht
    intro A hA hne
    obtain ⟨h1, h2⟩ := noSmall A hA
    have := card_pos.mpr hne
    omega
  have minimum (A) (hA : A ∈ F) (hne : A.Nonempty) : 4 ≤ A.card := by
    obtain ⟨h1, h2⟩ := noSmall A hA
    have h3 : A.card ≠ 3 := fun h => ht ⟨A, hA, h⟩
    have := card_pos.mpr hne
    omega
  by_cases height : n = 8
  · subst n
    exact eight_universe_large_members F cover closed minimum
  push Not at large
  obtain ⟨A, hA, hne, hsmall⟩ := large
  have h4 := minimum A hA hne
  exact h2 n F (by omega) cover closed noDisjoint minimum ⟨A, hA, hne, hsmall⟩

end OMA.R_mo_490051_R1_H2_R1
