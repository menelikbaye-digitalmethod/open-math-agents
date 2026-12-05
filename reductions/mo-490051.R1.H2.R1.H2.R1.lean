import OMAReductions.R_mo_490051_R1_H2_R1

/-!
The weighted union-closed inequality holds on nine or ten points in the
remaining case where all nonempty members have size at least four.

For minimum member size four, group sets by their part outside a fixed
four-element member. A weight of three on the distinguished points
proves the nine-point case. For ten points, double counting incidences of
triples, fours, and fives in the outside family gives a nonnegative total
except when its triples are concentrated on five outside points. Then
omitting the sixth outside point gives a nonnegative total.

For minimum member size five at ten points, a weight of two on a
five-element member suffices for every group. The same weight works at
eleven points when the minimum size is five: the full outside fiber pays
for the possible deficit of the empty outside fiber. At twelve points
it proves the case with minimum size six. The remaining hypotheses
distinguish the families by their minimum member size.
-/

open Finset

namespace OMA.R_mo_490051_R1_H2_R1_H2_R1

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

/-- Total signed contribution from an `a`-element set meeting the distinguished
points in `x` points and the selected outside points in `y` points. -/
private def fiberContribution (r m w a x y : ℕ) : ℤ :=
  (w : ℤ) * ((x : ℤ) * a - ((r : ℤ) - x) * ((a : ℤ) + 1)) +
    ((y : ℤ) * a - ((m : ℤ) - y) * ((a : ℤ) + 1))

private theorem weight_fibers {n r m w : ℕ} (F : Finset (Finset (Fin n)))
    (W C : Finset (Fin n)) (hW : W.card = r) (hWF : W ∈ F)
    (hC : C.card ≤ m) (disj : Disjoint W C)
    (closed : ∀ A ∈ F, ∀ D ∈ F, A ∪ D ∈ F)
    (allow : ℕ → Prop) (ha : ∀ A ∈ F, allow A.card)
    (lower : Finset (Fin n) → ℤ)
    (localLower : ∀ B ∈ F.image (fun A => A \ W), ∀ G : Finset (Finset (Fin r)),
      univ ∈ G → (∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G) →
      (∀ U ∈ G, allow (U.card + B.card)) →
      lower B ≤ ∑ U ∈ G, fiberContribution r m w (U.card + B.card) U.card (C ∩ B).card) :
    (∑ B ∈ F.image (fun A => A \ W), lower B) ≤
      (w : ℤ) * (∑ k ∈ W, balance F k) + ∑ k ∈ C, balance F k := by
  classical
  let e := (W.equivFinOfCardEq hW).symm
  let emb : Fin r ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let trace (A : Finset (Fin n)) : Finset (Fin r) := univ.filter fun i => emb i ∈ A
  have trace_maps (A : Finset (Fin n)) : (trace A).map emb = A ∩ W := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2, (e i).property⟩
    · intro hx
      obtain ⟨hxa, hxw⟩ := mem_inter.mp hx
      let i := e.symm ⟨x, hxw⟩
      have eq : emb i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxw⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hxa⟩, eq⟩
  have size_trace (A : Finset (Fin n)) : (trace A).card = (A ∩ W).card := by
    rw [← trace_maps A, card_map]
  have trace_union (A D : Finset (Fin n)) : trace (A ∪ D) = trace A ∪ trace D := by
    ext x
    simp [trace]
  have trace_W : trace W = univ := by
    ext x
    exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
  let parts := F.image fun A => A \ W
  let weighted (A : Finset (Fin n)) : ℤ := (w : ℤ) * partialBalance W A + partialBalance C A
  have fiber_lower (B : Finset (Fin n)) (hB : B ∈ parts) :
      lower B ≤ ∑ A ∈ F.filter (fun A => A \ W = B), weighted A := by
    let fiber := F.filter (fun A => A \ W = B)
    let G := fiber.image trace
    obtain ⟨A0, hA0, eq0⟩ := mem_image.mp hB
    have all : univ ∈ G := by
      have mem : A0 ∪ W ∈ fiber := mem_filter.mpr ⟨closed A0 hA0 W hWF, by
        simp [union_sdiff_distrib, eq0]⟩
      exact mem_image.mpr ⟨A0 ∪ W, mem, by simp [trace_union, trace_W]⟩
    have join : ∀ U ∈ G, ∀ V ∈ G, U ∪ V ∈ G := by
      intro U hU V hV
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hV
      obtain ⟨af, aeq⟩ := mem_filter.mp hA
      obtain ⟨xf, xeq⟩ := mem_filter.mp hX
      have mem : A ∪ X ∈ fiber := mem_filter.mpr ⟨closed A af X xf, by
        rw [union_sdiff_distrib, aeq, xeq, union_idempotent]⟩
      exact mem_image.mpr ⟨A ∪ X, mem, trace_union A X⟩
    have total (A : Finset (Fin n)) (hA : A ∈ fiber) : A.card = (trace A).card + B.card := by
      have eq := card_sdiff_add_card_inter A W
      rw [(mem_filter.mp hA).2, ← size_trace A] at eq
      omega
    have size : ∀ U ∈ G, allow (U.card + B.card) := by
      intro U hU
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hU
      rw [← total A hA]
      exact ha A (mem_filter.mp hA).1
    have inj : Set.InjOn trace (↑fiber : Set (Finset (Fin n))) := by
      intro A hA X hX eq
      have same : A ∩ W = X ∩ W := by rw [← trace_maps A, eq, trace_maps X]
      calc
        A = (A \ W) ∪ (A ∩ W) := (sdiff_union_inter A W).symm
        _ = (X \ W) ∪ (X ∩ W) := by rw [(mem_filter.mp hA).2, (mem_filter.mp hX).2, same]
        _ = X := sdiff_union_inter X W
    have contribution (A : Finset (Fin n)) (hA : A ∈ fiber) :
        fiberContribution r m w ((trace A).card + B.card) (trace A).card (C ∩ B).card ≤
          weighted A := by
      have eqC : C ∩ A = C ∩ B := by
        rw [← (mem_filter.mp hA).2]
        ext x
        simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨hc, hh⟩
          exact ⟨hc, hh, fun hw => disjoint_left.mp disj hw hc⟩
        · rintro ⟨hc, hh, _⟩
          exact ⟨hc, hh⟩
      have rel := mul_le_mul_of_nonneg_right
        (show (C.card : ℤ) - (C ∩ B).card ≤ (m : ℤ) - (C ∩ B).card by omega)
        (show 0 ≤ (A.card : ℤ) + 1 by positivity)
      simp only [weighted, partial_balance_formula, inter_comm W A, ← size_trace, hW,
        eqC, fiberContribution]
      rw [total A hA, Nat.cast_add] at rel ⊢
      linarith
    change lower B ≤ ∑ A ∈ fiber, weighted A
    calc
      _ ≤ ∑ U ∈ G, fiberContribution r m w (U.card + B.card) U.card (C ∩ B).card :=
        localLower B hB G all join size
      _ = ∑ A ∈ fiber, fiberContribution r m w ((trace A).card + B.card) (trace A).card (C ∩ B).card :=
        sum_image inj
      _ ≤ _ := sum_le_sum contribution
  have fiber_sum : (∑ B ∈ parts, ∑ A ∈ F.filter (fun A => A \ W = B), weighted A) =
      ∑ A ∈ F, weighted A := sum_fiberwise_of_maps_to (fun A hA => mem_image_of_mem _ hA) weighted
  have sum_partial (S : Finset (Fin n)) : (∑ A ∈ F, partialBalance S A) =
      ∑ k ∈ S, balance F k := sum_comm
  calc
    _ ≤ ∑ B ∈ parts, ∑ A ∈ F.filter (fun A => A \ W = B), weighted A := sum_le_sum fiber_lower
    _ = ∑ A ∈ F, weighted A := fiber_sum
    _ = _ := by simp only [weighted, sum_add_distrib, ← mul_sum, sum_partial]

private theorem witness_of_nonnegative_weighted {n w : ℕ} (F : Finset (Finset (Fin n)))
    (W C : Finset (Fin n)) (hW : W.Nonempty) (hw : 0 < w)
    (h : 0 ≤ (w : ℤ) * (∑ k ∈ W, balance F k) + ∑ k ∈ C, balance F k) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  by_contra! noWitness
  have neg (k : Fin n) : balance F k < 0 :=
    lt_of_not_ge (fun hh => (noWitness k).not_ge ((balance_iff F k).mp hh))
  have first : (w : ℤ) * (∑ k ∈ W, balance F k) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hw) (sum_neg (fun k _ => neg k) hW)
  have second : (∑ k ∈ C, balance F k) ≤ 0 := sum_nonpos (fun k _ => (neg k).le)
  omega

private theorem of_singletons_mem {α : Type*} [DecidableEq α]
    (G : Finset (Finset α)) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (U : Finset α) (hU : U.Nonempty) (h : ∀ x ∈ U, ({x} : Finset α) ∈ G) : U ∈ G := by
  induction U using Finset.induction_on with
  | empty => simp at hU
  | @insert a U ha ih =>
    have mem : ({a} : Finset α) ∈ G := h a (mem_insert_self _ _)
    by_cases ne : U.Nonempty
    · have hU' := ih ne (fun x hx => h x (mem_insert_of_mem hx))
      simpa using closed {a} mem U hU'
    · rw [not_nonempty_iff_eq_empty.mp ne]
      simpa using mem

private theorem many_pairs_force_triples (G : Finset (Finset (Fin 4)))
    (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (many : 5 ≤ (G.filter fun A => A.card = 2).card) :
    4 ≤ (G.filter fun A => A.card = 3).card := by
  let P := G.filter fun A => A.card = 2
  let allPairs := (univ : Finset (Fin 4)).powersetCard 2
  have hsub : P ⊆ allPairs := fun A hA =>
    mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
  have missing : (allPairs \ P).card ≤ 1 := by
    rw [card_sdiff_of_subset hsub]
    have c : allPairs.card = 6 := by simp [allPairs, card_powersetCard]; decide
    change 5 ≤ P.card at many
    omega
  have included : (univ : Finset (Fin 4)).powersetCard 3 ⊆ G.filter (fun A => A.card = 3) := by
    intro U hu
    have u3 := (mem_powersetCard.mp hu).2
    let pairs := U.powersetCard 2
    have ps : pairs ⊆ allPairs := fun A hA =>
      mem_powersetCard.mpr ⟨subset_univ A, (mem_powersetCard.mp hA).2⟩
    have nmore : (pairs \ P).card ≤ 1 :=
      (card_le_card (show pairs \ P ⊆ allPairs \ P from fun k hk =>
        mem_sdiff.mpr ⟨ps (mem_sdiff.mp hk).1, (mem_sdiff.mp hk).2⟩)).trans missing
    have sum := card_sdiff_add_card_inter pairs P
    have pc : pairs.card = 3 := by
      change (U.powersetCard 2).card = 3
      rw [card_powersetCard, u3]
      decide
    obtain ⟨A, hA, B, hB, hab⟩ := one_lt_card.mp (show 1 < (pairs ∩ P).card by omega)
    obtain ⟨ap, aG⟩ := mem_inter.mp hA
    obtain ⟨bp, bG⟩ := mem_inter.mp hB
    obtain ⟨au, a2⟩ := mem_powersetCard.mp ap
    obtain ⟨bu, b2⟩ := mem_powersetCard.mp bp
    have he : A ∪ B = U := by
      apply eq_of_subset_of_card_le (union_subset au bu)
      by_contra! small
      have lower := card_le_card (subset_union_left : A ⊆ A ∪ B)
      have size : (A ∪ B).card = 2 := by omega
      exact hab ((eq_of_subset_of_card_le subset_union_left (by rw [size, a2])).trans
        (eq_of_subset_of_card_le subset_union_right (by rw [size, b2])).symm)
    exact mem_filter.mpr ⟨he ▸ closed A (mem_filter.mp aG).1 B (mem_filter.mp bG).1, u3⟩
  have ans := card_le_card included
  rw [card_powersetCard, card_univ, Fintype.card_fin] at ans
  exact ans

private theorem four_fiber_nonnegative (b : Fin 6) (G : Finset (Finset (Fin 4)))
    (whole : univ ∈ G) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (minimum : ∀ A ∈ G, A.card + b.val = 0 ∨ 4 ≤ A.card + b.val) :
    0 ≤ ∑ A ∈ G, fiberContribution 4 5 3 (A.card + b.val) A.card b.val := by
  let q (j : ℕ) := (G.filter fun A => A.card = j).card
  have cap (j : ℕ) : q j ≤ Nat.choose 4 j := by
    have inc : G.filter (fun A => A.card = j) ⊆ (univ : Finset (Fin 4)).powersetCard j :=
      fun A hA => mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
    have h := card_le_card inc
    simpa [card_powersetCard] using h
  have q0 : q 0 ≤ 1 := cap 0
  have q1 : q 1 ≤ 4 := cap 1
  have q2 : q 2 ≤ 6 := cap 2
  have q3 : q 3 ≤ 4 := cap 3
  have q4 : q 4 = 1 := by
    have pos : 1 ≤ q 4 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨whole, by simp⟩⟩
    have le : q 4 ≤ 1 := cap 4
    omega
  let S := (univ : Finset (Fin 4)).filter (fun x => ({x} : Finset (Fin 4)) ∈ G)
  have singles : q 1 = S.card := by
    have parts : G.filter (fun A => A.card = 1) = S.image (fun x => {x}) := by
      ext A
      constructor
      · intro hA
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).1⟩, rfl⟩
      · rintro hA
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
        exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by simp⟩
    unfold q
    rw [parts, card_image_of_injective _ (fun _ _ h => singleton_injective h)]
  have triples : Nat.choose (q 1) 3 ≤ q 3 := by
    have inc : S.powersetCard 3 ⊆ G.filter (fun A => A.card = 3) := by
      intro A hA
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      have hn : A.Nonempty := card_pos.mp (by omega)
      exact mem_filter.mpr ⟨of_singletons_mem G closed A hn
        (fun x hx => (mem_filter.mp (hs hx)).2), hc⟩
    have h := card_le_card inc
    rw [card_powersetCard, ← singles] at h
    exact h
  have threeSingles : q 1 = 3 → 1 ≤ q 3 := by
    intro h
    rw [h] at triples
    exact triples
  have fourSingles : q 1 = 4 → 4 ≤ q 3 := by
    intro h
    rw [h] at triples
    exact triples
  have fivePairs : 5 ≤ q 2 → 4 ≤ q 3 := many_pairs_force_triples G closed
  have banned (j : ℕ) (h : j + b.val ≠ 0 ∧ j + b.val < 4) : q j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hf, hj⟩ := mem_filter.mp hA
    have ok := minimum A hf
    omega
  let value (j : ℕ) := fiberContribution 4 5 3 (j + b.val) j b.val
  have sum_sizes : (∑ A ∈ G, value A.card) = ∑ j ∈ range 5, (q j : ℤ) * value j := by
    rw [← sum_fiberwise_of_maps_to' (t := range 5)
      (g := fun A : Finset (Fin 4) => A.card) (fun A _ => mem_range.mpr (by
        have h : A.card ≤ 4 := by simpa using card_le_univ A
        omega)) value]
    simp [q]
  change 0 ≤ ∑ A ∈ G, value A.card
  rw [sum_sizes]
  rcases b with ⟨b, bh⟩
  interval_cases b
  · have hn1 := banned 1 (by norm_num)
    have hn2 := banned 2 (by norm_num)
    have hn3 := banned 3 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, hn1, hn2, hn3, q4]
    omega
  · have hn0 := banned 0 (by norm_num)
    have hn1 := banned 1 (by norm_num)
    have hn2 := banned 2 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, hn0, hn1, hn2, q4]
    omega
  · have hn0 := banned 0 (by norm_num)
    have hn1 := banned 1 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, hn0, hn1, q4]
    by_cases hq : 5 ≤ q 2
    · have := fivePairs hq; omega
    · omega
  · have hn0 := banned 0 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, hn0, q4]
    rcases (by omega : q 1 ≤ 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h
    · omega
    · have := threeSingles h; omega
    · have := fourSingles h; omega
  · norm_num [sum_range_succ, value, fiberContribution, q4]
    rcases (by omega : q 1 ≤ 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h
    · omega
    · have := threeSingles h; omega
    · have := fourSingles h; omega
  · norm_num [sum_range_succ, value, fiberContribution, q4]
    omega

private theorem four_member_through_nine {n : ℕ} (F : Finset (Finset (Fin n))) (nle : n ≤ 9)
    (W : Finset (Fin n)) (hW : W.card = 4) (hWF : W ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.card = 0 ∨ 4 ≤ A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin n)) \ W
  have bound : O.card ≤ 5 := by
    change ((univ : Finset (Fin n)) \ W).card ≤ 5
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
    omega
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  have weights := weight_fibers (m := 5) (w := 3) F W O hW hWF bound dis closed
    (fun a => a = 0 ∨ 4 ≤ a) minimum (fun _ => 0) (by
    intro B hB G hfull hclosed hmin
    obtain ⟨A, _, he⟩ := mem_image.mp hB
    have sub : B ⊆ O := by
      rw [← he]
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    rw [inter_eq_right.mpr sub]
    exact four_fiber_nonnegative ⟨B.card, by have := card_le_card sub; omega⟩
      G hfull hclosed hmin)
  apply witness_of_nonnegative_weighted (w := 3) F W O (card_pos.mp (by omega)) (by decide)
  simpa using weights

private theorem adjacent_cardinal_count {n : ℕ} (F : Finset (Finset (Fin n))) (k : ℕ)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (n - k) * (F.filter (fun A => A.card = k)).card ≤
      n.choose (k + 1) + k * (F.filter (fun A => A.card = k + 1)).card := by
  let small := F.filter (fun A => A.card = k)
  let large := (univ : Finset (Fin n)).powersetCard (k + 1)
  let inside (U : Finset (Fin n)) := small.filter (· ⊆ U)
  have size_large : large.card = n.choose (k + 1) := by simp [large, card_powersetCard]
  have present : large.filter (· ∈ F) = F.filter (fun A => A.card = k + 1) := by
    ext U
    simp [large, and_comm]
  have local_bound {U : Finset (Fin n)} (hU : U ∈ large) :
      (inside U).card ≤ 1 + (if U ∈ F then k else 0) := by
    have hsize := (mem_powersetCard.mp hU).2
    have sub : inside U ⊆ U.powersetCard k := fun A hA =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp (mem_filter.mp hA).1).2⟩
    by_cases hu : U ∈ F
    · have h := card_le_card sub
      rw [card_powersetCard, hsize, Nat.choose_succ_self_right] at h
      simpa [hu, Nat.add_comm] using h
    · simp only [if_neg hu, Nat.add_zero]
      by_contra! big
      obtain ⟨A, hA, B, hB, ne⟩ := one_lt_card.mp big
      obtain ⟨au, ak⟩ := mem_powersetCard.mp (sub hA)
      obtain ⟨bu, bk⟩ := mem_powersetCard.mp (sub hB)
      have union : A ∪ B = U := by
        apply eq_of_subset_of_card_le (union_subset au bu)
        by_contra! tooSmall
        have h := card_le_card (subset_union_left : A ⊆ A ∪ B)
        have hs : (A ∪ B).card = k := by omega
        exact ne ((eq_of_subset_of_card_le subset_union_left (by rw [ak, hs])).trans
          (eq_of_subset_of_card_le subset_union_right (by rw [bk, hs])).symm)
      exact hu (union ▸ closed A (mem_filter.mp (mem_filter.mp hA).1).1
        B (mem_filter.mp (mem_filter.mp hB).1).1)
  have exact_count : (∑ U ∈ large, (inside U).card) = (n - k) * small.card := by
    calc
      _ = ∑ U ∈ large, ∑ A ∈ small, if A ⊆ U then (1 : ℕ) else 0 := by
        simp only [inside, ← sum_filter]
        simp
      _ = ∑ A ∈ small, ∑ U ∈ large, if A ⊆ U then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _A ∈ small, (n - k) := by
        apply sum_congr rfl
        intro A hA
        have ha := (mem_filter.mp hA).2
        rw [← sum_filter]
        simpa [large, ha] using card_filter_powersetCard_subset A (univ : Finset (Fin n))
          (k + 1) (subset_univ A) (by omega)
      _ = _ := by simp [Nat.mul_comm]
  have bound_count : (∑ U ∈ large, (1 + if U ∈ F then k else 0)) =
      n.choose (k + 1) + k * (F.filter (fun A => A.card = k + 1)).card := by
    rw [sum_add_distrib, ← sum_filter, present]
    simp [size_large, Nat.mul_comm]
  rw [← exact_count, ← bound_count]
  exact sum_le_sum (fun U hU => local_bound hU)

private def tenFourLower : ℕ → ℤ
  | 0 => 0
  | 1 => 35
  | 2 => 0
  | 3 => -24
  | 4 => -2
  | 5 => 67
  | _ => 123

private theorem ten_four_fiber (b : Fin 7) (G : Finset (Finset (Fin 4)))
    (whole : univ ∈ G) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (minimum : ∀ A ∈ G, A.card + b.val = 0 ∨ 4 ≤ A.card + b.val) :
    tenFourLower b.val ≤ ∑ A ∈ G, fiberContribution 4 6 3 (A.card + b.val) A.card b.val := by
  let q (j : ℕ) := (G.filter fun A => A.card = j).card
  have cap (j : ℕ) : q j ≤ Nat.choose 4 j := by
    have inc : G.filter (fun A => A.card = j) ⊆ (univ : Finset (Fin 4)).powersetCard j :=
      fun A hA => mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
    have h := card_le_card inc
    simpa [card_powersetCard] using h
  have q0 : q 0 ≤ 1 := cap 0
  have q1 : q 1 ≤ 4 := cap 1
  have q2 : q 2 ≤ 6 := cap 2
  have q3 : q 3 ≤ 4 := cap 3
  have q4 : q 4 = 1 := by
    have pos : 1 ≤ q 4 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨whole, by simp⟩⟩
    have le : q 4 ≤ 1 := cap 4
    omega
  let S := (univ : Finset (Fin 4)).filter (fun x => ({x} : Finset (Fin 4)) ∈ G)
  have singles : q 1 = S.card := by
    have parts : G.filter (fun A => A.card = 1) = S.image (fun x => {x}) := by
      ext A
      constructor
      · intro hA
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).1⟩, rfl⟩
      · rintro hA
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
        exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by simp⟩
    unfold q
    rw [parts, card_image_of_injective _ (fun _ _ h => singleton_injective h)]
  have triples : Nat.choose (q 1) 3 ≤ q 3 := by
    have inc : S.powersetCard 3 ⊆ G.filter (fun A => A.card = 3) := by
      intro A hA
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      have hn : A.Nonempty := card_pos.mp (by omega)
      exact mem_filter.mpr ⟨of_singletons_mem G closed A hn
        (fun x hx => (mem_filter.mp (hs hx)).2), hc⟩
    have h := card_le_card inc
    rw [card_powersetCard, ← singles] at h
    exact h
  have threeSingles : q 1 = 3 → 1 ≤ q 3 := by
    intro h
    rw [h] at triples
    exact triples
  have fourSingles : q 1 = 4 → 4 ≤ q 3 := by
    intro h
    rw [h] at triples
    exact triples
  have fivePairs : 5 ≤ q 2 → 4 ≤ q 3 := many_pairs_force_triples G closed
  have banned (j : ℕ) (h : j + b.val ≠ 0 ∧ j + b.val < 4) : q j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hf, hj⟩ := mem_filter.mp hA
    have ok := minimum A hf
    omega
  have twoSingles (h : q 1 = 2) : 1 ≤ q 2 := by
    have inc : S.powersetCard 2 ⊆ G.filter (fun A => A.card = 2) := by
      intro A hA
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      exact mem_filter.mpr ⟨of_singletons_mem G closed A (card_pos.mp (by omega))
        (fun x hx => (mem_filter.mp (hs hx)).2), hc⟩
    have bound := card_le_card inc
    rw [card_powersetCard, ← singles, h] at bound
    exact bound
  have adjacent := adjacent_cardinal_count G 2 closed
  change 2 * q 2 ≤ 4 + 2 * q 3 at adjacent
  let value (j : ℕ) := fiberContribution 4 6 3 (j + b.val) j b.val
  have sum_sizes : (∑ A ∈ G, value A.card) = ∑ j ∈ range 5, (q j : ℤ) * value j := by
    rw [← sum_fiberwise_of_maps_to' (t := range 5)
      (g := fun A : Finset (Fin 4) => A.card) (fun A _ => mem_range.mpr (by
        have h : A.card ≤ 4 := by simpa using card_le_univ A
        omega)) value]
    simp [q]
  change tenFourLower b.val ≤ ∑ A ∈ G, value A.card
  rw [sum_sizes]
  rcases b with ⟨b, bh⟩
  interval_cases b
  · have hn1 := banned 1 (by norm_num)
    have hn2 := banned 2 (by norm_num)
    have hn3 := banned 3 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, tenFourLower, hn1, hn2, hn3, q4]
    omega
  · have hn0 := banned 0 (by norm_num)
    have hn1 := banned 1 (by norm_num)
    have hn2 := banned 2 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, tenFourLower, hn0, hn1, hn2, q4]
  · have hn0 := banned 0 (by norm_num)
    have hn1 := banned 1 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, tenFourLower, hn0, hn1, q4]
    rcases (by omega : q 2 ≤ 3 ∨ q 2 = 4 ∨ 5 ≤ q 2) with h | h | h
    · omega
    · omega
    · have := fivePairs h; omega
  · have hn0 := banned 0 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, tenFourLower, hn0, q4]
    rcases (by omega : q 1 ≤ 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h
    · omega
    · have := threeSingles h; omega
    · have := fourSingles h; omega
  · norm_num [sum_range_succ, value, fiberContribution, tenFourLower, q4]
    rcases (by omega : q 1 ≤ 1 ∨ q 1 = 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h | h
    · omega
    · have := twoSingles h; omega
    · have := threeSingles h; omega
    · have := fourSingles h; omega
  · norm_num [sum_range_succ, value, fiberContribution, tenFourLower, q4]
    rcases (by omega : q 1 ≤ 1 ∨ q 1 = 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h | h
    · omega
    · have := twoSingles h; omega
    · have a := threeSingles h; omega
    · have := fourSingles h; omega
  · norm_num [sum_range_succ, value, fiberContribution, tenFourLower, q4]
    rcases (by omega : q 1 ≤ 1 ∨ q 1 = 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h | h
    · omega
    · have := twoSingles h; omega
    · have a := threeSingles h; omega
    · have := fourSingles h; omega

private theorem five_joins_four {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.card = 5)
    (T : Finset (Finset α)) (hT : T ⊆ U.powersetCard 3) (large : 4 < T.card) :
    ∃ A ∈ T, ∃ B ∈ T, A ∪ B = U := by
  by_contra! noJoin
  let E := T.image (fun A => U \ A)
  have inj : Set.InjOn (fun A : Finset α => U \ A) T := by
    intro A hA B hB eq
    have recover {X : Finset α} (hX : X ∈ T) : U \ (U \ X) = X :=
      Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp (hT hX)).1
    exact (recover hA).symm.trans ((congrArg (fun X : Finset α => U \ X) eq).trans (recover hB))
  have big : 4 < E.card := by rwa [card_image_of_injOn inj]
  have shape (A) (hA : A ∈ E) : A ⊆ U ∧ A.card = 2 := by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
    obtain ⟨sub, h3⟩ := mem_powersetCard.mp (hT hB)
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset sub, hU, h3]⟩
  have meet (A) (hA : A ∈ E) (B) (hB : B ∈ E) : ∃ x ∈ A, x ∈ B := by
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hA
    obtain ⟨D, hD, rfl⟩ := mem_image.mp hB
    by_contra! dis
    apply noJoin C hC D hD
    apply Subset.antisymm (union_subset (mem_powersetCard.mp (hT hC)).1 (mem_powersetCard.mp (hT hD)).1)
    intro x hx
    by_cases hc : x ∈ C
    · exact mem_union.mpr (Or.inl hc)
    · exact mem_union.mpr (Or.inr (by simpa [hx] using dis x (mem_sdiff.mpr ⟨hx, hc⟩)))
  have notStar (x : α) : ∃ A ∈ E, x ∉ A := by
    by_contra! star
    obtain ⟨A, hA⟩ := card_pos.mp (show 0 < E.card by omega)
    have xU := (shape A hA).1 (star A hA)
    have sub : E ⊆ (U.powersetCard 2).filter (fun C => ({x} : Finset α) ⊆ C) :=
      fun B hB => mem_filter.mpr ⟨mem_powersetCard.mpr (shape B hB), singleton_subset_iff.mpr (star B hB)⟩
    have bound := card_le_card sub
    rw [card_filter_powersetCard_subset _ U 2 (singleton_subset_iff.mpr xU) (by simp), hU,
      card_singleton] at bound
    norm_num at bound
    omega
  obtain ⟨A, ha⟩ := card_pos.mp (show 0 < E.card by omega)
  obtain ⟨a, b, ab, rfl⟩ := card_eq_two.mp (shape A ha).2
  obtain ⟨B, hb, abB⟩ := notStar a
  obtain ⟨C, hc, bcC⟩ := notStar b
  obtain ⟨v, hv, hvB⟩ := meet {a, b} ha B hb
  have bB : b ∈ B := by
    rcases (show v = a ∨ v = b from by simpa using hv) with rfl | rfl
    · exact (abB hvB).elim
    · exact hvB
  obtain ⟨w, hw, hwC⟩ := meet {a, b} ha C hc
  have aC : a ∈ C := by
    rcases (show w = a ∨ w = b from by simpa using hw) with rfl | rfl
    · exact hwC
    · exact (bcC hwC).elim
  obtain ⟨c, cb, cc⟩ := meet B hb C hc
  have ca : c ≠ a := fun eq => abB (eq ▸ cb)
  have cnotb : c ≠ b := fun eq => bcC (eq ▸ cc)
  have pairEq {S : Finset α} {x y : α} (hS : S.card = 2) (xy : x ≠ y)
      (hx : x ∈ S) (hy : y ∈ S) : S = {x, y} :=
    (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by simp [xy, hS])).symm
  have bEq : B = {b, c} := pairEq (shape B hb).2 cnotb.symm bB cb
  have cEq : C = {a, c} := pairEq (shape C hc).2 ca.symm aC cc
  have sub : E ⊆ ({a, b, c} : Finset α).powersetCard 2 := by
    intro D hd
    refine mem_powersetCard.mpr ⟨?_, (shape D hd).2⟩
    obtain ⟨x, xD, xA⟩ := meet D hd {a, b} ha
    rcases (show x = a ∨ x = b from by simpa using xA) with rfl | rfl
    · obtain ⟨y, yD, yB⟩ := meet D hd B hb
      rcases (show y = b ∨ y = c from by simpa [bEq] using yB) with rfl | rfl
      · rw [pairEq (shape D hd).2 ab xD yD]
        exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
      · rw [pairEq (shape D hd).2 ca.symm xD yD]
        exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
    · obtain ⟨y, yD, yC⟩ := meet D hd C hc
      rcases (show y = a ∨ y = c from by simpa [cEq] using yC) with rfl | rfl
      · rw [pairEq (shape D hd).2 ab.symm xD yD]
        exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
      · rw [pairEq (shape D hd).2 cnotb.symm xD yD]
        exact insert_subset (by simp) (singleton_subset_iff.mpr (by simp))
  have bound := card_le_card sub
  rw [card_powersetCard, show ({a, b, c} : Finset α).card = 3 by simp [ab, ca.symm, cnotb.symm]] at bound
  norm_num at bound
  omega

namespace SixParts

private abbrev Ground := Fin 6
private abbrev Family := Finset (Finset Ground)

private def support (T : Family) (x : Ground) : Family :=
  T.filter (x ∈ ·)

private def minimumSupport (T : Family) (x : Ground) : Prop :=
  ∀ y, support T y ⊆ support T x → support T y = support T x

private noncomputable def minima (T : Family) : Finset Family := by
  classical
  exact (univ.filter (minimumSupport T)).image (support T)

private def incidenceClass (T Q : Family) : Finset Ground :=
  univ.filter (fun x => support T x = Q)

private theorem min_below (T : Family) (x : Ground) :
    ∃ i, minimumSupport T i ∧ support T i ⊆ support T x := by
  classical
  let eligible := univ.filter (fun i => support T i ⊆ support T x)
  obtain ⟨i, hi, hleast⟩ := exists_min_image eligible (fun j => (support T j).card)
    ⟨x, mem_filter.mpr ⟨mem_univ _, Subset.rfl⟩⟩
  have hbelow := (mem_filter.mp hi).2
  refine ⟨i, ?_, hbelow⟩
  intro y hy
  exact eq_of_subset_of_card_le hy (hleast y (mem_filter.mpr ⟨mem_univ _, hy.trans hbelow⟩))

private theorem at_least_two_minima (T : Family)
    (hT : ∀ A ∈ T, A.card = 3)
    (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A) : 2 ≤ (minima T).card := by
  classical
  let above (Q : Family) : Finset Ground := univ.filter (fun x => Q ⊆ support T x)
  have bound {Q : Family} (hQ : Q ∈ minima T) : (above Q).card ≤ 3 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
    obtain ⟨A, hA, hi⟩ := cover i
    have hs : A ∈ support T i := mem_filter.mpr ⟨hA, hi⟩
    have sub : above (support T i) ⊆ A := by
      intro j hj
      exact (mem_filter.mp ((mem_filter.mp hj).2 hs)).2
    exact (card_le_card sub).trans (hT A hA).le
  have covered : (univ : Finset Ground) ⊆ (minima T).biUnion above := by
    intro x _
    obtain ⟨i, hmin, hsub⟩ := min_below T x
    exact mem_biUnion.mpr ⟨support T i, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hmin⟩, rfl⟩,
      mem_filter.mpr ⟨mem_univ x, hsub⟩⟩
  have big : 6 ≤ 3 * (minima T).card := calc
    _ = (univ : Finset Ground).card := by decide
    _ ≤ ((minima T).biUnion above).card := card_le_card covered
    _ ≤ ∑ Q ∈ minima T, (above Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ minima T, 3 := sum_le_sum (fun _ hQ => bound hQ)
    _ = _ := by simp [Nat.mul_comm]
  omega

private theorem mem_of_covered {F : Family} {U : Finset Ground} (hU : U.Nonempty)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (cover : ∀ x ∈ U, ∃ A ∈ F, A ⊆ U ∧ x ∈ A) : U ∈ F := by
  classical
  let inside := F.filter (· ⊆ U)
  obtain ⟨i, hi⟩ := hU
  obtain ⟨A, hAF, hAU, _⟩ := cover i hi
  obtain ⟨B, hB, hmax⟩ := exists_max_image inside card ⟨A, mem_filter.mpr ⟨hAF, hAU⟩⟩
  have hBU := (mem_filter.mp hB).2
  have eq : U = B := by
    apply Subset.antisymm ?_ hBU
    intro x hx
    obtain ⟨C, hCF, hCU, hxC⟩ := cover x hx
    have hjoin : B ∪ C ∈ inside := mem_filter.mpr
      ⟨closed B (mem_filter.mp hB).1 C hCF, union_subset hBU hCU⟩
    have heq : B = B ∪ C := eq_of_subset_of_card_le subset_union_left (hmax _ hjoin)
    rw [heq]
    exact mem_union.mpr (Or.inr hxC)
  exact eq.symm ▸ (mem_filter.mp hB).1

private theorem class_nonempty {T : Family} {Q : Family} (hQ : Q ∈ minima T) :
    (incidenceClass T Q).Nonempty := by
  classical
  obtain ⟨i, _, rfl⟩ := mem_image.mp hQ
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private theorem singleton_count {F T : Family} (hTF : T ⊆ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    ((minima T).filter (fun Q => (incidenceClass T Q).card = 1)).card ≤
      (F.filter (fun A => A.card = 5)).card := by
  classical
  let I := univ.filter (fun i : Ground => minimumSupport T i ∧
    ∀ j, support T j = support T i → j = i)
  let fives := F.filter (fun A => A.card = 5)
  have sub : (minima T).filter (fun Q => (incidenceClass T Q).card = 1) ⊆
      I.image (support T) := by
    intro Q hQ
    obtain ⟨hQ, hcount⟩ := mem_filter.mp hQ
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hQ
    obtain ⟨i, eq⟩ := card_eq_one.mp hcount
    have hj' : j ∈ incidenceClass T (support T j) := mem_filter.mpr ⟨mem_univ _, rfl⟩
    rw [eq] at hj'
    have hij : j = i := mem_singleton.mp hj'
    have unique (k : Ground) (hk : support T k = support T j) : k = j := by
      have hkm : k ∈ incidenceClass T (support T j) := mem_filter.mpr ⟨mem_univ _, hk⟩
      rw [eq] at hkm
      exact (mem_singleton.mp hkm).trans hij.symm
    exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2, unique⟩, rfl⟩
  let erasePoint (i : Ground) := (univ : Finset Ground).erase i
  have bound (i : Ground) (hi : i ∈ I) : erasePoint i ∈ fives := by
    obtain ⟨hmin, huniq⟩ := (mem_filter.mp hi).2
    have hcard : (erasePoint i).card = 5 := by
      dsimp [erasePoint]
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hne : (erasePoint i).Nonempty := card_pos.mp (hcard.symm ▸ (by decide : 0 < 5))
    refine mem_filter.mpr ⟨mem_of_covered hne closed ?_, hcard⟩
    intro x hx
    have neq : x ≠ i := (mem_erase.mp hx).1
    have noSub : ¬ support T x ⊆ support T i := fun h => neq (huniq x (hmin x h))
    obtain ⟨A, hA, hnot⟩ := not_subset.mp noSub
    obtain ⟨hAT, hxA⟩ := mem_filter.mp hA
    have ni : i ∉ A := fun h => hnot (mem_filter.mpr ⟨hAT, h⟩)
    exact ⟨A, hTF hAT, subset_erase.mpr ⟨subset_univ _, ni⟩, hxA⟩
  have inj : Function.Injective erasePoint := by
    intro i j he
    by_contra neq
    have hm : i ∈ erasePoint j := mem_erase.mpr ⟨neq, mem_univ _⟩
    rw [← he] at hm
    exact notMem_erase _ _ hm
  exact (card_le_card sub).trans (card_image_le.trans
    (card_le_card_of_injOn erasePoint bound inj.injOn))

private theorem class_disjoint {T Q P : Family} (hne : Q ≠ P) :
    Disjoint (incidenceClass T Q) (incidenceClass T P) := by
  apply disjoint_left.mpr
  intro x hx hy
  exact hne ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

private theorem class_subset_of_point {T Q : Family} {A : Finset Ground} {x : Ground}
    (hA : A ∈ T) (hxA : x ∈ A) (hxQ : x ∈ incidenceClass T Q) :
    incidenceClass T Q ⊆ A := by
  intro y hy
  have ex := (mem_filter.mp hxQ).2
  have ey := (mem_filter.mp hy).2
  have ha : A ∈ support T x := mem_filter.mpr ⟨hA, hxA⟩
  rw [ex, ← ey] at ha
  exact (mem_filter.mp ha).2

private theorem count_from_large_classes (T : Family) (hT : ∀ A ∈ T, A.card = 3)
    (K : Finset Family) (large : ∀ Q ∈ K, 1 < (incidenceClass T Q).card) :
    ∃ W : Finset Ground,
      W.card + 2 * K.card ≤ 6 ∧
      T.card ≤ Nat.choose W.card 3 + K.card * max 1 W.card := by
  classical
  let B := K.biUnion (incidenceClass T)
  let W := (univ : Finset Ground) \ B
  let extras (Q : Family) : Family :=
    if (incidenceClass T Q).card = 2 then W.image (fun a => insert a (incidenceClass T Q))
    else {incidenceClass T Q}
  let allowed := W.powersetCard 3 ∪ K.biUnion extras
  have hdis : (↑K : Set Family).PairwiseDisjoint (incidenceClass T) := by
    intro Q _ P _ hne
    exact class_disjoint hne
  have hK : 2 * K.card ≤ B.card := by
    change _ ≤ (K.biUnion (incidenceClass T)).card
    rw [card_biUnion hdis]
    have h := sum_le_sum (s := K) (f := fun _ => 2)
      (g := fun Q => (incidenceClass T Q).card) (fun Q hQ => large Q hQ)
    simpa [Nat.mul_comm] using h
  have hsum : W.card + 2 * K.card ≤ 6 := by
    change ((univ : Finset Ground) \ B).card + 2 * K.card ≤ 6
    rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin]
    have : B.card ≤ 6 := by simpa using card_le_univ B
    omega
  have sub : T ⊆ allowed := by
    intro A hA
    by_cases hinside : A ⊆ W
    · exact mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨hinside, hT A hA⟩))
    obtain ⟨x, hxA, hxW⟩ := not_subset.mp hinside
    have hxB : x ∈ B := by
      by_contra h
      exact hxW (mem_sdiff.mpr ⟨mem_univ _, h⟩)
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hxB
    let C := incidenceClass T Q
    have hCA : C ⊆ A := class_subset_of_point hA hxA hxQ
    have hC_le : C.card ≤ 3 := (card_le_card hCA).trans (hT A hA).le
    have hC_ge : 2 ≤ C.card := large Q hQ
    apply mem_union.mpr
    right
    apply mem_biUnion.mpr
    refine ⟨Q, hQ, ?_⟩
    by_cases htwo : C.card = 2
    · have hdif : (A \ C).card = 1 := by
        rw [card_sdiff_of_subset hCA, hT A hA, htwo]
      obtain ⟨z, heq⟩ := card_eq_one.mp hdif
      have hz : z ∈ A \ C := by rw [heq]; simp
      have hzA := (mem_sdiff.mp hz).1
      have hnC := (mem_sdiff.mp hz).2
      have hzW : z ∈ W := by
        apply mem_sdiff.mpr
        refine ⟨mem_univ _, ?_⟩
        intro hzB
        obtain ⟨P, hP, hzP⟩ := mem_biUnion.mp hzB
        have hne : Q ≠ P := by
          intro h
          apply hnC
          change z ∈ incidenceClass T Q
          simpa only [h] using hzP
        have hPA : incidenceClass T P ⊆ A := class_subset_of_point hA hzA hzP
        have big := card_le_card (union_subset hCA hPA)
        rw [card_union_of_disjoint (class_disjoint hne), hT A hA] at big
        have hp := large P hP
        change C.card + (incidenceClass T P).card ≤ 3 at big
        omega
      have eq : insert z C = A := by
        apply eq_of_subset_of_card_le (insert_subset hzA hCA)
        rw [card_insert_of_notMem hnC, htwo, hT A hA]
      change A ∈ (if C.card = 2 then W.image (fun a => insert a C) else {C})
      rw [if_pos htwo]
      exact mem_image.mpr ⟨z, hzW, eq⟩
    · have hsize : C.card = 3 := by omega
      have eq : C = A := eq_of_subset_of_card_le hCA (by rw [hsize, hT A hA])
      change A ∈ (if C.card = 2 then W.image (fun a => insert a C) else {C})
      rw [if_neg htwo]
      exact mem_singleton.mpr eq.symm
  have extra_card (Q : Family) : (extras Q).card ≤ max 1 W.card := by
    by_cases h2 : (incidenceClass T Q).card = 2
    · simp only [extras, if_pos h2]
      exact card_image_le.trans (le_max_right _ _)
    · simp only [extras, if_neg h2, card_singleton]
      exact le_max_left _ _
  have output_card : allowed.card ≤ Nat.choose W.card 3 + K.card * max 1 W.card := calc
    _ ≤ (W.powersetCard 3).card + (K.biUnion extras).card := card_union_le _ _
    _ ≤ Nat.choose W.card 3 + ∑ Q ∈ K, (extras Q).card := by
      rw [card_powersetCard]
      exact Nat.add_le_add_left card_biUnion_le _
    _ ≤ _ := by
      apply Nat.add_le_add_left
      calc
        _ ≤ ∑ _Q ∈ K, max 1 W.card := sum_le_sum (fun Q _ => extra_card Q)
        _ = _ := by simp
  exact ⟨W, hsum, (card_le_card sub).trans output_card⟩

private theorem duplicate_support_five_count {F T : Family}
    (hTF : T ⊆ F) (triple : ∀ A ∈ T, A.card = 3)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {x y : Ground} (hne : x ≠ y) (same : support T x = support T y) :
    ∃ d : ℕ, d ≤ 4 ∧ T.card ≤ 4 + d ∧
      Nat.choose d 3 ≤ (F.filter (fun A => A.card = 5)).card := by
  let C : Finset Ground := {x, y}
  let R := (univ : Finset Ground) \ C
  let third := R.filter (fun z => insert z C ∈ T)
  have c2 : C.card = 2 := by simp [C, hne]
  have r4 : R.card = 4 := by
    change ((univ : Finset Ground) \ C).card = 4
    rw [card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin, c2]
  have bound : third.card ≤ 4 := (card_le_card (filter_subset _ _)).trans r4.le
  have both {A : Finset Ground} (ha : A ∈ T) : x ∈ A ↔ y ∈ A := by
    constructor
    · intro hx
      have h : A ∈ support T x := mem_filter.mpr ⟨ha, hx⟩
      rw [same] at h
      exact (mem_filter.mp h).2
    · intro hy
      have h : A ∈ support T y := mem_filter.mpr ⟨ha, hy⟩
      rw [← same] at h
      exact (mem_filter.mp h).2
  have cover : T ⊆ R.powersetCard 3 ∪ third.image (fun z => insert z C) := by
    intro A ha
    by_cases hx : x ∈ A
    · have sub : C ⊆ A := insert_subset hx (singleton_subset_iff.mpr ((both ha).mp hx))
      have h1 : (A \ C).card = 1 := by rw [card_sdiff_of_subset sub, triple A ha, c2]
      obtain ⟨z, hz⟩ := card_eq_one.mp h1
      have hm : z ∈ A \ C := by simp [hz]
      have eq : insert z C = A := by
        have he := sdiff_union_inter A C
        rw [hz, inter_eq_right.mpr sub] at he
        simpa using he
      exact mem_union.mpr (Or.inr (mem_image.mpr ⟨z,
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hm).2⟩, eq.symm ▸ ha⟩, eq⟩))
    · have hy := fun h => hx ((both ha).mpr h)
      have sub : A ⊆ R := by
        intro z hz
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        simp only [C, mem_insert, mem_singleton]
        rintro (rfl | rfl)
        · exact hx hz
        · exact hy hz
      exact mem_union.mpr (Or.inl (mem_powersetCard.mpr ⟨sub, triple A ha⟩))
  have tBound : T.card ≤ 4 + third.card := calc
    _ ≤ (R.powersetCard 3 ∪ third.image (fun z => insert z C)).card := card_le_card cover
    _ ≤ (R.powersetCard 3).card + (third.image (fun z => insert z C)).card := card_union_le _ _
    _ ≤ _ := by rw [card_powersetCard, r4]; exact Nat.add_le_add_left card_image_le _
  let candidates := third.powersetCard 3
  have dis {A : Finset Ground} (ha : A ∈ candidates) : Disjoint A C :=
    disjoint_of_subset_left ((mem_powersetCard.mp ha).1.trans (filter_subset _ _)) disjoint_sdiff_self_left
  have inj : Set.InjOn (fun A : Finset Ground => A ∪ C) candidates := by
    intro A ha B hb eq
    have eq' := congrArg (fun U : Finset Ground => U \ C) eq
    simpa only [union_sdiff_cancel_right (dis ha), union_sdiff_cancel_right (dis hb)] using eq'
  have fives : candidates.image (fun A => A ∪ C) ⊆ F.filter (fun A => A.card = 5) := by
    intro U hu
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨sub, h3⟩ := mem_powersetCard.mp ha
    have h5 : (A ∪ C).card = 5 := by rw [card_union_of_disjoint (dis ha), h3, c2]
    obtain ⟨a, haA⟩ := card_pos.mp (show 0 < A.card by omega)
    have family (b : Ground) (hb : b ∈ A) : insert b C ∈ F :=
      hTF (mem_filter.mp (sub hb)).2
    have joined : A ∪ C ∈ F := by
      apply mem_of_covered (card_pos.mp (by omega)) closed
      intro b hb
      rcases mem_union.mp hb with hA | hC
      · exact ⟨insert b C, family b hA, insert_subset hb (subset_union_right), mem_insert_self _ _⟩
      · exact ⟨insert a C, family a haA,
          insert_subset (mem_union.mpr (Or.inl haA)) subset_union_right, mem_insert_of_mem hC⟩
    exact mem_filter.mpr ⟨joined, h5⟩
  have cnt := card_le_card fives
  rw [card_image_of_injOn inj] at cnt
  change (third.powersetCard 3).card ≤ _ at cnt
  rw [card_powersetCard] at cnt
  exact ⟨third.card, bound, tBound, cnt⟩

private def missingFives (F : Family) : Finset Ground :=
  univ.filter (fun x => univ.erase x ∉ F)

private theorem missingFives_card (F : Family) :
    (missingFives F).card + (F.filter (fun A => A.card = 5)).card = 6 := by
  let g : Ground → Finset Ground := fun x => univ.erase x
  let present := univ.filter (fun x => g x ∈ F)
  have inj : Function.Injective g := by
    intro a b eq
    by_contra ne
    have ha : a ∈ g b := mem_erase.mpr ⟨ne, mem_univ _⟩
    exact notMem_erase a _ (eq.symm ▸ ha)
  have images : present.image g = F.filter (fun A => A.card = 5) := by
    ext A
    constructor
    · intro hA
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by simp [g]⟩
    · intro hA
      obtain ⟨hF, h5⟩ := mem_filter.mp hA
      have one : ((univ : Finset Ground) \ A).card = 1 := by
        rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, h5]
      obtain ⟨x, hx⟩ := card_eq_one.mp one
      have notIn : x ∉ A := (mem_sdiff.mp (by simp [hx] : x ∈ (univ : Finset Ground) \ A)).2
      have eq : A = g x := eq_of_subset_of_card_le
        (subset_erase.mpr ⟨subset_univ A, notIn⟩) (by simp [g, h5])
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, eq ▸ hF⟩, eq.symm⟩
  rw [← images, card_image_of_injective _ inj]
  have both := card_filter_add_card_filter_not (s := (univ : Finset Ground)) (p := fun x => g x ∈ F)
  simpa [missingFives, present, g, Nat.add_comm] using both

private theorem absence_counts {F T : Family} (hTF : T ⊆ F)
    (hT : ∀ A ∈ T, A.card = 3) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {M : Finset Ground} (hm : M ⊆ missingFives F) :
    (∑ A ∈ T, (M \ A).card) ≤ 4 * M.card := by
  let avoiding (x : Ground) := T.filter (x ∉ ·)
  have local_count (x) (hx : x ∈ M) : (avoiding x).card ≤ 4 := by
    have absent : (univ : Finset Ground).erase x ∉ F := (mem_filter.mp (hm hx)).2
    by_contra! tooMany
    obtain ⟨A, hA, B, hB, union⟩ := five_joins_four (univ.erase x) (by simp)
      (avoiding x) (by
        intro A hA
        exact mem_powersetCard.mpr ⟨subset_erase.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩,
          hT A (mem_filter.mp hA).1⟩) tooMany
    exact absent (union ▸ closed A (hTF (mem_filter.mp hA).1) B (hTF (mem_filter.mp hB).1))
  have counts : (∑ A ∈ T, (M \ A).card) = ∑ x ∈ M, (avoiding x).card := by
    calc
      _ = ∑ A ∈ T, ∑ x ∈ M, if x ∉ A then 1 else 0 := by
        apply sum_congr rfl
        intro A _
        rw [← sum_filter]
        simp [filter_notMem_eq_sdiff]
      _ = ∑ x ∈ M, ∑ A ∈ T, if x ∉ A then 1 else 0 := sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter]
        simp [avoiding]
  rw [counts]
  exact (sum_le_sum local_count).trans (by simp [Nat.mul_comm])

private theorem few_triples_when_missing {F T : Family} (hTF : T ⊆ F)
    (hT : ∀ A ∈ T, A.card = 3) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    {M : Finset Ground} (hm : M ⊆ missingFives F) (small : M.card ≤ 3) :
    T.card ≤ 4 * M.card + (6 - M.card).choose (3 - M.card) := by
  let C := T.filter (fun A => M ⊆ A)
  have hC : C ⊆ ((univ : Finset Ground).powersetCard 3).filter (fun A => M ⊆ A) :=
    fun A hA => mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hT A (mem_filter.mp hA).1⟩,
      (mem_filter.mp hA).2⟩
  have bound := card_le_card hC
  rw [card_filter_powersetCard_subset M univ 3 (subset_univ _) small,
    card_univ, Fintype.card_fin] at bound
  have local_count (A) (hA : A ∈ T) : (if ¬ M ⊆ A then 1 else 0) ≤ (M \ A).card := by
    by_cases ha : M ⊆ A
    · simp [ha]
    · simpa [ha] using card_pos.mpr (sdiff_nonempty.mpr ha)
  have counts := sum_le_sum local_count
  rw [← sum_filter] at counts
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at counts
  have eq : T.filter (fun A => ¬ M ⊆ A) = T \ C := by ext A; simp [C]; tauto
  rw [eq] at counts
  have exact_count := card_sdiff_of_subset (filter_subset (fun A => M ⊆ A) T)
  change (T \ C).card = T.card - C.card at exact_count
  have le := card_le_card (filter_subset (fun A => M ⊆ A) T)
  change C.card ≤ T.card at le
  have score := absence_counts hTF hT closed hm
  omega

private theorem ten_triples_when_four_missing {F T : Family} (hTF : T ⊆ F)
    (hT : ∀ A ∈ T, A.card = 3) (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (size : (missingFives F).card = 4) : T.card ≤ 10 := by
  let M := missingFives F
  let C := T.filter (· ⊆ M)
  have bound : C.card ≤ 4 := by
    have sub : C ⊆ M.powersetCard 3 := fun A hA =>
      mem_powersetCard.mpr ⟨(mem_filter.mp hA).2, hT A (mem_filter.mp hA).1⟩
    have h := card_le_card sub
    simpa [card_powersetCard, M, size] using h
  have local_count (A) (hA : A ∈ T) : 2 ≤ (M \ A).card + (if A ⊆ M then 1 else 0) := by
    have split := card_sdiff_add_card_inter M A
    have cap : (M ∩ A).card ≤ A.card := card_le_card inter_subset_right
    have a3 := hT A hA
    change M.card = 4 at size
    by_cases ha : A ⊆ M
    · simp only [if_pos ha]
      omega
    · simp only [if_neg ha, Nat.add_zero]
      have more : (M ∩ A).card < A.card := card_lt_card
        (ssubset_of_subset_of_ne inter_subset_right (fun eq => ha (eq ▸ inter_subset_left)))
      omega
  have score := sum_le_sum local_count
  simp only [sum_const, smul_eq_mul, sum_add_distrib] at score
  rw [← sum_filter] at score
  simp only [sum_const, smul_eq_mul, Nat.mul_one] at score
  change T.card * 2 ≤ (∑ A ∈ T, (M \ A).card) + C.card at score
  have upper := absence_counts hTF hT closed (show M ⊆ missingFives F from Subset.rfl)
  change M.card = 4 at size
  omega

private theorem few_fives_full_support {F T : Family} (hTF : T ⊆ F)
    (hT : ∀ A ∈ T, A.card = 3) (cover : ∀ x : Ground, ∃ A ∈ T, x ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    let g := (F.filter (fun A => A.card = 5)).card
    (g = 0 → T.card ≤ 4) ∧ (g = 1 → T.card ≤ 7) := by
  let K := (minima T).filter (fun Q => 1 < (incidenceClass T Q).card)
  have large (Q : Family) (hQ : Q ∈ K) : 1 < (incidenceClass T Q).card := (mem_filter.mp hQ).2
  have atLeast := at_least_two_minima T hT cover
  let one := (minima T).filter (fun Q => (incidenceClass T Q).card = 1)
  have singletonBound : one.card ≤ (F.filter (fun A => A.card = 5)).card :=
    singleton_count hTF closed
  have count : K.card + one.card = (minima T).card := by
    have eq : (minima T).filter (fun Q => ¬ (incidenceClass T Q).card = 1) = K := by
      ext Q
      simp only [K, mem_filter]
      by_cases hm : Q ∈ minima T
      · have pos := card_pos.mpr (class_nonempty hm)
        simp only [hm, true_and]
        omega
      · simp [hm]
    have h := card_filter_add_card_filter_not (s := minima T)
      (p := fun Q => (incidenceClass T Q).card = 1)
    rw [eq] at h
    simpa only [Nat.add_comm, one] using h
  constructor
  · intro zero
    have k2 : 2 ≤ K.card := by omega
    obtain ⟨W, loc, bound⟩ := count_from_large_classes T hT K large
    have w2 : W.card ≤ 2 := by omega
    rw [Nat.choose_eq_zero_of_lt (by omega : W.card < 3), Nat.zero_add] at bound
    rcases (by omega : K.card = 2 ∨ K.card = 3) with e | e
    · rw [e] at bound
      have : max 1 W.card ≤ 2 := max_le (by decide) w2
      omega
    · have wz : W.card = 0 := by omega
      rw [e, wz] at bound
      exact bound.trans (by decide)
  · intro oneFive
    obtain ⟨Q, hQ⟩ := card_pos.mp (show 0 < K.card by omega)
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (large Q hQ)
    have eq : support T x = support T y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    obtain ⟨d, d4, td, dF⟩ := duplicate_support_five_count hTF hT closed ne eq
    have d3 : d ≤ 3 := by
      by_contra! big
      have dEq : d = 4 := by omega
      rw [dEq, oneFive] at dF
      contradiction
    omega

private theorem four_with_missing_point_forces_five {F T : Family} {U B : Finset Ground}
    {u : Ground} (uEq : U = univ.erase u) (uF : U ∈ F)
    (uB : u ∈ B) (b4 : B.card = 4) (bF : B ∈ F)
    (contained : T ⊆ U.powersetCard 3) (hTF : T ⊆ F) (many : 8 ≤ T.card)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    2 ≤ (F.filter (fun A => A.card = 5)).card := by
  let E := B.erase u
  have e3 : E.card = 3 := by rw [card_erase_of_mem uB, b4]
  have u5 : U.card = 5 := by rw [uEq]; simp
  have eU : E ⊆ U := by
    rw [uEq]
    exact fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩
  obtain ⟨x, hx⟩ := sdiff_nonempty_of_card_lt_card (show E.card < U.card by omega)
  obtain ⟨hxU, hxE⟩ := mem_sdiff.mp hx
  let candidates := (E.powersetCard 2).image (insert x)
  have inj : Set.InjOn (insert x : Finset Ground → Finset Ground) (E.powersetCard 2) := by
    intro C hC D hD eq
    have hc : x ∉ C := fun h => hxE ((mem_powersetCard.mp hC).1 h)
    have hd : x ∉ D := fun h => hxE ((mem_powersetCard.mp hD).1 h)
    simpa [erase_insert hc, erase_insert hd] using congrArg (fun A : Finset Ground => A.erase x) eq
  have c3 : candidates.card = 3 := by
    rw [card_image_of_injOn inj, card_powersetCard, e3]
    decide
  have sub : candidates ⊆ U.powersetCard 3 := by
    intro A hA
    obtain ⟨C, hC, rfl⟩ := mem_image.mp hA
    obtain ⟨ce, c2⟩ := mem_powersetCard.mp hC
    exact mem_powersetCard.mpr ⟨insert_subset hxU (ce.trans eU),
      by rw [card_insert_of_notMem (fun h => hxE (ce h)), c2]⟩
  have missed : (U.powersetCard 3 \ T).card ≤ 2 := by
    rw [card_sdiff_of_subset contained, card_powersetCard, u5]
    change 10 - T.card ≤ 2
    omega
  have few := (card_le_card (show candidates \ T ⊆ U.powersetCard 3 \ T from
    fun A ha => mem_sdiff.mpr ⟨sub (mem_sdiff.mp ha).1, (mem_sdiff.mp ha).2⟩)).trans missed
  have exactCount := card_sdiff_add_card_inter candidates T
  obtain ⟨A, ha⟩ := card_pos.mp (show 0 < (candidates ∩ T).card by omega)
  obtain ⟨haC, haT⟩ := mem_inter.mp ha
  obtain ⟨C, hc, rfl⟩ := mem_image.mp haC
  have hcB : C ⊆ B := (mem_powersetCard.mp hc).1.trans (erase_subset _ _)
  have hxB : x ∉ B := fun h => hxE (mem_erase.mpr ⟨
    fun eq => (mem_erase.mp (uEq ▸ hxU)).1 eq, h⟩)
  have union : B ∪ insert x C = insert x B := by rw [union_insert, union_eq_left.mpr hcB]
  have ibF := closed B bF (insert x C) (hTF haT)
  rw [union] at ibF
  have distinct : U ≠ insert x B := fun eq =>
    notMem_erase u univ (uEq ▸ (eq.symm ▸ mem_insert_of_mem uB))
  have hs : ({U, insert x B} : Family) ⊆ F.filter (fun A => A.card = 5) := by
    intro A hA
    simp only [mem_insert, mem_singleton] at hA
    rcases hA with rfl | rfl
    · exact mem_filter.mpr ⟨uF, u5⟩
    · exact mem_filter.mpr ⟨ibF, by rw [card_insert_of_notMem hxB, b4]⟩
  simpa [distinct] using card_le_card hs

private theorem ten_outside_condition (F : Family) (top : univ ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (0 ≤ ∑ A ∈ F, tenFourLower A.card) ∨
      ∃ u : Ground, ∀ B ∈ F, u ∈ B → 5 ≤ B.card := by
  let T := F.filter (fun A => A.card = 3)
  let q (j : ℕ) := (F.filter (fun A => A.card = j)).card
  let h := q 4
  let g := q 5
  let M := missingFives F
  have hTF : T ⊆ F := filter_subset _ _
  have hT (A) (ha : A ∈ T) : A.card = 3 := (mem_filter.mp ha).2
  have cap (k : ℕ) : q k ≤ Nat.choose 6 k := by
    have sub : F.filter (fun A => A.card = k) ⊆ (univ : Finset Ground).powersetCard k :=
      fun A ha => mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp ha).2⟩
    simpa only [card_powersetCard, card_univ, Fintype.card_fin] using card_le_card sub
  have t20 : T.card ≤ 20 := cap 3
  have h15 : h ≤ 15 := cap 4
  have mh : M.card + g = 6 := missingFives_card F
  have adj := adjacent_cardinal_count F 4 closed
  change 2 * h ≤ 6 + 4 * g at adj
  by_cases good : 24 * T.card + 2 * h ≤ 123 + 67 * g
  · left
    let I (k : ℕ) (A : Finset Ground) : ℤ := if A.card = k then 1 else 0
    let value (A : Finset Ground) : ℤ := -24 * I 3 A - 2 * I 4 A + 67 * I 5 A + 123 * I 6 A
    have values (A : Finset Ground) : value A ≤ tenFourLower A.card := by
      have n : A.card ≤ 6 := by simpa using card_le_univ A
      interval_cases a : A.card <;> norm_num [value, I, a, tenFourLower]
    have sumI (k : ℕ) : (∑ A ∈ F, I k A) = q k := by
      simp only [I, ← sum_filter]
      simp [q]
    have topCount : 1 ≤ q 6 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨top, by simp⟩⟩
    apply le_trans _ (sum_le_sum (fun A _ => values A))
    simp only [value, sum_add_distrib, sum_sub_distrib, ← mul_sum, sumI]
    change 0 ≤ -24 * (T.card : ℤ) - 2 * (h : ℤ) + 67 * (g : ℤ) + 123 * (q 6 : ℤ)
    omega
  have few : g ≤ 1 := by
    by_contra! mg
    rcases (by omega : g = 2 ∨ (3 ≤ g ∧ g ≤ 4) ∨ g = 5 ∨ g = 6) with e | e | e | e
    · have lim := ten_triples_when_four_missing hTF hT closed (by omega : M.card = 4)
      omega
    · obtain ⟨M₂, sub, m2⟩ := exists_subset_card_eq (show 2 ≤ M.card by omega)
      have lim := few_triples_when_missing hTF hT closed sub (by omega : M₂.card ≤ 3)
      rw [m2] at lim
      change T.card ≤ 12 at lim
      omega
    · have lim := few_triples_when_missing hTF hT closed
        (show M ⊆ missingFives F from Subset.rfl) (by omega : M.card ≤ 3)
      rw [show M.card = 1 by omega] at lim
      change T.card ≤ 14 at lim
      omega
    · omega
  let U := T.biUnion id
  have tU : T ⊆ U.powersetCard 3 := fun A ha =>
    mem_powersetCard.mpr ⟨fun x hx => mem_biUnion.mpr ⟨A, ha, hx⟩, hT A ha⟩
  have tCap := card_le_card tU
  rw [card_powersetCard] at tCap
  have u6 : U.card ≤ 6 := by simpa using card_le_univ U
  have u5 : U.card = 5 := by
    by_contra ne
    by_cases full : U.card = 6
    · have ueq : U = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [full])
      have covered (x) : ∃ A ∈ T, x ∈ A :=
        mem_biUnion.mp (show x ∈ U by rw [ueq]; exact mem_univ _)
      have ⟨zeroBound, oneBound⟩ := few_fives_full_support hTF hT covered closed
      by_cases zero : g = 0
      · have lim := zeroBound zero
        omega
      · have lim := oneBound (show g = 1 by omega)
        omega
    · have t4 := tCap.trans (Nat.choose_le_choose 3 (show U.card ≤ 4 by omega))
      change T.card ≤ 4 at t4
      omega
  have uF : U ∈ F := by
    apply mem_of_covered (card_pos.mp (by omega)) closed
    intro x hx
    obtain ⟨A, ha, ax⟩ := mem_biUnion.mp hx
    exact ⟨A, hTF ha, (mem_powersetCard.mp (tU ha)).1, ax⟩
  have g1 : g = 1 := by
    have pos : 1 ≤ g := card_pos.mpr ⟨U, mem_filter.mpr ⟨uF, u5⟩⟩
    omega
  have t8 : 8 ≤ T.card := by omega
  have one : ((univ : Finset Ground) \ U).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin, u5]
  obtain ⟨u, hu⟩ := card_eq_one.mp one
  have avoid : u ∉ U := (mem_sdiff.mp (by simp [hu] : u ∈ (univ : Finset Ground) \ U)).2
  have ueq : U = univ.erase u := eq_of_subset_of_card_le
    (subset_erase.mpr ⟨subset_univ U, avoid⟩) (by simp [u5])
  right
  have noFour (B) (bf : B ∈ F) (bu : u ∈ B) (b4 : B.card = 4) : False := by
    have more := four_with_missing_point_forces_five ueq uF bu b4 bf tU hTF t8 closed
    change 2 ≤ g at more
    omega
  refine ⟨u, fun B bf bu => ?_⟩
  by_contra! small
  have bp := card_pos.mpr (show B.Nonempty from ⟨u, bu⟩)
  rcases (by omega : B.card ≤ 2 ∨ B.card = 3 ∨ B.card = 4) with tiny | b3 | b4
  · have found : ∃ A ∈ T, B.erase u ⊆ A := by
      have er := card_erase_of_mem bu
      by_cases empty : (B.erase u).card = 0
      · obtain ⟨A, ha⟩ := card_pos.mp (show 0 < T.card by omega)
        exact ⟨A, ha, by rw [card_eq_zero.mp empty]; exact empty_subset _⟩
      · obtain ⟨x, hx⟩ := card_eq_one.mp (show (B.erase u).card = 1 by omega)
        have inside : x ∈ U := by
          have xm : x ∈ B.erase u := by simp [hx]
          rw [ueq]
          exact mem_erase.mpr ⟨(mem_erase.mp xm).1, mem_univ _⟩
        obtain ⟨A, ha, ax⟩ := mem_biUnion.mp inside
        exact ⟨A, ha, by rw [hx]; exact singleton_subset_iff.mpr ax⟩
    obtain ⟨A, ha, sub⟩ := found
    have nua : u ∉ A := fun x => avoid ((mem_powersetCard.mp (tU ha)).1 x)
    have join : B ∪ A = insert u A := by
      rw [← insert_erase bu, insert_union, union_eq_right.mpr sub]
    exact noFour _ (closed B bf A (hTF ha)) (mem_union.mpr (Or.inl bu))
      (by rw [join, card_insert_of_notMem nua, hT A ha])
  · exact avoid ((mem_powersetCard.mp (tU (mem_filter.mpr ⟨bf, b3⟩))).1 bu)
  · exact noFour B bf bu b4

end SixParts

private theorem four_fiber_omit_point (j : Fin 2) (G : Finset (Finset (Fin 4)))
    (whole : univ ∈ G) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) :
    0 ≤ ∑ A ∈ G, fiberContribution 4 5 3 (A.card + (j.val + 5)) A.card (j.val + 4) := by
  let q (j : ℕ) := (G.filter fun A => A.card = j).card
  have cap (j : ℕ) : q j ≤ Nat.choose 4 j := by
    have inc : G.filter (fun A => A.card = j) ⊆ (univ : Finset (Fin 4)).powersetCard j :=
      fun A hA => mem_powersetCard.mpr ⟨subset_univ A, (mem_filter.mp hA).2⟩
    have h := card_le_card inc
    simpa [card_powersetCard] using h
  have q0 : q 0 ≤ 1 := cap 0
  have q1 : q 1 ≤ 4 := cap 1
  have q2 : q 2 ≤ 6 := cap 2
  have q3 : q 3 ≤ 4 := cap 3
  have q4 : q 4 = 1 := by
    have pos : 1 ≤ q 4 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨whole, by simp⟩⟩
    have le : q 4 ≤ 1 := cap 4
    omega
  let S := (univ : Finset (Fin 4)).filter (fun x => ({x} : Finset (Fin 4)) ∈ G)
  have singles : q 1 = S.card := by
    have parts : G.filter (fun A => A.card = 1) = S.image (fun x => {x}) := by
      ext A
      constructor
      · intro hA
        obtain ⟨x, rfl⟩ := card_eq_one.mp (mem_filter.mp hA).2
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hA).1⟩, rfl⟩
      · rintro hA
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hA
        exact mem_filter.mpr ⟨(mem_filter.mp hx).2, by simp⟩
    unfold q
    rw [parts, card_image_of_injective _ (fun _ _ h => singleton_injective h)]
  have triples : Nat.choose (q 1) 3 ≤ q 3 := by
    have inc : S.powersetCard 3 ⊆ G.filter (fun A => A.card = 3) := by
      intro A hA
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hA
      have hn : A.Nonempty := card_pos.mp (by omega)
      exact mem_filter.mpr ⟨of_singletons_mem G closed A hn
        (fun x hx => (mem_filter.mp (hs hx)).2), hc⟩
    have h := card_le_card inc
    rw [card_powersetCard, ← singles] at h
    exact h
  have threeSingles : q 1 = 3 → 1 ≤ q 3 := by
    intro h
    rw [h] at triples
    exact triples
  have fourSingles : q 1 = 4 → 4 ≤ q 3 := by
    intro h
    rw [h] at triples
    exact triples
  have fivePairs : 5 ≤ q 2 → 4 ≤ q 3 := many_pairs_force_triples G closed
  let value (x : ℕ) := fiberContribution 4 5 3 (x + (j.val + 5)) x (j.val + 4)
  have sum_sizes : (∑ A ∈ G, value A.card) = ∑ j ∈ range 5, (q j : ℤ) * value j := by
    rw [← sum_fiberwise_of_maps_to' (t := range 5)
      (g := fun A : Finset (Fin 4) => A.card) (fun A _ => mem_range.mpr (by
        have h : A.card ≤ 4 := by simpa using card_le_univ A
        omega)) value]
    simp [q]
  change 0 ≤ ∑ A ∈ G, value A.card
  rw [sum_sizes]
  rcases j with ⟨j, hj⟩
  interval_cases j
  · norm_num [sum_range_succ, value, fiberContribution, q4]
    rcases (by omega : q 1 ≤ 2 ∨ q 1 = 3 ∨ q 1 = 4) with h | h | h
    · omega
    · have := threeSingles h; omega
    · have := fourSingles h; omega
  · norm_num [sum_range_succ, value, fiberContribution, q4]
    omega


private theorem ten_outside_transfer (F : Finset (Finset (Fin 10))) (W O : Finset (Fin 10))
    (hO : O.card = 6) (hTop : univ ∈ F) (outside : O = univ \ W)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    (0 ≤ ∑ B ∈ F.image (fun A => A \ W), tenFourLower B.card) ∨
      (∃ u ∈ O, ∀ B ∈ F.image (fun A => A \ W), u ∈ B → 5 ≤ B.card) := by
  let parts := F.image (fun A => A \ W)
  have partSubset (A) (ha : A ∈ parts) : A ⊆ O := by
    obtain ⟨B, _, e⟩ := mem_image.mp ha
    rw [← e, outside]
    exact fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have partClosed (A) (ha : A ∈ parts) (B) (hb : B ∈ parts) : A ∪ B ∈ parts := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨X ∪ Y, closed X hx Y hy, union_sdiff_distrib X Y W⟩
  let e := (O.equivFinOfCardEq hO).symm
  let f : Fin 6 ↪ Fin 10 := e.toEmbedding.trans (Function.Embedding.subtype _)
  let transfer (A : Finset (Fin 10)) : Finset (Fin 6) := univ.filter (fun i => f i ∈ A)
  have mapBack (A) (ha : A ⊆ O) : (transfer A).map f = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      let i := e.symm ⟨x, ha hx⟩
      have eq : f i = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, ha hx⟩)
      exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, eq.symm ▸ hx⟩, eq⟩
  let P := parts.image transfer
  have inj : Set.InjOn transfer (↑parts : Set (Finset (Fin 10))) := by
    intro A ha B hb eq
    rw [← mapBack A (partSubset A ha), ← mapBack B (partSubset B hb), eq]
  have top : univ ∈ P := by
    have he : O ∈ parts := mem_image.mpr ⟨univ, hTop, outside.symm⟩
    have tc : transfer O = univ := by
      ext x
      exact ⟨fun _ => mem_univ _, fun _ => mem_filter.mpr ⟨mem_univ _, (e x).property⟩⟩
    exact mem_image.mpr ⟨O, he, tc⟩
  have holds (A) (ha : A ∈ P) (B) (hb : B ∈ P) : A ∪ B ∈ P := by
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hb
    have eq : transfer (X ∪ Y) = transfer X ∪ transfer Y := by ext i; simp [transfer]
    exact mem_image.mpr ⟨X ∪ Y, partClosed X hx Y hy, eq⟩
  have cardEq (A) (ha : A ∈ parts) : (transfer A).card = A.card := by
    calc
      _ = ((transfer A).map f).card := (card_map f).symm
      _ = _ := congrArg card (mapBack A (partSubset A ha))
  rcases SixParts.ten_outside_condition P top holds with nonneg | ⟨u, large⟩
  · left
    change 0 ≤ ∑ A ∈ parts, tenFourLower A.card
    change 0 ≤ ∑ B ∈ parts.image transfer, tenFourLower B.card at nonneg
    rw [sum_image inj] at nonneg
    exact nonneg.trans_eq (sum_congr rfl (fun A ha => congrArg tenFourLower (cardEq A ha)))
  · right
    refine ⟨f u, (e u).property, ?_⟩
    intro B hB hu
    have ht : transfer B ∈ P := mem_image_of_mem _ hB
    have mu : u ∈ transfer B := mem_filter.mpr ⟨mem_univ _, hu⟩
    exact (large _ ht mu).trans_eq (cardEq B hB)

private theorem ten_universe_four_member (F : Finset (Finset (Fin 10)))
    (W : Finset (Fin 10)) (hW : W.card = 4) (hWF : W ∈ F)
    (cover : ∀ k : Fin 10, ∃ A ∈ F, k ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.card = 0 ∨ 4 ≤ A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin 10)) \ W
  have sizeO : O.card = 6 := by
    change ((univ : Finset (Fin 10)) \ W).card = 6
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  have subs (B) (hB : B ∈ F.image (fun A => A \ W)) : B ⊆ O := by
    obtain ⟨A, _, he⟩ := mem_image.mp hB
    rw [← he]
    exact fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  have nonemptyW : W.Nonempty := card_pos.mp (by omega)
  rcases ten_outside_transfer F W O sizeO (top_mem (by decide) cover closed) rfl closed with
    h | ⟨u, hu, permitted⟩
  · have total := weight_fibers (w := 3) (m := 6) F W O hW hWF sizeO.le dis closed
      (fun a => a = 0 ∨ 4 ≤ a) minimum (fun B => tenFourLower B.card) (by
        intro B hB G whole join m
        have sub := subs B hB
        have b6 := (card_le_card sub).trans sizeO.le
        rw [inter_eq_right.mpr sub]
        exact ten_four_fiber ⟨B.card, by omega⟩ G whole join m)
    exact witness_of_nonnegative_weighted (w := 3) F W O nonemptyW (by decide) (h.trans total)
  · let S := O.erase u
    have sizeS : S.card = 5 := by
      change (O.erase u).card = 5
      rw [card_erase_of_mem hu, sizeO]
    have disS := disjoint_of_subset_right (erase_subset u O) dis
    have total := weight_fibers (w := 3) (m := 5) F W S hW hWF sizeS.le disS closed
      (fun a => a = 0 ∨ 4 ≤ a) minimum (fun _ => 0) (by
        intro B hB G whole join m
        have sub := subs B hB
        have b6 := (card_le_card sub).trans sizeO.le
        by_cases ub : u ∈ B
        · have h5 := permitted B hB ub
          have eq : S ∩ B = B.erase u := by
            ext x
            simp only [S, mem_inter, mem_erase]
            aesop
          rw [eq, card_erase_of_mem ub]
          rcases (by omega : B.card = 5 ∨ B.card = 6) with b | b
          · rw [b]
            exact four_fiber_omit_point 0 G whole join
          · rw [b]
            exact four_fiber_omit_point 1 G whole join
        · have ss : B ⊆ S := fun x hx => mem_erase.mpr ⟨fun eq => ub (eq ▸ hx), sub hx⟩
          have b5 := (card_le_card ss).trans sizeS.le
          rw [inter_eq_right.mpr ss]
          exact four_fiber_nonnegative ⟨B.card, by omega⟩ G whole join m)
    apply witness_of_nonnegative_weighted (w := 3) F W S nonemptyW (by decide)
    simpa using total

private theorem five_fiber_nonnegative (b : Fin 6) (G : Finset (Finset (Fin 5)))
    (full : univ ∈ G) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (minimum : ∀ A ∈ G, A.card + b.val = 0 ∨ 5 ≤ A.card + b.val) :
    0 ≤ ∑ A ∈ G, fiberContribution 5 5 2 (A.card + b.val) A.card b.val := by
  let q (j : ℕ) := (G.filter fun A => A.card = j).card
  have cap (j : ℕ) : q j ≤ Nat.choose 5 j := by
    have sub : G.filter (fun A => A.card = j) ⊆ (univ : Finset (Fin 5)).powersetCard j :=
      fun A ha => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ha).2⟩
    simpa [card_powersetCard] using card_le_card sub
  have q0 : q 0 ≤ 1 := cap 0
  have q1 : q 1 ≤ 5 := cap 1
  have q2 : q 2 ≤ 10 := cap 2
  have q3 : q 3 ≤ 10 := cap 3
  have q5 : q 5 = 1 := by
    have pos : 1 ≤ q 5 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨full, by simp⟩⟩
    have le : q 5 ≤ 1 := cap 5
    omega
  have adjacent := adjacent_cardinal_count G 2 closed
  change 3 * q 2 ≤ 10 + 2 * q 3 at adjacent
  have allSingles (h : q 1 = 5) : 1 ≤ q 3 := by
    let R := (univ : Finset (Fin 5)).powersetCard 1
    have sub : G.filter (fun A => A.card = 1) ⊆ R := fun A ha =>
      mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ha).2⟩
    have equal : G.filter (fun A => A.card = 1) = R :=
      eq_of_subset_of_card_le sub (by change R.card ≤ q 1; rw [h]; simp [R, card_powersetCard])
    let B : Finset (Fin 5) := {0, 1, 2}
    have b3 : B.card = 3 := by decide
    have bG : B ∈ G := by
      apply of_singletons_mem G closed B (card_pos.mp (by omega))
      intro x _
      have present : ({x} : Finset (Fin 5)) ∈ R :=
        mem_powersetCard.mpr ⟨subset_univ _, card_singleton _⟩
      rw [← equal] at present
      exact (mem_filter.mp present).1
    exact card_pos.mpr ⟨B, mem_filter.mpr ⟨bG, b3⟩⟩
  have banned (j : ℕ) (h : j + b.val ≠ 0 ∧ j + b.val < 5) : q j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hf, hj⟩ := mem_filter.mp hA
    have ok := minimum A hf
    omega
  let value (j : ℕ) := fiberContribution 5 5 2 (j + b.val) j b.val
  have sums : (∑ A ∈ G, value A.card) = ∑ j ∈ range 6, (q j : ℤ) * value j := by
    rw [← sum_fiberwise_of_maps_to' (t := range 6)
      (g := fun A : Finset (Fin 5) => A.card) (fun A _ => mem_range.mpr (by
        have h : A.card ≤ 5 := by simpa using card_le_univ A
        omega)) value]
    simp [q]
  change 0 ≤ ∑ A ∈ G, value A.card
  rw [sums]
  rcases b with ⟨b, hb⟩
  interval_cases b
  · have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    have z4 := banned 4 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z1, z2, z3, z4, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, z3, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, q5]
    by_cases hi : q 1 = 5
    · have := allSingles hi
      omega
    · omega
  · norm_num [sum_range_succ, value, fiberContribution, q5]
    omega

private theorem five_member_through_ten {n : ℕ} (F : Finset (Finset (Fin n))) (nle : n ≤ 10)
    (W : Finset (Fin n)) (hW : W.card = 5) (hWF : W ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.card = 0 ∨ 5 ≤ A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin n)) \ W
  have bound : O.card ≤ 5 := by
    change ((univ : Finset (Fin n)) \ W).card ≤ 5
    rw [card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
    omega
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  have weights := weight_fibers (m := 5) (w := 2) F W O hW hWF bound dis closed
    (fun a => a = 0 ∨ 5 ≤ a) minimum (fun _ => 0) (by
    intro B hB G hfull hclosed hmin
    obtain ⟨A, _, eq⟩ := mem_image.mp hB
    have sub : B ⊆ O := by
      rw [← eq]
      exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
    rw [inter_eq_right.mpr sub]
    exact five_fiber_nonnegative ⟨B.card, by have := card_le_card sub; omega⟩ G hfull hclosed hmin)
  apply witness_of_nonnegative_weighted (w := 2) F W O (card_pos.mp (by omega)) (by decide)
  simpa using weights

/-- The singletons in a fiber force all nonempty subsets of their union. -/
private theorem singleton_shadow {r : ℕ} (G : Finset (Finset (Fin r)))
    (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) (j : ℕ) (jpos : 0 < j) :
    Nat.choose (G.filter (fun A => A.card = 1)).card j ≤
      (G.filter (fun A => A.card = j)).card := by
  let S : Finset (Fin r) := univ.filter (fun p => {p} ∈ G)
  have mapped : S.image (fun p => ({p} : Finset (Fin r))) = G.filter (fun A => A.card = 1) := by
    ext A
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hp).2, card_singleton p⟩
    · intro h
      obtain ⟨hp, one⟩ := mem_filter.mp h
      obtain ⟨p, rfl⟩ := card_eq_one.mp one
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ p, hp⟩, rfl⟩
  have cardS : S.card = (G.filter (fun A => A.card = 1)).card := by
    rw [← mapped, card_image_of_injective _ (show Function.Injective (fun p : Fin r =>
      ({p} : Finset (Fin r))) from singleton_injective)]
  have included : S.powersetCard j ⊆ G.filter (fun A => A.card = j) := by
    intro A ha
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ha
    refine mem_filter.mpr ⟨of_singletons_mem G closed A (card_pos.mp (size.symm ▸ jpos)) ?_, size⟩
    intro p hp
    exact (mem_filter.mp (sub hp)).2
  simpa [card_powersetCard, cardS] using card_le_card included

private theorem eleven_five_fiber (b : Fin 7) (G : Finset (Finset (Fin 5)))
    (full : univ ∈ G) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (minimum : ∀ A ∈ G, A.card + b.val = 0 ∨ 5 ≤ A.card + b.val) :
    (if b.val = 0 then (-2 : ℤ) else if b.val = 6 then 2 else 0) ≤
      ∑ A ∈ G, fiberContribution 5 6 2 (A.card + b.val) A.card b.val := by
  let q (j : ℕ) := (G.filter fun A => A.card = j).card
  have cap (j : ℕ) : q j ≤ Nat.choose 5 j := by
    have sub : G.filter (fun A => A.card = j) ⊆ (univ : Finset (Fin 5)).powersetCard j :=
      fun A ha => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ha).2⟩
    simpa [card_powersetCard] using card_le_card sub
  have q0 : q 0 ≤ 1 := cap 0
  have q1 : q 1 ≤ 5 := cap 1
  have q2 : q 2 ≤ 10 := cap 2
  have q3 : q 3 ≤ 10 := cap 3
  have q4 : q 4 ≤ 5 := cap 4
  have q5 : q 5 = 1 := by
    have pos : 1 ≤ q 5 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨full, by simp⟩⟩
    have le : q 5 ≤ 1 := cap 5
    omega
  have pairCount := adjacent_cardinal_count G 2 closed
  change 3 * q 2 ≤ 10 + 2 * q 3 at pairCount
  have tripleCount := adjacent_cardinal_count G 3 closed
  change 2 * q 3 ≤ 5 + 3 * q 4 at tripleCount
  have follows2 : Nat.choose (q 1) 2 ≤ q 2 := singleton_shadow G closed 2 (by decide)
  have follows3 : Nat.choose (q 1) 3 ≤ q 3 := singleton_shadow G closed 3 (by decide)
  have follows4 : Nat.choose (q 1) 4 ≤ q 4 := singleton_shadow G closed 4 (by decide)
  have banned (j : ℕ) (h : j + b.val ≠ 0 ∧ j + b.val < 5) : q j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hf, hj⟩ := mem_filter.mp hA
    have ok := minimum A hf
    omega
  let value (j : ℕ) := fiberContribution 5 6 2 (j + b.val) j b.val
  have sums : (∑ A ∈ G, value A.card) = ∑ j ∈ range 6, (q j : ℤ) * value j := by
    rw [← sum_fiberwise_of_maps_to' (t := range 6)
      (g := fun A : Finset (Fin 5) => A.card) (fun A _ => mem_range.mpr (by
        have h : A.card ≤ 5 := by simpa using card_le_univ A
        omega)) value]
    simp [q]
  change _ ≤ ∑ A ∈ G, value A.card
  rw [sums]
  rcases b with ⟨b, hb⟩
  interval_cases b
  · have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    have z4 := banned 4 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z1, z2, z3, z4, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, z3, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, q5]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, q5]
    generalize eq : q 3 = k at q3 pairCount tripleCount ⊢
    interval_cases k <;> omega
  · have z0 := banned 0 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, q5]
    generalize eq : q 1 = k at q1 follows2 follows3 follows4 ⊢
    interval_cases k <;> norm_num [Nat.choose] at follows2 follows3 follows4 <;> omega
  · norm_num [sum_range_succ, value, fiberContribution, q5]
    generalize eq : q 1 = k at q1 follows2 follows3 follows4 ⊢
    interval_cases k <;> norm_num [Nat.choose] at follows2 follows3 follows4 <;> omega
  · norm_num [sum_range_succ, value, fiberContribution, q5]
    omega

private theorem five_member_eleven (F : Finset (Finset (Fin 11)))
    (W : Finset (Fin 11)) (hW : W.card = 5) (hWF : W ∈ F)
    (cover : ∀ i : Fin 11, ∃ A ∈ F, i ∈ A)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.card = 0 ∨ 5 ≤ A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin 11)) \ W
  let P := F.image (fun A => A \ W)
  have o6 : O.card = 6 := by
    rw [show O = univ \ W from rfl, card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
  have dne : O ≠ ∅ := by intro eq; simp [eq] at o6
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  have sub (B) (hB : B ∈ P) : B ⊆ O := by
    obtain ⟨A, _, rfl⟩ := mem_image.mp hB
    exact fun p hp => mem_sdiff.mpr ⟨mem_univ p, (mem_sdiff.mp hp).2⟩
  have oP : O ∈ P := mem_image.mpr ⟨_, top_mem (by decide) cover closed, rfl⟩
  let lower (B : Finset (Fin 11)) : ℤ := if B.card = 0 then -2 else if B.card = 6 then 2 else 0
  have lowerTotal : 0 ≤ ∑ B ∈ P, lower B := by
    rw [← add_sum_erase P lower oP]
    have lo : lower O = 2 := by simp [lower, o6, dne]
    rw [lo]
    by_cases h : ∅ ∈ P.erase O
    · rw [← add_sum_erase (P.erase O) lower h]
      have nonneg : 0 ≤ ∑ B ∈ (P.erase O).erase ∅, lower B := by
        apply sum_nonneg
        intro B hB
        simp [lower, (mem_erase.mp hB).1]
        split_ifs <;> norm_num
      have le : lower ∅ = -2 := by simp [lower]
      omega
    · have nonneg : 0 ≤ ∑ B ∈ P.erase O, lower B := by
        apply sum_nonneg
        intro B hB
        have h0 : B ≠ ∅ := fun e => h (e ▸ hB)
        simp [lower, h0]
        split_ifs <;> norm_num
      omega
  have weights := weight_fibers (m := 6) (w := 2) F W O hW hWF o6.le dis closed
    (fun a => a = 0 ∨ 5 ≤ a) minimum lower (by
    intro B hB G hfull hclosed hmin
    rw [inter_eq_right.mpr (sub B hB)]
    have bc := (card_le_card (sub B hB)).trans o6.le
    exact eleven_five_fiber ⟨B.card, by omega⟩ G hfull hclosed hmin)
  apply witness_of_nonnegative_weighted (w := 2) F W O (card_pos.mp (by omega)) (by decide)
  exact lowerTotal.trans weights

private theorem twelve_six_fiber (b : Fin 7) (G : Finset (Finset (Fin 6)))
    (full : univ ∈ G) (closed : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (minimum : ∀ A ∈ G, A.card + b.val = 0 ∨ 6 ≤ A.card + b.val) :
    0 ≤ ∑ A ∈ G, fiberContribution 6 6 2 (A.card + b.val) A.card b.val := by
  let q (j : ℕ) := (G.filter fun A => A.card = j).card
  have cap (j : ℕ) : q j ≤ Nat.choose 6 j := by
    have sub : G.filter (fun A => A.card = j) ⊆ (univ : Finset (Fin 6)).powersetCard j :=
      fun A ha => mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp ha).2⟩
    simpa [card_powersetCard] using card_le_card sub
  have q0 : q 0 ≤ 1 := cap 0
  have q1 : q 1 ≤ 6 := cap 1
  have q2 : q 2 ≤ 15 := cap 2
  have q3 : q 3 ≤ 20 := cap 3
  have q4 : q 4 ≤ 15 := cap 4
  have q5 : q 5 ≤ 6 := cap 5
  have q6 : q 6 = 1 := by
    have pos : 1 ≤ q 6 := card_pos.mpr ⟨univ, mem_filter.mpr ⟨full, by simp⟩⟩
    have le : q 6 ≤ 1 := cap 6
    omega
  have count2 := adjacent_cardinal_count G 2 closed
  change 4 * q 2 ≤ 20 + 2 * q 3 at count2
  have count3 := adjacent_cardinal_count G 3 closed
  change 3 * q 3 ≤ 15 + 3 * q 4 at count3
  have count4 := adjacent_cardinal_count G 4 closed
  change 2 * q 4 ≤ 6 + 4 * q 5 at count4
  have follows2 : Nat.choose (q 1) 2 ≤ q 2 := singleton_shadow G closed 2 (by decide)
  have follows3 : Nat.choose (q 1) 3 ≤ q 3 := singleton_shadow G closed 3 (by decide)
  have follows4 : Nat.choose (q 1) 4 ≤ q 4 := singleton_shadow G closed 4 (by decide)
  have banned (j : ℕ) (h : j + b.val ≠ 0 ∧ j + b.val < 6) : q j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hf, hj⟩ := mem_filter.mp hA
    have ok := minimum A hf
    omega
  let value (j : ℕ) := fiberContribution 6 6 2 (j + b.val) j b.val
  have sumByRank : (∑ A ∈ G, value A.card) = ∑ j ∈ range 7, (q j : ℤ) * value j := by
    rw [← sum_fiberwise_of_maps_to' (t := range 7)
      (g := fun A : Finset (Fin 6) => A.card) (fun A _ => mem_range.mpr (by
        have h : A.card ≤ 6 := by simpa using card_le_univ A
        omega)) value]
    simp [q]
  change 0 ≤ ∑ A ∈ G, value A.card
  rw [sumByRank]
  rcases b with ⟨b, hb⟩
  interval_cases b
  · have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    have z4 := banned 4 (by norm_num)
    have z5 := banned 5 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z1, z2, z3, z4, z5, q6]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    have z4 := banned 4 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, z3, z4, q6]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    have z3 := banned 3 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, z3, q6]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    have z2 := banned 2 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, z2, q6]
    omega
  · have z0 := banned 0 (by norm_num)
    have z1 := banned 1 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, z1, q6]
    generalize eq : q 3 = k at q3 count2 count3 ⊢
    interval_cases k <;> omega
  · have z0 := banned 0 (by norm_num)
    norm_num [sum_range_succ, value, fiberContribution, z0, q6]
    generalize eq : q 1 = k at q1 follows2 follows3 follows4 ⊢
    interval_cases k <;> norm_num [Nat.choose] at follows2 follows3 follows4 <;> omega
  · norm_num [sum_range_succ, value, fiberContribution, q6]
    generalize eq : q 1 = k at q1 follows2 follows3 follows4 ⊢
    interval_cases k <;> norm_num [Nat.choose] at follows2 follows3 follows4 <;> omega

private theorem six_member_twelve (F : Finset (Finset (Fin 12)))
    (W : Finset (Fin 12)) (hW : W.card = 6) (hWF : W ∈ F)
    (closed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (minimum : ∀ A ∈ F, A.card = 0 ∨ 6 ≤ A.card) :
    ∃ k, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card := by
  let O := (univ : Finset (Fin 12)) \ W
  have o6 : O.card = 6 := by
    rw [show O = univ \ W from rfl, card_sdiff_of_subset (subset_univ W), card_univ, Fintype.card_fin, hW]
  have dis : Disjoint W O := disjoint_left.mpr (fun _ hw ho => (mem_sdiff.mp ho).2 hw)
  have weights := weight_fibers (m := 6) (w := 2) F W O hW hWF o6.le dis closed
    (fun a => a = 0 ∨ 6 ≤ a) minimum (fun _ => 0) (by
    intro B hB G hfull hclosed hmin
    obtain ⟨A, _, rfl⟩ := mem_image.mp hB
    have sub : A \ W ⊆ O := fun p hp => mem_sdiff.mpr ⟨mem_univ p, (mem_sdiff.mp hp).2⟩
    rw [inter_eq_right.mpr sub]
    have bc := (card_le_card sub).trans o6.le
    exact twelve_six_fiber ⟨(A \ W).card, by omega⟩ G hfull hclosed hmin)
  apply witness_of_nonnegative_weighted (w := 2) F W O (card_pos.mp (by omega)) (by decide)
  simpa using weights

/-- The family contains a four-element member. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 11 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    (∃ W ∈ F, W.card = 4) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

/-- The minimum nonempty member size is five. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 12 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    (∀ A ∈ F, A.Nonempty → 5 ≤ A.card) →
    (∃ W ∈ F, W.card = 5) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

/-- The minimum nonempty member size is at least six. -/
def H3 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))), 13 ≤ n →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (¬ (∃ B ∈ F, ∃ k ∈ B, ∀ A ∈ F, k ∉ A → Disjoint A B)) →
    (∀ A ∈ F, A.Nonempty → 4 ≤ A.card) →
    (∃ A ∈ F, A.Nonempty ∧ 2 * A.card ≤ n) →
    (∀ A ∈ F, A.Nonempty → 6 ≤ A.card) →
    ∃ k : Fin n, (∑ A ∈ F.filter (k ∉ ·), (A.card + 1)) ≤ ∑ A ∈ F.filter (k ∈ ·), A.card

theorem main : H1 → H2 → H3 → OMA.R_mo_490051_R1_H2_R1.H2 := by
  intro h1 h2 h3 n F hn cover closed noDisjoint minimum residual
  by_cases nine : n = 9
  · subst n
    obtain ⟨W, hWF, nonempty, hhalf⟩ := residual
    have hmin := minimum W hWF nonempty
    apply four_member_through_nine F (by decide) W (by omega) hWF closed
    intro A hA
    by_cases hne : A.Nonempty
    · exact Or.inr (minimum A hA hne)
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
  by_cases four : ∃ W ∈ F, W.card = 4
  · by_cases ten : n = 10
    · subst n
      obtain ⟨W, hWF, hW⟩ := four
      apply ten_universe_four_member F W hW hWF cover closed
      intro A hA
      by_cases hne : A.Nonempty
      · exact Or.inr (minimum A hA hne)
      · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
    exact h1 n F (by omega) cover closed noDisjoint minimum residual four
  have minFive (A) (hA : A ∈ F) (hne : A.Nonempty) : 5 ≤ A.card := by
    have hmin := minimum A hA hne
    have h4 : A.card ≠ 4 := fun h => four ⟨A, hA, h⟩
    omega
  by_cases ten : n = 10
  · subst n
    obtain ⟨W, hWF, nonempty, hhalf⟩ := residual
    have hmin := minFive W hWF nonempty
    apply five_member_through_ten F (by decide) W (by omega) hWF closed
    intro A hA
    by_cases hne : A.Nonempty
    · exact Or.inr (minFive A hA hne)
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
  by_cases eleven : n = 11
  · subst n
    obtain ⟨W, hWF, nonempty, hhalf⟩ := residual
    have hmin := minFive W hWF nonempty
    apply five_member_eleven F W (by omega) hWF cover closed
    intro A hA
    by_cases hne : A.Nonempty
    · exact Or.inr (minFive A hA hne)
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
  by_cases five : ∃ W ∈ F, W.card = 5
  · exact h2 n F (by omega) cover closed noDisjoint minimum residual minFive five
  have minSix (A) (hA : A ∈ F) (hne : A.Nonempty) : 6 ≤ A.card := by
    have lower := minFive A hA hne
    have miss : A.card ≠ 5 := fun e => five ⟨A, hA, e⟩
    omega
  by_cases twelve : n = 12
  · subst n
    obtain ⟨W, hWF, nonempty, hhalf⟩ := residual
    have hmin := minSix W hWF nonempty
    apply six_member_twelve F W (by omega) hWF closed
    intro A hA
    by_cases hne : A.Nonempty
    · exact Or.inr (minSix A hA hne)
    · exact Or.inl (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne))
  exact h3 n F (by omega) cover closed noDisjoint minimum residual minSix

end OMA.R_mo_490051_R1_H2_R1_H2_R1
