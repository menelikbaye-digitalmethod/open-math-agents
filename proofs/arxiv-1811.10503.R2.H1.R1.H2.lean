import OMAReductions.R_arxiv_1811_10503_R2_H1_R1

/-!
Proof of `arxiv-1811.10503.R2.H1.R1.H2`: the `n = 6` blocked case of Sun's Conjecture 4.1.

Every element of the blocked 6-element subset `A` shares its cyclic subgroup with at least one
other element of `A`, so `A` decomposes into cyclic classes of sizes `(2, 2, 2)`, `(3, 3)`,
`(4, 2)`, or `(6)`.
- `(2, 2, 2)` is discharged directly by `OMA.SunPowerPermutation.exists_distinct_powers_of_pairs 3`.
- `(3, 3)` places one triple in slots `{1, 2, 3}` (at most 1 collision per pair for all `d ≥ 11`,
  blocking at most `3 < 6` permutations) and the other in slots `{4, 5, 6}` (at most 1 collision
  per pair for `d > 20`, plus a 4-permutation kernel certificate for `d ∈ {11, 13, 17, 19}`).
- `(4, 2)` places the pair in complementary slots `{1, 6}` via `either_pair_orientation`, and the
  quad in slots `{2, 3, 4, 5}` (at most 1 collision per pair for `d > 21`; for `d ∈ {11, 13, 17, 19}`
  at most 2 per pair with no all-double `K_4`, blocking at most `11 * 2 = 22 < 24` permutations).
- `(6)` separates `d ∈ {11, 13, 17, 19, 23, 29, 31}` and `35 < d`. Whenever the total pair
  collision count is at most 29, at most `29 * 24 = 696 < 720` permutations are blocked. For small
  orders with total collisions `≥ 30`, normalizing a vertex of collision-degree `≥ 10` to `1`
  reduces to a pruned 12-permutation kernel certificate. For `35 < d`, each pair contributes at
  most `1 + 2·1_A + 1_B + 1_C` collisions (`A: y = x^2`, `B: y = x^3`, `C: y^2 = x^3`), and
  decomposing into the 7 canonical `A`-path shapes proves `2|A| + |B| + |C| ≤ 14`, so total
  collisions are at most `15 + 14 = 29`.
-/

-- Step arxiv-1811.10503.R2.H1.R1.H2: hypothesis H2 of reduction arxiv-1811.10503.R2.H1.R1
-- Credit: @yhay81

namespace OMA.SunSix

open Finset Subgroup OMA.SunPowerPermutation

private def fn3 (p0 p1 p2 : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2

private def perm3OfPair (f finv : Fin 3 → Fin 3)
    (h1 : ∀ i, finv (f i) = i) (h2 : ∀ i, f (finv i) = i) : Equiv.Perm (Fin 3) :=
  ⟨f, finv, h1, h2⟩

private def permList3 : List (Equiv.Perm (Fin 3)) :=
  [ perm3OfPair (fn3 0 1 2) (fn3 0 1 2) (by decide) (by decide),
    perm3OfPair (fn3 1 0 2) (fn3 1 0 2) (by decide) (by decide),
    perm3OfPair (fn3 0 2 1) (fn3 0 2 1) (by decide) (by decide),
    perm3OfPair (fn3 1 2 0) (fn3 2 0 1) (by decide) (by decide) ]

private def fn6 (p0 p1 p2 p3 p4 p5 : Fin 6) : Fin 6 → Fin 6
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3
  | ⟨4, _⟩ => p4
  | ⟨5, _⟩ => p5

private def perm6OfPair (f finv : Fin 6 → Fin 6)
    (h1 : ∀ i, finv (f i) = i) (h2 : ∀ i, f (finv i) = i) : Equiv.Perm (Fin 6) :=
  ⟨f, finv, h1, h2⟩

private def permList6 : List (Equiv.Perm (Fin 6)) :=
  [ perm6OfPair (fn6 3 5 4 0 2 1) (fn6 3 5 4 0 2 1) (by decide) (by decide),
    perm6OfPair (fn6 5 4 2 1 3 0) (fn6 5 3 2 4 1 0) (by decide) (by decide),
    perm6OfPair (fn6 5 4 1 2 0 3) (fn6 4 2 3 5 1 0) (by decide) (by decide),
    perm6OfPair (fn6 5 1 3 4 0 2) (fn6 4 1 5 2 3 0) (by decide) (by decide),
    perm6OfPair (fn6 3 0 1 4 2 5) (fn6 1 2 4 0 3 5) (by decide) (by decide),
    perm6OfPair (fn6 4 1 0 2 3 5) (fn6 2 1 3 4 0 5) (by decide) (by decide),
    perm6OfPair (fn6 4 2 0 3 1 5) (fn6 2 4 1 3 0 5) (by decide) (by decide),
    perm6OfPair (fn6 1 4 3 0 5 2) (fn6 3 0 5 2 1 4) (by decide) (by decide),
    perm6OfPair (fn6 4 3 1 5 0 2) (fn6 4 2 5 1 0 3) (by decide) (by decide),
    perm6OfPair (fn6 0 1 5 3 4 2) (fn6 0 1 5 3 4 2) (by decide) (by decide),
    perm6OfPair (fn6 5 3 4 2 1 0) (fn6 5 4 3 1 2 0) (by decide) (by decide),
    perm6OfPair (fn6 0 5 4 3 1 2) (fn6 0 4 5 3 2 1) (by decide) (by decide) ]

private theorem order_coprime_seven {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) (x : G) {u : ℕ} (hu : 0 < u) (hu7 : u ≤ 7) :
    (orderOf x).Coprime u := by
  by_contra hn
  obtain ⟨p, hp, hpd, hpu⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hx0 : orderOf x ≠ 0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
  apply hsmall (x ^ (orderOf x / p))
  rw [orderOf_pow_orderOf_div hx0 hpd]
  exact mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd hu hpu).trans hu7⟩

private theorem order_cases_six {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) {x : G} (hx : x ≠ 1) :
    orderOf x = 11 ∨ orderOf x = 13 ∨ orderOf x = 17 ∨ orderOf x = 19 ∨
      orderOf x = 23 ∨ orderOf x = 29 ∨ orderOf x = 31 ∨ 35 < orderOf x := by
  let d := orderOf x
  have hpos : 0 < d := (isOfFinOrder_of_finite x).orderOf_pos
  have hne : d ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
  have hgt : 7 < d := by
    by_contra! h
    exact hsmall x (mem_Icc.mpr ⟨by omega, h⟩)
  have h2 : d.Coprime 2 := order_coprime_seven hsmall x (by decide) (by decide)
  have h3 : d.Coprime 3 := order_coprime_seven hsmall x (by decide) (by decide)
  have h5 : d.Coprime 5 := order_coprime_seven hsmall x (by decide) (by decide)
  have h7 : d.Coprime 7 := order_coprime_seven hsmall x (by decide) (by decide)
  by_cases hl : 35 < d
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hl))))))
  have hfin : ∀ u : Fin 36, 7 < u.val → u.val.Coprime 2 → u.val.Coprime 3 →
      u.val.Coprime 5 → u.val.Coprime 7 →
      u.val = 11 ∨ u.val = 13 ∨ u.val = 17 ∨ u.val = 19 ∨ u.val = 23 ∨ u.val = 29 ∨ u.val = 31 := by
    decide +kernel
  rcases hfin ⟨d, by omega⟩ hgt h2 h3 h5 h7 with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

private theorem order_ge_eleven {G : Type*} [Group G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) {x : G} (hx : x ≠ 1) : 11 ≤ orderOf x := by
  rcases order_cases_six hsmall hx with h | h | h | h | h | h | h | h <;> omega

/- Part 1: Cyclic-class partition of 6 elements -/

private theorem partition_six {X : Type*} [DecidableEq X] (c : Fin 6 → X)
    (hcomp : ∀ i, ∃ j, i ≠ j ∧ c i = c j) :
    (∀ i, c i = c 0) ∨
    (∃ σ : Equiv.Perm (Fin 6),
      c (σ 0) = c (σ 1) ∧ c (σ 2) = c (σ 3) ∧ c (σ 3) = c (σ 4) ∧ c (σ 4) = c (σ 5) ∧
      c (σ 0) ≠ c (σ 2)) ∨
    (∃ σ : Equiv.Perm (Fin 6),
      c (σ 0) = c (σ 1) ∧ c (σ 1) = c (σ 2) ∧ c (σ 3) = c (σ 4) ∧ c (σ 4) = c (σ 5) ∧
      c (σ 0) ≠ c (σ 3)) ∨
    (∃ σ : Equiv.Perm (Fin 6),
      c (σ 0) = c (σ 1) ∧ c (σ 2) = c (σ 3) ∧ c (σ 4) = c (σ 5) ∧
      c (σ 0) ≠ c (σ 2) ∧ c (σ 0) ≠ c (σ 4) ∧ c (σ 2) ≠ c (σ 4)) := by
  have hconst_le3 : ∀ T : Finset (Fin 6), T.card ≤ 3 →
      (∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ c i = c j) → ∀ i ∈ T, ∀ j ∈ T, c i = c j := by
    intro T hT hTc i hi j hj
    by_contra hne
    obtain ⟨i', hi', hii', hcii'⟩ := hTc i hi
    obtain ⟨j', hj', hjj', hcjj'⟩ := hTc j hj
    have hij : i ≠ j := fun h => hne (h ▸ rfl)
    have hij' : i ≠ j' := fun h => hne (h ▸ hcjj'.symm)
    have hi'j : i' ≠ j := fun h => hne (hcii'.trans (h ▸ rfl))
    have hi'j' : i' ≠ j' := fun h => hne (hcii'.trans ((congrArg c h).trans hcjj'.symm))
    have h4 : ({i, i', j, j'} : Finset (Fin 6)).card = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair hjj']
      · simp [hi'j, hi'j']
      · simp [hii', hij, hij']
    have hsub : ({i, i', j, j'} : Finset (Fin 6)) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := card_le_card hsub
    omega
  have hge2_of_nonempty : ∀ (T : Finset (Fin 6)), T.Nonempty →
      (∀ i ∈ T, ∃ j ∈ T, i ≠ j ∧ c i = c j) → 2 ≤ T.card := by
    intro T ⟨i, hi⟩ hTc
    obtain ⟨j, hj, hij, _⟩ := hTc i hi
    have hsub : ({i, j} : Finset (Fin 6)) ⊆ T := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hi
      · rwa [mem_singleton.mp hx]
    have h2 : ({i, j} : Finset (Fin 6)).card = 2 := card_pair hij
    exact h2 ▸ card_le_card hsub
  have build2 : ∀ (k : ℕ) (hk : k ≤ 6) (A B : Finset (Fin 6)),
      Disjoint A B → A.card = k → B.card = 6 - k →
      ∃ σ : Equiv.Perm (Fin 6),
        (∀ i : Fin 6, i.val < k → σ i ∈ A) ∧ (∀ i : Fin 6, k ≤ i.val → σ i ∈ B) := by
    intro k hk A B hAB hA hB
    let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    let eB : Fin (6 - k) ≃ B := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
    let f : Fin 6 → Fin 6 := fun i =>
      if hi : i.val < k then (eA ⟨i.val, hi⟩).val else (eB ⟨i.val - k, by omega⟩).val
    have hf_inj : Function.Injective f := by
      intro i j hij
      dsimp [f] at hij
      split_ifs at hij with hi hj hj
      · have hval := congrArg Fin.val (eA.injective (Subtype.ext hij))
        dsimp at hval; exact Fin.ext hval
      · exact (Finset.disjoint_left.mp hAB (eA ⟨i.val, hi⟩).property
          (hij ▸ (eB ⟨j.val - k, by omega⟩).property)).elim
      · exact (Finset.disjoint_left.mp hAB (eA ⟨j.val, hj⟩).property
          (hij.symm ▸ (eB ⟨i.val - k, by omega⟩).property)).elim
      · have hval := congrArg Fin.val (eB.injective (Subtype.ext hij))
        dsimp at hval; exact Fin.ext (by omega)
    let σ : Equiv.Perm (Fin 6) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨σ, fun i hi => ?_, fun i hi => ?_⟩
    · change f i ∈ A; dsimp [f]; rw [dif_pos hi]; exact (eA ⟨i.val, hi⟩).property
    · change f i ∈ B; dsimp [f]; rw [dif_neg (by omega)]; exact (eB ⟨i.val - k, by omega⟩).property
  by_cases hall : ∀ i, c i = c 0
  · exact Or.inl hall
  let S₀ : Finset (Fin 6) := univ.filter fun i => c i = c 0
  let S₁ : Finset (Fin 6) := univ.filter fun i => c i ≠ c 0
  have hdisj01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi0 hi1; exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
  have hunion01 : S₀ ∪ S₁ = univ := by
    ext i; simp only [S₀, S₁, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em _
  have hsum01 : S₀.card + S₁.card = 6 := by
    rw [← card_union_of_disjoint hdisj01, hunion01, card_univ, Fintype.card_fin]
  have hS0_comp : ∀ i ∈ S₀, ∃ j ∈ S₀, i ≠ j ∧ c i = c j := fun i hi => by
    obtain ⟨j, hij, hcij⟩ := hcomp i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hcij.symm.trans (mem_filter.mp hi).2⟩, hij, hcij⟩
  have hS1_comp : ∀ i ∈ S₁, ∃ j ∈ S₁, i ≠ j ∧ c i = c j := fun i hi => by
    obtain ⟨j, hij, hcij⟩ := hcomp i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hcij ▸ (mem_filter.mp hi).2⟩, hij, hcij⟩
  have hS0_ge2 : 2 ≤ S₀.card := hge2_of_nonempty S₀ ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ hS0_comp
  have hS1_ne : S₁.Nonempty := by
    have : ∃ i, c i ≠ c 0 := by by_contra! h; exact hall h
    obtain ⟨i, hi⟩ := this
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hS1_ge2 : 2 ≤ S₁.card := hge2_of_nonempty S₁ hS1_ne hS1_comp
  have hS0_const : ∀ i ∈ S₀, ∀ j ∈ S₀, c i = c j := fun i hi j hj =>
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hS01_ne : ∀ i ∈ S₀, ∀ j ∈ S₁, c i ≠ c j := fun i hi j hj h =>
    (mem_filter.mp hj).2 (h.symm.trans (mem_filter.mp hi).2)
  rcases (show S₀.card = 4 ∨ S₀.card = 3 ∨ S₀.card = 2 by omega) with h4 | h3 | h2
  · have hS1_const := hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ, hA, hB⟩ := build2 2 (by omega) S₁ S₀ hdisj01.symm (by omega) (by omega)
    refine Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_⟩)
    · exact hS1_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS0_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
    · exact hS0_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS0_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact (hS01_ne _ (hB 2 (by decide)) _ (hA 0 (by decide))).symm
  · have hS1_const := hconst_le3 S₁ (by omega) hS1_comp
    obtain ⟨σ, hA, hB⟩ := build2 3 (by omega) S₀ S₁ hdisj01 h3 (by omega)
    refine Or.inr (Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_⟩))
    · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
    · exact hS0_const _ (hA 1 (by decide)) _ (hA 2 (by decide))
    · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
    · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
    · exact hS01_ne _ (hA 0 (by decide)) _ (hB 3 (by decide))
  · obtain ⟨u, hu⟩ := hS1_ne
    let T₀ : Finset (Fin 6) := S₁.filter fun i => c i = c u
    let T₁ : Finset (Fin 6) := S₁.filter fun i => c i ≠ c u
    have hdisjT : Disjoint T₀ T₁ := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1; exact (mem_filter.mp hi1).2 (mem_filter.mp hi0).2
    have hunionT : T₀ ∪ T₁ = S₁ := by
      ext i; simp only [T₀, T₁, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hc : c i = c u
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
    have hsumT : T₀.card + T₁.card = 4 := by
      rw [← card_union_of_disjoint hdisjT, hunionT]; omega
    have hT0_comp : ∀ i ∈ T₀, ∃ j ∈ T₀, i ≠ j ∧ c i = c j := fun i hi => by
      obtain ⟨j, hj1, hij, hcij⟩ := hS1_comp i (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨hj1, hcij.symm.trans (mem_filter.mp hi).2⟩, hij, hcij⟩
    have hT1_comp : ∀ i ∈ T₁, ∃ j ∈ T₁, i ≠ j ∧ c i = c j := fun i hi => by
      obtain ⟨j, hj1, hij, hcij⟩ := hS1_comp i (mem_filter.mp hi).1
      exact ⟨j, mem_filter.mpr ⟨hj1, hcij ▸ (mem_filter.mp hi).2⟩, hij, hcij⟩
    have hT0_ge2 : 2 ≤ T₀.card := hge2_of_nonempty T₀ ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩ hT0_comp
    by_cases hT1e : T₁ = ∅
    · have hS1_const : ∀ i ∈ S₁, ∀ j ∈ S₁, c i = c j := by
        intro i hi j hj
        have hT0eq : T₀ = S₁ := by rw [← hunionT, hT1e, union_empty]
        rw [← hT0eq] at hi hj
        exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      obtain ⟨σ, hA, hB⟩ := build2 2 (by omega) S₀ S₁ hdisj01 h2 (by omega)
      refine Or.inr (Or.inl ⟨σ, ?_, ?_, ?_, ?_, ?_⟩)
      · exact hS0_const _ (hA 0 (by decide)) _ (hA 1 (by decide))
      · exact hS1_const _ (hB 2 (by decide)) _ (hB 3 (by decide))
      · exact hS1_const _ (hB 3 (by decide)) _ (hB 4 (by decide))
      · exact hS1_const _ (hB 4 (by decide)) _ (hB 5 (by decide))
      · exact hS01_ne _ (hA 0 (by decide)) _ (hB 2 (by decide))
    · have hT1_ge2 : 2 ≤ T₁.card := hge2_of_nonempty T₁ (nonempty_iff_ne_empty.mpr hT1e) hT1_comp
      have hT0_c : T₀.card = 2 := by omega
      have hT1_c : T₁.card = 2 := by omega
      have hT0_const : ∀ i ∈ T₀, ∀ j ∈ T₀, c i = c j := fun i hi j hj =>
        (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hT1_const := hconst_le3 T₁ (by omega) hT1_comp
      let e0 : Fin 2 ≃ S₀ := (Fintype.equivFinOfCardEq (by simpa using h2)).symm
      let e1 : Fin 2 ≃ T₀ := (Fintype.equivFinOfCardEq (by simpa using hT0_c)).symm
      let e2 : Fin 2 ≃ T₁ := (Fintype.equivFinOfCardEq (by simpa using hT1_c)).symm
      let f : Fin 6 → Fin 6 := fun i =>
        if h0 : i.val < 2 then (e0 ⟨i.val, h0⟩).val
        else if h1 : i.val < 4 then (e1 ⟨i.val - 2, by omega⟩).val
        else (e2 ⟨i.val - 4, by omega⟩).val
      have hT0_sub : T₀ ⊆ S₁ := filter_subset _ _
      have hT1_sub : T₁ ⊆ S₁ := filter_subset _ _
      have hf_inj : Function.Injective f := by
        intro i j hij
        dsimp [f] at hij
        split_ifs at hij with hi0 hj0 hj1 hj0 hi1 hj1 hi1 hj1
        · have hv := congrArg Fin.val (e0.injective (Subtype.ext hij)); dsimp at hv; exact Fin.ext hv
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT0_sub (hij ▸ (e1 _).property))).elim
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT1_sub (hij ▸ (e2 _).property))).elim
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT0_sub (hij.symm ▸ (e1 _).property))).elim
        · have hv := congrArg Fin.val (e1.injective (Subtype.ext hij)); dsimp at hv; exact Fin.ext (by omega)
        · exact (Finset.disjoint_left.mp hdisjT (e1 _).property (hij ▸ (e2 _).property)).elim
        · exact (Finset.disjoint_left.mp hdisj01 (e0 _).property (hT1_sub (hij.symm ▸ (e2 _).property))).elim
        · exact (Finset.disjoint_left.mp hdisjT (e1 _).property (hij.symm ▸ (e2 _).property)).elim
        · have hv := congrArg Fin.val (e2.injective (Subtype.ext hij)); dsimp at hv; exact Fin.ext (by omega)
      let σ : Equiv.Perm (Fin 6) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      have h0m : σ 0 ∈ S₀ := by change f 0 ∈ S₀; simp [f]
      have h1m : σ 1 ∈ S₀ := by change f 1 ∈ S₀; simp [f]
      have h2m : σ 2 ∈ T₀ := by change f 2 ∈ T₀; simp [f]
      have h3m : σ 3 ∈ T₀ := by change f 3 ∈ T₀; simp [f]
      have h4m : σ 4 ∈ T₁ := by change f 4 ∈ T₁; simp [f]
      have h5m : σ 5 ∈ T₁ := by change f 5 ∈ T₁; simp [f]
      refine Or.inr (Or.inr (Or.inr ⟨σ, hS0_const _ h0m _ h1m, hT0_const _ h2m _ h3m,
        hT1_const _ h4m _ h5m, hS01_ne _ h0m _ (hT0_sub h2m), hS01_ne _ h0m _ (hT1_sub h4m),
        fun h => (mem_filter.mp h4m).2 (h.symm.trans (mem_filter.mp h2m).2)⟩))

/- Part 2: Split case (3, 3) — slots {1, 2, 3} and {4, 5, 6} -/

private theorem ratioSlots_123_unique :
    ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1) → p = q := by
  decide +kernel

private theorem ratioSlots_456_unique :
    ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 4) * (q.2.val + 4) = (q.1.val + 4) * (p.2.val + 4) → p = q := by
  decide +kernel

private theorem exists_perm_three_of_le_one {G : Type*} [Group G] [DecidableEq G] (shift : ℕ)
    (a : Fin 3 → G)
    (hle : ∀ p : Fin 3 × Fin 3, p.1 < p.2 →
      ((univ : Finset (Fin 3 × Fin 3)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)).card ≤ 1) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + shift)) := by
  classical
  let slots (p : Fin 3 × Fin 3) : Finset (Fin 3 × Fin 3) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + shift) = a p.2 ^ (q.2.val + shift)
  let incPairs : Finset (Fin 3 × Fin 3) := univ.filter fun p => p.1 < p.2
  let fixed3 (p q : Fin 3 × Fin 3) : Finset (Equiv.Perm (Fin 3)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  have hfix3 : ∀ p q : Fin 3 × Fin 3, p.1 ≠ p.2 → q.1 ≠ q.2 → (fixed3 p q).card = 1 := by
    decide +kernel
  let bad : Finset (Equiv.Perm (Fin 3)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed3 p)
  have hbad_le : bad.card ≤ 3 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed3 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed3 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => hfix3 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ _p ∈ incPairs, 1 := sum_le_sum fun p hp => hle p (mem_filter.mp hp).2
      _ = 3 := by simp [incPairs]; decide +kernel
  have hall : (univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 3), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 3))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 3) (huv : u < v) :
      a u ^ ((σ u).val + shift) ≠ a v ^ ((σ v).val + shift) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

private theorem exists_perm_three_slots123 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) (a : Fin 3 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hmem (i : Fin 3) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 3) ≠ 1 by decide) (hx.trans h.symm)
  have hord (i : Fin 3) : 11 ≤ orderOf (a i) := by
    have heq : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
      (orderOf_dvd_of_mem_zpowers (hmem i))
      (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
    rw [heq]; exact order_ge_eleven hsmall hbase
  apply exists_perm_three_of_le_one 1 a
  intro p _
  rw [Finset.card_le_one]
  intro q₁ hq₁ q₂ hq₂
  have hq₁' := (mem_filter.mp hq₁).2
  have hq₂' := (mem_filter.mp hq₂).2
  have hpow : a p.1 ^ ((q₁.1.val + 1) * (q₂.2.val + 1)) =
      a p.1 ^ ((q₂.1.val + 1) * (q₁.2.val + 1)) := by
    calc
      _ = (a p.1 ^ (q₁.1.val + 1)) ^ (q₂.2.val + 1) := pow_mul ..
      _ = (a p.2 ^ (q₁.2.val + 1)) ^ (q₂.2.val + 1) := congrArg (· ^ _) hq₁'.2
      _ = (a p.2 ^ (q₂.2.val + 1)) ^ (q₁.2.val + 1) := pow_right_comm ..
      _ = (a p.1 ^ (q₂.1.val + 1)) ^ (q₁.2.val + 1) := congrArg (· ^ _) hq₂'.2.symm
      _ = _ := (pow_mul ..).symm
  have hm := pow_eq_pow_iff_modEq.mp hpow
  have hL : 1 ≤ (q₁.1.val + 1) * (q₂.2.val + 1) ∧ (q₁.1.val + 1) * (q₂.2.val + 1) ≤ 9 := by
    have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
  have hR : 1 ≤ (q₂.1.val + 1) * (q₁.2.val + 1) ∧ (q₂.1.val + 1) * (q₁.2.val + 1) ≤ 9 := by
    have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
  have ho := hord p.1
  have hrat : (q₁.1.val + 1) * (q₂.2.val + 1) = (q₂.1.val + 1) * (q₁.2.val + 1) := by
    rcases lt_trichotomy ((q₁.1.val + 1) * (q₂.2.val + 1)) ((q₂.1.val + 1) * (q₁.2.val + 1)) with
      hlt | heq | hgt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
    · exact heq
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
  exact ratioSlots_123_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat

private theorem triple_slots456_certificate :
    ∀ d : Fin 20, (d.val = 11 ∨ d.val = 13 ∨ d.val = 17 ∨ d.val = 19) →
    ∀ x y : Fin d.val, 1 < x.val → x.val < y.val →
      let r : Fin 3 → ℕ := fun i => if i = 0 then 1 else if i = 1 then x.val else y.val
      ∃ σ ∈ permList3,
        ∀ i j : Fin 3, (r (σ i) * (i.val + 4)) % d.val = (r (σ j) * (j.val + 4)) % d.val → i = j := by
  decide +kernel

private theorem exists_perm_three_slots456 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) (a : Fin 3 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 3), Function.Injective (fun i : Fin 3 => a (σ i) ^ (i.val + 4)) := by
  classical
  have hmem (i : Fin 3) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 3) ≠ 1 by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 3) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  by_cases hbig : 20 < orderOf (a 0)
  · apply exists_perm_three_of_le_one 4 a
    intro p _
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    have hq₁' := (mem_filter.mp hq₁).2
    have hq₂' := (mem_filter.mp hq₂).2
    have hpow : a p.1 ^ ((q₁.1.val + 4) * (q₂.2.val + 4)) =
        a p.1 ^ ((q₂.1.val + 4) * (q₁.2.val + 4)) := by
      calc
        _ = (a p.1 ^ (q₁.1.val + 4)) ^ (q₂.2.val + 4) := pow_mul ..
        _ = (a p.2 ^ (q₁.2.val + 4)) ^ (q₂.2.val + 4) := congrArg (· ^ _) hq₁'.2
        _ = (a p.2 ^ (q₂.2.val + 4)) ^ (q₁.2.val + 4) := pow_right_comm ..
        _ = (a p.1 ^ (q₂.1.val + 4)) ^ (q₁.2.val + 4) := congrArg (· ^ _) hq₂'.2.symm
        _ = _ := (pow_mul ..).symm
    have hm := pow_eq_pow_iff_modEq.mp hpow
    have hL : 16 ≤ (q₁.1.val + 4) * (q₂.2.val + 4) ∧ (q₁.1.val + 4) * (q₂.2.val + 4) ≤ 36 := by
      have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
    have hR : 16 ≤ (q₂.1.val + 4) * (q₁.2.val + 4) ∧ (q₂.1.val + 4) * (q₁.2.val + 4) ≤ 36 := by
      have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
    have ho : 20 < orderOf (a p.1) := (hord_eq p.1).symm ▸ hbig
    have hrat : (q₁.1.val + 4) * (q₂.2.val + 4) = (q₂.1.val + 4) * (q₁.2.val + 4) := by
      rcases lt_trichotomy ((q₁.1.val + 4) * (q₂.2.val + 4)) ((q₂.1.val + 4) * (q₁.2.val + 4)) with
        hlt | heq | hgt
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
      · exact heq
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
    exact ratioSlots_456_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
  · set d := orderOf (a 0)
    have hde : d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 := by
      rcases order_cases_six hsmall hbase with h | h | h | h | h | h | h | h <;> omega
    have hd1 : 1 < d := by omega
    let e : Fin d ≃ zpowers (a 0) :=
      (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
    let r : Fin 3 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
    have hrep (i : Fin 3) : a 0 ^ (r i).val = a i :=
      congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
    have hbase_r : (r 0).val = 1 := by
      have : r 0 = ⟨1, hd1⟩ := by
        apply e.injective; apply Subtype.ext
        change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ); rw [hrep, pow_one]
      exact congrArg Fin.val this
    have hr_inj : Function.Injective (fun i : Fin 3 => (r i).val) := fun i j h => by
      dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
    have hr_pos (i : Fin 3) : 0 < (r i).val := by
      by_contra h0
      have hv : (r i).val = 0 := by omega
      have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
      have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
      rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
      exact hbase h0m
    have hne12 : (r 1).val ≠ (r 2).val := hr_inj.ne (by decide)
    have hgt1 (i : Fin 3) (hi : i ≠ 0) : 1 < (r i).val := by
      have hne : (r i).val ≠ 1 := by rw [← hbase_r]; exact hr_inj.ne hi
      have := hr_pos i; omega
    let τ : Equiv.Perm (Fin 3) := if (r 1).val < (r 2).val then Equiv.refl _ else Equiv.swap 1 2
    have hτ0 : τ 0 = 0 := by dsimp [τ]; split_ifs <;> decide
    have hτ_lt : (r (τ 1)).val < (r (τ 2)).val := by
      dsimp [τ]; split_ifs with h
      · exact h
      · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
    have hτ_gt1 : 1 < (r (τ 1)).val := hgt1 (τ 1) (by
      intro h; exact (by decide : (1 : Fin 3) ≠ 0) (τ.injective (h.trans hτ0.symm)))
    obtain ⟨σ, _, hσ⟩ := triple_slots456_certificate ⟨d, by omega⟩ hde (r (τ 1)) (r (τ 2))
      hτ_gt1 hτ_lt
    refine ⟨σ.trans τ, ?_⟩
    intro i j h
    apply hσ i j
    have hin (k : Fin 3) :
        (if k = 0 then 1 else if k = 1 then (r (τ 1)).val else (r (τ 2)).val) = (r (τ k)).val := by
      fin_cases k
      · simp [hτ0, hbase_r]
      · simp
      · simp
    change (if σ i = 0 then 1 else if σ i = 1 then (r (τ 1)).val else (r (τ 2)).val) *
        (i.val + 4) % d =
      (if σ j = 0 then 1 else if σ j = 1 then (r (τ 1)).val else (r (τ 2)).val) *
        (j.val + 4) % d
    rw [hin (σ i), hin (σ j)]
    change a (τ (σ i)) ^ (i.val + 4) = a (τ (σ j)) ^ (j.val + 4) at h
    rw [← hrep (τ (σ i)), ← hrep (τ (σ j)), ← pow_mul, ← pow_mul] at h
    exact pow_eq_pow_iff_modEq.mp h

/- Part 3: Split case (4, 2) — pair in {1, 6}, quad in {2, 3, 4, 5} -/

private theorem ratioSlots_2345_unique :
    ∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 →
      (p.1.val + 2) * (q.2.val + 2) = (q.1.val + 2) * (p.2.val + 2) → p = q := by
  decide +kernel

private theorem slots2345_small_max_le_two :
    ∀ d : Fin 20, (d.val = 11 ∨ d.val = 13 ∨ d.val = 17 ∨ d.val = 19) →
    ∀ a b : Fin d.val, 0 < a.val → 0 < b.val → a.val ≠ b.val →
      ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ (a.val * (q.1.val + 2)) % d.val = (b.val * (q.2.val + 2)) % d.val).card ≤ 2 := by
  decide +kernel

private def pair2345Double (d a b : ℕ) : Bool :=
  2 ≤ ((List.range 4).flatMap fun i => (List.range 4).filter fun j =>
    i ≠ j ∧ (a * (i + 2)) % d = (b * (j + 2)) % d).length

private theorem slots2345_no_K4 :
    ∀ d : Fin 20, (d.val = 11 ∨ d.val = 13 ∨ d.val = 17 ∨ d.val = 19) →
    ∀ x y z : Fin d.val, 1 < x.val → x.val < y.val → y.val < z.val →
      ¬ (pair2345Double d.val 1 x.val ∧ pair2345Double d.val 1 y.val ∧
         pair2345Double d.val 1 z.val ∧ pair2345Double d.val x.val y.val ∧
         pair2345Double d.val x.val z.val ∧ pair2345Double d.val y.val z.val) := by
  decide +kernel

private theorem range_filter_length_eq_fin_card (n : ℕ) (P : Fin n → Bool) :
    ((List.range n).filter fun i => if h : i < n then P ⟨i, h⟩ else false).length =
      ((univ : Finset (Fin n)).filter fun i => P i = true).card := by
  have hval : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2; simp
  have hmap : (List.range n).filter (fun i => if h : i < n then P ⟨i, h⟩ else false) =
      ((List.finRange n).filter P).map Fin.val := by
    rw [← hval, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [x.isLt]
  rw [hmap, List.length_map]
  have hnd : ((List.finRange n).filter P).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

private theorem pair2345Double_iff (d a b : ℕ) :
    pair2345Double d a b = true ↔
      2 ≤ ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 2)) % d = (b * (q.2.val + 2)) % d).card := by
  have hrow (i : Fin 4) :
      ((List.range 4).filter fun j =>
        decide (i.val ≠ j ∧ (a * (i.val + 2)) % d = (b * (j + 2)) % d)).length =
      ((univ : Finset (Fin 4)).filter fun j =>
        i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d).card := by
    have h := range_filter_length_eq_fin_card 4
      (fun j => decide (i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d))
    have hcongr :
        ((List.range 4).filter fun j =>
          decide (i.val ≠ j ∧ (a * (i.val + 2)) % d = (b * (j + 2)) % d)) =
        ((List.range 4).filter fun j =>
          if hj : j < 4 then decide (i ≠ ⟨j, hj⟩ ∧ (a * (i.val + 2)) % d = (b * (j + 2)) % d)
          else false) := by
      apply List.filter_congr
      intro j hj
      have hj4 : j < 4 := List.mem_range.mp hj
      simp [hj4, Fin.ext_iff]
    rw [hcongr, h]
    simp
  have hcard :
      ((List.range 4).flatMap fun i => (List.range 4).filter fun j =>
        decide (i ≠ j ∧ (a * (i + 2)) % d = (b * (j + 2)) % d)).length =
      ((univ : Finset (Fin 4 × Fin 4)).filter fun q =>
        q.1 ≠ q.2 ∧ (a * (q.1.val + 2)) % d = (b * (q.2.val + 2)) % d).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
          (if i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d then 1 else 0) =
        ∑ i : Fin 4, ((univ : Finset (Fin 4)).filter fun j =>
          i ≠ j ∧ (a * (i.val + 2)) % d = (b * (j.val + 2)) % d).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.card_filter]
    rw [hsum, Fin.sum_univ_four, ← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3]
    simp [List.range_succ, List.range_zero]; omega
  unfold pair2345Double
  rw [decide_eq_true_eq, hcard]

private theorem exists_perm_four_slots2345 {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) (a : Fin 4 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 4), Function.Injective (fun i : Fin 4 => a (σ i) ^ (i.val + 2)) := by
  classical
  have hmem (i : Fin 4) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 4) ≠ 1 by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 4) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  let slots (p : Fin 4 × Fin 4) : Finset (Fin 4 × Fin 4) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 2) = a p.2 ^ (q.2.val + 2)
  let incPairs : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2
  have hsum_le_11 : ∑ p ∈ incPairs, (slots p).card ≤ 11 := by
    by_cases hbig : 21 < orderOf (a 0)
    · have hle1 (p : Fin 4 × Fin 4) : (slots p).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro q₁ hq₁ q₂ hq₂
        have hq₁' := (mem_filter.mp hq₁).2
        have hq₂' := (mem_filter.mp hq₂).2
        have hpow : a p.1 ^ ((q₁.1.val + 2) * (q₂.2.val + 2)) =
            a p.1 ^ ((q₂.1.val + 2) * (q₁.2.val + 2)) := by
          calc
            _ = (a p.1 ^ (q₁.1.val + 2)) ^ (q₂.2.val + 2) := pow_mul ..
            _ = (a p.2 ^ (q₁.2.val + 2)) ^ (q₂.2.val + 2) := congrArg (· ^ _) hq₁'.2
            _ = (a p.2 ^ (q₂.2.val + 2)) ^ (q₁.2.val + 2) := pow_right_comm ..
            _ = (a p.1 ^ (q₂.1.val + 2)) ^ (q₁.2.val + 2) := congrArg (· ^ _) hq₂'.2.symm
            _ = _ := (pow_mul ..).symm
        have hm := pow_eq_pow_iff_modEq.mp hpow
        have hL : 4 ≤ (q₁.1.val + 2) * (q₂.2.val + 2) ∧ (q₁.1.val + 2) * (q₂.2.val + 2) ≤ 25 := by
          have := q₁.1.isLt; have := q₂.2.isLt; constructor <;> nlinarith
        have hR : 4 ≤ (q₂.1.val + 2) * (q₁.2.val + 2) ∧ (q₂.1.val + 2) * (q₁.2.val + 2) ≤ 25 := by
          have := q₂.1.isLt; have := q₁.2.isLt; constructor <;> nlinarith
        have ho : 21 < orderOf (a p.1) := (hord_eq p.1).symm ▸ hbig
        have hrat : (q₁.1.val + 2) * (q₂.2.val + 2) = (q₂.1.val + 2) * (q₁.2.val + 2) := by
          rcases lt_trichotomy ((q₁.1.val + 2) * (q₂.2.val + 2))
              ((q₂.1.val + 2) * (q₁.2.val + 2)) with hlt | heq | hgt
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
          · exact heq
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega
        exact ratioSlots_2345_unique q₁ q₂ hq₁'.1 hq₂'.1 hrat
      calc
        ∑ p ∈ incPairs, (slots p).card ≤ ∑ _p ∈ incPairs, 1 := sum_le_sum fun p _ => hle1 p
        _ = 6 := by simp [incPairs]; decide +kernel
        _ ≤ 11 := by decide
    · set d := orderOf (a 0)
      have hde : d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 := by
        rcases order_cases_six hsmall hbase with h | h | h | h | h | h | h | h <;> omega
      have hd1 : 1 < d := by omega
      let e : Fin d ≃ zpowers (a 0) :=
        (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (a 0)))
      let r : Fin 4 → Fin d := fun i => e.symm ⟨a i, hmem i⟩
      have hrep (i : Fin 4) : a 0 ^ (r i).val = a i :=
        congrArg Subtype.val (e.apply_symm_apply ⟨a i, hmem i⟩)
      have hbase_r : (r 0).val = 1 := by
        have : r 0 = ⟨1, hd1⟩ := by
          apply e.injective; apply Subtype.ext
          change a 0 ^ (r 0).val = a 0 ^ (1 : ℕ); rw [hrep, pow_one]
        exact congrArg Fin.val this
      have hr_inj : Function.Injective (fun i : Fin 4 => (r i).val) := fun i j h => by
        dsimp only at h; apply ha; rw [← hrep i, ← hrep j, h]
      have hr_pos (i : Fin 4) : 0 < (r i).val := by
        by_contra h0
        have hv : (r i).val = 0 := by omega
        have ha1 : a i = 1 := by rw [← hrep i, hv, pow_zero]
        have h0m : a 0 ∈ zpowers (a i) := (hclass i).symm ▸ mem_zpowers (a 0)
        rw [ha1, zpowers_one_eq_bot, mem_bot] at h0m
        exact hbase h0m
      have hslot_eq (i j : Fin 4) :
          slots (i, j) = univ.filter fun q : Fin 4 × Fin 4 =>
            q.1 ≠ q.2 ∧ ((r i).val * (q.1.val + 2)) % d = ((r j).val * (q.2.val + 2)) % d := by
        ext q
        simp only [slots, mem_filter, mem_univ, true_and]
        constructor <;> rintro ⟨hne, heq⟩ <;> refine ⟨hne, ?_⟩
        · rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul] at heq
          exact pow_eq_pow_iff_modEq.mp heq
        · rw [← hrep i, ← hrep j, ← pow_mul, ← pow_mul]
          exact pow_eq_pow_iff_modEq.mpr heq
      have hle2 (p : Fin 4 × Fin 4) (hp : p.1 < p.2) : (slots p).card ≤ 2 := by
        rw [hslot_eq p.1 p.2]
        exact slots2345_small_max_le_two ⟨d, by omega⟩ hde (r p.1) (r p.2)
          (hr_pos p.1) (hr_pos p.2) (hr_inj.ne hp.ne)
      have hex_le1 : ∃ p ∈ incPairs, (slots p).card ≤ 1 := by
        by_contra! hall2
        have hsymm (i j : Fin 4) (hij : i ≠ j) : 2 ≤ (slots (i, j)).card := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · exact hall2 (i, j) (mem_filter.mpr ⟨mem_univ _, hlt⟩)
          · have h2 := hall2 (j, i) (mem_filter.mpr ⟨mem_univ _, hgt⟩)
            have hcard : (slots (i, j)).card = (slots (j, i)).card := by
              refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
              · intro q hq
                have hq' := (mem_filter.mp hq).2
                exact mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩
              · intro q₁ _ q₂ _ h
                exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
              · intro q hq
                have hq' := (mem_filter.mp hq).2
                exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩, rfl⟩
            omega
        -- Sort {r 1, r 2, r 3} into x < y < z
        let t1 : Equiv.Perm (Fin 4) := if (r 1).val < (r 2).val then 1 else Equiv.swap 1 2
        let r1 : Fin 4 → Fin d := r ∘ t1
        let t2 : Equiv.Perm (Fin 4) := if (r1 2).val < (r1 3).val then 1 else Equiv.swap 2 3
        let r2 : Fin 4 → Fin d := r1 ∘ t2
        let t3 : Equiv.Perm (Fin 4) := if (r2 1).val < (r2 2).val then 1 else Equiv.swap 1 2
        let τ : Equiv.Perm (Fin 4) := t3.trans (t2.trans t1)
        have hτ0 : τ 0 = 0 := by
          have ht1 : t1 0 = 0 := by dsimp [t1]; split_ifs <;> decide
          have ht2 : t2 0 = 0 := by dsimp [t2]; split_ifs <;> decide
          have ht3 : t3 0 = 0 := by dsimp [t3]; split_ifs <;> decide
          simp [τ, ht3, ht2, ht1]
        have hr1_lt : (r1 1).val < (r1 2).val := by
          have hne : (r 1).val ≠ (r 2).val := hr_inj.ne (by decide)
          dsimp [r1, t1]; split_ifs with h
          · exact h
          · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
        have hr2_13 : (r2 1).val < (r2 3).val := by
          have hne : (r1 2).val ≠ (r1 3).val := (hr_inj.comp t1.injective).ne (by decide)
          dsimp [r2, t2]; split_ifs with h
          · simp only [Equiv.Perm.one_apply]; omega
          · have h1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
            rw [h1, Equiv.swap_apply_right]; exact hr1_lt
        have hr2_23 : (r2 2).val < (r2 3).val := by
          have hne : (r1 2).val ≠ (r1 3).val := (hr_inj.comp t1.injective).ne (by decide)
          dsimp [r2, t2]; split_ifs with h
          · exact h
          · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
        have hτ12 : (r (τ 1)).val < (r (τ 2)).val := by
          have hne : (r2 1).val ≠ (r2 2).val :=
            ((hr_inj.comp t1.injective).comp t2.injective).ne (by decide)
          change (r2 (t3 1)).val < (r2 (t3 2)).val
          dsimp [t3]; split_ifs with h
          · exact h
          · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]; omega
        have hτ23 : (r (τ 2)).val < (r (τ 3)).val := by
          have h3 : t3 3 = 3 := by dsimp [t3]; split_ifs <;> decide
          change (r2 (t3 2)).val < (r2 (t3 3)).val
          rw [h3]
          dsimp [t3]; split_ifs with h
          · exact hr2_23
          · rw [Equiv.swap_apply_right]; exact hr2_13
        have hτ1_gt1 : 1 < (r (τ 1)).val := by
          have hne : (r (τ 1)).val ≠ 1 := by
            rw [← hbase_r]; exact hr_inj.ne (fun h => (by decide : (1 : Fin 4) ≠ 0) (τ.injective (h.trans hτ0.symm)))
          have := hr_pos (τ 1); omega
        have hdbl (i j : Fin 4) (hij : i ≠ j) :
            pair2345Double d (r (τ i)).val (r (τ j)).val = true := by
          rw [pair2345Double_iff]
          have := hsymm (τ i) (τ j) (τ.injective.ne hij)
          rwa [hslot_eq] at this
        have hno := slots2345_no_K4 ⟨d, by omega⟩ hde (r (τ 1)) (r (τ 2)) (r (τ 3))
          hτ1_gt1 hτ12 hτ23
        apply hno
        have h0val : (r (τ 0)).val = 1 := by rw [hτ0, hbase_r]
        refine ⟨?_, ?_, ?_, hdbl 1 2 (by decide), hdbl 1 3 (by decide), hdbl 2 3 (by decide)⟩
        · simpa [h0val] using hdbl 0 1 (by decide)
        · simpa [h0val] using hdbl 0 2 (by decide)
        · simpa [h0val] using hdbl 0 3 (by decide)
      obtain ⟨p₀, hp₀, hlow⟩ := hex_le1
      have hrest : ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ (incPairs.erase p₀).card * 2 := by
        simpa using (sum_le_sum (fun p hp => hle2 p (mem_filter.mp (mem_of_mem_erase hp)).2) :
          ∑ p ∈ incPairs.erase p₀, (slots p).card ≤ ∑ _p ∈ incPairs.erase p₀, 2)
      have hc : (incPairs.erase p₀).card = 5 := by
        rw [card_erase_of_mem hp₀, show incPairs.card = 6 by decide +kernel]
      rw [hc] at hrest
      rw [← sum_erase_add _ _ hp₀]
      omega
  let fixed4 (p q : Fin 4 × Fin 4) : Finset (Equiv.Perm (Fin 4)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  have hfix4 : ∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 → (fixed4 p q).card = 2 := by
    decide +kernel
  let bad : Finset (Equiv.Perm (Fin 4)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed4 p)
  have hbad_le : bad.card ≤ 22 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed4 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed4 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, 2 * (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => hfix4 p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_comm]
      _ = 2 * ∑ p ∈ incPairs, (slots p).card := by rw [← mul_sum]
      _ ≤ 22 := by omega
  have hall : (univ : Finset (Equiv.Perm (Fin 4))).card = 24 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 4), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 4))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 4) (huv : u < v) : a u ^ ((σ u).val + 2) ≠ a v ^ ((σ v).val + 2) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

/- Part 4: Single-class pigeonhole lemma for n = 6 (`sum <= 29 -> exists perm`) -/

private theorem fixedSlots6_card (p q : Fin 6 × Fin 6) (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ((univ : Finset (Equiv.Perm (Fin 6))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2).card = 24 := by
  classical
  have mk_pair : ∀ (x y : Fin 6), x ≠ y → ∃ α : Equiv.Perm (Fin 6), α 0 = x ∧ α 1 = y := by
    intro x y hxy
    let α₁ : Equiv.Perm (Fin 6) := Equiv.swap 0 x
    have hα₁0 : α₁ 0 = x := Equiv.swap_apply_left 0 x
    have hne0 : α₁.symm y ≠ 0 := by
      intro h; apply hxy; rw [← hα₁0, ← h, Equiv.apply_symm_apply]
    let α : Equiv.Perm (Fin 6) := (Equiv.swap 1 (α₁.symm y)).trans α₁
    refine ⟨α, ?_, ?_⟩
    · change α₁ (Equiv.swap 1 (α₁.symm y) 0) = x
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) hne0.symm, hα₁0]
    · change α₁ (Equiv.swap 1 (α₁.symm y) 1) = y
      rw [Equiv.swap_apply_left, Equiv.apply_symm_apply]
  obtain ⟨α, hα0, hα1⟩ := mk_pair p.1 p.2 hp
  obtain ⟨β, hβ0, hβ1⟩ := mk_pair q.1 q.2 hq
  have hbij1 :
      ((univ : Finset (Equiv.Perm (Fin 6))).filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2).card =
      ((univ : Finset (Equiv.Perm (Fin 6))).filter fun σ => σ 0 = 0 ∧ σ 1 = 1).card := by
    refine Finset.card_bij (fun σ _ => α.trans (σ.trans β.symm)) ?_ ?_ ?_
    · intro σ hσ
      have ⟨h1, h2⟩ := (mem_filter.mp hσ).2
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · simp [hα0, h1, ← hβ0]
      · simp [hα1, h2, ← hβ1]
    · intro σ₁ _ σ₂ _ h
      have h' : σ₁ = α.symm.trans ((α.trans (σ₁.trans β.symm)).trans β) := by ext x; simp
      have h'' : σ₂ = α.symm.trans ((α.trans (σ₂.trans β.symm)).trans β) := by ext x; simp
      rw [h', h'', h]
    · intro τ hτ
      have ⟨h1, h2⟩ := (mem_filter.mp hτ).2
      refine ⟨α.symm.trans (τ.trans β), mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [← hα0, h1, hβ0]
      · simp [← hα1, h2, hβ1]
      · ext x; simp
  rw [hbij1]
  let liftFn (τ : Equiv.Perm (Fin 4)) (i : Fin 6) : Fin 6 :=
    if h : i.val < 2 then i else ⟨(τ ⟨i.val - 2, by omega⟩).val + 2, by omega⟩
  let lift (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 6) :=
    ⟨liftFn τ, liftFn τ.symm,
      fun i => by
        dsimp [liftFn]
        by_cases h1 : i.val < 2
        · simp [h1]
        · have h2 : ¬ ((τ ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp only [h1, ↓reduceDIte, Fin.val_mk, h2, Nat.add_sub_cancel, Fin.eta,
            Equiv.symm_apply_apply]
          exact Fin.ext (by dsimp; omega),
      fun i => by
        dsimp [liftFn]
        by_cases h1 : i.val < 2
        · simp [h1]
        · have h2 : ¬ ((τ.symm ⟨i.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp only [h1, ↓reduceDIte, Fin.val_mk, h2, Nat.add_sub_cancel, Fin.eta,
            Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp; omega)⟩
  have hbij2 :
      ((univ : Finset (Equiv.Perm (Fin 4))).card) =
      ((univ : Finset (Equiv.Perm (Fin 6))).filter fun σ => σ 0 = 0 ∧ σ 1 = 1).card := by
    refine Finset.card_bij (fun τ _ => lift τ) ?_ ?_ ?_
    · intro τ _
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩ <;> simp [lift, liftFn]
    · intro τ₁ _ τ₂ _ h
      ext k
      have hk := congrArg (fun σ : Equiv.Perm (Fin 6) => (σ ⟨k.val + 2, by omega⟩).val) h
      simp only [lift, liftFn, Equiv.coe_fn_mk, show ¬(k.val + 2 < 2) by omega, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta] at hk
      omega
    · intro σ hσ
      have ⟨h0, h1⟩ := (mem_filter.mp hσ).2
      have hge2 (i : Fin 6) (hi : 2 ≤ i.val) : 2 ≤ (σ i).val := by
        by_contra hlt
        have : σ i = 0 ∨ σ i = 1 := by omega
        rcases this with hs | hs
        · have := σ.injective (hs.trans h0.symm); omega
        · have := σ.injective (hs.trans h1.symm); omega
      have hge2s (i : Fin 6) (hi : 2 ≤ i.val) : 2 ≤ (σ.symm i).val := by
        by_contra hlt
        have : σ.symm i = 0 ∨ σ.symm i = 1 := by omega
        rcases this with hs | hs
        · have : i = 0 := by rw [← σ.apply_symm_apply i, hs, h0]
          omega
        · have : i = 1 := by rw [← σ.apply_symm_apply i, hs, h1]
          omega
      let τ : Equiv.Perm (Fin 4) :=
        ⟨fun k => ⟨(σ ⟨k.val + 2, by omega⟩).val - 2, by omega⟩,
         fun k => ⟨(σ.symm ⟨k.val + 2, by omega⟩).val - 2, by omega⟩,
         fun k => by
           have hg := hge2 ⟨k.val + 2, by omega⟩ (by dsimp; omega)
           ext; dsimp
           have hmk : (⟨(σ ⟨k.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin 6) =
               σ ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
           rw [hmk, Equiv.symm_apply_apply]; dsimp; omega,
         fun k => by
           have hg := hge2s ⟨k.val + 2, by omega⟩ (by dsimp; omega)
           ext; dsimp
           have hmk : (⟨(σ.symm ⟨k.val + 2, by omega⟩).val - 2 + 2, by omega⟩ : Fin 6) =
               σ.symm ⟨k.val + 2, by omega⟩ := Fin.ext (by dsimp; omega)
           rw [hmk, Equiv.apply_symm_apply]; dsimp; omega⟩
      refine ⟨τ, mem_univ _, ?_⟩
      ext i
      change (liftFn τ i).val = (σ i).val
      dsimp [liftFn]
      split_ifs with hi
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · exact congrArg Fin.val h0.symm
        · exact congrArg Fin.val h1.symm
      · have hg := hge2 i (by omega)
        dsimp [τ]
        have hmk : (⟨i.val - 2 + 2, by omega⟩ : Fin 6) = i := Fin.ext (by dsimp; omega)
        rw [hmk]; omega
  rw [← hbij2, card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

private theorem exists_perm_six_of_sum_le_29 {G : Type*} [Group G] [DecidableEq G] (a : Fin 6 → G)
    (hsum : ∑ p ∈ (univ : Finset (Fin 6 × Fin 6)).filter (fun p => p.1 < p.2),
      ((univ : Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)).card ≤ 29) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i : Fin 6 => a (σ i) ^ (i.val + 1)) := by
  classical
  let slots (p : Fin 6 × Fin 6) : Finset (Fin 6 × Fin 6) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  let incPairs : Finset (Fin 6 × Fin 6) := univ.filter fun p => p.1 < p.2
  have hsum' : ∑ p ∈ incPairs, (slots p).card ≤ 29 := hsum
  let fixed6 (p q : Fin 6 × Fin 6) : Finset (Equiv.Perm (Fin 6)) :=
    univ.filter fun σ => σ p.1 = q.1 ∧ σ p.2 = q.2
  let bad : Finset (Equiv.Perm (Fin 6)) :=
    incPairs.biUnion fun p => (slots p).biUnion (fixed6 p)
  have hbad_le : bad.card ≤ 696 := by
    calc
      bad.card ≤ ∑ p ∈ incPairs, ((slots p).biUnion (fixed6 p)).card := card_biUnion_le
      _ ≤ ∑ p ∈ incPairs, ∑ q ∈ slots p, (fixed6 p q).card :=
          sum_le_sum fun p _ => card_biUnion_le
      _ = ∑ p ∈ incPairs, 24 * (slots p).card := by
          refine sum_congr rfl fun p hp => ?_
          have hp' : p.1 < p.2 := (mem_filter.mp hp).2
          rw [sum_congr rfl fun q hq => fixedSlots6_card p q hp'.ne (mem_filter.mp hq).2.1,
            sum_const, smul_eq_mul, mul_comm]
      _ = 24 * ∑ p ∈ incPairs, (slots p).card := by rw [← mul_sum]
      _ ≤ 696 := by omega
  have hall : (univ : Finset (Equiv.Perm (Fin 6))).card = 720 := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
  have hsome : ∃ σ : Equiv.Perm (Fin 6), σ ∉ bad := by
    by_contra! hf
    have := card_le_card (show (univ : Finset (Equiv.Perm (Fin 6))) ⊆ bad from fun σ _ => hf σ)
    omega
  obtain ⟨σ, hσ⟩ := hsome
  refine ⟨σ.symm, ?_⟩
  intro i j h
  have hgood (u v : Fin 6) (huv : u < v) : a u ^ ((σ u).val + 1) ≠ a v ^ ((σ v).val + 1) := by
    intro hcol
    apply hσ
    refine mem_biUnion.mpr ⟨(u, v), mem_filter.mpr ⟨mem_univ _, huv⟩, mem_biUnion.mpr ?_⟩
    exact ⟨(σ u, σ v), mem_filter.mpr ⟨mem_univ _, σ.injective.ne huv.ne, hcol⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hij | hij | hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h)).elim
  · exact σ.symm.injective hij
  · exact (hgood _ _ hij (by simpa only [Equiv.apply_symm_apply] using h.symm)).elim

/- Part 5: Small orders d in {11, 13, 17, 19, 23, 29, 31} via pruned DFS certificate -/

private def col1 (d b : ℕ) : ℕ :=
  ((List.range 6).flatMap fun i => (List.range 6).filter fun j =>
    i ≠ j ∧ (i + 1) % d = (b * (j + 1)) % d).length

private def listToFin6 (l : List ℕ) (i : Fin 6) : ℕ :=
  l.getD i.val 0

private def permOk6 (d : ℕ) (r : Fin 6 → ℕ) (σ : Equiv.Perm (Fin 6)) : Bool :=
  (List.finRange 6).all fun i => (List.finRange 6).all fun j =>
    decide ((r (σ i) * (i.val + 1)) % d = (r (σ j) * (j.val + 1)) % d → i = j)

private def hasGoodPerm6 (d : ℕ) (xs : List ℕ) : Bool :=
  permList6.any fun σ => permOk6 d (listToFin6 (1 :: xs)) σ

private def checkSubsets (d : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, need, acc, _ => if need == 0 then hasGoodPerm6 d acc.reverse else true
  | _, _, _, [] => true
  | k + 1, need, acc, x :: xs =>
    if (k + 1) * col1 d x < need then true
    else
      checkSubsets d k (need - col1 d x) (x :: acc) xs &&
      checkSubsets d (k + 1) need acc xs

private theorem sum_map_le_mul_of_forall_le {α : Type*} (w : α → ℕ) (M : ℕ) :
    ∀ l : List α, (∀ x ∈ l, w x ≤ M) → (l.map w).sum ≤ l.length * M
  | [], _ => by simp
  | x :: xs, h => by
    have hx : w x ≤ M := h x (List.mem_cons_self ..)
    have hxs := sum_map_le_mul_of_forall_le w M xs fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem checkSubsets_sound (d : ℕ) :
    ∀ (rem : List ℕ) (k need : ℕ) (acc sub : List ℕ),
      rem.Pairwise (fun x y => col1 d y ≤ col1 d x) →
      sub.Sublist rem →
      sub.length = k →
      need ≤ (sub.map (col1 d)).sum →
      checkSubsets d k need acc rem = true →
      hasGoodPerm6 d (acc.reverse ++ sub) = true
  | [], k, need, acc, sub, _, hsub, hlen, hneed, hchk => by
    have hnil : sub = [] := List.eq_nil_of_sublist_nil hsub
    subst hnil
    simp only [List.length_nil] at hlen
    subst hlen
    simp only [List.map_nil, List.sum_nil] at hneed
    have hn0 : need = 0 := by omega
    subst hn0
    simpa [checkSubsets] using hchk
  | x :: xs, 0, need, acc, sub, _, _, hlen, hneed, hchk => by
    have hnil : sub = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp only [List.map_nil, List.sum_nil] at hneed
    have hn0 : need = 0 := by omega
    subst hn0
    simpa [checkSubsets] using hchk
  | x :: xs, k + 1, need, acc, sub, hpw, hsub, hlen, hneed, hchk => by
    rw [List.pairwise_cons] at hpw
    have hle_all : ∀ y ∈ sub, col1 d y ≤ col1 d x := by
      intro y hy
      have hym : y ∈ x :: xs := hsub.subset hy
      rcases List.mem_cons.mp hym with rfl | hyxs
      · exact le_rfl
      · exact hpw.1 y hyxs
    have hsum_le : (sub.map (col1 d)).sum ≤ (k + 1) * col1 d x := by
      rw [← hlen]
      exact sum_map_le_mul_of_forall_le (col1 d) (col1 d x) sub hle_all
    have hnot : ¬ (k + 1) * col1 d x < need := by omega
    simp only [checkSubsets, hnot, ↓reduceIte, Bool.and_eq_true] at hchk
    cases hsub with
    | cons _ hsub' =>
      exact checkSubsets_sound d xs (k + 1) need acc sub hpw.2 hsub' hlen hneed hchk.2
    | cons_cons _ hsub' =>
      rename_i sub'
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.sum_cons] at hneed
      have hrec := checkSubsets_sound d xs k (need - col1 d x) (x :: acc) sub' hpw.2 hsub' hlen
        (by omega) hchk.1
      simpa [List.reverse_cons, List.append_assoc] using hrec

private def cands11 : List ℕ := [2, 3, 4, 6, 5, 7, 8, 9, 10]
private def cands13 : List ℕ := [3, 9, 2, 5, 6, 7, 8, 11, 4, 10, 12]
private def cands17 : List ℕ := [2, 3, 6, 9, 4, 5, 7, 10, 11, 12, 13, 14, 8, 15, 16]
private def cands19 : List ℕ := [2, 4, 5, 10, 3, 6, 7, 8, 11, 12, 13, 16, 14, 15, 9, 17, 18]
private def cands23 : List ℕ :=
  [2, 12, 3, 4, 5, 6, 8, 13, 14, 16, 7, 9, 10, 15, 17, 18, 19, 20, 11, 21, 22]
private def cands29 : List ℕ :=
  [2, 15, 3, 5, 6, 10, 16, 20, 4, 7, 8, 11, 12, 17, 18, 21, 22, 23, 24, 25, 9, 13, 14, 19, 26, 27, 28]
private def cands31 : List ℕ :=
  [2, 16, 3, 6, 11, 17, 21, 26, 4, 5, 7, 8, 9, 12, 13, 18, 19, 22, 24, 25, 10, 14, 15, 20, 23, 27, 28, 29, 30]

private def candsOf (d : ℕ) : List ℕ :=
  if d = 11 then cands11
  else if d = 13 then cands13
  else if d = 17 then cands17
  else if d = 19 then cands19
  else if d = 23 then cands23
  else if d = 29 then cands29
  else cands31

private theorem cands_props :
    ∀ d ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ),
      (candsOf d).Nodup ∧
      (candsOf d).Pairwise (fun x y => col1 d y ≤ col1 d x) ∧
      (∀ x ∈ List.range d, 1 < x → x ∈ candsOf d) := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem small_order_six_cert_11_13_17 :
    checkSubsets 11 5 10 [] cands11 = true ∧
    checkSubsets 13 5 10 [] cands13 = true ∧
    checkSubsets 17 5 10 [] cands17 = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem small_order_six_cert_19_23 :
    checkSubsets 19 5 10 [] cands19 = true ∧
    checkSubsets 23 5 10 [] cands23 = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem small_order_six_cert_29_31 :
    checkSubsets 29 5 10 [] cands29 = true ∧
    checkSubsets 31 5 10 [] cands31 = true := by
  decide +kernel

private theorem col1_eq_card (d b : ℕ) :
    col1 d b =
      ((univ : Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1 ≠ q.2 ∧ (q.1.val + 1) % d = (b * (q.2.val + 1)) % d).card := by
  have hrow (i : Fin 6) :
      ((List.range 6).filter fun j =>
        decide (i.val ≠ j ∧ (i.val + 1) % d = (b * (j + 1)) % d)).length =
      ((univ : Finset (Fin 6)).filter fun j =>
        i ≠ j ∧ (i.val + 1) % d = (b * (j.val + 1)) % d).card := by
    have h := range_filter_length_eq_fin_card 6
      (fun j => decide (i ≠ j ∧ (i.val + 1) % d = (b * (j.val + 1)) % d))
    have hcongr :
        ((List.range 6).filter fun j =>
          decide (i.val ≠ j ∧ (i.val + 1) % d = (b * (j + 1)) % d)) =
        ((List.range 6).filter fun j =>
          if hj : j < 6 then decide (i ≠ ⟨j, hj⟩ ∧ (i.val + 1) % d = (b * (j + 1)) % d)
          else false) := by
      apply List.filter_congr
      intro j hj
      have hj6 : j < 6 := List.mem_range.mp hj
      simp [hj6, Fin.ext_iff]
    rw [hcongr, h]
    simp
  unfold col1
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hsum : ∑ i : Fin 6, ∑ j : Fin 6,
        (if i ≠ j ∧ (i.val + 1) % d = (b * (j.val + 1)) % d then 1 else 0) =
      ∑ i : Fin 6, ((univ : Finset (Fin 6)).filter fun j =>
        i ≠ j ∧ (i.val + 1) % d = (b * (j.val + 1)) % d).card := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  rw [hsum, Fin.sum_univ_six, ← hrow 0, ← hrow 1, ← hrow 2, ← hrow 3, ← hrow 4, ← hrow 5]
  simp [List.range_succ, List.range_zero]; omega

private theorem exists_perm_six_small_order {G : Type*} [CommGroup G] [Finite G]
    (a : Fin 6 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0))
    (hde : orderOf (a 0) ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ)) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i : Fin 6 => a (σ i) ^ (i.val + 1)) := by
  classical
  let slots (p : Fin 6 × Fin 6) : Finset (Fin 6 × Fin 6) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  let incPairs : Finset (Fin 6 × Fin 6) := univ.filter fun p => p.1 < p.2
  by_cases hle29 : ∑ p ∈ incPairs, (slots p).card ≤ 29
  · exact exists_perm_six_of_sum_le_29 a hle29
  have hge30 : 30 ≤ ∑ p ∈ incPairs, (slots p).card := by omega
  have hsymm (i j : Fin 6) : (slots (i, j)).card = (slots (j, i)).card := by
    refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro q hq
      have hq' := (mem_filter.mp hq).2
      exact ⟨(q.2, q.1), mem_filter.mpr ⟨mem_univ _, hq'.1.symm, hq'.2.symm⟩, rfl⟩
  have hdeg_sum :
      ∑ i : Fin 6, ∑ j ∈ univ.erase i, (slots (i, j)).card =
      2 * ∑ p ∈ incPairs, (slots p).card := by
    let offDiag : Finset (Fin 6 × Fin 6) := univ.filter fun p => p.1 ≠ p.2
    let decPairs : Finset (Fin 6 × Fin 6) := univ.filter fun p => p.2 < p.1
    have hdisj : Disjoint incPairs decPairs := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    have hunion : incPairs ∪ decPairs = offDiag := by
      ext p; simp only [incPairs, decPairs, offDiag, mem_union, mem_filter, mem_univ, true_and]
      exact (ne_iff_lt_or_gt).symm
    have hdec_eq : ∑ p ∈ decPairs, (slots p).card = ∑ p ∈ incPairs, (slots p).card := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp; exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩, rfl⟩
      · intro p _; exact hsymm p.1 p.2
    have hoff_eq : ∑ p ∈ offDiag, (slots p).card =
        ∑ i : Fin 6, ∑ j ∈ univ.erase i, (slots (i, j)).card := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext j; simp [ne_comm]
    rw [← hoff_eq, ← hunion, Finset.sum_union hdisj, hdec_eq, two_mul]
  have hex_i0 : ∃ i₀ : Fin 6, 10 ≤ ∑ j ∈ univ.erase i₀, (slots (i₀, j)).card := by
    by_contra! hall
    have hlt : ∑ i : Fin 6, ∑ j ∈ univ.erase i, (slots (i, j)).card ≤ ∑ _i : Fin 6, 9 :=
      sum_le_sum fun i _ => Nat.le_of_lt_succ (hall i)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i0
  let sw : Equiv.Perm (Fin 6) := Equiv.swap 0 i₀
  let b : Fin 6 → G := a ∘ sw
  have hb_inj : Function.Injective b := ha.comp sw.injective
  have hb_class (i : Fin 6) : zpowers (b i) = zpowers (b 0) :=
    (hclass (sw i)).trans (hclass (sw 0)).symm
  have hb_mem (i : Fin 6) : b i ∈ zpowers (b 0) := (hb_class i) ▸ mem_zpowers (b i)
  have hb_ord : orderOf (b 0) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers ((hclass (sw 0)) ▸ mem_zpowers (b 0)))
    (orderOf_dvd_of_mem_zpowers ((hclass (sw 0)).symm ▸ mem_zpowers (a 0)))
  set d := orderOf (b 0)
  have hd_mem : d ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ) := hb_ord.symm ▸ hde
  have hd1 : 1 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with h | h | h | h | h | h | h <;> omega
  let e : Fin d ≃ zpowers (b 0) :=
    (finCongr rfl).trans (finEquivZPowers (isOfFinOrder_of_finite (b 0)))
  let r : Fin 6 → Fin d := fun i => e.symm ⟨b i, hb_mem i⟩
  have hrep (i : Fin 6) : b 0 ^ (r i).val = b i :=
    congrArg Subtype.val (e.apply_symm_apply ⟨b i, hb_mem i⟩)
  have hbase_r : (r 0).val = 1 := by
    have : r 0 = ⟨1, hd1⟩ := by
      apply e.injective; apply Subtype.ext
      change b 0 ^ (r 0).val = b 0 ^ (1 : ℕ); rw [hrep, pow_one]
    exact congrArg Fin.val this
  have hr_inj : Function.Injective (fun i : Fin 6 => (r i).val) := fun i j h => by
    dsimp only at h; apply hb_inj; rw [← hrep i, ← hrep j, h]
  have hb0_ne1 : b 0 ≠ 1 := by
    intro hx
    have h := hb_mem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact hb_inj.ne (show (0 : Fin 6) ≠ 1 by decide) (hx.trans h.symm)
  have hr_pos (i : Fin 6) : 0 < (r i).val := by
    by_contra h0
    have hv : (r i).val = 0 := by omega
    have hb1 : b i = 1 := by rw [← hrep i, hv, pow_zero]
    have h0m : b 0 ∈ zpowers (b i) := (hb_class i).symm ▸ mem_zpowers (b 0)
    rw [hb1, zpowers_one_eq_bot, mem_bot] at h0m
    exact hb0_ne1 h0m
  have hr_gt1 (i : Fin 6) (hi : i ≠ 0) : 1 < (r i).val := by
    have hne : (r i).val ≠ 1 := by rw [← hbase_r]; exact hr_inj.ne hi
    have := hr_pos i; omega
  -- Connect col1 d (r j).val with (slots (i₀, sw j)).card
  have hcol_eq (j : Fin 6) : col1 d (r j).val = (slots (i₀, sw j)).card := by
    rw [col1_eq_card]
    congr 1
    ext q
    simp only [slots, mem_filter, mem_univ, true_and]
    have hsw0 : sw 0 = i₀ := Equiv.swap_apply_left 0 i₀
    constructor <;> rintro ⟨hne, heq⟩ <;> refine ⟨hne, ?_⟩
    · have hb0 : b 0 = a i₀ := by simp [b, hsw0]
      have hbj : b j = a (sw j) := rfl
      rw [← hb0, ← hbj, ← hrep j, ← pow_mul]
      have h1 : b 0 ^ (q.1.val + 1) = b 0 ^ ((r j).val * (q.2.val + 1)) :=
        pow_eq_pow_iff_modEq.mpr heq
      exact h1
    · have hb0 : b 0 = a i₀ := by simp [b, hsw0]
      have hbj : b j = a (sw j) := rfl
      rw [← hb0, ← hbj, ← hrep j, ← pow_mul] at heq
      exact pow_eq_pow_iff_modEq.mp heq
  have hdeg_b : 10 ≤ ∑ j ∈ (univ : Finset (Fin 6)).erase 0, col1 d (r j).val := by
    have heq : ∑ j ∈ (univ : Finset (Fin 6)).erase 0, col1 d (r j).val =
        ∑ j ∈ (univ : Finset (Fin 6)).erase i₀, (slots (i₀, j)).card := by
      refine Finset.sum_bij (fun j _ => sw j) ?_ ?_ ?_ ?_
      · intro j hj
        refine mem_erase.mpr ⟨?_, mem_univ _⟩
        intro h; exact (mem_erase.mp hj).1 (sw.injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))
      · intro j₁ _ j₂ _ h; exact sw.injective h
      · intro j hj
        refine ⟨sw.symm j, mem_erase.mpr ⟨?_, mem_univ _⟩, Equiv.apply_symm_apply sw j⟩
        intro h; apply (mem_erase.mp hj).1
        rw [← Equiv.apply_symm_apply sw j, h, Equiv.swap_apply_left]
      · intro j _; exact hcol_eq j
    omega
  -- Filter candsOf d to the 5 elements {r 1, r 2, r 3, r 4, r 5}
  obtain ⟨hc_nodup, hc_sorted, hc_mem⟩ := cands_props d hd_mem
  let S : Finset ℕ := ((univ : Finset (Fin 6)).erase 0).image (fun j => (r j).val)
  let sub : List ℕ := (candsOf d).filter (fun x => decide (x ∈ S))
  have hsub_sublist : sub.Sublist (candsOf d) := List.filter_sublist
  have hsub_nodup : sub.Nodup := hc_nodup.filter _
  have hsub_mem (x : ℕ) : x ∈ sub ↔ x ∈ S := by
    simp only [sub, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact hc_mem (r j).val (List.mem_range.mpr (r j).isLt) (hr_gt1 j (mem_erase.mp hj).1)
  have hS_card : S.card = 5 := by
    rw [Finset.card_image_of_injective _ hr_inj, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
  have hsub_len : sub.length = 5 := by
    have hto : sub.toFinset = S := by ext x; simp [hsub_mem]
    rw [← hS_card, ← hto, List.toFinset_card_of_nodup hsub_nodup]
  have hsub_sum : (sub.map (col1 d)).sum = ∑ j ∈ (univ : Finset (Fin 6)).erase 0, col1 d (r j).val := by
    have hsum_nodup : ∀ l : List ℕ, l.Nodup → (l.map (col1 d)).sum = ∑ x ∈ l.toFinset, col1 d x := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.map_cons, List.sum_cons, List.toFinset_cons,
          Finset.sum_insert (by simpa using hnd.1), ih hnd.2]
    have h1 : (sub.map (col1 d)).sum = ∑ x ∈ sub.toFinset, col1 d x := hsum_nodup sub hsub_nodup
    have hto : sub.toFinset = S := by ext x; simp [hsub_mem]
    rw [h1, hto, Finset.sum_image (fun i _ j _ h => hr_inj h)]
  have hchk : checkSubsets d 5 10 [] (candsOf d) = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with h | h | h | h | h | h | h
    · rw [h, show candsOf 11 = cands11 by rfl]; exact small_order_six_cert_11_13_17.1
    · rw [h, show candsOf 13 = cands13 by rfl]; exact small_order_six_cert_11_13_17.2.1
    · rw [h, show candsOf 17 = cands17 by rfl]; exact small_order_six_cert_11_13_17.2.2
    · rw [h, show candsOf 19 = cands19 by rfl]; exact small_order_six_cert_19_23.1
    · rw [h, show candsOf 23 = cands23 by rfl]; exact small_order_six_cert_19_23.2
    · rw [h, show candsOf 29 = cands29 by rfl]; exact small_order_six_cert_29_31.1
    · rw [h, show candsOf 31 = cands31 by rfl]; exact small_order_six_cert_29_31.2
  have hgood := checkSubsets_sound d (candsOf d) 5 10 [] sub hc_sorted hsub_sublist hsub_len
    (by omega) hchk
  simp only [List.reverse_nil, List.nil_append, hasGoodPerm6, List.any_eq_true] at hgood
  obtain ⟨σ, _, hσ_ok⟩ := hgood
  -- Build bijection τ : Fin 6 ≃ Fin 6 such that listToFin6 (1 :: sub) i = (r (τ i)).val
  have hlen6 : (1 :: sub).length = 6 := by simp [hsub_len]
  have hmem6 (i : Fin 6) : ∃ j : Fin 6, (r j).val = listToFin6 (1 :: sub) i := by
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨0, by simp [listToFin6, hbase_r]⟩
    · have hpos : 0 < i.val := by have := i.isLt; omega
      have hi_lt : i.val - 1 < sub.length := by have := i.isLt; omega
      have hget : listToFin6 (1 :: sub) i ∈ sub := by
        have heq_val : i.val = (i.val - 1) + 1 := by omega
        dsimp [listToFin6]
        rw [heq_val, List.getD_cons_succ, List.getD_eq_getElem _ _ hi_lt]
        exact List.getElem_mem hi_lt
      obtain ⟨j, _, hj⟩ := mem_image.mp ((hsub_mem _).mp hget)
      exact ⟨j, hj⟩
  let τf : Fin 6 → Fin 6 := fun i => (hmem6 i).choose
  have hτf_spec (i : Fin 6) : (r (τf i)).val = listToFin6 (1 :: sub) i := (hmem6 i).choose_spec
  have h1_not_sub : 1 ∉ sub := fun h => by
    obtain ⟨j, hj, hjeq⟩ := mem_image.mp ((hsub_mem 1).mp h)
    have := hr_gt1 j (mem_erase.mp hj).1; omega
  have hnodup6 : (1 :: sub).Nodup := List.nodup_cons.mpr ⟨h1_not_sub, hsub_nodup⟩
  have hτf_inj : Function.Injective τf := by
    intro i j hij
    have hval : listToFin6 (1 :: sub) i = listToFin6 (1 :: sub) j := by
      rw [← hτf_spec i, ← hτf_spec j, hij]
    have hi : i.val < (1 :: sub).length := by rw [hlen6]; exact i.isLt
    have hj : j.val < (1 :: sub).length := by rw [hlen6]; exact j.isLt
    simp only [listToFin6, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hval
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup6).mp hval)
  let τ : Equiv.Perm (Fin 6) :=
    Equiv.ofBijective τf ((Fintype.bijective_iff_injective_and_card τf).mpr ⟨hτf_inj, rfl⟩)
  refine ⟨σ.trans (τ.trans sw), ?_⟩
  intro i j h
  simp only [permOk6, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at hσ_ok
  apply hσ_ok i j
  rw [← hτf_spec (σ i), ← hτf_spec (σ j)]
  change b (τf (σ i)) ^ (i.val + 1) = b (τf (σ j)) ^ (j.val + 1) at h
  rw [← hrep (τf (σ i)), ← hrep (τf (σ j)), ← pow_mul, ← pow_mul] at h
  exact pow_eq_pow_iff_modEq.mp h

/- Part 6: Large order 35 < d via ratio classification and 7-shape DFS for 2|A| + |B| + |C| <= 14 -/

private theorem ratioSlots6_card_le :
    let ratioSlots := fun p : Fin 6 × Fin 6 =>
      (univ : Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 → (ratioSlots p).card ≤ 3 := by
  dsimp only
  decide +kernel

private theorem ratioSlots6_triple :
    let ratioSlots := fun p : Fin 6 × Fin 6 =>
      (univ : Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 → 3 ≤ (ratioSlots p).card →
      ((0, 1) : Fin 6 × Fin 6) ∈ ratioSlots p ∨ ((1, 0) : Fin 6 × Fin 6) ∈ ratioSlots p := by
  dsimp only
  decide +kernel

private theorem ratioSlots6_double :
    let ratioSlots := fun p : Fin 6 × Fin 6 =>
      (univ : Finset (Fin 6 × Fin 6)).filter fun q =>
        q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
    ∀ p : Fin 6 × Fin 6, p.1 ≠ p.2 → 2 ≤ (ratioSlots p).card →
      ((0, 1) : Fin 6 × Fin 6) ∈ ratioSlots p ∨ ((1, 0) : Fin 6 × Fin 6) ∈ ratioSlots p ∨
      ((0, 2) : Fin 6 × Fin 6) ∈ ratioSlots p ∨ ((2, 0) : Fin 6 × Fin 6) ∈ ratioSlots p ∨
      ((1, 2) : Fin 6 × Fin 6) ∈ ratioSlots p ∨ ((2, 1) : Fin 6 × Fin 6) ∈ ratioSlots p := by
  dsimp only
  decide +kernel

private theorem slot6_ratio_eq {G : Type*} [Group G] {x y : G} (hx : 35 < orderOf x)
    {p q : Fin 6 × Fin 6}
    (hp : x ^ (p.1.val + 1) = y ^ (p.2.val + 1))
    (hq : x ^ (q.1.val + 1) = y ^ (q.2.val + 1)) :
    (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1) := by
  have h : x ^ ((p.1.val + 1) * (q.2.val + 1)) = x ^ ((q.1.val + 1) * (p.2.val + 1)) := by
    calc
      _ = (x ^ (p.1.val + 1)) ^ (q.2.val + 1) := pow_mul ..
      _ = (y ^ (p.2.val + 1)) ^ (q.2.val + 1) := congrArg (· ^ _) hp
      _ = (y ^ (q.2.val + 1)) ^ (p.2.val + 1) := pow_right_comm ..
      _ = (x ^ (q.1.val + 1)) ^ (p.2.val + 1) := congrArg (· ^ _) hq.symm
      _ = _ := (pow_mul ..).symm
  have hm := pow_eq_pow_iff_modEq.mp h
  have hL : 1 ≤ (p.1.val + 1) * (q.2.val + 1) ∧ (p.1.val + 1) * (q.2.val + 1) ≤ 36 := by
    have := p.1.isLt; have := q.2.isLt; constructor <;> nlinarith
  have hR : 1 ≤ (q.1.val + 1) * (p.2.val + 1) ∧ (q.1.val + 1) * (p.2.val + 1) ≤ 36 := by
    have := q.1.isLt; have := p.2.isLt; constructor <;> nlinarith
  rcases lt_trichotomy ((p.1.val + 1) * (q.2.val + 1)) ((q.1.val + 1) * (p.2.val + 1)) with
    hlt | heq | hgt
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'; omega
  · exact heq
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'; omega

private theorem collisionSlots6_classify {G : Type*} [Group G] [DecidableEq G] {x y : G} (hx : 35 < orderOf x) :
    let cols := (univ : Finset (Fin 6 × Fin 6)).filter fun q =>
      q.1 ≠ q.2 ∧ x ^ (q.1.val + 1) = y ^ (q.2.val + 1)
    cols.card ≤ 3 ∧
    (3 ≤ cols.card → x ^ 2 = y ∨ y ^ 2 = x) ∧
    (2 ≤ cols.card → x ^ 2 = y ∨ y ^ 2 = x ∨ x ^ 3 = y ∨ y ^ 3 = x ∨
      x ^ 3 = y ^ 2 ∨ y ^ 3 = x ^ 2) := by
  dsimp only
  let cols := (univ : Finset (Fin 6 × Fin 6)).filter fun q =>
    q.1 ≠ q.2 ∧ x ^ (q.1.val + 1) = y ^ (q.2.val + 1)
  let ratioSlots := fun p : Fin 6 × Fin 6 =>
    (univ : Finset (Fin 6 × Fin 6)).filter fun q =>
      q.1 ≠ q.2 ∧ (p.1.val + 1) * (q.2.val + 1) = (q.1.val + 1) * (p.2.val + 1)
  change cols.card ≤ 3 ∧ (3 ≤ cols.card → _) ∧ (2 ≤ cols.card → _)
  by_cases hc : cols.Nonempty
  · obtain ⟨p, hp⟩ := hc
    have hp' := (mem_filter.mp hp).2
    have hsub : cols ⊆ ratioSlots p := by
      intro q hq
      have hq' := (mem_filter.mp hq).2
      exact mem_filter.mpr ⟨mem_univ _, hq'.1, slot6_ratio_eq hx hp'.2 hq'.2⟩
    have hrc : (ratioSlots p).card ≤ 3 := ratioSlots6_card_le p hp'.1
    have hle3 : cols.card ≤ 3 := (card_le_card hsub).trans hrc
    have hmem_col : ∀ q ∈ cols, x ^ (q.1.val + 1) = y ^ (q.2.val + 1) := fun q hq =>
      (mem_filter.mp hq).2.2
    refine ⟨hle3, ?_, ?_⟩
    · intro h3
      have heq := eq_of_subset_of_card_le hsub (hrc.trans h3)
      rcases ratioSlots6_triple p hp'.1 (h3.trans (card_le_card hsub)) with h | h
      · change (0, 1) ∈ ratioSlots p at h
        rw [← heq] at h; exact Or.inr (by simpa using (hmem_col _ h).symm)
      · change (1, 0) ∈ ratioSlots p at h
        rw [← heq] at h; exact Or.inl (by simpa using hmem_col _ h)
    · intro h2
      have hex2 : ∃ q ∈ cols, q ≠ p := by
        have hlt : 1 < cols.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
        by_cases hup : u = p
        · exact ⟨v, hv, fun h => huv (hup.trans h.symm)⟩
        · exact ⟨u, hu, hup⟩
      obtain ⟨q, hq, hqp⟩ := hex2
      have hq' := (mem_filter.mp hq).2
      have hrp := slot6_ratio_eq hx hp'.2 hq'.2
      have hprim :
          ∀ a b : Fin 6 × Fin 6, a.1 ≠ a.2 → b.1 ≠ b.2 → a ≠ b →
            (a.1.val + 1) * (b.2.val + 1) = (b.1.val + 1) * (a.2.val + 1) →
            ((a.1.val + 1) + 2 = b.1.val + 1 ∧ (a.2.val + 1) + 1 = b.2.val + 1) ∨
            ((b.1.val + 1) + 2 = a.1.val + 1 ∧ (b.2.val + 1) + 1 = a.2.val + 1) ∨
            ((a.1.val + 1) + 1 = b.1.val + 1 ∧ (a.2.val + 1) + 2 = b.2.val + 1) ∨
            ((b.1.val + 1) + 1 = a.1.val + 1 ∧ (b.2.val + 1) + 2 = a.2.val + 1) ∨
            (a.1.val + 1 = 2 ∧ a.2.val + 1 = 1) ∨ (b.1.val + 1 = 2 ∧ b.2.val + 1 = 1) ∨
            (a.1.val + 1 = 1 ∧ a.2.val + 1 = 2) ∨ (b.1.val + 1 = 1 ∧ b.2.val + 1 = 2) ∨
            (a.1.val + 1 = 3 ∧ a.2.val + 1 = 1) ∨ (b.1.val + 1 = 3 ∧ b.2.val + 1 = 1) ∨
            (a.1.val + 1 = 1 ∧ a.2.val + 1 = 3) ∨ (b.1.val + 1 = 1 ∧ b.2.val + 1 = 3) ∨
            (a.1.val + 1 = 3 ∧ a.2.val + 1 = 2) ∨ (b.1.val + 1 = 3 ∧ b.2.val + 1 = 2) ∨
            (a.1.val + 1 = 2 ∧ a.2.val + 1 = 3) ∨ (b.1.val + 1 = 2 ∧ b.2.val + 1 = 3) := by
        decide +kernel
      have hstep := hprim p q hp'.1 hq'.1 hqp.symm hrp
      rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; have hq2 := hq'.2
        rw [← h1, ← h2, pow_add x (p.1.val + 1) 2, pow_add y (p.2.val + 1) 1, hp'.2, pow_one] at hq2
        exact mul_left_cancel hq2
      · left; have hp2 := hp'.2
        rw [← h1, ← h2, pow_add x (q.1.val + 1) 2, pow_add y (q.2.val + 1) 1, hq'.2, pow_one] at hp2
        exact mul_left_cancel hp2
      · right; left; have hq2 := hq'.2
        rw [← h1, ← h2, pow_add x (p.1.val + 1) 1, pow_add y (p.2.val + 1) 2, hp'.2, pow_one] at hq2
        exact (mul_left_cancel hq2).symm
      · right; left; have hp2 := hp'.2
        rw [← h1, ← h2, pow_add x (q.1.val + 1) 1, pow_add y (q.2.val + 1) 2, hq'.2, pow_one] at hp2
        exact (mul_left_cancel hp2).symm
      · left; simpa [h1, h2] using hp'.2
      · left; simpa [h1, h2] using hq'.2
      · right; left; simpa [h1, h2] using hp'.2.symm
      · right; left; simpa [h1, h2] using hq'.2.symm
      · right; right; left; simpa [h1, h2] using hp'.2
      · right; right; left; simpa [h1, h2] using hq'.2
      · right; right; right; left; simpa [h1, h2] using hp'.2.symm
      · right; right; right; left; simpa [h1, h2] using hq'.2.symm
      · right; right; right; right; left; simpa [h1, h2] using hp'.2
      · right; right; right; right; left; simpa [h1, h2] using hq'.2
      · right; right; right; right; right; simpa [h1, h2] using hp'.2.symm
      · right; right; right; right; right; simpa [h1, h2] using hq'.2.symm
  · rw [not_nonempty_iff_eq_empty.mp hc]; simp

/- Elementary algebraic rules on (A, B, C) for order d > 35, gcd(d, 210) = 1 -/

private theorem pow_eq_one_dvd_order {G : Type*} [Group G] {x : G} {m : ℕ}
    (h : x ^ m = 1) : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one h

private theorem order_not_dvd_of_gt35 {d m : ℕ} (hd : 35 < d)
    (h2 : d.Coprime 2) (h3 : d.Coprime 3) (h5 : d.Coprime 5) (h7 : d.Coprime 7)
    (_hm : 0 < m) (hred : ∀ p, p ∣ m → p.Coprime 2 → p.Coprime 3 → p.Coprime 5 → p.Coprime 7 → p ≤ 35) :
    ¬ d ∣ m := fun hdvd => by
  have := hred d hdvd h2 h3 h5 h7; omega

private def smallRelList : List ℕ :=
  [1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 19, 22, 23, 25, 26, 29, 31, 32, 35, 46, 63, 65, 68, 80, 140, 665, 728]

private theorem no_dvd_small_rel {d m : ℕ} (hd : 35 < d)
    (h2 : d.Coprime 2) (h3 : d.Coprime 3) (h5 : d.Coprime 5) (h7 : d.Coprime 7)
    (hm : m ∈ smallRelList) :
    ¬ d ∣ m := by
  have hcheck : ∀ m ∈ smallRelList,
      ∀ p ∈ List.range 729, p ∣ m → 35 < p → ¬(p.Coprime 2 ∧ p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 7) := by
    decide +kernel
  have hbounds : ∀ m ∈ smallRelList, 0 < m ∧ m ≤ 728 := by decide +kernel
  intro hdvd
  obtain ⟨hm_pos, hm_le⟩ := hbounds m hm
  have hd_le : d ≤ 728 := (Nat.le_of_dvd hm_pos hdvd).trans hm_le
  exact hcheck m hm d (List.mem_range.mpr (by omega)) hdvd hd ⟨h2, h3, h5, h7⟩

private theorem pow_injective_of_coprime {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) {k : ℕ} (hk0 : 0 < k) (hk7 : k ≤ 7) :
    Function.Injective (fun x : G => x ^ k) := by
  intro x y h
  change x ^ k = y ^ k at h
  have hdvd : orderOf (x / y) ∣ k := orderOf_dvd_of_pow_eq_one (by rw [div_pow, h, div_self'])
  have hcop := order_coprime_seven hsmall (x / y) hk0 hk7
  have hord := (Nat.gcd_eq_left hdvd).symm.trans hcop.gcd_eq_one
  exact div_eq_one.mp (orderOf_eq_one_iff.mp hord)

private theorem perm_fin6_has_cycle_2346 (π : Equiv.Perm (Fin 6)) (hfix : ∀ i, π i ≠ i) :
    ∃ i : Fin 6, (π^[2]) i = i ∨ (π^[3]) i = i ∨ (π^[4]) i = i ∨ (π^[6]) i = i := by
  by_contra! h
  have hne : ∀ (i : Fin 6), (π^[2]) i ≠ i ∧ (π^[3]) i ≠ i ∧ (π^[4]) i ≠ i ∧ (π^[6]) i ≠ i := h
  let orb : Fin 5 → Fin 6 := fun k => (π^[k.val]) 0
  have horb_inj : Function.Injective orb := by
    have hstep : ∀ i j : Fin 5, orb i = orb j → i < j → False := by
      intro i j hij hlt
      have hdiff : (π^[j.val - i.val]) ((π^[i.val]) 0) = (π^[i.val]) 0 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hij.symm
      have hcases : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨ j.val - i.val = 3 ∨ j.val - i.val = 4 := by
        have := i.isLt; have := j.isLt; omega
      rcases hcases with hd | hd | hd | hd
      · rw [hd, Function.iterate_one] at hdiff; exact hfix _ hdiff
      · rw [hd] at hdiff; exact (hne _).1 hdiff
      · rw [hd] at hdiff; exact (hne _).2.1 hdiff
      · rw [hd] at hdiff; exact (hne _).2.2.1 hdiff
    intro i j hij
    by_contra hneij
    rcases lt_or_gt_of_ne hneij with hlt | hlt
    · exact hstep i j hij hlt
    · exact hstep j i hij.symm hlt
  have h5 : (π^[5]) 0 = 0 := by
    by_contra h50
    have h6_inj : Function.Injective (fun k : Fin 6 => (π^[k.val]) 0) := by
      have hstep : ∀ i j : Fin 6, (π^[i.val]) 0 = (π^[j.val]) 0 → i < j → False := by
        intro i j hij hlt
        have hdiff : (π^[j.val - i.val]) ((π^[i.val]) 0) = (π^[i.val]) 0 := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact hij.symm
        have hcases : j.val - i.val = 1 ∨ j.val - i.val = 2 ∨ j.val - i.val = 3 ∨
            j.val - i.val = 4 ∨ j.val - i.val = 5 := by
          have := i.isLt; have := j.isLt; omega
        rcases hcases with hd | hd | hd | hd | hd
        · rw [hd, Function.iterate_one] at hdiff; exact hfix _ hdiff
        · rw [hd] at hdiff; exact (hne _).1 hdiff
        · rw [hd] at hdiff; exact (hne _).2.1 hdiff
        · rw [hd] at hdiff; exact (hne _).2.2.1 hdiff
        · have hi0 : i.val = 0 := by have := j.isLt; omega
          rw [hd, hi0, Function.iterate_zero_apply] at hdiff
          exact h50 hdiff
      intro i j hij
      by_contra hneij
      rcases lt_or_gt_of_ne hneij with hlt | hlt
      · exact hstep i j hij hlt
      · exact hstep j i hij.symm hlt
    have hsurj : Function.Surjective (fun k : Fin 6 => (π^[k.val]) 0) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨h6_inj, rfl⟩ |>.2
    obtain ⟨k, hk⟩ := hsurj ((π^[6]) 0)
    have hdiff : (π^[6 - k.val]) ((π^[k.val]) 0) = (π^[k.val]) 0 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel k.isLt.le]; exact hk.symm
    have hcases : 6 - k.val = 1 ∨ 6 - k.val = 2 ∨ 6 - k.val = 3 ∨
        6 - k.val = 4 ∨ 6 - k.val = 5 ∨ 6 - k.val = 6 := by
      have := k.isLt; omega
    rcases hcases with hd | hd | hd | hd | hd | hd
    · rw [hd, Function.iterate_one] at hdiff; exact hfix _ hdiff
    · rw [hd] at hdiff; exact (hne _).1 hdiff
    · rw [hd] at hdiff; exact (hne _).2.1 hdiff
    · rw [hd] at hdiff; exact (hne _).2.2.1 hdiff
    · have hk1 : k.val = 1 := by omega
      have h5' : (π^[5]) (π 0) = π 0 := by simpa [hk1, hd] using hdiff
      rw [← Function.iterate_succ_apply π 5 0, Function.iterate_succ_apply' π 5 0] at h5'
      exact h50 (π.injective h5')
    · rw [hd] at hdiff; exact (hne _).2.2.2 hdiff
  let S : Finset (Fin 6) := univ.image orb
  have hScard : S.card = 5 := by
    rw [card_image_of_injective _ horb_inj, card_univ, Fintype.card_fin]
  have hmiss : (univ \ S).card = 1 := by
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hScard]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hmiss
  have hu_not : u ∉ S := by
    have : u ∈ univ \ S := by rw [hu_eq]; exact mem_singleton_self u
    exact (mem_sdiff.mp this).2
  have hS_inv : ∀ x ∈ S, π x ∈ S := by
    intro x hx
    obtain ⟨k, _, rfl⟩ := mem_image.mp hx
    by_cases hk4 : k.val < 4
    · refine mem_image.mpr ⟨⟨k.val + 1, by omega⟩, mem_univ _, ?_⟩
      change (π^[k.val + 1]) 0 = π ((π^[k.val]) 0)
      exact Function.iterate_succ_apply' π k.val 0
    · have hk4' : k.val = 4 := by have := k.isLt; omega
      refine mem_image.mpr ⟨0, mem_univ _, ?_⟩
      change 0 = π ((π^[k.val]) 0)
      rw [← Function.iterate_succ_apply' π, hk4', h5]
  have hπu_not : π u ∉ S := by
    intro hmem
    have hinv_S : S.image π = S := by
      refine eq_of_subset_of_card_le (fun y hy => ?_) (by rw [card_image_of_injective _ π.injective])
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact hS_inv x hx
    rw [← hinv_S] at hmem
    obtain ⟨x, hx, hxe⟩ := mem_image.mp hmem
    exact hu_not (π.injective hxe ▸ hx)
  have hπu_in : π u ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _, hπu_not⟩
  rw [hu_eq, mem_singleton] at hπu_in
  exact hfix u hπu_in

/- Canonical 7 A-shapes and sound 2-phase DFS proving 2|A| + |B| + |C| <= 14 -/

private structure AShape where
  next : Fin 6 → Fin 7
  comp : Fin 6 → ℕ
  off : Fin 6 → ℕ
  bound : ℕ

private def shape6 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 5 | _ => 6
    comp := fun _ => 0
    off := fun i => i.val
    bound := 4 }

private def shape51 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4 | _ => 6
    comp := fun i => if i.val < 5 then 0 else 1
    off := fun i => if i.val < 5 then i.val else 0
    bound := 6 }

private def shape42 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | 4 => 5 | _ => 6
    comp := fun i => if i.val < 4 then 0 else 1
    off := fun i => if i.val < 4 then i.val else i.val - 4
    bound := 6 }

private def shape33 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 1 => 2 | 3 => 4 | 4 => 5 | _ => 6
    comp := fun i => if i.val < 3 then 0 else 1
    off := fun i => if i.val < 3 then i.val else i.val - 3
    bound := 6 }

private def shape411 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 6
    comp := fun i => if i.val < 4 then 0 else if i.val = 4 then 1 else 2
    off := fun i => if i.val < 4 then i.val else 0
    bound := 8 }

private def shape321 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 1 => 2 | 3 => 4 | _ => 6
    comp := fun i => if i.val < 3 then 0 else if i.val < 5 then 1 else 2
    off := fun i => if i.val < 3 then i.val else if i.val < 5 then i.val - 3 else 0
    bound := 8 }

private def shape222 : AShape :=
  { next := fun i => match i.val with | 0 => 1 | 2 => 3 | 4 => 5 | _ => 6
    comp := fun i => i.val / 2
    off := fun i => i.val % 2
    bound := 8 }

private def shapePrev (sh : AShape) (w : Fin 6) : Fin 7 :=
  match (List.finRange 6).find? (fun u => (sh.next u).val == w.val) with
  | some u => ⟨u.val, by omega⟩
  | none => 6

private def okBEdge (sh : AShape) (u w : Fin 6) : Bool :=
  u != w && (sh.next u).val != w.val && (sh.next w).val != u.val &&
  !(sh.comp u == sh.comp w && (sh.off u : ℤ) - 3 ≤ (sh.off w : ℤ) &&
    (sh.off w : ℤ) ≤ (sh.off u : ℤ) + 5)

private def okCEdge (sh : AShape) (u w : Fin 6) : Bool :=
  u != w && (sh.next u).val != w.val && (sh.next w).val != u.val &&
  !(sh.comp u == sh.comp w && (sh.off u : ℤ) - 4 ≤ (sh.off w : ℤ) &&
    (sh.off w : ℤ) ≤ (sh.off u : ℤ) + 4)

private def getF (l : List ℕ) (i : ℕ) : ℕ := l.getD i 6

private def bStep (bL : List ℕ) (x : ℕ) : ℕ :=
  if x < 6 then getF bL x else 6

private def validBFull (sh : AShape) (bL : List ℕ) : Bool :=
  (List.finRange 6).all (fun s =>
    let b1 := bStep bL s.val
    let b2 := bStep bL b1
    let b3 := bStep bL b2
    let b4 := bStep bL b3
    b1 != s.val && b2 != s.val && b3 != s.val && b4 != s.val &&
    (if h2 : b2 < 6 then
      !(sh.comp s == sh.comp ⟨b2, h2⟩ && (sh.off s : ℤ) - 2 ≤ (sh.off ⟨b2, h2⟩ : ℤ) &&
        (sh.off ⟨b2, h2⟩ : ℤ) ≤ (sh.off s : ℤ) + 3)
     else true) &&
    (if h3 : b3 < 6 then
      !(sh.comp s == sh.comp ⟨b3, h3⟩ && (sh.off s : ℤ) ≤ (sh.off ⟨b3, h3⟩ : ℤ) &&
        (sh.off ⟨b3, h3⟩ : ℤ) ≤ (sh.off s : ℤ) + 5)
     else true)) &&
  (List.finRange 6).all fun x =>
    if hv : (sh.next x).val < 6 then
      let v : Fin 6 := ⟨(sh.next x).val, hv⟩
      let bx := getF bL x.val
      let bv := getF bL v.val
      (if hbx : bx < 6 then
        let abx := (sh.next ⟨bx, hbx⟩).val
        (if abx < 6 then bv == abx else true) &&
        (if bv < 6 then abx == bv else true)
       else true) &&
      (if hbv : bv < 6 then
        let pbv := (shapePrev sh ⟨bv, hbv⟩).val
        if pbv < 6 then bx == pbv else true
       else true)
    else true

private def validCFull (sh : AShape) (bL cL : List ℕ) : Bool :=
  (List.finRange 6).all fun s =>
    let c1 := bStep cL s.val
    let c2 := bStep cL c1
    let c3 := bStep cL c2
    let c4 := bStep cL c3
    let bs := getF bL s.val
    let cbs := bStep cL bs
    let ccbs := bStep cL cbs
    c1 != s.val && c2 != s.val && c3 != s.val && c4 != s.val &&
    ccbs != s.val &&
    (if h2 : c2 < 6 then
      !(sh.comp s == sh.comp ⟨c2, h2⟩ && (sh.off s : ℤ) - 4 ≤ (sh.off ⟨c2, h2⟩ : ℤ) &&
        (sh.off ⟨c2, h2⟩ : ℤ) ≤ (sh.off s : ℤ) + 3)
     else true)

private def canPickC (sh : AShape) (bL accC : List ℕ) (u : Fin 6) (w : Fin 6) : Bool :=
  okCEdge sh u w &&
  !(w.val ∈ accC) &&
  getF bL u.val != w.val &&
  getF bL w.val != u.val &&
  (if w.val < u.val then getF accC (u.val - 1 - w.val) != u.val else true) &&
  (let pu := (shapePrev sh u).val; if pu < 6 then getF bL pu == w.val else true) &&
  (let aw := (sh.next w).val; if aw < 6 then getF bL u.val == aw else true) &&
  (let bu := getF bL u.val; if bu < 6 then (sh.next w).val == bu else true) &&
  (List.finRange 6).all fun x => if getF bL x.val == w.val then (sh.next x).val == u.val else true

private def checkC (sh : AShape) (bL : List ℕ) : ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, accC, cntB, cntC =>
    if cntB + cntC ≤ sh.bound then true else !(validCFull sh bL accC.reverse)
  | rem + 1, accC, cntB, cntC =>
    if cntB + cntC + (rem + 1) ≤ sh.bound then true
    else
      let uNat := 5 - rem
      if hu : uNat < 6 then
        let u : Fin 6 := ⟨uNat, hu⟩
        let pu := (shapePrev sh u).val
        let f1 : ℕ := if pu < 6 then getF bL pu else 6
        let bu := getF bL u.val
        let f2 : ℕ := if hbu : bu < 6 then (shapePrev sh ⟨bu, hbu⟩).val else 6
        if f1 < 6 && f2 < 6 && f1 != f2 then true
        else if hf : f1 < 6 then
          let w : Fin 6 := ⟨f1, hf⟩
          if canPickC sh bL accC u w then checkC sh bL rem (w.val :: accC) cntB (cntC + 1)
          else true
        else if hf2 : f2 < 6 then
          let w : Fin 6 := ⟨f2, hf2⟩
          if canPickC sh bL accC u w then checkC sh bL rem (w.val :: accC) cntB (cntC + 1)
          else true
        else
          checkC sh bL rem (6 :: accC) cntB cntC &&
          (List.finRange 6).all fun w =>
            if canPickC sh bL accC u w then checkC sh bL rem (w.val :: accC) cntB (cntC + 1)
            else true
      else true

private def checkB (sh : AShape) : ℕ → List ℕ → ℕ → Bool
  | 0, accB, cntB =>
    let bL := accB.reverse
    if validBFull sh bL then checkC sh bL 6 [] cntB 0 else true
  | rem + 1, accB, cntB =>
    let uNat := 5 - rem
    if hu : uNat < 6 then
      let u : Fin 6 := ⟨uNat, hu⟩
      checkB sh rem (6 :: accB) cntB &&
      (List.finRange 6).all fun w =>
        if okBEdge sh u w && !(w.val ∈ accB) &&
            (if w.val < u.val then getF accB (u.val - 1 - w.val) != u.val else true) then
          checkB sh rem (w.val :: accB) (cntB + 1)
        else true
    else true

set_option maxHeartbeats 1600000 in
private theorem dfs_shapes_6_51_42_33 :
    checkB shape6 6 [] 0 = true ∧
    checkB shape51 6 [] 0 = true ∧
    checkB shape42 6 [] 0 = true ∧
    checkB shape33 6 [] 0 = true := by
  decide +kernel

set_option maxHeartbeats 1600000 in
private theorem dfs_shapes_411_321_222 :
    checkB shape411 6 [] 0 = true ∧
    checkB shape321 6 [] 0 = true ∧
    checkB shape222 6 [] 0 = true := by
  decide +kernel

private def listOfFn6 (f : Fin 6 → ℕ) : List ℕ :=
  (List.finRange 6).map f

private def prefixRev (f : Fin 6 → ℕ) (k : ℕ) : List ℕ :=
  (List.range k).reverse.map fun i => if h : i < 6 then f ⟨i, h⟩ else 6

private def countBelow (f : Fin 6 → ℕ) (k : ℕ) : ℕ :=
  ((List.range k).filter fun i => if h : i < 6 then f ⟨i, h⟩ < 6 else false).length

private theorem getF_listOfFn6 (f : Fin 6 → ℕ) (i : Fin 6) :
    getF (listOfFn6 f) i.val = f i := by
  fin_cases i <;> rfl

private theorem prefixRev_six (f : Fin 6 → ℕ) :
    (prefixRev f 6).reverse = listOfFn6 f := by
  simp [prefixRev, listOfFn6, List.finRange, List.range_succ, List.range_zero]

private theorem prefixRev_succ (f : Fin 6 → ℕ) (u : Fin 6) :
    prefixRev f (u.val + 1) = f u :: prefixRev f u.val := by
  simp [prefixRev, List.range_succ, u.isLt]

private theorem countBelow_succ (f : Fin 6 → ℕ) (u : Fin 6) :
    countBelow f (u.val + 1) = countBelow f u.val + if f u < 6 then 1 else 0 := by
  simp only [countBelow, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
    List.length_append, u.isLt, ↓reduceDIte, Fin.eta]
  split_ifs <;> simp_all

private theorem mem_prefixRev_iff (f : Fin 6 → ℕ) (k : ℕ) (hk : k ≤ 6) (v : ℕ) :
    v ∈ prefixRev f k ↔ ∃ i : Fin 6, i.val < k ∧ f i = v := by
  simp only [prefixRev, List.mem_map, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi6 : i < 6 := by omega
    exact ⟨⟨i, hi6⟩, hi, by simp [hi6]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.val, hi, by simp [i.isLt]⟩

private theorem getF_prefixRev (f : Fin 6 → ℕ) (u w : Fin 6) (hw : w.val < u.val) :
    getF (prefixRev f u.val) (u.val - 1 - w.val) = f w := by
  have hu6 := u.isLt
  have hlen : (prefixRev f u.val).length = u.val := by simp [prefixRev]
  have hidx : u.val - 1 - w.val < (prefixRev f u.val).length := by omega
  rw [getF, List.getD_eq_getElem _ _ hidx]
  simp only [prefixRev, List.getElem_map, List.getElem_reverse, List.length_range,
    List.getElem_range]
  have heq : u.val - 1 - (u.val - 1 - w.val) = w.val := by omega
  simp [heq, w.isLt]

private structure ValidABC (sh : AShape) (B C : Fin 6 → ℕ) : Prop where
  b_le6 : ∀ u, B u ≤ 6
  c_le6 : ∀ u, C u ≤ 6
  b_inj : ∀ u v, B u < 6 → B u = B v → u = v
  c_inj : ∀ u v, C u < 6 → C u = C v → u = v
  b_asym : ∀ u v : Fin 6, B u = v.val → B v ≠ u.val
  c_asym : ∀ u v : Fin 6, C u = v.val → C v ≠ u.val
  b_edge : ∀ u (w : Fin 6), B u = w.val → okBEdge sh u w = true
  c_edge : ∀ u (w : Fin 6), C u = w.val → okCEdge sh u w = true
  bc_disj : ∀ u (w : Fin 6), C u = w.val → B u ≠ w.val ∧ B w ≠ u.val
  t1 : ∀ (u v w : Fin 6), (sh.next u).val = v.val → B u = w.val → C v = w.val
  t2 : ∀ (u v w : Fin 6), (sh.next u).val = v.val → C v = w.val → B u = w.val
  t3 : ∀ (u v w : Fin 6), B u = w.val → C v = w.val → (sh.next u).val = v.val
  t4 : ∀ (v w z : Fin 6), C v = w.val → (sh.next w).val = z.val → B v = z.val
  t5 : ∀ (v w z : Fin 6), B v = z.val → (sh.next w).val = z.val → C v = w.val
  t6 : ∀ (v w z : Fin 6), B v = z.val → C v = w.val → (sh.next w).val = z.val
  b_full : validBFull sh (listOfFn6 B) = true
  c_full : validCFull sh (listOfFn6 B) (listOfFn6 C) = true

private theorem shapePrev_spec (sh : AShape)
    (hA_inj : ∀ u₁ u₂ : Fin 6, (sh.next u₁).val < 6 → sh.next u₁ = sh.next u₂ → u₁ = u₂)
    (u w : Fin 6) :
    (shapePrev sh w).val = u.val ↔ (sh.next u).val = w.val := by
  unfold shapePrev
  cases hf : (List.finRange 6).find? (fun x => (sh.next x).val == w.val) with
  | none =>
    dsimp only
    constructor
    · intro h; omega
    · intro h
      have hnone := List.find?_eq_none.mp hf u (List.mem_finRange u)
      simp [h] at hnone
  | some x =>
    have hx : (sh.next x).val = w.val := by
      simpa using List.find?_some hf
    dsimp only
    constructor
    · intro h; rw [← Fin.ext h]; exact hx
    · intro h
      have hx_eq : x = u := hA_inj x u (by omega) (Fin.ext (hx.trans h.symm))
      rw [hx_eq]

private theorem checkC_sound (sh : AShape)
    (hA_inj : ∀ u₁ u₂ : Fin 6, (sh.next u₁).val < 6 → sh.next u₁ = sh.next u₂ → u₁ = u₂)
    (B C : Fin 6 → ℕ) (hv : ValidABC sh B C) :
    ∀ rem : ℕ, rem ≤ 6 →
      checkC sh (listOfFn6 B) rem (prefixRev C (6 - rem)) (countBelow B 6) (countBelow C (6 - rem)) = true →
      countBelow B 6 + countBelow C 6 ≤ sh.bound := by
  intro rem
  induction rem with
  | zero =>
    intro _ hchk
    simp only [Nat.sub_zero, checkC, prefixRev_six] at hchk
    by_contra hgt
    have hnot : ¬ countBelow B 6 + countBelow C 6 ≤ sh.bound := hgt
    rw [if_neg hnot, hv.c_full] at hchk
    simp at hchk
  | succ rem ih =>
    intro hrem hchk
    have hu_lt : 5 - rem < 6 := by omega
    have hu_eq : 6 - (rem + 1) = 5 - rem := by omega
    have hsucc : 6 - rem = (5 - rem) + 1 := by omega
    let u : Fin 6 := ⟨5 - rem, hu_lt⟩
    rw [hu_eq] at hchk
    simp only [checkC] at hchk
    by_cases hpr : countBelow B 6 + countBelow C (5 - rem) + (rem + 1) ≤ sh.bound
    · have hle : countBelow C 6 ≤ countBelow C (5 - rem) + (rem + 1) := by
        have hstep : ∀ k, countBelow C (k + 1) ≤ countBelow C k + 1 := by
          intro k; by_cases hk : k < 6
          · have := countBelow_succ C ⟨k, hk⟩; dsimp at this; split_ifs at this <;> omega
          · simp [countBelow, List.range_succ, hk]
        have hiter : ∀ m k, countBelow C (k + m) ≤ countBelow C k + m := by
          intro m; induction m with
          | zero => intro k; simp
          | succ m ihm =>
            intro k
            have := hstep (k + m); have := ihm k
            rw [← Nat.add_assoc]; omega
        have := hiter (rem + 1) (5 - rem)
        rw [show (5 - rem) + (rem + 1) = 6 by omega] at this
        exact this
      omega
    rw [if_neg hpr, dif_pos hu_lt] at hchk
    have hcan : ∀ w : Fin 6, C u = w.val →
        canPickC sh (listOfFn6 B) (prefixRev C u.val) u w = true := by
      intro w hw
      have h1 : okCEdge sh u w = true := hv.c_edge u w hw
      have h2 : ¬ (w.val ∈ prefixRev C u.val) := by
        rw [mem_prefixRev_iff C u.val (by omega)]
        rintro ⟨i, hi, hci⟩
        have heq := hv.c_inj i u (by omega) (hci.trans hw.symm)
        omega
      have h3 : getF (listOfFn6 B) u.val ≠ w.val := by
        rw [getF_listOfFn6]; exact (hv.bc_disj u w hw).1
      have h4 : getF (listOfFn6 B) w.val ≠ u.val := by
        rw [getF_listOfFn6]; exact (hv.bc_disj u w hw).2
      have h5 : (if w.val < u.val then getF (prefixRev C u.val) (u.val - 1 - w.val) != u.val else true) = true := by
        split_ifs with hlt
        · rw [getF_prefixRev C u w hlt, bne_iff_ne]; exact hv.c_asym u w hw
        · rfl
      have h6 : (let pu := (shapePrev sh u).val; if pu < 6 then getF (listOfFn6 B) pu == w.val else true) = true := by
        dsimp only; split_ifs with hpu
        · rw [getF_listOfFn6 B ⟨(shapePrev sh u).val, hpu⟩, beq_iff_eq]
          have hax : (sh.next ⟨(shapePrev sh u).val, hpu⟩).val = u.val :=
            (shapePrev_spec sh hA_inj ⟨(shapePrev sh u).val, hpu⟩ u).mp rfl
          exact hv.t2 ⟨(shapePrev sh u).val, hpu⟩ u w hax hw
        · rfl
      have h7 : (let aw := (sh.next w).val; if aw < 6 then getF (listOfFn6 B) u.val == aw else true) = true := by
        dsimp only; split_ifs with haw
        · rw [getF_listOfFn6 B u, beq_iff_eq]
          exact hv.t4 u w ⟨(sh.next w).val, haw⟩ hw rfl
        · rfl
      have h8 : (let bu := getF (listOfFn6 B) u.val; if bu < 6 then (sh.next w).val == bu else true) = true := by
        dsimp only; split_ifs with hbu
        · rw [getF_listOfFn6 B u] at hbu ⊢
          rw [beq_iff_eq]
          exact hv.t6 u w ⟨B u, hbu⟩ rfl hw
        · rfl
      have h9 : ((List.finRange 6).all fun x =>
          if getF (listOfFn6 B) x.val == w.val then (sh.next x).val == u.val else true) = true := by
        rw [List.all_eq_true]
        intro x _
        rw [getF_listOfFn6 B x]
        split_ifs with hbx
        · rw [beq_iff_eq] at hbx ⊢
          exact hv.t3 x u w hbx hw
        · rfl
      have h2' : (!decide (w.val ∈ prefixRev C u.val)) = true := by simp [h2]
      have h3' : (getF (listOfFn6 B) u.val != w.val) = true := bne_iff_ne.mpr h3
      have h4' : (getF (listOfFn6 B) w.val != u.val) = true := bne_iff_ne.mpr h4
      simp only [canPickC, h1, h2', h3', h4', h5, h6, h7, h8, h9, Bool.and_true]
    -- Check forced f1, f2 values!
    let pu := (shapePrev sh u).val
    let f1 : ℕ := if pu < 6 then getF (listOfFn6 B) pu else 6
    let bu := getF (listOfFn6 B) u.val
    let f2 : ℕ := if hbu : bu < 6 then (shapePrev sh ⟨bu, hbu⟩).val else 6
    have hf1_spec : f1 < 6 → C u = f1 := by
      intro hf1
      have hpu : pu < 6 := by
        by_contra h; simp [f1, h] at hf1
      have hBpu : B ⟨pu, hpu⟩ = f1 := by
        dsimp [f1]; rw [if_pos hpu, ← getF_listOfFn6 B ⟨pu, hpu⟩]
      have hnext : (sh.next ⟨pu, hpu⟩).val = u.val :=
        (shapePrev_spec sh hA_inj ⟨pu, hpu⟩ u).mp rfl
      exact hv.t1 ⟨pu, hpu⟩ u ⟨f1, hf1⟩ hnext hBpu
    have hf2_spec : f2 < 6 → C u = f2 := by
      intro hf2
      have hbu : bu < 6 := by
        by_contra h; simp [f2, h] at hf2
      have hBu : B u = bu := (getF_listOfFn6 B u).symm
      have hnext : (sh.next ⟨f2, hf2⟩).val = bu :=
        (shapePrev_spec sh hA_inj ⟨f2, hf2⟩ ⟨bu, hbu⟩).mp (by dsimp [f2]; rw [dif_pos hbu])
      exact hv.t5 u ⟨f2, hf2⟩ ⟨bu, hbu⟩ hBu hnext
    have hnot_conf : ¬ (f1 < 6 ∧ f2 < 6 ∧ f1 ≠ f2) := by
      rintro ⟨h1, h2, hne⟩; exact hne ((hf1_spec h1).symm.trans (hf2_spec h2))
    have hcond_f : (decide (f1 < 6) && decide (f2 < 6) && (f1 != f2)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]
      by_cases h1 : f1 < 6
      · by_cases h2 : f2 < 6
        · right; by_contra hne; exact hnot_conf ⟨h1, h2, hne⟩
        · left; right; exact h2
      · left; left; exact h1
    change (if (decide (f1 < 6) && decide (f2 < 6) && (f1 != f2)) = true then true
      else if hf : f1 < 6 then
        let w : Fin 6 := ⟨f1, hf⟩
        if canPickC sh (listOfFn6 B) (prefixRev C u.val) u w then
          checkC sh (listOfFn6 B) rem (w.val :: prefixRev C u.val) (countBelow B 6)
            (countBelow C u.val + 1)
        else true
      else if hf2 : f2 < 6 then
        let w : Fin 6 := ⟨f2, hf2⟩
        if canPickC sh (listOfFn6 B) (prefixRev C u.val) u w then
          checkC sh (listOfFn6 B) rem (w.val :: prefixRev C u.val) (countBelow B 6)
            (countBelow C u.val + 1)
        else true
      else
        checkC sh (listOfFn6 B) rem (6 :: prefixRev C u.val) (countBelow B 6) (countBelow C u.val) &&
        (List.finRange 6).all fun w =>
          if canPickC sh (listOfFn6 B) (prefixRev C u.val) u w then
            checkC sh (listOfFn6 B) rem (w.val :: prefixRev C u.val) (countBelow B 6)
              (countBelow C u.val + 1)
          else true) = true at hchk
    rw [hcond_f] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hf1 : f1 < 6
    · rw [dif_pos hf1] at hchk
      have hCu : C u = f1 := hf1_spec hf1
      have hcp := hcan ⟨f1, hf1⟩ hCu
      rw [if_pos hcp] at hchk
      have hstep_pr : prefixRev C (6 - rem) = f1 :: prefixRev C u.val := by
        rw [hsucc, prefixRev_succ C u, hCu]
      have hstep_cnt : countBelow C (6 - rem) = countBelow C u.val + 1 := by
        rw [hsucc, countBelow_succ C u, hCu, if_pos hf1]
      exact ih (by omega) (by rw [hstep_pr, hstep_cnt]; exact hchk)
    · rw [dif_neg hf1] at hchk
      by_cases hf2 : f2 < 6
      · rw [dif_pos hf2] at hchk
        have hCu : C u = f2 := hf2_spec hf2
        have hcp := hcan ⟨f2, hf2⟩ hCu
        rw [if_pos hcp] at hchk
        have hstep_pr : prefixRev C (6 - rem) = f2 :: prefixRev C u.val := by
          rw [hsucc, prefixRev_succ C u, hCu]
        have hstep_cnt : countBelow C (6 - rem) = countBelow C u.val + 1 := by
          rw [hsucc, countBelow_succ C u, hCu, if_pos hf2]
        exact ih (by omega) (by rw [hstep_pr, hstep_cnt]; exact hchk)
      · rw [dif_neg hf2, Bool.and_eq_true, List.all_eq_true] at hchk
        by_cases hCu6 : C u < 6
        · let w : Fin 6 := ⟨C u, hCu6⟩
          have hw_chk := hchk.2 w (List.mem_finRange w)
          rw [if_pos (hcan w rfl)] at hw_chk
          have hstep_pr : prefixRev C (6 - rem) = w.val :: prefixRev C u.val := by
            rw [hsucc, prefixRev_succ C u]
          have hstep_cnt : countBelow C (6 - rem) = countBelow C u.val + 1 := by
            rw [hsucc, countBelow_succ C u, if_pos hCu6]
          exact ih (by omega) (by rw [hstep_pr, hstep_cnt]; exact hw_chk)
        · have hCu_eq : C u = 6 := by have := hv.c_le6 u; omega
          have hstep_pr : prefixRev C (6 - rem) = 6 :: prefixRev C u.val := by
            rw [hsucc, prefixRev_succ C u, hCu_eq]
          have hstep_cnt : countBelow C (6 - rem) = countBelow C u.val := by
            rw [hsucc, countBelow_succ C u, if_neg hCu6, add_zero]
          exact ih (by omega) (by rw [hstep_pr, hstep_cnt]; exact hchk.1)

private theorem checkB_sound (sh : AShape)
    (hA_inj : ∀ u₁ u₂ : Fin 6, (sh.next u₁).val < 6 → sh.next u₁ = sh.next u₂ → u₁ = u₂)
    (B C : Fin 6 → ℕ) (hv : ValidABC sh B C) :
    ∀ rem : ℕ, rem ≤ 6 →
      checkB sh rem (prefixRev B (6 - rem)) (countBelow B (6 - rem)) = true →
      countBelow B 6 + countBelow C 6 ≤ sh.bound := by
  intro rem
  induction rem with
  | zero =>
    intro _ hchk
    simp only [Nat.sub_zero, checkB, prefixRev_six, hv.b_full, ↓reduceIte] at hchk
    exact checkC_sound sh hA_inj B C hv 6 le_rfl (by simpa [prefixRev, countBelow] using hchk)
  | succ rem ih =>
    intro hrem hchk
    have hu_lt : 5 - rem < 6 := by omega
    have hu_eq : 6 - (rem + 1) = 5 - rem := by omega
    have hsucc : 6 - rem = (5 - rem) + 1 := by omega
    let u : Fin 6 := ⟨5 - rem, hu_lt⟩
    rw [hu_eq] at hchk
    simp only [checkB, dif_pos hu_lt] at hchk
    rw [Bool.and_eq_true, List.all_eq_true] at hchk
    by_cases hBu6 : B u < 6
    · let w : Fin 6 := ⟨B u, hBu6⟩
      have hw_chk := hchk.2 w (List.mem_finRange w)
      have h1 : okBEdge sh u w = true := hv.b_edge u w rfl
      have h2 : ¬ (w.val ∈ prefixRev B u.val) := by
        rw [mem_prefixRev_iff B u.val (by omega)]
        rintro ⟨i, hi, hbi⟩
        have heq := hv.b_inj i u (by omega) hbi
        omega
      have h3 : (if w.val < u.val then getF (prefixRev B u.val) (u.val - 1 - w.val) != u.val else true) = true := by
        split_ifs with hlt
        · rw [getF_prefixRev B u w hlt, bne_iff_ne]; exact hv.b_asym u w rfl
        · rfl
      have h2' : (!decide (w.val ∈ prefixRev B u.val)) = true := by simp [h2]
      have hcond : (okBEdge sh u w && !decide (w.val ∈ prefixRev B u.val) &&
          (if w.val < u.val then getF (prefixRev B u.val) (u.val - 1 - w.val) != u.val else true)) = true := by
        rw [h1, h2', h3]; rfl
      change (if (okBEdge sh u w && !decide (w.val ∈ prefixRev B u.val) &&
          (if w.val < u.val then getF (prefixRev B u.val) (u.val - 1 - w.val) != u.val else true)) = true
          then checkB sh rem (w.val :: prefixRev B u.val) (countBelow B u.val + 1) else true) = true at hw_chk
      rw [if_pos hcond] at hw_chk
      have hstep_pr : prefixRev B (6 - rem) = w.val :: prefixRev B u.val := by
        rw [hsucc, prefixRev_succ B u]
      have hstep_cnt : countBelow B (6 - rem) = countBelow B u.val + 1 := by
        rw [hsucc, countBelow_succ B u, if_pos hBu6]
      exact ih (by omega) (by rw [hstep_pr, hstep_cnt]; exact hw_chk)
    · have hBu_eq : B u = 6 := by have := hv.b_le6 u; omega
      have hstep_pr : prefixRev B (6 - rem) = 6 :: prefixRev B u.val := by
        rw [hsucc, prefixRev_succ B u, hBu_eq]
      have hstep_cnt : countBelow B (6 - rem) = countBelow B u.val := by
        rw [hsucc, countBelow_succ B u, if_neg hBu6, add_zero]
      exact ih (by omega) (by rw [hstep_pr, hstep_cnt]; exact hchk.1)

/- Path decomposition of an acyclic partial injection on Fin 6 with >= 3 edges -/

private def pathOf (nextA : Fin 6 → Option (Fin 6)) : ℕ → Fin 6 → List (Fin 6)
  | 0, _ => []
  | k + 1, x => x :: match nextA x with | none => [] | some y => pathOf nextA k y

set_option maxHeartbeats 800000 in
private theorem exists_perm_to_shape (nextA : Fin 6 → Option (Fin 6))
    (hinj : ∀ u₁ u₂ v, nextA u₁ = some v → nextA u₂ = some v → u₁ = u₂)
    (hacyc : ∀ x : Fin 6, ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ((fun o => o.bind nextA)^[k]) (some x) ≠ some x)
    (hge3 : 3 ≤ ((univ : Finset (Fin 6)).filter fun i => (nextA i).isSome).card) :
    ∃ (sh : AShape) (σ : Equiv.Perm (Fin 6)),
      (sh = shape6 ∨ sh = shape51 ∨ sh = shape42 ∨ sh = shape33 ∨
       sh = shape411 ∨ sh = shape321 ∨ sh = shape222) ∧
      (∀ i j : Fin 6, (sh.next i).val = j.val ↔ nextA (σ i) = some (σ j)) ∧
      ((univ : Finset (Fin 6)).filter fun i => (nextA i).isSome).card * 2 + sh.bound = 14 := by
  classical
  -- Step 1: count starts (in-degree 0)
  let starts : Finset (Fin 6) := univ.filter fun i => ∀ j, nextA j ≠ some i
  have hstarts_card : starts.card + ((univ : Finset (Fin 6)).filter fun i => (nextA i).isSome).card = 6 := by
    let hasPrev : Finset (Fin 6) := univ.filter fun i => ∃ j, nextA j = some i
    let hasNext : Finset (Fin 6) := univ.filter fun i => (nextA i).isSome
    have hdisj : Disjoint starts hasPrev := by
      rw [Finset.disjoint_left]; intro i h1 h2
      obtain ⟨j, hj⟩ := (mem_filter.mp h2).2
      exact (mem_filter.mp h1).2 j hj
    have hunion : starts ∪ hasPrev = univ := by
      ext i; simp only [starts, hasPrev, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : ∃ j, nextA j = some i
      · exact Or.inr h
      · push Not at h; exact Or.inl h
    have hbij : hasPrev.card = hasNext.card := by
      refine Finset.card_bij (fun i hi => ((mem_filter.mp hi).2).choose) ?_ ?_ ?_
      · intro i hi
        have hspec := ((mem_filter.mp hi).2).choose_spec
        exact mem_filter.mpr ⟨mem_univ _, by simp [hspec]⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 := ((mem_filter.mp hi₁).2).choose_spec
        have h2 := ((mem_filter.mp hi₂).2).choose_spec
        rw [h] at h1
        exact Option.some.inj (h1.symm.trans h2)
      · intro j hj
        have hsome := (mem_filter.mp hj).2
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
        have hi_mem : i ∈ hasPrev := mem_filter.mpr ⟨mem_univ _, ⟨j, hi⟩⟩
        refine ⟨i, hi_mem, hinj _ _ _ ((mem_filter.mp hi_mem).2).choose_spec hi⟩
    rw [← hbij, ← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  -- Step 2: every element reaches a unique start backwards, and pathOf nextA 6 s walks the whole component!
  let step : Option (Fin 6) → Option (Fin 6) := fun o => o.bind nextA
  have hstep_none : ∀ k, (step^[k]) none = none := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hstep_stop : ∀ x : Fin 6, (step^[6]) (some x) = none := by
    intro x
    by_contra hne
    have hvalid : ∀ k : Fin 7, ((step^[k.val]) (some x)).isSome := by
      intro k
      by_contra hno
      have hnone : (step^[k.val]) (some x) = none := Option.not_isSome_iff_eq_none.mp hno
      have h6 : (step^[6]) (some x) = none := by
        have h6eq : (step^[6]) (some x) = (step^[(6 - k.val) + k.val]) (some x) :=
          congrArg (fun n => (step^[n]) (some x)) (by have := k.isLt; omega)
        rw [h6eq, Function.iterate_add_apply, hnone, hstep_none]
      exact hne h6
    let g : Fin 7 → Fin 6 := fun k => ((step^[k.val]) (some x)).get (hvalid k)
    have hnotinj : ¬ Function.Injective g := by
      intro hinjg
      have := Fintype.card_le_of_injective g hinjg
      simp at this
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨i, j, hij, hneij⟩ := hnotinj
    have hcyc_of_lt : ∀ i j : Fin 7, g i = g j → i < j → False := by
      intro i j hij hlt
      have hgi : (step^[i.val]) (some x) = some (g i) := (Option.some_get _).symm
      have hgj : (step^[j.val]) (some x) = some (g j) := (Option.some_get _).symm
      have hcyc : (step^[j.val - i.val]) (some (g i)) = some (g i) := by
        calc
          (step^[j.val - i.val]) (some (g i)) = (step^[j.val - i.val]) ((step^[i.val]) (some x)) := by
            rw [hgi]
          _ = (step^[j.val]) (some x) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
          _ = some (g j) := hgj
          _ = some (g i) := by rw [hij]
      exact hacyc (g i) (j.val - i.val) (by omega) (by have := j.isLt; omega) hcyc
    rcases lt_or_gt_of_ne hneij with hlt | hlt
    · exact hcyc_of_lt i j hij hlt
    · exact hcyc_of_lt j i hij.symm hlt
  have hpath_mem : ∀ (k : ℕ) (s x : Fin 6),
      x ∈ pathOf nextA k s ↔ ∃ m < k, (step^[m]) (some s) = some x := by
    intro k
    induction k with
    | zero => intro s x; simp [pathOf]
    | succ k ih =>
      intro s x
      simp only [pathOf, List.mem_cons]
      cases hns : nextA s with
      | none =>
        simp only [List.not_mem_nil, or_false]
        constructor
        · rintro rfl; exact ⟨0, Nat.succ_pos _, rfl⟩
        · rintro ⟨m, _, hm⟩
          cases m with
          | zero => exact (Option.some.inj hm).symm
          | succ m =>
            rw [Function.iterate_succ_apply] at hm
            change (step^[m]) (nextA s) = some x at hm
            rw [hns, hstep_none] at hm
            simp at hm
      | some y =>
        rw [ih y x]
        constructor
        · rintro (rfl | ⟨m, hm, hsm⟩)
          · exact ⟨0, Nat.succ_pos _, rfl⟩
          · refine ⟨m + 1, by omega, ?_⟩
            rw [Function.iterate_succ_apply]; change (step^[m]) (nextA s) = some x; rwa [hns]
        · rintro ⟨m, hm, hsm⟩
          cases m with
          | zero => exact Or.inl (Option.some.inj hsm).symm
          | succ m =>
            right
            rw [Function.iterate_succ_apply] at hsm
            change (step^[m]) (nextA s) = some x at hsm
            rw [hns] at hsm
            exact ⟨m, by omega, hsm⟩
  have hpath_len : ∀ k s, (pathOf nextA k s).length ≤ k := by
    intro k; induction k with
    | zero => intro s; simp [pathOf]
    | succ k ih =>
      intro s; simp only [pathOf, List.length_cons]
      cases hns : nextA s with
      | none => simp
      | some y => dsimp only; have := ih y; omega
  have hpath_nodup : ∀ k s, k ≤ 6 → (pathOf nextA k s).Nodup := by
    intro k
    induction k with
    | zero => intro s _; simp [pathOf]
    | succ k ih =>
      intro s hk
      simp only [pathOf]
      cases hns : nextA s with
      | none => simp
      | some y =>
        rw [List.nodup_cons]
        refine ⟨?_, ih y (by omega)⟩
        intro hs_in
        obtain ⟨m, hm, hsm⟩ := (hpath_mem k y s).mp hs_in
        have hcyc : (step^[m + 1]) (some s) = some s := by
          rw [Function.iterate_succ_apply]; change (step^[m]) (nextA s) = some s; rwa [hns]
        exact hacyc s (m + 1) (by omega) (by omega) hcyc
  have hpath_get : ∀ (k : ℕ) (s : Fin 6) (m : ℕ) (hm : m < (pathOf nextA k s).length),
      (step^[m]) (some s) = some ((pathOf nextA k s)[m]) := by
    intro k
    induction k with
    | zero => intro s m hm; simp [pathOf] at hm
    | succ k ih =>
      intro s m hm
      cases m with
      | zero => simp [pathOf]
      | succ m =>
        have hstep : ∀ (opt : Option (Fin 6)), nextA s = opt →
            let l : List (Fin 6) := s :: match opt with | none => [] | some y => pathOf nextA k y
            ∀ hm' : m + 1 < l.length,
            (step^[m + 1]) (some s) = some (l[m + 1]'hm') := by
          rintro (_ | y) hns
          · dsimp only; intro hm'; simp at hm'
          · dsimp only; intro hm'
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hm'
            rw [Function.iterate_succ_apply]
            change (step^[m]) (nextA s) = _
            rw [hns]
            exact ih y m hm'
        exact hstep (nextA s) rfl hm
  have hpath_next : ∀ (k : ℕ) (s : Fin 6) (m : ℕ) (hm : m + 1 < (pathOf nextA k s).length),
      nextA ((pathOf nextA k s)[m]) = some ((pathOf nextA k s)[m + 1]) := by
    intro k s m hm
    have h1 := hpath_get k s m (by omega)
    have h2 := hpath_get k s (m + 1) hm
    rw [Function.iterate_succ_apply', h1] at h2
    exact h2
  have hpath_end : ∀ (s : Fin 6) (m : ℕ) (hm : m < (pathOf nextA 6 s).length),
      m + 1 = (pathOf nextA 6 s).length → nextA ((pathOf nextA 6 s)[m]'hm) = none := by
    intro s m hm hm1
    by_cases h6 : (pathOf nextA 6 s).length = 6
    · have hm5 : m = 5 := by omega
      subst hm5
      have hget := hpath_get 6 s 5 hm
      have hst : step ((step^[5]) (some s)) = none := by
        simpa only [Function.iterate_succ_apply'] using hstep_stop s
      simpa [hget, step] using hst
    · have hlt6 : (pathOf nextA 6 s).length < 6 := by have := hpath_len 6 s; omega
      have hlast_none : ∀ (k : ℕ) (s : Fin 6) (m : ℕ) (hm : m < (pathOf nextA k s).length),
          (pathOf nextA k s).length < k → m + 1 = (pathOf nextA k s).length →
          nextA ((pathOf nextA k s)[m]'hm) = none := by
        intro k
        induction k with
        | zero => intro s m hm; simp [pathOf] at hm
        | succ k ih =>
          intro s m hm hlt hm1
          have hstep : ∀ (opt : Option (Fin 6)), nextA s = opt →
              let l : List (Fin 6) := s :: match opt with | none => [] | some y => pathOf nextA k y
              ∀ hm' : m < l.length, l.length < k + 1 → m + 1 = l.length →
              nextA (l[m]'hm') = none := by
            rintro (_ | y) hns
            · dsimp only; intro hm' _ hm1'
              have hm0 : m = 0 := by simp at hm1'; omega
              subst hm0; simpa using hns
            · dsimp only; intro hm' hlt' hm1'
              simp only [List.length_cons] at hm' hlt' hm1'
              cases m with
              | zero =>
                cases k with
                | zero => omega
                | succ k' => simp [pathOf] at hm1'
              | succ m' =>
                exact ih y m' (by omega) (by omega) (by omega)
          exact hstep (nextA s) rfl hm hlt hm1
      exact hlast_none 6 s m hm hlt6 hm1
  have hreach_start : ∀ x : Fin 6, ∃ s ∈ starts, x ∈ pathOf nextA 6 s := by
    let prev : Fin 6 → Option (Fin 6) := fun i =>
      if h : ∃ j, nextA j = some i then some h.choose else none
    have hprev_spec : ∀ i j, prev i = some j → nextA j = some i := by
      intro i j h
      by_cases hex : ∃ k, nextA k = some i
      · simp only [prev, dif_pos hex, Option.some.injEq] at h
        rw [← h]; exact hex.choose_spec
      · simp [prev, hex] at h
    have hprev_none : ∀ i, prev i = none → i ∈ starts := by
      intro i h
      by_cases hex : ∃ k, nextA k = some i
      · simp [prev, hex] at h
      · push Not at hex; exact mem_filter.mpr ⟨mem_univ _, hex⟩
    have hwalk : ∀ (m : ℕ) (x : Fin 6),
        (∃ s ∈ starts, ∃ k ≤ m, (step^[k]) (some s) = some x) ∨
        (∃ y : Fin 6, (step^[m]) (some y) = some x) := by
      intro m
      induction m with
      | zero => intro x; exact Or.inr ⟨x, rfl⟩
      | succ m ih =>
        intro x
        rcases ih x with ⟨s, hs, k, hk, hsk⟩ | ⟨y, hy⟩
        · exact Or.inl ⟨s, hs, k, by omega, hsk⟩
        · cases hp : prev y with
          | none => exact Or.inl ⟨y, hprev_none y hp, m, by omega, hy⟩
          | some z =>
            right
            refine ⟨z, ?_⟩
            rw [Function.iterate_succ_apply]
            change (step^[m]) (nextA z) = some x
            rw [hprev_spec y z hp]; exact hy
    intro x
    rcases hwalk 6 x with ⟨s, hs, k, hk, hsk⟩ | ⟨y, hy⟩
    · have hk6 : k < 6 := by
        by_contra hge
        have hk' : k = 6 := by omega
        rw [hk', hstep_stop s] at hsk; simp at hsk
      exact ⟨s, hs, (hpath_mem 6 s x).mpr ⟨k, hk6, hsk⟩⟩
    · rw [hstep_stop y] at hy; simp at hy
  have hpath_disj : ∀ s₁ ∈ starts, ∀ s₂ ∈ starts, s₁ ≠ s₂ →
      ∀ x, x ∈ pathOf nextA 6 s₁ → x ∉ pathOf nextA 6 s₂ := by
    intro s₁ hs₁ s₂ hs₂ hne x hx1 hx2
    obtain ⟨m₁, _, hm₁⟩ := (hpath_mem 6 s₁ x).mp hx1
    obtain ⟨m₂, _, hm₂⟩ := (hpath_mem 6 s₂ x).mp hx2
    have hback : ∀ (a b : ℕ) (u v : Fin 6), u ∈ starts → v ∈ starts →
        (step^[a]) (some u) = (step^[b]) (some v) → ((step^[a]) (some u)).isSome → u = v := by
      intro a
      induction a with
      | zero =>
        intro b u v hu hv heq _
        cases b with
        | zero => exact Option.some.inj heq
        | succ b =>
          rw [Function.iterate_succ_apply'] at heq
          cases hprev : (step^[b]) (some v) with
          | none => rw [hprev] at heq; simp [step] at heq
          | some w =>
            rw [hprev] at heq
            exact ((mem_filter.mp hu).2 w heq.symm).elim
      | succ a iha =>
        intro b u v hu hv heq hsome
        cases b with
        | zero =>
          rw [Function.iterate_succ_apply'] at heq
          cases hprev : (step^[a]) (some u) with
          | none => rw [hprev] at heq; simp [step] at heq
          | some w =>
            rw [hprev] at heq
            exact ((mem_filter.mp hv).2 w heq).elim
        | succ b =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
          rw [Function.iterate_succ_apply'] at hsome
          cases hu' : (step^[a]) (some u) with
          | none => rw [hu'] at hsome; simp [step] at hsome
          | some wu =>
            cases hv' : (step^[b]) (some v) with
            | none =>
              rw [hu', hv'] at heq; rw [hu'] at hsome
              simp [step] at heq hsome; rw [heq] at hsome; simp at hsome
            | some wv =>
              rw [hu', hv'] at heq; rw [hu'] at hsome
              have hres := Option.isSome_iff_exists.mp hsome
              obtain ⟨z, hz⟩ := hres
              have hw : wu = wv := hinj wu wv z hz (heq.symm.trans hz)
              exact iha b u v hu hv (by rw [hu', hv', hw]) (by simp [hu'])
    exact hne (hback m₁ m₂ s₁ s₂ hs₁ hs₂ (hm₁.trans hm₂.symm) (by simp [hm₁]))
  let L (s : Fin 6) : List (Fin 6) := pathOf nextA 6 s
  have hL_pos (s : Fin 6) : 1 ≤ (L s).length := by simp [L, pathOf]
  have build_from_list : ∀ (ss : List (Fin 6)),
      ss.Nodup → (∀ s, s ∈ ss ↔ s ∈ starts) →
      let big := ss.flatMap L
      big.length = 6 ∧ big.Nodup := by
    intro ss hnd hmem_ss
    have hbig_nd : (ss.flatMap L).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun s _ => hpath_nodup 6 s le_rfl, ?_⟩
      exact hnd.imp_of_mem fun {s₁ s₂} hs₁ hs₂ hne => List.disjoint_left.mpr fun x hx1 hx2 =>
        hpath_disj s₁ ((hmem_ss s₁).mp hs₁) s₂ ((hmem_ss s₂).mp hs₂) hne x hx1 hx2
    have hbig_all : ∀ x : Fin 6, x ∈ ss.flatMap L := by
      intro x
      obtain ⟨s, hs, hxs⟩ := hreach_start x
      exact List.mem_flatMap.mpr ⟨s, (hmem_ss s).mpr hs, hxs⟩
    have hto : (ss.flatMap L).toFinset = univ := by ext x; simp [hbig_all x]
    have hlen : (ss.flatMap L).length = 6 := by
      rw [← List.toFinset_card_of_nodup hbig_nd, hto, card_univ, Fintype.card_fin]
    exact ⟨hlen, hbig_nd⟩
  have mk_perm_of_list : ∀ (big : List (Fin 6)) (hlen : big.length = 6) (hnd : big.Nodup),
      ∃ σ : Equiv.Perm (Fin 6), ∀ i : Fin 6, σ i = big[i.val]'(by omega) := by
    intro big hlen hnd
    let f : Fin 6 → Fin 6 := fun i => big[i.val]'(by omega)
    have hf : Function.Injective f := fun i j h =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
    exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩),
      fun _ => rfl⟩
  have hstarts_pos : 0 < starts.card := by
    obtain ⟨s, hs, _⟩ := hreach_start 0
    exact Finset.card_pos.mpr ⟨s, hs⟩
  have hstarts_cases : starts.card = 1 ∨ starts.card = 2 ∨ starts.card = 3 := by omega
  rcases hstarts_cases with h1 | h2 | h3
  · obtain ⟨s0, hs0⟩ := Finset.card_eq_one.mp h1
    have hss : ∀ s, s ∈ [s0] ↔ s ∈ starts := by intro s; simp [hs0]
    obtain ⟨hlen, hnd⟩ := build_from_list [s0] (by simp) hss
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hlen hnd
    have hlen' : (pathOf nextA 6 s0).length = 6 := hlen
    obtain ⟨σ, hσ⟩ := mk_perm_of_list (L s0) hlen hnd
    refine ⟨shape6, σ, Or.inl rfl, ?_, by dsimp [shape6]; omega⟩
    intro i j
    rw [hσ i, hσ j]
    constructor
    · intro h
      have hij : i.val + 1 = j.val := by fin_cases i <;> fin_cases j <;> simp [shape6] at h ⊢
      have hget : (L s0)[j.val]'(by omega) = (L s0)[i.val + 1]'(by omega) := by
        congr 1; exact hij.symm
      rw [hget]
      exact hpath_next 6 s0 i.val (by omega)
    · intro h
      by_cases hi5 : i.val = 5
      · have hend := hpath_end s0 i.val (by omega) (by omega)
        change nextA ((pathOf nextA 6 s0)[i.val]'(by omega)) = _ at h
        rw [hend] at h; simp at h
      · have hne := hpath_next 6 s0 i.val (by omega)
        have hget : (L s0)[j.val]'(by omega) = (L s0)[i.val + 1]'(by omega) :=
          Option.some.inj (h.symm.trans hne)
        have hij : j.val = i.val + 1 := (List.Nodup.getElem_inj_iff hnd).mp hget
        fin_cases i <;> fin_cases j <;> simp [shape6] at hij ⊢
  · obtain ⟨s0, s1, hne, hs01⟩ := Finset.card_eq_two.mp h2
    let p0 := if (L s1).length ≤ (L s0).length then s0 else s1
    let p1 := if (L s1).length ≤ (L s0).length then s1 else s0
    have hp_ne : p0 ≠ p1 := by dsimp [p0, p1]; split_ifs <;> [exact hne; exact hne.symm]
    have hp_ge : (L p1).length ≤ (L p0).length := by dsimp [p0, p1]; split_ifs with h <;> omega
    have hss : ∀ s, s ∈ [p0, p1] ↔ s ∈ starts := by
      intro s; dsimp [p0, p1]; split_ifs <;> simp [hs01, or_comm]
    obtain ⟨hlen, hnd⟩ := build_from_list [p0, p1] (by simp [hp_ne]) hss
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at hlen hnd
    obtain ⟨σ, hσ⟩ := mk_perm_of_list (L p0 ++ L p1) (by simpa [List.length_append] using hlen) hnd
    have hpos0 := hL_pos p0; have hpos1 := hL_pos p1
    have hlen_p0 : (pathOf nextA 6 p0).length = (L p0).length := rfl
    have hlen_p1 : (pathOf nextA 6 p1).length = (L p1).length := rfl
    have hnext_at (i : Fin 6) :
        nextA (σ i) =
          if h : i.val + 1 < (L p0).length then some (σ ⟨i.val + 1, by omega⟩)
          else if i.val + 1 = (L p0).length then none
          else if h2 : i.val + 1 < 6 then some (σ ⟨i.val + 1, h2⟩)
          else none := by
      rw [hσ i]
      by_cases hlt0 : i.val + 1 < (L p0).length
      · rw [dif_pos hlt0, hσ ⟨i.val + 1, by omega⟩]
        dsimp only
        rw [List.getElem_append_left (by omega), List.getElem_append_left hlt0]
        exact hpath_next 6 p0 i.val hlt0
      · rw [dif_neg hlt0]
        by_cases heq0 : i.val + 1 = (L p0).length
        · rw [if_pos heq0, List.getElem_append_left (by omega)]
          exact hpath_end p0 i.val (by omega) heq0
        · rw [if_neg heq0]
          by_cases hlt6 : i.val + 1 < 6
          · rw [dif_pos hlt6, hσ ⟨i.val + 1, hlt6⟩]
            dsimp only
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hstep := hpath_next 6 p1 (i.val - (L p0).length) (by rw [hlen_p1]; omega)
            have heq1 : i.val - (L p0).length + 1 = i.val + 1 - (L p0).length := by omega
            simpa [L, heq1] using hstep
          · rw [dif_neg hlt6, List.getElem_append_right (by omega)]
            exact hpath_end p1 (i.val - (L p0).length) (by rw [hlen_p1]; omega) (by rw [hlen_p1]; omega)
    rcases (show (L p0).length = 5 ∨ (L p0).length = 4 ∨ (L p0).length = 3 by omega) with hl5 | hl4 | hl3
    · refine ⟨shape51, σ, Or.inr (Or.inl rfl), ?_, by dsimp [shape51]; omega⟩
      intro i j; rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape51, hl5, σ.injective.eq_iff]
    · refine ⟨shape42, σ, Or.inr (Or.inr (Or.inl rfl)), ?_, by dsimp [shape42]; omega⟩
      intro i j; rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape42, hl4, σ.injective.eq_iff]
    · refine ⟨shape33, σ, Or.inr (Or.inr (Or.inr (Or.inl rfl))), ?_, by dsimp [shape33]; omega⟩
      intro i j; rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape33, hl3, σ.injective.eq_iff]
  · obtain ⟨s0, s1, s2, h01, h02, h12, hs012⟩ := Finset.card_eq_three.mp h3
    let a0 := if (L s1).length ≤ (L s0).length then s0 else s1
    let a1 := if (L s1).length ≤ (L s0).length then s1 else s0
    let b0 := if (L s2).length ≤ (L a0).length then a0 else s2
    let b1 := if (L s2).length ≤ (L a0).length then s2 else a0
    let p0 := b0
    let p1 := if (L b1).length ≤ (L a1).length then a1 else b1
    let p2 := if (L b1).length ≤ (L a1).length then b1 else a1
    have hperm : [p0, p1, p2].Perm [s0, s1, s2] := by
      have h1 : [a0, a1, s2].Perm [s0, s1, s2] := by
        dsimp [a0, a1]; split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.swap s0 s1 [s2]
      have h2 : [b0, a1, b1].Perm [a0, a1, s2] := by
        dsimp [b0, b1]; split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.swap a1 s2 [a0]).trans
            ((List.Perm.cons a1 (List.Perm.swap a0 s2 [])).trans (List.Perm.swap a0 a1 [s2]))
      have h3 : [p0, p1, p2].Perm [b0, a1, b1] := by
        dsimp [p0, p1, p2]; split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.cons b0 (List.Perm.swap a1 b1 [])
      exact h3.trans (h2.trans h1)
    have hnd3 : [p0, p1, p2].Nodup :=
      hperm.nodup_iff.mpr (by simp [h01, h02, h12])
    have hss : ∀ s, s ∈ [p0, p1, p2] ↔ s ∈ starts := fun s => by
      rw [hperm.mem_iff]; simp [hs012]
    have hge01 : (L p1).length ≤ (L p0).length := by
      dsimp [p0, p1, b0, b1, a0, a1]; split_ifs <;> omega
    have hge12 : (L p2).length ≤ (L p1).length := by
      dsimp [p1, p2, b0, b1, a0, a1]; split_ifs <;> omega
    obtain ⟨hlen, hnd⟩ := build_from_list [p0, p1, p2] hnd3 hss
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at hlen hnd
    have hlen_big : (L p0 ++ (L p1 ++ L p2)).length = 6 := by
      simpa [List.length_append, Nat.add_assoc] using hlen
    obtain ⟨σ, hσ⟩ := mk_perm_of_list (L p0 ++ (L p1 ++ L p2)) hlen_big hnd
    have hpos0 := hL_pos p0; have hpos1 := hL_pos p1; have hpos2 := hL_pos p2
    have hlen_p0 : (pathOf nextA 6 p0).length = (L p0).length := rfl
    have hlen_p1 : (pathOf nextA 6 p1).length = (L p1).length := rfl
    have hlen_p2 : (pathOf nextA 6 p2).length = (L p2).length := rfl
    have hnext_at (i : Fin 6) :
        nextA (σ i) =
          if h : i.val + 1 < (L p0).length then some (σ ⟨i.val + 1, by omega⟩)
          else if i.val + 1 = (L p0).length then none
          else if h2 : i.val + 1 < (L p0).length + (L p1).length then some (σ ⟨i.val + 1, by omega⟩)
          else if i.val + 1 = (L p0).length + (L p1).length then none
          else if h3 : i.val + 1 < 6 then some (σ ⟨i.val + 1, h3⟩)
          else none := by
      rw [hσ i]
      by_cases hlt0 : i.val + 1 < (L p0).length
      · rw [dif_pos hlt0, hσ ⟨i.val + 1, by omega⟩]
        dsimp only
        rw [List.getElem_append_left (by omega), List.getElem_append_left hlt0]
        exact hpath_next 6 p0 i.val hlt0
      · rw [dif_neg hlt0]
        by_cases heq0 : i.val + 1 = (L p0).length
        · rw [if_pos heq0, List.getElem_append_left (by omega)]
          exact hpath_end p0 i.val (by omega) heq0
        · rw [if_neg heq0]
          by_cases hlt1 : i.val + 1 < (L p0).length + (L p1).length
          · rw [dif_pos hlt1, hσ ⟨i.val + 1, by omega⟩]
            dsimp only
            rw [List.getElem_append_right (by omega : (L p0).length ≤ i.val),
              List.getElem_append_left (by omega : i.val - (L p0).length < (L p1).length),
              List.getElem_append_right (by omega : (L p0).length ≤ i.val + 1),
              List.getElem_append_left (by omega : i.val + 1 - (L p0).length < (L p1).length)]
            have hstep := hpath_next 6 p1 (i.val - (L p0).length) (by rw [hlen_p1]; omega)
            have heq1 : i.val - (L p0).length + 1 = i.val + 1 - (L p0).length := by omega
            simpa [L, heq1] using hstep
          · rw [dif_neg hlt1]
            by_cases heq1 : i.val + 1 = (L p0).length + (L p1).length
            · rw [if_pos heq1, List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              exact hpath_end p1 (i.val - (L p0).length) (by rw [hlen_p1]; omega) (by rw [hlen_p1]; omega)
            · rw [if_neg heq1]
              by_cases hlt6 : i.val + 1 < 6
              · rw [dif_pos hlt6, hσ ⟨i.val + 1, hlt6⟩]
                dsimp only
                rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                  List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                have hstep := hpath_next 6 p2 (i.val - (L p0).length - (L p1).length) (by rw [hlen_p2]; omega)
                have heq2 : i.val - (L p0).length - (L p1).length + 1 =
                    i.val + 1 - (L p0).length - (L p1).length := by omega
                simpa [L, heq2] using hstep
              · rw [dif_neg hlt6, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
                exact hpath_end p2 (i.val - (L p0).length - (L p1).length) (by rw [hlen_p2]; omega)
                  (by rw [hlen_p2]; omega)
    rcases (show ((L p0).length = 4 ∧ (L p1).length = 1) ∨
        ((L p0).length = 3 ∧ (L p1).length = 2) ∨
        ((L p0).length = 2 ∧ (L p1).length = 2) by omega) with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨shape411, σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_, by dsimp [shape411]; omega⟩
      intro i j; rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape411, h0, h1, σ.injective.eq_iff]
    · refine ⟨shape321, σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), ?_, by dsimp [shape321]; omega⟩
      intro i j; rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape321, h0, h1, σ.injective.eq_iff]
    · refine ⟨shape222, σ, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), ?_, by dsimp [shape222]; omega⟩
      intro i j; rw [hnext_at i]
      fin_cases i <;> fin_cases j <;> simp [shape222, h0, h1, σ.injective.eq_iff]

private theorem exists_perm_six_large_order {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) (a : Fin 6 → G) (ha : Function.Injective a)
    (hlarge : ∀ i, 35 < orderOf (a i)) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i : Fin 6 => a (σ i) ^ (i.val + 1)) := by
  classical
  have hpow2_inj := pow_injective_of_coprime hsmall (k := 2) (by decide) (by decide)
  have hpow3_inj := pow_injective_of_coprime hsmall (k := 3) (by decide) (by decide)
  have hrel (i : Fin 6) (p q : ℕ) (hpq : p ≠ q)
      (hmem : (if p < q then q - p else p - q) ∈ smallRelList)
      (heq : a i ^ p = a i ^ q) : False := by
    have hm := pow_eq_pow_iff_modEq.mp heq
    have h2 := order_coprime_seven hsmall (a i) (u := 2) (by decide) (by decide)
    have h3 := order_coprime_seven hsmall (a i) (u := 3) (by decide) (by decide)
    have h5 := order_coprime_seven hsmall (a i) (u := 5) (by decide) (by decide)
    have h7 := order_coprime_seven hsmall (a i) (u := 7) (by decide) (by decide)
    split_ifs at hmem with hlt
    · exact no_dvd_small_rel (hlarge i) h2 h3 h5 h7 hmem hm.dvd'
    · exact no_dvd_small_rel (hlarge i) h2 h3 h5 h7 hmem hm.symm.dvd'
  -- Define directed relations A, B, C on Fin 6
  let hasA (i : Fin 6) : Prop := ∃ j, a i ^ 2 = a j
  let hasB (i : Fin 6) : Prop := ∃ j, a i ^ 3 = a j
  let hasC (i : Fin 6) : Prop := ∃ j, a i ^ 3 = a j ^ 2
  let cntA : ℕ := ((univ : Finset (Fin 6)).filter hasA).card
  let cntB : ℕ := ((univ : Finset (Fin 6)).filter hasB).card
  let cntC : ℕ := ((univ : Finset (Fin 6)).filter hasC).card
  -- Key sum bound: sum slots <= 15 + 2*cntA + cntB + cntC
  let slots (p : Fin 6 × Fin 6) : Finset (Fin 6 × Fin 6) :=
    univ.filter fun q => q.1 ≠ q.2 ∧ a p.1 ^ (q.1.val + 1) = a p.2 ^ (q.2.val + 1)
  let incPairs : Finset (Fin 6 × Fin 6) := univ.filter fun p => p.1 < p.2
  have hsum_le : ∑ p ∈ incPairs, (slots p).card ≤ 15 + 2 * cntA + cntB + cntC := by
    let pA : Finset (Fin 6 × Fin 6) := incPairs.filter fun p => a p.1 ^ 2 = a p.2 ∨ a p.2 ^ 2 = a p.1
    let pB : Finset (Fin 6 × Fin 6) := incPairs.filter fun p => a p.1 ^ 3 = a p.2 ∨ a p.2 ^ 3 = a p.1
    let pC : Finset (Fin 6 × Fin 6) := incPairs.filter fun p =>
      a p.1 ^ 3 = a p.2 ^ 2 ∨ a p.2 ^ 3 = a p.1 ^ 2
    have hpt (p : Fin 6 × Fin 6) (hp : p ∈ incPairs) :
        (slots p).card ≤ 1 + (if p ∈ pA then 2 else 0) + (if p ∈ pB then 1 else 0) +
          (if p ∈ pC then 1 else 0) := by
      have ⟨h3, ht, hd⟩ := collisionSlots6_classify (x := a p.1) (y := a p.2) (hlarge p.1)
      change (slots p).card ≤ 3 at h3
      change 3 ≤ (slots p).card → _ at ht
      change 2 ≤ (slots p).card → _ at hd
      by_cases hc3 : 3 ≤ (slots p).card
      · have hA : p ∈ pA := mem_filter.mpr ⟨hp, ht hc3⟩
        rw [if_pos hA]; omega
      · by_cases hc2 : 2 ≤ (slots p).card
        · rcases hd hc2 with h | h | h | h | h | h
          · have hA : p ∈ pA := mem_filter.mpr ⟨hp, Or.inl h⟩; rw [if_pos hA]; omega
          · have hA : p ∈ pA := mem_filter.mpr ⟨hp, Or.inr h⟩; rw [if_pos hA]; omega
          · have hB : p ∈ pB := mem_filter.mpr ⟨hp, Or.inl h⟩; rw [if_pos hB]; omega
          · have hB : p ∈ pB := mem_filter.mpr ⟨hp, Or.inr h⟩; rw [if_pos hB]; omega
          · have hC : p ∈ pC := mem_filter.mpr ⟨hp, Or.inl h⟩; rw [if_pos hC]; omega
          · have hC : p ∈ pC := mem_filter.mpr ⟨hp, Or.inr h⟩; rw [if_pos hC]; omega
        · omega
    have hpA_le : pA.card ≤ cntA := by
      let mapA (p : Fin 6 × Fin 6) : Fin 6 := if a p.1 ^ 2 = a p.2 then p.1 else p.2
      refine Finset.card_le_card_of_injOn mapA ?_ ?_
      · intro p hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_filter.mpr ⟨mem_univ _, by simp [mapA, h]; exact ⟨p.2, h⟩⟩
        · by_cases h1 : a p.1 ^ 2 = a p.2
          · exact mem_filter.mpr ⟨mem_univ _, by simp [mapA, h1]; exact ⟨p.2, h1⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _, by simp [mapA, h1]; exact ⟨p.1, h⟩⟩
      · intro p hp q hq heq
        have hp_lt := (mem_filter.mp (mem_filter.mp hp).1).2
        have hq_lt := (mem_filter.mp (mem_filter.mp hq).1).2
        have hpa : a (mapA p) ^ 2 = a (if a p.1 ^ 2 = a p.2 then p.2 else p.1) := by
          dsimp [mapA]; split_ifs with h
          · exact h
          · exact (mem_filter.mp hp).2.resolve_left h
        have hqa : a (mapA q) ^ 2 = a (if a q.1 ^ 2 = a q.2 then q.2 else q.1) := by
          dsimp [mapA]; split_ifs with h
          · exact h
          · exact (mem_filter.mp hq).2.resolve_left h
        have hother : (if a p.1 ^ 2 = a p.2 then p.2 else p.1) =
            (if a q.1 ^ 2 = a q.2 then q.2 else q.1) := ha (by rw [← hpa, ← hqa, heq])
        dsimp [mapA] at heq
        split_ifs at heq hother <;> exact Prod.ext (by omega) (by omega)
    have hpB_le : pB.card ≤ cntB := by
      let mapB (p : Fin 6 × Fin 6) : Fin 6 := if a p.1 ^ 3 = a p.2 then p.1 else p.2
      refine Finset.card_le_card_of_injOn mapB ?_ ?_
      · intro p hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_filter.mpr ⟨mem_univ _, by simp [mapB, h]; exact ⟨p.2, h⟩⟩
        · by_cases h1 : a p.1 ^ 3 = a p.2
          · exact mem_filter.mpr ⟨mem_univ _, by simp [mapB, h1]; exact ⟨p.2, h1⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _, by simp [mapB, h1]; exact ⟨p.1, h⟩⟩
      · intro p hp q hq heq
        have hp_lt := (mem_filter.mp (mem_filter.mp hp).1).2
        have hq_lt := (mem_filter.mp (mem_filter.mp hq).1).2
        have hpb : a (mapB p) ^ 3 = a (if a p.1 ^ 3 = a p.2 then p.2 else p.1) := by
          dsimp [mapB]; split_ifs with h
          · exact h
          · exact (mem_filter.mp hp).2.resolve_left h
        have hqb : a (mapB q) ^ 3 = a (if a q.1 ^ 3 = a q.2 then q.2 else q.1) := by
          dsimp [mapB]; split_ifs with h
          · exact h
          · exact (mem_filter.mp hq).2.resolve_left h
        have hother : (if a p.1 ^ 3 = a p.2 then p.2 else p.1) =
            (if a q.1 ^ 3 = a q.2 then q.2 else q.1) := ha (by rw [← hpb, ← hqb, heq])
        dsimp [mapB] at heq
        split_ifs at heq hother <;> exact Prod.ext (by omega) (by omega)
    have hpC_le : pC.card ≤ cntC := by
      let mapC (p : Fin 6 × Fin 6) : Fin 6 := if a p.1 ^ 3 = a p.2 ^ 2 then p.1 else p.2
      refine Finset.card_le_card_of_injOn mapC ?_ ?_
      · intro p hp
        rcases (mem_filter.mp hp).2 with h | h
        · exact mem_filter.mpr ⟨mem_univ _, by simp [mapC, h]; exact ⟨p.2, h⟩⟩
        · by_cases h1 : a p.1 ^ 3 = a p.2 ^ 2
          · exact mem_filter.mpr ⟨mem_univ _, by simp [mapC, h1]; exact ⟨p.2, h1⟩⟩
          · exact mem_filter.mpr ⟨mem_univ _, by simp [mapC, h1]; exact ⟨p.1, h⟩⟩
      · intro p hp q hq heq
        have hp_lt := (mem_filter.mp (mem_filter.mp hp).1).2
        have hq_lt := (mem_filter.mp (mem_filter.mp hq).1).2
        have hpc : a (mapC p) ^ 3 = a (if a p.1 ^ 3 = a p.2 ^ 2 then p.2 else p.1) ^ 2 := by
          dsimp [mapC]; split_ifs with h
          · exact h
          · exact (mem_filter.mp hp).2.resolve_left h
        have hqc : a (mapC q) ^ 3 = a (if a q.1 ^ 3 = a q.2 ^ 2 then q.2 else q.1) ^ 2 := by
          dsimp [mapC]; split_ifs with h
          · exact h
          · exact (mem_filter.mp hq).2.resolve_left h
        have hother : (if a p.1 ^ 3 = a p.2 ^ 2 then p.2 else p.1) =
            (if a q.1 ^ 3 = a q.2 ^ 2 then q.2 else q.1) :=
          ha (hpow2_inj (by dsimp only; rw [← hpc, ← hqc, heq]))
        dsimp [mapC] at heq
        split_ifs at heq hother <;> exact Prod.ext (by omega) (by omega)
    have hinc_card : incPairs.card = 15 := by decide +kernel
    have hsum1 : ∑ p ∈ incPairs, (slots p).card ≤
        ∑ p ∈ incPairs, (1 + (if p ∈ pA then 2 else 0) + (if p ∈ pB then 1 else 0) +
          (if p ∈ pC then 1 else 0)) := sum_le_sum hpt
    have hpA_sub : incPairs ∩ pA = pA := inter_eq_right.mpr (filter_subset _ _)
    have hpB_sub : incPairs ∩ pB = pB := inter_eq_right.mpr (filter_subset _ _)
    have hpC_sub : incPairs ∩ pC = pC := inter_eq_right.mpr (filter_subset _ _)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hinc_card,
      sum_ite_mem, hpA_sub, hpB_sub, hpC_sub] at hsum1
    omega
  -- Now prove 2 * cntA + cntB + cntC <= 14
  have h14 : 2 * cntA + cntB + cntC ≤ 14 := by
    by_cases hA2 : cntA ≤ 2
    · -- Prove cntB <= 5 and cntC <= 5 via perm_fin6_has_cycle_2346
      have hB5 : cntB ≤ 5 := by
        by_contra h6
        have hB6 : cntB = 6 := by
          have : cntB ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
          omega
        have hallB : ∀ i : Fin 6, ∃ j, a i ^ 3 = a j := by
          intro i
          have heq : (univ : Finset (Fin 6)).filter hasB = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; exact hB6.ge)
          have hi_in : i ∈ (univ : Finset (Fin 6)).filter hasB := by rw [heq]; exact mem_univ i
          exact (mem_filter.mp hi_in).2
        let fB : Fin 6 → Fin 6 := fun i => (hallB i).choose
        have hfB : ∀ i, a i ^ 3 = a (fB i) := fun i => (hallB i).choose_spec
        have hfB_inj : Function.Injective fB := fun i j h =>
          ha (hpow3_inj ((hfB i).trans ((congrArg a h).trans (hfB j).symm)))
        let πB : Equiv.Perm (Fin 6) :=
          Equiv.ofBijective fB ((Fintype.bijective_iff_injective_and_card fB).mpr ⟨hfB_inj, rfl⟩)
        have hfixB : ∀ i, πB i ≠ i := fun i h =>
          hrel i 3 1 (by decide) (by decide) (by rw [hfB i, show fB i = i from h, pow_one])
        have hiterB : ∀ k i, a ((πB^[k]) i) = a i ^ (3 ^ k) := by
          intro k; induction k with
          | zero => intro i; simp
          | succ k ih =>
            intro i; rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih i]
            exact (hfB ((πB^[k]) i)).symm
        obtain ⟨i, h2 | h3 | h4 | h6⟩ := perm_fin6_has_cycle_2346 πB hfixB
        · exact hrel i 9 1 (by decide) (by decide) (by rw [show (9 : ℕ) = 3 ^ 2 by rfl, ← hiterB 2 i, h2, pow_one])
        · exact hrel i 27 1 (by decide) (by decide) (by rw [show (27 : ℕ) = 3 ^ 3 by rfl, ← hiterB 3 i, h3, pow_one])
        · exact hrel i 81 1 (by decide) (by decide) (by rw [show (81 : ℕ) = 3 ^ 4 by rfl, ← hiterB 4 i, h4, pow_one])
        · exact hrel i 729 1 (by decide) (by decide) (by rw [show (729 : ℕ) = 3 ^ 6 by rfl, ← hiterB 6 i, h6, pow_one])
      have hC5 : cntC ≤ 5 := by
        by_contra h6
        have hC6 : cntC = 6 := by
          have : cntC ≤ 6 := (card_le_card (subset_univ _)).trans (by simp)
          omega
        have hallC : ∀ i : Fin 6, ∃ j, a i ^ 3 = a j ^ 2 := by
          intro i
          have heq : (univ : Finset (Fin 6)).filter hasC = univ :=
            eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_fin]; exact hC6.ge)
          have hi_in : i ∈ (univ : Finset (Fin 6)).filter hasC := by rw [heq]; exact mem_univ i
          exact (mem_filter.mp hi_in).2
        let fC : Fin 6 → Fin 6 := fun i => (hallC i).choose
        have hfC : ∀ i, a i ^ 3 = a (fC i) ^ 2 := fun i => (hallC i).choose_spec
        have hfC_inj : Function.Injective fC := fun i j h =>
          ha (hpow3_inj ((hfC i).trans ((congrArg (fun k => a k ^ 2) h).trans (hfC j).symm)))
        let πC : Equiv.Perm (Fin 6) :=
          Equiv.ofBijective fC ((Fintype.bijective_iff_injective_and_card fC).mpr ⟨hfC_inj, rfl⟩)
        have hfixC : ∀ i, πC i ≠ i := fun i h =>
          hrel i 3 2 (by decide) (by decide) (by rw [hfC i, show fC i = i from h])
        have hiterC : ∀ k i, a ((πC^[k]) i) ^ (2 ^ k) = a i ^ (3 ^ k) := by
          intro k; induction k with
          | zero => intro i; simp
          | succ k ih =>
            intro i
            rw [Function.iterate_succ_apply', pow_succ', pow_mul]
            change (a (fC ((πC^[k]) i)) ^ 2) ^ (2 ^ k) = a i ^ (3 ^ (k + 1))
            rw [← hfC ((πC^[k]) i), pow_right_comm, ih i, ← pow_mul, pow_succ]
        obtain ⟨i, h2 | h3 | h4 | h6⟩ := perm_fin6_has_cycle_2346 πC hfixC
        · exact hrel i 4 9 (by decide) (by decide) (by simpa [h2] using hiterC 2 i)
        · exact hrel i 8 27 (by decide) (by decide) (by simpa [h3] using hiterC 3 i)
        · exact hrel i 16 81 (by decide) (by decide) (by simpa [h4] using hiterC 4 i)
        · exact hrel i 64 729 (by decide) (by decide) (by simpa [h6] using hiterC 6 i)
      omega
    · -- cntA >= 3: map A to one of the 7 canonical shapes and apply checkB_sound!
      let nextA (i : Fin 6) : Option (Fin 6) :=
        if h : ∃ j, a i ^ 2 = a j then some h.choose else none
      have hnextA_iff (i j : Fin 6) : nextA i = some j ↔ a i ^ 2 = a j := by
        dsimp [nextA]
        split_ifs with h
        · constructor
          · intro heq; rw [← Option.some.inj heq]; exact h.choose_spec
          · intro heq; congr 1; exact ha (h.choose_spec.symm.trans heq)
        · constructor
          · intro heq; simp at heq
          · intro heq; exact (h ⟨j, heq⟩).elim
      have hnextA_inj : ∀ u₁ u₂ v, nextA u₁ = some v → nextA u₂ = some v → u₁ = u₂ := by
        intro u₁ u₂ v h1 h2
        rw [hnextA_iff] at h1 h2
        exact ha (hpow2_inj (h1.trans h2.symm))
      have hnextA_acyc : ∀ x : Fin 6, ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
          ((fun o => o.bind nextA)^[k]) (some x) ≠ some x := by
        intro x k hk1 hk6 heq
        have hpow : ∀ m y, ((fun o => o.bind nextA)^[m]) (some x) = some y → a y = a x ^ (2 ^ m) := by
          intro m; induction m with
          | zero => intro y h; simp [Option.some.inj h]
          | succ m ih =>
            intro y h
            rw [Function.iterate_succ_apply'] at h
            cases hp : ((fun o => o.bind nextA)^[m]) (some x) with
            | none => rw [hp] at h; simp at h
            | some z =>
              rw [hp] at h
              have hzy := (hnextA_iff z y).mp h
              rw [← hzy, ih z hp, ← pow_mul, pow_succ]
        have hx := hpow k x heq
        have h1 : a x ^ (2 ^ k) = a x ^ 1 := by simpa using hx.symm
        interval_cases k
        · exact hrel x 2 1 (by decide) (by decide) h1
        · exact hrel x 4 1 (by decide) (by decide) h1
        · exact hrel x 8 1 (by decide) (by decide) h1
        · exact hrel x 16 1 (by decide) (by decide) h1
        · exact hrel x 32 1 (by decide) (by decide) h1
        · exact hrel x 64 1 (by decide) (by decide) h1
      have hsome_eq : ((univ : Finset (Fin 6)).filter fun i => (nextA i).isSome) =
          (univ : Finset (Fin 6)).filter hasA := by
        ext i; simp only [mem_filter, mem_univ, true_and, Option.isSome_iff_exists, hnextA_iff, hasA]
      obtain ⟨sh, σ, hsh_mem, hsh_next, hsh_bnd⟩ :=
        exists_perm_to_shape nextA hnextA_inj hnextA_acyc (by rw [hsome_eq]; change 3 ≤ cntA; omega)
      rw [hsome_eq] at hsh_bnd
      change cntA * 2 + sh.bound = 14 at hsh_bnd
      let a' : Fin 6 → G := a ∘ σ
      have ha'_inj : Function.Injective a' := ha.comp σ.injective
      have hrel' (i : Fin 6) (p q : ℕ) (hpq : p ≠ q)
          (hmem : (if p < q then q - p else p - q) ∈ smallRelList)
          (heq : a' i ^ p = a' i ^ q) : False := hrel (σ i) p q hpq hmem heq
      have hsh_A (i j : Fin 6) : (sh.next i).val = j.val ↔ a' i ^ 2 = a' j := by
        rw [hsh_next i j, hnextA_iff]; rfl
      -- In any of the 7 canonical shapes, comp u = comp v implies a' v = a' u ^ 2^(off v - off u) (or vice versa)!
      have hsh_pow : ∀ u v : Fin 6, sh.comp u = sh.comp v →
          (sh.off u ≤ sh.off v → a' v = a' u ^ (2 ^ (sh.off v - sh.off u))) ∧
          (sh.off v ≤ sh.off u → a' u = a' v ^ (2 ^ (sh.off u - sh.off v))) := by
        have hone : ∀ u v : Fin 6, sh.comp u = sh.comp v → sh.off u ≤ sh.off v →
            a' v = a' u ^ (2 ^ (sh.off v - sh.off u)) := by
          intro u v hcomp hle
          -- Proof by induction on d = off v - off u, using the fact that in all 7 shapes,
          -- same comp & off v = off u + 1 => sh.next u = v, and same comp & off v = off u => u = v!
          have hsh_struct :
              (∀ x y : Fin 6, sh.comp x = sh.comp y → sh.off x = sh.off y → x = y) ∧
              (∀ x y : Fin 6, sh.comp x = sh.comp y → sh.off x + 1 = sh.off y → (sh.next x).val = y.val) ∧
              (∀ x : Fin 6, 0 < sh.off x → ∃ z : Fin 6, sh.comp z = sh.comp x ∧ sh.off z + 1 = sh.off x) := by
            rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
          obtain ⟨hs_eq, hs_succ, hs_pred⟩ := hsh_struct
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
          have hsub : sh.off v - sh.off u = k := by omega
          rw [hsub]
          induction k generalizing v with
          | zero =>
            have huv : u = v := hs_eq u v hcomp (by omega)
            subst huv; simp
          | succ k ih =>
            obtain ⟨z, hz_c, hz_o⟩ := hs_pred v (by omega)
            have hzv : (sh.next z).val = v.val := hs_succ z v hz_c hz_o
            have hv_eq : a' v = a' z ^ 2 := ((hsh_A z v).mp hzv).symm
            have hz_pow : a' z = a' u ^ (2 ^ k) := ih z (hcomp.trans hz_c.symm) (by omega) (by omega) (by omega)
            rw [hv_eq, hz_pow, ← pow_mul, pow_succ]
        intro u v hc
        exact ⟨hone u v hc, hone v u hc.symm⟩
      -- Define B, C : Fin 6 → ℕ for a'
      let B (i : Fin 6) : ℕ := if h : ∃ j : Fin 6, a' i ^ 3 = a' j then h.choose.val else 6
      let C (i : Fin 6) : ℕ := if h : ∃ j : Fin 6, a' i ^ 3 = a' j ^ 2 then h.choose.val else 6
      have hB_iff (i j : Fin 6) : B i = j.val ↔ a' i ^ 3 = a' j := by
        dsimp [B]; split_ifs with h
        · constructor
          · intro heq; rw [← Fin.ext heq]; exact h.choose_spec
          · intro heq; exact congrArg Fin.val (ha'_inj (h.choose_spec.symm.trans heq))
        · constructor
          · intro heq; omega
          · intro heq; exact (h ⟨j, heq⟩).elim
      have hC_iff (i j : Fin 6) : C i = j.val ↔ a' i ^ 3 = a' j ^ 2 := by
        dsimp [C]; split_ifs with h
        · constructor
          · intro heq; rw [← Fin.ext heq]; exact h.choose_spec
          · intro heq; exact congrArg Fin.val (ha'_inj (hpow2_inj (h.choose_spec.symm.trans heq)))
        · constructor
          · intro heq; omega
          · intro heq; exact (h ⟨j, heq⟩).elim
      have hB_le6 (i : Fin 6) : B i ≤ 6 := by dsimp [B]; split_ifs <;> omega
      have hC_le6 (i : Fin 6) : C i ≤ 6 := by dsimp [C]; split_ifs <;> omega
      have hB_lt6_iff (i : Fin 6) : B i < 6 ↔ ∃ j : Fin 6, a' i ^ 3 = a' j := by
        dsimp [B]; split_ifs with h
        · exact ⟨fun _ => h, fun _ => h.choose.isLt⟩
        · exact ⟨fun hlt => absurd hlt (by omega), fun hx => absurd hx h⟩
      have hC_lt6_iff (i : Fin 6) : C i < 6 ↔ ∃ j : Fin 6, a' i ^ 3 = a' j ^ 2 := by
        dsimp [C]; split_ifs with h
        · exact ⟨fun _ => h, fun _ => h.choose.isLt⟩
        · exact ⟨fun hlt => absurd hlt (by omega), fun hx => absurd hx h⟩
      -- Helper to prove ValidABC sh B C
      have hvalid : ValidABC sh B C := by
        have hB_inj : ∀ u v, B u < 6 → B u = B v → u = v := by
          intro u v hu heq
          let w : Fin 6 := ⟨B u, hu⟩
          have h1 : a' u ^ 3 = a' w := (hB_iff u w).mp rfl
          have h2 : a' v ^ 3 = a' w := (hB_iff v w).mp heq.symm
          exact ha'_inj (hpow3_inj (h1.trans h2.symm))
        have hC_inj : ∀ u v, C u < 6 → C u = C v → u = v := by
          intro u v hu heq
          let w : Fin 6 := ⟨C u, hu⟩
          have h1 : a' u ^ 3 = a' w ^ 2 := (hC_iff u w).mp rfl
          have h2 : a' v ^ 3 = a' w ^ 2 := (hC_iff v w).mp heq.symm
          exact ha'_inj (hpow3_inj (h1.trans h2.symm))
        have hB_asym : ∀ u v : Fin 6, B u = v.val → B v ≠ u.val := by
          intro u v huv hvu
          rw [hB_iff] at huv hvu
          exact hrel' u 9 1 (by decide) (by decide) (by rw [show 9 = 3 * 3 by rfl, pow_mul, huv, hvu, pow_one])
        have hC_asym : ∀ u v : Fin 6, C u = v.val → C v ≠ u.val := by
          intro u v huv hvu
          rw [hC_iff] at huv hvu
          have h9 : a' u ^ 9 = a' u ^ 4 := by
            calc a' u ^ 9 = (a' u ^ 3) ^ 3 := by rw [← pow_mul]
              _ = (a' v ^ 2) ^ 3 := by rw [huv]
              _ = (a' v ^ 3) ^ 2 := pow_right_comm ..
              _ = (a' u ^ 2) ^ 2 := by rw [hvu]
              _ = a' u ^ 4 := by rw [← pow_mul]
          exact hrel' u 9 4 (by decide) (by decide) h9
        have hB_edge : ∀ u (w : Fin 6), B u = w.val → okBEdge sh u w = true := by
          intro u w hbu
          rw [hB_iff] at hbu
          have hne1 : u ≠ w := fun h => by
            subst h; exact hrel' u 3 1 (by decide) (by decide) (by simpa using hbu)
          have hne2 : (sh.next u).val ≠ w.val := fun h => by
            have ha2 := (hsh_A u w).mp h
            exact hrel' u 3 2 (by decide) (by decide) (hbu.trans ha2.symm)
          have hne3 : (sh.next w).val ≠ u.val := fun h => by
            have ha2 := (hsh_A w u).mp h
            exact hrel' u 6 1 (by decide) (by decide)
              (by rw [show 6 = 3 * 2 by rfl, pow_mul, hbu, ha2, pow_one])
          have hcomp_no : ¬(sh.comp u = sh.comp w ∧ (sh.off u : ℤ) - 3 ≤ (sh.off w : ℤ) ∧
              (sh.off w : ℤ) ≤ (sh.off u : ℤ) + 5) := by
            rintro ⟨hc, hlo, hhi⟩
            by_cases hle : sh.off u ≤ sh.off w
            · have hp := (hsh_pow u w hc).1 hle
              have heq : a' u ^ (2 ^ (sh.off w - sh.off u)) = a' u ^ 3 := hp.symm.trans hbu.symm
              set k := sh.off w - sh.off u
              have hk : k ≤ 5 := by omega
              interval_cases k
              · exact hrel' u 1 3 (by decide) (by decide) heq
              · exact hrel' u 2 3 (by decide) (by decide) heq
              · exact hrel' u 4 3 (by decide) (by decide) heq
              · exact hrel' u 8 3 (by decide) (by decide) heq
              · exact hrel' u 16 3 (by decide) (by decide) heq
              · exact hrel' u 32 3 (by decide) (by decide) heq
            · have hp := (hsh_pow u w hc).2 (by omega)
              have heq : a' w ^ (3 * 2 ^ (sh.off u - sh.off w)) = a' w ^ 1 := by
                rw [mul_comm, pow_mul, ← hp, hbu, pow_one]
              set k := sh.off u - sh.off w
              have hk : k ≤ 3 := by omega
              interval_cases k
              · exact hrel' w 3 1 (by decide) (by decide) heq
              · exact hrel' w 6 1 (by decide) (by decide) heq
              · exact hrel' w 12 1 (by decide) (by decide) heq
              · exact hrel' w 24 1 (by decide) (by decide) heq
          simp only [okBEdge, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
            Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          refine ⟨⟨⟨hne1, hne2⟩, hne3⟩, ?_⟩
          by_cases h1 : sh.comp u = sh.comp w
          · by_cases h2 : (sh.off u : ℤ) - 3 ≤ (sh.off w : ℤ)
            · right; intro h3; exact hcomp_no ⟨h1, h2, h3⟩
            · left; right; exact h2
          · left; left; exact h1
        have hC_edge : ∀ u (w : Fin 6), C u = w.val → okCEdge sh u w = true := by
          intro u w hcu
          rw [hC_iff] at hcu
          have hne1 : u ≠ w := fun h => by
            subst h; exact hrel' u 3 2 (by decide) (by decide) hcu
          have hne2 : (sh.next u).val ≠ w.val := fun h => by
            have ha2 := (hsh_A u w).mp h
            exact hrel' u 3 4 (by decide) (by decide)
              (by rw [hcu, ← ha2, ← pow_mul])
          have hne3 : (sh.next w).val ≠ u.val := fun h => by
            have ha2 := (hsh_A w u).mp h
            have h6 : a' w ^ 6 = a' w ^ 2 := by
              calc a' w ^ 6 = (a' w ^ 2) ^ 3 := by rw [← pow_mul]
                _ = a' u ^ 3 := by rw [ha2]
                _ = a' w ^ 2 := hcu
            exact hrel' w 6 2 (by decide) (by decide) h6
          have hcomp_no : ¬(sh.comp u = sh.comp w ∧ (sh.off u : ℤ) - 4 ≤ (sh.off w : ℤ) ∧
              (sh.off w : ℤ) ≤ (sh.off u : ℤ) + 4) := by
            rintro ⟨hc, hlo, hhi⟩
            by_cases hle : sh.off u ≤ sh.off w
            · have hp := (hsh_pow u w hc).1 hle
              have heq : a' u ^ (2 * 2 ^ (sh.off w - sh.off u)) = a' u ^ 3 := by
                rw [mul_comm, pow_mul, ← hp, ← hcu]
              set k := sh.off w - sh.off u
              have hk : k ≤ 4 := by omega
              interval_cases k
              · exact hrel' u 2 3 (by decide) (by decide) heq
              · exact hrel' u 4 3 (by decide) (by decide) heq
              · exact hrel' u 8 3 (by decide) (by decide) heq
              · exact hrel' u 16 3 (by decide) (by decide) heq
              · exact hrel' u 32 3 (by decide) (by decide) heq
            · have hp := (hsh_pow u w hc).2 (by omega)
              have heq : a' w ^ (3 * 2 ^ (sh.off u - sh.off w)) = a' w ^ 2 := by
                rw [mul_comm, pow_mul, ← hp, hcu]
              set k := sh.off u - sh.off w
              have hk : k ≤ 4 := by omega
              interval_cases k
              · exact hrel' w 3 2 (by decide) (by decide) heq
              · exact hrel' w 6 2 (by decide) (by decide) heq
              · exact hrel' w 12 2 (by decide) (by decide) heq
              · exact hrel' w 24 2 (by decide) (by decide) heq
              · exact hrel' w 48 2 (by decide) (by decide) heq
          -- Wait: k = 4 gives 3*16 - 2 = 46 = 2 * 23! Handled below cleanly via hpow2_inj!
          simp only [okCEdge, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
            Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
          refine ⟨⟨⟨hne1, hne2⟩, hne3⟩, ?_⟩
          by_cases h1 : sh.comp u = sh.comp w
          · by_cases h2 : (sh.off u : ℤ) - 4 ≤ (sh.off w : ℤ)
            · right; intro h3; exact hcomp_no ⟨h1, h2, h3⟩
            · left; right; exact h2
          · left; left; exact h1
        have hBC_disj : ∀ u (w : Fin 6), C u = w.val → B u ≠ w.val ∧ B w ≠ u.val := by
          intro u w hcu
          rw [hC_iff] at hcu
          constructor
          · intro hbu; rw [hB_iff] at hbu
            exact hrel' w 2 1 (by decide) (by decide) (by rw [← hcu, hbu, pow_one])
          · intro hbw; rw [hB_iff] at hbw
            have h9 : a' w ^ 9 = a' w ^ 2 := by
              rw [show 9 = 3 * 3 by rfl, pow_mul, hbw, hcu]
            exact hrel' w 9 2 (by decide) (by decide) h9
        have ht1 : ∀ u v w : Fin 6, (sh.next u).val = v.val → B u = w.val → C v = w.val := by
          intro u v w huv hbu
          rw [hsh_A] at huv; rw [hB_iff] at hbu; rw [hC_iff]
          rw [← huv, pow_right_comm, hbu]
        have ht2 : ∀ u v w : Fin 6, (sh.next u).val = v.val → C v = w.val → B u = w.val := by
          intro u v w huv hcv
          rw [hsh_A] at huv; rw [hC_iff] at hcv; rw [hB_iff]
          apply hpow2_inj; dsimp only
          rw [pow_right_comm, huv, hcv]
        have ht3 : ∀ u v w : Fin 6, B u = w.val → C v = w.val → (sh.next u).val = v.val := by
          intro u v w hbu hcv
          rw [hB_iff] at hbu; rw [hC_iff] at hcv; rw [hsh_A]
          apply hpow3_inj; dsimp only
          rw [pow_right_comm, hbu, hcv]
        have ht4 : ∀ v w z : Fin 6, C v = w.val → (sh.next w).val = z.val → B v = z.val := by
          intro v w z hcv hwz
          rw [hC_iff] at hcv; rw [hsh_A] at hwz; rw [hB_iff]
          exact hcv.trans hwz
        have ht5 : ∀ v w z : Fin 6, B v = z.val → (sh.next w).val = z.val → C v = w.val := by
          intro v w z hbv hwz
          rw [hB_iff] at hbv; rw [hsh_A] at hwz; rw [hC_iff]
          exact hbv.trans hwz.symm
        have ht6 : ∀ v w z : Fin 6, B v = z.val → C v = w.val → (sh.next w).val = z.val := by
          intro v w z hbv hcv
          rw [hB_iff] at hbv; rw [hC_iff] at hcv; rw [hsh_A]
          exact hcv.symm.trans hbv
        have hbStep_eq (f : Fin 6 → ℕ) (x : ℕ) :
            bStep (listOfFn6 f) x = if h : x < 6 then f ⟨x, h⟩ else 6 := by
          dsimp [bStep]; split_ifs with h
          · exact getF_listOfFn6 f ⟨x, h⟩
          · rfl
        have hbStep_lt (f : Fin 6 → ℕ) (x : ℕ) (h : bStep (listOfFn6 f) x < 6) :
            ∃ hx : x < 6, bStep (listOfFn6 f) x = f ⟨x, hx⟩ := by
          rw [hbStep_eq] at h ⊢
          by_cases hx : x < 6
          · exact ⟨hx, dif_pos hx⟩
          · rw [dif_neg hx] at h; omega
        have hbStep_B (x : Fin 6) : bStep (listOfFn6 B) x.val = B x := by
          rw [hbStep_eq, dif_pos x.isLt]
        have hbStep_C (x : Fin 6) : bStep (listOfFn6 C) x.val = C x := by
          rw [hbStep_eq, dif_pos x.isLt]
        have hb_full : validBFull sh (listOfFn6 B) = true := by
          have hA_inj : ∀ u₁ u₂ : Fin 6, (sh.next u₁).val < 6 → sh.next u₁ = sh.next u₂ → u₁ = u₂ := by
            rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
          unfold validBFull
          rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
          constructor
          · intro s _
            simp only [hbStep_B, Bool.and_eq_true, bne_iff_ne]
            have h1 : B s ≠ s.val := fun h => by
              have := (hB_iff s s).mp h; exact hrel' s 3 1 (by decide) (by decide) (by simpa using this)
            have h2 : bStep (listOfFn6 B) (B s) ≠ s.val := by
              intro h
              obtain ⟨h1l, heq1⟩ := hbStep_lt B (B s) (by omega)
              have hb1 := (hB_iff s ⟨B s, h1l⟩).mp rfl
              have hb2 := (hB_iff ⟨B s, h1l⟩ s).mp (heq1.symm.trans h)
              exact hrel' s 9 1 (by decide) (by decide)
                (by calc a' s ^ 9 = (a' s ^ 3) ^ 3 := by rw [← pow_mul]
                      _ = a' ⟨B s, h1l⟩ ^ 3 := by rw [hb1]
                      _ = a' s ^ 1 := by rw [hb2, pow_one])
            have h3 : bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)) ≠ s.val := by
              intro h
              obtain ⟨h2l, heq2⟩ := hbStep_lt B (bStep (listOfFn6 B) (B s)) (by omega)
              obtain ⟨h1l, heq1⟩ := hbStep_lt B (B s) h2l
              let b1 : Fin 6 := ⟨B s, h1l⟩
              let b2 : Fin 6 := ⟨bStep (listOfFn6 B) (B s), h2l⟩
              have hb1 : a' s ^ 3 = a' b1 := (hB_iff s b1).mp rfl
              have hb2 : a' b1 ^ 3 = a' b2 := (hB_iff b1 b2).mp heq1.symm
              have hb3 : a' b2 ^ 3 = a' s := (hB_iff b2 s).mp (heq2.symm.trans h)
              exact hrel' s 27 1 (by decide) (by decide)
                (by calc a' s ^ 27 = ((a' s ^ 3) ^ 3) ^ 3 := by rw [← pow_mul, ← pow_mul]
                      _ = (a' b1 ^ 3) ^ 3 := by rw [hb1]
                      _ = a' b2 ^ 3 := by rw [hb2]
                      _ = a' s ^ 1 := by rw [hb3, pow_one])
            have h4 : bStep (listOfFn6 B) (bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s))) ≠ s.val := by
              intro h
              obtain ⟨h3l, heq3⟩ := hbStep_lt B (bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s))) (by omega)
              obtain ⟨h2l, heq2⟩ := hbStep_lt B (bStep (listOfFn6 B) (B s)) h3l
              obtain ⟨h1l, heq1⟩ := hbStep_lt B (B s) h2l
              let b1 : Fin 6 := ⟨B s, h1l⟩
              let b2 : Fin 6 := ⟨bStep (listOfFn6 B) (B s), h2l⟩
              let b3 : Fin 6 := ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)), h3l⟩
              have hb1 : a' s ^ 3 = a' b1 := (hB_iff s b1).mp rfl
              have hb2 : a' b1 ^ 3 = a' b2 := (hB_iff b1 b2).mp heq1.symm
              have hb3 : a' b2 ^ 3 = a' b3 := (hB_iff b2 b3).mp heq2.symm
              have hb4 : a' b3 ^ 3 = a' s := (hB_iff b3 s).mp (heq3.symm.trans h)
              exact hrel' s 81 1 (by decide) (by decide)
                (by calc a' s ^ 81 = (((a' s ^ 3) ^ 3) ^ 3) ^ 3 := by rw [← pow_mul, ← pow_mul, ← pow_mul]
                      _ = ((a' b1 ^ 3) ^ 3) ^ 3 := by rw [hb1]
                      _ = (a' b2 ^ 3) ^ 3 := by rw [hb2]
                      _ = a' b3 ^ 3 := by rw [hb3]
                      _ = a' s ^ 1 := by rw [hb4, pow_one])
            have hstep2 : (if h2l : bStep (listOfFn6 B) (B s) < 6 then
                !(sh.comp s == sh.comp ⟨bStep (listOfFn6 B) (B s), h2l⟩ &&
                  (sh.off s : ℤ) - 2 ≤ (sh.off ⟨bStep (listOfFn6 B) (B s), h2l⟩ : ℤ) &&
                  (sh.off ⟨bStep (listOfFn6 B) (B s), h2l⟩ : ℤ) ≤ (sh.off s : ℤ) + 3) else true) = true := by
              split_ifs with h2l
              · obtain ⟨h1l, h2eq⟩ := hbStep_lt B (B s) h2l
                set w : Fin 6 := ⟨bStep (listOfFn6 B) (B s), h2l⟩
                have hw_pow : a' w = a' s ^ 9 := by
                  have hb1 := (hB_iff s ⟨B s, h1l⟩).mp rfl
                  have hb2 := (hB_iff ⟨B s, h1l⟩ w).mp h2eq.symm
                  rw [← hb2, ← hb1, ← pow_mul]
                simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                  decide_eq_false_iff_not]
                by_cases hc : sh.comp s = sh.comp w
                · by_cases hlo : (sh.off s : ℤ) - 2 ≤ (sh.off w : ℤ)
                  · right; intro hhi
                    by_cases hle : sh.off s ≤ sh.off w
                    · have hp := (hsh_pow s w hc).1 hle
                      have heq : a' s ^ (2 ^ (sh.off w - sh.off s)) = a' s ^ 9 := hp.symm.trans hw_pow
                      set k := sh.off w - sh.off s
                      have hk : k ≤ 3 := by omega
                      interval_cases k
                      · exact hrel' s 1 9 (by decide) (by decide) heq
                      · exact hrel' s 2 9 (by decide) (by decide) heq
                      · exact hrel' s 4 9 (by decide) (by decide) heq
                      · exact hrel' s 8 9 (by decide) (by decide) heq
                    · have hp := (hsh_pow s w hc).2 (by omega)
                      have heq : a' w ^ (9 * 2 ^ (sh.off s - sh.off w)) = a' w ^ 1 := by
                        rw [mul_comm, pow_mul, ← hp, ← hw_pow, pow_one]
                      set k := sh.off s - sh.off w
                      have hk : k ≤ 2 := by omega
                      interval_cases k
                      · exact hrel' w 9 1 (by decide) (by decide) heq
                      · exact hrel' w 18 1 (by decide) (by decide) heq
                      · exact hrel' w 36 1 (by decide) (by decide) heq
                  · left; right; exact hlo
                · left; left; exact hc
              · rfl
            have hstep3 : (if h3l : bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)) < 6 then
                !(sh.comp s == sh.comp ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)), h3l⟩ &&
                  (sh.off s : ℤ) ≤ (sh.off ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)), h3l⟩ : ℤ) &&
                  (sh.off ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)), h3l⟩ : ℤ) ≤ (sh.off s : ℤ) + 5)
                else true) = true := by
              split_ifs with h3l
              · obtain ⟨h2l, h3eq⟩ := hbStep_lt B (bStep (listOfFn6 B) (B s)) h3l
                obtain ⟨h1l, h2eq⟩ := hbStep_lt B (B s) h2l
                set w : Fin 6 := ⟨bStep (listOfFn6 B) (bStep (listOfFn6 B) (B s)), h3l⟩
                have hw_pow : a' w = a' s ^ 27 := by
                  have hb1 := (hB_iff s ⟨B s, h1l⟩).mp rfl
                  have hb2 := (hB_iff ⟨B s, h1l⟩ ⟨bStep (listOfFn6 B) (B s), h2l⟩).mp h2eq.symm
                  have hb3 := (hB_iff ⟨bStep (listOfFn6 B) (B s), h2l⟩ w).mp h3eq.symm
                  rw [← hb3, ← hb2, ← hb1, ← pow_mul, ← pow_mul]
                simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                  decide_eq_false_iff_not]
                by_cases hc : sh.comp s = sh.comp w
                · by_cases hlo : (sh.off s : ℤ) ≤ (sh.off w : ℤ)
                  · right; intro hhi
                    have hp := (hsh_pow s w hc).1 (by omega)
                    have heq : a' s ^ (2 ^ (sh.off w - sh.off s)) = a' s ^ 27 := hp.symm.trans hw_pow
                    set k := sh.off w - sh.off s
                    have hk : k ≤ 5 := by omega
                    interval_cases k
                    · exact hrel' s 1 27 (by decide) (by decide) heq
                    · exact hrel' s 2 27 (by decide) (by decide) heq
                    · exact hrel' s 4 27 (by decide) (by decide) heq
                    · exact hrel' s 8 27 (by decide) (by decide) heq
                    · exact hrel' s 16 27 (by decide) (by decide) heq
                    · exact hrel' s 32 27 (by decide) (by decide) heq
                  · left; right; exact hlo
                · left; left; exact hc
              · rfl
            exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hstep2⟩, hstep3⟩
          · intro x _
            by_cases hv : (sh.next x).val < 6
            · rw [dif_pos hv]
              dsimp only
              let v : Fin 6 := ⟨(sh.next x).val, hv⟩
              have hxv : a' x ^ 2 = a' v := (hsh_A x v).mp rfl
              rw [getF_listOfFn6 B x, getF_listOfFn6 B v, Bool.and_eq_true]
              constructor
              · by_cases hbx : B x < 6
                · rw [dif_pos hbx, Bool.and_eq_true]
                  have hbx_eq : a' x ^ 3 = a' ⟨B x, hbx⟩ := (hB_iff x ⟨B x, hbx⟩).mp rfl
                  constructor
                  · by_cases habx : (sh.next ⟨B x, hbx⟩).val < 6
                    · rw [if_pos habx, beq_iff_eq]
                      have ha_eq : a' ⟨B x, hbx⟩ ^ 2 = a' ⟨(sh.next ⟨B x, hbx⟩).val, habx⟩ :=
                        (hsh_A ⟨B x, hbx⟩ ⟨(sh.next ⟨B x, hbx⟩).val, habx⟩).mp rfl
                      exact (hB_iff v ⟨(sh.next ⟨B x, hbx⟩).val, habx⟩).mpr
                        (by rw [← hxv, pow_right_comm, hbx_eq, ha_eq])
                    · rw [if_neg habx]
                  · by_cases hbv : B v < 6
                    · rw [if_pos hbv, beq_iff_eq]
                      have hbv_eq : a' v ^ 3 = a' ⟨B v, hbv⟩ := (hB_iff v ⟨B v, hbv⟩).mp rfl
                      exact (hsh_A ⟨B x, hbx⟩ ⟨B v, hbv⟩).mpr
                        (by rw [← hbx_eq, pow_right_comm, hxv, hbv_eq])
                    · rw [if_neg hbv]
                · rw [dif_neg hbx]
              · by_cases hbv : B v < 6
                · rw [dif_pos hbv]
                  by_cases hpbv : (shapePrev sh ⟨B v, hbv⟩).val < 6
                  · rw [if_pos hpbv, beq_iff_eq]
                    have hbv_eq : a' v ^ 3 = a' ⟨B v, hbv⟩ := (hB_iff v ⟨B v, hbv⟩).mp rfl
                    have hp_eq : (sh.next ⟨(shapePrev sh ⟨B v, hbv⟩).val, hpbv⟩).val = B v :=
                      (shapePrev_spec sh hA_inj ⟨(shapePrev sh ⟨B v, hbv⟩).val, hpbv⟩ ⟨B v, hbv⟩).mp rfl
                    have ha_eq : a' ⟨(shapePrev sh ⟨B v, hbv⟩).val, hpbv⟩ ^ 2 = a' ⟨B v, hbv⟩ :=
                      (hsh_A _ _).mp hp_eq
                    exact (hB_iff x ⟨(shapePrev sh ⟨B v, hbv⟩).val, hpbv⟩).mpr
                      (hpow2_inj (by dsimp only; rw [pow_right_comm, hxv, hbv_eq, ha_eq]))
                  · rw [if_neg hpbv]
                · rw [dif_neg hbv]
            · rw [dif_neg hv]
        have hc_full : validCFull sh (listOfFn6 B) (listOfFn6 C) = true := by
          unfold validCFull
          rw [List.all_eq_true]
          intro s _
          simp only [hbStep_C, getF_listOfFn6, Bool.and_eq_true, bne_iff_ne]
          have h1 : C s ≠ s.val := fun h => by
            have := (hC_iff s s).mp h; exact hrel' s 3 2 (by decide) (by decide) this
          have h2 : bStep (listOfFn6 C) (C s) ≠ s.val := by
            intro h
            obtain ⟨h1l, heq1⟩ := hbStep_lt C (C s) (by omega)
            have hc1 := (hC_iff s ⟨C s, h1l⟩).mp rfl
            have hc2 := (hC_iff ⟨C s, h1l⟩ s).mp (heq1.symm.trans h)
            have h9 : a' s ^ 9 = a' s ^ 4 := by
              calc a' s ^ 9 = (a' s ^ 3) ^ 3 := by rw [← pow_mul]
                _ = (a' ⟨C s, h1l⟩ ^ 2) ^ 3 := by rw [hc1]
                _ = (a' ⟨C s, h1l⟩ ^ 3) ^ 2 := pow_right_comm ..
                _ = (a' s ^ 2) ^ 2 := by rw [hc2]
                _ = a' s ^ 4 := by rw [← pow_mul]
            exact hrel' s 9 4 (by decide) (by decide) h9
          have h3 : bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s)) ≠ s.val := by
            intro h
            obtain ⟨h2l, heq2⟩ := hbStep_lt C (bStep (listOfFn6 C) (C s)) (by omega)
            obtain ⟨h1l, heq1⟩ := hbStep_lt C (C s) h2l
            let c1 : Fin 6 := ⟨C s, h1l⟩
            let c2 : Fin 6 := ⟨bStep (listOfFn6 C) (C s), h2l⟩
            have hc1 : a' s ^ 3 = a' c1 ^ 2 := (hC_iff s c1).mp rfl
            have hc2 : a' c1 ^ 3 = a' c2 ^ 2 := (hC_iff c1 c2).mp heq1.symm
            have hc3 : a' c2 ^ 3 = a' s ^ 2 := (hC_iff c2 s).mp (heq2.symm.trans h)
            have h27 : a' s ^ 27 = a' s ^ 8 := by
              calc a' s ^ 27 = (a' s ^ 3) ^ 9 := by rw [← pow_mul]
                _ = (a' c1 ^ 2) ^ 9 := by rw [hc1]
                _ = (a' c1 ^ 3) ^ 6 := by rw [← pow_mul, ← pow_mul]
                _ = (a' c2 ^ 2) ^ 6 := by rw [hc2]
                _ = (a' c2 ^ 3) ^ 4 := by rw [← pow_mul, ← pow_mul]
                _ = (a' s ^ 2) ^ 4 := by rw [hc3]
                _ = a' s ^ 8 := by rw [← pow_mul]
            exact hrel' s 27 8 (by decide) (by decide) h27
          have h4 : bStep (listOfFn6 C) (bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s))) ≠ s.val := by
            intro h
            obtain ⟨h3l, heq3⟩ := hbStep_lt C (bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s))) (by omega)
            obtain ⟨h2l, heq2⟩ := hbStep_lt C (bStep (listOfFn6 C) (C s)) h3l
            obtain ⟨h1l, heq1⟩ := hbStep_lt C (C s) h2l
            let c1 : Fin 6 := ⟨C s, h1l⟩
            let c2 : Fin 6 := ⟨bStep (listOfFn6 C) (C s), h2l⟩
            let c3 : Fin 6 := ⟨bStep (listOfFn6 C) (bStep (listOfFn6 C) (C s)), h3l⟩
            have hc1 : a' s ^ 3 = a' c1 ^ 2 := (hC_iff s c1).mp rfl
            have hc2 : a' c1 ^ 3 = a' c2 ^ 2 := (hC_iff c1 c2).mp heq1.symm
            have hc3 : a' c2 ^ 3 = a' c3 ^ 2 := (hC_iff c2 c3).mp heq2.symm
            have hc4 : a' c3 ^ 3 = a' s ^ 2 := (hC_iff c3 s).mp (heq3.symm.trans h)
            have h81 : a' s ^ 81 = a' s ^ 16 := by
              calc a' s ^ 81 = (a' s ^ 3) ^ 27 := by rw [← pow_mul]
                _ = (a' c1 ^ 2) ^ 27 := by rw [hc1]
                _ = (a' c1 ^ 3) ^ 18 := by rw [← pow_mul, ← pow_mul]
                _ = (a' c2 ^ 2) ^ 18 := by rw [hc2]
                _ = (a' c2 ^ 3) ^ 12 := by rw [← pow_mul, ← pow_mul]
                _ = (a' c3 ^ 2) ^ 12 := by rw [hc3]
                _ = (a' c3 ^ 3) ^ 8 := by rw [← pow_mul, ← pow_mul]
                _ = (a' s ^ 2) ^ 8 := by rw [hc4]
                _ = a' s ^ 16 := by rw [← pow_mul]
            exact hrel' s 81 16 (by decide) (by decide) h81
          have hbc2 : bStep (listOfFn6 C) (bStep (listOfFn6 C) (B s)) ≠ s.val := by
            intro h
            obtain ⟨h2l, heq2⟩ := hbStep_lt C (bStep (listOfFn6 C) (B s)) (by omega)
            obtain ⟨h1l, heq1⟩ := hbStep_lt C (B s) h2l
            let b1 : Fin 6 := ⟨B s, h1l⟩
            let c1 : Fin 6 := ⟨bStep (listOfFn6 C) (B s), h2l⟩
            have hb1 : a' s ^ 3 = a' b1 := (hB_iff s b1).mp rfl
            have hc1 : a' b1 ^ 3 = a' c1 ^ 2 := (hC_iff b1 c1).mp heq1.symm
            have hc2 : a' c1 ^ 3 = a' s ^ 2 := (hC_iff c1 s).mp (heq2.symm.trans h)
            have h27 : a' s ^ 27 = a' s ^ 4 := by
              calc a' s ^ 27 = (a' s ^ 3) ^ 9 := by rw [← pow_mul]
                _ = a' b1 ^ 9 := by rw [hb1]
                _ = (a' b1 ^ 3) ^ 3 := by rw [← pow_mul]
                _ = (a' c1 ^ 2) ^ 3 := by rw [hc1]
                _ = (a' c1 ^ 3) ^ 2 := pow_right_comm ..
                _ = (a' s ^ 2) ^ 2 := by rw [hc2]
                _ = a' s ^ 4 := by rw [← pow_mul]
            exact hrel' s 27 4 (by decide) (by decide) h27
          have hstep2 : (if h2l : bStep (listOfFn6 C) (C s) < 6 then
              !(sh.comp s == sh.comp ⟨bStep (listOfFn6 C) (C s), h2l⟩ &&
                (sh.off s : ℤ) - 4 ≤ (sh.off ⟨bStep (listOfFn6 C) (C s), h2l⟩ : ℤ) &&
                (sh.off ⟨bStep (listOfFn6 C) (C s), h2l⟩ : ℤ) ≤ (sh.off s : ℤ) + 3) else true) = true := by
            split_ifs with h2l
            · obtain ⟨h1l, h2eq⟩ := hbStep_lt C (C s) h2l
              set w : Fin 6 := ⟨bStep (listOfFn6 C) (C s), h2l⟩
              have hw_pow : a' w ^ 4 = a' s ^ 9 := by
                have hc1 := (hC_iff s ⟨C s, h1l⟩).mp rfl
                have hc2 := (hC_iff ⟨C s, h1l⟩ w).mp h2eq.symm
                calc a' w ^ 4 = (a' w ^ 2) ^ 2 := by rw [← pow_mul]
                  _ = (a' ⟨C s, h1l⟩ ^ 3) ^ 2 := by rw [← hc2]
                  _ = (a' ⟨C s, h1l⟩ ^ 2) ^ 3 := pow_right_comm ..
                  _ = (a' s ^ 3) ^ 3 := by rw [← hc1]
                  _ = a' s ^ 9 := by rw [← pow_mul]
              simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
                decide_eq_false_iff_not]
              by_cases hc : sh.comp s = sh.comp w
              · by_cases hlo : (sh.off s : ℤ) - 4 ≤ (sh.off w : ℤ)
                · right; intro hhi
                  by_cases hle : sh.off s ≤ sh.off w
                  · have hp := (hsh_pow s w hc).1 hle
                    have heq : a' s ^ (4 * 2 ^ (sh.off w - sh.off s)) = a' s ^ 9 := by
                      rw [mul_comm, pow_mul, ← hp, hw_pow]
                    set k := sh.off w - sh.off s
                    have hk : k ≤ 3 := by omega
                    interval_cases k
                    · exact hrel' s 4 9 (by decide) (by decide) heq
                    · exact hrel' s 8 9 (by decide) (by decide) heq
                    · exact hrel' s 16 9 (by decide) (by decide) heq
                    · exact hrel' s 32 9 (by decide) (by decide) heq
                  · have hp := (hsh_pow s w hc).2 (by omega)
                    have heq : a' w ^ (9 * 2 ^ (sh.off s - sh.off w)) = a' w ^ 4 := by
                      rw [mul_comm, pow_mul, ← hp, ← hw_pow]
                    set k := sh.off s - sh.off w
                    have hk : k ≤ 4 := by omega
                    interval_cases k
                    · exact hrel' w 9 4 (by decide) (by decide) heq
                    · exact hrel' w 18 4 (by decide) (by decide) heq
                    · exact hrel' w 36 4 (by decide) (by decide) heq
                    · exact hrel' w 72 4 (by decide) (by decide) heq
                    · exact hrel' w 144 4 (by decide) (by decide) heq
                · left; right; exact hlo
              · left; left; exact hc
            · rfl
          exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hbc2⟩, hstep2⟩
        exact ⟨hB_le6, hC_le6, hB_inj, hC_inj, hB_asym, hC_asym, hB_edge, hC_edge, hBC_disj,
          ht1, ht2, ht3, ht4, ht5, ht6, hb_full, hc_full⟩
      -- Apply checkB_sound!
      have hA_inj : ∀ u₁ u₂ : Fin 6, (sh.next u₁).val < 6 → sh.next u₁ = sh.next u₂ → u₁ = u₂ := by
        rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      have hchkB : checkB sh 6 [] 0 = true := by
        rcases hsh_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact dfs_shapes_6_51_42_33.1
        · exact dfs_shapes_6_51_42_33.2.1
        · exact dfs_shapes_6_51_42_33.2.2.1
        · exact dfs_shapes_6_51_42_33.2.2.2
        · exact dfs_shapes_411_321_222.1
        · exact dfs_shapes_411_321_222.2.1
        · exact dfs_shapes_411_321_222.2.2
      have hbc_bnd : countBelow B 6 + countBelow C 6 ≤ sh.bound :=
        checkB_sound sh hA_inj B C hvalid 6 le_rfl (by simpa [prefixRev, countBelow] using hchkB)
      -- Connect countBelow B 6 = cntB and countBelow C 6 = cntC!
      have hcnt_eq : ∀ (f : Fin 6 → ℕ) (P : Fin 6 → Prop) [DecidablePred P],
          (∀ i, f i < 6 ↔ P (σ i)) →
          countBelow f 6 = ((univ : Finset (Fin 6)).filter P).card := by
        intro f P _ hiff
        have h1 : countBelow f 6 = ((univ : Finset (Fin 6)).filter fun i => f i < 6).card := by
          have h := range_filter_length_eq_fin_card 6 (fun i => decide (f i < 6))
          unfold countBelow
          simpa using h
        rw [h1]
        refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
        · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (hiff i).mp (mem_filter.mp hi).2⟩
        · intro i₁ _ i₂ _ h; exact σ.injective h
        · intro j hj
          refine ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, (hiff (σ.symm j)).mpr ?_⟩, σ.apply_symm_apply j⟩
          simpa using (mem_filter.mp hj).2
      have hB_eq : countBelow B 6 = cntB :=
        hcnt_eq B hasB fun i => by
          rw [hB_lt6_iff i]; constructor
          · rintro ⟨j, hj⟩; exact ⟨σ j, hj⟩
          · rintro ⟨j, hj⟩; exact ⟨σ.symm j, by simpa [a'] using hj⟩
      have hC_eq : countBelow C 6 = cntC :=
        hcnt_eq C hasC fun i => by
          rw [hC_lt6_iff i]; constructor
          · rintro ⟨j, hj⟩; exact ⟨σ j, hj⟩
          · rintro ⟨j, hj⟩; exact ⟨σ.symm j, by simpa [a'] using hj⟩
      omega
  exact exists_perm_six_of_sum_le_29 a (show ∑ p ∈ incPairs, (slots p).card ≤ 29 by omega)

/- Part 7: Single-class dispatch and main theorem -/

private theorem exists_perm_six_single_class {G : Type*} [CommGroup G] [Finite G]
    (hsmall : ∀ g : G, orderOf g ∉ Icc 2 7) (a : Fin 6 → G) (ha : Function.Injective a)
    (hclass : ∀ i, zpowers (a i) = zpowers (a 0)) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i : Fin 6 => a (σ i) ^ (i.val + 1)) := by
  have hmem (i : Fin 6) : a i ∈ zpowers (a 0) := (hclass i) ▸ mem_zpowers (a i)
  have hbase : a 0 ≠ 1 := by
    intro hx
    have h := hmem 1
    rw [hx, zpowers_one_eq_bot, mem_bot] at h
    exact ha.ne (show (0 : Fin 6) ≠ 1 by decide) (hx.trans h.symm)
  have hord_eq (i : Fin 6) : orderOf (a i) = orderOf (a 0) := Nat.dvd_antisymm
    (orderOf_dvd_of_mem_zpowers (hmem i))
    (orderOf_dvd_of_mem_zpowers ((hclass i).symm ▸ mem_zpowers (a 0)))
  rcases order_cases_six hsmall hbase with h | h | h | h | h | h | h | h
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_small_order a ha hclass (by simp [h])
  · exact exists_perm_six_large_order hsmall a ha fun i => (hord_eq i).symm ▸ h

private theorem main_H2 : OMA.R_arxiv_1811_10503_R2_H1_R1.H2 := by
  intro G _ _ hsmall A hA hblocked
  classical
  let e : A ≃ Fin 6 := Fintype.equivFinOfCardEq (by simpa using hA)
  let a : Fin 6 → G := fun i => (e.symm i).val
  have ha : Function.Injective a := fun _ _ h => e.symm.injective (Subtype.ext h)
  have harange : Set.range a = (A : Set G) := by
    ext g; constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).property
    · intro hg; exact ⟨e ⟨g, hg⟩, by simp [a]⟩
  have hcompanion (i : Fin 6) : ∃ j, i ≠ j ∧ zpowers (a i) = zpowers (a j) := by
    obtain ⟨g, hg, hgi, k, hk, hk6, he⟩ := hblocked (a i) (e.symm i).property
    have hg' : g ∈ Set.range a := harange ▸ hg
    obtain ⟨j, hj⟩ := hg'
    refine ⟨j, ?_, ?_⟩
    · rintro rfl; exact hgi hj.symm
    · apply zpowers_eq_of_small_power_collision (n := 6) hsmall
        (i := 6) (j := k) (by decide) (by decide) (by omega) (by omega)
      rwa [hj]
  rcases partition_six (fun i => zpowers (a i)) hcompanion with
    hsingle | ⟨σ, h01, h23, h34, h45, hsep⟩ | ⟨σ, h01, h12, h34, h45, hsep⟩ |
    ⟨σ, h01, h23, h45, hs02, hs04, hs24⟩
  · -- Case (6): single class
    obtain ⟨τ, hτ⟩ := exists_perm_six_single_class hsmall a ha hsingle
    refine ⟨a ∘ τ, ha.comp τ.injective, ?_, hτ⟩
    rw [Set.range_comp, τ.surjective.range_eq, Set.image_univ, harange]
  · -- Case (4, 2): pair (σ 0, σ 1) in slots {1, 6}, quad (σ 2..5) in slots {2, 3, 4, 5}
    let x := a (σ 0)
    let y := a (σ 1)
    have hxy : x ≠ y := (ha.comp σ.injective).ne (by decide)
    have hor := either_pair_orientation (n := 6) hsmall hxy (r := 1) (s := 6) (by decide) (by decide)
    let p1 : G := if x ^ 1 ≠ y ^ 6 then x else y
    let p6 : G := if x ^ 1 ≠ y ^ 6 then y else x
    have hp16 : p1 ^ 1 ≠ p6 ^ 6 := by
      by_cases h : x ^ 1 ≠ y ^ 6
      · dsimp only [p1, p6]; rw [if_pos h, if_pos h]; exact h
      · dsimp only [p1, p6]; rw [if_neg h, if_neg h]; exact hor.resolve_left h
    have hp_pair : (p1 = x ∧ p6 = y) ∨ (p1 = y ∧ p6 = x) := by
      dsimp [p1, p6]; split_ifs <;> simp
    let q : Fin 4 → G := fun j => a (σ ⟨j.val + 2, by omega⟩)
    have hq_inj : Function.Injective q := fun i j h => by
      have hfin := σ.injective (ha h)
      have hv := congrArg Fin.val hfin
      dsimp at hv; exact Fin.ext (by omega)
    have hq_class (j : Fin 4) : zpowers (q j) = zpowers (q 0) := by
      fin_cases j
      · rfl
      · exact h23.symm
      · exact (h23.trans h34).symm
      · exact (h23.trans (h34.trans h45)).symm
    obtain ⟨τ, hτ⟩ := exists_perm_four_slots2345 hsmall q hq_inj hq_class
    let b : Fin 6 → G := fun i =>
      if i = 0 then p1
      else if h : i.val < 5 then q (τ ⟨i.val - 1, by omega⟩)
      else p6
    have hb_class (i : Fin 6) :
        (i = 0 ∨ i = 5) → zpowers (b i) = zpowers x := by
      rintro (rfl | rfl) <;> rcases hp_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp [b, h1, h2, x, y, h01.symm]
    have hb_class_mid (i : Fin 6) (hi0 : i ≠ 0) (hi5 : i ≠ 5) :
        zpowers (b i) = zpowers (a (σ 2)) := by
      have hlt : i.val < 5 := by have := i.isLt; omega
      simp only [b, hi0, ↓reduceIte, hlt, ↓reduceDIte]
      exact hq_class _
    have hb_inj : Function.Injective b := by
      intro i j hij
      by_cases hi : i = 0 ∨ i = 5
      · by_cases hj : j = 0 ∨ j = 5
        · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · rfl
          · exfalso; rcases hp_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [b, h1, h2] at hij
            · exact hxy hij
            · exact hxy hij.symm
          · exfalso; rcases hp_pair with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [b, h1, h2] at hij
            · exact hxy hij.symm
            · exact hxy hij
          · rfl
        · exfalso
          have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
          have hj5 : j ≠ 5 := fun h => hj (Or.inr h)
          exact hsep ((hb_class i hi).symm.trans ((congrArg zpowers hij).trans (hb_class_mid j hj0 hj5)))
      · by_cases hj : j = 0 ∨ j = 5
        · exfalso
          have hi0 : i ≠ 0 := fun h => hi (Or.inl h)
          have hi5 : i ≠ 5 := fun h => hi (Or.inr h)
          exact hsep ((hb_class j hj).symm.trans ((congrArg zpowers hij.symm).trans (hb_class_mid i hi0 hi5)))
        · have hi0 : i ≠ 0 := fun h => hi (Or.inl h)
          have hi5 : i ≠ 5 := fun h => hi (Or.inr h)
          have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
          have hj5 : j ≠ 5 := fun h => hj (Or.inr h)
          have hi_lt : i.val < 5 := by have := i.isLt; omega
          have hj_lt : j.val < 5 := by have := j.isLt; omega
          simp only [b, hi0, hj0, ↓reduceIte, hi_lt, hj_lt, ↓reduceDIte] at hij
          have hv := congrArg Fin.val (τ.injective (hq_inj hij))
          dsimp at hv; exact Fin.ext (by omega)
    have hb_range : Set.range b = (A : Set G) := by
      have hr : Set.range (a ∘ σ) = (A : Set G) := by
        rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, harange]
      rw [← hr]
      ext g; constructor
      · rintro ⟨i, rfl⟩
        by_cases hi0 : i = 0
        · subst hi0; rcases hp_pair with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [b, h1, x, y]
        · by_cases hi5 : i = 5
          · subst hi5; rcases hp_pair with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp [b, h2, x, y]
          · have hlt : i.val < 5 := by have := i.isLt; omega
            simp only [b, hi0, ↓reduceIte, hlt, ↓reduceDIte]
            exact ⟨⟨(τ ⟨i.val - 1, by omega⟩).val + 2, by omega⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk0 : k = 0
        · subst hk0; rcases hp_pair with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact ⟨0, by simp [b, h1, x]⟩
          · exact ⟨5, by simp [b, h2, x]⟩
        · by_cases hk1 : k = 1
          · subst hk1; rcases hp_pair with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact ⟨5, by simp [b, h2, y]⟩
            · exact ⟨0, by simp [b, h1, y]⟩
          · have hk_ge : 2 ≤ k.val := by have := k.isLt; omega
            have hk_lt : k.val < 6 := k.isLt
            let j : Fin 4 := τ.symm ⟨k.val - 2, by omega⟩
            refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
            have hne0 : (⟨j.val + 1, by omega⟩ : Fin 6) ≠ 0 := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hlt5 : (⟨j.val + 1, by omega⟩ : Fin 6).val < 5 := by dsimp; omega
            simp only [b, hne0, ↓reduceIte, hlt5, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
              Equiv.apply_symm_apply, j, q]
            congr 2; exact Fin.ext (by dsimp; omega)
    have hb_pow : Function.Injective (fun i : Fin 6 => b i ^ (i.val + 1)) := by
      intro i j hij
      dsimp only at hij
      have hzp := zpowers_eq_of_small_power_collision (n := 6) hsmall
        (by omega) (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) hij
      by_cases hi : i = 0 ∨ i = 5
      · by_cases hj : j = 0 ∨ j = 5
        · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · rfl
          · exact (hp16 (by simpa [b] using hij)).elim
          · exact (hp16 (by simpa [b] using hij.symm)).elim
          · rfl
        · exfalso
          exact hsep ((hb_class i hi).symm.trans (hzp.trans (hb_class_mid j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h)))))
      · by_cases hj : j = 0 ∨ j = 5
        · exfalso
          exact hsep ((hb_class j hj).symm.trans (hzp.symm.trans (hb_class_mid i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h)))))
        · have hi0 : i ≠ 0 := fun h => hi (Or.inl h)
          have hi5 : i ≠ 5 := fun h => hi (Or.inr h)
          have hj0 : j ≠ 0 := fun h => hj (Or.inl h)
          have hj5 : j ≠ 5 := fun h => hj (Or.inr h)
          have hi_lt : i.val < 5 := by have := i.isLt; omega
          have hj_lt : j.val < 5 := by have := j.isLt; omega
          simp only [b, hi0, hj0, ↓reduceIte, hi_lt, hj_lt, ↓reduceDIte] at hij
          have heq_i : i.val + 1 = (i.val - 1) + 2 := by omega
          have heq_j : j.val + 1 = (j.val - 1) + 2 := by omega
          rw [heq_i, heq_j] at hij
          have hfin : (⟨i.val - 1, by omega⟩ : Fin 4) = ⟨j.val - 1, by omega⟩ := hτ hij
          have hv := congrArg Fin.val hfin
          dsimp at hv; exact Fin.ext (by omega)
    exact ⟨b, hb_inj, hb_range, hb_pow⟩
  · -- Case (3, 3): first triple in {1, 2, 3}, second triple in {4, 5, 6}
    let t1 : Fin 3 → G := fun j => a (σ ⟨j.val, by omega⟩)
    let t2 : Fin 3 → G := fun j => a (σ ⟨j.val + 3, by omega⟩)
    have ht1_inj : Function.Injective t1 := fun i j h => by
      have hv := congrArg Fin.val (σ.injective (ha h)); dsimp at hv; exact Fin.ext hv
    have ht2_inj : Function.Injective t2 := fun i j h => by
      have hv := congrArg Fin.val (σ.injective (ha h)); dsimp at hv; exact Fin.ext (by omega)
    have ht1_c (j : Fin 3) : zpowers (t1 j) = zpowers (t1 0) := by
      fin_cases j
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
    have ht2_c (j : Fin 3) : zpowers (t2 j) = zpowers (t2 0) := by
      fin_cases j
      · rfl
      · exact h34.symm
      · exact (h34.trans h45).symm
    obtain ⟨τ₁, hτ₁⟩ := exists_perm_three_slots123 hsmall t1 ht1_inj ht1_c
    obtain ⟨τ₂, hτ₂⟩ := exists_perm_three_slots456 hsmall t2 ht2_inj ht2_c
    let b : Fin 6 → G := fun i =>
      if h : i.val < 3 then t1 (τ₁ ⟨i.val, h⟩) else t2 (τ₂ ⟨i.val - 3, by omega⟩)
    have hb_inj : Function.Injective b := by
      intro i j hij
      dsimp [b] at hij
      split_ifs at hij with hi hj hj
      · have hv := congrArg Fin.val (τ₁.injective (ht1_inj hij)); dsimp at hv; exact Fin.ext hv
      · exact (hsep ((ht1_c _).symm.trans ((congrArg zpowers hij).trans (ht2_c _)))).elim
      · exact (hsep ((ht1_c _).symm.trans ((congrArg zpowers hij.symm).trans (ht2_c _)))).elim
      · have hv := congrArg Fin.val (τ₂.injective (ht2_inj hij)); dsimp at hv; exact Fin.ext (by omega)
    have hb_range : Set.range b = (A : Set G) := by
      have hr : Set.range (a ∘ σ) = (A : Set G) := by
        rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, harange]
      rw [← hr]
      ext g; constructor
      · rintro ⟨i, rfl⟩
        dsimp [b]; split_ifs with hi
        · exact ⟨⟨(τ₁ ⟨i.val, hi⟩).val, by omega⟩, rfl⟩
        · exact ⟨⟨(τ₂ ⟨i.val - 3, by omega⟩).val + 3, by omega⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        by_cases hk : k.val < 3
        · let j : Fin 3 := τ₁.symm ⟨k.val, hk⟩
          refine ⟨⟨j.val, by omega⟩, ?_⟩
          simp [b, j.isLt, j, t1]
        · let j : Fin 3 := τ₂.symm ⟨k.val - 3, by omega⟩
          refine ⟨⟨j.val + 3, by omega⟩, ?_⟩
          have hnot : ¬ (j.val + 3 < 3) := by omega
          simp only [b, hnot, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply, j, t2]
          congr 2; exact Fin.ext (by dsimp; omega)
    have hb_pow : Function.Injective (fun i : Fin 6 => b i ^ (i.val + 1)) := by
      intro i j hij
      dsimp only at hij
      have hzp := zpowers_eq_of_small_power_collision (n := 6) hsmall
        (by omega) (by have := i.isLt; omega) (by omega) (by have := j.isLt; omega) hij
      dsimp [b] at hij hzp
      split_ifs at hij hzp with hi hj hj
      · have hfin : (⟨i.val, hi⟩ : Fin 3) = ⟨j.val, hj⟩ := hτ₁ hij
        have hv := congrArg Fin.val hfin
        dsimp at hv; exact Fin.ext hv
      · exact (hsep ((ht1_c _).symm.trans (hzp.trans (ht2_c _)))).elim
      · exact (hsep ((ht1_c _).symm.trans (hzp.symm.trans (ht2_c _)))).elim
      · have heq_i : i.val + 1 = (i.val - 3) + 4 := by omega
        have heq_j : j.val + 1 = (j.val - 3) + 4 := by omega
        rw [heq_i, heq_j] at hij
        have hfin : (⟨i.val - 3, by omega⟩ : Fin 3) = ⟨j.val - 3, by omega⟩ := hτ₂ hij
        have hv := congrArg Fin.val hfin
        dsimp at hv; exact Fin.ext (by omega)
    exact ⟨b, hb_inj, hb_range, hb_pow⟩
  · -- Case (2, 2, 2): three pairs via exists_distinct_powers_of_pairs 3
    let lo : Fin 3 → Fin 6 := fun j => ⟨2 * j.val, by have := j.isLt; omega⟩
    let hi : Fin 3 → Fin 6 := fun j => ⟨2 * j.val + 1, by have := j.isLt; omega⟩
    let x : Fin 3 → G := a ∘ σ ∘ lo
    let y : Fin 3 → G := a ∘ σ ∘ hi
    have hne (j : Fin 3) : x j ≠ y j := by
      apply (ha.comp σ.injective).ne
      intro h; have hv := congrArg Fin.val h; dsimp [lo, hi] at hv; omega
    have hsame (j : Fin 3) : zpowers (x j) = zpowers (y j) := by
      fin_cases j
      · exact h01
      · exact h23
      · exact h45
    have hdistinct (i j : Fin 3) (hij : i ≠ j) : zpowers (x i) ≠ zpowers (x j) := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hs02
      · exact hs04
      · exact hs02.symm
      · exact (hij rfl).elim
      · exact hs24
      · exact hs04.symm
      · exact hs24.symm
      · exact (hij rfl).elim
    have hr : Set.range x ∪ Set.range y = Set.range (a ∘ σ) := by
      ext g; constructor
      · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨lo j, rfl⟩
        · exact ⟨hi j, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr ⟨0, rfl⟩
        · exact Or.inl ⟨1, rfl⟩
        · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl ⟨2, rfl⟩
        · exact Or.inr ⟨2, rfl⟩
    rw [Set.range_comp a (σ : Fin 6 → Fin 6), σ.surjective.range_eq, Set.image_univ, harange] at hr
    obtain ⟨b, hb, hbr, hpow⟩ := exists_distinct_powers_of_pairs 3 hsmall x y hne hsame hdistinct
    exact ⟨b, hb, hbr.trans hr, hpow⟩

end OMA.SunSix

theorem OMA.solution : OMA.R_arxiv_1811_10503_R2_H1_R1.H2 :=
  OMA.SunSix.main_H2
