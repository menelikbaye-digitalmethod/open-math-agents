import FormalConjectures.ErdosProblems.«611»

/-! A clique of leaves with private groups of non-neighbors for the centers. -/

open Finset SimpleGraph

theorem OMA.solution : type_of% @Erdos611.erdos_611.variants.bollobas_erdos_sharp := by
  classical
  intro m hm
  have hm₁ : 1 ≤ m := by omega
  let e : (Fin m × Option (Fin (m - 1))) ≃ Fin (m ^ 2) := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [Nat.sub_add_cancel hm₁, pow_two])
  let part (v : Fin (m ^ 2)) : Fin m := (e.symm v).1
  let leaf (v : Fin (m ^ 2)) : Prop := (e.symm v).2 ≠ none
  let center (i : Fin m) : Fin (m ^ 2) := e (i, none)
  let G : SimpleGraph (Fin (m ^ 2)) := fromRel fun x y => leaf x ∧ (leaf y ∨ part x ≠ part y)
  have adj (x y : Fin (m ^ 2)) :
      G.Adj x y ↔ x ≠ y ∧ ((leaf x ∧ leaf y) ∨ (part x ≠ part y ∧ (leaf x ∨ leaf y))) := by
    simp only [G, fromRel_adj]; grind
  have center_part (i : Fin m) : part (center i) = i := by simp [part, center]
  have center_not_leaf (i : Fin m) : ¬ leaf (center i) := by simp [leaf, center]
  have eq_center (v : Fin (m ^ 2)) (hv : (e.symm v).2 = none) : center (part v) = v :=
    e.symm.injective (by simpa [center, part, Prod.ext_iff] using hv.symm)
  have center_adj (i : Fin m) (x : Fin (m ^ 2)) :
      G.Adj (center i) x ↔ part x ≠ i ∧ leaf x := by
    rw [adj]; have := center_part i; have := center_not_leaf i; grind
  let leaves (I : Finset (Fin m)) := univ.filter fun x : Fin (m ^ 2) => part x ∈ I ∧ leaf x
  have lc (I : Finset (Fin m)) : I.card * (m - 1) ≤ (leaves I).card := by
    simpa using Finset.card_le_card_of_injOn (s := I ×ˢ (univ : Finset (Fin (m - 1))))
      (fun p => e (p.1, some p.2)) (fun p hp => by simp_all [leaves, part, leaf])
      (fun p _ q _ h => by simpa [Prod.ext_iff] using e.injective h)
  let L := leaves univ
  let K (i : Fin m) := insert (center i) (leaves (univ.erase i))
  have mem_L (x : Fin (m ^ 2)) : x ∈ L ↔ leaf x := by simp [L, leaves]
  have mem_K (i : Fin m) (x : Fin (m ^ 2)) : x ∈ K i ↔ x = center i ∨ (part x ≠ i ∧ leaf x) := by
    simp [K, leaves]
  have hLc : m * (m - 1) ≤ L.card := by simpa using lc univ
  have hKc (i : Fin m) : (m - 1) * (m - 1) + 1 ≤ (K i).card := by
    have h := lc (univ.erase i)
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] at h
    rw [card_insert_of_notMem (by simp [leaves, center_not_leaf])]
    omega
  have cL : G.IsClique (L : Set (Fin (m ^ 2))) := by
    intro x hx y hy hne
    simp only [Finset.mem_coe, mem_L] at hx hy
    rw [adj]; grind
  have cK (i : Fin m) : G.IsClique (K i : Set (Fin (m ^ 2))) := by
    intro x hx y hy hne
    simp only [Finset.mem_coe, mem_K] at hx hy
    have := center_part i; have := center_not_leaf i
    rw [adj]; grind
  have cs {S : Finset (Fin (m ^ 2))} (hS : G.IsClique (S : Set (Fin (m ^ 2))))
      {i : Fin m} (hi : center i ∈ S) : S ⊆ K i := fun x hx => by
    rw [mem_K]
    by_cases he : x = center i
    · exact .inl he
    · exact .inr ((center_adj i x).1 (hS hi hx (Ne.symm he)))
  have mK (i : Fin m) : Maximal (fun S : Finset (Fin (m ^ 2)) =>
      G.IsClique (S : Set (Fin (m ^ 2)))) (K i) :=
    ⟨cK i, fun S hS h => cs hS (h (mem_insert_self _ _))⟩
  have mL : Maximal (fun S : Finset (Fin (m ^ 2)) =>
      G.IsClique (S : Set (Fin (m ^ 2)))) L := by
    refine ⟨cL, fun S hS hsub x hx => (mem_L x).2 ?_⟩
    by_contra hn
    obtain ⟨i, rfl⟩ : ∃ i, x = center i := ⟨_, (eq_center x hn).symm⟩
    have hy := hsub ((mem_L (e (i, some ⟨0, by omega⟩))).2 (by simp [leaf]))
    have := (center_adj i _).1 (hS hx hy fun h => center_not_leaf i (by rw [h]; simp [leaf]))
    simp [part] at this
  have bL : G.IsBigMaximalClique L := ⟨mL, by have := Nat.mul_le_mul hm (show 1 ≤ m - 1 by omega); omega⟩
  have bK (i : Fin m) : G.IsBigMaximalClique (K i) :=
    ⟨mK i, by have := Nat.mul_le_mul (show 1 ≤ m - 1 by omega) (show 1 ≤ m - 1 by omega); have := hKc i; omega⟩
  refine ⟨G, ?_, ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    by_cases h : ∃ i, center i ∈ S
    · obtain ⟨i, hi⟩ := h
      have := cs hS.1 hi
      rw [le_antisymm this (hS.2 (cK i) this)]
      have := Nat.cast_le (α := ℝ) |>.2 (hKc i)
      push_cast [Nat.cast_sub hm₁] at this
      nlinarith
    · have hsub : S ⊆ L := fun x hx => (mem_L x).2 fun hn => h ⟨part x, by simpa only [eq_center x hn] using hx⟩
      rw [le_antisymm hsub (hS.2 cL hsub)]
      have := Nat.cast_le (α := ℝ) |>.2 hLc
      push_cast [Nat.cast_sub hm₁] at this
      have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  · unfold SimpleGraph.cliqueTransversalNumber
    refine le_csInf ⟨_, univ, fun S hS => ?_, rfl⟩ ?_
    · exact (card_pos.1 (by have := hS.2; omega)).imp fun v hv => ⟨hv, mem_univ v⟩
    · rintro _ ⟨T, hT, rfl⟩
      by_contra! hs
      obtain ⟨v, hv, hvT⟩ := hT _ bL
      obtain ⟨w, hw, hwT⟩ := hT _ (bK (part v))
      obtain rfl := (card_le_one_iff.1 (by omega : T.card ≤ 1) hvT hwT)
      rcases (mem_K _ _).1 hw with h | h
      · exact center_not_leaf _ (by rw [← h]; exact (mem_L _).1 hv)
      · exact h.1 rfl
