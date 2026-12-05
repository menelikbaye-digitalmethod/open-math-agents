import OMAStatements.S_mo_476276
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_476276.main := by
  intro r k l hl
  constructor
  · intro n B hB hT
    have hdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint (fun i => (B i).powersetCard l) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro T hTi hTj
      rw [Finset.mem_powersetCard] at hTi hTj
      exact hij (hT T hTi.2 i j hTi.1 hTj.1)
    have hcard : ((Finset.univ : Finset (Fin r)).biUnion (fun i => (B i).powersetCard l)).card = r * k.choose l := by
      rw [Finset.card_biUnion hdisj]
      simp [Finset.card_powersetCard, hB]
    have hsub : (Finset.univ : Finset (Fin r)).biUnion (fun i => (B i).powersetCard l) ⊆ (Finset.univ : Finset (Fin n)).powersetCard l := by
      intro T hT'
      rw [Finset.mem_biUnion] at hT'
      obtain ⟨i, _, hi⟩ := hT'
      rw [Finset.mem_powersetCard] at hi ⊢
      exact ⟨Finset.subset_univ _, hi.2⟩
    have := Finset.card_le_card hsub
    rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at this
    exact this
  · have hlt : ∀ (i : Fin r) (j : Fin k), i.val * k + j.val < r * k := by
      intro i j
      have h1 : (i.val + 1) * k ≤ r * k := Nat.mul_le_mul_right k i.isLt
      have := j.isLt
      nlinarith
    let g : Fin r → Fin k → Fin (r * k) := fun i j => ⟨i.val * k + j.val, hlt i j⟩
    refine ⟨fun i => Finset.univ.image (g i), ?_, ?_⟩
    · intro i
      rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro a b hab
      simp only [g, Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
    · intro T hTc i j hi hj
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨t, ht⟩ := hne
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (hi ht)
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp (hj ht)
      have hv : i.val * k + a.val = j.val * k + b.val := by
        have := congrArg Fin.val (ha.trans hb.symm)
        simpa [g] using this
      have ha' := a.isLt
      have hb' := b.isLt
      apply Fin.ext
      have h1 : (i.val * k + a.val) / k = i.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha', zero_add]
      have h2 : (j.val * k + b.val) / k = j.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', zero_add]
      rw [← h1, ← h2, hv]
