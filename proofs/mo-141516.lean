import OMAStatements.S_mo_141516
import Mathlib

open OMA.S_mo_141516 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141516.main) := by
  intro h
  obtain ⟨M, hM⟩ := h 2 (1/2) (by norm_num)
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (M + 4) := ⟨_, rfl⟩
  let f : Fin (2*t) → Finset (Fin (2*t+1)) := fun i => {0, i.succ}
  have finj : Function.Injective f := by
    intro a b hab
    have h1 : a.succ ∈ f b := by
      rw [← hab]; simp [f]
    simp [f, Fin.succ_ne_zero] at h1
    exact h1
  let E := Finset.univ.image f
  have hE : E.card = 2*t := by
    simp [E, Finset.card_image_of_injective _ finj]
  have h2 : ∀ e ∈ E, e.card = 2 := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact Finset.card_pair (Fin.succ_ne_zero i).symm
  have hc : IsConnectedHypergraph E := by
    intro u v
    have a : ∀ u : Fin (2*t+1), Relation.ReflTransGen (fun x y => ∃ e ∈ E, x ∈ e ∧ y ∈ e) u 0 := by
      intro u
      refine Fin.cases ?_ (fun i => ?_) u
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [f], by simp [f]⟩
    have b : ∀ v : Fin (2*t+1), Relation.ReflTransGen (fun x y => ∃ e ∈ E, x ∈ e ∧ y ∈ e) 0 v := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [f], by simp [f]⟩
    exact (a u).trans (b v)
  have key : ∀ F ⊆ E, ((F.biUnion id).card = t+1 ↔ F.card = t) := by
    intro F hF
    obtain ⟨A, _, rfl⟩ := Finset.subset_image_iff.1 hF
    rw [Finset.card_image_of_injective _ finj]
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
      omega
    · have : (A.image f).biUnion id = insert 0 (A.image Fin.succ) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_insert]
        constructor
        · rintro ⟨e, ⟨i, hi, rfl⟩, hx⟩
          simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · exact Or.inr ⟨i, hi, hx.symm⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · obtain ⟨i, hi⟩ := hA
            exact ⟨f i, ⟨i, hi, rfl⟩, by simp [f]⟩
          · exact ⟨f i, ⟨i, hi, rfl⟩, by simp [f]⟩
      rw [this, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]),
        Finset.card_image_of_injective _ (Fin.succ_injective _)]
      omega
  have hs : subgraphs E (t+1) = E.powersetCard t := by
    ext F
    simp only [subgraphs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact and_congr_right (key F)
  have ho : oddCount E (t+1) = 0 := by
    unfold oddCount
    rw [hs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro F hF
    rw [(Finset.mem_powersetCard.1 hF).2]
    omega
  have he : evenCount E (t+1) = (2*t).choose t := by
    unfold evenCount
    rw [hs, Finset.filter_true_of_mem, Finset.card_powersetCard, hE]
    intro F hF
    rw [(Finset.mem_powersetCard.1 hF).2]
    omega
  have hd : (delta E (t+1)).natAbs = (2*t).choose t := by
    unfold delta
    rw [ho, he]
    simp
  have hbig : 2^t ≤ (2*t).choose t := by
    have h1 := Nat.four_pow_lt_mul_centralBinom t (by omega)
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    have h3 : t ≤ 2^t := (Nat.lt_two_pow_self).le
    have h4 : (4:ℕ)^t = 2^t * 2^t := by
      rw [← mul_pow]; norm_num
    have h5 : 2^t * 2^t < 2^t * (2*t).choose t := by
      rw [← h4]
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ h3)
    exact (Nat.lt_of_mul_lt_mul_left h5).le
  have hb : t < bits E := by
    have h1 : t < Nat.size (delta E (t+1)).natAbs := by
      rw [hd, Nat.lt_size]; exact hbig
    unfold bits
    exact lt_of_lt_of_le h1 (Finset.le_sup (f := fun w => Nat.size (delta E w).natAbs) (Finset.mem_range.2 (by omega)))
  have := hM _ E h2 hc (by omega)
  rw [hE] at this
  have hb' : (t:ℝ) < (bits E : ℝ) := by exact_mod_cast hb
  push_cast at this
  linarith
