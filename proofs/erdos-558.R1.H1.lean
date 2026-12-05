import OMAReductions.R_erdos_558_R1
import Mathlib

open OMA.S_erdos_558

theorem OMA.solution : OMA.R_erdos_558_R1.H1 := by
  unfold OMA.R_erdos_558_R1.H1
  intro k s t hk hs ht
  have hex : ∃ m, Forces k s t m := by
    obtain ⟨a, ha⟩ : ∃ a, a = k * s := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = (t - 1) * (k * 2 ^ a) + 1 := ⟨_, rfl⟩
    refine ⟨a + b, ?_⟩
    intro c
    let A : Finset (Fin (a + b)) := Finset.univ.map (Fin.castAddEmb b)
    let B : Finset (Fin (a + b)) := Finset.univ.map (Fin.natAddEmb a)
    have hA : A.card = a := by simp [A]
    have hB : B.card = b := by simp [B]
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      simp only [A, B, Finset.mem_map, Finset.mem_univ, true_and] at hxA hxB
      obtain ⟨i, rfl⟩ := hxA
      obtain ⟨j, hj⟩ := hxB
      have h1 := congrArg Fin.val hj
      have h2 := i.isLt
      simp at h1
      omega
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hcol : ∀ v ∈ B, ∃ p : Fin k × Finset (Fin (a + b)),
        p.2 ⊆ A ∧ p.2.card = s ∧ ∀ u ∈ p.2, c s(u, v) = p.1 := by
      intro v _
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty
      obtain ⟨i, -, hi⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (s := A) (t := Finset.univ) (f := fun u => c s(u, v)) (n := s)
        (by intro x _; exact Finset.mem_univ _) hne (by simp [hA, ha])
      obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hi
      exact ⟨(i, S), fun u hu => (Finset.mem_filter.mp (hS hu)).1, hSc,
        fun u hu => (Finset.mem_filter.mp (hS hu)).2⟩
    choose! g hg using hcol
    let Tset : Finset (Fin k × Finset (Fin (a + b))) := Finset.univ ×ˢ A.powerset
    have hTcard : Tset.card = k * 2 ^ a := by
      simp [Tset, Finset.card_product, Finset.card_powerset, hA]
    obtain ⟨p, -, hp⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := B) (t := Tset) (f := g) (n := t - 1)
      (by
        intro v hv
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mpr (hg v hv).1⟩)
      (by rw [hTcard, hB, hb]; exact Nat.lt_succ_of_le (Nat.le_of_eq (Nat.mul_comm _ _)))
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
      (show t ≤ (B.filter fun x => g x = p).card by omega)
    obtain ⟨v0, hv0⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    have hv0' := Finset.mem_filter.mp (hT hv0)
    have hp0 := hg v0 hv0'.1
    rw [hv0'.2] at hp0
    refine ⟨p.1, p.2, T, ?_, hp0.2.1, hTc, ?_⟩
    · exact Finset.disjoint_of_subset_left hp0.1
        (Finset.disjoint_of_subset_right (fun x hx => (Finset.mem_filter.mp (hT hx)).1) hAB)
    · intro u hu v hv
      have hv' := Finset.mem_filter.mp (hT hv)
      have h3 := (hg v hv'.1).2.2
      rw [hv'.2] at h3
      exact h3 u hu
  have hmem := Nat.sInf_mem hex
  exact hmem
