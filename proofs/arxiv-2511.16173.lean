import OMAStatements.S_arxiv_2511_16173
import Mathlib
open OMA.S_arxiv_2511_16173 in
theorem OMA.count_lt {N : ℕ} (I : Finset (Fin N)) :
    2 * ((I ×ˢ I).filter (fun p : Fin N × Fin N => p.1 < p.2)).card = I.card * I.card - I.card := by
  rw [← Finset.offDiag_card]
  have h1 : (I ×ˢ I).filter (fun p : Fin N × Fin N => p.1 < p.2) = I.offDiag.filter (fun p => p.1 < p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, b, ne_of_lt c⟩, c⟩
    · rintro ⟨⟨a, b, _⟩, c⟩; exact ⟨⟨a, b⟩, c⟩
  rw [h1, ← Finset.card_filter_add_card_filter_not (s := I.offDiag) (fun p : Fin N × Fin N => p.1 < p.2)]
  have h2 : (I.offDiag.filter (fun p : Fin N × Fin N => ¬ p.1 < p.2)).card = (I.offDiag.filter (fun p : Fin N × Fin N => p.1 < p.2)).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨a, b, c⟩, d⟩ := hp
      exact ⟨⟨b, a, Ne.symm c⟩, lt_of_le_of_ne (not_lt.mp d) (Ne.symm c)⟩
    · intro a _ b _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      obtain ⟨⟨a, b, c⟩, d⟩ := hp
      exact ⟨⟨b, a, Ne.symm c⟩, not_lt.mpr (le_of_lt d)⟩
  omega

open OMA.S_arxiv_2511_16173 in
theorem OMA.eq_filter {N : ℕ} (I : Finset (Fin N)) :
    containingDiagonals I = (I ×ˢ I).filter (fun p : Fin N × Fin N => p.1 < p.2) := by
  classical
  ext ⟨i, j⟩
  simp only [containingDiagonals, Finset.product_eq_sprod, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, hsub⟩
    refine ⟨?_, hlt⟩
    have hij : i ≠ j := ne_of_lt hlt
    by_contra hn
    rw [not_and_or] at hn
    rcases hn with hi | hj
    · have := @hsub (fun k => if k = i then some 1 else none) (by
        intro a ha b hb
        have : a ≠ i := fun h => hi (h ▸ ha)
        have : b ≠ i := fun h => hi (h ▸ hb)
        simp [*])
      simp [hij.symm] at this
    · have := @hsub (fun k => if k = j then some 1 else none) (by
        intro a ha b hb
        have : a ≠ j := fun h => hj (h ▸ ha)
        have : b ≠ j := fun h => hj (h ▸ hb)
        simp [*])
      simp [hij] at this
  · rintro ⟨⟨hi, hj⟩, hlt⟩
    exact ⟨hlt, fun z hz => hz i hi j hj⟩

open OMA.S_arxiv_2511_16173 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16173.main := by
  intro N I _
  rw [OMA.eq_filter]
  have h := OMA.count_lt I
  have : I.card * I.card - I.card = I.card * (I.card - 1) := by
    rw [Nat.mul_sub_one]
  omega
