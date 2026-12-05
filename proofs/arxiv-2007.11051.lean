import OMAStatements.S_arxiv_2007_11051

open Finset OMA.S_arxiv_2007_11051

private theorem neighbors_large {n : ℕ} {m : Fin n → Fin n}
    (hm : Function.Injective m) {S : Finset (Fin n)} (hS : 1 < S.card) :
    closedNeighbors m S = univ := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hS
  ext v
  simp only [closedNeighbors, mem_filter, mem_univ, true_and, iff_true]
  by_cases h : m a = v
  · exact ⟨b, hb, Or.inr fun h' => hab (hm (h.trans h'.symm))⟩
  · exact ⟨a, ha, Or.inr h⟩

private theorem neighbors_fixed {n : ℕ} {m : Fin n → Fin n} {a : Fin n}
    (h : m a = a) : closedNeighbors m {a} = univ := by
  ext v
  simp [closedNeighbors, h]

private theorem neighbors_moved {n : ℕ} {m : Fin n → Fin n} {a : Fin n}
    (h : m a ≠ a) : closedNeighbors m {a} = univ.erase (m a) := by
  ext v
  simp [closedNeighbors, h, ne_comm]

private theorem draconian_iff {n : ℕ} (hn : 2 < n) (m : Fin n → Fin n)
    (hm : Function.Involutive m) (s : Sym (Fin n) (n - 1)) :
    ¬ Draconian m s ↔ ∃ a, m a ≠ a ∧ s = Sym.replicate (n - 1) a := by
  classical
  have bound (S : Finset (Fin n)) :
      ((s : Multiset (Fin n)).filter fun v => v ∈ S).card ≤ n - 1 := by
    exact (Multiset.card_le_card (Multiset.filter_le (fun v => v ∈ S) s.val)).trans_eq s.property
  constructor
  · intro hs
    simp only [Draconian, not_forall, not_lt] at hs
    obtain ⟨S, hS, hlarge⟩ := hs
    have hone : S.card = 1 := by
      by_contra h
      have big : 1 < S.card := by have := card_pos.mpr hS; omega
      rw [neighbors_large hm.injective big, card_univ, Fintype.card_fin] at hlarge
      have := bound S
      omega
    obtain ⟨a, rfl⟩ := card_eq_one.mp hone
    have moved : m a ≠ a := by
      intro h
      rw [neighbors_fixed h, card_univ, Fintype.card_fin] at hlarge
      have := bound {a}
      omega
    rw [neighbors_moved moved, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at hlarge
    have all : (s.val.filter fun v => v ∈ ({a} : Finset (Fin n))) = s.val :=
      Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
        (s.property.le.trans hlarge)
    exact ⟨a, moved, Sym.eq_replicate_iff.mpr fun v hv =>
      mem_singleton.mp (Multiset.filter_eq_self.mp all v hv)⟩
  · rintro ⟨a, moved, rfl⟩ h
    have hh := h {a} (singleton_nonempty a)
    rw [neighbors_moved moved, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Sym.coe_replicate] at hh
    have he : (Multiset.replicate (n - 1) a).filter (fun v => v ∈ ({a} : Finset (Fin n))) =
        Multiset.replicate (n - 1) a :=
      Multiset.filter_eq_self.mpr fun v hv => mem_singleton.mpr
        ((Multiset.mem_replicate.mp hv).2)
    rw [he, Multiset.card_replicate] at hh
    exact Nat.lt_irrefl _ hh

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_11051.main := by
  intro n hn m hm
  classical
  let bad := (univ : Finset (Sym (Fin n) (n - 1))).filter fun s => ¬ Draconian m s
  let good := (univ : Finset (Sym (Fin n) (n - 1))).filter (Draconian m)
  have hsum : good.card + bad.card = (2 * (n - 1)).choose (n - 1) := by
    rw [show good.card + bad.card = (univ : Finset (Sym (Fin n) (n - 1))).card from
      card_filter_add_card_filter_not _]
    rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
    congr 1
    omega
  have nz : n - 1 ≠ 0 := by omega
  let f : Fin n ↪ Sym (Fin n) (n - 1) :=
    ⟨Sym.replicate (n - 1), Sym.replicate_right_injective nz⟩
  have hbad : bad = (univ.filter fun v => m v ≠ v).map f := by
    ext s
    simp only [bad, mem_filter, mem_univ, true_and, mem_map, draconian_iff hn m hm]
    exact exists_congr fun a => and_congr_right fun _ => eq_comm
  have hg : good.card = Nat.card {s : Sym (Fin n) (n - 1) // Draconian m s} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hbad, card_map, hg] at hsum
  omega
