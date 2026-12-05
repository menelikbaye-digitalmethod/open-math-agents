import OMAStatements.S_mo_426940
import Mathlib

open OMA.S_mo_426940 

theorem L_layer (r m : ℕ) (hm : m ≤ r) : L (layer r m) = Finset.univ.filter (fun x => x.card ≤ m) := by
  ext x
  simp only [L, layer, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← hy]; exact Finset.card_le_card hxy
  · intro hx
    obtain ⟨y, hxy, hy⟩ := Finset.exists_superset_card_eq hx (by simpa using hm)
    exact ⟨y, hy, hxy⟩

theorem plus_layer (r m : ℕ) (hm : m ≤ r) : plus (layer r m) = layer r (m + 1) := by
  rw [plus, L_layer r m hm]
  ext x
  simp only [layer, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_le]
  constructor
  · rintro ⟨hx, hmin⟩
    by_contra hne
    have hgt : m + 1 < x.card := by omega
    obtain ⟨a, ha⟩ : x.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := hmin (x.erase a) (by rw [Finset.card_erase_of_mem ha]; omega) (Finset.erase_subset a x)
    have hmem : a ∈ x.erase a := by rw [h1]; exact ha
    exact Finset.notMem_erase a x hmem
  · intro hx
    refine ⟨by omega, fun y hy hyx => ?_⟩
    exact Finset.eq_of_subset_of_card_le hyx (by omega)

theorem plus_last (r : ℕ) : plus (layer r (r + 1)) = layer r 0 := by
  have h0 : layer r (r + 1) = ∅ := by
    ext x
    simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := Finset.card_le_univ x
    simp at this; omega
  rw [h0]
  have hL : L (∅ : Finset (Finset (Fin r))) = ∅ := by simp [L]
  rw [plus, hL, Finset.sdiff_empty]
  ext x
  rw [Finset.mem_filter, layer, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, Finset.card_eq_zero, true_implies, forall_const]
  constructor
  · intro h
    first
      | exact (h ∅ (Finset.mem_univ _) (Finset.empty_subset x)).symm
      | exact (h ∅ (Finset.empty_subset x)).symm
  · rintro rfl
    first
      | exact fun y _ hy => Finset.subset_empty.mp hy
      | exact fun y hy => Finset.subset_empty.mp hy

theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro r k hk n
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (show k < r + 2 by omega)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmlt : (k + n) % (r + 2) < r + 2 := Nat.mod_lt _ (by omega)
    have hstep : (k + (n + 1)) % (r + 2) = ((k + n) % (r + 2) + 1) % (r + 2) := by
      rw [← Nat.add_assoc, Nat.add_mod (k + n) 1, Nat.mod_eq_of_lt (show 1 < r + 2 by omega)]
    rw [hstep]
    by_cases h : (k + n) % (r + 2) ≤ r
    · rw [plus_layer r _ h, Nat.mod_eq_of_lt (show (k + n) % (r + 2) + 1 < r + 2 by omega)]
    · have he : (k + n) % (r + 2) = r + 1 := by omega
      rw [he, plus_last, show r + 1 + 1 = r + 2 by omega, Nat.mod_self]
