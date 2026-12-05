import OMAStatements.S_mo_87775
import Mathlib

namespace OMA.P_mo_87775

open Module

lemma low {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] {n : ℕ}
    (U : Fin n → Submodule k V) (s : Finset (Fin n)) :
    ∑ i ∈ s, finrank k (U i) + finrank k V
      ≤ finrank k ↥(⨅ i ∈ s, U i) + s.card * finrank k V := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (⨅ i ∈ (∅ : Finset (Fin n)), U i) = ⊤ from by simp]
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iInf_insert, Finset.card_insert_of_notMem ha]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨅ i ∈ s, U i)
    have h2 := Submodule.finrank_le (U a ⊔ ⨅ i ∈ s, U i)
    have h3 : (s.card + 1) * finrank k V = s.card * finrank k V + finrank k V := by ring
    rw [h3]
    linarith

/-- extension of the codimension vector by zero -/
def cx (n : ℕ) (c : Fin n → ℕ) (l : ℕ) : ℕ := if h : l < n then c ⟨l, h⟩ else 0

/-- partial sums of the codimensions -/
def P (n : ℕ) (c : Fin n → ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, cx n c l

lemma P_n (n : ℕ) (c : Fin n → ℕ) : P n c n = ∑ i, c i := by
  unfold P
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cx]

lemma P_le (n : ℕ) (c : Fin n → ℕ) (i : ℕ) (hi : i ≤ n) : P n c i ≤ P n c n := by
  unfold P
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hi)

lemma P_succ (n : ℕ) (c : Fin n → ℕ) (i : Fin n) : P n c (i + 1) = P n c i + c i := by
  unfold P
  rw [Finset.sum_range_succ]
  simp [cx]

lemma find_block (n : ℕ) (c : Fin n → ℕ) (j : ℕ) :
    ∀ m, m ≤ n → j < P n c m → ∃ i, ∃ _ : i < n, P n c i ≤ j ∧ j < P n c (i + 1) := by
  intro m
  induction m with
  | zero =>
    intro _ h
    simp [P] at h
  | succ m ih =>
    intro hm h
    by_cases h' : j < P n c m
    · exact ih (by omega) h'
    · exact ⟨m, by omega, by omega, h⟩

lemma blocks (n r : ℕ) (c : Fin n → ℕ) (hc : ∑ i, c i = r) :
    ∃ T : Fin n → Finset (Fin (r + 1)), (∀ i, (T i).card = r + 1 - c i)
      ∧ ∀ j : Fin (r + 1), (∀ i, j ∈ T i) → j = Fin.last r := by
  have hPn : P n c n = r := by rw [P_n, hc]
  have hb1 : ∀ i : Fin n, P n c i < r + 1 := fun i => by
    have := P_le n c i i.2.le
    omega
  have hb2 : ∀ i : Fin n, P n c (i + 1) < r + 1 := fun i => by
    have := P_le n c (i + 1) i.2
    omega
  refine ⟨fun i => (Finset.Ico (⟨P n c i, hb1 i⟩ : Fin (r + 1)) ⟨P n c (i + 1), hb2 i⟩)ᶜ, ?_, ?_⟩
  · intro i
    rw [Finset.card_compl, Fintype.card_fin, Fin.card_Ico]
    have := P_succ n c i
    simp only
    omega
  · intro j hj
    by_contra hne
    have hjr : j.val < r := by
      have := j.2
      have h2 : j.val ≠ r := fun h => hne (Fin.ext h)
      omega
    obtain ⟨i, hi, h1, h2⟩ := find_block n c j.val n le_rfl (by rw [hPn]; exact hjr)
    have h3 := hj ⟨i, hi⟩
    rw [Finset.mem_compl, Finset.mem_Ico] at h3
    exact h3 ⟨h1, h2⟩

end OMA.P_mo_87775

theorem OMA.solution : type_of% @OMA.S_mo_87775.main := by
  intro k _ V _ _ _ r n hn hV m hm hsum
  classical
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hsum' : ∑ i, m i = n' * r + n' + 1 := by
    rw [hsum]
    simp
    ring
  constructor
  · let b : Module.Basis (Fin (r + 1)) k V := Module.finBasisOfFinrankEq k V hV
    have hcm : ∑ i : Fin (n' + 1), (r + 1 - m i) = r := by
      have h1 : ∑ i : Fin (n' + 1), (r + 1 - m i) + ∑ i, m i = (n' + 1) * (r + 1) := by
        rw [← Finset.sum_add_distrib]
        have : ∀ i : Fin (n' + 1), r + 1 - m i + m i = r + 1 := fun i =>
          Nat.sub_add_cancel (hm i)
        simp [this]
      have h2 : (n' + 1) * (r + 1) = n' * r + n' + r + 1 := by ring
      omega
    obtain ⟨T, hcard, hcov⟩ := OMA.P_mo_87775.blocks (n' + 1) r (fun i => r + 1 - m i) hcm
    refine ⟨fun i => Submodule.span k (b '' (T i : Set (Fin (r + 1)))), ?_, ?_⟩
    · intro i
      have h1 := finrank_span_eq_card (R := k)
        (b.linearIndependent.comp (Subtype.val : (T i) → Fin (r + 1)) Subtype.val_injective)
      rw [Set.range_comp, Subtype.range_coe_subtype, Fintype.card_coe] at h1
      have h2 := hcard i
      have h3 := hm i
      have h1' : Module.finrank k ↥(Submodule.span k (b '' (T i : Set (Fin (r + 1)))))
          = (T i).card := h1
      rw [h1']
      omega
    · have hle : (⨅ i, Submodule.span k (b '' (T i : Set (Fin (r + 1)))))
          ≤ Submodule.span k (b '' {Fin.last r}) := by
        intro v hv
        rw [Submodule.mem_iInf] at hv
        rw [Module.Basis.mem_span_image]
        intro j hj
        have : j = Fin.last r := hcov j fun i => by
          have := (b.mem_span_image.1 (hv i)) hj
          exact Finset.mem_coe.1 this
        exact this
      have h1 := Submodule.finrank_mono hle
      rw [Set.image_singleton] at h1
      have h2 := finrank_span_singleton (K := k) (b.ne_zero (Fin.last r))
      have h3 : Module.finrank k
          ↥(⨅ i, Submodule.span k (b '' (T i : Set (Fin (r + 1))))) ≤ 1 := by
        rw [h2] at h1
        exact h1
      have h4 : (Module.finrank k
          ↥(⨅ i, Submodule.span k (b '' (T i : Set (Fin (r + 1))))) : ℤ) ≤ 1 := by
        exact_mod_cast h3
      linarith
  · rintro p ⟨U, hU, hlt⟩
    have h := OMA.P_mo_87775.low U Finset.univ
    have e : (⨅ i ∈ (Finset.univ : Finset (Fin (n' + 1))), U i) = ⨅ i, U i := by simp
    rw [e, Finset.card_univ, Fintype.card_fin, hV] at h
    have h1 : ∑ i : Fin (n' + 1), Module.finrank k (U i) = n' * r + n' + 1 := by
      rw [← hsum']
      exact Finset.sum_congr rfl fun i _ => hU i
    rw [h1] at h
    have h2 : (n' + 1) * (r + 1) = n' * r + n' + r + 1 := by ring
    have h3 : 1 ≤ Module.finrank k ↥(⨅ i, U i) := by omega
    have h4 : (1 : ℤ) ≤ (Module.finrank k ↥(⨅ i, U i) : ℤ) := by exact_mod_cast h3
    linarith
