import OMAReductions.R_oeis_a236102_R1
import Mathlib

-- Step oeis-a236102.R1.H3: hypothesis H3 of reduction oeis-a236102.R1
-- Credit: @Raimo33


def gen : ℕ → ℕ → ℕ → List (Multiset ℕ)
  | 0, _, n => if n = 0 then [0] else []
  | f+1, b, n => if n = 0 then [0] else
      (List.range' 1 (min b n)).flatMap (fun k => (gen f k (n-k)).map (fun t => k ::ₘ t))

lemma zero_iff (s : Multiset ℕ) (b : ℕ) :
    ((∀ i ∈ s, 0 < i ∧ i ≤ b) ∧ s.sum = 0) ↔ s = 0 := by
  refine ⟨fun ⟨h1, h2⟩ => Multiset.eq_zero_of_forall_notMem fun x hx => ?_, by rintro rfl; simp⟩
  have := h1 x hx; have := Multiset.sum_eq_zero_iff.1 h2 x hx; omega

lemma mem_gen : ∀ f b n s, n ≤ f →
    (s ∈ gen f b n ↔ (∀ i ∈ s, 0 < i ∧ i ≤ b) ∧ s.sum = n) := by
  intro f
  induction f with
  | zero => intro b n s hn; obtain rfl : n = 0 := by omega
            simp [gen, zero_iff]
  | succ f ih =>
    intro b n s hn
    rcases n.eq_zero_or_pos with rfl | hpos
    · simp [gen, zero_iff]
    simp only [gen, hpos.ne', if_false, List.mem_flatMap, List.mem_map, List.mem_range'_1]
    constructor
    · rintro ⟨k, hk, t, ht, rfl⟩
      rw [ih k (n-k) t (by omega)] at ht
      refine ⟨fun i hi => ?_, by simp [ht.2]; omega⟩
      rcases Multiset.mem_cons.1 hi with rfl | hi
      · omega
      · have := ht.1 i hi; omega
    · rintro ⟨h1, rfl⟩
      obtain ⟨k, hk, hmax⟩ := Multiset.exists_max_image id (s := s) (by rintro rfl; simp at hpos)
      have := Multiset.le_sum_of_mem hk
      have := h1 k hk
      have := Multiset.sum_cons k (s.erase k)
      rw [Multiset.cons_erase hk] at this
      refine ⟨k, by omega, s.erase k, (ih k _ _ (by omega)).2 ⟨fun i hi => ⟨(h1 i (Multiset.mem_of_mem_erase hi)).1, hmax i (Multiset.mem_of_mem_erase hi)⟩, by omega⟩, Multiset.cons_erase hk⟩

lemma card_eq (n : ℕ) : Fintype.card (Nat.Partition n) = (gen n n n).toFinset.card := by
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ (fun p q h => Nat.Partition.ext h)]
  congr 1
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset, mem_gen n n n s le_rfl]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨⟨s, fun hi => (h1 _ hi).1, h2⟩, rfl⟩⟩
  rintro ⟨p, rfl⟩
  exact ⟨fun i hi => ⟨p.parts_pos hi, p.parts_sum ▸ Multiset.le_sum_of_mem hi⟩, p.parts_sum⟩

open OMA.R_oeis_a236102_R1 in
theorem OMA.solution : OMA.R_oeis_a236102_R1.H3 := by
  simp only [H3, card_eq]
  decide +kernel
