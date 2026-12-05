import OMAStatements.S_arxiv_1902_00071

-- Problem: arXiv 1902.00071, Theorem 2 (simple bound on the expected smoothness constant).
-- For a point i, sum over batches B ∋ i of |B|=b: L_B ≤ (1/b) Σ_{j∈B} L_j, and by double counting
-- Σ_{B∋i} Σ_{j∈B} L_j = P L_i + Q Σ_{j≠i} L_j with P = C(n-1,b-1) and Q = C(n-2,b-2)
-- = P (b-1)/(n-1). Dividing by P and bounding L_i by the maximum gives the simple bound.

namespace OMA.P_arxiv_1902_00071

open Finset

theorem count1 {α : Type*} [DecidableEq α] (s : Finset α) (x : α) (hx : x ∈ s) (k : ℕ) :
    ((powersetCard (k + 1) s).filter (fun B => x ∈ B)).card = (s.card - 1).choose k := by
  rw [← card_erase_of_mem hx, ← card_powersetCard]
  refine card_nbij' (fun B => B.erase x) (fun B => insert x B) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB
    simp only [mem_coe, mem_powersetCard]
    refine ⟨erase_subset_erase x hB.1.1, ?_⟩
    rw [card_erase_of_mem hB.2, hB.1.2]; rfl
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    have hxB : x ∉ B := fun h => by have := hB.1 h; simp at this
    simp only [mem_coe, mem_filter, mem_powersetCard, mem_insert, true_or, and_true]
    refine ⟨insert_subset hx (hB.1.trans (erase_subset x s)), ?_⟩
    rw [card_insert_of_notMem hxB, hB.2]
  · intro B hB
    simp only [mem_coe, mem_filter] at hB
    exact insert_erase hB.2
  · intro B hB
    simp only [mem_coe, mem_powersetCard] at hB
    have hxB : x ∉ B := fun h => by have := hB.1 h; simp at this
    exact erase_insert hxB

theorem count2 {α : Type*} [DecidableEq α] (s : Finset α) (x y : α) (hx : x ∈ s) (hy : y ∈ s)
    (hxy : x ≠ y) (k : ℕ) :
    ((powersetCard (k + 2) s).filter (fun B => x ∈ B ∧ y ∈ B)).card = (s.card - 2).choose k := by
  have hy' : y ∈ s.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  rw [show s.card - 2 = (s.erase x).card - 1 by rw [card_erase_of_mem hx]; omega,
    ← count1 (s.erase x) y hy' k]
  refine card_nbij' (fun B => B.erase x) (fun B => insert x B) ?_ ?_ ?_ ?_
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB
    simp only [mem_coe, mem_filter, mem_powersetCard]
    refine ⟨⟨erase_subset_erase x hB.1.1, ?_⟩, mem_erase.2 ⟨hxy.symm, hB.2.2⟩⟩
    rw [card_erase_of_mem hB.2.1, hB.1.2]; rfl
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB
    have hxB : x ∉ B := fun h => by have := hB.1.1 h; simp at this
    simp only [mem_coe, mem_filter, mem_powersetCard, mem_insert, true_or, true_and]
    refine ⟨⟨insert_subset hx (hB.1.1.trans (erase_subset x s)), ?_⟩, Or.inr hB.2⟩
    rw [card_insert_of_notMem hxB, hB.1.2]
  · intro B hB
    simp only [mem_coe, mem_filter] at hB
    exact insert_erase hB.2.1
  · intro B hB
    simp only [mem_coe, mem_filter, mem_powersetCard] at hB
    have hxB : x ∉ B := fun h => by have := hB.1.1 h; simp at this
    exact erase_insert hxB

theorem pair_count {n : ℕ} (b : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) (i j : Fin n) (hij : i ≠ j) :
    ((((powersetCard b (univ : Finset (Fin n))).filter (fun B => i ∈ B)).filter
      (fun B => j ∈ B)).card : ℝ) =
      ((b : ℝ) - 1) / ((n : ℝ) - 1) * ((n - 1).choose (b - 1) : ℝ) := by
  rw [filter_filter]
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  rcases Nat.lt_or_ge b 2 with hb2 | hb2
  · have hb1 : b = 1 := by omega
    subst hb1
    have : ((powersetCard 1 (univ : Finset (Fin n))).filter (fun B => i ∈ B ∧ j ∈ B)) = ∅ := by
      ext B
      simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
      rintro ⟨_, hc⟩ hi hj
      rw [card_eq_one] at hc
      obtain ⟨a, rfl⟩ := hc
      simp at hi hj
      exact hij (hi.trans hj.symm)
    rw [this]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    rw [count2 univ i j (mem_univ _) (mem_univ _) hij k, card_univ, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h := Nat.add_one_mul_choose_eq m k
    rw [show m + 2 - 2 = m by omega, show m + 2 - 1 = m + 1 by omega,
      show k + 2 - 1 = k + 1 by omega]
    have h' : ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) = ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h' ⊢
    have : (m : ℝ) + 2 - 1 = m + 1 := by ring
    rw [this]
    field_simp
    linarith

theorem self_count {n : ℕ} (b : ℕ) (hb : 1 ≤ b) (i : Fin n) :
    ((((powersetCard b (univ : Finset (Fin n))).filter (fun B => i ∈ B)).filter
      (fun B => i ∈ B)).card : ℝ) = ((n - 1).choose (b - 1) : ℝ) := by
  rw [filter_filter]
  simp only [and_self]
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  rw [count1 univ i (mem_univ _) k, card_univ, Fintype.card_fin]
  simp

theorem double_count {n : ℕ} (b : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) (L : Fin n → ℝ) (i : Fin n) :
    ∑ B ∈ (powersetCard b (univ : Finset (Fin n))).filter (fun B => i ∈ B), ∑ j ∈ B, L j =
      ((n - 1).choose (b - 1) : ℝ) * L i +
        ((b : ℝ) - 1) / ((n : ℝ) - 1) * ((n - 1).choose (b - 1) : ℝ) * (∑ j, L j - L i) := by
  set F := (powersetCard b (univ : Finset (Fin n))).filter (fun B => i ∈ B)
  set P : ℝ := ((n - 1).choose (b - 1) : ℝ)
  set Q : ℝ := ((b : ℝ) - 1) / ((n : ℝ) - 1) * P
  have e1 : ∑ B ∈ F, ∑ j ∈ B, L j = ∑ j, L j * ((F.filter (fun B => j ∈ B)).card : ℝ) := by
    have : ∀ B : Finset (Fin n), ∑ j ∈ B, L j = ∑ j, if j ∈ B then L j else 0 := by
      intro B; rw [← sum_filter]; congr 1; ext j; simp
    simp_rw [this]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have e2 : ∀ j, ((F.filter (fun B => j ∈ B)).card : ℝ) = if j = i then P else Q := by
    intro j
    split_ifs with h
    · subst h; exact self_count b hb j
    · exact pair_count b hb hn i j (Ne.symm h)
  rw [e1]
  simp_rw [e2]
  have : ∀ j, L j * (if j = i then P else Q) = Q * L j + (if j = i then (P - Q) * L j else 0) := by
    intro j; split_ifs <;> ring
  simp_rw [this]
  rw [sum_add_distrib, sum_ite_eq' univ i, if_pos (mem_univ _), ← mul_sum]
  ring

end OMA.P_arxiv_1902_00071

open OMA.P_arxiv_1902_00071 OMA.S_arxiv_1902_00071 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_00071.main := by
  intro n b hn hb hbn L LB hLB
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hbn' : (b : ℝ) ≤ n := by exact_mod_cast hbn
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set P : ℝ := ((n - 1).choose (b - 1) : ℝ)
  have hP : 0 < P := by
    simp only [P]
    exact_mod_cast Nat.choose_pos (by omega)
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set M := ⨆ i : Fin n, L i
  have hM : ∀ i, L i ≤ M := fun i => le_ciSup (Set.finite_range L).bddAbove i
  unfold expectedSmoothness simpleBound
  rw [show (1 / ((n - 1).choose (b - 1) : ℝ)) = 1 / P from rfl]
  rw [one_div_mul_eq_div, div_le_iff₀ hP]
  apply ciSup_le
  intro i
  have hA : ∑ B ∈ (powersetCard b univ).filter (fun B => i ∈ B), LB B ≤
      ∑ B ∈ (powersetCard b univ).filter (fun B => i ∈ B), (1 / (b : ℝ)) * ∑ j ∈ B, L j :=
    sum_le_sum fun B hB => hLB B (mem_powersetCard.1 (mem_filter.1 hB).1).2
  rw [← mul_sum, double_count b hb hn L i] at hA
  refine hA.trans ?_
  have hn1' : (n : ℝ) - 1 ≠ 0 := by linarith
  have hcoef : 0 ≤ P * (((n : ℝ) - b) / ((n : ℝ) - 1)) := by
    apply mul_nonneg hP.le; apply div_nonneg <;> linarith
  have key : P * L i + ((b : ℝ) - 1) / ((n : ℝ) - 1) * P * (∑ j, L j - L i) =
      P * (((n : ℝ) - b) / ((n : ℝ) - 1)) * L i +
        ((b : ℝ) - 1) / ((n : ℝ) - 1) * P * ∑ j, L j := by
    field_simp; ring
  rw [key]
  have := mul_le_mul_of_nonneg_left (hM i) hcoef
  have hrhs : (((n : ℝ) / (b : ℝ)) * (((b : ℝ) - 1) / ((n : ℝ) - 1)) * ((1 / (n : ℝ)) * ∑ i, L i) +
      (1 / (b : ℝ)) * (((n : ℝ) - (b : ℝ)) / ((n : ℝ) - 1)) * M) * P =
      1 / (b : ℝ) * (P * (((n : ℝ) - b) / ((n : ℝ) - 1)) * M +
        ((b : ℝ) - 1) / ((n : ℝ) - 1) * P * ∑ j, L j) := by
    field_simp; ring
  rw [hrhs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
