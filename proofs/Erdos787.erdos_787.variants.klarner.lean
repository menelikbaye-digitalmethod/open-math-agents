import FormalConjectures.ErdosProblems.«787»

/-! A descending greedy selection gives the logarithmic Klarner bound. -/

open Erdos787 Filter Finset

lemma OMA.kg (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x) (k : ℕ) :
    ∀ S : Finset ℝ, S ⊆ A → 2 ^ k * ((A \ S).card + 1) ≤ A.card + 1 →
      ∃ B ⊆ S, k ≤ B.card ∧
        ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ∉ A := by
  induction k with
  | zero => exact fun S _ _ => ⟨∅, empty_subset _, Nat.zero_le _, by simp⟩
  | succ k ih =>
    intro S hSA hb
    rcases S.eq_empty_or_nonempty with rfl | hS
    · have := (Nat.mul_le_mul_right ((A \ ∅).card + 1) (Nat.le_self_pow (by omega) 2 : 2 ≤ 2 ^ (k + 1))).trans hb
      simp at this
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image id hS
    have hbad : (S.filter fun y => x + y ∈ A).card ≤ (A \ S).card :=
      card_le_card_of_injOn (x + ·) (fun y hy => mem_sdiff.2 ⟨(mem_filter.1 hy).2, fun h => by
        have := hA y (hSA (mem_filter.1 hy).1)
        have : x + y ≤ x := hmax _ h
        linarith⟩) fun a _ b _ h => add_left_cancel h
    have hRS : insert x (S.filter fun y => x + y ∈ A) ⊆ S := insert_subset hx (filter_subset _ _)
    have hstep : (A \ (S \ insert x (S.filter fun y => x + y ∈ A))).card + 1 ≤ 2 * ((A \ S).card + 1) := by
      have := card_insert_le x (S.filter fun y => x + y ∈ A)
      have := card_le_card hRS
      have := card_le_card hSA
      have he := card_sdiff_of_subset hRS
      rw [card_sdiff_of_subset (sdiff_subset.trans hSA), card_sdiff_of_subset hSA, he]
      rw [card_sdiff_of_subset hSA] at hbad
      omega
    obtain ⟨B, hB, hc, hf⟩ := ih _ (sdiff_subset.trans hSA)
      ((Nat.mul_le_mul_left _ hstep).trans (by rw [← mul_assoc, ← pow_succ]; exact hb))
    have hnew (y : ℝ) (hy : y ∈ B) : x + y ∉ A := fun h =>
      (mem_sdiff.1 (hB hy)).2 (mem_insert_of_mem (mem_filter.2 ⟨(mem_sdiff.1 (hB hy)).1, h⟩))
    refine ⟨insert x B, insert_subset hx (hB.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem fun h => (mem_sdiff.1 (hB h)).2 (mem_insert_self _ _)]
      omega
    · intro a ha b hb hne
      rcases mem_insert.1 ha with rfl | h1 <;> rcases mem_insert.1 hb with rfl | h2
      · exact (hne rfl).elim
      · exact hnew b h2
      · rw [add_comm]; exact hnew a h1
      · exact hf a h1 b h2 hne

lemma OMA.kp (A : Finset ℝ) (hA : ∀ x ∈ A, 0 < x)
    (k : ℕ) (hk : 2 ^ k ≤ A.card + 1) :
    ∃ B ⊆ A, k ≤ B.card ∧ ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x + y ∉ A :=
  OMA.kg A hA k A (by rfl) (by simpa using hk)

lemma OMA.ksp (A : Finset ℝ) :
    A.card ≤ (A.filter (0 < ·)).card + (A.filter (· < 0)).card + 1 := by
  have h : A ⊆ A.filter (0 < ·) ∪ A.filter (· < 0) ∪ {0} := fun a ha => by
    rcases lt_trichotomy a 0 with h | h | h <;> simp [ha, h]
  have := card_le_card h
  have := card_union_le (A.filter (0 < ·)) (A.filter (· < 0))
  have := card_union_le (A.filter (0 < ·) ∪ A.filter (· < 0)) ({0} : Finset ℝ)
  rw [card_singleton] at this
  omega

lemma OMA.klarner_log_card (n : ℕ) (hn : 2 ≤ n) : Nat.log 2 (n / 2) ≤ g ℝ n := by
  have hpow : 2 ^ Nat.log 2 (n / 2) ≤ n / 2 := Nat.pow_log_le_self 2 (by omega)
  generalize Nat.log 2 (n / 2) = k at *
  apply le_g
  intro A hA
  have hpart := OMA.ksp A
  rw [hA] at hpart
  by_cases hPN : (A.filter (· < 0)).card ≤ (A.filter (0 < ·)).card
  · obtain ⟨B, hB, hc, hf⟩ := OMA.kp (A.filter (0 < ·)) (fun _ ha => (mem_filter.1 ha).2) k (by omega)
    exact ⟨B, hB.trans (filter_subset _ _), hc, (disjoint_restrictedSumset_iff A B).2
      fun a ha b hb hne hs => hf a ha b hb hne
        (mem_filter.2 ⟨hs, add_pos (mem_filter.1 (hB ha)).2 (mem_filter.1 (hB hb)).2⟩)⟩
  · have hMP : ∀ a ∈ (A.filter (· < 0)).image (-·), 0 < a := fun a ha => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      exact neg_pos.2 (mem_filter.1 hx).2
    obtain ⟨C, hC, hc, hf⟩ := OMA.kp _ hMP k (by rw [card_image_of_injective _ neg_injective]; omega)
    refine ⟨C.image (-·), fun a ha => ?_, by rwa [card_image_of_injective _ neg_injective],
      (disjoint_restrictedSumset_iff A _).2 fun a ha b hb hne hs => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (hC hx)
      rw [neg_neg]; exact (mem_filter.1 hy).1
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
      have := add_pos (hMP u (hC hu)) (hMP v (hC hv))
      exact hf u hu v hv (fun h => hne (congrArg (-·) h))
        (mem_image.2 ⟨-(u + v), mem_filter.2 ⟨by rwa [neg_add], by linarith⟩, neg_neg _⟩)

theorem OMA.solution : type_of% @Erdos787.erdos_787.variants.klarner := by
  refine ⟨1 / 4, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
  have hk : 0 < Nat.log 2 (n / 2) := Nat.log_pos (by decide) (by omega)
  have hcount : (Nat.log 2 (n / 2) : ℝ) ≤ (g ℝ n : ℝ) := mod_cast OMA.klarner_log_card n (by omega)
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / 2)
  generalize Nat.log 2 (n / 2) = k at *
  change n / 2 < 2 ^ (k + 1) at hlt
  have hpow : n ≤ 2 ^ (k + 3) := by
    calc
      n ≤ 3 * (n / 2) := by omega
      _ ≤ 3 * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hlt.le
      _ ≤ 4 * 2 ^ (k + 1) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; ring
  have hlog : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (k + 3)) :=
    Real.log_le_log (mod_cast (show 0 < n by omega)) (mod_cast hpow)
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hmul := mul_le_mul_of_nonneg_left hlog2
    (show (0 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) by positivity)
  have hkℝ : (1 : ℝ) ≤ (k : ℝ) := mod_cast hk
  push_cast at hlog hmul
  linarith only [hcount, hlog, hmul, hkℝ]
