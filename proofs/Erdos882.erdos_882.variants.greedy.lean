import FormalConjectures.ErdosProblems.«882»

/-!
Shorter proof of `Erdos882.erdos_882.variants.greedy` via Sándor's subset-sum antichain
`{2^i + k * 2^k : i < k}` and binary-parity recursion for popcount subadditivity.
-/

open Finset Nat

@[simp] def pc (n : ℕ) := n.bitIndices.length

lemma pa (x y : ℕ) : pc (x + y) ≤ pc x + pc y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · obtain ⟨a, rfl | rfl⟩ := even_or_odd' x <;>
    obtain ⟨b, rfl | rfl⟩ := even_or_odd' y <;>
    have := pa a b
    · rw [← mul_add]; simp at *; omega
    · rw [← add_assoc, ← mul_add]; simp at *; omega
    · rw [add_right_comm, ← mul_add]; simp at *; omega
    · have := pa (a + b) 1
      rw [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by omega]; simp at *; omega
termination_by x + y

lemma pl (q : ℕ) (hq : 2 ≤ q) : pc q < q := by
  by_cases h4 : q < 4
  · interval_cases q <;> decide
  · obtain ⟨m, rfl | rfl⟩ := even_or_odd' q <;>
      have := pl m (by omega) <;> simp at * <;> omega

lemma pm (q : ℕ) (s : Finset ℕ) : pc (q * ∑ i ∈ s, 2 ^ i) ≤ pc q * #s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, mul_add, mul_comm q (2 ^ a), card_insert_of_notMem ha, mul_add_one]
    have := pa (2 ^ a * q) (q * ∑ i ∈ s, 2 ^ i)
    simp at *; omega

theorem OMA.solution : type_of% @Erdos882.erdos_882.variants.greedy :=
  Filter.eventually_atTop.mpr ⟨81, fun n hn => by
    set k := log 3 n
    have h4 : 4 ≤ k := le_log_of_pow_le (by norm_num) (by omega)
    have hp : (k + 1) * 2 ^ k ≤ 3 ^ k :=
      le_induction (by decide) (fun m _ ih => by rw [pow_succ, pow_succ]; nlinarith [Nat.two_pow_pos m]) k h4
    set T := k * 2 ^ k
    let f : ℕ → ℕ := (2 ^ · + T)
    have hj : Function.Injective f := fun _ _ h => Nat.pow_right_injective le_rfl (by simpa [f] using h)
    have hl : Real.logb 3 n < k + 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) (cast_pos.mpr (by omega)),
        ← cast_add_one, Real.rpow_natCast]
      exact_mod_cast lt_pow_succ_log_self (by norm_num) n
    have lk : (k : ℝ) ≤ Erdos882.maxAntichainCard n := by
      refine cast_le.mpr <|
        le_csSup ⟨n, by rintro _ ⟨B, hB, -, rfl⟩; simpa using card_le_card hB⟩
          ⟨(range k).image f, ?_, ?_, by rw [card_image_of_injective _ hj, card_range]⟩
      · refine image_subset_iff.mpr fun i hi => mem_Icc.mpr ⟨le_add_right_of_le Nat.one_le_two_pow, ?_⟩
        dsimp [f, T]
        nlinarith [Nat.pow_le_pow_right (by omega : 0 < 2) (mem_range.mp hi).le,
          pow_log_le_self 3 (by omega : n ≠ 0), hp]
      · intro S1 s1 S2 s2 n1 n2 nn
        obtain ⟨I1, i1, rfl⟩ := subset_image_iff.mp s1
        obtain ⟨I2, i2, rfl⟩ := subset_image_iff.mp s2
        simp only [sum_image hj.injOn, f, sum_add_distrib, sum_const, smul_eq_mul]
        set F := ∑ i ∈ I1, 2 ^ i
        set G := ∑ i ∈ I2, 2 ^ i
        have : F < 2 ^ k := Nat.geomSum_lt le_rfl fun _ h => mem_range.1 (i1 h)
        have : G < 2 ^ k := Nat.geomSum_lt le_rfl fun _ h => mem_range.1 (i2 h)
        have j1 : 0 < #I1 := card_pos.mpr (image_nonempty.mp n1)
        have : 0 < #I2 := card_pos.mpr (image_nonempty.mp n2)
        have : #I2 ≤ k := by simpa using card_le_card i2
        rintro ⟨q, hq⟩
        have hy : G + #I2 * T = q * F + q * #I1 * T := by rw [hq]; ring
        have he : q * #I1 = #I2 := by
          rcases lt_trichotomy (q * #I1) #I2 with h | h | h
          · have : q ≤ k := (Nat.le_mul_of_pos_right q j1).trans (by omega)
            have : q * F < T := by dsimp [T]; nlinarith
            nlinarith
          · exact h
          · nlinarith [show 2 ^ k ≤ T by dsimp [T]; nlinarith]
        have hE : G = q * F := by rw [he] at hy; omega
        by_cases q2 : 2 ≤ q
        · have : pc (q * F) = #I2 := by
            rw [← hE, pc, ← List.toFinset_card_of_nodup bitIndices_nodup,
              toFinset_bitIndices_sum_two_pow]
          have : pc (q * F) ≤ pc q * #I1 := pm q I1
          nlinarith [pl q q2]
        · have q1 : q = 1 := by nlinarith
          apply nn; congr 1
          simpa [F, G, q1] using congr_arg (·.bitIndices.toFinset) hE.symm
    linarith⟩
