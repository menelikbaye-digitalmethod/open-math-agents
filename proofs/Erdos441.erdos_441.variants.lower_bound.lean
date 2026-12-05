import FormalConjectures.ErdosProblems.«441»

/-! Uses the construction from @philipsaint’s proof and @jacklarmer’s revision.
Each element divides twice a positive integer at most the cutoff. This supplies
one common multiple for every pair of elements. -/

open Finset in
theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.lower_bound := by
  refine ⟨2, fun N => ?_⟩
  set u := Nat.sqrt (N / 2)
  have h1 : u * u ≤ N / 2 := Nat.sqrt_le _
  have h2 : N / 2 < (u + 1) * (u + 1) := Nat.lt_succ_sqrt _
  have h0 : 2 * (u * u) ≤ N := by omega
  let S := Icc 1 u ∪ (Ioc (u / 2) u).image (2 * ·)
  have pick {a} (ha : a ∈ S) : ∃ i, 0 < i ∧ i ≤ u ∧ a ∣ 2 * i := by
    simp [S] at ha
    rcases ha with h | ⟨i, hi, rfl⟩
    · exact ⟨a, h.1, h.2, by simp⟩
    · exact ⟨i, by omega, hi.2, dvd_rfl⟩
  have hc : 3 * u ≤ 2 * S.card := by
    dsimp [S]
    rw [card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simpa using h)]
    · simp; omega
    · simp [disjoint_left]; omega
  have hg : S.card ≤ Erdos441.g N := by
    apply le_csSup
    · exact ⟨N, by rintro k ⟨A, hA, -, rfl⟩; simpa using card_le_card hA⟩
    · refine ⟨S, fun a ha => ?_, fun a ha b hb => ?_, rfl⟩
      · have := Nat.le_mul_self u
        simp [S] at ha ⊢
        rcases ha with h | ⟨j, h, rfl⟩ <;> omega
      · obtain ⟨i, hi, hiu, ai⟩ := pick ha
        obtain ⟨j, hj, hju, bj⟩ := pick hb
        apply (Nat.le_of_dvd (show 0 < 2 * i * j by positivity) (Nat.lcm_dvd
          (ai.trans (dvd_mul_right ..)) (bj.trans (by rw [mul_right_comm]; exact dvd_mul_right ..)))).trans
        nlinarith [Nat.mul_le_mul hiu hju]
  have hN : (N : ℝ) < 2 * ((u : ℝ) + 1) ^ 2 := by
    have : N < 2 * ((u + 1) * (u + 1)) := by omega
    rify at this
    nlinarith
  have hsq : √(9 / 8 * (N : ℝ)) ≤ 3 / 2 * ((u : ℝ) + 1) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have h3 : (3 : ℝ) * u ≤ 2 * (Erdos441.g N : ℝ) := by exact_mod_cast hc.trans (by omega)
  linarith
