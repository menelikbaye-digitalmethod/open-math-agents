import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H2_R1

/- Bound the number of starts of second-kind Cunningham chains. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ¬ 3 ∣ U →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      let T := S.filter (fun p => p + 1 ≠ 2 ^ (p + 1).log2 ∧ ¬ 3 ∣ p + 1 ∧
        ∀ r ∈ c.primeFactors, ¬ r ∣ p + 1)
      (T.filter (fun p => ¬ ∃ q ∈ T, 2 * q = p + 1)).card ≤ K

/- Bound the length of an uninterrupted chain within one completion. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ¬ 3 ∣ U →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      let T := S.filter (fun p => p + 1 ≠ 2 ^ (p + 1).log2 ∧ ¬ 3 ∣ p + 1 ∧
        ∀ r ∈ c.primeFactors, ¬ r ∣ p + 1)
      ∀ b k : ℕ, (∀ j ≤ k, 2 ^ j * b + 1 ∈ T) → k ≤ K

lemma odd_divisor {m : ℕ} (hm : m ≠ 0) (h : m ≠ 2 ^ m.log2) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ m := by
  by_contra! hn
  have he := Nat.eq_prime_pow_of_unique_prime_dvd hm
    (p := 2) (fun {r} hr hd => Classical.byContradiction (fun hne => hn r hr hne hd))
  exact h (by conv_lhs => rw [he]
              rw [congrArg Nat.log2 he, Nat.log2_two_pow])

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2.H2 := by
  classical
  intro starts lengths c hc hf U hU
  obtain ⟨B, hB⟩ := starts c hc hf hU
  obtain ⟨L, hL⟩ := lengths c hc hf hU
  refine ⟨B * (L + 1), ?_⟩
  intro a S ha hcard hsub hp E
  let T := S.filter (fun p => p + 1 ≠ 2 ^ (p + 1).log2 ∧ ¬ 3 ∣ p + 1 ∧
    ∀ r ∈ c.primeFactors, ¬ r ∣ p + 1)
  let A := T.filter (fun p => ¬ ∃ q ∈ T, 2 * q = p + 1)
  have hA : A.card ≤ B := hB a S ha hcard hsub hp E
  have chains : ∀ p ∈ T, ∃ t ∈ A, ∃ k : ℕ, p = 2 ^ k * (t - 1) + 1 ∧
      ∀ j ≤ k, 2 ^ j * (t - 1) + 1 ∈ T := by
    intro p
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hT
      have hlow := (Finset.mem_Icc.mp (hsub (Finset.mem_filter.mp hT).1)).1
      by_cases hpred : ∃ q ∈ T, 2 * q = p + 1
      · obtain ⟨q, hq, he⟩ := hpred
        obtain ⟨t, ht, k, hk, hall⟩ := ih q (by omega) hq
        have hs : p = 2 ^ (k + 1) * (t - 1) + 1 := by
          rw [pow_succ, mul_right_comm, mul_comm _ 2]
          omega
        refine ⟨t, ht, k + 1, hs, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact hall j (by omega)
        · exact hs ▸ hT
      · have hbase : p = 2 ^ 0 * (p - 1) + 1 := by simp; omega
        refine ⟨p, Finset.mem_filter.mpr ⟨hT, hpred⟩, 0, hbase, fun j hj => ?_⟩
        simpa only [Nat.le_zero.mp hj, ← hbase] using hT
  have hsize : T.card ≤ B * (L + 1) := by
    let F := fun t : ℕ => (Finset.range (L + 1)).image (fun j => 2 ^ j * (t - 1) + 1)
    have hinc : T ⊆ A.biUnion F := by
      intro p h
      obtain ⟨t, ht, k, hk, hall⟩ := chains p h
      have hle := hL a S ha hcard hsub hp E (t - 1) k hall
      exact Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (by omega), hk.symm⟩⟩
    exact (Finset.card_le_card hinc).trans
      ((Finset.card_biUnion_le_card_mul A F (L + 1) (fun t _ =>
        Finset.card_image_le.trans (by simp))).trans (Nat.mul_le_mul_right _ hA))
  have hex (p : ℕ) (h : p ∈ T) := odd_divisor (Nat.succ_ne_zero p) (Finset.mem_filter.mp h).2.1
  choose r hr using hex
  refine ⟨T.attach.image (fun p => r p.val p.property),
    Finset.card_image_le.trans ((by simp : T.attach.card ≤ T.card).trans hsize), ?_, ?_⟩
  · intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(hr _ _).1, (hr _ _).2.1⟩
  · intro p hpS hm hthree hcore
    have h : p ∈ T := Finset.mem_filter.mpr ⟨hpS, hm, hthree, hcore⟩
    exact ⟨r p h, Finset.mem_image.mpr ⟨⟨p, h⟩, T.mem_attach _, rfl⟩, (hr p h).2.2⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2_H2_R1
