import OMAStatements.S_arxiv_2405_03552
import Mathlib

-- Proof of properties 1-3 of the S-sequence of arXiv:2405.03552 (Shakov). The triples
-- (S(2k) - S(k), S(k), S(2k+1) - S(k)) are the symmetric determinant-one matrices
-- [[m, n], [n, t]] with m, t > 0 and n >= 0; each has exactly one parent in the tree,
-- which gives a bijection between the fibre of n and the divisors m of n^2 + 1.

namespace OMA.Proof_arxiv_2405_03552

theorem bin_induction (P : ℕ → Prop) (h1 : P 1) (h2 : ∀ j, 1 ≤ j → P j → P (2 * j))
    (h3 : ∀ j, 1 ≤ j → P j → P (2 * j + 1)) : ∀ k, 1 ≤ k → P k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this; exact h1
    · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
      · exact h2 j (by omega) (ih j (by omega) (by omega))
      · exact h3 j (by omega) (ih j (by omega) (by omega))

section

variable (S : ℕ → ℤ)

/-- First component of the divisor pair at position k. -/
def M (k : ℕ) : ℤ := S (2 * k) - S k

/-- The complementary divisor at position k. -/
def T (k : ℕ) : ℤ := S (2 * k + 1) - S k

end

theorem main_proof : ∀ S : ℕ → ℤ, S 1 = 0 → S 2 = 1 → S 3 = 1 →
    (∀ k, 1 ≤ k → S (4 * k) = 2 * S (2 * k) - S k) →
    (∀ k, 1 ≤ k → S (4 * k + 1) = 2 * S (2 * k) + S (2 * k + 1)) →
    (∀ k, 1 ≤ k → S (4 * k + 2) = 2 * S (2 * k + 1) + S (2 * k)) →
    (∀ k, 1 ≤ k → S (4 * k + 3) = 2 * S (2 * k + 1) - S k) →
    (∀ n : ℕ, S (2 ^ n) = n ∧ S (2 ^ (n + 1) - 1) = n) ∧
    (∀ n : ℕ, {k : ℕ | 1 ≤ k ∧ S k = n}.ncard = (n ^ 2 + 1).divisors.card) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((n ^ 2 + 1).Prime ↔ {k : ℕ | 1 ≤ k ∧ S k = n} = {2 ^ n, 2 ^ (n + 1) - 1})) := by
  intro S hS1 hS2 hS3 hA hB hC hD
  -- the recursions on the triples (M, S, T)
  have hSL : ∀ k, S (2 * k) = S k + M S k := fun k => by unfold M; ring
  have hSR : ∀ k, S (2 * k + 1) = S k + T S k := fun k => by unfold T; ring
  have hML : ∀ k, 1 ≤ k → M S (2 * k) = M S k := by
    intro k hk; unfold M
    rw [show 2 * (2 * k) = 4 * k by ring, hA k hk]; ring
  have hTL : ∀ k, 1 ≤ k → T S (2 * k) = 2 * S k + M S k + T S k := by
    intro k hk; unfold T M
    rw [show 2 * (2 * k) + 1 = 4 * k + 1 by ring, hB k hk]; ring
  have hMR : ∀ k, 1 ≤ k → M S (2 * k + 1) = 2 * S k + M S k + T S k := by
    intro k hk; unfold T M
    rw [show 2 * (2 * k + 1) = 4 * k + 2 by ring, hC k hk]; ring
  have hTR : ∀ k, 1 ≤ k → T S (2 * k + 1) = T S k := by
    intro k hk; unfold T
    rw [show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, hD k hk]; ring
  have hM1 : M S 1 = 1 := by unfold M; simp [hS1, hS2]
  have hT1 : T S 1 = 1 := by unfold T; simp [hS1, hS3]
  -- the invariant
  have inv : ∀ k, 1 ≤ k → 0 < M S k ∧ 0 < T S k ∧ 0 ≤ S k ∧ M S k * T S k = S k ^ 2 + 1 := by
    apply bin_induction
    · rw [hM1, hT1, hS1]; norm_num
    · intro j hj ⟨h1, h2, h3, h4⟩
      rw [hML j hj, hTL j hj, hSL j]
      refine ⟨h1, by linarith, by linarith, by linear_combination h4⟩
    · intro j hj ⟨h1, h2, h3, h4⟩
      rw [hMR j hj, hTR j hj, hSR j]
      refine ⟨by linarith, h2, by linarith, by linear_combination h4⟩
  have Spos : ∀ k, 2 ≤ k → 0 < S k := by
    intro k hk
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩ <;> obtain ⟨h1, h2, h3, h4⟩ := inv j (by omega) <;>
      simp only [hSL, hSR] <;> linarith
  -- injectivity
  have inj : ∀ k k', 1 ≤ k → 1 ≤ k' → S k = S k' → M S k = M S k' → k = k' := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro k' hk hk' hS hM
      rcases Nat.lt_or_ge k 2 with h | h <;> rcases Nat.lt_or_ge k' 2 with h' | h'
      · omega
      · rw [show k = 1 by omega, hS1] at hS; linarith [Spos k' h']
      · rw [show k' = 1 by omega, hS1] at hS; linarith [Spos k h]
      obtain ⟨a1, a2, a3, a4⟩ := inv k hk
      obtain ⟨b1, b2, b3, b4⟩ := inv k' hk'
      have hT : T S k = T S k' := mul_left_cancel₀ a1.ne'
        (by linear_combination a4 - b4 - T S k' * hM + (S k + S k') * hS)
      rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩ <;> rcases Nat.even_or_odd' k' with ⟨j', rfl | rfl⟩
      all_goals
        have hj : 1 ≤ j := by omega
        have hj' : 1 ≤ j' := by omega
        obtain ⟨c1, c2, c3, c4⟩ := inv j hj
        obtain ⟨d1, d2, d3, d4⟩ := inv j' hj'
        simp only [hSL, hSR, hML _ hj, hTL _ hj, hMR _ hj, hTR _ hj, hML _ hj', hTL _ hj',
          hMR _ hj', hTR _ hj'] at hS hM hT
        first
        | linarith
        | have := ih j (by omega) j' hj hj' (by linarith) (by linarith); omega
  -- surjectivity
  have surj : ∀ N : ℕ, ∀ s m t : ℤ, 0 ≤ s → s < N → 0 < m → 0 < t → m * t = s ^ 2 + 1 →
      ∃ k, 1 ≤ k ∧ S k = s ∧ M S k = m := by
    intro N
    induction N with
    | zero => intro s m t hs hN; push_cast at hN; omega
    | succ N ih =>
      intro s m t hs hN hm ht hmt
      rcases eq_or_lt_of_le hs with h0 | h0
      · subst h0
        exact ⟨1, le_refl _, hS1, by rw [hM1]; nlinarith⟩
      · by_cases hms : m ≤ s
        · -- left child of (m, s - m, t - 2 s + m)
          obtain ⟨j, hj, hSj, hMj⟩ := ih (s - m) m (t - 2 * s + m) (by linarith)
            (by push_cast at hN ⊢; linarith) hm (by nlinarith) (by linear_combination hmt)
          refine ⟨2 * j, by omega, ?_, ?_⟩
          · rw [hSL j, hSj, hMj]; ring
          · rw [hML j hj, hMj]
        · have hts : t ≤ s := by nlinarith
          have hm' : 0 < m - 2 * s + t := by nlinarith
          obtain ⟨j, hj, hSj, hMj⟩ := ih (s - t) (m - 2 * s + t) t (by linarith) (by push_cast at hN ⊢; linarith) hm' ht (by linear_combination hmt)
          obtain ⟨a1, a2, a3, a4⟩ := inv j hj
          rw [hSj, hMj] at a4
          have hTj : T S j = t := mul_left_cancel₀ hm'.ne' (by linear_combination a4 - hmt)
          refine ⟨2 * j + 1, by omega, ?_, ?_⟩
          · rw [hSR j, hSj, hTj]; ring
          · rw [hMR j hj, hSj, hMj, hTj]; ring
  -- property 1
  have prop1 : ∀ n : ℕ, (S (2 ^ n) = n ∧ M S (2 ^ n) = 1) ∧
      (S (2 ^ (n + 1) - 1) = n ∧ T S (2 ^ (n + 1) - 1) = 1) := by
    intro n
    induction n with
    | zero => simp [hS1, hM1, hT1]
    | succ n ih =>
      obtain ⟨⟨a1, a2⟩, b1, b2⟩ := ih
      have hp' := Nat.one_lt_two_pow' n
      have e1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have e2 : 2 ^ (n + 1 + 1) - 1 = 2 * (2 ^ (n + 1) - 1) + 1 := by
        rw [pow_succ 2 (n + 1)]; omega
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · rw [e1, hSL, a1, a2]; push_cast; ring
      · rw [e1, hML _ Nat.one_le_two_pow, a2]
      · rw [e2, hSR, b1, b2]; push_cast; ring
      · rw [e2, hTR _ (by omega), b2]
  -- property 2
  have prop2 : ∀ n : ℕ, {k : ℕ | 1 ≤ k ∧ S k = n}.ncard = (n ^ 2 + 1).divisors.card := by
    intro n
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun k _ => (M S k).toNat) ?_ ?_ ?_
    · rintro k ⟨hk, hSk⟩
      obtain ⟨a1, a2, a3, a4⟩ := inv k hk
      simp only [Finset.mem_coe, Nat.mem_divisors]
      refine ⟨?_, by positivity⟩
      have : ((M S k).toNat : ℤ) ∣ ((n ^ 2 + 1 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg a1.le]
        exact ⟨T S k, by push_cast; rw [a4, hSk]⟩
      exact_mod_cast this
    · rintro k k' ⟨hk, hSk⟩ ⟨hk', hSk'⟩ he
      obtain ⟨a1, -⟩ := inv k hk
      obtain ⟨b1, -⟩ := inv k' hk'
      exact inj k k' hk hk' (by rw [hSk, hSk']) (by omega)
    · intro d hd
      simp only [Finset.mem_coe, Nat.mem_divisors] at hd
      obtain ⟨⟨e, he⟩, -⟩ := hd
      have hde : 0 < d * e := by rw [← he]; positivity
      obtain ⟨k, hk, hSk, hMk⟩ := surj (n + 1) n d e (by positivity) (by push_cast; linarith)
        (by exact_mod_cast Nat.pos_of_mul_pos_right hde)
        (by exact_mod_cast Nat.pos_of_mul_pos_left hde) (by exact_mod_cast he.symm)
      exact ⟨k, ⟨hk, hSk⟩, by simp [hMk]⟩
  refine ⟨fun n => ⟨(prop1 n).1.1, (prop1 n).2.1⟩, prop2, fun n hn => ?_⟩
  -- property 3
  have h2 := Nat.one_lt_two_pow (n := n) (by omega)
  have hpair : ({2 ^ n, 2 ^ (n + 1) - 1} : Set ℕ).ncard = 2 :=
    Set.ncard_pair (by rw [pow_succ]; omega)
  have hne1 : 1 ≠ n ^ 2 + 1 := by simp; omega
  constructor
  · intro hp
    refine (Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_pos ?_)).symm
    · rintro k (rfl | rfl)
      · exact ⟨Nat.one_le_two_pow, (prop1 n).1.1⟩
      · exact ⟨by rw [pow_succ]; omega, (prop1 n).2.1⟩
    · rw [prop2 n, hpair, Nat.Prime.divisors hp, Finset.card_pair hne1]
    · rw [prop2 n, Nat.Prime.divisors hp, Finset.card_pair hne1]; omega
  · intro heq
    obtain ⟨x, y, hxy, he⟩ := Finset.card_eq_two.1 (by rw [← prop2 n, heq, hpair])
    rw [Nat.prime_def]
    refine ⟨by nlinarith, fun d hd => ?_⟩
    have h1 : 1 ∈ (n ^ 2 + 1).divisors := by simp
    have hN : n ^ 2 + 1 ∈ (n ^ 2 + 1).divisors := by simp
    have hd : d ∈ (n ^ 2 + 1).divisors := by simp [hd]
    rw [he] at h1 hN hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hN hd
    omega

end OMA.Proof_arxiv_2405_03552

open OMA.Proof_arxiv_2405_03552 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_03552.main := main_proof
