import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R1 of step CollatzConjecture.collatz_conjecture.R3.H1
-- Credit: @Twalways

/-!
# Odd-part dyadic decomposition and base verification (`[1, 50000)`) for Collatz upper density 1

Using the exact 2-adic factorization `n = 2^v * m` (`m` odd) and `collatzStep^[v] (2^v * m) = m`,
`main` proves directly inside Lean that the set of integers `< 2^K` failing to reach `1` is
covered by `{0}` together with the dyadic dilates `2^v * m` (`0 <= v < K`) of odd non-1-reaching
integers `m < 2^(K - v)`.

Combining this dyadic sum bound with the finite base check on `[1, 50000)` splits `R3.H1` cleanly
into two steps:

* `H1` (finite base check): every integer `1 <= n < 50000` reaches `1`.
* `H2` (sharpened open odd-density-zero core): odd integers `m >= 50000` failing to reach `1`
  have upper natural density `0`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1

open CollatzConjecture
open Classical

/-- Finite base check: every positive integer `1 <= n < 50000` reaches `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < 50000 → ∃ t : ℕ, collatzStep^[t] n = 1

/-- Open odd-density-zero core: the odd integers `m >= 50000` that fail to reach `1` have natural
density `0` (stated via reciprocal integer upper bounds `<= Y / (4 * d)` for all large `Y`). -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ M : ℕ, ∀ Y : ℕ, M ≤ Y →
    4 * d * ((Finset.range Y).filter (fun m => 50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)).card ≤ Y

lemma collatz_two_pow_mul (a : ℕ) : ∀ k : ℕ, collatzStep^[k] (2 ^ k * a) = a
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (k + 1) * a) := ⟨2 ^ k * a, by rw [pow_succ']; ring⟩
    have hstep : collatzStep (2 ^ (k + 1) * a) = 2 ^ k * a := by
      simp only [collatzStep, if_pos hev]
      rw [show 2 ^ (k + 1) * a = 2 * (2 ^ k * a) by rw [pow_succ']; ring,
          Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    rw [hstep]
    exact collatz_two_pow_mul a k

lemma exists_two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ v m : ℕ, n = 2 ^ v * m ∧ m % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hmod : n % 2 = 0
    · obtain ⟨v, m, hEq, hm⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨v + 1, m, ?_, hm⟩
      rw [pow_succ', mul_assoc, ← hEq]
      omega
    · exact ⟨0, n, by simp, by omega⟩

lemma sum_pow_two_sub (K : ℕ) :
    ∑ v ∈ Finset.range K, 2 ^ (K - v) ≤ 2 * 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [pow_succ']
    omega

lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_lt_two_pow n
    rw [pow_succ']
    omega

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3.H1 := by
  intro h1 h2 d N hd
  obtain ⟨M, hM⟩ := h2 d hd
  set k0 := M
  have hMk0 : M ≤ 2 ^ k0 := le_of_lt (nat_lt_two_pow k0)
  set K := max N (max k0 (2 * d * (1 + k0 * 2 ^ k0) + 1))
  have hN : N ≤ 2 ^ K := le_trans (le_max_left _ _) (le_of_lt (nat_lt_two_pow K))
  have hk0K : k0 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKbig : 2 * d * (1 + k0 * 2 ^ k0) < 2 ^ K :=
    lt_of_lt_of_le (by omega : 2 * d * (1 + k0 * 2 ^ k0) < 2 * d * (1 + k0 * 2 ^ k0) + 1)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt (nat_lt_two_pow K)))
  refine ⟨2 ^ K, 1, hN, by decide, ?_⟩
  let Bad := (Finset.range (2 ^ K)).filter (fun n => ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
  let OddBad (Y : ℕ) := (Finset.range Y).filter (fun m => 50000 ≤ m ∧ m % 2 = 1 ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
  have hcov : Bad ⊆ ({0} : Finset ℕ) ∪
      (Finset.range K).biUnion (fun v => (OddBad (2 ^ (K - v))).image (fun m => 2 ^ v * m)) := by
    intro n hn
    obtain ⟨hnK, hnbad⟩ := Finset.mem_filter.mp hn
    have hn_lt : n < 2 ^ K := Finset.mem_range.mp hnK
    by_cases hn0 : n = 0
    · exact Finset.mem_union_left _ (by simp [hn0])
    · apply Finset.mem_union_right
      obtain ⟨v, m, hnm, hm_odd⟩ := exists_two_pow_mul_odd n (by omega)
      have hm_pos : 1 ≤ m := by omega
      have hmbad : ¬ ∃ t : ℕ, collatzStep^[t] m = 1 := by
        rintro ⟨t, ht⟩
        apply hnbad
        refine ⟨t + v, ?_⟩
        rw [Function.iterate_add_apply, hnm, collatz_two_pow_mul, ht]
      have hm50 : 50000 ≤ m := by
        by_contra hlt
        exact hmbad (h1 m hm_pos (by omega))
      have hvK : v < K := by
        have h2v : 2 ^ v < 2 ^ K := by
          calc 2 ^ v = 2 ^ v * 1 := (mul_one _).symm
            _ ≤ 2 ^ v * m := Nat.mul_le_mul_left _ hm_pos
            _ = n := hnm.symm
            _ < 2 ^ K := hn_lt
        exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2v
      have hm_lt : m < 2 ^ (K - v) := by
        have hmul : 2 ^ v * m < 2 ^ v * 2 ^ (K - v) := by
          rw [← pow_add, show v + (K - v) = K by omega, ← hnm]
          exact hn_lt
        exact Nat.lt_of_mul_lt_mul_left hmul
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr hvK, ?_⟩
      refine Finset.mem_image.mpr ⟨m, ?_, hnm.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hm50, hm_odd, hmbad⟩
  have hcard_le : Bad.card ≤ 1 + ∑ v ∈ Finset.range K, (OddBad (2 ^ (K - v))).card := by
    calc Bad.card
        ≤ (({0} : Finset ℕ) ∪ (Finset.range K).biUnion (fun v => (OddBad (2 ^ (K - v))).image (fun m => 2 ^ v * m))).card :=
          Finset.card_le_card hcov
      _ ≤ ({0} : Finset ℕ).card + ((Finset.range K).biUnion (fun v => (OddBad (2 ^ (K - v))).image (fun m => 2 ^ v * m))).card :=
          Finset.card_union_le _ _
      _ ≤ 1 + ∑ v ∈ Finset.range K, ((OddBad (2 ^ (K - v))).image (fun m => 2 ^ v * m)).card := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_biUnion_le 1
      _ ≤ 1 + ∑ v ∈ Finset.range K, (OddBad (2 ^ (K - v))).card :=
          Nat.add_le_add_left (Finset.sum_le_sum (fun _ _ => Finset.card_image_le)) 1
  have hterm : ∀ v ∈ Finset.range K,
      4 * d * (OddBad (2 ^ (K - v))).card ≤
        2 ^ (K - v) + if K - v < k0 then 4 * d * 2 ^ k0 else 0 := by
    intro v _
    by_cases hlt : K - v < k0
    · simp only [if_pos hlt]
      have hc : (OddBad (2 ^ (K - v))).card ≤ 2 ^ k0 := by
        calc (OddBad (2 ^ (K - v))).card
            ≤ (Finset.range (2 ^ (K - v))).card := Finset.card_filter_le _ _
          _ = 2 ^ (K - v) := Finset.card_range _
          _ ≤ 2 ^ k0 := Nat.pow_le_pow_right (by omega) (le_of_lt hlt)
      have hmul := Nat.mul_le_mul_left (4 * d) hc
      exact le_trans hmul (Nat.le_add_left _ _)
    · simp only [if_neg hlt, add_zero]
      have hge : M ≤ 2 ^ (K - v) :=
        le_trans hMk0 (Nat.pow_le_pow_right (by omega) (by omega))
      exact hM (2 ^ (K - v)) hge
  have hsmall_sum :
      ∑ v ∈ Finset.range K, (if K - v < k0 then 4 * d * 2 ^ k0 else 0) ≤ k0 * (4 * d * 2 ^ k0) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    apply Nat.mul_le_mul_right
    have hsub_ico : (Finset.range K).filter (fun v => K - v < k0) ⊆ Finset.Ico (K - k0) K := by
      intro v hv
      obtain ⟨hvK, hvlt⟩ := Finset.mem_filter.mp hv
      have hv_lt := Finset.mem_range.mp hvK
      exact Finset.mem_Ico.mpr ⟨by omega, hv_lt⟩
    calc ((Finset.range K).filter (fun v => K - v < k0)).card
        ≤ (Finset.Ico (K - k0) K).card := Finset.card_le_card hsub_ico
      _ = K - (K - k0) := Nat.card_Ico (K - k0) K
      _ = k0 := by omega
  have h4d : 4 * d * Bad.card ≤ 4 * d + 2 * 2 ^ K + k0 * (4 * d * 2 ^ k0) := by
    calc 4 * d * Bad.card
        ≤ 4 * d * (1 + ∑ v ∈ Finset.range K, (OddBad (2 ^ (K - v))).card) :=
          Nat.mul_le_mul_left (4 * d) hcard_le
      _ = 4 * d + ∑ v ∈ Finset.range K, 4 * d * (OddBad (2 ^ (K - v))).card := by
          rw [mul_add, mul_one, Finset.mul_sum]
      _ ≤ 4 * d + ∑ v ∈ Finset.range K, (2 ^ (K - v) + if K - v < k0 then 4 * d * 2 ^ k0 else 0) :=
          Nat.add_le_add_left (Finset.sum_le_sum hterm) _
      _ = 4 * d + (∑ v ∈ Finset.range K, 2 ^ (K - v)) +
            ∑ v ∈ Finset.range K, (if K - v < k0 then 4 * d * 2 ^ k0 else 0) := by
          rw [Finset.sum_add_distrib, add_assoc]
      _ ≤ 4 * d + 2 * 2 ^ K + k0 * (4 * d * 2 ^ k0) := by
          have h1' := sum_pow_two_sub K
          omega
  have h4d_lt : 4 * (d * Bad.card) < 4 * 2 ^ K := by
    have hrew : 4 * d + k0 * (4 * d * 2 ^ k0) = 2 * (2 * d * (1 + k0 * 2 ^ k0)) := by ring
    have hassoc : 4 * (d * Bad.card) = 4 * d * Bad.card := by ring
    omega
  change d * Bad.card < 2 ^ K
  exact Nat.lt_of_mul_lt_mul_left h4d_lt

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1
