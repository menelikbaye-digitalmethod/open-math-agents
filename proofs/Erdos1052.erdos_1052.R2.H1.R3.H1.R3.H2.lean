import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3
import Mathlib

namespace E1052W46926H2

lemma sq_pow_mod_four_of_odd {p : ℕ} (hodd : p % 2 = 1) (k : ℕ) : (p ^ (k + k)) % 4 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hexp : k + 1 + (k + 1) = (k + k) + 2 := by omega
    have hsq : (p * p) % 4 = 1 := by
      have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hp4 with h | h <;> rw [h]
    rw [hexp, pow_add, pow_two, Nat.mul_mod, ih, hsq]

end E1052W46926H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3.H2 := by
  classical
  intro n _hn S R _h4 hsum2 hge1
  have heven : ∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1 := by
    intro q hq ⟨k, hk⟩
    obtain ⟨hqmem, hq2, -⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqmem
    have hodd : q % 2 = 1 := by
      obtain ⟨m, hm⟩ := hqp.odd_of_ne_two hq2
      omega
    have hmod : (q ^ n.factorization q) % 4 = 1 := by
      rw [hk]
      exact E1052W46926H2.sq_pow_mod_four_of_odd hodd k
    have hne0 : 1 + q ^ n.factorization q ≠ 0 := by omega
    have hdvd2 : 2 ∣ 1 + q ^ n.factorization q := by omega
    have hndvd4 : ¬ 2 ^ 2 ∣ 1 + q ^ n.factorization q := by omega
    have h1 : 1 ≤ (1 + q ^ n.factorization q).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization hne0).mp hdvd2
    have h2 : ¬ 2 ≤ (1 + q ^ n.factorization q).factorization 2 :=
      fun h => hndvd4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h)
    omega
  have hmod3 : ∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2 := by
    intro p _hp hp3
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
  refine ⟨heven, hmod3, ?_⟩
  have hunion : n.primeFactors.erase 2 = S ∪ R := by
    ext p; simp [S, R]; tauto
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro p hpS hpR
    exact (Finset.mem_filter.mp hpR).2.2 (Finset.mem_filter.mp hpS).2.2
  have hR_le : R.card ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
    calc R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => hge1 p ?_
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).1⟩
  have hS_eq : ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ S, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS3 : 2 * (S.filter (fun p => p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 := by
    calc 2 * (S.filter (fun p => p % 4 = 3)).card
        = ∑ _p ∈ S.filter (fun p => p % 4 = 3), 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 + p).factorization 2 :=
        Finset.sum_le_sum fun p hp => hmod3 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hS1 : (S.filter (fun p => ¬ p % 4 = 3)).card ≤
      ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
    calc (S.filter (fun p => ¬ p % 4 = 3)).card
        = ∑ _p ∈ S.filter (fun p => ¬ p % 4 = 3), 1 := by simp
      _ ≤ ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 + p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpS := (Finset.mem_filter.mp hp).1
        have hpP : p ∈ n.primeFactors.erase 2 :=
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hpS).2.1, (Finset.mem_filter.mp hpS).1⟩
        have h1 := hge1 p hpP
        rwa [(Finset.mem_filter.mp hpS).2.2, pow_one] at h1
  have hS_card := Finset.card_filter_add_card_filter_not (s := S) (fun p => p % 4 = 3)
  have hS_sum := Finset.sum_filter_add_sum_filter_not S (fun p => p % 4 = 3)
    (fun p => (1 + p).factorization 2)
  rw [hunion, Finset.sum_union hdisj, hS_eq, ← hS_sum] at hsum2
  omega
