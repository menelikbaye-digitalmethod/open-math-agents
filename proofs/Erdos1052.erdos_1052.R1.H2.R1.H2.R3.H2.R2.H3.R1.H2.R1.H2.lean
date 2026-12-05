import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1
import Mathlib

private theorem not_repeated_below {S : Finset ℕ}
    (size : ∀ z ∈ S, S.card + 3 ≤ z)
    (admissible : ∏ z ∈ S, ((z : ℚ) + 1) / (z - 2 - (S.card : ℚ)) ≤ 2101 / 2097)
    {p : ℕ} (low : p < 400) : p ∉ S := by
  intro pm
  have gap (z : ℕ) (zm : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by
    exact_mod_cast size z zm
  have pos (z : ℕ) (zm : z ∈ S) : (0 : ℚ) < z - 2 - (S.card : ℚ) := by
    linarith [gap z zm]
  have factor (z : ℕ) (zm : z ∈ S) : (1 : ℚ) ≤ (z + 1) / (z - 2 - (S.card : ℚ)) := by
    rw [le_div_iff₀ (pos z zm)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have single := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun z : ℕ => ((z : ℚ) + 1) / (z - 2 - (S.card : ℚ)))
    (Finset.singleton_subset_iff.mpr pm)
    (fun z zm => zero_le_one.trans (factor z (Finset.singleton_subset_iff.mpr pm zm)))
    (fun z zm _ => factor z zm)
  have h := single.trans admissible
  rw [Finset.prod_singleton, div_le_iff₀ (pos p pm)] at h
  have lowQ : (p : ℚ) < 400 := by exact_mod_cast low
  linarith [Nat.cast_nonneg (α := ℚ) S.card]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R1.H2 := by
  intro K
  refine ⟨0, ?_⟩
  intro n hn _ S hS size adm _ _ _ _ h3 h257 _ _ _
  have n0 : n ≠ 0 := hn.2.ne'
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have enter (p : ℕ) (pr : p.Prime) (p2 : p ≠ 2) (d : p ∣ n) (lo : p < 400) :
      p ∈ n.primeFactors ∧ n.factorization p = 1 := by
    refine ⟨Nat.mem_primeFactors.mpr ⟨pr, d, n0⟩, ?_⟩
    have basic := pr.factorization_pos_of_dvd n0 d
    have no : ¬ 2 ≤ n.factorization p := fun large =>
      not_repeated_below (fun q qm => (size q qm).2) adm lo
        ((hS p).mpr ⟨pr, p2, (pr.pow_dvd_iff_le_factorization n0).mpr large⟩)
    exact le_antisymm (le_of_not_gt no) (Nat.succ_le_of_lt basic)
  have forward (p q : ℕ) (pm : p ∈ n.primeFactors) (e : n.factorization p = 1)
      (pr : q.Prime) (q2 : q ≠ 2) (d : q ∣ 1 + p) : q ∣ n := by
    have h : 1 + p ^ n.factorization p ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
      Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) pm
    rw [e, pow_one, balance] at h
    exact (pr.dvd_mul.mp (d.trans h)).resolve_left fun h2 =>
      q2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h2)
  obtain ⟨m257, e257⟩ := enter 257 (by norm_num) (by norm_num) h257 (by norm_num)
  have d43 := forward 257 43 m257 e257 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m43, e43⟩ := enter 43 (by norm_num) (by norm_num) d43 (by norm_num)
  have d11 := forward 43 11 m43 e43 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m11, e11⟩ := enter 11 (by norm_num) (by norm_num) d11 (by norm_num)
  have subset : ({257, 11} : Finset ℕ) ⊆ n.primeFactors := by
    intro p pm
    simp only [Finset.mem_insert, Finset.mem_singleton] at pm
    rcases pm with rfl | rfl
    · exact m257
    · exact m11
  have double := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) subset
  rw [Finset.prod_pair (by decide : (257 : ℕ) ≠ 11), e257, e11, pow_one, pow_one, balance] at double
  have eighteen : (18 : ℕ) ∣ 2 * n :=
    (show (18 : ℕ) ∣ (1 + 257) * (1 + 11) from by norm_num).trans double
  have square : 3 ^ 2 ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) eighteen
  have impossible := (Nat.prime_three.pow_dvd_iff_le_factorization n0).mp square
  rw [h3] at impossible
  exact ((by decide : ¬ (2 : ℕ) ≤ 1) impossible).elim

