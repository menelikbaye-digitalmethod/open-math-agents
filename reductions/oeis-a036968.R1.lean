import OMAStatements.S_oeis_a036968

-- Reduction oeis-a036968.R1: split at the Kreweras triangle (Fu, Lin, Sun, arXiv 2109.11506, Lemma 2.1 and Theorem 2.2); H1 is the matrix side, H2 the Bernoulli side.
namespace OMA.R_oeis_a036968_R1

open OMA.S_oeis_a036968

def H1 : Prop := ∀ K : ℕ → ℕ → ℤ,
  (∀ m, K m 0 = 0) → K 0 1 = 1 →
  (∀ m j, j ≤ m + 1 → K (m + 1) (2 * j + 1) =
    K (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), K m i) →
  (∀ m j, j ≤ m → K (m + 1) (2 * j + 2) =
    K (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), K m i) →
  ∀ m, (M (2 * m + 3)).permanent = (-1) ^ (m + 1) * ∑ k ∈ Finset.Icc 1 (2 * m + 1), K m k

def H2 : Prop := ∃ K : ℕ → ℕ → ℤ,
  (∀ m, K m 0 = 0) ∧ K 0 1 = 1 ∧
  (∀ m j, j ≤ m + 1 → K (m + 1) (2 * j + 1) =
    K (m + 1) (2 * j) + ∑ i ∈ Finset.Icc (2 * j) (2 * m + 1), K m i) ∧
  (∀ m j, j ≤ m → K (m + 1) (2 * j + 2) =
    K (m + 1) (2 * j + 1) - ∑ i ∈ Finset.Icc 1 (2 * j), K m i) ∧
  ∀ m, a (2 * m + 4) = (-1) ^ m * ((∑ k ∈ Finset.Icc 1 (2 * m + 1), K m k : ℤ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a036968.main := by
  intro h1 h2 n hn
  obtain ⟨K, k0, k1, k2, k3, hK⟩ := h2
  have h1 := h1 K k0 k1 k2 k3
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have ha : a (p + 1 + (p + 1) + 1) = 0 := by
      unfold a
      rw [bernoulli_eq_zero_of_odd ⟨p + 1, by ring⟩ (by omega), mul_zero]
    have hp : (M (p + 1 + (p + 1))).permanent = 0 := by
      unfold Matrix.permanent
      refine Finset.sum_eq_zero fun σ _ => ?_
      refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm ⟨p, by omega⟩)) ?_
      have hlt := (σ.symm ⟨p, by omega⟩).isLt
      simp only [Equiv.apply_symm_apply, M, Matrix.of_apply]
      apply Int.ediv_eq_zero_of_lt
      · push_cast; omega
      · push_cast; omega
    rw [ha, hp]; simp
  · rcases m with _ | m
    · have ha : a 2 = -1 := by unfold a; rw [bernoulli_two]; norm_num
      have hp : (M 1).permanent = 1 := by
        rw [Matrix.permanent_unique]; simp [M]
      show -a 2 = (((M 1).permanent : ℤ) : ℚ)
      rw [ha, hp]; norm_num
    · have e : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [e, h1 m, show 2 * m + 3 + 1 = 2 * m + 4 by ring, hK m]
      push_cast; ring

end OMA.R_oeis_a036968_R1
