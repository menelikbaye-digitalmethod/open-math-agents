import OMAStatements.S_arxiv_2608_27718

namespace OMA.R_arxiv_2608_27718_R1

open scoped BigOperators
open OMA.S_arxiv_2608_27718

/-- Sparse integer covers of zero-free cycle types with parts two and three. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, ZeroFree (ConjClasses.mk σ) →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
        (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S

/-- A cover by pairs of two-cycle and three-cycle counts bounds the number of classes. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
    (∀ σ : SymmetricGroup n, ZeroFree (ConjClasses.mk σ) →
      (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
      (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S) →
    zeroFreeCount n ≤ S.card

theorem bridge :
    ∀ f : ℕ → ℕ,
      (∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ^ k ≤ n) →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 0 < n → (f n : ℝ) ≤ C * Real.rpow (n : ℝ) ε := by
  intro f hf ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : 0 < (k : ℝ) := lt_trans (one_div_pos.mpr hε) hk
  have hkNat : 0 < k := by exact_mod_cast hkpos
  have hεk : 1 / (k : ℝ) ≤ ε := by
    apply (div_le_iff₀ hkpos).2
    have := (div_lt_iff₀ hε).1 hk
    linarith
  obtain ⟨N, hN⟩ := hf k hkNat
  let C : ℝ := (∑ i ∈ Finset.range N, (f i : ℝ)) + 1
  have hsum : 0 ≤ ∑ i ∈ Finset.range N, (f i : ℝ) := Finset.sum_nonneg (by intros; positivity)
  have hC : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨C, by linarith, ?_⟩
  intro n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow1 : 1 ≤ Real.rpow (n : ℝ) ε := Real.one_le_rpow hn1 hε.le
  by_cases hlarge : N ≤ n
  · have hpow : (f n : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hN n hlarge
    have hroot : (f n : ℝ) ≤ Real.rpow (n : ℝ) (1 / (k : ℝ)) := by
      have hr := Real.rpow_le_rpow (by positivity : 0 ≤ (f n : ℝ) ^ k) hpow
        (inv_nonneg.mpr hkpos.le)
      rw [Real.pow_rpow_inv_natCast (by positivity) hkNat.ne'] at hr
      simpa only [one_div, Real.rpow_eq_pow] using hr
    have hmono := Real.rpow_le_rpow_of_exponent_le hn1 hεk
    exact (hroot.trans hmono).trans (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) ε) hC)
  · have hnN : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hfC : (f n : ℝ) ≤ C := by
      have hsingle : (f n : ℝ) ≤ ∑ i ∈ Finset.range N, (f i : ℝ) :=
        Finset.single_le_sum (fun i _ => Nat.cast_nonneg (f i)) hnN
      dsimp [C]
      linarith
    exact hfC.trans (le_mul_of_one_le_right (by linarith : 0 ≤ C) hpow1)


theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_27718.main := by
  intro hcore hcount
  apply bridge zeroFreeCount
  intro k hk
  obtain ⟨N, hN⟩ := hcore k hk
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨S, hS, hcover⟩ := hN n hn
  exact (Nat.pow_le_pow_left (hcount n S hcover) k).trans hS

end OMA.R_arxiv_2608_27718_R1
