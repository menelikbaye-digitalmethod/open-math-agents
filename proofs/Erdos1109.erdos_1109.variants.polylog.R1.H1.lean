import OMAReductions.R_Erdos1109_erdos_1109_variants_polylog_R1

/-!
Proves that any `A ⊆ Finset.Icc 1 N` with squarefree sumset `A + A` is monochromatic modulo `4`
(all `≡ 1 (mod 4)` or all `≡ 3 (mod 4)`) and avoids prime-square divisors in pairwise sums,
then bounds `Erdos1109.f N ≤ K * (Nat.log 2 N) ^ d` and transfers via `2 ^ Nat.log 2 N ≤ N`
to `(f N : ℝ) =O[atTop] (Real.log N) ^ (d : ℝ)`.
-/

open scoped Pointwise

namespace OMA.R_Erdos1109_erdos_1109_variants_polylog_R1

private lemma not_four_dvd_of_squarefree {n : ℕ} (h : Squarefree n) : ¬ 4 ∣ n := by
  intro h4
  have h22 : 2 * 2 ∣ n := by simpa using h4
  exact absurd (h 2 h22) (by decide)

private lemma mono_mod_four_of_squarefree_sumset {A : Finset ℕ}
    (hsq : ∀ n ∈ A + A, Squarefree n) :
    (∀ a ∈ A, a % 4 = 1) ∨ (∀ a ∈ A, a % 4 = 3) := by
  have hodd : ∀ a ∈ A, a % 4 = 1 ∨ a % 4 = 3 := by
    intro a ha
    have h2a : Squarefree (a + a) := hsq (a + a) (Finset.add_mem_add ha ha)
    have h4 := not_four_dvd_of_squarefree h2a
    omega
  by_cases h1 : ∀ a ∈ A, a % 4 = 1
  · exact Or.inl h1
  · right
    push Not at h1
    obtain ⟨a₀, ha₀, ha₀_ne1⟩ := h1
    have ha₀3 : a₀ % 4 = 3 := (hodd a₀ ha₀).resolve_left ha₀_ne1
    intro b hb
    rcases hodd b hb with hb1 | hb3
    · exfalso
      have hab : Squarefree (a₀ + b) := hsq (a₀ + b) (Finset.add_mem_add ha₀ hb)
      have h4 : 4 ∣ a₀ + b := by omega
      exact not_four_dvd_of_squarefree hab h4
    · exact hb3

end OMA.R_Erdos1109_erdos_1109_variants_polylog_R1

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_variants_polylog_R1.H1 := by
  rintro ⟨d, K, hd1, hK1, hK⟩
  refine ⟨(d : ℝ), by exact_mod_cast (by omega : 0 < d), ?_⟩
  rw [Asymptotics.isBigO_iff]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / (Real.log 2) ^ d, Filter.eventually_atTop.mpr ⟨4, fun N hN => ?_⟩⟩
  have hf_le : Erdos1109.f N ≤ K * (Nat.log 2 N) ^ d := by
    unfold Erdos1109.f
    refine csSup_le ⟨0, ∅, Finset.empty_subset _, by simp, rfl⟩ ?_
    rintro k ⟨A, hsub, hsq, rfl⟩
    refine hK N hN A hsub
      (OMA.R_Erdos1109_erdos_1109_variants_polylog_R1.mono_mod_four_of_squarefree_sumset hsq) ?_
    intro a ha b hb _ p hp hp2
    have hsq_ab : Squarefree (a + b) := hsq (a + b) (Finset.add_mem_add ha hb)
    have hpp : p * p ∣ a + b := by simpa [sq] using hp2
    exact hp.not_isUnit (hsq_ab p hpp)
  have hpow : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 N) hpow_r
    simpa [Real.log_pow] using h
  have hnatlog_le : (Nat.log 2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hf_r : (Erdos1109.f N : ℝ) ≤ (K : ℝ) * (Nat.log 2 N : ℝ) ^ d := by exact_mod_cast hf_le
  have hpow_bound : (Nat.log 2 N : ℝ) ^ d ≤ (Real.log (N : ℝ) / Real.log 2) ^ d :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hnatlog_le d
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hlogN_nn _), Real.rpow_natCast]
  calc (Erdos1109.f N : ℝ)
      ≤ (K : ℝ) * (Nat.log 2 N : ℝ) ^ d := hf_r
    _ ≤ (K : ℝ) * (Real.log (N : ℝ) / Real.log 2) ^ d :=
        mul_le_mul_of_nonneg_left hpow_bound (Nat.cast_nonneg K)
    _ = (K : ℝ) / (Real.log 2) ^ d * (Real.log (N : ℝ)) ^ d := by
        rw [div_pow]; ring
