import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R2
import Mathlib

/-!
# Passing to a subprogression with no dense long subprogression

Step H1 of reduction R32.H2.R2 of Erdős 142 (reduction by @bennybuoy): for 1 ≤ p ≤ 2, N ≥ 2
and A ⊆ [1, N] there are 2 ≤ M ≤ N, a, q > 0 and B ⊆ [0, M) with a + b q in A for all b in B,
such that |A| (log N)^p / N ≤ |B| (log M)^p / M and every progression u, u + d, ...,
u + (L - 1) d inside [0, M) with M ≤ L^2 contains at most 4 L |B| / M elements of B. An
extremal argument.

Proof. For 2 ≤ M ≤ N, a and q > 0 let B(M, a, q) be the set of b < M with a + b q in A. The
score |B| (log M)^p / M takes finitely many values, so some configuration maximises it; the
configuration (N, 1, 1) has B a copy of A, which gives the first inequality. A progression
u + i d (i < L) inside [0, M) with M ≤ L^2 has 2 ≤ L ≤ M and corresponds to the configuration
(L, a + u q, q d), whose B is the set of i < L with u + i d in B(M, a, q). By maximality
|B'| (log L)^p / L ≤ |B| (log M)^p / M, and log M ≤ 2 log L gives (log M)^p ≤ 4 (log L)^p,
hence M |B'| ≤ 4 L |B|.
-/

namespace OMAReg

/-- Among all subprogression configurations (M, a, q) the one maximising
|B| (log M)^p / M has no long subprogression of density above four times its own. -/
theorem reg (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (N : ℕ) (hN : 2 ≤ N) (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) :
    ∃ (M a q : ℕ) (B : Finset ℕ), 2 ≤ M ∧ M ≤ N ∧ 0 < q ∧
      B ⊆ Finset.range M ∧ (∀ b ∈ B, a + b * q ∈ A) ∧
      (A.card : ℝ) * Real.log (N : ℝ) ^ p / N ≤ (B.card : ℝ) * Real.log (M : ℝ) ^ p / M ∧
      ∀ u d L : ℕ, 0 < d → M ≤ L ^ 2 → u + (L - 1) * d < M →
        M * ((Finset.range L).filter (fun i ↦ u + i * d ∈ B)).card ≤ 4 * L * B.card := by
  classical
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℕ → ℕ → ℕ → Finset ℕ,
      Bs = fun M a q => (Finset.range M).filter (fun b => a + b * q ∈ A) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ × ℕ → ℝ,
      f = fun z => (z.2 : ℝ) * Real.log (z.1 : ℝ) ^ p / z.1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Finset (ℕ × ℕ),
      F = ((Finset.Icc 2 N) ×ˢ (Finset.range (N + 1))).filter
        (fun z => ∃ a q : ℕ, 0 < q ∧ z.2 = (Bs z.1 a q).card) := ⟨_, rfl⟩
  have hmemF : ∀ M n, (M, n) ∈ F ↔
      (2 ≤ M ∧ M ≤ N) ∧ n ≤ N ∧ ∃ a q : ℕ, 0 < q ∧ n = (Bs M a q).card := by
    intro M n
    simp only [hF, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, Nat.lt_succ_iff.mp h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, Nat.lt_succ_of_le h2⟩, h3⟩
  have hBcard : ∀ M a q, (Bs M a q).card ≤ M := by
    intro M a q
    rw [hBs]
    calc ((Finset.range M).filter (fun b => a + b * q ∈ A)).card
        ≤ (Finset.range M).card := Finset.card_filter_le _ _
      _ = M := Finset.card_range M
  have hinit : (N, A.card) ∈ F := by
    rw [hmemF]
    refine ⟨⟨hN, le_refl N⟩, ?_, 1, 1, one_pos, ?_⟩
    · calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
        _ = N := by simp
    · rw [hBs]
      show A.card = ((Finset.range N).filter (fun b => 1 + b * 1 ∈ A)).card
      symm
      apply Finset.card_bij (fun b _ => 1 + b * 1)
      · intro b hb
        exact (Finset.mem_filter.mp hb).2
      · intro b hb b' hb' h
        have h' : 1 + b * 1 = 1 + b' * 1 := h
        omega
      · intro y hy
        have hy1 := Finset.mem_Icc.mp (hA hy)
        have e1 : 1 + (y - 1) * 1 = y := by omega
        refine ⟨y - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, e1⟩
        rw [e1]
        exact hy
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image F f ⟨_, hinit⟩
  obtain ⟨M, n⟩ := z
  obtain ⟨⟨hM2, hMN⟩, hnN, a, q, hq, hn⟩ := (hmemF M n).mp hz
  refine ⟨M, a, q, Bs M a q, hM2, hMN, hq, ?_, ?_, ?_, ?_⟩
  · rw [hBs]
    exact Finset.filter_subset _ _
  · intro b hb
    rw [hBs] at hb
    exact (Finset.mem_filter.mp hb).2
  · have h := hmax _ hinit
    rw [hf] at h
    rw [← hn]
    exact h
  · intro u d L hd hML hud
    have hL2 : 2 ≤ L := by
      by_contra h
      have h1 : L ≤ 1 := by omega
      have h2 : L ^ 2 ≤ 1 := by
        calc L ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h1 2
          _ = 1 := by norm_num
      omega
    have hLM : L ≤ M := by
      have h1 : (L - 1) * 1 ≤ (L - 1) * d := Nat.mul_le_mul_left _ hd
      omega
    have hsubB : (Finset.range L).filter (fun i => u + i * d ∈ Bs M a q)
        = Bs L (a + u * q) (q * d) := by
      rw [hBs]
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      have e1 : a + u * q + i * (q * d) = a + (u + i * d) * q := by ring
      constructor
      · rintro ⟨hi, hlt, hmem⟩
        refine ⟨hi, ?_⟩
        rw [e1]
        exact hmem
      · rintro ⟨hi, hmem⟩
        have h1 : i * d ≤ (L - 1) * d := Nat.mul_le_mul_right _ (by omega)
        refine ⟨hi, by omega, ?_⟩
        rw [← e1]
        exact hmem
    rw [hsubB]
    have hin : (L, (Bs L (a + u * q) (q * d)).card) ∈ F := by
      rw [hmemF]
      exact ⟨⟨hL2, hLM.trans hMN⟩, (hBcard _ _ _).trans (hLM.trans hMN), a + u * q, q * d,
        Nat.mul_pos hq hd, rfl⟩
    have hle := hmax _ hin
    rw [hf] at hle
    have hle' : ((Bs L (a + u * q) (q * d)).card : ℝ) * Real.log (L : ℝ) ^ p / L
        ≤ (n : ℝ) * Real.log (M : ℝ) ^ p / M := hle
    rw [← hn]
    obtain ⟨m', hm'⟩ : ∃ m' : ℕ, m' = (Bs L (a + u * q) (q * d)).card := ⟨_, rfl⟩
    rw [← hm'] at hle' ⊢
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hlogL : 0 < Real.log (L : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < L by omega))
    have hlogM0 : 0 ≤ Real.log (M : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have hlogML : Real.log (M : ℝ) ≤ 2 * Real.log (L : ℝ) := by
      have h1 : (M : ℝ) ≤ (L : ℝ) ^ 2 := by exact_mod_cast hML
      have h2 := Real.log_le_log hMpos h1
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith
    have hp0 : 0 ≤ p := by linarith
    have h2p : (2 : ℝ) ^ p ≤ 4 := by
      calc (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hp2
        _ = 4 := by rw [Real.rpow_two]; norm_num
    have hpow : Real.log (M : ℝ) ^ p ≤ 4 * Real.log (L : ℝ) ^ p := by
      calc Real.log (M : ℝ) ^ p ≤ (2 * Real.log (L : ℝ)) ^ p :=
            Real.rpow_le_rpow hlogM0 hlogML hp0
        _ = (2 : ℝ) ^ p * Real.log (L : ℝ) ^ p := Real.mul_rpow (by norm_num) hlogL.le
        _ ≤ 4 * Real.log (L : ℝ) ^ p :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hlogL.le p)
    have hPL : 0 < Real.log (L : ℝ) ^ p := Real.rpow_pos_of_pos hlogL p
    have h3 : (m' : ℝ) * Real.log (L : ℝ) ^ p / L
        ≤ (n : ℝ) * (4 * Real.log (L : ℝ) ^ p) / M :=
      hle'.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)) hMpos.le)
    rw [div_le_div_iff₀ hLpos hMpos] at h3
    have h5 : Real.log (L : ℝ) ^ p * ((M : ℝ) * m')
        ≤ Real.log (L : ℝ) ^ p * (4 * L * n) := by linarith
    have h4 : (M : ℝ) * m' ≤ 4 * L * n := le_of_mul_le_mul_left h5 hPL
    exact_mod_cast h4

end OMAReg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R2.H1 :=
  fun p hp1 hp2 N hN A hA => OMAReg.reg p hp1 hp2 N hN A hA
