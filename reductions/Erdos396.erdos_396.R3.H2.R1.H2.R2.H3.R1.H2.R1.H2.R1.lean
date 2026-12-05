import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1

/-!
Reduce `Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2`:
1. Closes `k = 0` unconditionally with `n = 1`.
2. For `1 ≤ k`, parametrizes `n = B.factorial ^ (k + 1) * (u + 1) - 1` (`B ≥ k + 1`), closing
   `k < n`, `p ^ (k + 1) ∣ n + 1` (`p ≤ k + 1`), and `¬ p ∣ n - i` (`k + 1 < p ≤ B`) unconditionally.
3. Proves that for any prime `p > k + 1`, at most one `i ∈ range (k + 1)` satisfies `p ∣ n - i`,
   so whenever `¬ p ^ 2 ∣ n - i` for all `i ≤ k`, `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1`,
   and any single carry witness `1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)` gives `1 ≤ card`.
4. Decouples into carry-witness density (`H1`, free of `∑`, `padicValNat`, and `card`) and an
   unconditional elementary prime-square exception bound (`H2`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma one_le_carry_card {n p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    1 ≤ ((Ico 1 (2 * n + 1)).filter fun j' => p ^ j' ≤ 2 * (n % p ^ j')).card := by
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2j : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
  have hj_lt_2j : j < 2 ^ j := Nat.lt_two_pow_self
  have hmem : j ∈ (Ico 1 (2 * n + 1)).filter (fun j' => p ^ j' ≤ 2 * (n % p ^ j')) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, by omega⟩, hcarry⟩
  exact card_pos.mpr ⟨j, hmem⟩

private lemma padicValNat_le_one_of_not_sq_dvd {m p : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ padicValNat p m := by omega
  have hfac : padicValNat p m = m.factorization p := (Nat.factorization_def m hp).symm
  rw [hfac] at h2
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr h2)

private lemma unique_dvd_in_window {k n p i₁ i₂ : ℕ} (hkn : k < n) (hkp : k + 1 < p)
    (hi₁ : i₁ < k + 1) (hi₂ : i₂ < k + 1) (hd₁ : p ∣ n - i₁) (hd₂ : p ∣ n - i₂) :
    i₁ = i₂ := by
  by_cases hle : i₁ ≤ i₂
  · have hsub : (n - i₁) - (n - i₂) = i₂ - i₁ := by omega
    have hd : p ∣ i₂ - i₁ := hsub ▸ Nat.dvd_sub hd₁ hd₂
    by_contra hne
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  · have hsub : (n - i₂) - (n - i₁) = i₁ - i₂ := by omega
    have hd : p ∣ i₁ - i₂ := hsub ▸ Nat.dvd_sub hd₂ hd₁
    exact absurd hd (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

private lemma sum_padicValNat_le_one {k n p : ℕ} (hkn : k < n) (hp : p.Prime) (hkp : k + 1 < p)
    (hnsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1 := by
  by_cases hex : ∃ i ∈ range (k + 1), p ∣ n - i
  · obtain ⟨i₀, hi₀, hd₀⟩ := hex
    have hzero : ∀ i ∈ range (k + 1), i ≠ i₀ → padicValNat p (n - i) = 0 := by
      intro i hi hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hne (unique_dvd_in_window hkn hkp (mem_range.mp hi) (mem_range.mp hi₀) hd hd₀)
    rw [sum_eq_single i₀ hzero (fun h => absurd hi₀ h)]
    have hi₀_le : i₀ ≤ k := by
      have := mem_range.mp hi₀
      omega
    exact padicValNat_le_one_of_not_sq_dvd hp (by omega) (hnsq i₀ hi₀_le)
  · push Not at hex
    have h0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
      apply sum_eq_zero
      intro i hi
      exact padicValNat.eq_zero_of_not_dvd (hex i hi)
    omega

private lemma k_lt_param_n {k B u : ℕ} (hk : 1 ≤ k) (hBk : k + 1 ≤ B) :
    k < B.factorial ^ (k + 1) * (u + 1) - 1 := by
  have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hpow_ge : B.factorial ^ 2 ≤ B.factorial ^ (k + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : k + 2 ≤ B.factorial ^ 2 := by nlinarith
  have hmul : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

private lemma not_dvd_sub_of_dvd_succ {n i p : ℕ} (hi : i < n)
    (hdvd : p ∣ n + 1) (hlt : i + 1 < p) : ¬ p ∣ n - i := by
  intro hsub
  have heq : (n - i) + (i + 1) = n + 1 := by omega
  have hi1 : p ∣ i + 1 := (Nat.dvd_add_right hsub).mp (heq ▸ hdvd)
  exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hi1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 k
  by_cases hk0 : k = 0
  · subst hk0
    refine ⟨1, by decide, ?_, ?_⟩
    · intro p hp hp1
      have := hp.two_le
      omega
    · intro p hp h1p hp1
      omega
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨C, hC2, hB⟩ := h1 k hk1
    obtain ⟨B₀, hB₀⟩ := h2 k hk1 C hC2
    obtain ⟨B, hBge, hT⟩ := hB B₀
    have hBk : k + 1 ≤ B := le_trans (le_max_right B₀ (k + 1)) hBge
    obtain ⟨T₀, hT₀⟩ := hB₀ B hBge
    obtain ⟨T, hTge, S, hST, hScard, hcarry⟩ := hT T₀
    let Bad := (range T).filter (fun u =>
      let n := B.factorial ^ (k + 1) * (u + 1) - 1
      ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)
    have hBad : C * Bad.card ≤ T := hT₀ T hTge
    have hlt_card : Bad.card < S.card := by nlinarith
    have hne : (S \ Bad).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
      have := card_le_card hemp
      omega
    obtain ⟨u, hu⟩ := hne
    rw [mem_sdiff] at hu
    rcases hu with ⟨huS, huBad⟩
    let A := B.factorial ^ (k + 1)
    let n := A * (u + 1) - 1
    have hkn : k < n := k_lt_param_n hk1 hBk
    have hApos : 1 ≤ A * (u + 1) := by
      have : 1 ≤ B.factorial := Nat.factorial_pos B
      have : 1 ≤ A := Nat.one_le_pow (k + 1) B.factorial (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hn1 : n + 1 = A * (u + 1) := by omega
    refine ⟨n, hkn, ?_, ?_⟩
    · intro p hp hpk
      have hpB : p ≤ B := by omega
      have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hppow : p ^ (k + 1) ∣ A := pow_dvd_pow_of_dvd hpfac (k + 1)
      rw [hn1]
      exact dvd_mul_of_dvd_left hppow (u + 1)
    · intro p hp hpk _hpn
      by_cases hpB : p ≤ B
      · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
        have hpA : p ∣ A := dvd_pow hpfac (by omega)
        have hpn1 : p ∣ n + 1 := by
          rw [hn1]
          exact dvd_mul_of_dvd_left hpA (u + 1)
        have h0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
          apply sum_eq_zero
          intro i hi
          have hi_lt : i < k + 1 := mem_range.mp hi
          exact padicValNat.eq_zero_of_not_dvd
            (not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega))
        rw [h0]
        exact Nat.zero_le _
      · have hBp : B < p := by omega
        by_cases hex : ∃ i ≤ k, p ∣ n - i
        · obtain ⟨i₀, hi₀, hd₀⟩ := hex
          have hnsq : ∀ i ≤ k, ¬ p ^ 2 ∣ n - i := by
            intro i hik hsq
            apply huBad
            simp only [Bad, mem_filter]
            exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
          have hsum1 : ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ 1 :=
            sum_padicValNat_le_one hkn hp hpk hnsq
          obtain ⟨j, hj1, hjc⟩ := hcarry u huS p hp hBp i₀ hi₀ hd₀
          exact le_trans hsum1 (one_le_carry_card hp hj1 hjc)
        · push Not at hex
          have h0 : ∑ i ∈ range (k + 1), padicValNat p (n - i) = 0 := by
            apply sum_eq_zero
            intro i hi
            have hik : i ≤ k := by
              have := mem_range.mp hi
              omega
            exact padicValNat.eq_zero_of_not_dvd (hex i hik)
          rw [h0]
          exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1
