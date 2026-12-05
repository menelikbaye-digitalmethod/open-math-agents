import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1

/-!
Parametrize `n = (B.factorial ^ (k + 1)) * (u + 1) - 1` with `B ≥ k + 1` (for `5 ≤ k`):
1. Closes `k < n` and `p ^ (k + 1) ∣ n + 1` for all `p ≤ k` unconditionally.
2. Closes `p = k + 1` unconditionally (`i < k` has `¬ p ∣ n - i`; `i = k` has `padicValNat p (n - k) = 1`
   and `n % p = p - 1`, giving the `j = 1` high-digit witness) and `k + 1 < p ≤ B` (`¬ p ∣ n - i`).
3. Proves that any single digit witness `1 ≤ j ∧ p ≤ 2 * ((n / p ^ (j - 1)) % p)` automatically
   satisfies `p ^ j ≤ 2 * n`, hence `j ≤ Nat.log p (2 * n)` and `1 ≤ card`.
4. Decouples `Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R1.H3.R1.H2` into:
   - `H1`: positive-density set `S ⊆ range T` of `u` with a single high base-`p` digit witness
     for every prime `B < p` dividing `n - i` (`Nat.log`-free, `padicValNat`-free, `card`-free).
   - `H2`: unconditional elementary prime-square exception bound `C * |BadSq(T, B)| ≤ T` for large `B, T`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1

open Finset
open scoped Classical

private lemma one_le_digit_card {n p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hdig : p ≤ 2 * ((n / p ^ (j - 1)) % p)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * n))).filter
      (fun j' => p ≤ 2 * ((n / p ^ (j' - 1)) % p))).card := by
  have hmod_le : (n / p ^ (j - 1)) % p ≤ n / p ^ (j - 1) := Nat.mod_le _ _
  have hp_le : p ≤ 2 * (n / p ^ (j - 1)) := by omega
  have hpj_le : p ^ j ≤ 2 * n := by
    have hpow : p ^ j = p * p ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, Nat.mul_comm]
    have hmul : p * p ^ (j - 1) ≤ 2 * (n / p ^ (j - 1)) * p ^ (j - 1) :=
      Nat.mul_le_mul_right (p ^ (j - 1)) hp_le
    have hdiv : (n / p ^ (j - 1)) * p ^ (j - 1) ≤ n := Nat.div_mul_le_self n (p ^ (j - 1))
    linarith
  have hj_le : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hpj_le
  have hmem : j ∈ (Icc 1 (Nat.log p (2 * n))).filter
      (fun j' => p ≤ 2 * ((n / p ^ (j' - 1)) % p)) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hj_le⟩, hdig⟩
  exact card_pos.mpr ⟨j, hmem⟩

private lemma padicValNat_le_one_of_not_sq_dvd {m p : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ padicValNat p m := by omega
  have hfac : padicValNat p m = m.factorization p := (Nat.factorization_def m hp).symm
  rw [hfac] at h2
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr h2)

private lemma k_lt_param_n {k B u : ℕ} (hk : 5 ≤ k) (hBk : k + 1 ≤ B) :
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

private lemma mod_eq_pred_of_dvd_succ {n p : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (hdvd : p ∣ n + 1) : n % p = p - 1 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : 1 ≤ q := by
    by_contra h0
    have : q = 0 := by omega
    rw [this, mul_zero] at hq
    omega
  have hn_eq : n = (p - 1) + p * (q - 1) := by
    have hp2 := hp.two_le
    have : p * q = p + p * (q - 1) := by
      calc p * q = p * (1 + (q - 1)) := by congr 1; omega
        _ = p + p * (q - 1) := by ring
    omega
  rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := hp.two_le; omega)]

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ≤ 2 * ((n / p ^ (j - 1)) % p)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hC2, hB⟩ := h1 k hk
  obtain ⟨B₀, hB₀⟩ := h2 k hk C hC2
  obtain ⟨B, hBge, hT⟩ := hB B₀
  have hBk : k + 1 ≤ B := le_trans (le_max_right B₀ (k + 1)) hBge
  obtain ⟨T₀, hT₀⟩ := hB₀ B hBge
  obtain ⟨T, hTge, S, hST, hScard, hdig⟩ := hT T₀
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
  have hkn : k < n := k_lt_param_n hk hBk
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
  · intro p hp hkp i hik hpdvd
    by_cases hpB : p ≤ B
    · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hp2A : p ^ 2 ∣ A := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ k + 1))
        (pow_dvd_pow_of_dvd hpfac (k + 1))
      have hp2n1 : p ^ 2 ∣ n + 1 := by
        rw [hn1]
        exact dvd_mul_of_dvd_left hp2A (u + 1)
      have hpn1 : p ∣ n + 1 := dvd_trans (dvd_pow_self p (by decide)) hp2n1
      by_cases hi_lt : i + 1 < p
      · exact absurd hpdvd (not_dvd_sub_of_dvd_succ (by omega) hpn1 hi_lt)
      · have hpeq : p = i + 1 := by omega
        have hnsq : ¬ p ^ 2 ∣ n - i := by
          intro hsq
          have heq : (n - i) + p = n + 1 := by omega
          have hp2p : p ^ 2 ∣ p := (Nat.dvd_add_right hsq).mp (heq ▸ hp2n1)
          have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hp2p
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        have hval1 : padicValNat p (n - i) ≤ 1 :=
          padicValNat_le_one_of_not_sq_dvd hp (by omega) hnsq
        have hmod : n % p = p - 1 := mod_eq_pred_of_dvd_succ hp (by omega) hpn1
        have hdig1 : p ≤ 2 * ((n / p ^ (1 - 1)) % p) := by
          simp only [Nat.sub_self, pow_zero, Nat.div_one, hmod]
          have := hp.two_le
          omega
        exact le_trans hval1 (one_le_digit_card hp (le_refl 1) hdig1)
    · have hBp : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := by
        intro hsq
        apply huBad
        simp only [Bad, mem_filter]
        exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
      have hval1 : padicValNat p (n - i) ≤ 1 :=
        padicValNat_le_one_of_not_sq_dvd hp (by omega) hnsq
      obtain ⟨j, hj1, hjd⟩ := hdig u huS p hp hBp i hik hpdvd
      exact le_trans hval1 (one_le_digit_card hp hj1 hjd)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1_H3_R1_H2_R1
