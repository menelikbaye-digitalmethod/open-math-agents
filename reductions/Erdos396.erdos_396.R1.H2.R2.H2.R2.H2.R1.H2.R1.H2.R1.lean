import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1

/-!
Reduce `Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2` by parametrizing
`n = B.factorial ^ (k + 1) * (u + 1) - 1` with `B ≥ 2 * k` (for `5 ≤ k`):
1. Closes `k + 1 ≤ n`, `p ^ (k + 1) ∣ n + 1` (`p ≤ k + 1`), the entire middle conjunct
   `k + 1 < p ≤ 2 * k` (`¬ p ∣ n - i`, so `factorization p = 0`), and `2 * k < p ≤ B` unconditionally.
2. For `B < p` with `p ∣ n - i` and `¬ p ^ 2 ∣ n - i`, proves `(n - i).factorization p = 1` and
   shows that a single cofactor-carry witness `1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)`
   automatically implies `j ≤ Nat.log p (2 * ((n - i) / p))`, giving `1 ≤ card`.
3. Decouples into cofactor-carry witness density (`H1`, free of `Nat.log`, `factorization`, and
   `card`) and an unconditional elementary prime-square exception bound (`H2`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma one_le_cofactor_carry_card {q p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (q % p ^ j)) :
    1 ≤ ((Icc 1 (Nat.log p (2 * q))).filter (fun j' => p ^ j' ≤ 2 * (q % p ^ j'))).card := by
  have hmod_le : q % p ^ j ≤ q := Nat.mod_le q (p ^ j)
  have hpj_le : p ^ j ≤ 2 * q := by omega
  have hj_le : j ≤ Nat.log p (2 * q) := Nat.le_log_of_pow_le hp.one_lt hpj_le
  have hmem : j ∈ (Icc 1 (Nat.log p (2 * q))).filter (fun j' => p ^ j' ≤ 2 * (q % p ^ j')) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1, hj_le⟩, hcarry⟩
  exact card_pos.mpr ⟨j, hmem⟩

private lemma fac_eq_one_of_dvd_not_sq {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hdvd : p ∣ m) (hnsq : ¬ p ^ 2 ∣ m) : m.factorization p = 1 := by
  have hpos : 0 < m.factorization p := hp.factorization_pos_of_dvd hm hdvd
  have hle : m.factorization p ≤ 1 := by
    by_contra hgt
    exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr (by omega))
  omega

private lemma k_succ_le_param_n {k B u : ℕ} (hk : 5 ≤ k) (hB : 2 * k ≤ B) :
    k + 1 ≤ B.factorial ^ (k + 1) * (u + 1) - 1 := by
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
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (2 * k), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (2 * k), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hC2, hB⟩ := h1 k hk
  obtain ⟨B₀, hB₀⟩ := h2 k hk C hC2
  obtain ⟨B, hBge, hT⟩ := hB B₀
  have hB2k : 2 * k ≤ B := le_trans (le_max_right B₀ (2 * k)) hBge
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
  have hkn : k + 1 ≤ n := k_succ_le_param_n hk hB2k
  have hApos : 1 ≤ A * (u + 1) := by
    have : 1 ≤ B.factorial := Nat.factorial_pos B
    have : 1 ≤ A := Nat.one_le_pow (k + 1) B.factorial (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : n + 1 = A * (u + 1) := by omega
  refine ⟨n, hkn, ?_, ?_, ?_⟩
  · intro p hp hpk
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ A := pow_dvd_pow_of_dvd hpfac (k + 1)
    rw [hn1]
    exact dvd_mul_of_dvd_left hppow (u + 1)
  · intro p hp hkp hp2k i hik
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hpA : p ∣ A := dvd_pow hpfac (by omega)
    have hpn1 : p ∣ n + 1 := by
      rw [hn1]
      exact dvd_mul_of_dvd_left hpA (u + 1)
    have hndvd : ¬ p ∣ n - i := not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega)
    rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
    exact Nat.zero_le _
  · intro p hp h2kp i hik hpdvd
    by_cases hpB : p ≤ B
    · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hpA : p ∣ A := dvd_pow hpfac (by omega)
      have hpn1 : p ∣ n + 1 := by
        rw [hn1]
        exact dvd_mul_of_dvd_left hpA (u + 1)
      exact absurd hpdvd (not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega))
    · have hBp : B < p := by omega
      have hnsq : ¬ p ^ 2 ∣ n - i := by
        intro hsq
        apply huBad
        simp only [Bad, mem_filter]
        exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
      have hfac1 : (n - i).factorization p = 1 :=
        fac_eq_one_of_dvd_not_sq hp (by omega) hpdvd hnsq
      obtain ⟨j, hj1, hjc⟩ := hcarry u huS p hp hBp i hik hpdvd
      rw [hfac1, pow_one]
      exact one_le_cofactor_carry_card hp hj1 hjc

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1
