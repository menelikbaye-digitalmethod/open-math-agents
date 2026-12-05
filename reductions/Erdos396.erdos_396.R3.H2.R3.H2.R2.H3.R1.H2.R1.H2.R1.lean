import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1

/-!
Parametrize `n = (B.factorial ^ (k + 1)) * (u + 1) - 1` with `k ≥ max K 2` and `B ≥ k + 1`:
1. Proves unconditionally that `k < n`, `p ^ (k + 1) ∣ n + 1` for all primes `p ≤ k + 1`, and
   `¬ p ∣ n - i` for all intermediate primes `k + 1 < p ≤ B` and `i ≤ k`.
2. Proves that a single carry witness `1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)` gives `j ∈ Ico 1 (2 * n + 1)`
   and `(2 * n) / p ^ j - 2 * (n / p ^ j) = 1`, yielding `1 ≤ ∑ ...`.
3. Decouples `Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H2` into:
   - `H1`: positive-density set `S ⊆ range T` of `u` satisfying the single carry-witness condition
     for all primes `B < p` dividing `n - i` (`padicValNat`-free and sum-free).
   - `H2`: unconditional elementary prime-square exception bound `C * |BadSq(T, B)| ≤ T` for large `B, T`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma carry_term_eq_one {n p j : ℕ} (hp : p.Prime)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := by
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  set M := p ^ j
  set q := n / M
  set r := n % M
  have hdivmod : M * q + r = n := Nat.div_add_mod n M
  have hr_lt : r < M := Nat.mod_lt n hpj_pos
  have h2n_eq : 2 * n = (2 * r - M) + M * (2 * q + 1) := by
    have hmul : M * (2 * q + 1) = 2 * (M * q) + M := by ring
    omega
  have h2r_lt : 2 * r - M < M := by omega
  have hdiv2 : (2 * n) / M = 2 * q + 1 := by
    rw [h2n_eq, Nat.add_mul_div_left _ _ hpj_pos, Nat.div_eq_of_lt h2r_lt, zero_add]
  omega

private lemma one_le_carry_sum {n p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) :
    1 ≤ ∑ j' ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j' - 2 * (n / p ^ j')) := by
  have hmod_le : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2j : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp.two_le j
  have hj_lt_2j : j < 2 ^ j := Nat.lt_two_pow_self
  have hj_mem : j ∈ Ico 1 (2 * n + 1) := mem_Ico.mpr ⟨hj1, by omega⟩
  have hterm : (2 * n) / p ^ j - 2 * (n / p ^ j) = 1 := carry_term_eq_one hp hcarry
  calc 1 = (2 * n) / p ^ j - 2 * (n / p ^ j) := hterm.symm
    _ ≤ ∑ j' ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j' - 2 * (n / p ^ j')) :=
      single_le_sum (f := fun j' => (2 * n) / p ^ j' - 2 * (n / p ^ j'))
        (fun _ _ => Nat.zero_le _) hj_mem

private lemma padicValNat_le_one_of_not_sq_dvd {m p : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hnsq : ¬ p ^ 2 ∣ m) : padicValNat p m ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ padicValNat p m := by omega
  have hfac : padicValNat p m = m.factorization p := (Nat.factorization_def m hp).symm
  rw [hfac] at h2
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm).mpr h2)

private lemma k_lt_param_n {k B u : ℕ} (hk : 2 ≤ k) (hBk : k + 1 ≤ B) :
    k < B.factorial ^ (k + 1) * (u + 1) - 1 := by
  have hB3 : 3 ≤ B := by omega
  have hfac_ge : B ≤ B.factorial := Nat.self_le_factorial B
  have hfac_ge2 : 2 ≤ B.factorial := by omega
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
  ∀ K : ℕ, ∃ k : ℕ, max K 2 ≤ k ∧ ∃ C : ℕ, 2 ≤ C ∧
    ∀ B₀ : ℕ, ∃ B ≥ max B₀ (k + 1), ∀ T₀ : ℕ, ∃ T ≥ T₀, ∃ S : Finset ℕ,
      S ⊆ range T ∧ T < C * S.card ∧
      ∀ u ∈ S,
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k, p ∣ n - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ C : ℕ, 2 ≤ C →
    ∃ B₀ : ℕ, ∀ B ≥ max B₀ (k + 1), ∃ T₀ : ℕ, ∀ T ≥ T₀,
      C * ((range T).filter (fun u =>
        let n := B.factorial ^ (k + 1) * (u + 1) - 1
        ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n - i)).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hkge, C, hC2, hB⟩ := h1 K
  have hKk : K ≤ k := le_trans (le_max_left K 2) hkge
  have hk2 : 2 ≤ k := le_trans (le_max_right K 2) hkge
  obtain ⟨B₀, hB₀⟩ := h2 k hk2 C hC2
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
  have hkn : k < n := k_lt_param_n hk2 hBk
  have hApos : 1 ≤ A * (u + 1) := by
    have : 1 ≤ B.factorial := Nat.factorial_pos B
    have : 1 ≤ A := Nat.one_le_pow (k + 1) B.factorial (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  have hn1 : n + 1 = A * (u + 1) := by omega
  refine ⟨k, hKk, n, hkn, ?_, ?_⟩
  · intro p hp hpk
    have hpB : p ≤ B := by omega
    have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
    have hppow : p ^ (k + 1) ∣ A := pow_dvd_pow_of_dvd hpfac (k + 1)
    rw [hn1]
    exact dvd_mul_of_dvd_left hppow (u + 1)
  · intro p hp hpk i hik
    by_cases hpB : p ≤ B
    · have hpfac : p ∣ B.factorial := Nat.dvd_factorial hp.pos hpB
      have hpA : p ∣ A := dvd_pow hpfac (by omega)
      have hpn1 : p ∣ n + 1 := by
        rw [hn1]
        exact dvd_mul_of_dvd_left hpA (u + 1)
      have hndvd : ¬ p ∣ n - i := not_dvd_sub_of_dvd_succ (by omega) hpn1 (by omega)
      rw [padicValNat.eq_zero_of_not_dvd hndvd]
      exact Nat.zero_le _
    · have hBp : B < p := by omega
      by_cases hpdvd : p ∣ n - i
      · have hnsq : ¬ p ^ 2 ∣ n - i := by
          intro hsq
          apply huBad
          simp only [Bad, mem_filter]
          exact ⟨hST huS, i, hik, p, hp, hBp, hsq⟩
        have hval1 : padicValNat p (n - i) ≤ 1 :=
          padicValNat_le_one_of_not_sq_dvd hp (by omega) hnsq
        obtain ⟨j, hj1, hjc⟩ := hcarry u huS p hp hBp i hik hpdvd
        exact le_trans hval1 (one_le_carry_sum hp hj1 hjc)
      · rw [padicValNat.eq_zero_of_not_dvd hpdvd]
        exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1_H2_R1
