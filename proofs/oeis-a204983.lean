import OMAStatements.S_oeis_a204983

open OMA.S_oeis_a204983

-- Original minimal-pair argument by @ceejcake. A difference of two powers
-- splits into a power of two and an odd factor governed by the binary period.
private lemma powDiff (j d : ℕ) : 2 ^ (j + d) - 2 ^ j = 2 ^ j * (2 ^ d - 1) := by
  rw [pow_add, Nat.mul_sub_left_distrib, mul_one]

theorem OMA.solution : type_of% @OMA.S_oeis_a204983.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  set v := padicValNat 2 n
  set m := oddPart n
  set d := a007733 n
  have hm : m = ordCompl[2] n := by simp [m, oddPart, ← Nat.factorization_def n Nat.prime_two]
  have hsplit : n = 2 ^ v * m := by
    simpa only [v, hm, Nat.factorization_def n Nat.prime_two] using
      (Nat.ordProj_mul_ordCompl_eq_self n 2).symm
  have hcop : Nat.Coprime 2 m := by
    simpa only [hm] using Nat.coprime_ordCompl Nat.prime_two hn0
  have hp : 0 < Nat.totient m := Nat.totient_pos.mpr (by simpa only [hm] using Nat.ordCompl_pos 2 hn0)
  have period : {t : ℕ | 0 < t ∧ m ∣ 2 ^ t - 1}.Nonempty :=
    ⟨Nat.totient m, hp,
      (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp (Nat.ModEq.pow_totient hcop).symm⟩
  have hd : 0 < d ∧ m ∣ 2 ^ d - 1 := Nat.sInf_mem period
  have hmemb : 2 ^ v * (2 ^ d - 1) ∈
      {x : ℕ | ∃ j k : ℕ, j < k ∧ x = 2 ^ k - 2 ^ j ∧ n ∣ x} :=
    ⟨v, v + d, by omega, (powDiff v d).symm, hsplit.symm ▸ mul_dvd_mul_left (2 ^ v) hd.2⟩
  refine le_antisymm (Nat.sInf_le hmemb) (le_csInf ⟨_, hmemb⟩ ?_)
  rintro x ⟨j, k, hjk, rfl, hdiv⟩
  have hdiff : 2 ^ k - 2 ^ j = 2 ^ j * (2 ^ (k - j) - 1) := by
    conv_lhs => rw [show k = j + (k - j) by omega]
    exact powDiff j (k - j)
  rw [hdiff, hsplit] at hdiv
  rw [hdiff]
  have hcop' : Nat.Coprime 2 (2 ^ (k - j) - 1) := Nat.coprime_two_left.mpr (by
    have h₂ : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
    have h₁ : 1 ≤ 2 ^ (k - j) := Nat.one_le_two_pow
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    omega)
  have hv : v ≤ j := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((hcop'.pow_left v).dvd_of_dvd_mul_right ((dvd_mul_right _ _).trans hdiv))
  have hperiod : d ≤ k - j := Nat.sInf_le ⟨by omega,
    (hcop.symm.pow_right j).dvd_of_dvd_mul_left ((dvd_mul_left _ _).trans hdiv)⟩
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hperiod) 1)
