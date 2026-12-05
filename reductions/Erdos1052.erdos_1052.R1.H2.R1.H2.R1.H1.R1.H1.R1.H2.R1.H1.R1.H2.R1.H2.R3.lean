import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @cole-dexter
-- The 19423 component of the unitary divisor product needs an odd-exponent supplier.
-- A simple supplier lies in a progression starting at 155383. A repeated supplier
-- is distinct from the Fermat witness because the two residues modulo three differ.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R3

private theorem supplier_odd {p e : ℕ} (hd : 19423 ∣ p ^ e + 1) : Odd e := by
  by_contra h
  obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
  rw [show e = j * 2 by omega, pow_mul] at hd
  obtain ⟨j, hj⟩ := Nat.pow_pow_add_primeFactors_one_lt
    (by norm_num : Nat.Prime 19423) (by decide : (19423 : ℕ) ≠ 2)
    (show 19423 ∣ (p ^ j) ^ (2 ^ 1) + 1 by simpa using hd)
  omega

private theorem large_progression {p : ℕ} (h : 19423 ∣ p + 1) (h3 : p % 3 = 1)
    (hodd : Odd p) (hlarge : 41348 ≤ p) :
    155383 ≤ p ∧ ∃ j : ℕ, p + 1 = (6 * j + 2) * 19423 := by
  obtain ⟨k,hk⟩ := h
  rw [Nat.odd_iff] at hodd
  constructor
  · omega
  · exact ⟨k / 6, by omega⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 155383 ≤ p ∧
      ∃ j : ℕ, p + 1 = (6 * j + 2) * 19423) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∃ t u z k : ℕ, 6 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ Even (n.factorization z) ∧ z % 3 = 2 ∧
      z ∣ Nat.fermatNumber t ∧ z = k * 2 ^ (t + 2) + 1) →
    (∃ p ∈ S, p % 3 = 1 ∧ Odd (n.factorization p) ∧ 19423 ∣ p ^ n.factorization p + 1 ∧
      ∃ z ∈ S, z ≠ p ∧ z % 3 = 2 ∧ Even (n.factorization z)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hw
  have hm2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hprod : 19423 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right h194 2
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 19423).prime _).mp hprod
  rw [add_comm] at hd
  have ho := supplier_odd hd
  obtain ⟨hpp,hpn,_⟩ := Nat.mem_primeFactors.mp hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def _ Nat.prime_two, Nat.odd_iff] at ho
    clear * - ho h4
    omega
  by_cases hpS : p ∈ S
  · have hev := (hsup S (Finset.Subset.refl S) (fun q hq => ⟨((hS q).mp hq).1,ha q hq⟩) hb).2
    have hnot2 : p % 3 ≠ 2 := fun he => (Nat.not_odd_iff_even.mpr (hev p hpS he)) ho
    have hnot0 : p % 3 ≠ 0 := by
      intro hh
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpp).mp (Nat.dvd_of_mod_eq_zero hh)
      have hl := hge p hpS
      clear * - he hl
      omega
    have hres : p % 3 = 1 := by clear * - hnot0 hnot2; omega
    apply le_trans (hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hw ?_) (le_max_right _ _)
    obtain ⟨t,u,z,k,_,_,_,hz,hze,hz3,_,_⟩ := hw
    exact ⟨p,hpS,hres,ho,hd,z,hz,fun he => hnot2 (he ▸ hz3),hz3,hze⟩
  · have hsq : ¬ p ^ 2 ∣ n := fun hh => hpS ((hS p).mpr ⟨hpp,hp2,hh⟩)
    have hepos := hpp.factorization_pos_of_dvd hn.2.ne' hpn
    have he2 : ¬ 2 ≤ n.factorization p := fun hh => hsq ((hpp.pow_dvd_iff_le_factorization hn.2.ne').mpr hh)
    have he : n.factorization p = 1 := by clear * - hepos he2; omega
    rw [he,pow_one] at hd
    have hl : 41348 ≤ p := by
      by_contra! h
      have hh := hexc p hpp hpn hsq h
      clear * - hh hd
      omega
    obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hS hm2
    obtain ⟨_,_,unique,_,_,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
    have n3 : 3 ∉ S := fun hs => (by decide : ¬ 25000 ≤ 3) (hge 3 hs)
    have n5 : 5 ∉ S := fun hs => (by decide : ¬ 25000 ≤ 5) (hge 5 hs)
    have p5 := (hmem 5).mpr ⟨by norm_num, by decide, h5, n5⟩
    have pp := (hmem p).mpr ⟨hpp,hp2,hpn,hpS⟩
    have hn2 : p % 3 ≠ 2 := by
      intro hh
      have eq := unique 3 (by norm_num) (by decide) n3 p pp 5 p5 (by clear * - hh; omega) (by decide)
      clear * - eq hl
      omega
    have hn0 : p % 3 ≠ 0 := by
      intro hh
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpp).mp (Nat.dvd_of_mod_eq_zero hh)
      clear * - eq hl
      omega
    have hpmod : p % 3 = 1 := by clear * - hn0 hn2; omega
    obtain ⟨hbig,hform⟩ := large_progression hd hpmod (Nat.odd_iff.mpr (hpp.eq_two_or_odd.resolve_left hp2)) hl
    exact le_trans (hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hge h8191 h79 h163 h194 hexc hw ⟨p,hpp,hpn,he,hbig,hform⟩) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R3
