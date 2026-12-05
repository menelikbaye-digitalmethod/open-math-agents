import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-! # Odd-supplier classification and quadratic-reciprocity pruning for `H1.R1.H1`

Classifies the second odd supplier `s ∈ n.primeFactors.erase 2` (`s ≠ r`, `r ∣ 1 + s ^ n.factorization s`)
of a repeated binary-seed prime `r ∈ S` with `orderOf (-2 : ZMod r) = m = p ^ (j + 1)` (`p % 3 = 1`):
1. Proves `7 ≤ p`, `a % 3 ≠ 0`, `r ≠ 3`, `s ≠ 3`, and classifies `r % 24 ∈ {1, 11, 17, 19}` with
   `24 * m ∣ r - 1` (`r % 24 = 1`), `8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r ∧ Even e` (`r % 24 = 17`),
   `6 * m ∣ r - 1` (`r % 24 = 19`), and `2 * m ∣ r - 1 ∧ 10 * m + 1 ≤ r ∧ Even e` (`r % 24 = 11`).
2. Splits across the three supplier regimes:
   * `H1`: `s ∉ S` is a simple odd prime (`n.factorization s = 1`, `s % 3 = 1`, `2 * r ∣ s + 1`).
   * `H2`: `s ∈ S.erase r` has `Even (n.factorization s)` (absorbing all `s % 3 = 2` repeated suppliers),
     where `-1` being a square mod `r` eliminates `r % 8 = 3` (`r % 24 ∈ {11, 19}`) and forces
     `(r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨ (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r)`.
   * `H3`: `s ∈ S.erase r` has `s % 3 = 1`, `Odd (n.factorization s)`, `3 ≤ n.factorization s`,
     and `(r % 4 = 3 → ¬ s ∣ r + 1)` by quadratic reciprocity.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd fact_pos pmod_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
  (odd_seed_residues)

lemma seven_le_and_coprime_of_mod3_one {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (mExp : ℕ) :
    7 ≤ p ∧ (p ^ mExp).Coprime 2 ∧ (p ^ mExp).Coprime 6 ∧
      (p ^ mExp).Coprime 8 ∧ (p ^ mExp).Coprime 24 := by
  have h2 := hp.two_le
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hp7 : 7 ≤ p := by omega
  have hc2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
  have hc3 : p.Coprime 3 := (Nat.coprime_primes hp Nat.prime_three).mpr (by omega)
  have hc6 : p.Coprime 6 := by simpa using hc2.mul_right hc3
  have hc8 : p.Coprime 8 := by simpa using hc2.pow_right 3
  have hc24 : p.Coprime 24 := by simpa using hc8.mul_right hc3
  exact ⟨hp7, hc2.pow_left mExp, hc6.pow_left mExp, hc8.pow_left mExp, hc24.pow_left mExp⟩

lemma r_mod24_classify {r a p j e : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (ha : Odd a) (hd : r ∣ 2 ^ a + 1) (hp : p.Prime) (hp3 : p % 3 = 1)
    (mr : p ^ (j + 1) ∣ r - 1) (heven_of_two : r % 3 = 2 → e % 2 = 0) :
    let m := p ^ (j + 1)
    (r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨
    (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r) ∨
    (r % 24 = 19 ∧ 6 * m ∣ r - 1) ∨
    (r % 24 = 11 ∧ Even e ∧ 2 * m ∣ r - 1 ∧ 10 * m + 1 ≤ r) := by
  intro m
  obtain ⟨hp7, hcm2, hcm6, hcm8, hcm24⟩ := seven_le_and_coprime_of_mod3_one hp hp3 (j + 1)
  have hm3 : m % 3 = 1 := pmod_one hp3
  have hr_gt1 := hr.one_lt
  have hrmod0 : r % 3 ≠ 0 := fun h0 =>
    hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  rcases odd_seed_residues hr ha hd with h81 | h83
  · by_cases hr31 : r % 3 = 1
    · left
      have hq3 : ((r - 1) / 8) % 3 = 0 := by omega
      have hr24 : r = 24 * (((r - 1) / 8) / 3) + 1 := by omega
      have h24d : 24 ∣ r - 1 := ⟨((r - 1) / 8) / 3, by omega⟩
      exact ⟨by omega, hcm24.symm.mul_dvd_of_dvd_of_dvd h24d mr⟩
    · right; left
      have hr32 : r % 3 = 2 := by omega
      have hev : Even e := Nat.even_iff.mpr (heven_of_two hr32)
      have hq3 : ((r - 1) / 8) % 3 = 2 := by omega
      have hr24 : r = 24 * (((r - 1) / 8) / 3) + 17 := by omega
      have h8d : 8 ∣ r - 1 := ⟨(r - 1) / 8, by omega⟩
      have h8m : 8 * m ∣ r - 1 := hcm8.symm.mul_dvd_of_dvd_of_dvd h8d mr
      obtain ⟨k, hk⟩ := h8m
      have hkpos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hkne1 : k ≠ 1 := by
        rintro rfl
        rw [mul_one] at hk
        have hmod := congrArg (fun x : ℕ => x % 3) hk
        rw [Nat.mul_mod, hm3] at hmod
        omega
      have hk2 : 2 ≤ k := by omega
      have h16 : 16 * m ≤ r - 1 := by
        calc 16 * m = 8 * m * 2 := by ring
          _ ≤ 8 * m * k := Nat.mul_le_mul_left (8 * m) hk2
          _ = r - 1 := hk.symm
      exact ⟨by omega, hev, ⟨k, hk⟩, by omega⟩
  · by_cases hr31 : r % 3 = 1
    · right; right; left
      have hq3 : ((r - 3) / 8) % 3 = 2 := by omega
      have hr24 : r = 24 * (((r - 3) / 8) / 3) + 19 := by omega
      have h6d : 6 ∣ r - 1 := ⟨4 * (((r - 3) / 8) / 3) + 3, by omega⟩
      exact ⟨by omega, hcm6.symm.mul_dvd_of_dvd_of_dvd h6d mr⟩
    · right; right; right
      have hr32 : r % 3 = 2 := by omega
      have hev : Even e := Nat.even_iff.mpr (heven_of_two hr32)
      have hq3 : ((r - 3) / 8) % 3 = 1 := by omega
      have hr24 : r = 24 * (((r - 3) / 8) / 3) + 11 := by omega
      have h2d : 2 ∣ r - 1 := ⟨(r - 1) / 2, by omega⟩
      have h2m : 2 * m ∣ r - 1 := hcm2.symm.mul_dvd_of_dvd_of_dvd h2d mr
      obtain ⟨k, hk⟩ := h2m
      have hk_odd : k % 2 = 1 := by
        by_contra hevk
        have hk2d : 2 ∣ k := ⟨k / 2, by omega⟩
        obtain ⟨t, rfl⟩ := hk2d
        have h4 : 4 ∣ r - 1 := ⟨m * t, by rw [hk]; ring⟩
        obtain ⟨u, hu⟩ := h4
        omega
      have hk_mod3 : k % 3 = 2 := by
        have hmod := congrArg (fun x : ℕ => x % 3) hk
        rw [Nat.mul_mod, Nat.mul_mod 2, hm3] at hmod
        have h21 : 2 % 3 * 1 % 3 = 2 := by decide
        rw [h21] at hmod
        have hrm1 : (r - 1) % 3 = 1 := by omega
        rw [hrm1] at hmod
        omega
      have hk5 : 5 ≤ k := by omega
      have h10 : 10 * m ≤ r - 1 := by
        calc 10 * m = 2 * m * 5 := by ring
          _ ≤ 2 * m * k := Nat.mul_le_mul_left (2 * m) hk5
          _ = r - 1 := hk.symm
      exact ⟨by omega, hev, ⟨k, hk⟩, by omega⟩

theorem not_mod_four_eq_three_of_even_pow {r s e : ℕ} (hr : r.Prime)
    (he : Even e) (hd : r ∣ 1 + s ^ e) : r % 4 ≠ 3 := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨k, hk⟩ := he
  intro h4
  have eq := (ZMod.natCast_eq_zero_iff _ r).2 hd
  push_cast at eq
  have hsq : IsSquare (-1 : ZMod r) := by
    refine ⟨(s : ZMod r) ^ k, ?_⟩
    have heq : (s : ZMod r) ^ e = (s : ZMod r) ^ k * (s : ZMod r) ^ k := by
      rw [hk, pow_add]
    linear_combination -eq + heq
  exact ZMod.exists_sq_eq_neg_one_iff.mp hsq h4

theorem no_core_source {r s e : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hs2 : s ≠ 2) (hrs : r ≠ s) (four : r % 4 = 3) (hit : s ∣ r + 1) : ¬ r ∣ 1 + s ^ e := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact s.Prime := ⟨hs⟩
  have negp : (r : ZMod s) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).2 hit
    push_cast at eq
    linear_combination eq
  have sq : IsSquare (s : ZMod r) := by
    by_cases sone : s % 4 = 1
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := s) (q := r) sone (by omega)).mp
      rw [negp]
      exact ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
    · have := hs.odd_of_ne_two hs2
      have sthree : s % 4 = 3 := by obtain ⟨k, hk⟩ := this; omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three four sthree hrs).mpr
      rw [negp]
      exact fun h => ZMod.exists_sq_eq_neg_one_iff.mp h sthree
  intro hd
  have eq := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at eq
  have neg : (s : ZMod r) ^ e = -1 := by linear_combination eq
  exact ZMod.exists_sq_eq_neg_one_iff.mp (neg ▸ sq.pow e) four

lemma supplier_classify {n r s : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : padicValNat 2 n % 2 = 1)
    (hr : r.Prime) (hr2 : r ≠ 2)
    (hs : s ∈ n.primeFactors.erase 2) (hsne : s ≠ r) (hsd : r ∣ 1 + s ^ n.factorization s) :
    s ≠ 3 ∧
    ((s ∉ S ∧ n.factorization s = 1 ∧ s % 3 = 1 ∧ 2 * r ∣ s + 1) ∨
     (s ∈ S.erase r ∧ Even (n.factorization s) ∧ r % 4 ≠ 3) ∨
     (s ∈ S.erase r ∧ s % 3 = 1 ∧ Odd (n.factorization s) ∧ 3 ≤ n.factorization s ∧
       (r % 4 = 3 → ¬ s ∣ r + 1))) := by
  obtain ⟨hs2, hspf⟩ := Finset.mem_erase.mp hs
  have hsp := Nat.prime_of_mem_primeFactors hspf
  have hs3 : s ≠ 3 := by
    rintro rfl
    rw [h3, pow_one] at hsd
    have hd2 : r ∣ 2 ^ 2 := by simpa using hsd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd2))
  refine ⟨hs3, ?_⟩
  have hb := branch_odd hn hS h3 ha
  by_cases hsS : s ∈ S
  · have hs_er : s ∈ S.erase r := Finset.mem_erase.mpr ⟨hsne, hsS⟩
    have hse2 : 2 ≤ n.factorization s :=
      (hsp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS s).mp hsS).2.2
    rcases Nat.even_or_odd (n.factorization s) with hevs | hodds
    · exact Or.inr (Or.inl ⟨hs_er, hevs, not_mod_four_eq_three_of_even_pow hr hevs hsd⟩)
    · right; right
      have hse3 : 3 ≤ n.factorization s := by obtain ⟨k, hk⟩ := hodds; omega
      have hsmod0 : s % 3 ≠ 0 := fun h0 =>
        hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hsp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      have hsmod2 : s % 3 ≠ 2 := fun h2 => by
        have he0 := hb.2.2.1 s hsS h2
        obtain ⟨k, hk⟩ := hodds
        omega
      have hsmod1 : s % 3 = 1 := by omega
      exact ⟨hs_er, hsmod1, hodds, hse3,
        fun h4 hit => no_core_source hr hsp hs2 hsne.symm h4 hit hsd⟩
  · left
    have hs1 : n.factorization s = 1 := by
      have hpos := fact_pos hspf
      by_contra hne1
      exact hsS ((hS s).mpr ⟨hsp, hs2, (hsp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
    have hsmod0 : s % 3 ≠ 0 := fun h0 =>
      hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hsp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hsmod2 : s % 3 ≠ 2 := hb.2.1 s hspf hs2 hs1
    have hsmod1 : s % 3 = 1 := by omega
    have hrs1 : r ∣ s + 1 := by rw [hs1, pow_one, add_comm] at hsd; exact hsd
    have h2s : 2 ∣ s + 1 := by obtain ⟨k, hk⟩ := hsp.odd_of_ne_two hs2; exact ⟨k + 1, by omega⟩
    have h2r : 2 * r ∣ s + 1 :=
      ((Nat.coprime_primes Nat.prime_two hr).mpr hr2.symm).mul_dvd_of_dvd_of_dvd h2s hrs1
    exact ⟨hsS, hs1, hsmod1, h2r⟩

lemma even_supplier_prunes_r {r m e : ℕ} (hr4 : r % 4 ≠ 3)
    (hcls : (r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨
      (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r) ∨
      (r % 24 = 19 ∧ 6 * m ∣ r - 1) ∨
      (r % 24 = 11 ∧ Even e ∧ 2 * m ∣ r - 1 ∧ 10 * m + 1 ≤ r)) :
    (r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨
    (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r) := by
  rcases hcls with h1 | h17 | ⟨h19, _⟩ | ⟨h11, _⟩
  · exact Or.inl h1
  · exact Or.inr h17
  · exfalso; omega
  · exfalso; omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → 7 ≤ p → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    let a := padicValNat 2 n
    let m := p ^ (j + 1)
    let e := n.factorization r
    let c := (2 ^ (r - 1) - 1).factorization r
    let T := ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization r
    m ∣ a → m ∣ r - 1 → r ∣ 2 ^ m + 1 → e = c + a.factorization r + T →
    (∀ k : ℕ, r ^ e ∣ 2 ^ (a * r ^ k) + 1 ↔ T ≤ k) →
    orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r + T) →
    r ∈ S → 0 < T → ¬ r ^ e ∣ 2 ^ a + 1 →
    ((r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨
     (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r) ∨
     (r % 24 = 19 ∧ 6 * m ∣ r - 1) ∨
     (r % 24 = 11 ∧ Even e ∧ 2 * m ∣ r - 1 ∧ 10 * m + 1 ≤ r)) →
    (∃ s ∈ n.primeFactors.erase 2, s ∉ S ∧ s ≠ 3 ∧ n.factorization s = 1 ∧
      s % 3 = 1 ∧ 2 * r ∣ s + 1) →
    m ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → 7 ≤ p → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    let a := padicValNat 2 n
    let m := p ^ (j + 1)
    let e := n.factorization r
    let c := (2 ^ (r - 1) - 1).factorization r
    let T := ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization r
    m ∣ a → m ∣ r - 1 → r ∣ 2 ^ m + 1 → e = c + a.factorization r + T →
    (∀ k : ℕ, r ^ e ∣ 2 ^ (a * r ^ k) + 1 ↔ T ≤ k) →
    orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r + T) →
    r ∈ S → 0 < T → ¬ r ^ e ∣ 2 ^ a + 1 →
    ((r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨
     (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r)) →
    (∃ s ∈ S.erase r, s ≠ 3 ∧ Even (n.factorization s) ∧ r ∣ 1 + s ^ n.factorization s) →
    m ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    ∀ r ∈ (2 ^ padicValNat 2 n + 1).primeFactors,
    ∀ p j : ℕ, p.Prime → p % 3 = 1 → 7 ≤ p → orderOf (-2 : ZMod r) = p ^ (j + 1) →
    let a := padicValNat 2 n
    let m := p ^ (j + 1)
    let e := n.factorization r
    let c := (2 ^ (r - 1) - 1).factorization r
    let T := ∑ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q).factorization r
    m ∣ a → m ∣ r - 1 → r ∣ 2 ^ m + 1 → e = c + a.factorization r + T →
    (∀ k : ℕ, r ^ e ∣ 2 ^ (a * r ^ k) + 1 ↔ T ≤ k) →
    orderOf (-2 : ZMod (r ^ e)) = m * r ^ (a.factorization r + T) →
    r ∈ S → 0 < T → ¬ r ^ e ∣ 2 ^ a + 1 →
    ((r % 24 = 1 ∧ 24 * m ∣ r - 1) ∨
     (r % 24 = 17 ∧ Even e ∧ 8 * m ∣ r - 1 ∧ 16 * m + 1 ≤ r) ∨
     (r % 24 = 19 ∧ 6 * m ∣ r - 1) ∨
     (r % 24 = 11 ∧ Even e ∧ 2 * m ∣ r - 1 ∧ 10 * m + 1 ≤ r)) →
    (∃ s ∈ S.erase r, s ≠ 3 ∧ s % 3 = 1 ∧ Odd (n.factorization s) ∧
      3 ≤ n.factorization s ∧ (r % 4 = 3 → ¬ s ∣ r + 1) ∧ r ∣ 1 + s ^ n.factorization s) →
    m ≤ A

lemma r_ne_three_of_mem_S {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (hrS : r ∈ S) : r ≠ 3 := by
  rintro rfl
  have h2 := (Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS 3).mp hrS).2.2
  omega

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hsize hbad h3 ha r hroot p j hp hp3 ho
    a m e c T ma mr md ledger threshold period hpack
  obtain ⟨hrS, hTpos, ⟨s, hs, hsne, hsd⟩, hmiss⟩ := hpack
  have hb := branch_odd hn hS h3 ha
  have hp7 := (seven_le_and_coprime_of_mod3_one hp hp3 1).1
  have hr := Nat.prime_of_mem_primeFactors hroot
  have hd := Nat.dvd_of_mem_primeFactors hroot
  have hr2 := ((hS r).mp hrS).2.1
  have hr3 := r_ne_three_of_mem_S hn hS h3 hrS
  have hcls := r_mod24_classify hr hr3 (Nat.odd_iff.mpr ha) hd hp hp3 mr (hb.2.2.1 r hrS)
  obtain ⟨hs3, hsup⟩ := supplier_classify hn hS h3 ha hr hr2 hs hsne hsd
  rcases hsup with ⟨hsnotS, hs1, hsm1, h2r⟩ | ⟨hser, hevs, hr4⟩ | ⟨hser, hsm1, hodds, hse3, hnohit⟩
  · exact (hA1 n hn S hS hsize hbad h3 ha hb.1 r hroot p j hp hp3 hp7 ho
      ma mr md ledger threshold period hrS hTpos hmiss hcls
      ⟨s, hs, hsnotS, hs3, hs1, hsm1, h2r⟩).trans (le_max_left _ _)
  · exact (hA2 n hn S hS hsize hbad h3 ha hb.1 r hroot p j hp hp3 hp7 ho
      ma mr md ledger threshold period hrS hTpos hmiss
      (even_supplier_prunes_r hr4 hcls) ⟨s, hser, hs3, hevs, hsd⟩).trans
      ((le_max_left A2 A3).trans (le_max_right _ _))
  · exact (hA3 n hn S hS hsize hbad h3 ha hb.1 r hroot p j hp hp3 hp7 ho
      ma mr md ledger threshold period hrS hTpos hmiss hcls
      ⟨s, hser, hs3, hsm1, hodds, hse3, hnohit, hsd⟩).trans
      ((le_max_right A2 A3).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
