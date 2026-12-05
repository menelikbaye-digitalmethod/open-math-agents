import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2

/-!
Primes with 5-smooth successors in the single repeated prime case.

A prime divisor of the unitary sum comes from the factor for 2, the factor for 5, or a larger simple prime. The first two possibilities force explicit exponential forms for primes having a 5-smooth successor.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R2.H1
-- Credit: @denversasha

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1

private theorem smooth_factorization {s : ℕ} (hs : s ≠ 0)
    (smooth : ∀ q, Nat.Prime q → q ∣ s → q ≤ 5) :
    s = 2^s.factorization 2 * 3^s.factorization 3 * 5^s.factorization 5 := by
  have sub : s.primeFactors ⊆ ({2,3,5} : Finset ℕ) := by
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hle := smooth q hprime (Nat.dvd_of_mem_primeFactors hq)
    interval_cases q <;> first | decide | norm_num at hprime
  calc
    s = ∏ q ∈ s.primeFactors, q^s.factorization q := Nat.prod_primeFactors_pow_factorization hs
    _ = ∏ q ∈ ({2,3,5} : Finset ℕ), q^s.factorization q := by
      apply Finset.prod_subset sub
      intro q _ hq
      have hz : s.factorization q = 0 := Finsupp.notMem_support_iff.mp hq
      rw [hz, pow_zero]
    _ = _ := by simp [mul_assoc]

private theorem not_dvd_one_add_pow_of_nonsquare {p x j : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) (hx : IsSquare ((x : ZMod p)^j)) : ¬ p ∣ 1+x^j := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  have he : (x : ZMod p)^j = -1 := by linear_combination hz
  rw [he] at hx
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hx) hmod

private theorem binary_mod_eight {p a : ℕ} (hp : p.Prime)
    (hd : p ∣ 1+2^a) : p%8 ≠ 7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro hm
  have hs := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).mpr (Or.inr hm)
  exact not_dvd_one_add_pow_of_nonsquare (x := 2) hp (by omega) (IsSquare.pow a hs) hd

private theorem small_coefficient {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hd : p%8 ≠ 7) (hv : (p+1).factorization 3 ≤ 1) :
    2^(p+1).factorization 2 * 3^(p+1).factorization 3 ∈ ({2,4,6,12} : Finset ℕ) := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have lo : 1 ≤ (p+1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
  have hi : (p+1).factorization 2 < 3 := by
    by_contra! h
    have h8 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr h
    norm_num at h8
    omega
  generalize hu : (p+1).factorization 2 = u at *
  generalize hh : (p+1).factorization 3 = v at *
  interval_cases u <;> interval_cases v <;> decide

/-- Exponents of 5 in the four forms that can divide the binary component. -/
def H1 : Prop := ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ p ∈ n.primeFactors, 5 < p →
  p ∣ 1+2^n.factorization 2 → ∀ d ∈ ({2,4,6,12} : Finset ℕ), ∀ w : ℕ,
  p+1 = d*5^w → w ≤ W

/-- The single exponential form left among divisors of the component for 5. -/
def H2 : Prop := ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ w : ℕ,
  (2*5^w-1).Prime → 2*5^w-1 ∣ 1+5^n.factorization 5 → w ≤ W

/-- Bound the smaller endpoint of a link between two simple support primes
when its successor is a product of powers of 2 and 5, and at most one 3. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8 = 4 → 313 ∣ n → 157 ∣ n → 79 ∣ n → padicValNat 2 n % 52 ≠ 26 → ∀ p ∈ n.primeFactors,
  ∀ q ∈ n.primeFactors, 5 < p → 2*p ≤ q+1 → p ∣ q+1 →
  ∀ u v w : ℕ, v ≤ 1 → p+1 = 2^u * 3^v * 5^w → p ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨U,hU⟩ ⟨V,hV⟩ ⟨B,hB⟩
  refine ⟨max (12*5^(max U V)) B, ?_⟩
  intro n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  specialize hU n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  specialize hV n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  specialize hB n hn sole high evenFive small oddTwo mod14 bits residues mod8 d313 d157 d79 mod52
  intro p hpn hp5 smooth
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hn0 := hn.2.ne'
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have simple := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2.single_five_simple hn0 sole hpn (by omega) (by omega)
  have shift : p+1 ∣ 2*n := by
    rw [← bal]
    simpa [simple, Nat.add_comm] using
      Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) hpn
  have hv : (p+1).factorization 3 ≤ 1 := by
    by_contra! bad
    have hd : 3^2 ∣ p+1 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr bad
    have hnine : 3^2 ∣ n := (show Nat.Coprime (3^2) 2 by decide).dvd_of_dvd_mul_left (hd.trans shift)
    have := (sole 3).mp ⟨Nat.prime_three, by decide, hnine⟩
    omega
  have eqn := smooth_factorization (by omega : p+1 ≠ 0) smooth
  let d := 2^(p+1).factorization 2 * 3^(p+1).factorization 3
  let w := (p+1).factorization 5
  change p+1 = d * 5^w at eqn
  have smallBound (hd : d ≤ 12) (hw : w ≤ max U V) : p ≤ max (12*5^(max U V)) B := by
    have := Nat.mul_le_mul hd (Nat.pow_le_pow_right (by decide : 0 < 5) hw)
    exact le_trans (by omega : p ≤ 12*5^(max U V)) (le_max_left _ _)
  have source : p ∣ ∏ q ∈ n.primeFactors, (1+q^n.factorization q) := by
    rw [bal]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hpn) 2
  obtain ⟨q,hqn,hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp source
  by_cases h2 : q=2
  · subst q
    have hdset := small_coefficient hp hp5 (binary_mod_eight hp hd) hv
    change d ∈ ({2,4,6,12} : Finset ℕ) at hdset
    have hw := hU p hpn hp5 hd d hdset w eqn
    apply smallBound _ (hw.trans (le_max_left _ _))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdset
    omega
  by_cases h5 : q=5
  · subst q
    have hfour : p%4 ≠ 3 := fun hh =>
      not_dvd_one_add_pow_of_nonsquare (x := 5) hp hh (evenFive.isSquare_pow _) hd
    have hthree := residues p hp (by omega) hd
    have hdset := small_coefficient hp hp5 (by omega) hv
    change d ∈ ({2,4,6,12} : Finset ℕ) at hdset
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdset
    have deq : d=2 := by
      rcases hdset with h | h | h | h <;> rw [h] at eqn <;> omega
    rw [deq] at eqn
    have peq : 2*5^w-1 = p := by omega
    have hw := hV w (peq.symm ▸ hp) (peq.symm ▸ hd)
    exact smallBound (by omega) (hw.trans (le_max_right _ _))
  have hq := Nat.prime_of_mem_primeFactors hqn
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2.single_five_simple hn0 sole hqn h2 h5, pow_one, Nat.add_comm] at hd
  have hqodd := hq.eq_two_or_odd.resolve_left h2
  have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr (show 2 ≠ p by omega)
  have hmul : 2*p ∣ q+1 := hcop.mul_dvd_of_dvd_of_dvd (by omega) hd
  exact (hB p hpn q hqn hp5 (Nat.le_of_dvd (by omega) hmul) hd _ _ _ hv eqn).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
