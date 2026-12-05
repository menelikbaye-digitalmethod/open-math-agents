import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R1

-- One simple prime supplies both 19 and 31.
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∧ 19 ∈ n.primeFactors ∧ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 5000 ≤ q) →
    (∃ p ∈ n.primeFactors, 19 ∣ p + 1 ∧ 31 ∣ p + 1 ∧ 11779 ≤ p) →
    padicValNat 2 n ≤ A

-- Distinct simple primes supply 19 and 31.
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∧ 19 ∈ n.primeFactors ∧ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    n.factorization 5 % 136 ≠ 68 → n.factorization 5 % 172 ≠ 86 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 → 5000 ≤ q) →
    (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ 19 ∣ p + 1 ∧ 31 ∣ q + 1 ∧
      ¬ 19 ∣ q + 1 ∧ ¬ 31 ∣ p + 1 ∧ (p = 37 ∨ 151 ≤ p) ∧ (q = 61 ∨ 619 ≤ q)) →
    padicValNat 2 n ≤ A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

-- Each of 19 and 31 is 3 modulo 4. A square modulo either prime
-- cannot equal minus one, so neither even exponent can supply it.
theorem no_square_source {r e : ℕ} (hr : r = 19 ∨ r = 31) (b : ℕ) (he : Even e) :
    ¬ r ∣ b ^ e + 1 := by
  obtain ⟨k, rfl⟩ := he
  rw [pow_add]
  have hrpos : 0 < r := by rcases hr with rfl | rfl <;> decide
  have trial : ∀ i : Fin r, ¬ r ∣ (i : ℕ) * (i : ℕ) + 1 := by
    rcases hr with rfl | rfl <;> decide
  let x := b ^ k
  have congr := Nat.mod_modEq x r
  exact fun h => trial ⟨x % r, Nat.mod_lt _ hrpos⟩
    ((((congr.mul congr).add_right 1).dvd_iff (dvd_refl r)).mpr h)

theorem simple_supplier {a e r : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hr : r = 19 ∨ r = 31) (hrP : r ∈ P) (ha : Even a) (he : Even e) :
    ∃! q, q ∈ P ∧ r ∣ q + 1 := by
  have hdiv : r ∣ (2 ^ a + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) := by
    rw [balance]
    exact (Finset.dvd_prod_of_mem (fun p => p) hrP).mul_left _
  have pr := (hp r hrP).1
  have hprod := (pr.dvd_mul.mp hdiv).resolve_left (fun h => by
    rcases pr.dvd_mul.mp h with h | h
    · exact no_square_source hr 2 ha h
    · exact no_square_source hr 5 he (by rwa [add_comm] at h))
  obtain ⟨q, hq, hd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp hprod
  obtain ⟨_, _, unique, _, _, _, _, _⟩ := facts hp (hK5 e) balance
  have hr5 : r ∉ ({5} : Finset ℕ) := by rcases hr with rfl | rfl <;> decide
  exact ⟨q, ⟨hq, hd⟩, fun p h => unique r pr (hp r hrP).2 hr5 p h.1 q hq h.2 hd⟩

-- The trial division is over the small quotient (p+1)/r.
theorem gap19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (hl : 3 ∣ p + 1 → 5000 ≤ p) : p = 37 ∨ 151 ≤ p := by
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have hk' : k < 8 := by omega
  have hp' : 19 * k - 1 = p := by omega
  subst p
  interval_cases k <;> norm_num at *

theorem gap31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : 3 ∣ p + 1 → 5000 ≤ p) (hs : 7 ∣ p + 1 → p = 13) :
    p = 61 ∨ 619 ≤ p := by
  by_contra! h
  obtain ⟨k, hk⟩ := hd
  have hk' : k < 20 := by omega
  have hp' : 31 * k - 1 = p := by omega
  subst p
  interval_cases k <;> norm_num at *

theorem common_gap {p : ℕ} (hp : p.Prime) (h19 : 19 ∣ p + 1) (h31 : 31 ∣ p + 1)
    (hl : 3 ∣ p + 1 → 5000 ≤ p) (hs : ¬ 9 ∣ p + 1) : 11779 ≤ p := by
  by_contra! h
  have hd : 589 ∣ p + 1 := (by decide : Nat.Coprime 19 31).mul_dvd_of_dvd_of_dvd h19 h31
  obtain ⟨k, hk⟩ := hd
  have hk' : k < 20 := by omega
  have hp' : 589 * k - 1 = p := by omega
  subst p
  interval_cases k <;> norm_num at *

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hrepeat h41 hrows hdyadic ha he h3 h7 hprimes hunique h68 h86 hlarge
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({5} : Finset ℕ))
  have memP (q : ℕ) : q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 := by
    simp [P, and_assoc, and_left_comm, and_comm]
  obtain ⟨hp, _, balance⟩ := setup hn hrepeat
  have h13 : 13 ∈ P := (memP _).mpr ⟨hprimes.1, by decide, by decide⟩
  have h19 : 19 ∈ P := (memP _).mpr ⟨hprimes.2.1, by decide, by decide⟩
  have h31 : 31 ∈ P := (memP _).mpr ⟨hprimes.2.2, by decide, by decide⟩
  obtain ⟨p, ⟨hpP, hp19⟩, only19⟩ := simple_supplier hp balance (Or.inl rfl) h19 ha he
  obtain ⟨q, ⟨hqP, hq31⟩, only31⟩ := simple_supplier hp balance (Or.inr rfl) h31 ha he
  have bound {s : ℕ} (hs : s ∈ P) : 3 ∣ s + 1 → 5000 ≤ s := by
    obtain ⟨h, h2, h5⟩ := (memP s).mp hs
    exact hlarge s h h2 h5
  obtain ⟨_, _, unique, _, _, square, _, _⟩ := facts hp (hK5 _) balance
  by_cases h : p = q
  · subst q
    have hgap := common_gap (hp p hpP).1 hp19 hq31 (bound hpP)
      (square 3 (by decide) (by decide) (by decide) p hpP)
    have result := hA n hn hrepeat h41 hrows hdyadic ha he h3 h7 hprimes hunique h68 h86 hlarge
      ⟨p, ((memP p).mp hpP).1, hp19, hq31, hgap⟩
    exact result.trans (le_max_left A B)
  · have distinct19 : ¬ 19 ∣ q + 1 := fun hd => h (only19 q ⟨hqP, hd⟩).symm
    have distinct31 : ¬ 31 ∣ p + 1 := fun hd => h (only31 p ⟨hpP, hd⟩)
    have s7 (hd : 7 ∣ q + 1) : q = 13 :=
      unique 7 (by decide) (by decide) (by decide) q hqP 13 h13 hd (by decide)
    have result := hB n hn hrepeat h41 hrows hdyadic ha he h3 h7 hprimes hunique h68 h86 hlarge
      ⟨p, ((memP p).mp hpP).1, q, ((memP q).mp hqP).1, h, hp19, hq31,
        distinct19, distinct31, gap19 (hp p hpP).1 hp19 (bound hpP),
        gap31 (hp q hqP).1 hq31 (bound hqP) s7⟩
    exact result.trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R1_H2_R1
