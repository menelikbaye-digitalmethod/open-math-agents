import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-! The balance at the Fermat prime 65537 separates into a binary contribution computed by lifting the exponent, simple odd sources in a single residue class, and repeated odd sources whose exponents are not multiples of 65536. One part must provide at least a third of the total valuation. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-- A minus-one power modulo an odd prime cannot have exponent divisible by the prime minus one. -/
private theorem prime_not_dvd_exponent {p q e : ℕ} (hp : p.Prime) (hgt : 2 < p)
    (h : p ∣ q ^ e + 1) : ¬ (p - 1) ∣ e := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hcast : (q : ZMod p) ^ e + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff (q ^ e + 1) p).2 h
  have htwo : (1 : ZMod p) + 1 ≠ 0 := by
    rw [one_add_one_eq_two, ← Nat.cast_two]
    exact fun hz => (not_le_of_gt hgt)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 hz))
  have hq : (q : ZMod p) ≠ 0 := by
    intro hzero
    by_cases he : e = 0
    · rw [he, pow_zero] at hcast
      exact htwo hcast
    · rw [hzero, zero_pow he, zero_add] at hcast
      exact one_ne_zero hcast
  intro he
  obtain ⟨t, rfl⟩ := he
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq
  rw [pow_mul, hfermat, one_pow] at hcast
  exact htwo hcast

/-- The prime factor 65537 forces the exponent to have at most 15 factors of two. -/
theorem supplier_not_dvd_exponent {q e : ℕ} (hp : Nat.Prime 65537)
    (h : 65537 ∣ q ^ e + 1) : ¬ 65536 ∣ e :=
  prime_not_dvd_exponent hp (by decide) h

private theorem binary_valuation {a : ℕ} (ha : a % 32 = 16) (hp : Nat.Prime 65537) :
    (1 + 2^a).factorization 65537 = 1 + (a / 16).factorization 65537 := by
  let _ : Fact (Nat.Prime 65537) := ⟨hp⟩
  have hu : Odd (a / 16) := ⟨a / 32, by omega⟩
  have he : a = 16 * (a / 16) := by omega
  have h := padicValNat.pow_add_pow (p := 65537) (x := 2^16) (y := 1)
    (by decide : Odd (65537 : ℕ)) (by decide : 65537 ∣ (2:ℕ)^16+1)
    (by decide : ¬ 65537 ∣ (2:ℕ)^16) hu
  have hbase : padicValNat 65537 ((2:ℕ)^16+1) = 1 := by
    change padicValNat 65537 65537 = 1
    exact padicValNat_self
  rw [one_pow, hbase, ← pow_mul, ← he] at h
  simpa [Nat.factorization_def _ hp, Nat.add_comm 1 (2^a)] using h

private theorem source_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hpos : 0 < padicValNat 2 n) (hres : padicValNat 2 n % 32 = 16) (hp : Nat.Prime 65537) :
    n.factorization 65537 = 1 + (padicValNat 2 n / 16).factorization 65537 +
      ∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 65537 := by
  have two : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def _ Nat.prime_two]; exact hpos.ne'), hn.2.ne'⟩
  have product := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h := congrArg (fun m : ℕ => m.factorization 65537) product
  change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 65537 =
    (2*n).factorization 65537 at h
  have nz (q : ℕ) (_ : q ∈ n.primeFactors) : 1+q^n.factorization q ≠ 0 := by simp
  rw [Nat.factorization_prod_apply nz, Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬65537 ∣ 2), zero_add] at h
  calc
    _ = _ := h.symm
    _ = (1+2^n.factorization 2).factorization 65537 + _ :=
      (Finset.add_sum_erase n.primeFactors (fun q => (1+q^n.factorization q).factorization 65537) two).symm
    _ = _ := by rw [Nat.factorization_def n Nat.prime_two, binary_valuation hres hp]

private theorem classify_odd {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hp : Nat.Prime 65537) :
    (∑ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q).factorization 65537) =
      (∑ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ 131074 ∣ q+1),
        (q+1).factorization 65537) +
      (∑ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S ∧ q ≠ 65537 ∧ ¬65536 ∣ n.factorization q),
        (1+q^n.factorization q).factorization 65537) := by
  classical
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨q2, qmem⟩ := Finset.mem_erase.mp hq
  obtain ⟨qprime, qdiv, _⟩ := Nat.mem_primeFactors.mp qmem
  have qpos := qprime.factorization_pos_of_dvd hn qdiv
  have memb : q ∈ S ↔ 2 ≤ n.factorization q := by
    rw [hS, qprime.pow_dvd_iff_le_factorization hn]
    simp [qprime, q2]
  by_cases supplies : 65537 ∣ 1+q^n.factorization q
  · have qne : q ≠ 65537 := by
      rintro rfl
      have power := dvd_pow_self 65537 qpos.ne'
      have one := (Nat.dvd_add_left power).mp supplies
      exact (by decide : ¬65537 ∣ 1) one
    have shallow : ¬65536 ∣ n.factorization q := supplier_not_dvd_exponent hp (by simpa [Nat.add_comm] using supplies)
    by_cases simple : n.factorization q = 1
    · have qnot : q ∉ S := fun h => by have := memb.mp h; omega
      have hodd := (qprime.odd_of_ne_two q2).add_one
      have heven : 2 ∣ q+1 := even_iff_two_dvd.mp hodd
      have d : 65537 ∣ q+1 := by simpa [simple, Nat.add_comm] using supplies
      have full : 131074 ∣ q+1 := (by decide : Nat.Coprime 2 65537).mul_dvd_of_dvd_of_dvd heven d
      simp [simple, full, qnot, Nat.add_comm]
    · have qm := memb.mpr (by omega)
      simp [simple, qm, qne, shallow]
  · have none := Nat.factorization_eq_zero_of_not_dvd supplies
    by_cases simple : n.factorization q = 1
    · have qnot : q ∉ S := fun h => by have := memb.mp h; omega
      have miss : ¬65537 ∣ q+1 := by simpa [simple, Nat.add_comm] using supplies
      simp [simple, qnot, Nat.factorization_eq_zero_of_not_dvd miss, Nat.add_comm]
    · simp [simple, none]

private theorem third {e i j k : ℕ} (h : e = 1+i+j+k) :
    (e+2)/3-1 ≤ i ∨ (e+2)/3 ≤ j ∨ (e+2)/3 ≤ k := by omega

private theorem three_sources {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 80 ≤ padicValNat 2 n) (hr : padicValNat 2 n % 32 = 16)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hp : Nat.Prime 65537) :
    let t := (n.factorization 65537+2)/3
    65537^(t-1) ∣ padicValNat 2 n/16 ∨
    (65537^t ∣ ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ 131074 ∣ q+1),
      (q+1)) ∨
    (65537^t ∣ ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S ∧ q ≠ 65537 ∧ ¬65536 ∣ n.factorization q),
      (1+q^n.factorization q)) := by
  classical
  let simple := (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ 131074 ∣ q+1)
  let repeated := (n.primeFactors.erase 2).filter
    (fun q => q ∈ S ∧ q ≠ 65537 ∧ ¬65536 ∣ n.factorization q)
  have sn (q : ℕ) (_ : q ∈ simple) : q+1 ≠ 0 := Nat.succ_ne_zero q
  have rn (q : ℕ) (_ : q ∈ repeated) : 1+q^n.factorization q ≠ 0 := by simp
  have hb := source_balance hn (by omega) hr hp
  rw [classify_odd hn.2.ne' S hS hp] at hb
  change n.factorization 65537 = _ + ((∑ q ∈ simple, (q+1).factorization 65537) +
    ∑ q ∈ repeated, (1+q^n.factorization q).factorization 65537) at hb
  rw [← Nat.factorization_prod_apply sn, ← Nat.factorization_prod_apply rn, ← Nat.add_assoc] at hb
  rcases third hb with h | h | h
  · exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
  · exact Or.inr (Or.inl ((hp.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr sn)).mpr h))
  · exact Or.inr (Or.inr ((hp.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr rn)).mpr h))

/-- The binary exponent supplies at least a third of the required valuation. -/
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    (∃ p ∈ S, p ≠ 65537 ∧ p ∣ 65537^(2^k)+1 ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) → (65537^(((n.factorization 65537+2)/3)-1) ∣ (padicValNat 2 n)/16) → padicValNat 2 n ≤ A

/-- Simple odd prime factors supply at least a third through their successors. -/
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    (∃ p ∈ S, p ≠ 65537 ∧ p ∣ 65537^(2^k)+1 ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) → (65537^((n.factorization 65537+2)/3) ∣
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => n.factorization q = 1 ∧ 131074 ∣ q+1), (q+1)) → padicValNat 2 n ≤ A

/-- Repeated odd prime factors with restricted exponents supply at least a third. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    let k := padicValNat 2 (n.factorization 65537)
    (∃ p ∈ S, p ≠ 65537 ∧ p ∣ 65537^(2^k)+1 ∧ 2^(k+1) ∣ p-1 ∧ ¬ 2^(k+16) ∣ p-1) → (65537^((n.factorization 65537+2)/3) ∣
      ∏ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∈ S ∧ q ≠ 65537 ∧ ¬65536 ∣ n.factorization q),
        (1+q^n.factorization q)) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  rintro ⟨A₁,h₁⟩ ⟨A₂,h₂⟩ ⟨A₃,h₃⟩
  refine ⟨max A₁ (max A₂ A₃), ?_⟩
  intro n hn hsq S hs hsmall hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 hsf
    h223 h607 h3967 h80 hprod h25k h8191 h7933 h7933sq h32 hex hF he16 he64 he128 k ht
  have hp : Nat.Prime 65537 := ((hs _).mp hF).1
  rcases three_sources hn h80 h32 S hs hp with h | h | h
  · exact (h₁ n hn hsq S hs hsmall hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 hsf h223 h607 h3967 h80 hprod h25k h8191 h7933 h7933sq h32 hex hF he16 he64 he128 ht h).trans (le_max_left _ _)
  · exact (h₂ n hn hsq S hs hsmall hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 hsf h223 h607 h3967 h80 hprod h25k h8191 h7933 h7933sq h32 hex hF he16 he64 he128 ht h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₃ n hn hsq S hs hsmall hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 hsf h223 h607 h3967 h80 hprod h25k h8191 h7933 h7933sq h32 hex hF he16 he64 he128 ht h).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
