import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1

/-! Separate the two thin abundance intervals for the part coprime to three.
For valuation one the divisor sum of that part lies between three halves and
twice the part. For valuation two it lies between eighteen thirteenths and
three halves. In both cases a representation of the smaller abundance excess
gives a pseudoperfect representation by taking the complementary divisors.
The last case is the portion divisible by twenty-seven. -/

open ArithmeticFunction
namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m.Coprime 3 → Odd m → m.primeFactors.card = 10 → 3*m < 10^21 →
    3*m < 2*sigma 1 m → sigma 1 m < 2*m →
    (∀ d ∈ (3*m).properDivisors, d.Deficient) →
    ∃ T ⊆ (3*m).properDivisors, T.sum id = 4*sigma 1 m - 6*m

def H2 : Prop :=
  ∀ m : ℕ, m.Coprime 3 → Odd m → m.primeFactors.card = 10 → 9*m < 10^21 →
    18*m < 13*sigma 1 m → 2*sigma 1 m < 3*m →
    (∀ d ∈ (9*m).properDivisors, d.Deficient) →
    ∃ T ⊆ (9*m).properDivisors, T.sum id = 13*sigma 1 m - 18*m

def H3 : Prop :=
  ∀ n < 10^21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
    27 ∣ n → n.primeFactors.card = 11 → n.Pseudoperfect

section

private lemma sumSig (n : ℕ) : sigma 1 n = n.properDivisors.sum id + n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  rfl

private lemma closeExcess {n : ℕ} (hn : 0 < n) (ab : n.Abundant)
    (hex : ∃ T ⊆ n.properDivisors, T.sum id = sigma 1 n - 2*n) : n.Pseudoperfect := by
  obtain ⟨T,sub,eq⟩ := hex
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have h : (n.properDivisors \ T).sum id + T.sum id = n.properDivisors.sum id := Finset.sum_sdiff sub
  have s := sumSig n
  change n < n.properDivisors.sum id at ab
  change (n.properDivisors \ T).sum id = n
  omega

private lemma tenFactors {q m : ℕ} (hq : q ≠ 0) (hm : m ≠ 0)
    (one : q.primeFactors = {3}) (no : ¬3 ∣ m) (h : (q*m).primeFactors.card = 11) :
    m.primeFactors.card = 10 := by
  have miss : 3 ∉ m.primeFactors := fun z => no (Nat.dvd_of_mem_primeFactors z)
  rw [Nat.primeFactors_mul hq hm,one,Finset.singleton_union,Finset.card_insert_of_notMem miss] at h
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1.H2 := by
  intro first second third n cap odd ab prim h3 card
  by_cases hi : 27 ∣ n
  · exact third n cap odd ab prim hi card
  by_cases nine : 9 ∣ n
  · obtain ⟨m,rfl⟩ := nine
    have hm : 0 < m := by
      obtain ⟨k,hk⟩ := odd
      omega
    have no : ¬3 ∣ m := by rintro ⟨k,rfl⟩; exact hi ⟨k,by ring⟩
    have cop := Nat.prime_three.coprime_iff_not_dvd.mpr no
    have sig3 : sigma 1 (3*m) = 4*sigma 1 m := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cop]; congr 1
    have sig9 : sigma 1 (9*m) = 13*sigma 1 m := by
      rw [isMultiplicative_sigma.map_mul_of_coprime (show Nat.Coprime 9 m from cop.pow_left 2)]; congr 1
    have ten := tenFactors (by decide : (9:ℕ) ≠ 0) hm.ne' (by rw [show (9:ℕ)=3^2 by decide, Nat.primeFactors_pow 3 (by decide : 2 ≠ 0),Nat.prime_three.primeFactors]) no card
    have def3 := prim (3*m) (Nat.mem_properDivisors.mpr ⟨⟨3,by ring⟩,by omega⟩)
    have h1 := sumSig (3*m)
    have h2 := sumSig (9*m)
    change (3*m).properDivisors.sum id < 3*m at def3
    have ha : 9*m < (9*m).properDivisors.sum id := ab
    apply closeExcess (by omega) ab
    rw [sig9]
    simpa only [show ∀ x : ℕ, 2*(9*x) = 18*x by intro x; ring] using
      second m cop.symm (Nat.Odd.of_mul_right odd) ten cap (by omega) (by omega) prim
  · obtain ⟨m,rfl⟩ := h3
    have hm : 0 < m := by
      obtain ⟨k,hk⟩ := odd
      omega
    have no : ¬3 ∣ m := by rintro ⟨k,rfl⟩; exact nine ⟨k,by ring⟩
    have cop := Nat.prime_three.coprime_iff_not_dvd.mpr no
    have sig3 : sigma 1 (3*m) = 4*sigma 1 m := by
      rw [isMultiplicative_sigma.map_mul_of_coprime cop]; congr 1
    have ten := tenFactors (by decide : (3:ℕ) ≠ 0) hm.ne' Nat.prime_three.primeFactors no card
    have defm := prim m (Nat.mem_properDivisors.mpr ⟨⟨3,by ring⟩,by omega⟩)
    have h1 := sumSig m
    have h2 := sumSig (3*m)
    change m.properDivisors.sum id < m at defm
    have ha : 3*m < (3*m).properDivisors.sum id := ab
    apply closeExcess (by omega) ab
    rw [sig3]
    simpa only [show ∀ x : ℕ, 2*(3*x) = 6*x by intro x; ring] using
      first m cop.symm (Nat.Odd.of_mul_right odd) ten cap (by omega) (by omega) prim
end

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H2_R1
