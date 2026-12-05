import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R1.H3
-- Credit: @cubejod

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1

open scoped BigOperators


theorem wieferich_of_square_shift {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : ¬p ∣ e) (hd : p ^ 2 ∣ z ^ e + 1) : z ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
  have he0 : e ≠ 0 := fun h => he (h ▸ dvd_zero p)
  have hpz : ¬p ∣ z := by
    intro h
    have hz := h.trans (dvd_pow_self z he0)
    have hshift := (dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd
    exact hp.not_dvd_one ((Nat.dvd_add_right hz).mp hshift)
  let x : ZMod (p ^ 2) := z
  have hneg : x ^ e = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (z ^ e + 1) (p ^ 2)).mpr hd
    push_cast at h
    exact eq_neg_iff_add_eq_zero.mpr h
  have h2e : x ^ (2 * e) = 1 := by rw [mul_comm, pow_mul, hneg]; ring
  have hcop : z.Coprime (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hpz).symm.pow_right 2
  have heuler : x ^ (p * (p - 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    push_cast at h
    rw [Nat.totient_prime_pow_succ hp 1, pow_one] at h
    exact h
  have hprimecop : p.Coprime (2 * e) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hp Nat.prime_two).mpr hp2, hp.coprime_iff_not_dvd.mpr he⟩
  have horder : orderOf x ∣ 2 * e := orderOf_dvd_of_pow_eq_one h2e
  have hcop' : (orderOf x).Coprime p := (hprimecop.coprime_dvd_right horder).symm
  have hfinal := hcop'.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler)
  have hpow : x ^ (p - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hfinal
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  exact hpow

theorem square_shift_of_dvd_exponent {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : p ∣ e) (hd : p ∣ z ^ e + 1) : p ^ 2 ∣ z ^ e + 1 := by
  obtain ⟨k, hk⟩ := he
  rw [hk, mul_comm, pow_mul] at hd ⊢
  let x := z ^ k
  have hcast : (x : ZMod p) ^ p + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ p + 1) p).mpr hd
    push_cast at h
    exact h
  let : Fact p.Prime := ⟨hp⟩
  rw [ZMod.pow_card] at hcast
  have hx : p ∣ x + 1 := (ZMod.natCast_eq_zero_iff (x + 1) p).mp (by push_cast; exact hcast)
  have hxndvd : ¬p ∣ x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hx)
  have hval := padicValNat.pow_add_pow (hp.odd_of_ne_two hp2) (y := 1) hx hxndvd
    (hp.odd_of_ne_two hp2)
  rw [one_pow, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp, hp.factorization_self] at hval
  have hpos := hp.factorization_pos_of_dvd (by omega : x + 1 ≠ 0) hx
  apply (hp.pow_dvd_iff_le_factorization (by omega : x ^ p + 1 ≠ 0)).mpr
  omega

theorem square_shift_of_wieferich {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ z ^ e + 1) (hw : z ^ (p - 1) ≡ 1 [MOD p ^ 2]) : p ^ 2 ∣ z ^ e + 1 := by
  let x := z ^ e
  let : Fact p.Prime := ⟨hp⟩
  have hpow : p ∣ x ^ p + 1 := by
    apply (ZMod.natCast_eq_zero_iff (x ^ p + 1) p).mp
    push_cast
    rw [ZMod.pow_card]
    have hd' := (ZMod.natCast_eq_zero_iff (x + 1) p).mpr hd
    push_cast at hd'
    exact hd'
  have hsq := square_shift_of_dvd_exponent (z := x) hp hp2 (dvd_refl p) hpow
  have hsq' := (ZMod.natCast_eq_zero_iff (x ^ p + 1) (p ^ 2)).mpr hsq
  have hfermat := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hw
  push_cast at hsq' hfermat
  have hx : (x : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
    change ((z ^ e : ℕ) : ZMod (p ^ 2)) ^ (p - 1) = 1
    push_cast
    rw [← pow_mul, mul_comm, pow_mul, hfermat, one_pow]
  have hstep : (x : ZMod (p ^ 2)) ^ p = x := calc
    _ = (x : ZMod (p ^ 2)) ^ ((p - 1) + 1) :=
      congrArg (fun k : ℕ => (x : ZMod (p ^ 2)) ^ k) (Nat.sub_add_cancel hp.one_le).symm
    _ = (x : ZMod (p ^ 2)) ^ (p - 1) * (x : ZMod (p ^ 2)) := pow_succ _ _
    _ = x := by rw [hx, one_mul]
  apply (ZMod.natCast_eq_zero_iff (x + 1) (p ^ 2)).mp
  push_cast
  rwa [hstep] at hsq'

theorem classify_shift_square {p z e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ z ^ e + 1) : p ^ 2 ∣ z ^ e + 1 ↔
      p ∣ e ∨ (¬p ∣ e ∧ z ^ (p - 1) ≡ 1 [MOD p ^ 2]) := by
  constructor
  · intro hs
    by_cases he : p ∣ e
    · exact Or.inl he
    · exact Or.inr ⟨he, wieferich_of_square_shift hp hp2 he hs⟩
  · rintro (he | ⟨_, hw⟩)
    · exact square_shift_of_dvd_exponent hp hp2 he hd
    · exact square_shift_of_wieferich hp hp2 hd hw

/-- Odd prime divisors of a repeated-component shift that also divide its exponent. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
      (fun p => p ≠ 2 ∧ p ∣ n.factorization z))).card ≤ K

/-- Odd prime divisors with coprime exponent satisfying the Wieferich congruence in base z. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (S.biUnion (fun z => (1 + z ^ n.factorization z).primeFactors.filter
      (fun p => p ≠ 2 ∧ ¬p ∣ n.factorization z ∧
        z ^ (p - 1) ≡ 1 [MOD p ^ 2]))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1.H3 := by
  classical
  rintro ⟨K₁, hK₁⟩ ⟨K₂, hK₂⟩
  refine ⟨K₁ + K₂, ?_⟩
  intro n hn hns S hS hbad
  let D := fun z : ℕ => (1 + z ^ n.factorization z).primeFactors
  let V₁ := S.biUnion (fun z => (D z).filter (fun p => p ≠ 2 ∧ p ∣ n.factorization z))
  let V₂ := S.biUnion (fun z => (D z).filter (fun p => p ≠ 2 ∧ ¬p ∣ n.factorization z ∧
    z ^ (p - 1) ≡ 1 [MOD p ^ 2]))
  let V := S.biUnion (fun z => (D z).filter (fun p => p ≠ 2 ∧ p ^ 2 ∣ 1 + z ^ n.factorization z))
  have heq : V = V₁ ∪ V₂ := by
    ext p
    simp only [V, V₁, V₂, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, D]
    constructor
    · rintro ⟨z, hz, hp, hp2, hs⟩
      have hd : p ∣ z ^ n.factorization z + 1 := by simpa [add_comm] using Nat.dvd_of_mem_primeFactors hp
      have hcases := (classify_shift_square (Nat.prime_of_mem_primeFactors hp) hp2 hd).mp
        (by simpa [add_comm] using hs)
      rcases hcases with he | hw
      · exact Or.inl ⟨z, hz, hp, hp2, he⟩
      · exact Or.inr ⟨z, hz, hp, hp2, hw⟩
    · rintro (⟨z, hz, hp, hp2, he⟩ | ⟨z, hz, hp, hp2, hw⟩)
      · have hd : p ∣ z ^ n.factorization z + 1 := by simpa [add_comm] using Nat.dvd_of_mem_primeFactors hp
        have hs := (classify_shift_square (Nat.prime_of_mem_primeFactors hp) hp2 hd).mpr (Or.inl he)
        exact ⟨z, hz, hp, hp2, by simpa [add_comm] using hs⟩
      · have hd : p ∣ z ^ n.factorization z + 1 := by simpa [add_comm] using Nat.dvd_of_mem_primeFactors hp
        have hs := (classify_shift_square (Nat.prime_of_mem_primeFactors hp) hp2 hd).mpr (Or.inr hw)
        exact ⟨z, hz, hp, hp2, by simpa [add_comm] using hs⟩
  change V.card ≤ K₁ + K₂
  rw [heq]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hK₁ n hn hns S hS hbad) (hK₂ n hn hns S hS hbad))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R1_H2_R1_H3_R1
