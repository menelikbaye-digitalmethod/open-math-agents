import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3

/-! A square divisor of a source sum forces exponent divisibility or a Wieferich congruence. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H1_R1

/-- Count odd primes dividing both a source exponent and the corresponding sum. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p => p ≠ 2 ∧ ∃ q ∈ n.primeFactors,
      p ∣ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q).card ≤ B

/-- Count odd prime divisors of a source sum satisfying the base-q Wieferich congruence. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p => p ≠ 2 ∧ ∃ q ∈ n.primeFactors,
      (q : ZMod (p ^ 2)) ^ (p - 1) = 1 ∧ p ∣ 1 + q ^ n.factorization q).card ≤ C

lemma exponent_or_wieferich {p q a : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (ha : 0 < a) (hd : p ^ 2 ∣ 1 + q ^ a) :
    p ∣ a ∨ (q : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  by_cases h : p ∣ a
  · exact Or.inl h
  right
  let x := (q : ZMod (p ^ 2))
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 hd
  push_cast at hz
  have hm : x ^ a = -1 := by change (q : ZMod (p ^ 2)) ^ a = -1; linear_combination hz
  have he : x ^ (a * 2) = 1 := by rw [pow_mul, hm]; ring
  obtain ⟨u, hu⟩ := (isOfFinOrder_iff_pow_eq_one.mpr ⟨a * 2, by omega, he⟩).isUnit
  have ht := congrArg (fun v : (ZMod (p ^ 2))ˣ => (v : ZMod (p ^ 2))) (ZMod.pow_totient u)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, hu, Nat.totient_prime_pow_succ hp 1,
    pow_one] at ht
  have hc : Nat.Coprime (orderOf x) p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hdord
    rcases hp.dvd_mul.mp (hdord.trans (orderOf_dvd_of_pow_eq_one he)) with hd₁ | hd₂
    · exact h hd₁
    · exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd₂)
  exact orderOf_dvd_iff_pow_eq_one.mp (hc.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ht))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, fun n hn => ?_⟩
  apply le_trans _ ((Finset.card_union_le _ _).trans (Nat.add_le_add (hB n hn) (hC n hn)))
  apply Finset.card_le_card
  intro p hm
  obtain ⟨hp, ho, q, hq, hd⟩ := Finset.mem_filter.mp hm
  have ha : 0 < n.factorization q := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hq))
  have hdiv := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd
  apply Finset.mem_union.mpr
  rcases exponent_or_wieferich (Nat.prime_of_mem_primeFactors hp) ho ha hd with h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨hp, ho, q, hq, h, hdiv⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨hp, ho, q, hq, h, hdiv⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R3_H1_R1
