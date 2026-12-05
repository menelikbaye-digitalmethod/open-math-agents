import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

/-!
# Four supply bounds for the exponent of the least repeated odd prime

Credit: @leonli7cb-netizen. We use the unitary product identity already proved
in the upstream reduction tree. All contributions below are nonnegative.
The prime p cannot supply its own exponent: p does not divide 1+p^v_p(n).
The other contributions come from 2, another repeated odd prime, or a simple
odd prime q with p dividing q+1. At most K repeated components occur, whereas
the number of simple components is not bounded by K. For this last class we
keep the number of actual donors and their peak valuation as separate goals.
No uniform bound on any of the four quantities is assumed to be already proved.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1_H4_R1

/-- Bound the dyadic seed's p-adic contribution. -/
def H1 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ q ∈ S, p ≤ q) →
    (1 + 2 ^ n.factorization 2).factorization p ≤ B

/-- Bound the single largest supply from another repeated odd prime power. -/
def H2 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ q ∈ S, p ≤ q) →
    ∀ q ∈ S, q ≠ p → (1 + q ^ n.factorization q).factorization p ≤ B

/-- Count the simple odd prime donors; the non-donors cost nothing. -/
def H3 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ q ∈ S, p ≤ q) →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ p ∣ 1 + q)).card ≤ B

/-- Bound one simple donor's p-adic multiplicity independently of their number. -/
def H4 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ q ∈ S, p ≤ q) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → p ∣ 1 + q → (1 + q).factorization p ≤ B

private theorem simple_exp {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hh : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hq : q ∈ n.primeFactors) (ho : q ≠ 2) (hs : q ∉ S) : n.factorization q = 1 := by
  have prime := Nat.prime_of_mem_primeFactors hq
  have pos := prime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
  have hlt : ¬ 2 ≤ n.factorization q := fun h => hs ((hh q).2 ⟨prime, ho,
    (prime.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

theorem self_cost_zero {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) (hd : p ∣ n) :
    (1 + p ^ n.factorization p).factorization p = 0 := by
  have hpos := hp.factorization_pos_of_dvd hn hd
  have hpow := dvd_pow_self p hpos.ne'
  apply Nat.factorization_eq_zero_of_not_dvd
  exact fun h => hp.not_dvd_one ((Nat.dvd_add_left hpow).mp h)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H4 := by
  intro h₁ h₂ h₃ h₄ K p hp
  obtain ⟨A, ha⟩ := h₁ K p hp
  obtain ⟨B, hb⟩ := h₂ K p hp
  obtain ⟨C, hc⟩ := h₃ K p hp
  obtain ⟨D, hd⟩ := h₄ K p hp
  refine ⟨A + K * B + C * D, ?_⟩
  intro n hn _ _ _ S hS hsize hbad hK hpS hmin
  have seed := ha n hn S hS hsize hbad hK hpS hmin
  have rep := hb n hn S hS hsize hbad hK hpS hmin
  have count := hc n hn S hS hsize hbad hK hpS hmin
  have peak := hd n hn S hS hsize hbad hK hpS hmin
  obtain ⟨_, hp2, hp2n⟩ := (hS p).1 hpS
  have hn0 := hn.2.ne'
  have hpnot : ¬ p ∣ 2 := fun h => hp2 (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  let f (q : ℕ) := (1 + q ^ n.factorization q).factorization p
  let J := n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S ∧ p ∣ 1 + q)
  have hcnt : J.card ≤ C := count
  have self : f p = 0 := self_cost_zero hp hn0 ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2n)
  have v := congrArg (fun t : ℕ => t.factorization p)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  have hpos : ∀ q ∈ n.primeFactors, 1 + q ^ n.factorization q ≠ 0 := by intros; positivity
  simp only [Nat.factorization_prod_apply hpos, Nat.factorization_mul (by decide : 2 ≠ 0) hn0,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpnot, zero_add] at v
  have upper : (∑ q ∈ n.primeFactors, f q) ≤
      (∑ q ∈ n.primeFactors, if q = 2 then A else 0) +
      (∑ q ∈ n.primeFactors, if q ∈ S then B else 0) +
      (∑ q ∈ n.primeFactors, if q ∈ J then D else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro q hq
    by_cases he : q = 2
    · subst q
      change (1 + 2 ^ n.factorization 2).factorization p ≤ _
      simpa [J] using (show (1 + 2 ^ n.factorization 2).factorization p ≤ A + (if 2 ∈ S then B else 0) by omega)
    · by_cases hs : q ∈ S
      · have hcost : f q ≤ B := by
          by_cases hqp : q = p
          · simp [hqp, self]
          · exact rep q hs hqp
        simpa [he, hs, J] using hcost
      · have e1 := simple_exp hn0 hS hq he hs
        have eqf : f q = (1 + q).factorization p := by simp [f, e1]
        by_cases hdiv : p ∣ 1 + q
        · simpa [he, hs, J, hq, hdiv, eqf] using (show f q ≤ D from eqf ▸ peak q hq he hs hdiv)
        · have hz : f q = 0 := eqf.trans (Nat.factorization_eq_zero_of_not_dvd hdiv)
          simp [he, hs, J, hdiv, hz]
  have amax : (∑ q ∈ n.primeFactors, if q = 2 then A else 0) ≤ A := by
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hz : (n.primeFactors.filter fun q => q = 2) ⊆ ({2} : Finset ℕ) := by
      intro x hx
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2
    have card1 := Finset.card_le_card hz
    simp only [Finset.card_singleton] at card1
    simpa using (Nat.mul_le_mul_right A card1)
  have bmax : (∑ q ∈ n.primeFactors, if q ∈ S then B else 0) ≤ K * B := by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul]
    have sub : (n.primeFactors.filter fun q => q ∈ S) ⊆ S := fun z hz => (Finset.mem_filter.mp hz).2
    exact Nat.mul_le_mul_right B ((Finset.card_le_card sub).trans hK)
  have dmax : (∑ q ∈ n.primeFactors, if q ∈ J then D else 0) ≤ C * D := by
    rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul]
    have sub : (n.primeFactors.filter fun q => q ∈ J) ⊆ J := fun z hz => (Finset.mem_filter.mp hz).2
    exact Nat.mul_le_mul_right D ((Finset.card_le_card sub).trans hcnt)
  calc
    n.factorization p = ∑ q ∈ n.primeFactors, f q := v.symm
    _ ≤ _ := upper
    _ ≤ A + K * B + C * D := Nat.add_le_add (Nat.add_le_add amax bmax) dmax

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1_H4_R1
