import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2

/-! The odd part of the smaller prime successor divides the core times a squarefree
product. Bounding its simple prime factors and the complementary power of two
gives a uniform bound for the smaller prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2_H1_R1

/-- Bound the dyadic divisors of the successor of the smaller branch prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      (∀ t ∈ (2 ^ a + 1).primeFactors, t ≤ q) →
      ∀ p ∈ S, ∀ r ∈ S, p < r → p ∣ (q + 1) / 2 → r ∣ (q + 1) / 2 →
        ∀ e : ℕ, 2 ^ e ∣ p + 1 → e ≤ B

/-- Bound the simple primes needed by the odd part of that successor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      4 ∣ a → ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      (∀ t ∈ (2 ^ a + 1).primeFactors, t ≤ q) →
      ∀ p ∈ S, ∀ r ∈ S, p < r → p ∣ (q + 1) / 2 → r ∣ (q + 1) / 2 →
        ∀ t ∈ S, t ∣ p + 1 → t ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2.H1 := by
  classical
  intro dyadic children c hc powerful
  obtain ⟨A, hA⟩ := dyadic c hc powerful
  obtain ⟨B, hB⟩ := children c hc powerful
  refine ⟨2 ^ A * (c * B.factorial), ?_⟩
  intro a S b u ha hcard hsub hpr eqn hf q hq hd hmax p hp r hr hne hpd hrd
  have ordered (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
      (hid : i ∣ (q+1)/2) (hjd : j ∣ (q+1)/2) :
      i ≤ 2 ^ A * (c * B.factorial) := by
    obtain ⟨e, x, hodd, hx⟩ := Nat.exists_eq_two_pow_mul_odd (n := i+1) (by omega)
    have htwo : 2^e ∣ i+1 := ⟨x, hx⟩
    have he := hA a S ha hcard hsub hpr eqn hf q hq hd hmax i hi j hj hij hid hjd e htwo
    have hchild := hB a S ha hcard hsub hpr eqn hf q hq hd hmax i hi j hj hij hid hjd
    have xi : x ∣ i+1 := ⟨2^e, hx.trans (Nat.mul_comm ..)⟩
    have xprod : x ∣ ∏ t ∈ S, (1+t) := xi.trans (by
      simpa only [Nat.add_comm i 1] using Finset.dvd_prod_of_mem (fun t : ℕ => 1+t) hi)
    have budget := xprod.mul_left u
    rw [eqn] at budget
    have oddBudget : x ∣ c * ∏ t ∈ S, t := by
      apply (hodd.coprime_two_right.pow_right (a+1)).dvd_of_dvd_mul_left
      rw [show 2^(a+1) * (c * ∏ t ∈ S, t) = (2*b) * ∏ t ∈ S, t by
        dsimp [b]
        rw [pow_succ]
        ac_rfl]
      exact budget
    obtain ⟨d, hd', T, hT, hsplit⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2.split_divisor
      (fun t ht => (hpr t ht).1) oddBudget
    have sub : T ⊆ Finset.Ico 1 (B+1) := by
      intro t ht
      have tx : t ∣ x := hsplit ▸ (Finset.dvd_prod_of_mem (fun v : ℕ => v) ht).mul_left d
      exact Finset.mem_Ico.mpr ⟨(hpr t (hT ht)).1.pos, Nat.lt_succ_of_le (hchild t (hT ht) (tx.trans xi))⟩
    have htprod : (∏ t ∈ T, t) ≤ B.factorial := by
      apply Nat.le_of_dvd (Nat.factorial_pos _)
      rw [← Finset.prod_Ico_id_eq_factorial]
      exact Finset.prod_dvd_prod_of_subset _ _ _ sub
    have xb : x ≤ c * B.factorial := hsplit ▸ Nat.mul_le_mul (Nat.le_of_dvd hc.pos hd') htprod
    calc
      i ≤ i+1 := Nat.le_succ i
      _ = 2^e * x := hx
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) xb
  rcases lt_or_gt_of_ne hne with h | h
  · exact (min_le_left ..).trans (ordered p r hp hr h hpd hrd)
  · exact (min_le_right ..).trans (ordered r p hr hp h hrd hpd)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R2_H1_R1
