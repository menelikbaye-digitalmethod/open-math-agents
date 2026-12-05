import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R1

/-- Uniformly bound the number of simple prime factors for fixed core and valuation. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → 5 ∣ c →
    ∀ t < c.factorization 5, ∃ K : ℕ, ∀ n : ℕ, Odd n → ¬ 5 ∣ n →
      let x := 4 ^ (5 ^ t * n)
      let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
      3 ≤ 5 ^ t * n → ∀ S : Finset ℕ, 4 ≤ S.card → S ⊆ Finset.Icc 3 ((x + 1) * V) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) →
      t + 1 + V.factorization 5 + (∑ p ∈ S, (1 + p).factorization 5) = c.factorization 5 →
      ((x + 1) / 5 ^ (t + 1)) * V * (∏ p ∈ S, (1 + p)) =
        2 * x * (c / 5 ^ (t + 1)) * ∏ p ∈ S, p → S.card ≤ K

/-- Products of at most K factors (p+1)/p have a gap immediately below B/A.
In this integral form the distance from B/A is measured by the reciprocal of x+1. -/
def H2 : Prop :=
  ∀ A B K : ℕ, 0 < A → ∃ L : ℕ, ∀ (S : Finset ℕ) (x : ℕ),
    S.card ≤ K → (∀ p ∈ S, 0 < p) →
    (x + 1) * A * (∏ p ∈ S, (1 + p)) = x * B * ∏ p ∈ S, p → x ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1.H2 := by
  intro hcard hgap c hc hpow h5 t ht
  obtain ⟨K, hK⟩ := hcard c hc hpow h5 t ht
  let V := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  let D := 5 ^ (t + 1)
  obtain ⟨L, hL⟩ := hgap V (D * (2 * (c / D))) K
    (Finset.prod_pos (fun _ _ => by positivity))
  refine ⟨L, ?_⟩
  intro n hn hn5
  dsimp only
  intro hm S hfour hsub hp hval heq
  have hk := hK n hn hn5 hm S hfour hsub hp hval heq
  let m := 5 ^ t * n
  let x := 4 ^ m
  have five : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨five⟩
  have ho : Odd m := (by decide : Odd (5 : ℕ)).pow.mul hn
  have hv := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) ho
  have hfac : (x + 1).factorization 5 = 1 + m.factorization 5 := by
    simpa only [x, one_pow, ← Nat.factorization_def _ five, Nat.reduceAdd,
      five.factorization_self] using hv
  have hdt : 5 ^ t ∣ m := dvd_mul_right _ _
  have hle := (five.pow_dvd_iff_le_factorization ho.pos.ne').mp hdt
  have hd : D ∣ x + 1 := (five.pow_dvd_iff_le_factorization (by positivity)).mpr (by
    rw [hfac]
    omega)
  change ((x + 1) / D) * V * _ = 2 * x * (c / D) * _ at heq
  have hx := hL S x hk (fun p h => (hp p h).1.pos) (by
    calc
      _ = D * (((x + 1) / D) * V * ∏ p ∈ S, (1 + p)) := by
        nth_rw 1 [← Nat.mul_div_cancel' hd]
        ring
      _ = _ := by rw [heq]; ring)
  have hnm : n ≤ m := Nat.le_mul_of_pos_left _ (by positivity)
  exact hnm.trans ((Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 4))).trans hx)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R1
