import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

-- Every shift chain contracts into its terminal prime: the potential
-- p/(p-1) pays for (p+1)/p when a child r divides p+1 and 2r ≤ p+1.
-- Mersenne terminals cost at most 3/2 together; at most four remaining
-- terminals have a factor 3. Without 5, 11, 17 these terminals are ≥ 47.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop := ∀ Q : Finset ℕ, (∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → ((2^((∑ x ∈ Q, (x+1).factorization 2)+7)+1) * (∏ x ∈ Q, (x+1)) = 2^(∑ x ∈ Q, (x+1).factorization 2) * 243 * (∏ x ∈ Q, x)) →
  ((∏ x ∈ Q, (x+1)) : ℝ) ≤ ((∏ x ∈ Q, x) : ℝ) * (∏ t ∈ Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p+1), ((t:ℝ)+1)/((t:ℝ)-1))

def H2 : Prop := ∀ Q : Finset ℕ, (∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → ((2^((∑ x ∈ Q, (x+1).factorization 2)+7)+1) * (∏ x ∈ Q, (x+1)) = 2^(∑ x ∈ Q, (x+1).factorization 2) * 243 * (∏ x ∈ Q, x)) → (∑ x ∈ Q, (x+1).factorization 3) = 4 →
  5 ∉ Q → 11 ∉ Q → 17 ∉ Q → (∏ t ∈ Q.filter (fun p => ∀ r ∈ Q, ¬ r ∣ p+1), ((t:ℝ)+1)/((t:ℝ)-1)) ≤ 9/5

def H3 : Prop := ∃ B : ℕ, ∀ p k e C, ((p = 5 ∧ k = 1 ∧ e = 3 ∧ C = 405) ∨
    (p = 11 ∧ k = 2 ∧ e = 3 ∧ C = 891) ∨ (p = 17 ∧ k = 1 ∧ e = 2 ∧ C = 459)) →
  ∀ T : Finset ℕ, (∀ x ∈ T, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ)) → p ∉ T → Odd ((∑ x ∈ T, (x+1).factorization 2)+k+7) →
  ((∑ x ∈ T, (x+1).factorization 2)+k+7).factorization 3 = 0 → (∑ x ∈ T, (x+1).factorization 3) = e →
  (2^((∑ x ∈ T, (x+1).factorization 2)+k+7)+1)*(∏ x ∈ T, (x+1)) = 2^((∑ x ∈ T, (x+1).factorization 2))*C*(∏ x ∈ T, x) →
  (∑ x ∈ T, (x+1).factorization 2)+k+7 ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  let good (Q : Finset ℕ) : Prop := (∀ x ∈ Q, Nat.Prime x ∧ x ∉ ({2, 3, 23, 137, 547} : Finset ℕ))
  let weight (Q : Finset ℕ) (r : ℕ) : ℕ := (∑ x ∈ Q, (x+1).factorization r)
  let shifted (Q : Finset ℕ) : ℕ := (∏ x ∈ Q, (x+1))
  let plain (Q : Finset ℕ) : ℕ := (∏ x ∈ Q, x)
  let balanced (Q : Finset ℕ) : Prop := (2^(weight Q 2+7)+1) * shifted Q = 2^(weight Q 2) * 243 * plain Q
  let kernel (p k e C : ℕ) : Prop := ((p = 5 ∧ k = 1 ∧ e = 3 ∧ C = 405) ∨
    (p = 11 ∧ k = 2 ∧ e = 3 ∧ C = 891) ∨ (p = 17 ∧ k = 1 ∧ e = 2 ∧ C = 459))
  intro hForest hTerm hKernel
  obtain ⟨B, hB⟩ := hKernel
  refine ⟨B, ?_⟩
  intro Q hg
  dsimp only
  intro ho hv hw he
  change good Q at hg
  change Odd (weight Q 2+7) at ho
  change (weight Q 2+7).factorization 3 = 0 at hv
  change weight Q 3 = 4 at hw
  change balanced Q at he
  change weight Q 2+7 ≤ B
  have hsmall : 5 ∈ Q ∨ 11 ∈ Q ∨ 17 ∈ Q := by
    by_contra hn
    push_neg at hn
    have h := (hForest Q hg he).trans (mul_le_mul_of_nonneg_left
      (hTerm Q hg he hw hn.1 hn.2.1 hn.2.2) (by positivity))
    have hcast : (shifted Q : ℝ) ≤ (plain Q : ℝ) * (9/5) := by
      simpa [shifted, plain, Nat.cast_prod] using h
    have h' : 5 * shifted Q ≤ 9 * plain Q := by
      exact_mod_cast (show (5:ℝ)*shifted Q ≤ 9*plain Q by linarith)
    have hvpos : 0 < plain Q := Finset.prod_pos fun p hp => (hg p hp).1.pos
    have hspos : 0 < 2^(weight Q 2) := by positivity
    dsimp only [balanced] at he
    rw [pow_add] at he
    norm_num at he
    have hmul := Nat.mul_le_mul_left (2^(weight Q 2)*128+1) h'
    have happ : 9*plain Q ≤ 9*(2^(weight Q 2))*plain Q := by
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have peel (p k e C : ℕ) (hp : p ∈ Q) (hk : kernel p k e C)
      (h₂ : (p+1).factorization 2 = k) (h₃ : (p+1).factorization 3 + e = 4)
      (hc : 2^k * 243 * p = (p+1) * C) : weight Q 2+7 ≤ B := by
    let T := Q.erase p
    have hgT : good T := fun q hq => hg q (Finset.mem_erase.mp hq).2
    have w (r : ℕ) : weight Q r = (p+1).factorization r + weight T r :=
      (Finset.add_sum_erase _ (fun q : ℕ => (q+1).factorization r) hp).symm
    have w₂ : weight Q 2 = weight T 2 + k := by rw [w 2, h₂]; omega
    have w₃ := w 3
    have s : shifted Q = (p+1)*shifted T :=
      (Finset.mul_prod_erase _ (fun q : ℕ => q+1) hp).symm
    have v : plain Q = p*plain T :=
      (Finset.mul_prod_erase _ (fun q : ℕ => q) hp).symm
    rw [w₂] at ho hv ⊢
    apply hB p k e C hk T hgT (Finset.notMem_erase _ _) ho hv (by change weight T 3 = e; omega)
    dsimp only [balanced] at he
    rw [w₂, s, v, pow_add (2:ℕ) (weight T 2) k] at he
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p)
    calc
      (p+1)*((2^(weight T 2+k+7)+1)*shifted T) =
        (2^(weight T 2+k+7)+1)*((p+1)*shifted T) := by ring
      _ = (2^(weight T 2)*2^k)*243*(p*plain T) := he
      _ = 2^(weight T 2)*(2^k*243*p)*plain T := by ring
      _ = (p+1)*(2^(weight T 2)*C*plain T) := by rw [hc]; ring
  have valuation (n p k : ℕ) (hn : n ≠ 0) (hp : p.Prime) (hlo : p^k ∣ n)
      (hhi : ¬p^(k+1) ∣ n) : n.factorization p = k := by
    have lo := (hp.pow_dvd_iff_le_factorization hn).mp hlo
    have hi : ¬ k+1 ≤ n.factorization p := fun h => hhi ((hp.pow_dvd_iff_le_factorization hn).mpr h)
    omega
  rcases hsmall with h | h | h
  · exact peel 5 1 3 405 h (Or.inl ⟨rfl,rfl,rfl,rfl⟩)
      (valuation _ _ _ (by decide) Nat.prime_two (by decide) (by decide))
      (by rw [valuation (5+1) 3 1 (by decide) Nat.prime_three (by decide) (by decide)]) (by decide)
  · exact peel 11 2 3 891 h (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
      (valuation _ _ _ (by decide) Nat.prime_two (by decide) (by decide))
      (by rw [valuation (11+1) 3 1 (by decide) Nat.prime_three (by decide) (by decide)]) (by decide)
  · exact peel 17 1 2 459 h (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩))
      (valuation _ _ _ (by decide) Nat.prime_two (by decide) (by decide))
      (by rw [valuation (17+1) 3 2 (by decide) Nat.prime_three (by decide) (by decide)]) (by decide)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
