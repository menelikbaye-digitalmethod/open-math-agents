import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1

/-! Factor the cofactor equation and count the disjoint contributions to its support. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1_H2_R1

/-- Bound the number of distinct primes of the binary factor on admissible parameters. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ a d : ℕ, Odd d →
    let b := 2 * 2 ^ a + 1
    let m := d * b / 3
    3 ∣ d * b → m.Coprime 6 →
    (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 →
    (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) = d * 2 ^ a →
    b.primeFactors.card ≤ B

/-- For bounded binary support, bound the primes supplied by the odd multiplier. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ C : ℕ, ∀ a d : ℕ, Odd d →
    let b := 2 * 2 ^ a + 1
    let m := d * b / 3
    b.primeFactors.card ≤ B → 3 ∣ d * b → m.Coprime 6 →
    (m.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (m.factorization p))).card ≤ 1 →
    (∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)) = d * 2 ^ a →
    (d.primeFactors \ b.primeFactors).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1.H2 := by
  rintro ⟨B, hB⟩ h
  obtain ⟨C, hC⟩ := h B
  refine ⟨C + B, ?_⟩
  intro m hm hf
  dsimp only
  intro he
  let S := ∏ p ∈ m.primeFactors, (p ^ m.factorization p + 1)
  let a := padicValNat 2 S
  let d := S / 2 ^ a
  let b := 2 * 2 ^ a + 1
  have hs : 0 < S := Finset.prod_pos fun _ _ => Nat.succ_pos _
  have hd : d * 2 ^ a = S := Nat.div_mul_cancel pow_padicValNat_dvd
  have ho : Odd d := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    intro hh
    have hh' : 2 ^ (a + 1) ∣ S := by
      rw [← hd, pow_succ, Nat.mul_comm d, Nat.mul_dvd_mul_iff_left (by positivity)]
      exact hh
    exact (Nat.not_succ_le_self a) ((padicValNat_dvd_iff_le hs.ne').mp hh')
  change 3 * m = 2 * S + d at he
  have hp : d * b = 3 * m := by dsimp [b]; rw [he, ← hd]; ring
  have heq : d * b / 3 = m := by simp [hp]
  have hdiv : 3 ∣ d * b := ⟨m, hp⟩
  have hb := hB a d ho
  have hc := hC a d ho
  dsimp only at hb hc
  change d * b / 3 = m at heq
  have heq2 : d * (2 * 2 ^ a + 1) / 3 = m := heq
  rw [heq2] at hb hc
  have hb' : b.primeFactors.card ≤ B := hb hdiv hm hf hd.symm
  have hc' := hc hb' hdiv hm hf hd.symm
  have hdn : d ≠ 0 := by intro hz; simp [hz] at ho
  have hbn : b ≠ 0 := Nat.succ_ne_zero _
  have hsub := Nat.primeFactors_mono (show m ∣ d * b by rw [hp]; exact dvd_mul_left _ _)
    (Nat.mul_ne_zero hdn hbn)
  rw [Nat.primeFactors_mul hdn hbn] at hsub
  calc
    _ ≤ (d.primeFactors ∪ b.primeFactors).card := Finset.card_le_card hsub
    _ = (d.primeFactors \ b.primeFactors).card + b.primeFactors.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    _ ≤ _ := Nat.add_le_add hc' hb'

end OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R1_H2_R1
