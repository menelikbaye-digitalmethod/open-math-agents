import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2
import Mathlib.Algebra.Order.Ring.Pow

/-!
Count residues by separating the low digits that determine the falling factorial
valuation from the higher digits that can supply carries.
-/

open Finset OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2

private theorem full_carry_block {p : ℕ} (hp : p.Prime) (b : ℕ) :
    b ≤ (p ^ b - 1).centralBinom.factorization p := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    have hp2 := hp.two_le
    have hpow : 0 < p ^ b := pow_pos hp.pos _
    have decomp : p ^ (b + 1) = p * (p ^ b - 1) + p := by
      calc p ^ (b + 1) = p * p ^ b := pow_succ' _ _
           _ = p * ((p ^ b - 1) + 1) := by rw [Nat.sub_add_cancel hpow]
           _ = _ := by ring
    have h : p ^ (b + 1) - 1 = p * (p ^ b - 1) + (p - 1) := by omega
    rw [h, central_digit hp _ (r := p - 1) (by omega), if_pos (by omega)]
    omega

private theorem block_coordinates_injective (d : ℕ) :
    Function.Injective (fun n : ℕ => (n / d, n % d)) := by
  intro x y h
  simpa only [Nat.div_add_mod] using congrArg (fun z : ℕ × ℕ => d * z.1 + z.2) h

private noncomputable def fewCarries (p b N : ℕ) : Finset ℕ :=
  (range N).filter fun n => n.centralBinom.factorization p < b

/-- Each block of b maximal digits supplies at least b carries when doubled. -/
private theorem count_few_carries {p : ℕ} (hp : p.Prime) (b k : ℕ) :
    (fewCarries p b ((p ^ b) ^ k)).card ≤ (p ^ b - 1) ^ k := by
  let Q := p ^ b
  have hQ : 0 < Q := pow_pos hp.pos _
  induction k with
  | zero =>
    simpa [fewCarries] using
      (card_le_card (filter_subset (fun n : ℕ => n.centralBinom.factorization p < b) (range 1)))
  | succ k ih =>
    change (fewCarries p b (Q ^ (k + 1))).card ≤ (Q - 1) ^ (k + 1)
    calc
      _ ≤ ((fewCarries p b (Q ^ k)) ×ˢ range (Q - 1)).card := by
        apply card_le_card_of_injOn (fun n : ℕ => (n / Q, n % Q)) _ (block_coordinates_injective Q).injOn
        intro n hn
        obtain ⟨hn, hv⟩ := mem_filter.mp hn
        have hquot : n / Q < Q ^ k := (Nat.div_lt_iff_lt_mul hQ).2 (by
          simpa only [mem_range, pow_succ] using hn)
        have hrem := Nat.mod_lt n hQ
        have split := central_chunk hp b (n / Q) (r := n % Q) hrem
        change (Q * (n / Q) + n % Q).centralBinom.factorization p = _ at split
        rw [Nat.div_add_mod] at split
        have upper : (n / Q).centralBinom.factorization p < b := by omega
        refine mk_mem_product (mem_filter.mpr ⟨mem_range.mpr hquot, upper⟩) (mem_range.mpr ?_)
        by_contra! hlarge
        have eq : n % Q = Q - 1 := by omega
        have hfull : b ≤ (n % Q).centralBinom.factorization p := by
          rw [eq]
          exact full_carry_block hp b
        omega
      _ ≤ _ := by
        rw [card_product, card_range, pow_succ]
        exact Nat.mul_le_mul_right _ ih

private theorem thin_power (D m : ℕ) (hD : 0 < D) : ∃ k : ℕ, m * (D - 1) ^ k ≤ D ^ k := by
  let t := m * (D - 1)
  refine ⟨t + 1, ?_⟩
  have h := pow_add_mul_le_add_pow (a := D - 1) (b := 1) (Nat.zero_le _) (Nat.zero_le _) (t + 1)
  simp only [Nat.cast_id, Nat.add_sub_cancel, mul_one, Nat.sub_add_cancel hD] at h
  calc m * (D - 1) ^ (t + 1) = t * (D - 1) ^ t := by
         rw [pow_succ]
         dsimp [t]
         ring
       _ ≤ (t + 1) * (D - 1) ^ t := Nat.mul_le_mul_right _ (Nat.le_succ _)
       _ ≤ _ := by omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2.H2 := by
  intro p hp L c hL hc
  let d := 2 * c * L
  let D := p ^ d
  have hwide : 2 * c * L ≤ D := (Nat.lt_pow_self hp.one_lt).le
  have hD : 0 < D := pow_pos hp.pos _
  have hLD : L ≤ D := le_trans (by simpa using Nat.mul_le_mul_right L (show 1 ≤ 2 * c by omega)) hwide
  let b := (range D).sup (fun r => (r.descFactorial L).factorization p)
  let Q := p ^ b
  obtain ⟨k, hthin⟩ := thin_power Q (2 * c) (pow_pos hp.pos b)
  refine ⟨d + b * k, ?_, ?_⟩
  · exact hLD.trans (Nat.pow_le_pow_right hp.pos (by omega))
  rw [pow_add, pow_mul p b k]
  change c * ((range (D * Q ^ k)).filter (fun r => r < L ∨
    r.centralBinom.factorization p < (r.descFactorial L).factorization p)).card ≤ D * Q ^ k
  let bad := (range (D * Q ^ k)).filter (fun r => r < L ∨
    r.centralBinom.factorization p < (r.descFactorial L).factorization p)
  let boundary := range (Q ^ k) ×ˢ range L
  let interior := fewCarries p b (Q ^ k) ×ˢ range D
  have cover : bad.card ≤ (boundary ∪ interior).card := by
    apply card_le_card_of_injOn (fun n : ℕ => (n / D, n % D)) _ (block_coordinates_injective D).injOn
    intro n hn
    obtain ⟨hn, hbad⟩ := mem_filter.mp hn
    have hquot : n / D < Q ^ k := (Nat.div_lt_iff_lt_mul hD).2 (by
      simpa only [mem_range, Nat.mul_comm D] using hn)
    have hrem := Nat.mod_lt n hD
    by_cases hlo : n % D < L
    · exact mem_union_left _ (mem_product.mpr ⟨mem_range.mpr hquot, mem_range.mpr hlo⟩)
    apply mem_union_right
    refine mk_mem_product (mem_filter.mpr ⟨mem_range.mpr hquot, ?_⟩) (mem_range.mpr hrem)
    have bound : ((n % D).descFactorial L).factorization p ≤ b := le_sup (f := fun r : ℕ =>
      (r.descFactorial L).factorization p) (mem_range.mpr hrem)
    have stable := stable_block hp (le_of_not_gt hlo) (h := d) hrem (n / D)
    have split := central_chunk hp d (n / D) (r := n % D) hrem
    change (D * (n / D) + n % D).centralBinom.factorization p = _ at split
    change ((D * (n / D) + n % D).descFactorial L).factorization p = _ at stable
    rw [Nat.div_add_mod] at stable split
    have := Nat.mod_le n D
    omega
  have card_bound : bad.card ≤ Q ^ k * L + (Q - 1) ^ k * D := by
    calc bad.card ≤ boundary.card + interior.card := cover.trans (card_union_le _ _)
         _ ≤ _ := by
           dsimp only [boundary, interior]
           rw [card_product, card_product, card_range, card_range, card_range]
           exact Nat.add_le_add_left (Nat.mul_le_mul_right D (count_few_carries hp b k)) _
  calc c * bad.card ≤ c * (Q ^ k * L + (Q - 1) ^ k * D) := Nat.mul_le_mul_left c card_bound
       _ ≤ D * Q ^ k := by
         nlinarith only [Nat.mul_le_mul_right (Q ^ k) hwide, Nat.mul_le_mul_right D hthin]
