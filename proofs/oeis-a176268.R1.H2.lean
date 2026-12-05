import OMAReductions.R_oeis_a176268_R1
import Mathlib

namespace OMA.R_oeis_a176268_R1

/-- Below `B ^ 6`, squares have bases below `B ^ 3`, and higher powers have bases
below `B ^ 2` and exponents below `6 * B`. -/
private lemma card_higher_prime_powers (B : ℕ) (A : Finset ℕ)
    (hA : ∀ y ∈ A, y < B ^ 6 ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ y = p ^ k) :
    A.card ≤ 7 * B ^ 3 := by
  let squares := (Finset.range (B ^ 3)).image (fun p => p ^ 2)
  let pairs := Finset.range (B ^ 2) ×ˢ Finset.range (6 * B)
  let higher := pairs.image (fun (p, k) => p ^ k)
  have hsubset : A ⊆ squares ∪ higher := by
    intro y hy
    obtain ⟨hy, p, k, hp, hk, rfl⟩ := hA y hy
    by_cases htwo : k = 2
    · subst k
      have hbase : p < B ^ 3 := by
        by_contra! h
        have hle : B ^ 6 ≤ p ^ 2 := by
          simpa only [← pow_mul] using Nat.pow_le_pow_left h 2
        exact (not_lt_of_ge hle) hy
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨p, Finset.mem_range.mpr hbase, rfl⟩)
    · have hbase : p < B ^ 2 := by
        by_contra! h
        have hle : B ^ 6 ≤ p ^ 3 := by
          simpa only [← pow_mul] using Nat.pow_le_pow_left h 3
        exact (not_lt_of_ge (hle.trans (Nat.pow_le_pow_right hp.pos (by omega)))) hy
      have hexponent : k < 6 * B := by
        by_contra! h
        have hlt : B ^ 6 < p ^ k := calc
          B ^ 6 < (2 ^ B) ^ 6 := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide)
          _ = 2 ^ (6 * B) := by rw [← pow_mul, Nat.mul_comm B 6]
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
          _ ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        exact (not_lt_of_ge hlt.le) hy
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(p, k), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hbase, Finset.mem_range.mpr hexponent⟩, rfl⟩)
  have hsquares : squares.card ≤ B ^ 3 :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have hhigher : higher.card ≤ B ^ 2 * (6 * B) := by
    calc
      higher.card ≤ pairs.card := Finset.card_image_le
      _ = B ^ 2 * (6 * B) := by simp [pairs]
  calc
    A.card ≤ (squares ∪ higher).card := Finset.card_le_card hsubset
    _ ≤ squares.card + higher.card := Finset.card_union_le _ _
    _ ≤ B ^ 3 + B ^ 2 * (6 * B) := Nat.add_le_add hsquares hhigher
    _ = 7 * B ^ 3 := by ring

end OMA.R_oeis_a176268_R1

theorem OMA.solution : OMA.R_oeis_a176268_R1.H2 := by
  intro C
  let d := 2 * (C + 1)
  let K := 7 * d ^ 3
  refine ⟨K ^ 2, ?_⟩
  intro t ht A hA
  let s := t.sqrt
  let B := d * s
  have hKs : K ≤ s := Nat.le_sqrt'.mpr ht
  have hK : 0 < K := by dsimp [K, d]; positivity
  have hs : 1 ≤ s := hK.trans_le hKs
  have ht_upper : t < (2 * s) ^ 2 :=
    Nat.sqrt_lt'.mp (show s < 2 * s by omega)
  have hC : C ≤ (C + 1) ^ 6 := calc
    C ≤ (C + 1) ^ 1 := by simp
    _ ≤ (C + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have hscale : C * t ^ 3 < B ^ 6 := calc
    C * t ^ 3 ≤ (C + 1) ^ 6 * t ^ 3 := Nat.mul_le_mul_right _ hC
    _ < (C + 1) ^ 6 * ((2 * s) ^ 2) ^ 3 :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left ht_upper (by decide)) (by positivity)
    _ = B ^ 6 := by dsimp [B, d]; ring
  calc
    A.card ≤ 7 * B ^ 3 := OMA.R_oeis_a176268_R1.card_higher_prime_powers B A (by
      intro y hy
      obtain ⟨hy, hpower⟩ := hA y hy
      exact ⟨hy.trans_lt hscale, hpower⟩)
    _ = K * s ^ 3 := by dsimp [B, K]; ring
    _ ≤ s * s ^ 3 := Nat.mul_le_mul_right _ hKs
    _ = (s ^ 2) ^ 2 := by ring
    _ ≤ t ^ 2 := Nat.pow_le_pow_left (Nat.sqrt_le' t) 2
