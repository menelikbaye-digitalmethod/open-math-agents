import OMAReductions.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R3

-- Adapted from the accepted proof of Erdos396.erdos_396.R4.H2.R3.H2.R1.H1.R1.H1 and its sieve lemmas.
namespace SmallPrimeSieve396

open Finset

open scoped Classical

lemma digit_box {p : ℕ} (hp : 2 ≤ p) (b d k : ℕ) :
    ((range (d * p ^ k)).filter (fun x => ∀ i < k, x / p ^ i % p < b)).card ≤ d * b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let V := (range (d * p ^ k)).filter (fun x => ∀ i < k, x / p ^ i % p < b)
    have h : ((range (d * p ^ (k + 1))).filter (fun x => ∀ i < k + 1, x / p ^ i % p < b)).card ≤
        (V ×ˢ range b).card := by
      apply card_le_card_of_injOn (fun x : ℕ => (x / p, x % p))
      · intro x hx
        obtain ⟨hr, hd⟩ := mem_filter.mp hx
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩,
          mem_range.mpr (by simpa using hd 0 (by omega))⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa [pow_succ, Nat.mul_assoc] using mem_range.mp hr
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd (i + 1) (by omega)
      · intro x _ y _ he
        have hq : x / p=y / p := congrArg Prod.fst he
        have hr : x % p=y % p := congrArg Prod.snd he
        rw [← Nat.mod_add_div x p, hr, hq, Nat.mod_add_div]
    calc
      _ ≤ _ := h
      _ = V.card * b := by simp
      _ ≤ (d * b ^ k) * b := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

private lemma digit_carry {p x i : ℕ} (hd : (p + 1) / 2 ≤ x / p ^ i % p) :
    p ^ (i + 1) ≤ 2 * (x % p ^ (i + 1)) := by
  have h : p ≤ 2 * (x / p ^ i % p) := by omega
  have hs := Nat.mul_le_mul_left (p ^ i) h
  rw [pow_succ, Nat.mod_mul]
  nlinarith only [hs, Nat.zero_le (x % p ^ i)]

private lemma two_digit_saving {p : ℕ} (hp : 2 ≤ p) : 2 * ((p + 1) / 2) ^ 2 ≤ p ^ 2 := by
  by_cases h : p = 2
  · subst p; decide
  have a : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have ha := Nat.pow_le_pow_left a 2
  nlinarith only [ha, Nat.zero_le (p ^ 2)]

private lemma one_base {p j N : ℕ} (hp : 2 ≤ p) (hN : p ^ (4 * j) ≤ N) :
    ∃ F : Finset ℕ, (2 ^ j) ^ 2 * F.card ≤ 2 * N ∧ ∀ m < N, p ∣ m → m ∉ F →
      ∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t) := by
  let b := (p + 1) / 2
  let k := 4 * j
  let d := N / p ^ k + 1
  let V := (range (d * p ^ k)).filter (fun x => ∀ i < k, x / p ^ i % p < b)
  refine ⟨V.image (fun x => p * x), ?_, ?_⟩
  · have hs := Nat.pow_le_pow_left (two_digit_saving hp) (2 * j)
    have gain : (2 ^ j) ^ 2 * b ^ k ≤ p ^ k := by
      simpa only [Nat.mul_pow, ← pow_mul, b, k, show j * 2 = 2 * j by omega,
        show 2 * (2 * j) = 4 * j by omega] using hs
    calc
      _ ≤ (2 ^ j) ^ 2 * (d * b ^ k) := Nat.mul_le_mul_left _ (card_image_le.trans (digit_box hp b d k))
      _ = d * ((2 ^ j) ^ 2 * b ^ k) := by ring
      _ ≤ d * p ^ k := Nat.mul_le_mul_left _ gain
      _ = N / p ^ k * p ^ k + p ^ k := by simp [d, Nat.add_mul]
      _ ≤ 2 * N := by have := Nat.div_mul_le_self N (p ^ k); change p ^ k ≤ N at hN; omega
  · intro m hm hd hout
    by_contra! bad
    apply hout
    refine mem_image.mpr ⟨m / p, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, Nat.mul_div_cancel' hd⟩
    · have hk : 0 < p ^ k := pow_pos (by omega) _
      exact (Nat.div_le_self ..).trans_lt (hm.trans (by
        have h := Nat.mod_lt N hk
        have he := Nat.mod_add_div N (p ^ k)
        dsimp [d]; rw [Nat.add_mul, one_mul, Nat.mul_comm (N / p ^ k)]; omega))
    · intro i _
      by_contra! h
      exact (bad (i + 1)).not_ge (digit_carry h)

/-- The exceptional density is at most 2/2^j, even though the number of
bases increases with j. No independence between different bases is used. -/
theorem small_prime_sieve : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R3.H1 := by
  intro j N hN
  let P := (Icc 1 (2 ^ j)).filter Nat.Prime
  have each (p) (hp : p ∈ P) : ∃ F : Finset ℕ, (2 ^ j) ^ 2 * F.card ≤ 2 * N ∧
      ∀ m < N, p ∣ m → m ∉ F → ∃ t : ℕ, p ^ t ≤ 2 * ((m / p) % p ^ t) :=
    one_base (mem_filter.mp hp).2.two_le
      ((Nat.pow_le_pow_left (mem_Icc.mp (mem_filter.mp hp).1).2 _).trans hN)
  let F := fun p => if hp : p ∈ P then (each p hp).choose else ∅

  refine ⟨P.biUnion F, ?_, ?_⟩
  · have hP : P.card ≤ 2 ^ j := (card_filter_le ..).trans (by simp [Nat.card_Icc])
    have bound : (2 ^ j) ^ 2 * (P.biUnion F).card ≤ 2 ^ j * (2 * N) := calc
      _ ≤ (2 ^ j) ^ 2 * ∑ p ∈ P, (F p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ p ∈ P, (2 ^ j) ^ 2 * (F p).card := Finset.mul_sum ..
      _ ≤ ∑ _p ∈ P, 2 * N := sum_le_sum (fun p hp => by simpa [F, hp] using (each p hp).choose_spec.1)
      _ = P.card * (2 * N) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hP
    rw [pow_two, Nat.mul_assoc] at bound
    exact Nat.le_of_mul_le_mul_left bound (by positivity)
  · intro m hm hclear p hp hle hd
    have hP : p ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩
    apply (each p hP).choose_spec.2 m hm hd
    intro h
    exact hclear (mem_biUnion.mpr ⟨p, hP, by simpa [F, hP] using h⟩)

end SmallPrimeSieve396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R3_H2_R1_H1_R3.H1 :=
  SmallPrimeSieve396.small_prime_sieve
