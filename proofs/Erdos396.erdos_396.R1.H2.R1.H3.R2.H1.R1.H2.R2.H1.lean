import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R2.H1
-- Credit: @AllInStride

open Finset OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2

namespace DeficientCofactorBound

def W (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, m => (if p ≤ 2 * (m % p) then 1 else 3) * W p k (m / p)

def H (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (if p ≤ 2 * (m % p) then 1 else 0) + H p k (m / p)

lemma pow_three_eq_mul_W (p k m : ℕ) : 3 ^ H p k m * W p k m = 3 ^ k := by
  induction k generalizing m with
  | zero => simp [H, W]
  | succ k ih =>
    simp only [H, W]
    by_cases h : p ≤ 2 * (m % p)
    · rw [if_pos h, if_pos h, pow_add, pow_one, one_mul, mul_assoc, ih (m / p), pow_succ']
    · rw [if_neg h, if_neg h, zero_add]
      calc 3 ^ H p k (m / p) * (3 * W p k (m / p))
        _ = 3 * (3 ^ H p k (m / p) * W p k (m / p)) := by ring
        _ = 3 ^ (k + 1) := by rw [ih (m / p), pow_succ']

lemma H_le_cb {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (k m : ℕ) :
    H p k m ≤ m.centralBinom.factorization p := by
  induction k generalizing m with
  | zero => simp [H]
  | succ k ih =>
    simp only [H]
    have hsh := centralBinom_factorization_short_shift hp (by omega)
      (dvd_mul_right p (m / p)) (Nat.mod_lt m hp.pos)
    rw [Nat.div_add_mod, scale_central hp] at hsh
    have hge : (if p ≤ 2 * (m % p) then 1 else 0) ≤
        if p ≤ 2 * (m % p) then (2 * (p * (m / p)) + p).factorization p else 0 := by
      split_ifs with h
      · have hd : p ∣ 2 * (p * (m / p)) + p := ⟨2 * (m / p) + 1, by ring⟩
        exact (hp.dvd_iff_one_le_factorization (by omega)).mp hd
      · rfl
    have := ih (m / p)
    omega

lemma sum_digit_weights {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    (∑ d ∈ range p, if p ≤ 2 * d then 1 else 3) = 2 * p + 1 := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hsplit : (∑ d ∈ range p, if p ≤ 2 * d then (1 : ℕ) else 3) =
      ∑ d ∈ range p, (1 + 2 * (if d < (p + 1) / 2 then 1 else 0)) :=
    sum_congr rfl fun d _ => by
      by_cases hd : p ≤ 2 * d
      · rw [if_pos hd, if_neg (by omega)]
      · rw [if_neg hd, if_pos (by omega)]
  rw [hsplit, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← mul_sum, ← card_filter]
  have hsub : ((range p).filter fun d => d < (p + 1) / 2) = range ((p + 1) / 2) := by
    ext d; simp only [mem_filter, mem_range]; omega
  rw [hsub, card_range]
  omega

lemma sum_range_mul (p Q : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ range (p * Q), f m) = ∑ q ∈ range Q, ∑ d ∈ range p, f (p * q + d) := by
  induction Q with
  | zero => simp
  | succ Q ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma sum_W_range {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) (k : ℕ) :
    (∑ m ∈ range (p ^ k), W p k m) = (2 * p + 1) ^ k := by
  induction k with
  | zero => simp [W]
  | succ k ih =>
    rw [pow_succ', sum_range_mul p (p ^ k)]
    have hinner : ∀ q ∈ range (p ^ k),
        (∑ d ∈ range p, W p (k + 1) (p * q + d)) = (2 * p + 1) * W p k q := fun q _ => by
      have hcongr : (∑ d ∈ range p, W p (k + 1) (p * q + d)) =
          ∑ d ∈ range p, (if p ≤ 2 * d then 1 else 3) * W p k q :=
        sum_congr rfl fun d hd => by
          have hd' := mem_range.mp hd
          simp only [W, Nat.mul_add_mod, Nat.mod_eq_of_lt hd',
            Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hd', add_zero]
      rw [hcongr, ← sum_mul, sum_digit_weights hp hp19]
    rw [sum_congr rfl hinner, ← mul_sum, ih, pow_succ']

lemma scale_pow_central {p : ℕ} (hp : p.Prime) (v m : ℕ) :
    (p ^ v * m).centralBinom.factorization p = m.centralBinom.factorization p := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ', mul_assoc, scale_central hp, ih]

lemma bad_v_card_bound {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) {r v : ℕ}
    (hv1 : 1 ≤ v) (hvr : v < r) :
    2 ^ r * (((range (p ^ r)).filter fun q =>
        q.factorization p = v ∧ q.centralBinom.factorization p < v).card) ≤
      2 ^ (r - v) * (p - 1) ^ r := by
  let S := (range (p ^ r)).filter fun q =>
    q.factorization p = v ∧ q.centralBinom.factorization p < v
  let M := (range (p ^ (r - v))).filter fun m => H p (r - v) m < v
  have hSM : S.card ≤ M.card := by
    apply card_le_card_of_injOn (fun q => q / p ^ v)
    · intro q hq
      obtain ⟨hqr, hfv, hcb⟩ := mem_filter.mp hq
      have hq0 : q ≠ 0 := by rintro rfl; simp at hfv; omega
      have hmul := Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization hq0).mpr hfv.ge)
      have hlt : q / p ^ v < p ^ (r - v) := by
        have hmlt : p ^ v * (q / p ^ v) < p ^ v * p ^ (r - v) := by
          rw [hmul, ← pow_add, Nat.add_sub_of_le hvr.le]; exact mem_range.mp hqr
        exact Nat.lt_of_mul_lt_mul_left hmlt
      have hle := H_le_cb hp hp19 (r - v) (q / p ^ v)
      have hsc := scale_pow_central hp v (q / p ^ v)
      rw [hmul] at hsc
      exact mem_filter.mpr ⟨mem_range.mpr hlt, by dsimp; omega⟩
    · intro a ha b hb heq
      obtain ⟨_, hfva, _⟩ := mem_filter.mp ha
      obtain ⟨_, hfvb, _⟩ := mem_filter.mp hb
      have ha0 : a ≠ 0 := by rintro rfl; simp at hfva; omega
      have hb0 : b ≠ 0 := by rintro rfl; simp at hfvb; omega
      dsimp at heq
      rw [← Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization ha0).mpr hfva.ge),
          ← Nat.mul_div_cancel' ((hp.pow_dvd_iff_le_factorization hb0).mpr hfvb.ge), heq]
  have hMW : 3 ^ (r - v) * M.card ≤ 3 ^ (v - 1) * (2 * p + 1) ^ (r - v) := by
    calc 3 ^ (r - v) * M.card
      _ = ∑ _m ∈ M, 3 ^ (r - v) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ m ∈ M, 3 ^ (v - 1) * W p (r - v) m := sum_le_sum fun m hm => by
          rw [← pow_three_eq_mul_W p (r - v) m]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
            (by have := (mem_filter.mp hm).2; omega))
      _ ≤ ∑ m ∈ range (p ^ (r - v)), 3 ^ (v - 1) * W p (r - v) m :=
          sum_le_sum_of_subset (filter_subset _ _)
      _ = 3 ^ (v - 1) * (2 * p + 1) ^ (r - v) := by rw [← mul_sum, sum_W_range hp hp19]
  have hM_bound : M.card ≤ 3 ^ (v - 1) * (p - 1) ^ (r - v) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 3 ^ (r - v))
    calc 3 ^ (r - v) * M.card
      _ ≤ 3 ^ (v - 1) * (3 * (p - 1)) ^ (r - v) :=
          hMW.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = 3 ^ (r - v) * (3 ^ (v - 1) * (p - 1) ^ (r - v)) := by rw [mul_pow]; ring
  have h6v : 2 ^ v * 3 ^ (v - 1) ≤ (p - 1) ^ v := by
    calc 2 ^ v * 3 ^ (v - 1)
      _ ≤ 2 ^ v * 3 ^ v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 6 ^ v := (mul_pow 2 3 v).symm
      _ ≤ (p - 1) ^ v := Nat.pow_le_pow_left (by omega) v
  have h2r : 2 ^ r = 2 ^ (r - v) * 2 ^ v := by rw [← pow_add, Nat.sub_add_cancel hvr.le]
  calc 2 ^ r * S.card
    _ ≤ 2 ^ r * (3 ^ (v - 1) * (p - 1) ^ (r - v)) :=
        Nat.mul_le_mul_left _ (hSM.trans hM_bound)
    _ = 2 ^ (r - v) * ((2 ^ v * 3 ^ (v - 1)) * (p - 1) ^ (r - v)) := by rw [h2r]; ring
    _ ≤ 2 ^ (r - v) * ((p - 1) ^ v * (p - 1) ^ (r - v)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h6v)
    _ = 2 ^ (r - v) * (p - 1) ^ r := by
        rw [← pow_add, Nat.add_comm v (r - v), Nat.sub_add_cancel hvr.le]

lemma geom_two_aux (d : ℕ) :
    (∑ v ∈ Ico 1 (d + 1), 2 ^ (d + 1 - v)) + 2 = 2 ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_Ico_succ_top (by omega : 1 ≤ d + 1)]
    have hcongr : (∑ v ∈ Ico 1 (d + 1), 2 ^ (d + 2 - v)) =
        ∑ v ∈ Ico 1 (d + 1), 2 * 2 ^ (d + 1 - v) :=
      sum_congr rfl fun v hv => by
        have := (mem_Ico.mp hv).2
        rw [show d + 2 - v = (d + 1 - v) + 1 by omega, pow_succ']
    rw [hcongr, ← mul_sum, show d + 2 - (d + 1) = 1 by omega, pow_one]
    calc 2 * (∑ v ∈ Ico 1 (d + 1), 2 ^ (d + 1 - v)) + 2 + 2
      _ = 2 * ((∑ v ∈ Ico 1 (d + 1), 2 ^ (d + 1 - v)) + 2) := by ring
      _ = 2 ^ (d + 2) := by rw [ih]; ring

end DeficientCofactorBound

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2.H1 := by
  intro p hp hp19 r
  let S (v : ℕ) := (range (p ^ r)).filter fun q =>
    q.factorization p = v ∧ q.centralBinom.factorization p < v
  have hsub : ((range (p ^ r)).filter fun q =>
      q.centralBinom.factorization p < q.factorization p) ⊆ (Ico 1 r).biUnion S := by
    intro q hq
    obtain ⟨hqr, hlt⟩ := mem_filter.mp hq
    have hqr' := mem_range.mp hqr
    have hq0 : q ≠ 0 := by rintro rfl; simp at hlt
    have hvr : q.factorization p < r := by
      by_contra hge
      have hdvd := (hp.pow_dvd_iff_le_factorization hq0).mpr (Nat.le_of_not_lt hge)
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hdvd
      omega
    exact mem_biUnion.mpr ⟨q.factorization p, mem_Ico.mpr ⟨by omega, hvr⟩,
      mem_filter.mpr ⟨hqr, rfl, hlt⟩⟩
  have hgeom : (∑ v ∈ Ico 1 r, 2 ^ (r - v)) ≤ 2 ^ r := by
    rcases r with _ | d
    · simp
    · have := DeficientCofactorBound.geom_two_aux d; omega
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2 ^ r)
  calc 2 ^ r * ((range (p ^ r)).filter fun q =>
        q.centralBinom.factorization p < q.factorization p).card
    _ ≤ 2 ^ r * ∑ v ∈ Ico 1 r, (S v).card :=
        Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ v ∈ Ico 1 r, 2 ^ r * (S v).card := mul_sum ..
    _ ≤ ∑ v ∈ Ico 1 r, 2 ^ (r - v) * (p - 1) ^ r := sum_le_sum fun v hv =>
        DeficientCofactorBound.bad_v_card_bound hp hp19 (mem_Ico.mp hv).1 (mem_Ico.mp hv).2
    _ = (∑ v ∈ Ico 1 r, 2 ^ (r - v)) * (p - 1) ^ r := (sum_mul ..).symm
    _ ≤ 2 ^ r * (2 * (p - 1) ^ r) :=
        (Nat.mul_le_mul_right _ hgeom).trans
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide)))
