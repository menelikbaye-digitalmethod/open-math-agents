import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R2_H2_R1

/-! Count lower-half-digit cofactors prime by prime. Legendre's formula
allows the resulting prime powers to be bounded together by a factorial. -/

open Finset

namespace OMA.LongCofactors

-- Peel off r low digits, keeping an unrestricted quotient at the top.
def digitCover (p : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, n => range (n + 1)
  | r + 1, n =>
    ((digitCover p r (n / p)) ×ˢ range ((p + 1) / 2)).image
      (fun a => p * a.1 + a.2)

lemma mem_digitCover (p r n q : ℕ) (hq : q ≤ n)
    (hd : ∀ j : ℕ, 2 * (q / p ^ j % p) < p) : q ∈ digitCover p r n := by
  induction r generalizing n q with
  | zero => exact mem_range.mpr (by omega)
  | succ r ih =>
    apply mem_image.mpr
    refine ⟨(q / p, q % p), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · apply ih (n / p) (q / p) (Nat.div_le_div_right hq)
      intro j
      simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hd (j + 1)
    · apply mem_range.mpr
      have h : 2 * (q % p) < p := by simpa using hd 0
      omega
    · exact (Nat.add_comm _ _).trans (Nat.mod_add_div q p)

lemma card_digitCover (p r n : ℕ) :
    (digitCover p r n).card ≤ (n / p ^ r + 1) * ((p + 1) / 2) ^ r := by
  induction r generalizing n with
  | zero => simp [digitCover]
  | succ r ih =>
    unfold digitCover
    apply card_image_le.trans
    rw [card_product, card_range]
    calc
      _ ≤ (n / p / p ^ r + 1) * ((p + 1) / 2) ^ r * ((p + 1) / 2) :=
        Nat.mul_le_mul_right _ (ih _)
      _ = _ := by rw [Nat.div_div_eq_div_mul, ← pow_succ', pow_succ ((p + 1) / 2), mul_assoc]

-- The quadratic factor pays both for rounding the last block and for the
-- exponent relating p to the overall size of the interval.
lemma digit_decay (p h : ℕ) (hh : 3 * h ≤ 2 * p) (r : ℕ) :
    (r + 5) ^ 2 * h ^ r ≤ 25 * p ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step : (r + 6) ^ 2 * h ≤ (r + 5) ^ 2 * p := by
      have a : 2 * (r + 6) ^ 2 ≤ 3 * (r + 5) ^ 2 := calc
        _ ≤ 2 * (r + 6) ^ 2 + (r ^ 2 + 6 * r + 3) := Nat.le_add_right _ _
        _ = _ := by ring
      have b := Nat.mul_le_mul_right h a
      have c := Nat.mul_le_mul_left ((r + 5) ^ 2) hh
      nlinarith only [b, c]
    calc
      _ = ((r + 6) ^ 2 * h) * h ^ r := by rw [pow_succ h]; ring
      _ ≤ ((r + 5) ^ 2 * p) * h ^ r := Nat.mul_le_mul_right _ step
      _ = ((r + 5) ^ 2 * h ^ r) * p := by ring
      _ ≤ (25 * p ^ r) * p := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ p, mul_assoc]

lemma cofactor_bound (p u C r : ℕ) (hp : 2 ≤ p) (hu : p ^ r ≤ u)
    (hr : 50 * C ≤ r + 5) :
    (r + 2) * C * (digitCover p r u).card ≤ u := by
  let h := (p + 1) / 2
  have decay := digit_decay p h (by dsimp [h]; omega) r
  have a : 25 * (2 * ((r + 2) * C)) ≤ (r + 5) ^ 2 := by
    calc
      _ = (r + 2) * (50 * C) := by ring
      _ ≤ (r + 5) * (r + 5) := Nat.mul_le_mul (by omega) hr
      _ = _ := by ring
  have rate : 2 * ((r + 2) * C) * h ^ r ≤ p ^ r := by
    have b := (Nat.mul_le_mul_right (h ^ r) a).trans decay
    nlinarith only [b]
  have blocks : (u / p ^ r + 1) * p ^ r ≤ 2 * u := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self u (p ^ r)
    omega
  have total : 2 * ((r + 2) * C * (digitCover p r u).card) ≤ 2 * u := calc
    _ ≤ 2 * ((r + 2) * C * ((u / p ^ r + 1) * h ^ r)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (card_digitCover p r u))
    _ = (u / p ^ r + 1) * (2 * ((r + 2) * C) * h ^ r) := by ring
    _ ≤ (u / p ^ r + 1) * p ^ r := Nat.mul_le_mul_left _ rate
    _ ≤ _ := blocks
  omega

lemma factorial_budget (n : ℕ) (P : Finset ℕ) (f : ℕ → ℕ) (hn : 1 < n)
    (hP : P ⊆ n.factorial.primeFactors)
    (hf : ∀ p ∈ P, n ^ f p ≤ p ^ (n / p)) :
    ∑ p ∈ P, f p ≤ n := by
  have each (p : ℕ) (hp : p ∈ P) : n ^ f p ≤ p ^ (n.factorial.factorization p) := by
    have hprime := Nat.prime_of_mem_primeFactors (hP hp)
    apply (hf p hp).trans
    apply Nat.pow_le_pow_right hprime.pos
    rw [Nat.factorization_factorial hprime (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa only [pow_one] using
      (single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
        (mem_Ico.mpr ⟨le_rfl, by omega⟩ : 1 ∈ Ico 1 (Nat.log p n + 2)))
  apply (Nat.pow_le_pow_iff_right hn).mp
  calc
    _ = ∏ p ∈ P, n ^ f p := (prod_pow_eq_pow_sum P f n).symm
    _ ≤ ∏ p ∈ P, p ^ (n.factorial.factorization p) := prod_le_prod' each
    _ ≤ ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) := by
      apply prod_le_prod_of_subset_of_one_le' hP
      intro p hp _
      exact Nat.one_le_pow _ _ (Nat.pos_of_mem_primeFactors hp)
    _ = n.factorial := (Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero).symm
    _ ≤ _ := Nat.factorial_le_pow n

end OMA.LongCofactors

open OMA.LongCofactors

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R2_H2_R1.H1 := by
  classical
  intro M B hB
  let C := M * B
  refine ⟨50 * C + 2, ?_⟩
  intro s hs
  refine ⟨2, ?_⟩
  intro T hT
  by_cases hM : M = 0
  · simp [hM]
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM
  let n := M * T
  have hn : 1 < n := lt_of_lt_of_le (by omega : 1 < T) (Nat.le_mul_of_pos_left T hMpos)
  let P := n.factorial.primeFactors.filter (fun p => p ^ s ≤ n)
  let r (p : ℕ) := Nat.log p (n / p)
  let Q (p : ℕ) := digitCover p (r p) (n / p)
  let F (p : ℕ) := (Q p).image (p * ·)
  have inc : P ⊆ n.factorial.primeFactors := filter_subset _ _
  have cost (p : ℕ) (hp : p ∈ P) : n ^ (C * (Q p).card) ≤ p ^ (n / p) := by
    have hprime := Nat.prime_of_mem_primeFactors (inc hp)
    have hps := (mem_filter.mp hp).2
    change p ^ s ≤ n at hps
    have hslog := Nat.le_log_of_pow_le hprime.one_lt hps
    have hr : 50 * C ≤ r p + 5 := by
      dsimp [r]
      rw [Nat.log_div_base]
      omega
    have hpN : p ≤ n := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right hprime.pos (by omega)
        _ ≤ n := hps
    have hu : 0 < n / p := (Nat.div_pos hpN hprime.pos)
    have hcost := cofactor_bound p (n / p) C (r p) hprime.two_le
      (Nat.pow_log_le_self p hu.ne') hr
    have htop : n ≤ p ^ (r p + 2) := by
      have h := Nat.lt_pow_succ_log_self hprime.one_lt (n / p)
      change n / p < p ^ (r p + 1) at h
      have e := (Nat.div_lt_iff_lt_mul hprime.pos).mp h
      exact (by simpa only [pow_succ p (r p + 1)] using e.le)
    calc
      _ ≤ (p ^ (r p + 2)) ^ (C * (Q p).card) := Nat.pow_le_pow_left htop _
      _ = p ^ ((r p + 2) * C * (Q p).card) := by
        rw [← pow_mul, ← Nat.mul_assoc (r p + 2) C (Q p).card]
      _ ≤ _ := Nat.pow_le_pow_right hprime.pos hcost
  have bound := factorial_budget n P (fun p => C * (Q p).card) hn inc cost
  rw [← mul_sum] at bound
  generalize hA : ((range (M * T)).filter fun x => ∃ p q : ℕ, p.Prime ∧ 2 ^ s < p ∧
    p ^ s ≤ M * T ∧ x = p * q ∧ ∀ j : ℕ, 2 * (q / p ^ j % p) < p) = A
  have cover : A ⊆ P.biUnion F := by
    intro x hx
    rw [← hA] at hx
    obtain ⟨hx, p, q, hp, _, hps, rfl, hd⟩ := mem_filter.mp hx
    have hxlt : p * q < n := mem_range.mp hx
    have hpN : p ≤ n := by
      calc
        p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ s := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ n := hps
    apply mem_biUnion.mpr
    refine ⟨p, mem_filter.mpr ⟨hp.mem_primeFactors (Nat.dvd_factorial hp.pos hpN)
      n.factorial_ne_zero, hps⟩, mem_image.mpr ⟨q, ?_, rfl⟩⟩
    apply mem_digitCover _ _ _ _ _ hd
    exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hxlt.le)
  have hcard : A.card ≤ ∑ p ∈ P, (Q p).card :=
    (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum fun p _ => card_image_le))
  have hh := (Nat.mul_le_mul_left C hcard).trans bound
  apply (Nat.le_div_iff_mul_le hB).mpr
  refine Nat.le_of_mul_le_mul_left ?_ hMpos
  simpa [C, n, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hh
