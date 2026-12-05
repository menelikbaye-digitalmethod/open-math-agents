import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R1
import Mathlib

open Finset Filter
open scoped Classical

private lemma two_dvd_centralBinom {m : ℕ} (hm : 1 ≤ m) : 2 ∣ m.centralBinom := by
  let t := Nat.log 2 m
  have hlow : 2 ^ t ≤ m := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hhigh : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
  let k := t + 1
  have hcarry : 2 ^ k ≤ 2 * (m % 2 ^ k) := by
    dsimp [k]
    rw [Nat.mod_eq_of_lt hhigh, pow_succ']
    omega
  have hk : k ≤ Nat.log 2 (2 * m) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by dsimp [k]; rw [pow_succ']; omega)
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' Nat.prime_two (Nat.lt_succ_self (Nat.log 2 (m + m))), card_pos]
  rw [two_mul] at hk
  exact ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [k]; omega, by omega⟩,
    by simpa [two_mul] using hcarry⟩⟩

private lemma high_digit {p x : ℕ} (hp : p.Prime) (i : ℕ)
    (hi : p ≤ 2 * ((x / p / p ^ i) % p)) : p ∣ x.centralBinom := by
  have dig : p ≤ 2 * ((x / p ^ (i + 1)) % p) := by simpa [Nat.div_div_eq_div_mul, pow_succ'] using hi
  let k := i + 1 + 1
  have carry : p ^ k ≤ 2 * (x % p ^ k) := by
    dsimp [k]
    rw [pow_succ p (i + 1), Nat.mod_mul]
    nlinarith only [Nat.mul_le_mul_left (p ^ (i + 1)) dig, Nat.zero_le (x % p ^ (i + 1))]
  have hk := Nat.le_log_of_pow_le hp.one_lt
    (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le x _)))
  apply Nat.dvd_of_factorization_pos
  apply Nat.ne_of_gt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (x + x))), card_pos]
  rw [two_mul] at hk
  exact ⟨k, mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [k]; omega, by omega⟩,
    by simpa [two_mul] using carry⟩⟩

private lemma digit_tail (X p j : ℕ) (hp : p.Prime) (hb : 3 ≤ p) (hj : 2 ≤ j) (hc : p ^ j ≤ X) :
    ((((Icc 1 X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card : ℕ) : ℝ) ≤
      (2 * (X : ℝ) / (p : ℝ)) * (2 / 3 : ℝ) ^ (j - 1) := by
  classical
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  let q := p ^ (s + 1)
  let top := X / q + 1
  have hc' : q ≤ X := hc
  let box : ℕ → Finset ℕ := Nat.rec (range top) fun _ prev =>
    ((range ((p + 1) / 2)) ×ˢ prev).image fun z => z.1 + p * z.2
  have box_size (a : ℕ) : (box a).card ≤ ((p + 1) / 2) ^ a * top := by
    induction a with
    | zero => simp [box]
    | succ a ih =>
      calc
        _ ≤ _ := card_image_le
        _ = _ := card_product _ _
        _ ≤ _ := Nat.mul_le_mul_left _ ih
        _ = _ := by simp [card_range, pow_succ']; ring
  have in_box (a n : ℕ) (ht : n / p ^ a < top)
      (low : ∀ k : ℕ, 2 * ((n / p ^ k) % p) < p) : n ∈ box a := by
    induction a generalizing n with
    | zero => simpa [box] using ht
    | succ a ih =>
      have h0 := low 0
      simp only [pow_zero, Nat.div_one] at h0
      apply mem_image.mpr
      refine ⟨(n % p, n / p), mem_product.mpr ⟨mem_range.mpr (by omega), ih (n / p) ?_ ?_⟩,
        Nat.mod_add_div ..⟩
      · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht
      · intro k
        simpa [Nat.div_div_eq_div_mul, pow_succ'] using low (k + 1)
  have hnat : ((Icc 1 X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom).card ≤
      ((p + 1) / 2) ^ s * top := by
    refine (card_le_card_of_injOn (t := box s) (fun x => x / p) ?_ ?_).trans (box_size s)
    · intro x hx
      obtain ⟨hr, _, hn⟩ := mem_filter.mp hx
      apply in_box
      · rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hr).2)
      · intro k
        exact lt_of_not_ge fun hk => hn (high_digit hp k hk)
    · intro x hx y hy eq
      have hx' := Nat.div_mul_cancel (mem_filter.mp hx).2.1
      have hy' := Nat.div_mul_cancel (mem_filter.mp hy).2.1
      change x / p = y / p at eq
      rw [eq] at hx'
      exact hx'.symm.trans hy'
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have htopN : top * q ≤ 2 * X := by
    dsimp [top]; rw [Nat.add_mul, one_mul]; linarith [Nat.div_mul_le_self X q]
  have htopR : (top : ℝ) * (p : ℝ) ^ (s + 1) ≤ 2 * (X : ℝ) := by exact_mod_cast htopN
  have hbaseN : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
  have hbase : (((p + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * p := by
    have : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast hbaseN
    linarith
  rw [Nat.succ_sub_one]
  calc
    _ ≤ (((p + 1) / 2 : ℕ) : ℝ) ^ s * (top : ℝ) := by exact_mod_cast hnat
    _ ≤ ((2 / 3 : ℝ) * p) ^ s * top := by gcongr
    _ = (top * (p : ℝ) ^ (s + 1)) * ((2 / 3 : ℝ) ^ s / p) := by
      rw [mul_pow, pow_succ]; field_simp
    _ ≤ (2 * (X : ℝ)) * ((2 / 3 : ℝ) ^ s / p) := by gcongr
    _ = _ := by ring

private lemma factorial_budget (N : ℕ) (P : Finset ℕ) (hP : P ⊆ N.factorial.primeFactors) :
    ∑ p ∈ P, ((N / p : ℕ) : ℝ) * Real.log p ≤ (N : ℝ) * Real.log N := by
  let f := N.factorial
  have each (p : ℕ) (hpP : p ∈ P) :
      ((N / p : ℕ) : ℝ) * Real.log p ≤ (f.factorization p : ℝ) * Real.log p := by
    have hp := Nat.prime_of_mem_primeFactors (hP hpP)
    have divBound : N / p ≤ f.factorization p := by
      rw [show f = N.factorial by rfl,
        Nat.factorization_factorial hp (show Nat.log p N < Nat.log p N + 2 by omega)]
      simpa using (single_le_sum (f := fun i => N / p ^ i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p N + 2) by simp))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast divBound)
      (Real.log_nonneg (by exact_mod_cast hp.one_le))
  have nz : f ≠ 0 := Nat.factorial_ne_zero _
  have prodEq : (f : ℝ) = ∏ p ∈ f.primeFactors, (p : ℝ) ^ (f.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization nz
  have logEq := congrArg Real.log prodEq
  rw [Real.log_prod (fun p hp => pow_ne_zero _
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))] at logEq
  simp only [Real.log_pow] at logEq
  calc
    _ ≤ _ := sum_le_sum each
    _ ≤ ∑ p ∈ f.primeFactors, (f.factorization p : ℝ) * Real.log p :=
      sum_le_sum_of_subset_of_nonneg hP (fun p hp _ =>
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
    _ = Real.log f := logEq.symm
    _ ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero nz)
      (by exact_mod_cast Nat.factorial_le_pow N)
    _ = _ := Real.log_pow ..

private lemma prime_shell (X j : ℕ) (hX : 2 ≤ X) (hj : 2 ≤ j) :
    ∑ p ∈ (range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ Nat.log p X = j),
      (1 : ℝ) / (p : ℝ) ≤ 4 := by
  classical
  let P := (range (X + 1)).filter (fun p => p.Prime ∧ 3 ≤ p ∧ Nat.log p X = j)
  change ∑ p ∈ P, (1 : ℝ) / p ≤ 4
  rcases P.eq_empty_or_nonempty with he | hP
  · simp [he]
  let Z := P.max' hP
  have mem {p : ℕ} (h : p ∈ P) := (mem_filter.mp h).2
  have hz := mem (P.max'_mem hP)
  have zpos : 0 < (Z : ℝ) := by exact_mod_cast hz.1.pos
  have lpos : 0 < Real.log Z := Real.log_pos (by exact_mod_cast hz.1.one_lt)
  have budget := factorial_budget Z P (fun p hp => Nat.mem_primeFactors.mpr
    ⟨(mem hp).1, Nat.dvd_factorial (mem hp).1.pos (P.le_max' p hp), Nat.factorial_ne_zero _⟩)
  have each (p : ℕ) (hp : p ∈ P) :
      (1 : ℝ) / p * (Z * Real.log Z) ≤ 4 * (((Z / p : ℕ) : ℝ) * Real.log p) := by
    obtain ⟨prime, _, hlog⟩ := mem hp
    have hpZ : p ≤ Z := P.le_max' p hp
    have sq : Z ≤ p ^ 2 := by
      apply (Nat.pow_le_pow_iff_left (by omega : j ≠ 0)).mp
      calc
        Z ^ j ≤ X := by simpa only [← hz.2.2] using Nat.pow_log_le_self Z (by omega : X ≠ 0)
        _ ≤ p ^ (j + 1) := by simpa only [← hlog] using (Nat.lt_pow_succ_log_self prime.one_lt X).le
        _ ≤ (p ^ 2) ^ j := by rw [← pow_mul]; exact Nat.pow_le_pow_right prime.pos (by omega)
    have lp : Real.log Z ≤ 2 * Real.log p := by
      simpa only [Real.log_pow, Nat.cast_ofNat] using
        (Real.log_le_log zpos (by exact_mod_cast sq : (Z : ℝ) ≤ (p : ℝ) ^ 2))
    have pp : 0 < (p : ℝ) := by exact_mod_cast prime.pos
    have floorBound : (Z : ℝ) / p ≤ 2 * ((Z / p : ℕ) : ℝ) := by
      apply (div_le_iff₀ pp).mpr
      have hq := Nat.div_pos hpZ prime.pos
      have hm := Nat.mod_lt Z prime.pos
      have hd := Nat.mod_add_div Z p
      exact_mod_cast (show Z ≤ 2 * (Z / p) * p by nlinarith [Nat.mul_le_mul_right p hq])
    calc
      _ = ((Z : ℝ) / p) * Real.log Z := by ring
      _ ≤ (2 * ((Z / p : ℕ) : ℝ)) * (2 * Real.log p) :=
        mul_le_mul floorBound lp lpos.le (by positivity)
      _ = _ := by ring
  apply (le_of_mul_le_mul_right · (mul_pos zpos lpos))
  calc
    _ = ∑ p ∈ P, (1 : ℝ) / p * (Z * Real.log Z) := Finset.sum_mul ..
    _ ≤ _ := sum_le_sum each
    _ = 4 * ∑ p ∈ P, ((Z / p : ℕ) : ℝ) * Real.log p := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left budget (by norm_num)

private lemma small_tail_bound (X h : ℕ) (hX : 2 ≤ X) (hh : 2 ≤ h) :
    ((((Icc 1 X).filter fun x =>
        ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ^ h ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom).card : ℕ) : ℝ) ≤
      24 * (X : ℝ) * (2 / 3 : ℝ) ^ (h - 1) := by
  classical
  let bad := (Icc 1 X).filter fun x =>
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ^ h ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom
  let P := fun j => (range (X + 1)).filter fun p => p.Prime ∧ 3 ≤ p ∧ Nat.log p X = j
  let M := fun p => (Icc 1 X).filter fun x => p ∣ x ∧ ¬ p ∣ x.centralBinom
  let K := range (X + 1)
  let U := fun k => (P (h + k)).biUnion M
  have incl : bad ⊆ K.biUnion U := by
    intro x hx
    obtain ⟨hxX, p, hp, hb, hpow, hd, hno⟩ := mem_filter.mp hx
    have hj := Nat.le_log_of_pow_le hp.one_lt hpow
    have hjX := Nat.log_le_self p X
    have hpX : p ≤ X := (Nat.le_self_pow (by omega : h ≠ 0) p).trans hpow
    exact mem_biUnion.mpr ⟨Nat.log p X - h, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hb, by omega⟩,
        mem_filter.mpr ⟨hxX, hd, hno⟩⟩⟩
  let r : ℝ := 2 / 3
  have shell (k : ℕ) : ((U k).card : ℝ) ≤ 8 * X * r ^ (h - 1) * r ^ k := by
    let j := h + k
    have hj : 2 ≤ j := by dsimp [j]; omega
    calc ((U k).card : ℝ) ≤ ∑ p ∈ P j, ((M p).card : ℝ) := by
          exact_mod_cast (card_biUnion_le (s := P j) (t := M))
      _ ≤ ∑ p ∈ P j, (2 * (X : ℝ) * r ^ (j - 1)) * (1 / (p : ℝ)) := by
        apply sum_le_sum; intro p hm
        obtain ⟨_, hp, hb, he⟩ := mem_filter.mp hm
        have hpow := Nat.pow_log_le_self p (by omega : X ≠ 0)
        rw [he] at hpow
        calc ((M p).card : ℝ) ≤ (2 * (X : ℝ) / p) * r ^ (j - 1) :=
              digit_tail X p j hp hb hj hpow
          _ = _ := by ring
      _ = (2 * (X : ℝ) * r ^ (j - 1)) * ∑ p ∈ P j, (1 : ℝ) / p := (mul_sum ..).symm
      _ ≤ (2 * (X : ℝ) * r ^ (j - 1)) * 4 :=
        mul_le_mul_of_nonneg_left (prime_shell X j hX hj) (by dsimp [r]; positivity)
      _ = _ := by rw [show j - 1 = h - 1 + k by dsimp [j]; omega, pow_add]; ring
  have hg := (summable_geometric_of_lt_one (by norm_num : 0 ≤ r)
    (by norm_num : r < 1)).sum_le_tsum K (fun i _ => pow_nonneg (by norm_num : 0 ≤ r) i)
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ r) (by norm_num : r < 1)] at hg
  calc (bad.card : ℝ) ≤ ((K.biUnion U).card : ℝ) := by exact_mod_cast card_le_card incl
    _ ≤ ∑ k ∈ K, ((U k).card : ℝ) := by exact_mod_cast (card_biUnion_le (s := K) (t := U))
    _ ≤ ∑ k ∈ K, 8 * X * r ^ (h - 1) * r ^ k := sum_le_sum fun k _ => shell k
    _ = 8 * X * r ^ (h - 1) * ∑ k ∈ K, r ^ k := (mul_sum ..).symm
    _ ≤ 8 * X * r ^ (h - 1) * (1 - r)⁻¹ :=
      mul_le_mul_of_nonneg_left hg (by dsimp [r]; positivity)
    _ = _ := by
      have hinv : (1 - r)⁻¹ = 3 := by dsimp [r]; norm_num
      rw [hinv]
      ring

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1.H1 := by
  classical
  intro A
  have hz : Tendsto (fun j : ℕ => ((A : ℝ) * 24) * (2 / 3 : ℝ) ^ j) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (2 / 3 : ℝ) < 1)).const_mul ((A : ℝ) * 24)
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hz.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨j + 2, by omega, 2, fun X hX => ?_⟩
  let E := (Icc 1 X).filter fun m =>
    ∃ p ∈ m.primeFactors, p ^ (j + 2) ≤ X ∧ ¬ p ∣ m.centralBinom
  let bad := (Icc 1 X).filter fun x =>
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ^ (j + 2) ≤ X ∧ p ∣ x ∧ ¬ p ∣ x.centralBinom
  have hsub : E ⊆ bad := by
    intro m hm
    obtain ⟨hmI, p, hpf, hpow, hnd⟩ := mem_filter.mp hm
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hpf
    have hm1 : 1 ≤ m := (mem_Icc.mp hmI).1
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact hnd (two_dvd_centralBinom hm1)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    exact mem_filter.mpr ⟨hmI, p, hp, hp3, hpow, hd, hnd⟩
  have hE_le : (E.card : ℝ) ≤ 24 * (X : ℝ) * (2 / 3 : ℝ) ^ ((j + 2) - 1) := by
    have hcard : (E.card : ℝ) ≤ (bad.card : ℝ) := by exact_mod_cast card_le_card hsub
    exact hcard.trans (small_tail_bound X (j + 2) hX (by omega))
  have coef : ((A : ℝ) * 24) * (2 / 3 : ℝ) ^ ((j + 2) - 1) ≤ 1 := (hj (j + 1) (by omega)).le
  change A * E.card ≤ X
  exact_mod_cast (show (A : ℝ) * E.card ≤ X by
    calc (A : ℝ) * E.card
        ≤ (A : ℝ) * (24 * (X : ℝ) * (2 / 3 : ℝ) ^ ((j + 2) - 1)) :=
          mul_le_mul_of_nonneg_left hE_le (Nat.cast_nonneg A)
      _ = (((A : ℝ) * 24) * (2 / 3 : ℝ) ^ ((j + 2) - 1)) * X := by ring
      _ ≤ 1 * (X : ℝ) := mul_le_mul_of_nonneg_right coef (Nat.cast_nonneg X)
      _ = _ := one_mul _)
