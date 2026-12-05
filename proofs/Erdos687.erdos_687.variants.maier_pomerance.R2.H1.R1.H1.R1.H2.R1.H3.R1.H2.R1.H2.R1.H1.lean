import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1
-- Credit: @carterleffen

/-!
# Regularity and frontal window small-exception mass

Admissible prime histories failing regularity or missing a frontal window split into four defect events: excess cardinality, narrow boundary margin, duplicate search-range bins, and missing frontal windows. Elementary Mertens bounds, the two-step tree barrier, a prefix-suffix boundary estimate, a close-pair barrier recursion, and a killed superharmonic barrier bound the total reciprocal mass by an arbitrarily small constant over B squared.
-/

namespace RegWin.Mertens
open Finset Real

lemma log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

lemma div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

lemma real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

lemma log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

lemma log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith

lemma summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

lemma sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

lemma sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

lemma primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

noncomputable def CM : ℝ := Real.log 4 + 1 + primePowerConst

lemma CM_pos : 0 < CM := by
  have h1 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2 := primePowerConst_nonneg
  unfold CM
  linarith

lemma abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ CM := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold CM; constructor <;> linarith

lemma primesLE_eq_range_filter (N : ℕ) :
    Nat.primesLE N = (Finset.range (N + 1)).filter Nat.Prime := by
  ext p
  simp [Nat.mem_primesLE]

lemma sum_Ioc_sub_prev (g : ℕ → ℝ) {A B : ℕ} (hAB : A ≤ B) :
    ∑ n ∈ Finset.Ioc A B, (g n - g (n - 1)) = g B - g A := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIoc : Finset.Ioc A (k + 1) = insert (k + 1) (Finset.Ioc A k) := by
      ext x; simp only [mem_Ioc, mem_insert]; omega
    rw [hIoc, Finset.sum_insert (by simp), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_log_div_p_Ioc_ge {A B : ℕ} (hAB : A ≤ B) :
    Real.log B - Real.log A - 2 * CM ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p / p := by
  have hsplit : Nat.primesLE B = Nat.primesLE A ∪ (Finset.Ioc A B).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesLE, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hpB, hpp⟩
      by_cases hpA : p ≤ A
      · exact Or.inl ⟨hpA, hpp⟩
      · exact Or.inr ⟨⟨by omega, hpB⟩, hpp⟩
    · rintro (⟨hpA, hpp⟩ | ⟨⟨_, hpB⟩, hpp⟩)
      · exact ⟨hpA.trans hAB, hpp⟩
      · exact ⟨hpB, hpp⟩
  have hdisj : Disjoint (Nat.primesLE A) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hA hI
    have := (Nat.mem_primesLE.mp hA).1
    have := (mem_Ioc.mp (mem_filter.mp hI).1).1
    omega
  have hsum : ∑ p ∈ Nat.primesLE B, Real.log p / p =
      (∑ p ∈ Nat.primesLE A, Real.log p / p) +
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log p / p := by
    rw [hsplit, Finset.sum_union hdisj]
  have hA := (abs_le.mp (abs_sum_log_div_sub_log_le_nat A)).2
  have hB := (abs_le.mp (abs_sum_log_div_sub_log_le_nat B)).1
  linarith

lemma abel_error_sum_le {E f : ℕ → ℝ} {C : ℝ} {A B : ℕ} (hAB : A ≤ B)
    (hE : ∀ n, A ≤ n → n ≤ B → |E n| ≤ C)
    (hf_nn : ∀ n, A ≤ n → n ≤ B → 0 ≤ f n)
    (hf_anti : ∀ n, A ≤ n → n < B → f (n + 1) ≤ f n) :
    ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * C * f A := by
  have htel : ∀ m, A ≤ m →
      ∑ n ∈ Finset.Ioc A m, (E n - E (n - 1)) * f n =
        E m * f m - E A * f A + ∑ n ∈ Finset.Ico A m, E n * (f n - f (n + 1)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ihj =>
      have hIoc : Finset.Ioc A (j + 1) = insert (j + 1) (Finset.Ioc A j) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
        ext x; simp only [mem_Ico, mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp), ihj]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htel B hAB]
  have hsum_le : ∑ n ∈ Finset.Ico A B, E n * (f n - f (n + 1)) ≤
      ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) := by
    apply Finset.sum_le_sum
    intro n hn
    have hn' := mem_Ico.mp hn
    have hdiff : 0 ≤ f n - f (n + 1) := sub_nonneg.mpr (hf_anti n hn'.1 hn'.2)
    have hEn : E n ≤ C := (abs_le.mp (hE n hn'.1 hn'.2.le)).2
    exact mul_le_mul_of_nonneg_right hEn hdiff
  have htelesc : ∑ n ∈ Finset.Ico A B, C * (f n - f (n + 1)) = C * (f A - f B) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsub : ∀ m, A ≤ m → ∑ n ∈ Finset.Ico A m, (f n - f (n + 1)) = f A - f m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ihj =>
        have hIco : Finset.Ico A (j + 1) = insert j (Finset.Ico A j) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), ihj]
        ring
    exact hsub B hAB
  have h1 : E B * f B ≤ C * f B :=
    mul_le_mul_of_nonneg_right (abs_le.mp (hE B hAB le_rfl)).2 (hf_nn B hAB le_rfl)
  have h2 : -E A * f A ≤ C * f A := by
    have := (abs_le.mp (hE A le_rfl hAB)).1
    have := hf_nn A le_rfl hAB
    nlinarith
  linarith

lemma sum_primes_Ioc_weighted_eq {f : ℕ → ℝ} {A B : ℕ} :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p =
      ∑ n ∈ Finset.Ioc A B,
        ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
         (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  have hstep : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE, mem_insert]
      constructor
      · rintro ⟨hpn, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hpp⟩
      · rintro (rfl | ⟨hpn, hpp⟩)
        · exact ⟨le_rfl, hp⟩
        · exact ⟨by omega, hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hpp⟩
        refine ⟨?_, hpp⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hpp hp
        · omega
      · rintro ⟨hpn, hpp⟩
        exact ⟨by omega, hpp⟩
  rw [hstep]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      rw [Nat.mem_primesLE]; omega
    rw [Finset.sum_insert hnot, add_sub_cancel_right]
  · simp

lemma sum_inv_p_mul_log_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) ≤
      1 / Real.log A - 1 / Real.log B + 2 * CM / (Real.log A) ^ 2 := by
  let f : ℕ → ℝ := fun n => 1 / (Real.log n) ^ 2
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      1 / Real.log A - 1 / Real.log B := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (-(1 / Real.log n) - -(1 / Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hle_n : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by linarith)
      have hmono : Real.log (n - 1 : ℕ) ≤ Real.log n := Real.log_le_log (by linarith) hle_n
      dsimp [f]
      have hrhs : -(1 / Real.log n) - -(1 / Real.log (n - 1 : ℕ)) =
          (Real.log n - Real.log (n - 1 : ℕ)) / (Real.log (n - 1 : ℕ) * Real.log n) := by
        field_simp; ring
      rw [hrhs, mul_one_div]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmono) (mul_pos hl1 hl2) (by nlinarith)
    have htel := sum_Ioc_sub_prev (fun n => -(1 / Real.log (n : ℝ))) hAB
    linarith
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / (Real.log A) ^ 2 := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n _ _ => by dsimp [f]; positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hl1) (by nlinarith))
    have heq : 2 * CM * f A = 2 * CM / (Real.log A) ^ 2 := by dsimp [f]; ring
    linarith
  linarith

lemma sum_inv_p_Ioc_le {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      Real.log (Real.log B / Real.log A) + 2 * CM / Real.log A := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) +
      (∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hmain : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
      Real.log (Real.log B / Real.log A) := by
    have hle : ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hrat_pos : 0 < Real.log n / Real.log (n - 1 : ℕ) := div_pos hl2 hl1
      have h1 : 1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ ≤
          Real.log (Real.log n / Real.log (n - 1 : ℕ)) := by
        have h := Real.add_one_le_exp (-Real.log (Real.log n / Real.log (n - 1 : ℕ)))
        rw [Real.exp_neg, Real.exp_log hrat_pos] at h
        linarith
      rw [Real.log_div hl2.ne' hl1.ne'] at h1
      dsimp [f]
      have heq : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log n) =
          1 - (Real.log n / Real.log (n - 1 : ℕ))⁻¹ := by
        field_simp
      rwa [heq]
    have htel := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    rw [Real.log_div hlB.ne' hlA.ne']
    exact hle.trans_eq htel
  have herr : ∑ n ∈ Finset.Ioc A B, (E n - E (n - 1)) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := E) (f := f) (C := CM) hAB
      (fun n _ _ => abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  linarith

lemma log_floor_rpow_ge {w u : ℝ} (hw : 4 ≤ w) (hu : 1 ≤ u) :
    u * Real.log w - 2 / w ^ u ≤ Real.log ((⌊w ^ u⌋₊ : ℕ) : ℝ) := by
  have hwpos : 0 < w := by linarith
  have hwu : 4 ≤ w ^ u := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u := Real.rpow_le_rpow_of_exponent_le (by linarith) hu
  have hwu_pos : 0 < w ^ u := by linarith
  have hpos : 0 < 1 - (w ^ u)⁻¹ := by
    have : (w ^ u)⁻¹ ≤ 1 / 4 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu
    linarith
  have hA_gt : w ^ u - 1 < (⌊w ^ u⌋₊ : ℝ) := Nat.sub_one_lt_floor (w ^ u)
  have hA_ge_mul : w ^ u * (1 - (w ^ u)⁻¹) ≤ (⌊w ^ u⌋₊ : ℝ) := by
    have : w ^ u * (1 - (w ^ u)⁻¹) = w ^ u - 1 := by field_simp
    linarith
  have hlog_mul : Real.log (w ^ u) + Real.log (1 - (w ^ u)⁻¹) ≤ Real.log (⌊w ^ u⌋₊ : ℝ) := by
    rw [← Real.log_mul hwu_pos.ne' hpos.ne']
    exact Real.log_le_log (mul_pos hwu_pos hpos) hA_ge_mul
  have hlog_rpow : Real.log (w ^ u) = u * Real.log w := Real.log_rpow hwpos u
  have hlog_sub : -(2 / w ^ u) ≤ Real.log (1 - (w ^ u)⁻¹) := by
    have h2 := Real.add_one_le_exp (-Real.log (1 - (w ^ u)⁻¹))
    rw [Real.exp_neg, Real.exp_log hpos] at h2
    have h3 : (1 - (w ^ u)⁻¹)⁻¹ ≤ 1 + 2 / w ^ u := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      have h4 : (1 + 2 / w ^ u) * (1 - (w ^ u)⁻¹) = 1 + (w ^ u - 2) / (w ^ u) ^ 2 := by
        field_simp; ring
      rw [h4]
      have : 0 ≤ (w ^ u - 2) / (w ^ u) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
      linarith
    linarith
  linarith

lemma sum_inv_p_mul_e_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ < u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log p / Real.log w)) ≤
      (1 / u₁ - 1 / u₂) + (8 * CM + 4) / (u₁ ^ 2 * Real.log w) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌊w ^ u₂⌋₊
  have hA3 : 3 ≤ A := by have : 4 ≤ A := Nat.le_floor hwu1; omega
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hu12.le)
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hgt : w ^ u₁ < (p : ℝ) := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlw).mp hlo
      linarith
    have hle : (p : ℝ) ≤ w ^ u₂ := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hlw).mp hhi
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
  have hsum_le : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log p / Real.log w)) ≤
      Real.log w * ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * Real.log p) := by
    rw [Finset.mul_sum]
    have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log w * ((1 : ℝ) / ((p : ℝ) * Real.log (p : ℝ)))) hsub (fun p hp _ => by
      have hpp := (mem_filter.mp hp).2
      have hlp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hpp.one_lt)
      positivity)
    have hcongr : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * (Real.log p / Real.log w)) =
        ∑ p ∈ S, Real.log w * ((1 : ℝ) / ((p : ℝ) * Real.log p)) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpp := (hS p hp).1
      have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
      field_simp
    rw [hcongr]
    exact hsub_le
  have hm := sum_inv_p_mul_log_Ioc_le (by omega : 2 ≤ A) hAB
  have h1 := mul_le_mul_of_nonneg_left hm hlw.le
  have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / w ^ u₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogB_le : Real.log (B : ℝ) ≤ u₂ * Real.log w := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hBle : (B : ℝ) ≤ w ^ u₂ := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ) ≤ Real.log (w ^ u₂) := Real.log_le_log hBpos hBle
      _ = u₂ * Real.log w := Real.log_rpow hwpos u₂
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hu1lw_pos : 0 < u₁ * Real.log w := mul_pos (by linarith) hlw
  have htermA : Real.log w / Real.log (A : ℝ) ≤ 1 / u₁ + 4 / (u₁ ^ 2 * Real.log w) := by
    have hdiff : Real.log w / Real.log (A : ℝ) - 1 / u₁ =
        Real.log w * (u₁ * Real.log w - Real.log (A : ℝ)) / (Real.log (A : ℝ) * (u₁ * Real.log w)) := by
      have : u₁ ≠ 0 := by linarith
      field_simp
    have hnum : u₁ * Real.log w - Real.log (A : ℝ) ≤ 2 / w ^ u₁ := by linarith
    have hden : (u₁ * Real.log w) ^ 2 / 2 ≤ Real.log (A : ℝ) * (u₁ * Real.log w) := by
      have h := mul_le_mul_of_nonneg_right hlogA_half hu1lw_pos.le
      linarith [show u₁ * Real.log w / 2 * (u₁ * Real.log w) = (u₁ * Real.log w) ^ 2 / 2 by ring]
    have hsub_le : Real.log w / Real.log (A : ℝ) - 1 / u₁ ≤
        Real.log w * (2 / w ^ u₁) / ((u₁ * Real.log w) ^ 2 / 2) := by
      rw [hdiff]
      by_cases hnn : 0 ≤ u₁ * Real.log w - Real.log (A : ℝ)
      · calc Real.log w * (u₁ * Real.log w - Real.log (A : ℝ)) / (Real.log (A : ℝ) * (u₁ * Real.log w))
            ≤ Real.log w * (2 / w ^ u₁) / (Real.log (A : ℝ) * (u₁ * Real.log w)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hlw.le) (by positivity)
          _ ≤ Real.log w * (2 / w ^ u₁) / ((u₁ * Real.log w) ^ 2 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      · have hle0 : Real.log w * (u₁ * Real.log w - Real.log (A : ℝ)) / (Real.log (A : ℝ) * (u₁ * Real.log w)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlw.le (le_of_not_ge hnn)) (by positivity)
        exact hle0.trans (by positivity)
    have hsimp : Real.log w * (2 / w ^ u₁) / ((u₁ * Real.log w) ^ 2 / 2) =
        4 / (u₁ ^ 2 * w ^ u₁ * Real.log w) := by
      have : u₁ ≠ 0 := by linarith
      field_simp
      ring
    have hdropw : 4 / (u₁ ^ 2 * w ^ u₁ * Real.log w) ≤ 4 / (u₁ ^ 2 * Real.log w) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    linarith
  have htermB : 1 / u₂ ≤ Real.log w / Real.log (B : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hlogB_pos, one_mul, mul_comm]
    exact hlogB_le
  have htermErr : Real.log w * (2 * CM / (Real.log (A : ℝ)) ^ 2) ≤ 8 * CM / (u₁ ^ 2 * Real.log w) := by
    have hsq : (u₁ * Real.log w) ^ 2 / 4 ≤ (Real.log (A : ℝ)) ^ 2 := by
      have h := mul_le_mul hlogA_half hlogA_half (by positivity) hlogA_pos.le
      linarith [show u₁ * Real.log w / 2 * (u₁ * Real.log w / 2) = (u₁ * Real.log w) ^ 2 / 4 by ring,
                show Real.log (A : ℝ) * Real.log (A : ℝ) = (Real.log (A : ℝ)) ^ 2 by ring]
    have hpos_cm : 0 ≤ CM := CM_pos.le
    calc Real.log w * (2 * CM / (Real.log (A : ℝ)) ^ 2)
        = (2 * CM * Real.log w) / (Real.log (A : ℝ)) ^ 2 := by ring
      _ ≤ (2 * CM * Real.log w) / ((u₁ * Real.log w) ^ 2 / 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 8 * CM / (u₁ ^ 2 * Real.log w) := by
          have : u₁ ≠ 0 := by linarith
          field_simp
          ring
  have hdist : Real.log w * (1 / Real.log (A : ℝ) - 1 / Real.log (B : ℝ) + 2 * CM / (Real.log (A : ℝ)) ^ 2) =
      Real.log w / Real.log (A : ℝ) - Real.log w / Real.log (B : ℝ) +
        Real.log w * (2 * CM / (Real.log (A : ℝ)) ^ 2) := by
    ring
  have hadd : (8 * CM + 4) / (u₁ ^ 2 * Real.log w) =
      4 / (u₁ ^ 2 * Real.log w) + 8 * CM / (u₁ ^ 2 * Real.log w) := by ring
  linarith

lemma sum_inv_p_e_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤
      (u₂ - u₁) / u₁ + (4 * CM + 2) / (u₁ * Real.log w) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌊w ^ u₂⌋₊
  have hA3 : 3 ≤ A := by have : 4 ≤ A := Nat.le_floor hwu1; omega
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hu12)
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hgt : w ^ u₁ < (p : ℝ) := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlw).mp hlo
      linarith
    have hle : (p : ℝ) ≤ w ^ u₂ := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hlw).mp hhi
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
  have hsum_le : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hm := sum_inv_p_Ioc_le (by omega : 2 ≤ A) hAB
  have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / w ^ u₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogB_le : Real.log (B : ℝ) ≤ u₂ * Real.log w := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hBle : (B : ℝ) ≤ w ^ u₂ := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ) ≤ Real.log (w ^ u₂) := Real.log_le_log hBpos hBle
      _ = u₂ * Real.log w := Real.log_rpow hwpos u₂
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hu2_pos : 0 < u₂ := by linarith
  have hlog_term : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      (u₂ - u₁) / u₁ + 2 / (u₁ * Real.log w) := by
    have hrat_pos : 0 < Real.log (B : ℝ) / Real.log (A : ℝ) := div_pos hlogB_pos hlogA_pos
    have hle1 : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (u₂ / u₁) + Real.log (u₁ * Real.log w / Real.log (A : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log hrat_pos
      have heq : u₂ / u₁ * (u₁ * Real.log w / Real.log (A : ℝ)) = u₂ * Real.log w / Real.log (A : ℝ) := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hlogB_le hlogA_pos.le
    have hlog_u : Real.log (u₂ / u₁) ≤ (u₂ - u₁) / u₁ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₂ / u₁ by positivity)
      have heq : u₂ / u₁ - 1 = (u₂ - u₁) / u₁ := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      linarith
    have hlog_err : Real.log (u₁ * Real.log w / Real.log (A : ℝ)) ≤ 2 / (u₁ * Real.log w) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₁ * Real.log w / Real.log (A : ℝ) by positivity)
      have heq : u₁ * Real.log w / Real.log (A : ℝ) - 1 =
          (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp
      rw [heq] at h
      have hbd : (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤ 2 / (u₁ * Real.log w) := by
        by_cases hnn : 0 ≤ u₁ * Real.log w - Real.log (A : ℝ)
        · calc (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ)
              ≤ (2 / w ^ u₁) / Real.log (A : ℝ) := div_le_div_of_nonneg_right (by linarith) hlogA_pos.le
            _ ≤ (2 / w ^ u₁) / (u₁ * Real.log w / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
            _ = 4 / (w ^ u₁ * (u₁ * Real.log w)) := by field_simp; ring
            _ ≤ 4 / (4 * (u₁ * Real.log w)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            _ = 1 / (u₁ * Real.log w) := by ring
            _ ≤ 2 / (u₁ * Real.log w) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) hlogA_pos.le).trans (by positivity)
      linarith
    linarith
  have herr_term : 2 * CM / Real.log (A : ℝ) ≤ 4 * CM / (u₁ * Real.log w) := by
    have hpos_cm : 0 ≤ CM := CM_pos.le
    calc 2 * CM / Real.log (A : ℝ)
        ≤ 2 * CM / (u₁ * Real.log w / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
      _ = 4 * CM / (u₁ * Real.log w) := by ring
  have hadd : (4 * CM + 2) / (u₁ * Real.log w) =
      2 / (u₁ * Real.log w) + 4 * CM / (u₁ * Real.log w) := by ring
  linarith

lemma sum_e_div_p_ge {w z u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ < u₂)
    (hz : w ^ u₂ ≤ z) :
    (u₂ - u₁) - (2 * CM + 1) / Real.log w ≤
      ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
        (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
        (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  have hwu2 : 4 < w ^ u₂ := hwu1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hu12)
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌈w ^ u₂⌉₊ - 1
  have hceil_pos : 4 ≤ ⌈w ^ u₂⌉₊ := by
    have : (4 : ℝ) < (⌈w ^ u₂⌉₊ : ℝ) := hwu2.trans_le (Nat.le_ceil _)
    exact_mod_cast this.le
  have hBr_ge : w ^ u₂ - 1 ≤ (B : ℝ) := by
    have h1 : ((B : ℕ) : ℝ) = (⌈w ^ u₂⌉₊ : ℝ) - 1 := by
      dsimp [B]; rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    linarith [Nat.le_ceil (w ^ u₂)]
  have hBr_lt : (B : ℝ) < w ^ u₂ := by
    have h1 : ((B : ℕ) : ℝ) = (⌈w ^ u₂⌉₊ : ℝ) - 1 := by
      dsimp [B]; rw [Nat.cast_sub (by omega)]; simp
    rw [h1]
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w ^ u₂ by positivity)
    linarith
  by_cases hAB : A ≤ B
  · have hsub : (Finset.Ioc A B).filter Nat.Prime ⊆
        ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
          (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂) := by
      intro p hp
      obtain ⟨hIoc, hpp⟩ := mem_filter.mp hp
      obtain ⟨hAp, hpB⟩ := mem_Ioc.mp hIoc
      have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      have hgt : w ^ u₁ < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hAp
      have hlt : (p : ℝ) < w ^ u₂ := lt_of_le_of_lt (by exact_mod_cast hpB) hBr_lt
      have hw_lt_p : w < (p : ℝ) := by
        have : w ≤ w ^ u₁ := by
          calc w = w ^ (1 : ℝ) := (Real.rpow_one w).symm
            _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
        linarith
      have hp_lo : ⌊w⌋₊ + 1 ≤ p := Nat.succ_le_of_lt ((Nat.floor_lt hwpos.le).mpr hw_lt_p)
      have hp_hi : p ≤ ⌊z⌋₊ := Nat.le_floor (hlt.le.trans hz)
      have he_lo : u₁ < Real.log (p : ℝ) / Real.log w := by
        rw [lt_div_iff₀ hlw]
        have := Real.log_lt_log (by positivity) hgt
        rwa [Real.log_rpow hwpos] at this
      have he_hi : Real.log (p : ℝ) / Real.log w < u₂ := by
        rw [div_lt_iff₀ hlw]
        have := Real.log_lt_log hppos hlt
        rwa [Real.log_rpow hwpos] at this
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hpp⟩, he_lo, he_hi⟩
    have hsum_ge :
        (∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)) / Real.log w ≤
          ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
            (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
            (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
      rw [Finset.sum_div]
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (Real.log (p : ℝ) / Real.log w) / (p : ℝ)) hsub (fun p hp _ => by
        have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
        have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
        positivity)
      have hcongr : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log (p : ℝ) / (p : ℝ)) / Real.log w =
          ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [hcongr]
      exact hsub_le
    have hm := sum_log_div_p_Ioc_ge hAB
    have hApos : (0 : ℝ) < A := by
      have : 4 ≤ A := Nat.le_floor hwu1
      exact_mod_cast (show 0 < A by omega)
    have hlogA_le : Real.log (A : ℝ) ≤ u₁ * Real.log w := by
      calc Real.log (A : ℝ) ≤ Real.log (w ^ u₁) := Real.log_le_log hApos (Nat.floor_le (by positivity))
        _ = u₁ * Real.log w := Real.log_rpow hwpos u₁
    have hlogB_ge : u₂ * Real.log w - 1 ≤ Real.log (B : ℝ) := by
      have hpos : 0 < 1 - (w ^ u₂)⁻¹ := by
        have : (w ^ u₂)⁻¹ ≤ 1 / 4 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu2.le
        linarith
      have hB_ge_mul : w ^ u₂ * (1 - (w ^ u₂)⁻¹) ≤ (B : ℝ) := by
        have : w ^ u₂ * (1 - (w ^ u₂)⁻¹) = w ^ u₂ - 1 := by
          have : w ^ u₂ ≠ 0 := by positivity
          field_simp
        linarith
      have h1 : Real.log (w ^ u₂) + Real.log (1 - (w ^ u₂)⁻¹) ≤ Real.log (B : ℝ) := by
        rw [← Real.log_mul (by positivity) hpos.ne']
        exact Real.log_le_log (by positivity) hB_ge_mul
      have h2 : -1 ≤ Real.log (1 - (w ^ u₂)⁻¹) := by
        have h3 := Real.add_one_le_exp (-Real.log (1 - (w ^ u₂)⁻¹))
        rw [Real.exp_neg, Real.exp_log hpos] at h3
        have h4 : (1 - (w ^ u₂)⁻¹)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ hpos]
          have : (w ^ u₂)⁻¹ ≤ 1 / 4 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hwu2.le
          linarith
        linarith
      rw [Real.log_rpow hwpos] at h1
      linarith
    have hnum : (u₂ - u₁) * Real.log w - (2 * CM + 1) ≤
        ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hlw.le
    have hlhs : ((u₂ - u₁) * Real.log w - (2 * CM + 1)) / Real.log w =
        (u₂ - u₁) - (2 * CM + 1) / Real.log w := by
      field_simp
    linarith
  · have hBA : (B : ℝ) < (A : ℝ) := by exact_mod_cast (show B < A by omega)
    have hAle : (A : ℝ) ≤ w ^ u₁ := Nat.floor_le (by positivity)
    have hdiff_w : w ^ u₂ - w ^ u₁ < 1 := by linarith
    have hdiff_u : u₂ - u₁ ≤ 1 / Real.log w := by
      have h1 : w ^ u₁ * (1 + (u₂ - u₁) * Real.log w) ≤ w ^ u₂ := by
        have heq : w ^ u₂ = w ^ u₁ * Real.exp ((u₂ - u₁) * Real.log w) := by
          rw [Real.rpow_def_of_pos hwpos, Real.rpow_def_of_pos hwpos, ← Real.exp_add]
          congr 1; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((u₂ - u₁) * Real.log w)])
          (by positivity)
      have h2 : 4 * ((u₂ - u₁) * Real.log w) ≤ w ^ u₁ * ((u₂ - u₁) * Real.log w) :=
        mul_le_mul_of_nonneg_right hwu1 (mul_nonneg (sub_nonneg.mpr hu12.le) hlw.le)
      have h3 : (u₂ - u₁) * Real.log w ≤ 1 := by nlinarith
      exact (le_div_iff₀ hlw).mpr h3
    have hsum_nn : 0 ≤ ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
        (fun p : ℕ => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
        (Real.log (p : ℝ) / Real.log w) / (p : ℝ) := by
      apply Finset.sum_nonneg
      intro p hp
      have hpp := (mem_filter.mp (mem_filter.mp hp).1).2
      have hlp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
      positivity
    have hcm_nn : 0 ≤ 2 * CM / Real.log w := div_nonneg (by linarith [CM_pos]) hlw.le
    have hsplit : (2 * CM + 1) / Real.log w = 2 * CM / Real.log w + 1 / Real.log w := by ring
    linarith


lemma sum_inv_p_e_log_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤
      Real.log (u₂ / u₁) + (4 * CM + 2) / (u₁ * Real.log w) := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwpos : 0 < w := by linarith
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) hu₁
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌊w ^ u₂⌋₊
  have hA3 : 3 ≤ A := by have : 4 ≤ A := Nat.le_floor hwu1; omega
  have hAB : A ≤ B := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by linarith) hu12)
  have hsub : S ⊆ (Finset.Ioc A B).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpp, hlo, hhi⟩ := hS p hp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hgt : w ^ u₁ < (p : ℝ) := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_lt_exp.mpr
      have := (lt_div_iff₀ hlw).mp hlo
      linarith
    have hle : (p : ℝ) ≤ w ^ u₂ := by
      rw [← Real.exp_log hppos, Real.rpow_def_of_pos hwpos]
      apply Real.exp_le_exp.mpr
      have := (div_le_iff₀ hlw).mp hhi
      linarith
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr hgt, Nat.le_floor hle⟩, hpp⟩
  have hsum_le : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hm := sum_inv_p_Ioc_le (by omega : 2 ≤ A) hAB
  have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have : 2 / w ^ u₁ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have hlogB_le : Real.log (B : ℝ) ≤ u₂ * Real.log w := by
    have hBpos : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
    have hBle : (B : ℝ) ≤ w ^ u₂ := Nat.floor_le (by positivity)
    calc Real.log (B : ℝ) ≤ Real.log (w ^ u₂) := Real.log_le_log hBpos hBle
      _ = u₂ * Real.log w := Real.log_rpow hwpos u₂
  have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hu2_pos : 0 < u₂ := by linarith
  have hlog_term : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
      Real.log (u₂ / u₁) + 2 / (u₁ * Real.log w) := by
    have hrat_pos : 0 < Real.log (B : ℝ) / Real.log (A : ℝ) := div_pos hlogB_pos hlogA_pos
    have hle1 : Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) ≤
        Real.log (u₂ / u₁) + Real.log (u₁ * Real.log w / Real.log (A : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      apply Real.log_le_log hrat_pos
      have heq : u₂ / u₁ * (u₁ * Real.log w / Real.log (A : ℝ)) = u₂ * Real.log w / Real.log (A : ℝ) := by
        have : u₁ ≠ 0 := by linarith
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right hlogB_le hlogA_pos.le
    have hlog_err : Real.log (u₁ * Real.log w / Real.log (A : ℝ)) ≤ 2 / (u₁ * Real.log w) := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₁ * Real.log w / Real.log (A : ℝ) by positivity)
      have heq : u₁ * Real.log w / Real.log (A : ℝ) - 1 =
          (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) := by
        field_simp
      rw [heq] at h
      have hbd : (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ) ≤ 2 / (u₁ * Real.log w) := by
        by_cases hnn : 0 ≤ u₁ * Real.log w - Real.log (A : ℝ)
        · calc (u₁ * Real.log w - Real.log (A : ℝ)) / Real.log (A : ℝ)
              ≤ (2 / w ^ u₁) / Real.log (A : ℝ) := div_le_div_of_nonneg_right (by linarith) hlogA_pos.le
            _ ≤ (2 / w ^ u₁) / (u₁ * Real.log w / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
            _ = 4 / (w ^ u₁ * (u₁ * Real.log w)) := by field_simp; ring
            _ ≤ 4 / (4 * (u₁ * Real.log w)) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
            _ = 1 / (u₁ * Real.log w) := by ring
            _ ≤ 2 / (u₁ * Real.log w) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        · exact (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) hlogA_pos.le).trans (by positivity)
      linarith
    linarith
  have herr_term : 2 * CM / Real.log (A : ℝ) ≤ 4 * CM / (u₁ * Real.log w) := by
    have hpos_cm : 0 ≤ CM := CM_pos.le
    calc 2 * CM / Real.log (A : ℝ)
        ≤ 2 * CM / (u₁ * Real.log w / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
      _ = 4 * CM / (u₁ * Real.log w) := by ring
  have hadd : (4 * CM + 2) / (u₁ * Real.log w) =
      2 / (u₁ * Real.log w) + 4 * CM / (u₁ * Real.log w) := by ring
  linarith

lemma sum_inv_p_Ioc_ge {A B : ℕ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    Real.log (Real.log B / Real.log A) - (2 * CM + 1) / Real.log A ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ := by
  let f : ℕ → ℝ := fun n => 1 / Real.log n
  let E : ℕ → ℝ := fun n => (∑ p ∈ Nat.primesLE n, Real.log p / p) - Real.log n
  have hrewrite : ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (p : ℝ)⁻¹ =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (Real.log p / p) * f p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hpp := (mem_filter.mp hp).2
    have hlp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hpp.one_lt)).ne'
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.pos.ne'
    dsimp [f]
    field_simp
  rw [hrewrite, sum_primes_Ioc_weighted_eq]
  have hsplit : ∑ n ∈ Finset.Ioc A B,
      ((∑ p ∈ Nat.primesLE n, Real.log p / p) -
        (∑ p ∈ Nat.primesLE (n - 1), Real.log p / p)) * f n =
      (∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n) -
      (∑ n ∈ Finset.Ioc A B, ((-E n) - (-E (n - 1))) * f n) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [E]
    ring
  rw [hsplit]
  have hlA : 0 < Real.log A := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
  have hmain : Real.log (Real.log B / Real.log A) - 1 / Real.log A ≤
      ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n := by
    have hstep : ∑ n ∈ Finset.Ioc A B,
        ((Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ))) -
          (1 / Real.log (n - 1 : ℕ) - 1 / Real.log n)) ≤
        ∑ n ∈ Finset.Ioc A B, (Real.log n - Real.log (n - 1 : ℕ)) * f n := by
      apply Finset.sum_le_sum
      intro n hn
      have hnA : A < n := (mem_Ioc.mp hn).1
      have hnm1_ge2 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n - 1 by omega)
      have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n = n - 1 + 1 by omega)
      have hl1 : 0 < Real.log (n - 1 : ℕ) := Real.log_pos (by linarith)
      have hl2 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hdiff_nn : 0 ≤ Real.log n - Real.log (n - 1 : ℕ) := by
        have := Real.log_le_log (by linarith) (show ((n - 1 : ℕ) : ℝ) ≤ n by linarith)
        linarith
      have hdiff_le1 : Real.log n - Real.log (n - 1 : ℕ) ≤ 1 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
        have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by linarith
        have h1 : Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ≤ (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hn_pos hnm1_pos)
        rw [Real.log_div hn_pos.ne' hnm1_pos.ne'] at h1
        have h2 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
          rw [hn_eq]; field_simp; ring
        have h3 : 1 / ((n - 1 : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hnm1_pos]; linarith
        linarith
      have hlog_step : Real.log (Real.log n) - Real.log (Real.log (n - 1 : ℕ)) ≤
          (Real.log n - Real.log (n - 1 : ℕ)) / Real.log (n - 1 : ℕ) := by
        rw [← Real.log_div hl2.ne' hl1.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hl2 hl1)
        have h2 : Real.log n / Real.log (n - 1 : ℕ) - 1 =
            (Real.log n - Real.log (n - 1 : ℕ)) / Real.log (n - 1 : ℕ) := by field_simp
        linarith
      have hinv_diff_nn : 0 ≤ 1 / Real.log (n - 1 : ℕ) - 1 / Real.log n := by
        have hle : Real.log (n - 1 : ℕ) ≤ Real.log n :=
          Real.log_le_log (by linarith) (by linarith)
        linarith [div_le_div_of_nonneg_left zero_le_one hl1 hle]
      have hid : (Real.log n - Real.log (n - 1 : ℕ)) / Real.log (n - 1 : ℕ) -
          (Real.log n - Real.log (n - 1 : ℕ)) * f n =
          (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log (n - 1 : ℕ) - 1 / Real.log n) := by
        dsimp [f]; ring
      have hmul : (Real.log n - Real.log (n - 1 : ℕ)) * (1 / Real.log (n - 1 : ℕ) - 1 / Real.log n) ≤
          1 / Real.log (n - 1 : ℕ) - 1 / Real.log n := by nlinarith
      linarith
    rw [Finset.sum_sub_distrib] at hstep
    have htel1 := sum_Ioc_sub_prev (fun n => Real.log (Real.log (n : ℝ))) hAB
    have htel2 : ∑ n ∈ Finset.Ioc A B, (1 / Real.log (n - 1 : ℕ) - 1 / Real.log n) =
        1 / Real.log A - 1 / Real.log B := by
      have h := sum_Ioc_sub_prev (fun n => -(1 / Real.log (n : ℝ))) hAB
      have heq : ∑ n ∈ Finset.Ioc A B, (1 / Real.log (n - 1 : ℕ) - 1 / Real.log n) =
          ∑ n ∈ Finset.Ioc A B, (-(1 / Real.log (n : ℝ)) - -(1 / Real.log ((n - 1 : ℕ) : ℝ))) := by
        apply Finset.sum_congr rfl; intro n _; ring
      rw [heq, h]; ring
    rw [htel1, htel2, ← Real.log_div hlB.ne' hlA.ne'] at hstep
    have hinvB : 0 ≤ 1 / Real.log B := by positivity
    linarith
  have herr : ∑ n ∈ Finset.Ioc A B, ((-E n) - (-E (n - 1))) * f n ≤ 2 * CM / Real.log A := by
    have h1 := abel_error_sum_le (E := fun n => -E n) (f := f) (C := CM) hAB
      (fun n _ _ => by rw [abs_neg]; exact abs_sum_log_div_sub_log_le_nat n)
      (fun n hn _ => by
        dsimp [f]
        have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity)
      (fun n hn _ => by
        dsimp [f]
        have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hA.trans hn)
        have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
        have hle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
        exact div_le_div_of_nonneg_left zero_le_one hl1 hle)
    have heq : 2 * CM * f A = 2 * CM / Real.log A := by dsimp [f]; ring
    linarith
  have hcomb : (2 * CM + 1) / Real.log A = 2 * CM / Real.log A + 1 / Real.log A := by ring
  linarith

lemma sum_inv_p_e_ge {w z u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ < u₂)
    (hz : w ^ u₂ ≤ z) :
    Real.log (u₂ / u₁) - (4 * CM + 4) / (u₁ * Real.log w) ≤
      ∑ p ∈ ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
        (fun (p : ℕ) => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂),
        (p : ℝ)⁻¹ := by
  have hwpos : 0 < w := by linarith
  have hw1 : 1 < w := by linarith
  have hu1_pos : 0 < u₁ := by linarith
  have hu2_pos : 0 < u₂ := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hwu1 : 4 ≤ w ^ u₁ := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le hw1.le hu₁
  have hwu2 : 4 ≤ w ^ u₂ := hwu1.trans (Real.rpow_le_rpow_of_exponent_le hw1.le hu12.le)
  let A : ℕ := ⌊w ^ u₁⌋₊
  let B : ℕ := ⌈w ^ u₂⌉₊ - 1
  have hA4 : 4 ≤ A := Nat.le_floor hwu1
  have hB3 : 3 ≤ B := by
    have h4 : 4 ≤ ⌈w ^ u₂⌉₊ := by
      exact_mod_cast (hwu2.trans (Nat.le_ceil (w ^ u₂)))
    omega
  have hB_lt : (B : ℝ) < w ^ u₂ := by
    have hc1 : 1 ≤ ⌈w ^ u₂⌉₊ := by omega
    dsimp [B]
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ w ^ u₂ by positivity)]
  have hB_ge : w ^ u₂ - 1 ≤ (B : ℝ) := by
    have hc1 : 1 ≤ ⌈w ^ u₂⌉₊ := by omega
    dsimp [B]
    rw [Nat.cast_sub hc1, Nat.cast_one]
    linarith [Nat.le_ceil (w ^ u₂)]
  by_cases hAB : A ≤ B
  · have hsub : (Finset.Ioc A B).filter Nat.Prime ⊆
        ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
          (fun (p : ℕ) => u₁ < Real.log (p : ℝ) / Real.log w ∧ Real.log (p : ℝ) / Real.log w < u₂) := by
      intro p hp
      obtain ⟨hIoc, hpp⟩ := mem_filter.mp hp
      obtain ⟨hAp, hpB⟩ := mem_Ioc.mp hIoc
      have hgt : w ^ u₁ < (p : ℝ) := (Nat.floor_lt (by positivity)).mp hAp
      have hlt : (p : ℝ) < w ^ u₂ := lt_of_le_of_lt (by exact_mod_cast hpB) hB_lt
      have hp_lo : ⌊w⌋₊ + 1 ≤ p := by
        have hw_le : w ≤ w ^ u₁ := by
          calc w = w ^ (1 : ℝ) := (Real.rpow_one w).symm
            _ ≤ w ^ u₁ := Real.rpow_le_rpow_of_exponent_le hw1.le hu₁
        have := (Nat.floor_lt (by positivity)).mpr (hw_le.trans_lt hgt)
        omega
      have hp_hi : p ≤ ⌊z⌋₊ := Nat.le_floor (hlt.le.trans hz)
      have he_lo : u₁ < Real.log (p : ℝ) / Real.log w := by
        rw [lt_div_iff₀ hlw]
        have h1 := Real.log_lt_log (by positivity) hgt
        rwa [Real.log_rpow hwpos] at h1
      have he_hi : Real.log (p : ℝ) / Real.log w < u₂ := by
        rw [div_lt_iff₀ hlw]
        have h1 := Real.log_lt_log (by exact_mod_cast hpp.pos) hlt
        rwa [Real.log_rpow hwpos] at h1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_lo, hp_hi⟩, hpp⟩, he_lo, he_hi⟩
    have hsum_ge := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hsub
      (fun _ _ _ => by positivity)
    have hm := sum_inv_p_Ioc_ge (by omega : 2 ≤ A) hAB
    have hlogA_le : Real.log (A : ℝ) ≤ u₁ * Real.log w := by
      have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
      calc Real.log (A : ℝ) ≤ Real.log (w ^ u₁) := Real.log_le_log hApos (Nat.floor_le (by positivity))
        _ = u₁ * Real.log w := Real.log_rpow hwpos u₁
    have hlogA_ge : u₁ * Real.log w - 2 / w ^ u₁ ≤ Real.log (A : ℝ) := log_floor_rpow_ge hw hu₁
    have hlogA_half : u₁ * Real.log w / 2 ≤ Real.log (A : ℝ) := by
      have : 2 / w ^ u₁ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hlogB_pos : 0 < Real.log (B : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B by omega))
    have hlogB_ge : u₂ * Real.log w - 2 / w ^ u₂ ≤ Real.log (B : ℝ) := by
      have h1 : 1 - w ^ u₂ / (B : ℝ) ≤ Real.log ((B : ℝ) / w ^ u₂) := by
        have h := Real.add_one_le_exp (-Real.log ((B : ℝ) / w ^ u₂))
        rw [Real.exp_neg, Real.exp_log (div_pos hBpos (by positivity)), inv_div] at h
        linarith
      rw [Real.log_div hBpos.ne' (by positivity), Real.log_rpow hwpos] at h1
      have h2 : w ^ u₂ / 2 ≤ (B : ℝ) := by linarith
      have h3 : (w ^ u₂ - (B : ℝ)) / (B : ℝ) ≤ 2 / w ^ u₂ := by
        calc (w ^ u₂ - (B : ℝ)) / (B : ℝ)
            ≤ 1 / (B : ℝ) := div_le_div_of_nonneg_right (by linarith) hBpos.le
          _ ≤ 1 / (w ^ u₂ / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) h2
          _ = 2 / w ^ u₂ := by ring
      have heq : 1 - w ^ u₂ / (B : ℝ) = -((w ^ u₂ - (B : ℝ)) / (B : ℝ)) := by field_simp; ring
      linarith
    have hlogB_half : u₂ * Real.log w / 2 ≤ Real.log (B : ℝ) := by
      have : 2 / w ^ u₂ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith
    have hlog_ratio : Real.log (u₂ / u₁) - 2 / (u₁ * Real.log w) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
      have h1 : Real.log (Real.log (B : ℝ) / (u₁ * Real.log w)) ≤
          Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) := by
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_left hlogB_pos.le hlogA_pos hlogA_le
      have h2 : Real.log (Real.log (B : ℝ) / (u₁ * Real.log w)) =
          Real.log (u₂ / u₁) + Real.log (Real.log (B : ℝ) / (u₂ * Real.log w)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp
      have h3 : -(2 / (u₁ * Real.log w)) ≤ Real.log (Real.log (B : ℝ) / (u₂ * Real.log w)) := by
        have h4 : 1 - (u₂ * Real.log w) / Real.log (B : ℝ) ≤
            Real.log (Real.log (B : ℝ) / (u₂ * Real.log w)) := by
          have h := Real.add_one_le_exp (-Real.log (Real.log (B : ℝ) / (u₂ * Real.log w)))
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h
          linarith
        have heq : 1 - (u₂ * Real.log w) / Real.log (B : ℝ) =
            -((u₂ * Real.log w - Real.log (B : ℝ)) / Real.log (B : ℝ)) := by field_simp; ring
        have hbd : (u₂ * Real.log w - Real.log (B : ℝ)) / Real.log (B : ℝ) ≤ 2 / (u₁ * Real.log w) := by
          calc (u₂ * Real.log w - Real.log (B : ℝ)) / Real.log (B : ℝ)
              ≤ (2 / w ^ u₂) / Real.log (B : ℝ) := div_le_div_of_nonneg_right (by linarith) hlogB_pos.le
            _ ≤ (2 / w ^ u₂) / (u₂ * Real.log w / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hlogB_half
            _ = 4 / (w ^ u₂ * (u₂ * Real.log w)) := by field_simp; ring
            _ ≤ 4 / (4 * (u₁ * Real.log w)) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                have h1 : 4 * (u₁ * Real.log w) ≤ w ^ u₂ * (u₁ * Real.log w) :=
                  mul_le_mul_of_nonneg_right hwu2 (by positivity)
                have h2 : w ^ u₂ * (u₁ * Real.log w) ≤ w ^ u₂ * (u₂ * Real.log w) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu12.le hlw.le) (by positivity)
                linarith
            _ = 1 / (u₁ * Real.log w) := by ring
            _ ≤ 2 / (u₁ * Real.log w) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      linarith
    have herr_bd : (2 * CM + 1) / Real.log (A : ℝ) ≤ (4 * CM + 2) / (u₁ * Real.log w) := by
      have hcm : 0 ≤ 2 * CM + 1 := by linarith [CM_pos]
      calc (2 * CM + 1) / Real.log (A : ℝ)
          ≤ (2 * CM + 1) / (u₁ * Real.log w / 2) :=
            div_le_div_of_nonneg_left hcm (by positivity) hlogA_half
        _ = (4 * CM + 2) / (u₁ * Real.log w) := by ring
    have hadd : (4 * CM + 4) / (u₁ * Real.log w) =
        2 / (u₁ * Real.log w) + (4 * CM + 2) / (u₁ * Real.log w) := by ring
    linarith
  · push Not at hAB
    have hBA : (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAB.le
    have hA_le : (A : ℝ) ≤ w ^ u₁ := Nat.floor_le (by positivity)
    have hdiff_pow : w ^ u₂ - w ^ u₁ ≤ 1 := by linarith
    have hlog_diff : (u₂ - u₁) * Real.log w ≤ 1 / 4 := by
      have h1 : Real.log (w ^ u₂ / w ^ u₁) ≤ w ^ u₂ / w ^ u₁ - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hwpos, Real.log_rpow hwpos] at h1
      have h2 : w ^ u₂ / w ^ u₁ - 1 = (w ^ u₂ - w ^ u₁) / w ^ u₁ := by field_simp
      have h3 : (w ^ u₂ - w ^ u₁) / w ^ u₁ ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlog_u : Real.log (u₂ / u₁) ≤ (u₂ - u₁) / u₁ := by
      have h := Real.log_le_sub_one_of_pos (show 0 < u₂ / u₁ by positivity)
      have heq : u₂ / u₁ - 1 = (u₂ - u₁) / u₁ := by field_simp
      linarith
    have hle0 : Real.log (u₂ / u₁) - (4 * CM + 4) / (u₁ * Real.log w) ≤ 0 := by
      have h1 : (u₂ - u₁) / u₁ ≤ (1 / 4) / (u₁ * Real.log w) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have : (u₂ - u₁) * (u₁ * Real.log w) = u₁ * ((u₂ - u₁) * Real.log w) := by ring
        nlinarith
      have h2 : (1 / 4) / (u₁ * Real.log w) ≤ (4 * CM + 4) / (u₁ * Real.log w) :=
        div_le_div_of_nonneg_right (by linarith [CM_pos]) (by positivity)
      linarith
    exact hle0.trans (Finset.sum_nonneg (fun _ _ => by positivity))

end RegWin.Mertens

namespace RegWin.TreeMass
open Finset Real RegWin.Mertens
open scoped Classical

noncomputable def pExp (w : ℝ) (p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log w

noncomputable def prodR (d : Finset ℕ) : ℝ := ∏ p ∈ d, (p : ℝ)

noncomputable def gapOf (w G : ℝ) (d : Finset ℕ) : ℝ := G - ∑ p ∈ d, pExp w p

noncomputable def primeSet (w z : ℝ) : Finset ℕ :=
  (Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime

noncomputable def admTree (w z G : ℝ) : Finset (Finset ℕ) :=
  (primeSet w z).powerset.filter fun d => ∀ p ∈ d,
    let A := d.filter (p ≤ ·)
    Even A.card → max (2 * pExp w p) (pExp w p + 2) ≤ gapOf w G A

noncomputable def cubicQ (a Δ : ℝ) : ℝ := ((a + Δ) ^ 3 - a ^ 3) / 3

lemma cubicQ_eq (a Δ : ℝ) : cubicQ a Δ = Δ * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by
  unfold cubicQ; ring

lemma cubicQ_nonneg {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) : 0 ≤ cubicQ a Δ := by
  rw [cubicQ_eq]; positivity

lemma cubicQ_ge_mul_sq {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) : Δ * a ^ 2 ≤ cubicQ a Δ := by
  rw [cubicQ_eq]; nlinarith [sq_nonneg Δ]

lemma cubicQ_le_mul_sq {a Δ : ℝ} (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) : cubicQ a Δ ≤ Δ * (a + Δ) ^ 2 := by
  rw [cubicQ_eq]; nlinarith [sq_nonneg Δ]

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)

lemma mem_primeSet_spec {w z : ℝ} (hw : 1 < w) {p : ℕ} (hp : p ∈ primeSet w z) :
    p.Prime ∧ w < (p : ℝ) ∧ (p : ℝ) ≤ z ∧ 1 < pExp w p ∧ pExp w p ≤ Real.log z / Real.log w := by
  obtain ⟨hIcc, hpp⟩ := mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hwp : w < (p : ℝ) := by
    have : ⌊w⌋₊ < p := by omega
    exact (Nat.floor_lt hw0.le).mp this
  have hpz : (p : ℝ) ≤ z := by
    have hz0 : 0 ≤ z := by
      have : (⌊w⌋₊ + 1 : ℕ) ≤ ⌊z⌋₊ := hlo.trans hhi
      by_contra hlt
      push Not at hlt
      have : ⌊z⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      omega
    exact (Nat.le_floor_iff hz0).mp hhi
  have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have he1 : 1 < pExp w p := by
    unfold pExp
    rw [one_lt_div hlw]
    exact Real.log_lt_log hw0 hwp
  have heB : pExp w p ≤ Real.log z / Real.log w := by
    unfold pExp
    exact div_le_div_of_nonneg_right (Real.log_le_log hppos hpz) hlw.le
  exact ⟨hpp, hwp, hpz, he1, heB⟩

lemma prodR_pos {w z : ℝ} (hw : 1 < w) {d : Finset ℕ} (hd : d ⊆ primeSet w z) :
    0 < prodR d := by
  unfold prodR
  apply Finset.prod_pos
  intro p hp
  exact_mod_cast (mem_primeSet_spec hw (hd hp)).1.pos

lemma gapOf_erase {w G : ℝ} {d : Finset ℕ} {p : ℕ} (hp : p ∈ d) :
    gapOf w G d = gapOf w G (d.erase p) - pExp w p := by
  unfold gapOf
  rw [← Finset.add_sum_erase _ _ hp]
  ring

lemma admTree_erase_min {w z G : ℝ} {d : Finset ℕ} (hd : d ∈ admTree w z G) (hne : d.Nonempty) :
    d.erase (d.min' hne) ∈ admTree w z G := by
  obtain ⟨hsub, hadm⟩ := mem_filter.mp hd
  have hsub' : d.erase (d.min' hne) ∈ (primeSet w z).powerset :=
    mem_powerset.mpr ((Finset.erase_subset _ _).trans (mem_powerset.mp hsub))
  refine mem_filter.mpr ⟨hsub', fun q hq => ?_⟩
  have hqd : q ∈ d := Finset.mem_of_mem_erase hq
  have hmin_lt : d.min' hne < q :=
    lt_of_le_of_ne (Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hq))
  have hfilt : (d.erase (d.min' hne)).filter (q ≤ ·) = d.filter (q ≤ ·) := by
    ext x
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hx⟩, hqx⟩; exact ⟨hx, hqx⟩
    · rintro ⟨hx, hqx⟩; exact ⟨⟨by omega, hx⟩, hqx⟩
  rw [hfilt]
  exact hadm q hqd

lemma admTree_gap_ge_two {w z G : ℝ} (hw : 1 < w) (hB : 20 ≤ Real.log z / Real.log w)
    (hG : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    {d : Finset ℕ} (hd : d ∈ admTree w z G) :
    2 ≤ gapOf w G d := by
  obtain ⟨hpow, hadm⟩ := mem_filter.mp hd
  have hsub : d ⊆ primeSet w z := mem_powerset.mp hpow
  rcases d.eq_empty_or_nonempty with rfl | hne
  · simp only [gapOf, Finset.sum_empty, sub_zero]
    linarith
  · by_cases heven : Even d.card
    · let p := d.min' hne
      have hp : p ∈ d := Finset.min'_mem d hne
      have hfilt : d.filter (p ≤ ·) = d := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp]
        intro hx; exact Finset.min'_le d x hx
      have h1 := hadm p hp
      rw [hfilt] at h1
      have h2 := h1 heven
      have hep : 1 < pExp w p := (mem_primeSet_spec hw (hsub hp)).2.2.2.1
      linarith [le_max_right (2 * pExp w p) (pExp w p + 2)]
    · let p := d.min' hne
      have hp : p ∈ d := Finset.min'_mem d hne
      let d' := d.erase p
      rcases d'.eq_empty_or_nonempty with hd'e | hd'ne
      · have hdeq : d = {p} := by
          ext x
          simp only [mem_singleton]
          constructor
          · intro hx
            by_contra hne_xp
            have : x ∈ d' := mem_erase.mpr ⟨hne_xp, hx⟩
            rw [hd'e] at this; exact Finset.notMem_empty x this
          · rintro rfl; exact hp
        rw [hdeq]
        unfold gapOf
        rw [Finset.sum_singleton]
        have hep : pExp w p ≤ Real.log z / Real.log w := (mem_primeSet_spec hw (hsub hp)).2.2.2.2
        linarith
      · let q := d'.min' hd'ne
        have hqd' : q ∈ d' := Finset.min'_mem d' hd'ne
        have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
        have hpq : p < q := lt_of_le_of_ne (Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hqd'))
        have hfilt : d.filter (q ≤ ·) = d' := by
          ext x
          simp only [d', mem_filter, mem_erase]
          constructor
          · rintro ⟨hx, hqx⟩; exact ⟨by omega, hx⟩
          · rintro ⟨hxp, hx⟩
            have hxd' : x ∈ d' := mem_erase.mpr ⟨hxp, hx⟩
            exact ⟨hx, Finset.min'_le d' x hxd'⟩
        have heven' : Even d'.card := by
          have hc : d'.card + 1 = d.card := Finset.card_erase_add_one hp
          rw [Nat.even_iff] at heven ⊢
          omega
        have h1 := hadm q hqd
        rw [hfilt] at h1
        have h2 := h1 heven'
        have h3 : pExp w q + 2 ≤ gapOf w G d' := (le_max_right _ _).trans h2
        have hlw : 0 < Real.log w := Real.log_pos hw
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (mem_primeSet_spec hw (hsub hp)).1.pos
        have hep_lt : pExp w p < pExp w q := by
          unfold pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        rw [gapOf_erase hp]
        linarith

lemma sum_powersetCard_inv_prod_le (S : Finset ℕ) (k : ℕ) :
    ∑ d ∈ S.powersetCard k, (prodR d)⁻¹ ≤
      (∑ p ∈ S, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ) := by
  induction k with
  | zero =>
    simp [prodR]
  | succ k ih =>
    have hmul : ((k + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹ ≤
        (∑ p ∈ S, (p : ℝ)⁻¹) * ((∑ p ∈ S, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) := by
      have hcard_eq : ((k + 1 : ℕ) : ℝ) * ∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹ =
          ∑ d ∈ S.powersetCard (k + 1), ∑ p ∈ d, (p : ℝ)⁻¹ * (prodR (d.erase p))⁻¹ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        have hcard : d.card = k + 1 := (mem_powersetCard.mp hd).2
        have hterm : ∀ p ∈ d, (p : ℝ)⁻¹ * (prodR (d.erase p))⁻¹ = (prodR d)⁻¹ := by
          intro p hp
          unfold prodR
          rw [← mul_inv, Finset.mul_prod_erase d (fun q => (q : ℝ)) hp]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [hcard_eq]
      have hswap : ∑ d ∈ S.powersetCard (k + 1), ∑ p ∈ d, (p : ℝ)⁻¹ * (prodR (d.erase p))⁻¹ =
          ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ d' ∈ (S.erase p).powersetCard k, (prodR d')⁻¹ := by
        rw [Finset.sum_sigma']
        have hrhs : ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ d' ∈ (S.erase p).powersetCard k, (prodR d')⁻¹ =
            ∑ x ∈ S.sigma (fun p => (S.erase p).powersetCard k), (x.1 : ℝ)⁻¹ * (prodR x.2)⁻¹ := by
          have h1 : ∑ p ∈ S, (p : ℝ)⁻¹ * ∑ d' ∈ (S.erase p).powersetCard k, (prodR d')⁻¹ =
              ∑ p ∈ S, ∑ d' ∈ (S.erase p).powersetCard k, (p : ℝ)⁻¹ * (prodR d')⁻¹ := by
            apply Finset.sum_congr rfl; intro p _; rw [Finset.mul_sum]
          rw [h1, Finset.sum_sigma']
        rw [hrhs]
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1.erase x.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨d, p⟩ hx
          obtain ⟨hd, hp⟩ := Finset.mem_sigma.mp hx
          obtain ⟨hdS, hcard⟩ := mem_powersetCard.mp hd
          refine Finset.mem_sigma.mpr ⟨hdS hp, mem_powersetCard.mpr ⟨?_, ?_⟩⟩
          · intro q hq
            exact mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hdS (Finset.mem_of_mem_erase hq)⟩
          · rw [Finset.card_erase_of_mem hp, hcard]; simp
        · rintro ⟨d₁, p₁⟩ h₁ ⟨d₂, p₂⟩ h₂ heq
          obtain ⟨_, hp₁⟩ := Finset.mem_sigma.mp h₁
          obtain ⟨_, hp₂⟩ := Finset.mem_sigma.mp h₂
          dsimp only at hp₁ hp₂ heq
          have hp_eq : p₁ = p₂ := congrArg Sigma.fst heq
          subst hp_eq
          have hd_eq : d₁.erase p₁ = d₂.erase p₁ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have : d₁ = d₂ := by
            rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, hd_eq]
          subst this
          rfl
        · rintro ⟨p, d'⟩ hy
          obtain ⟨hpS, hd'⟩ := Finset.mem_sigma.mp hy
          obtain ⟨hd'sub, hcard'⟩ := mem_powersetCard.mp hd'
          have hpnot : p ∉ d' := fun h => (mem_erase.mp (hd'sub h)).1 rfl
          refine ⟨⟨insert p d', p⟩, Finset.mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self p d'⟩, ?_⟩
          · exact Finset.insert_subset hpS (hd'sub.trans (Finset.erase_subset p S))
          · rw [Finset.card_insert_of_notMem hpnot, hcard']
          · simp [Finset.erase_insert hpnot]
        · rintro ⟨d, p⟩ _
          rfl
      rw [hswap, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsub : (S.erase p).powersetCard k ⊆ S.powersetCard k :=
        Finset.powersetCard_mono (Finset.erase_subset p S)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub (fun d _ _ => by
        unfold prodR; positivity)).trans ih
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1).factorial : ℝ))]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have h1 := mul_le_mul_of_nonneg_right hmul hkf.le
    have hlhs : ((k + 1 : ℕ) : ℝ) * (∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹) * (k.factorial : ℝ) =
        (∑ d ∈ S.powersetCard (k + 1), (prodR d)⁻¹) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) := by ring
    have hrhs : (∑ p ∈ S, (p : ℝ)⁻¹) * ((∑ p ∈ S, (p : ℝ)⁻¹) ^ k / (k.factorial : ℝ)) * (k.factorial : ℝ) =
        (∑ p ∈ S, (p : ℝ)⁻¹) ^ (k + 1) := by
      rw [pow_succ']
      field_simp
    linarith

lemma sum_primeSet_inv_le {w z : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z) (hB : 20 ≤ Real.log z / Real.log w)
    (hlw_cm : 4 * CM + 2 ≤ Real.log w) :
    ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ 2 * Real.log (Real.log z / Real.log w) := by
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hBpos : 0 < Real.log z / Real.log w := by linarith
  have hle_wz : w ≤ z := by
    have h1 : Real.log w < Real.log z := by
      have := (le_div_iff₀ hlw).mp hB; linarith
    by_contra hlt
    push Not at hlt
    have : Real.log z ≤ Real.log w := Real.log_le_log (by linarith) hlt.le
    linarith
  let A : ℕ := ⌊w⌋₊
  let B_nat : ℕ := ⌊z⌋₊
  have hA4 : 4 ≤ A := Nat.le_floor hw
  have hAB : A ≤ B_nat := Nat.floor_mono hle_wz
  have hsub : primeSet w z ⊆ (Finset.Ioc A B_nat).filter Nat.Prime := by
    intro p hp
    obtain ⟨hIcc, hpp⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hIcc
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hhi⟩, hpp⟩
  have h1 : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ ∑ p ∈ (Finset.Ioc A B_nat).filter Nat.Prime, (p : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹) hsub (fun _ _ _ => by positivity)
  have hm := sum_inv_p_Ioc_le (by omega : 2 ≤ A) hAB
  have hlogA_ge : Real.log w - 2 / w ≤ Real.log (A : ℝ) := by
    have h := log_floor_rpow_ge hw (le_refl (1 : ℝ))
    simpa [Real.rpow_one] using h
  have hlogA_pos : 0 < Real.log (A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < A by omega))
  have hlogA_half : Real.log w / 2 ≤ Real.log (A : ℝ) := by
    have hlw1 : 1 ≤ Real.log w := by
      have : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have : 2 / w ≤ 1 / 2 := by rw [div_le_div_iff₀ hw0 (by norm_num)]; linarith
    linarith
  have hlogB_le : Real.log (B_nat : ℝ) ≤ Real.log z := by
    have hBpos' : (0 : ℝ) < B_nat := by exact_mod_cast (show 0 < B_nat by omega)
    exact Real.log_le_log hBpos' (Nat.floor_le (by linarith))
  have hlogB_pos : 0 < Real.log (B_nat : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < B_nat by omega))
  have hrat : Real.log (Real.log (B_nat : ℝ) / Real.log (A : ℝ)) ≤
      Real.log (Real.log z / Real.log w) + Real.log 2 := by
    rw [← Real.log_mul hBpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    apply Real.log_le_log (div_pos hlogB_pos hlogA_pos)
    calc Real.log (B_nat : ℝ) / Real.log (A : ℝ)
        ≤ Real.log z / Real.log (A : ℝ) := div_le_div_of_nonneg_right hlogB_le hlogA_pos.le
      _ ≤ Real.log z / (Real.log w / 2) := div_le_div_of_nonneg_left (by nlinarith) (by positivity) hlogA_half
      _ = Real.log z / Real.log w * 2 := by ring
  have herr : 2 * CM / Real.log (A : ℝ) ≤ 1 := by
    have hcm0 : 0 ≤ CM := CM_pos.le
    calc 2 * CM / Real.log (A : ℝ)
        ≤ 2 * CM / (Real.log w / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hlogA_half
      _ = 4 * CM / Real.log w := by ring
      _ ≤ 1 := (div_le_one hlw).mpr (by linarith)
  have hlog20 : 2 ≤ Real.log (Real.log z / Real.log w) := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hlog2_lt : Real.log 2 < 1 := by
    have : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_lt_log (by norm_num) this
    rwa [Real.log_exp] at this
  linarith

lemma sum_large_card_le {w z : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z) (hB : 20 ≤ Real.log z / Real.log w)
    (hlw_cm : 4 * CM + 2 ≤ Real.log w) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    ∑ d ∈ (primeSet w z).powerset.filter (fun d => 2 * M ≤ d.card), (prodR d)⁻¹ ≤ 2 / B ^ 3 := by
  intro B M
  let K := 2 * M
  have hBpos : 0 < B := by linarith
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hS : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ 2 * Real.log B := sum_primeSet_inv_le hw hz hB hlw_cm
  have hS_nn : 0 ≤ ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hK_ge : 20 * Real.log B ≤ (K : ℝ) := by
    have hM : 10 * Real.log B ≤ (M : ℝ) := Nat.le_ceil _
    dsimp [K]; push_cast; linarith
  let N := (primeSet w z).card
  have hpart : (primeSet w z).powerset.filter (fun d => K ≤ d.card) =
      (Finset.Icc K N).biUnion (fun k => (primeSet w z).powersetCard k) := by
    ext d
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
    constructor
    · rintro ⟨hd, hK⟩
      exact ⟨d.card, ⟨hK, Finset.card_le_card hd⟩, hd, rfl⟩
    · rintro ⟨k, ⟨hK, _⟩, hd, rfl⟩
      exact ⟨hd, hK⟩
  have hpw : (Finset.Icc K N : Set ℕ).PairwiseDisjoint (fun k => (primeSet w z).powersetCard k) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro d hi hj
    exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  rw [hpart, Finset.sum_biUnion hpw]
  have hterm : ∀ k ∈ Finset.Icc K N,
      ∑ d ∈ (primeSet w z).powersetCard k, (prodR d)⁻¹ ≤ (1 / 3 : ℝ) ^ k := by
    intro k hk
    have hkK : K ≤ k := (mem_Icc.mp hk).1
    have hk_ge : 20 * Real.log B ≤ (k : ℝ) := hK_ge.trans (by exact_mod_cast hkK)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have h1 := sum_powersetCard_inv_prod_le (primeSet w z) k
    have hpow_le : (∑ p ∈ primeSet w z, (p : ℝ)⁻¹) ^ k ≤ (2 * Real.log B) ^ k :=
      pow_le_pow_left₀ hS_nn hS k
    have hfac_ge : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
      have hlog := log_factorial_ge k
      have hpos_f : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2 := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hpos_f] at h2
      have h3 : Real.exp ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) = ((k : ℝ) / Real.exp 1) ^ k := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hk_pos]
      rw [← h3]; exact h2
    have hdiv : (2 * Real.log B) ^ k / (k.factorial : ℝ) ≤ (1 / 3 : ℝ) ^ k := by
      calc (2 * Real.log B) ^ k / (k.factorial : ℝ)
          ≤ (2 * Real.log B) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
        _ = (2 * Real.log B * Real.exp 1 / (k : ℝ)) ^ k := by
            rw [← div_pow]; congr 1; field_simp
        _ ≤ (1 / 3 : ℝ) ^ k := by
            apply pow_le_pow_left₀ (by positivity)
            rw [div_le_div_iff₀ hk_pos (by norm_num)]
            have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
            nlinarith
    exact h1.trans ((div_le_div_of_nonneg_right hpow_le (by positivity)).trans hdiv)
  calc ∑ k ∈ Finset.Icc K N, ∑ d ∈ (primeSet w z).powersetCard k, (prodR d)⁻¹
      ≤ ∑ k ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ K := by
        by_cases hKN : K ≤ N
        · have hgeom : ∑ k ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ k =
              (1 / 3 : ℝ) ^ K * ∑ j ∈ Finset.range (N - K + 1), (1 / 3 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - K) ?_ ?_ ?_ ?_
            · intro k hk; rw [mem_range]; have := mem_Icc.mp hk; omega
            · intro k₁ h₁ k₂ h₂ heq
              have := (mem_Icc.mp h₁).1; have := (mem_Icc.mp h₂).1; omega
            · intro j hj
              refine ⟨K + j, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩
            · intro k hk
              have hkK : K ≤ k := (mem_Icc.mp hk).1
              rw [← pow_add, Nat.add_sub_cancel' hkK]
          rw [hgeom, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (N - K + 1) := by positivity
          have h1 : ((1 / 3 : ℝ) ^ (N - K + 1) - 1) / ((1 / 3 : ℝ) - 1) ≤ 3 / 2 := by
            have heq : ((1 / 3 : ℝ) ^ (N - K + 1) - 1) / ((1 / 3 : ℝ) - 1) =
                3 / 2 * (1 - (1 / 3 : ℝ) ^ (N - K + 1)) := by ring
            rw [heq]; linarith
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) K]
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          positivity
    _ ≤ 2 / B ^ 3 := by
        have h3_ge : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have hpow3 : Real.exp (K : ℝ) ≤ (3 : ℝ) ^ K := by
          have : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
          rw [this]
          exact pow_le_pow_left₀ (Real.exp_pos 1).le h3_ge K
        have hinv3 : (1 / 3 : ℝ) ^ K ≤ Real.exp (-(K : ℝ)) := by
          rw [one_div, inv_pow, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) hpow3
        have hB3 : B ^ 3 ≤ Real.exp (K : ℝ) := by
          have h1 : B ^ 3 = Real.exp (3 * Real.log B) := by
            rw [mul_comm, Real.exp_mul, Real.exp_log hBpos]; norm_cast
          rw [h1]
          exact Real.exp_le_exp.mpr (by linarith)
        have h1 : (1 / 3 : ℝ) ^ K ≤ 1 / B ^ 3 := by
          refine hinv3.trans ?_
          rw [Real.exp_neg, one_div]
          exact inv_anti₀ (by positivity) hB3
        have h2 : (0 : ℝ) ≤ 1 / B ^ 3 := by positivity
        linarith [show (2 : ℝ) / B ^ 3 = 2 * (1 / B ^ 3) by ring]

noncomputable def evenMass (w z G : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * m ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹

noncomputable def oddMass (w z G : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹

noncomputable def evenMassTwo (w z G : ℝ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    d.card = 2 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹

lemma evenMass_zero_of_out {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p) :
    evenMass w z G m a Δ p = 0 := by
  unfold evenMass
  have hEmpty : (admTree w z G).filter (fun d =>
      Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * m ∧
      (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨heven, hcard2, _, ⟨hne, hmin⟩, hga, hgb⟩
    obtain ⟨hpow, hadm⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp hpow
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    rcases h with h1 | h2
    · have hex : ∃ q ∈ d, p < q := by
        have hne' : (d.erase p).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hpd]; omega
        obtain ⟨q, hq⟩ := hne'
        have hqd : q ∈ d := Finset.mem_of_mem_erase hq
        have hne_qp : q ≠ p := Finset.ne_of_mem_erase hq
        have hle : p ≤ q := hmin ▸ Finset.min'_le d q hqd
        exact ⟨q, hqd, lt_of_le_of_ne hle hne_qp.symm⟩
      obtain ⟨q, hqd, hpq⟩ := hex
      have hlw : 0 < Real.log w := Real.log_pos hw
      have hppos : (0 : ℝ) < p := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
      have hep_lt : pExp w p < pExp w q := by
        unfold pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
      have hsub2 : ({p, q} : Finset ℕ) ⊆ d := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hsum_ge : pExp w p + pExp w q ≤ ∑ x ∈ d, pExp w x := by
        have hnn : ∀ x ∈ d, 0 ≤ pExp w x := fun x hx => by
          have := (mem_primeSet_spec hw (hsub hx)).2.2.2.1; linarith
        have := Finset.sum_le_sum_of_subset_of_nonneg (f := pExp w) hsub2 (fun x hx _ => hnn x hx)
        rwa [Finset.sum_pair (by omega : p ≠ q)] at this
      unfold gapOf at hga
      linarith
    · have hfilt : d.filter (p ≤ ·) = d := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp]
        intro hx; exact hmin ▸ Finset.min'_le d x hx
      have h3 := hadm p hpd
      rw [hfilt] at h3
      have h4 : 2 * pExp w p ≤ gapOf w G d := (le_max_left _ _).trans (h3 heven)
      linarith
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma oddMass_zero_of_out {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 3 * pExp w p ≤ a ∨ a + Δ ≤ pExp w p) :
    oddMass w z G m a Δ p = 0 := by
  unfold oddMass
  have hEmpty : (admTree w z G).filter (fun d =>
      ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
      (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨hodd, hcard3, _, ⟨hne, hmin⟩, hga, hgb⟩
    obtain ⟨hpow, hadm⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp hpow
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hlw : 0 < Real.log w := Real.log_pos hw
    have hppos : (0 : ℝ) < p := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
    rcases h with h1 | h2
    · have hsum_gt : 3 * pExp w p < ∑ x ∈ d, pExp w x := by
        have hcard_er : 2 ≤ (d.erase p).card := by
          rw [Finset.card_erase_of_mem hpd]; omega
        have hne1 : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
        let q₁ := (d.erase p).min' hne1
        have hq₁_er : q₁ ∈ d.erase p := Finset.min'_mem _ hne1
        have hq₁ : q₁ ∈ d := Finset.mem_of_mem_erase hq₁_er
        have hne2 : ((d.erase p).erase q₁).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hq₁_er]; omega
        obtain ⟨q₂, hq₂_er2⟩ := hne2
        have hq₂_er : q₂ ∈ d.erase p := Finset.mem_of_mem_erase hq₂_er2
        have hq₂ : q₂ ∈ d := Finset.mem_of_mem_erase hq₂_er
        have hpq₁ : p < q₁ := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q₁ hq₁)
          (Ne.symm (Finset.ne_of_mem_erase hq₁_er))
        have hpq₂ : p < q₂ := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q₂ hq₂)
          (Ne.symm (Finset.ne_of_mem_erase hq₂_er))
        have hq₁q₂ : q₁ ≠ q₂ := Ne.symm (Finset.ne_of_mem_erase hq₂_er2)
        have he1 : pExp w p < pExp w q₁ := by
          unfold pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq₁)) hlw
        have he2 : pExp w p < pExp w q₂ := by
          unfold pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq₂)) hlw
        have hsub3 : ({p, q₁, q₂} : Finset ℕ) ⊆ d := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hsum3 : ∑ x ∈ ({p, q₁, q₂} : Finset ℕ), pExp w x = pExp w p + pExp w q₁ + pExp w q₂ := by
          rw [Finset.sum_insert (by simp; omega), Finset.sum_pair hq₁q₂]; ring
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := pExp w) hsub3 (fun x hx _ => by
          have := (mem_primeSet_spec hw (hsub hx)).2.2.2.1; linarith)
        linarith
      unfold gapOf at hga
      linarith
    · let d' := d.erase p
      have hd'ne : d'.Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hpd]; omega
      let q := d'.min' hd'ne
      have hqd' : q ∈ d' := Finset.min'_mem d' hd'ne
      have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
      have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
        (Ne.symm (Finset.ne_of_mem_erase hqd'))
      have hfilt : d.filter (q ≤ ·) = d' := by
        ext x; simp only [d', mem_filter, mem_erase]
        constructor
        · rintro ⟨hx, hqx⟩; exact ⟨by omega, hx⟩
        · rintro ⟨hxp, hx⟩; exact ⟨hx, Finset.min'_le d' x (mem_erase.mpr ⟨hxp, hx⟩)⟩
      have heven' : Even d'.card := by
        have hc : d'.card + 1 = d.card := Finset.card_erase_add_one hpd
        rw [Nat.even_iff] at hodd ⊢; omega
      have h3 := hadm q hqd
      rw [hfilt] at h3
      have h4 : 2 * pExp w q ≤ gapOf w G d' := (le_max_left _ _).trans (h3 heven')
      have he_lt : pExp w p < pExp w q := by
        unfold pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
      rw [gapOf_erase hpd] at hgb
      linarith
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma oddMass_le_sum_evenMass {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    oddMass w z G m a Δ p ≤
      ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * evenMass w z G m (a + pExp w p) Δ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_odd := (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_even : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    Even d'.card ∧ 2 ≤ d'.card ∧ d'.card ≤ 2 * m ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ)
  unfold oddMass evenMass
  have hpw : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_even := by
    intro q₁ _ q₂ _ hne_q
    rw [Function.onFun, Finset.disjoint_left]
    intro d' h1 h2
    obtain ⟨_, _, _, _, ⟨hne₁, hm₁⟩, _, _⟩ := mem_filter.mp h1
    obtain ⟨_, _, _, _, ⟨hne₂, hm₂⟩, _, _⟩ := mem_filter.mp h2
    exact hne_q (hm₁.symm.trans hm₂)
  have hrhs : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * ((q : ℝ) * ∑ d' ∈ S_even q, (prodR d')⁻¹) =
      ∑ d' ∈ ((primeSet w z).filter (p < ·)).biUnion S_even, (prodR d')⁻¹ := by
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrhs, Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_odd, d.erase p ∈ ((primeSet w z).filter (p < ·)).biUnion S_even ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, hodd, hcard3, hcardhi, ⟨hne, hmin⟩, hga, hgb⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by
      rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
      (Ne.symm (Finset.ne_of_mem_erase hqd'))
    refine ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
      mem_filter.mpr ⟨hd'T, ?_, by omega, by omega, ⟨hd'ne, rfl⟩, ?_, ?_⟩⟩, ?_⟩
    · rw [Nat.even_iff] at hodd ⊢; omega
    · rw [gapOf_erase hpd] at hga; linarith
    · rw [gapOf_erase hpd] at hgb; linarith
    · unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsum_eq' : ∑ d ∈ S_odd, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_odd, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_odd, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_odd.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm
    refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hmin₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hmin₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hmin₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hmin₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_odd.image (fun d => d.erase p) ⊆ ((primeSet w z).filter (p < ·)).biUnion S_even := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'
    exact (hinj_map d hd).1
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹)
    himg_sub (fun d' _ _ => by unfold prodR; positivity)

lemma evenMass_succ_le {w z G : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    evenMass w z G (m + 1) a Δ p ≤
      evenMassTwo w z G a Δ p +
      ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * oddMass w z G m (a + pExp w p) Δ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_all := (admTree w z G).filter (fun d =>
    Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_two := (admTree w z G).filter (fun d =>
    d.card = 2 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_ge4 := (admTree w z G).filter (fun d =>
    Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  have hsplit : S_all = S_two ∪ S_ge4 := by
    ext d
    simp only [S_all, S_two, S_ge4, mem_union, mem_filter]
    constructor
    · rintro ⟨hd, hev, h2, hhi, hmin, hga, hgb⟩
      rcases eq_or_lt_of_le h2 with hc2 | hcgt
      · exact Or.inl ⟨hd, hc2.symm, hmin, hga, hgb⟩
      · have h4 : 4 ≤ d.card := by rw [Nat.even_iff] at hev; omega
        exact Or.inr ⟨hd, hev, h4, hhi, hmin, hga, hgb⟩
    · rintro (⟨hd, hc2, hmin, hga, hgb⟩ | ⟨hd, hev, h4, hhi, hmin, hga, hgb⟩)
      · exact ⟨hd, by rw [hc2]; exact even_two, by omega, by omega, hmin, hga, hgb⟩
      · exact ⟨hd, hev, by omega, hhi, hmin, hga, hgb⟩
  have hdisj : Disjoint S_two S_ge4 := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    have := (mem_filter.mp h1).2.1
    have := (mem_filter.mp h2).2.2.1
    omega
  unfold evenMass evenMassTwo oddMass
  change (p : ℝ) * ∑ d ∈ S_all, (prodR d)⁻¹ ≤
    (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ + _
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  refine add_le_add le_rfl ?_
  let S_odd : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    ¬ Even d'.card ∧ 3 ≤ d'.card ∧ d'.card ≤ 2 * m + 1 ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ)
  have hpw : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_odd := by
    intro q₁ _ q₂ _ hne_q
    rw [Function.onFun, Finset.disjoint_left]
    intro d' h1 h2
    obtain ⟨_, _, _, _, ⟨hne₁, hm₁⟩, _, _⟩ := mem_filter.mp h1
    obtain ⟨_, _, _, _, ⟨hne₂, hm₂⟩, _, _⟩ := mem_filter.mp h2
    exact hne_q (hm₁.symm.trans hm₂)
  have hrhs : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * ((q : ℝ) * ∑ d' ∈ S_odd q, (prodR d')⁻¹) =
      ∑ d' ∈ ((primeSet w z).filter (p < ·)).biUnion S_odd, (prodR d')⁻¹ := by
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl
    intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrhs, Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_ge4, d.erase p ∈ ((primeSet w z).filter (p < ·)).biUnion S_odd ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, heven, hcard4, hcardhi, ⟨hne, hmin⟩, hga, hgb⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by
      rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
      (Ne.symm (Finset.ne_of_mem_erase hqd'))
    refine ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
      mem_filter.mpr ⟨hd'T, ?_, by omega, by omega, ⟨hd'ne, rfl⟩, ?_, ?_⟩⟩, ?_⟩
    · rw [Nat.even_iff] at heven ⊢; omega
    · rw [gapOf_erase hpd] at hga; linarith
    · rw [gapOf_erase hpd] at hgb; linarith
    · unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsum_eq' : ∑ d ∈ S_ge4, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_ge4, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_ge4, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_ge4.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm
    refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hmin₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hmin₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hmin₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hmin₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_ge4.image (fun d => d.erase p) ⊆ ((primeSet w z).filter (p < ·)).biUnion S_odd := by
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'
    exact (hinj_map d hd).1
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹)
    himg_sub (fun d' _ _ => by unfold prodR; positivity)

lemma evenMassTwo_eq_zero_of_lt {w z G : ℝ} (hw : 1 < w) (a Δ : ℝ) {p : ℕ}
    (h : a + Δ + pExp w p < G - Real.log z / Real.log w) :
    evenMassTwo w z G a Δ p = 0 := by
  unfold evenMassTwo
  have hEmpty : (admTree w z G).filter (fun d =>
      d.card = 2 ∧ (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd hcond
    rcases hcond with ⟨hcard2, ⟨hne, hmin⟩, _, hgb⟩
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hd).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hcard_er : (d.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpd, hcard2]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq_er : q ∈ d.erase p := by rw [hq_eq]; exact mem_singleton_self q
    have hqd : q ∈ d := Finset.mem_of_mem_erase hq_er
    have hqp : q ≠ p := Finset.ne_of_mem_erase hq_er
    have hdeq : d = {p, q} := by rw [← Finset.insert_erase hpd, hq_eq]
    have hgap : gapOf w G d = G - (pExp w p + pExp w q) := by
      unfold gapOf; rw [hdeq, Finset.sum_pair hqp.symm]
    have heq_le : pExp w q ≤ Real.log z / Real.log w := (mem_primeSet_spec hw (hsub hqd)).2.2.2.2
    linarith
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma evenMassTwo_le {w z : ℝ} (G : ℝ) (hw : 4 ≤ w) (a : ℝ) {p : ℕ} (hp : p ∈ primeSet w z) :
    let Δ := 1 / Real.log w
    evenMassTwo w z G a Δ p ≤
      (4 * CM + 4) * Δ / max (pExp w p) (G - a - Δ - pExp w p) := by
  intro Δ
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hp_spec := mem_primeSet_spec hw1 hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
  have hy1 : 1 < pExp w p := hp_spec.2.2.2.1
  let y := pExp w p
  let u₁ := max y (G - a - Δ - y)
  let u₂ := G - a - y
  have hu₁_ge1 : 1 ≤ u₁ := le_trans hy1.le (le_max_left _ _)
  have hu₁_pos : 0 < u₁ := by linarith
  let S_two := (admTree w z G).filter (fun d =>
    d.card = 2 ∧ (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let Q_all := (primeSet w z).filter (fun q => u₁ ≤ pExp w q ∧ pExp w q ≤ u₂)
  let Q_gt := Q_all.filter (fun q => u₁ < pExp w q)
  let Q_eq := Q_all.filter (fun q => pExp w q = u₁)
  by_cases h12 : u₁ ≤ u₂
  · have hsum_le : evenMassTwo w z G a Δ p ≤ ∑ q ∈ Q_all, (q : ℝ)⁻¹ := by
      unfold evenMassTwo
      change (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ ≤ ∑ q ∈ Q_all, (q : ℝ)⁻¹
      rw [Finset.mul_sum]
      have hmap : ∀ d ∈ S_two, ∃ q ∈ Q_all, d = {p, q} ∧ p < q ∧ (p : ℝ) * (prodR d)⁻¹ = (q : ℝ)⁻¹ := by
        intro d hd
        obtain ⟨hdT, hcard2, ⟨hne, hmin⟩, hga, hgb⟩ := mem_filter.mp hd
        have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
        have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
        have hcard_er : (d.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpd, hcard2]
        obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
        have hq_er : q ∈ d.erase p := by rw [hq_eq]; exact mem_singleton_self q
        have hqd : q ∈ d := Finset.mem_of_mem_erase hq_er
        have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
          (Ne.symm (Finset.ne_of_mem_erase hq_er))
        have hdeq : d = {p, q} := by rw [← Finset.insert_erase hpd, hq_eq]
        have hgap : gapOf w G d = G - (y + pExp w q) := by
          unfold gapOf; rw [hdeq, Finset.sum_pair (by omega : p ≠ q)]
        have hy_lt_q : y < pExp w q := by
          unfold y pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        have hu1_le : u₁ ≤ pExp w q := max_le hy_lt_q.le (by linarith)
        have hle_u2 : pExp w q ≤ u₂ := by linarith
        refine ⟨q, mem_filter.mpr ⟨hsub hqd, hu1_le, hle_u2⟩, hdeq, hpq, ?_⟩
        unfold prodR
        rw [hdeq, Finset.prod_pair (by omega : p ≠ q), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hp_pos.ne', one_mul]
      let f_q : Finset ℕ → ℕ := fun d => if h : (d.erase p).Nonempty then (d.erase p).min' h else 0
      have himg_sub : S_two.image f_q ⊆ Q_all := by
        intro q hq
        obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
        obtain ⟨q', hq'Q, hdeq, hpq', _⟩ := hmap d hd
        have her : d.erase p = {q'} := by rw [hdeq, Finset.erase_insert (by simp; omega)]
        have hf : f_q d = q' := by dsimp [f_q]; rw [her]; simp
        rwa [hf]
      have hcongr : ∑ d ∈ S_two, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_two, (f_q d : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro d hd
        obtain ⟨q', _, hdeq, hpq', hval⟩ := hmap d hd
        have her : d.erase p = {q'} := by rw [hdeq, Finset.erase_insert (by simp; omega)]
        have hf : f_q d = q' := by dsimp [f_q]; rw [her]; simp
        rw [hf, hval]
      rw [hcongr]
      have hbij : ∑ d ∈ S_two, (f_q d : ℝ)⁻¹ = ∑ q ∈ S_two.image f_q, (q : ℝ)⁻¹ := by
        symm
        refine Finset.sum_image ?_
        intro d₁ h₁ d₂ h₂ heq
        obtain ⟨q₁, _, hd₁, hpq₁, _⟩ := hmap d₁ h₁
        obtain ⟨q₂, _, hd₂, hpq₂, _⟩ := hmap d₂ h₂
        have hf1 : f_q d₁ = q₁ := by dsimp [f_q]; rw [hd₁, Finset.erase_insert (by simp; omega)]; simp
        have hf2 : f_q d₂ = q₂ := by dsimp [f_q]; rw [hd₂, Finset.erase_insert (by simp; omega)]; simp
        rw [hf1, hf2] at heq
        rw [hd₁, hd₂, heq]
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹)
        himg_sub (fun _ _ _ => by positivity)
    -- Split `Q_all` into `Q_gt` and `Q_eq`
    have hQ_sub : Q_all ⊆ Q_gt ∪ Q_eq := by
      intro q hq
      have hlo := (mem_filter.mp hq).2.1
      rcases eq_or_lt_of_le hlo with heq | hlt
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, heq.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hq, hlt⟩)
    have hQ_split : ∑ q ∈ Q_all, (q : ℝ)⁻¹ ≤ (∑ q ∈ Q_gt, (q : ℝ)⁻¹) + ∑ q ∈ Q_eq, (q : ℝ)⁻¹ :=
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) hQ_sub
        (fun _ _ _ => by positivity)).trans (sum_union_le_of_nonneg (f := fun q : ℕ => (q : ℝ)⁻¹) (fun _ => by positivity))
    -- `Q_eq` has at most 1 element, whose reciprocal is ≤ Δ / u₁
    have hQ_eq_le : ∑ q ∈ Q_eq, (q : ℝ)⁻¹ ≤ Δ / u₁ := by
      have hcard_le1 : Q_eq.card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro q₁ h₁ q₂ h₂
        have he1 := (mem_filter.mp h₁).2
        have he2 := (mem_filter.mp h₂).2
        have hp1 : (0 : ℝ) < (q₁ : ℝ) := by
          exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp (mem_filter.mp h₁).1).1).1.pos
        have hp2 : (0 : ℝ) < (q₂ : ℝ) := by
          exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp (mem_filter.mp h₂).1).1).1.pos
        have hlog_eq : Real.log (q₁ : ℝ) = Real.log (q₂ : ℝ) := by
          unfold pExp at he1 he2
          have := he1.trans he2.symm
          exact (div_left_inj' hlw.ne').mp this
        exact_mod_cast (Real.log_injOn_pos hp1 hp2 hlog_eq)
      rcases Q_eq.eq_empty_or_nonempty with hEmp | ⟨q, hq⟩
      · rw [hEmp, Finset.sum_empty]; positivity
      · have hsing : Q_eq = {q} := Finset.card_le_one.mp hcard_le1 |> fun h =>
          Finset.ext fun x => ⟨fun hx => mem_singleton.mpr (h x hx q hq), fun hx => (mem_singleton.mp hx) ▸ hq⟩
        rw [hsing, Finset.sum_singleton]
        have heq : pExp w q = u₁ := (mem_filter.mp hq).2
        have hqpos : (0 : ℝ) < (q : ℝ) := by
          exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp (mem_filter.mp hq).1).1).1.pos
        have hq_ge : Real.log w * u₁ ≤ (q : ℝ) := by
          have h1 : Real.log (q : ℝ) = u₁ * Real.log w := by
            unfold pExp at heq; exact (div_eq_iff hlw.ne').mp heq
          have h2 := Real.add_one_le_exp (Real.log (q : ℝ))
          rw [Real.exp_log hqpos, h1] at h2
          linarith
        dsimp [Δ]
        rw [div_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le (mul_pos hlw hu₁_pos) hq_ge
    -- `Q_gt` bounded by `sum_inv_p_e_le`
    have hm := sum_inv_p_e_le hw hu₁_ge1 h12 Q_gt (fun q hq => by
      obtain ⟨hq_all, hgt⟩ := mem_filter.mp hq
      obtain ⟨hqP, _, hhi⟩ := mem_filter.mp hq_all
      exact ⟨(mem_primeSet_spec hw1 hqP).1, hgt, hhi⟩)
    have hdiff : u₂ - u₁ ≤ Δ := by
      have : G - a - Δ - y ≤ u₁ := le_max_right _ _
      dsimp [u₂]; linarith
    have h1 : (u₂ - u₁) / u₁ ≤ Δ / u₁ := div_le_div_of_nonneg_right hdiff hu₁_pos.le
    have h2 : (4 * CM + 2) / (u₁ * Real.log w) = (4 * CM + 2) * Δ / u₁ := by
      dsimp [Δ]; field_simp
    have h3 : Δ / u₁ + (4 * CM + 2) * Δ / u₁ + Δ / u₁ = (4 * CM + 4) * Δ / u₁ := by ring
    linarith
  · have hEmpty : S_two = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hcond
      rcases hcond with ⟨hcard2, ⟨hne, hmin⟩, hga, hgb⟩
      have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hd).1
      have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
      have hcard_er : (d.erase p).card = 1 := by rw [Finset.card_erase_of_mem hpd, hcard2]
      obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
      have hq_er : q ∈ d.erase p := by rw [hq_eq]; exact mem_singleton_self q
      have hqd : q ∈ d := Finset.mem_of_mem_erase hq_er
      have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd)
        (Ne.symm (Finset.ne_of_mem_erase hq_er))
      have hdeq : d = {p, q} := by rw [← Finset.insert_erase hpd, hq_eq]
      have hgap : gapOf w G d = G - (y + pExp w q) := by
        unfold gapOf; rw [hdeq, Finset.sum_pair (by omega : p ≠ q)]
      have hy_lt_q : y < pExp w q := by
        unfold y pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
      have hu1_le : u₁ ≤ pExp w q := max_le hy_lt_q.le (by linarith)
      linarith
    unfold evenMassTwo
    change (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ ≤ _
    rw [hEmpty, Finset.sum_empty, mul_zero]
    have hcm0 : 0 ≤ CM := CM_pos.le
    positivity

noncomputable def cA : ℝ := 8 * CM + 4
noncomputable def cDelta : ℝ := 1 + 9 * cA
noncomputable def cStep : ℝ := 4 * cA + (2 * CM + 1) + 8 * cDelta
noncomputable def cInit : ℝ := 18 * (4 * CM + 4)

lemma cInit_pos : 0 < cInit := by unfold cInit; linarith [CM_pos]
lemma cStep_pos : 0 < cStep := by unfold cStep cDelta cA; linarith [CM_pos]

set_option maxHeartbeats 600000 in

private lemma oddMass_step_of_even {w z G Ck : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hCk_pos : 0 < Ck) (k : ℕ)
    (hEven : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
        evenMass w z G k a Δ p ≤
          Ck / B ^ 2 *
            (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
      oddMass w z G k a' Δ q ≤
        Ck / B ^ 2 *
          (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
            max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
              (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)
          else 0) := by
  intro B Δ a' ha' q hq
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  let x := pExp w q
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hq).2.2.2.1
  by_cases hact : x < a' + Δ ∧ a' < G - 3 * x
  · rw [if_pos hact]
    have hstep := oddMass_le_sum_evenMass (G := G) hw1 k a' Δ hq
    let U := (a' + x + Δ) / 2
    have hxU : x < U := by dsimp [U]; linarith
    let S_r := (primeSet w z).filter (fun r => q < r ∧ 2 * pExp w r ≤ a' + x + Δ)
    have hsum_le : ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
        Ck / B ^ 2 * cubicQ (a' + x) Δ *
          ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
      rw [Finset.mul_sum]
      have h1 : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
          ∑ r ∈ (primeSet w z).filter (q < ·),
            (if 2 * pExp w r ≤ a' + x + Δ then
              Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
            else 0) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrP : r ∈ primeSet w z := (mem_filter.mp hr).1
        have hih := hEven (a' + x) (by linarith) r hrP
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
        refine hmul.trans ?_
        split_ifs with h1' h2' h2'
        · apply le_of_eq; ring
        · exfalso; exact h2' h1'.1
        · have ha'x : 0 ≤ a' + x := by linarith
          have hr_pos : 0 < pExp w r := by linarith [(mem_primeSet_spec hw1 hrP).2.2.2.1]
          have hq_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg ha'x hΔ_pos.le
          simp only [mul_zero]; positivity
        · simp
      have h2 : ∑ r ∈ (primeSet w z).filter (q < ·),
          (if 2 * pExp w r ≤ a' + x + Δ then
            Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
          else 0) =
          ∑ r ∈ S_r, Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r)) := by
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [S_r, mem_filter]; tauto
      exact h1.trans_eq h2
    have hS_r_spec : ∀ r ∈ S_r, r.Prime ∧ x < Real.log (r : ℝ) / Real.log w ∧
        Real.log (r : ℝ) / Real.log w ≤ U := by
      intro r hr
      obtain ⟨hrP, hqr, hle⟩ := mem_filter.mp hr
      have hr_spec := mem_primeSet_spec hw1 hrP
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
      have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
        unfold x pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
      exact ⟨hr_spec.1, hx_lt_r, by dsimp [U]; unfold pExp at hle; linarith⟩
    have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r hS_r_spec
    have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
        (1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) := by
      have heq : 1 / U = 2 / (a' + x + Δ) := by
        dsimp [U]; have : a' + x + Δ ≠ 0 := by linarith
        field_simp
      unfold pExp cA; linarith
    have hq_ax_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hprod1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) ≤
        max 0 (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
      have hs_pos : 0 < a' + x + Δ := by linarith
      have hdiv_ge : Δ * (a' + x) ≤ cubicQ (a' + x) Δ / (a' + x + Δ) := by
        rw [le_div_iff₀ hs_pos, cubicQ_eq]
        have : Δ ^ 3 / 3 ≥ 0 := by positivity
        nlinarith
      have hstep1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) =
          cubicQ (a' + x) Δ / x - 2 * (cubicQ (a' + x) Δ / (a' + x + Δ)) := by ring
      have hstep2 : cubicQ (a' + x) Δ / x - 2 * (Δ * (a' + x)) =
          (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
        rw [cubicQ_eq, cubicQ_eq]
        have hx0 : x ≠ 0 := by linarith
        field_simp; ring
      have hmax := le_max_right (0 : ℝ) (cubicQ a' Δ / x - Δ * x)
      linarith
    have ha'74 : (7 : ℝ) / 4 ≤ a' := by linarith
    have hx_le : x ≤ a' + 1 / 4 := by linarith
    have hΔ2_le : Δ ^ 2 ≤ Δ * (cubicQ a' Δ / x) := by
      have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a') hΔ_pos.le
      have h1 : 1 ≤ a' ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
      have h2 : Δ ≤ cubicQ a' Δ / x := by
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a' ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a' ^ 2) / x := by ring
          _ ≤ cubicQ a' Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
      nlinarith
    have hq9 : cubicQ (a' + x) Δ ≤ 9 * cubicQ a' Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have hax : a' + x ≤ 3 * a' := by linarith
      have h1 : (a' + x) ^ 2 + (a' + x) * Δ + Δ ^ 2 / 3 ≤
          9 * (a' ^ 2 + a' * Δ + Δ ^ 2 / 3) := by nlinarith
      nlinarith
    have herr_le : cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w)) ≤
        (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by
      have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
        div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
      calc cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w))
          ≤ (9 * cubicQ a' Δ) * (cA / (x * Real.log w)) :=
            mul_le_mul hq9 h1 (by positivity)
              (mul_nonneg (by norm_num) (cubicQ_nonneg (by linarith) hΔ_pos.le))
        _ = (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by ring
    have hΔ_eq : Δ * (cubicQ a' Δ / x) = (1 / Real.log w) * (cubicQ a' Δ / x) := by dsimp [Δ]
    have hcDelta_eq : (1 / Real.log w) * (cubicQ a' Δ / x) + (9 * cA / Real.log w) * (cubicQ a' Δ / x) =
        (cDelta / Real.log w) * (cubicQ a' Δ / x) := by unfold cDelta; ring
    have hcomb : cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) ≤
        max 0 (cubicQ a' Δ / x - Δ * x) + (cDelta / Real.log w) * (cubicQ a' Δ / x) := by
      rw [mul_add]; linarith
    have hfinal := (hstep.trans hsum_le).trans
      (mul_le_mul_of_nonneg_left hm'
        (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hq_ax_nn))
    have hassoc : Ck / B ^ 2 * cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) =
        Ck / B ^ 2 * (cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w))) := by ring
    rw [hassoc] at hfinal
    exact hfinal.trans (mul_le_mul_of_nonneg_left hcomb (div_nonneg hCk_pos.le (sq_nonneg B)))
  · rw [if_neg hact, mul_zero]
    have hout : G - 3 * x ≤ a' ∨ a' + Δ ≤ x := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [oddMass_zero_of_out hw1 k a' Δ hq hout]

set_option maxHeartbeats 600000 in

private lemma evenMass_step_of_odd {w z G Ck : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hCk_ge : cInit ≤ Ck) (k : ℕ)
    (hOdd : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
        oddMass w z G k a' Δ q ≤
          Ck / B ^ 2 *
            (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
              max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
                (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)
            else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      evenMass w z G (k + 1) a Δ p ≤
        Ck * (1 + cStep / Real.log w) / B ^ 2 *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ a ha p hp
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hCk_pos : 0 < Ck := cInit_pos.trans_le hCk_ge
  have hB_pow_eq_z : w ^ B = z := by
    rw [Real.rpow_def_of_pos hw0]
    have : Real.log w * B = Real.log z := by dsimp [B]; field_simp
    rw [this, Real.exp_log hz]
  let y := pExp w p
  have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
  by_cases hact : 2 * y ≤ a + Δ ∧ a < G - 2 * y
  · rw [if_pos hact]
    have hdecomp := evenMass_succ_le (G := G) hw1 k a Δ hp
    have ha74 : (7 : ℝ) / 4 ≤ a := by linarith
    have hy_le_a : y ≤ a := by linarith
    have hQa_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    let V : ℝ := min (a + y + Δ) ((G - a - y) / 3)
    have hV_le_B : V ≤ B := (min_le_right _ _).trans (by linarith)
    by_cases hyV : y < V
    · have hV_pos : 0 < V := by linarith
      let R0 : ℝ := Real.sqrt (cubicQ (a + y) Δ / Δ)
      have hQay_div : cubicQ (a + y) Δ / Δ = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
        rw [cubicQ_eq]; field_simp
      have hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
        dsimp [R0]; rw [Real.sq_sqrt (by rw [hQay_div]; positivity), hQay_div]
      have hR0_gt : a + y + Δ / 2 < R0 := by
        have h1 : (a + y + Δ / 2) ^ 2 < R0 ^ 2 := by
          rw [hR0_sq]; nlinarith [sq_pos_of_pos hΔ_pos]
        have h2 : 0 ≤ a + y + Δ / 2 := by linarith
        nlinarith [Real.sqrt_nonneg (cubicQ (a + y) Δ / Δ)]
      have hR0_pos : 0 < R0 := by linarith
      let W : ℝ := min V R0
      have hyW : y < W := lt_min hyV (by linarith)
      have hW_le_B : W ≤ B := (min_le_left _ _).trans hV_le_B
      have hW_pow_z : w ^ W ≤ z := by
        calc w ^ W ≤ w ^ B := Real.rpow_le_rpow_of_exponent_le hw1.le hW_le_B
          _ = z := hB_pow_eq_z
      let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < V)
      let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < W)
      have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
          Ck / B ^ 2 * (
            (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
             Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
            (cDelta / Real.log w) * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))) := by
        have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
            Ck / B ^ 2 * (
              (if y < pExp w q ∧ pExp w q < W then
                Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
              else 0) +
              (if y < pExp w q ∧ pExp w q < V then
                (cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0)) := by
          intro q hq
          have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
          have hpq : p < q := (mem_filter.mp hq).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
          have hy_lt_q : y < pExp w q := by
            unfold y pExp
            exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
          have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
          have ho := hOdd (a + y) (by linarith) q hqP
          have hmul := mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
          refine hmul.trans ?_
          have hiffV : (pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q) ↔
              (y < pExp w q ∧ pExp w q < V) := by
            dsimp [V]; rw [lt_min_iff]
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨hy_lt_q, h1, by linarith⟩
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
          by_cases hV : y < pExp w q ∧ pExp w q < V
          · rw [if_pos (hiffV.mpr hV), if_pos hV]
            have hrearr : (q : ℝ)⁻¹ * (Ck / B ^ 2 * (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q))) =
                Ck / B ^ 2 * ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                  cDelta / Real.log w * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))) := by ring
            rw [hrearr]
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hCk_pos.le (sq_nonneg B))
            refine add_le_add ?_ le_rfl
            have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
            by_cases hW : y < pExp w q ∧ pExp w q < W
            · rw [if_pos hW]
              have hltR : pExp w q < R0 := hW.2.trans_le (min_le_right _ _)
              have hpos_diff : 0 ≤ cubicQ (a + y) Δ / pExp w q - Δ * pExp w q := by
                rw [hQay_eq, sub_nonneg, le_div_iff₀ (by linarith only [hq1])]
                have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hltR]
                have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
              rw [max_eq_right hpos_diff, hQay_eq]
              apply le_of_eq; ring
            · rw [if_neg hW]
              have hgeR : R0 ≤ pExp w q := by
                by_contra hlt; push Not at hlt
                exact hW ⟨hy_lt_q, lt_min hV.2 hlt⟩
              have hle0 : cubicQ (a + y) Δ / pExp w q - Δ * pExp w q ≤ 0 := by
                rw [hQay_eq, sub_nonpos, div_le_iff₀ (by linarith only [hq1])]
                have hsq : R0 ^ 2 ≤ (pExp w q) ^ 2 := by nlinarith only [hR0_pos, hgeR]
                have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
              rw [max_eq_left hle0, mul_zero]
          · rw [if_neg (mt hiffV.mp hV), if_neg hV]
            have hnW : ¬ (y < pExp w q ∧ pExp w q < W) := fun h => hV ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
            rw [if_neg hnW]; simp
        have hsum1 := Finset.sum_le_sum hq_step
        rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
        have hSW_eq : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < W then
              Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
            else 0) =
            Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
              Δ * (∑ q ∈ SW, pExp w q / (q : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hset : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < W) = SW := by
            ext q; simp only [SW, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqW⟩; exact ⟨hqP, hyq, hqW⟩
            · rintro ⟨hqP, hyq, hqW⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqW⟩
          rw [hset]
        have hSV_eq : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < V then
              (cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
            else 0) =
            (cDelta / Real.log w) * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
          have hset : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < V) = SV := by
            ext q; simp only [SV, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
            · rintro ⟨hqP, hyq, hqV⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqV⟩
          rw [hset]
        rw [hSW_eq, hSV_eq] at hsum1
        exact hsum1
      have hm1 : ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
          (1 / y - 1 / W) + cA / (y ^ 2 * Real.log w) := by
        unfold pExp cA
        exact sum_inv_p_mul_e_le hw hy1.le hyW SW (fun q hq => by
          obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
          exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
      have hm2 : (W - y) - (2 * CM + 1) / Real.log w ≤ ∑ q ∈ SW, pExp w q / (q : ℝ) := by
        exact sum_e_div_p_ge hw hy1.le hyW hW_pow_z
      have hm3 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
        have h1 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
            (1 / y - 1 / V) + cA / (y ^ 2 * Real.log w) := by
          unfold pExp cA
          exact sum_inv_p_mul_e_le hw hy1.le hyV SV (fun q hq => by
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
        have h2 : cA / (y ^ 2 * Real.log w) ≤ 1 / y := by
          have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
          rw [div_le_div_iff₀ (by positivity) (by linarith only [hy1])]
          have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
          nlinarith only [hlw_cA, hy2, hy1, hlw, hcA_nn]
        have h3 : 0 ≤ 1 / V := by positivity
        linarith only [h1, h2, h3, show (1 : ℝ) / y + 1 / y = 2 / y by ring]
      have hQ4 : cubicQ (a + y) Δ ≤ 4 * cubicQ a Δ := by
        rw [cubicQ_eq, cubicQ_eq]
        have h1 : (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 ≤
            4 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith only [hy_le_a, hy1, hΔ_pos]
        have h2 := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
        linarith only [h2]
      have hΔ_le_Q : Δ ≤ cubicQ a Δ / y := by
        have hq_ge := cubicQ_ge_mul_sq (by linarith only [ha74] : 0 ≤ a) hΔ_pos.le
        have h1 : 1 ≤ a ^ 2 / y := by
          rw [le_div_iff₀ (by linarith only [hy1] : 0 < y)]; nlinarith only [hy_le_a, hy1, ha74]
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a ^ 2 / y) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a ^ 2) / y := by ring
          _ ≤ cubicQ a Δ / y := div_le_div_of_nonneg_right hq_ge (by linarith only [hy1])
      have hR0y : Δ * (R0 - y) ^ 2 ≤ cubicQ a Δ := by
        have h1 : Δ * (R0 - y) ^ 2 = Δ * R0 ^ 2 - 2 * Δ * y * R0 + Δ * y ^ 2 := by ring
        have h2 : Δ * R0 ^ 2 - 2 * Δ * y * (a + y + Δ / 2) + Δ * y ^ 2 = cubicQ a Δ := by
          rw [hR0_sq, cubicQ_eq]; ring
        have hmul := mul_le_mul_of_nonneg_left hR0_gt.le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hy1] : 0 ≤ y))
        linarith only [h1, h2, hmul]
      have hmain_id : Δ * R0 ^ 2 * (1 / y - 1 / W) - Δ * (W - y) =
          Δ * (R0 - y) ^ 2 / y - Δ * (R0 - W) ^ 2 / W := by
        have hy0 : y ≠ 0 := by linarith only [hy1]
        have hW0 : W ≠ 0 := by linarith only [hy1, hyW]
        field_simp; ring
      have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
      have herr1 : Δ * R0 ^ 2 * (cA / (y ^ 2 * Real.log w)) ≤
          (4 * cA / Real.log w) * (cubicQ a Δ / y) := by
        have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
        rw [← hQay_eq]
        have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
        have h1 : cA / (y ^ 2 * Real.log w) ≤ cA / (y * Real.log w) :=
          div_le_div_of_nonneg_left hcA_nn (by positivity) (mul_le_mul_of_nonneg_right hy2 hlw.le)
        calc cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w))
            ≤ (4 * cubicQ a Δ) * (cA / (y * Real.log w)) :=
              mul_le_mul hQ4 h1 (by positivity) (mul_nonneg (by norm_num) hQa_nn)
          _ = (4 * cA / Real.log w) * (cubicQ a Δ / y) := by ring
      have herr2 : Δ * ((2 * CM + 1) / Real.log w) ≤
          ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
        have hcm_nn : 0 ≤ (2 * CM + 1) / Real.log w := div_nonneg (by linarith only [CM_pos]) hlw.le
        have hmul := mul_le_mul_of_nonneg_left hΔ_le_Q hcm_nn
        linarith only [hmul]
      have herr3 : (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
          (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
        have hcD_nn : 0 ≤ cDelta / Real.log w := div_nonneg (by unfold cDelta cA; linarith only [CM_pos]) hlw.le
        calc (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
            ≤ (cDelta / Real.log w) * (4 * cubicQ a Δ) * (2 / y) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hQ4 hcD_nn) hm3
                (Finset.sum_nonneg (fun q hq => by
                  have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                (mul_nonneg hcD_nn (mul_nonneg (by norm_num) hQa_nn))
          _ = (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by ring
      have hpart1_le : Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
          Δ * (∑ q ∈ SW, pExp w q / (q : ℝ)) ≤
          cubicQ a Δ / y - Δ * (R0 - W) ^ 2 / W +
            (4 * cA / Real.log w) * (cubicQ a Δ / y) +
            ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
        have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ Δ * R0 ^ 2)
        have h2 := mul_le_mul_of_nonneg_left hm2 hΔ_pos.le
        have h3 : Δ * (R0 - y) ^ 2 / y ≤ cubicQ a Δ / y :=
          div_le_div_of_nonneg_right hR0y (by linarith only [hy1])
        rw [mul_add] at h1
        linarith only [h1, h2, h3, hmain_id, herr1, herr2]
      have hstep_sum : (4 * cA / Real.log w) * (cubicQ a Δ / y) +
          ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
          (8 * cDelta / Real.log w) * (cubicQ a Δ / y) =
          (cStep / Real.log w) * (cubicQ a Δ / y) := by
        unfold cStep; ring
      have hK2_bound : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
          Ck * (1 + cStep / Real.log w) / B ^ 2 * (cubicQ a Δ / y) -
            Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by
        have h1 : (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
            Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
            (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (1 + cStep / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W := by
          linarith only [hpart1_le, herr3, hstep_sum,
            show (1 + cStep / Real.log w) * (cubicQ a Δ / y) = cubicQ a Δ / y + (cStep / Real.log w) * (cubicQ a Δ / y) by ring]
        have h2 := hOdd_sum.trans (mul_le_mul_of_nonneg_left h1 (div_nonneg hCk_pos.le (sq_nonneg B)))
        linarith only [h2, show Ck / B ^ 2 * ((1 + cStep / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W) =
          Ck * (1 + cStep / Real.log w) / B ^ 2 * (cubicQ a Δ / y) - Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) by ring]
      by_cases hlt : a + Δ + y < G - B
      · have he2_zero := evenMassTwo_eq_zero_of_lt hw1 a Δ hlt
        have hW_pos : 0 < W := by linarith only [hy1, hyW]
        have hdef_nn : 0 ≤ Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by positivity
        linarith only [hdecomp, he2_zero, hK2_bound, hdef_nn]
      · push Not at hlt
        have hay_ge : (71 : ℝ) / 80 * B ≤ a + y := by linarith only [hlt, hG_lo, hΔ_le, hB]
        have hhi_le : (G - a - y) / 3 ≤ (97 : ℝ) / 240 * B := by linarith only [hay_ge, hG_hi]
        have hW_eq : W = (G - a - y) / 3 := by
          dsimp [W, V]
          have h1 : (G - a - y) / 3 ≤ a + y + Δ := by linarith only [hay_ge, hhi_le, hΔ_pos, hB]
          have h2 : (G - a - y) / 3 ≤ R0 := by linarith only [hR0_gt, hay_ge, hhi_le, hΔ_pos, hB]
          rw [min_eq_right h1, min_eq_left h2]
        have hR0W : B / 3 ≤ R0 - W := by linarith only [hR0_gt, hay_ge, hW_eq, hhi_le, hΔ_pos, hB]
        have hW_pos : 0 < W := by linarith only [hy1, hyW]
        have hdef_ge : (Ck / 9) * Δ / W ≤ Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by
          have hsq : B ^ 2 / 9 ≤ (R0 - W) ^ 2 := by nlinarith only [hR0W, hBpos]
          have h1 : (Ck / 9) * Δ / W = Ck / B ^ 2 * (Δ * (B ^ 2 / 9) / W) := by field_simp
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hCk_pos.le (sq_nonneg B))
          apply div_le_div_of_nonneg_right _ hW_pos.le
          exact mul_le_mul_of_nonneg_left hsq hΔ_pos.le
        have hmax_ge : 2 * W ≤ max y (G - a - Δ - y) := by
          have h1 : 3 * W = G - a - y := by rw [hW_eq]; ring
          have hW1 : 1 < W := hy1.trans hyW
          have h2 : 2 * W ≤ G - a - Δ - y := by linarith only [h1, hW1, hΔ_le]
          exact h2.trans (le_max_right _ _)
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2_le : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / (2 * W) :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith only [hW_pos]) hmax_ge)
        have hdom : (4 * CM + 4) * Δ / (2 * W) ≤ (Ck / 9) * Δ / W := by
          have h1 : (4 * CM + 4) * Δ / (2 * W) = ((4 * CM + 4) / 2) * (Δ / W) := by ring
          have h2 : (Ck / 9) * Δ / W = (Ck / 9) * (Δ / W) := by ring
          rw [h1, h2]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          unfold cInit at hCk_ge; linarith only [hCk_ge, CM_pos]
        linarith only [hdecomp, hK2_bound, hdef_ge, he2_le, hdom]
    · push Not at hyV
      have hsum_zero : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
        have hpq : p < q := (mem_filter.mp hq).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
        have hy_lt_q : y < pExp w q := by
          unfold y pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        have hV_le_q : V < pExp w q := hyV.trans_lt hy_lt_q
        have hout : G - 3 * pExp w q ≤ a + y ∨ a + y + Δ ≤ pExp w q := by
          dsimp [V] at hV_le_q
          rcases min_cases (a + y + Δ) ((G - a - y) / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hV_le_q; exact Or.inr hV_le_q.le
          · rw [hmin] at hV_le_q; exact Or.inl (by linarith)
        rw [oddMass_zero_of_out hw1 k (a + y) Δ hqP hout, mul_zero]
      rw [hsum_zero, add_zero] at hdecomp
      by_cases hlt : a + Δ + y < G - B
      · rw [evenMassTwo_eq_zero_of_lt hw1 a Δ hlt] at hdecomp
        have hstep_pos : 0 < 1 + cStep / Real.log w := by have := cStep_pos; positivity
        exact hdecomp.trans (by positivity)
      · push Not at hlt
        have ha_ge_half : B / 2 ≤ a := by linarith
        have hq_ge : Δ * (B ^ 2 / 4) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq (by linarith : 0 ≤ a) hΔ_pos.le
          have h2 : B ^ 2 / 4 ≤ a ^ 2 := by nlinarith
          nlinarith
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
        have hstep_ge1 : 1 ≤ 1 + cStep / Real.log w := by
          have := cStep_pos; linarith [div_nonneg this.le hlw.le]
        have hCk_succ : cInit ≤ Ck * (1 + cStep / Real.log w) := by nlinarith
        have hrhs : (cInit / 4) * Δ / y ≤ Ck * (1 + cStep / Real.log w) / B ^ 2 * (cubicQ a Δ / y) := by
          have h1 : (cInit / 4) * Δ / y = cInit / B ^ 2 * (Δ * (B ^ 2 / 4) / y) := by field_simp
          rw [h1]
          apply mul_le_mul (div_le_div_of_nonneg_right hCk_succ (sq_nonneg B))
            (div_le_div_of_nonneg_right hq_ge (by linarith)) (by positivity)
            (div_nonneg (mul_nonneg hCk_pos.le (by linarith)) (sq_nonneg B))
        have hcinit_eq : (cInit / 4) * Δ / y = (9 / 2 : ℝ) * ((4 * CM + 4) * Δ / y) := by unfold cInit; ring
        have hnn : 0 ≤ (4 * CM + 4) * Δ / y := by positivity
        linarith
  · rw [if_neg hact, mul_zero]
    have hout : G - 2 * y ≤ a ∨ a + Δ < 2 * y := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [evenMass_zero_of_out hw1 (k + 1) a Δ hp hout]

lemma evenMass_barrier_le {w z G : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (m : ℕ) (hm : 1 ≤ m) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      evenMass w z G m a Δ p ≤
        cInit * (1 + cStep / Real.log w) ^ (m - 1) / B ^ 2 *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hstep_ge1 : 1 ≤ 1 + cStep / Real.log w := by
    have : 0 ≤ cStep / Real.log w := div_nonneg cStep_pos.le hlw.le
    linarith
  induction m, hm using Nat.le_induction with
  | base =>
    intro a ha p hp
    simp only [Nat.sub_self, pow_zero, mul_one]
    have heq_two : evenMass w z G 1 a Δ p = evenMassTwo w z G a Δ p := by
      unfold evenMass evenMassTwo
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d; simp only [mem_filter]
      constructor
      · rintro ⟨hd, _, h2, hle, hrest⟩; exact ⟨hd, by omega, hrest⟩
      · rintro ⟨hd, hc2, hrest⟩; exact ⟨hd, by rw [hc2]; exact even_two, by omega, by omega, hrest⟩
    by_cases hact : 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p
    · rw [if_pos hact, heq_two]
      let y := pExp w p
      have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
      have ha_nn : 0 ≤ a := by linarith
      by_cases hlt : a + Δ + y < G - B
      · rw [evenMassTwo_eq_zero_of_lt hw1 a Δ hlt]
        have hq : 0 ≤ cubicQ a Δ := cubicQ_nonneg ha_nn hΔ_pos.le
        have := cInit_pos
        positivity
      · push Not at hlt
        have ha_ge_half : B / 2 ≤ a := by linarith
        have hq_ge : Δ * (B ^ 2 / 4) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq ha_nn hΔ_pos.le
          have h2 : B ^ 2 / 4 ≤ a ^ 2 := by nlinarith
          nlinarith
        have he2 := evenMassTwo_le G hw a hp
        have hmax_ge : y ≤ max y (G - a - Δ - y) := le_max_left _ _
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) hmax_ge)
        have hrhs : (cInit / 4) * Δ / y ≤ cInit / B ^ 2 * (cubicQ a Δ / y) := by
          have h1 : (cInit / 4) * Δ / y = cInit / B ^ 2 * (Δ * (B ^ 2 / 4) / y) := by field_simp
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg cInit_pos.le (sq_nonneg B))
          exact div_le_div_of_nonneg_right hq_ge (by linarith)
        have hcinit_eq : (cInit / 4) * Δ / y = (9 / 2 : ℝ) * ((4 * CM + 4) * Δ / y) := by unfold cInit; ring
        have hnn : 0 ≤ (4 * CM + 4) * Δ / y := by positivity
        linarith
    · rw [if_neg hact, mul_zero]
      have hout : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p := by
        by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
      rw [evenMass_zero_of_out hw1 1 a Δ hp hout]
  | succ k hk ih =>
    let Ck : ℝ := cInit * (1 + cStep / Real.log w) ^ (k - 1)
    have hCk_ge : cInit ≤ Ck := by
      dsimp [Ck]
      have hpow : 1 ≤ (1 + cStep / Real.log w) ^ (k - 1) := one_le_pow₀ hstep_ge1
      nlinarith [cInit_pos]
    have hCk_pos : 0 < Ck := cInit_pos.trans_le hCk_ge
    have hOdd := oddMass_step_of_even hw hlw_ge hB hCk_pos k ih
    have hEven := evenMass_step_of_odd hw hz hlw_ge hB hG_lo hG_hi hCk_ge k hOdd
    intro a ha p hp
    have hpow_eq : cInit * (1 + cStep / Real.log w) ^ (k + 1 - 1) =
        Ck * (1 + cStep / Real.log w) := by
      dsimp [Ck]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_eq]
    exact hEven a ha p hp

noncomputable def cSlab : ℝ := 4 * (1 + cDelta) * cInit * Real.exp (22 * cStep)

lemma cSlab_pos : 0 < cSlab := by
  unfold cSlab cDelta cA
  have := cInit_pos
  have := Real.exp_pos (22 * cStep)
  have := CM_pos
  positivity

set_option maxHeartbeats 600000 in

lemma oddMass_le_of_even_barrier {w z G : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (M : ℕ) (hM1 : 1 ≤ M) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let CM_val := cInit * (1 + cStep / Real.log w) ^ (M - 1)
    ∀ a : ℝ, 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      oddMass w z G M a Δ p ≤ (1 + cDelta) * CM_val / B ^ 2 * (cubicQ a Δ / pExp w p) := by
  intro B Δ CM_val a ha p hp
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hCM_pos : 0 < CM_val := by
    dsimp [CM_val]; have := cInit_pos; have := cStep_pos; positivity
  have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
  have hbar := evenMass_barrier_le hw hz hlw_ge hB hG_lo hG_hi M hM1
  let x := pExp w p
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hp).2.2.2.1
  by_cases hact : x < a + Δ
  · have hstep := oddMass_le_sum_evenMass (G := G) hw1 M a Δ hp
    let U := (a + x + Δ) / 2
    have hxU : x < U := by dsimp [U]; linarith
    let S_r := (primeSet w z).filter (fun r => p < r ∧ 2 * pExp w r ≤ a + x + Δ)
    have hsum_le : ∑ r ∈ (primeSet w z).filter (p < ·),
        (r : ℝ)⁻¹ * evenMass w z G M (a + x) Δ r ≤
        CM_val / B ^ 2 * cubicQ (a + x) Δ *
          ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
      rw [Finset.mul_sum]
      have h1 : ∑ r ∈ (primeSet w z).filter (p < ·),
          (r : ℝ)⁻¹ * evenMass w z G M (a + x) Δ r ≤
          ∑ r ∈ (primeSet w z).filter (p < ·),
            (if 2 * pExp w r ≤ a + x + Δ then
              CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
            else 0) := by
        apply Finset.sum_le_sum
        intro r hr
        have hrP := (mem_filter.mp hr).1
        have hih := hbar (a + x) (by linarith) r hrP
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
        refine hmul.trans ?_
        split_ifs with h1' h2' h2'
        · apply le_of_eq; dsimp [CM_val]; ring
        · exfalso; exact h2' h1'.1
        · have hr1 := (mem_primeSet_spec hw1 hrP).2.2.2.1
          have hq_nn := cubicQ_nonneg (by linarith : 0 ≤ a + x) hΔ_pos.le
          simp only [mul_zero]; positivity
        · simp
      have h2 : ∑ r ∈ (primeSet w z).filter (p < ·),
          (if 2 * pExp w r ≤ a + x + Δ then
            CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
          else 0) =
          ∑ r ∈ S_r, CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r)) := by
        rw [← Finset.sum_filter]
        congr 1; ext r; simp only [S_r, mem_filter]; tauto
      exact h1.trans_eq h2
    have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r (fun r hr => by
      obtain ⟨hrP, hpr, hle⟩ := mem_filter.mp hr
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
        unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpr)) hlw
      exact ⟨(mem_primeSet_spec hw1 hrP).1, hx_lt_r, by dsimp [U]; unfold pExp at hle; linarith⟩)
    have hq_ax_nn : 0 ≤ cubicQ (a + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
        (1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w) := by
      have heq : 1 / U = 2 / (a + x + Δ) := by
        dsimp [U]; have : a + x + Δ ≠ 0 := by linarith
        field_simp
      unfold pExp cA; linarith
    have hprod1 : cubicQ (a + x) Δ * (1 / x - 2 / (a + x + Δ)) ≤ cubicQ a Δ / x + Δ ^ 2 := by
      have hs_pos : 0 < a + x + Δ := by linarith
      have hdiv_ge : Δ * (a + x) ≤ cubicQ (a + x) Δ / (a + x + Δ) := by
        rw [le_div_iff₀ hs_pos, cubicQ_eq]; nlinarith [pow_nonneg hΔ_pos.le 3]
      have hstep1 : cubicQ (a + x) Δ * (1 / x - 2 / (a + x + Δ)) =
          cubicQ (a + x) Δ / x - 2 * (cubicQ (a + x) Δ / (a + x + Δ)) := by ring
      have hstep2 : cubicQ (a + x) Δ / x - 2 * (Δ * (a + x)) =
          (cubicQ a Δ / x - Δ * x) + Δ ^ 2 := by
        rw [cubicQ_eq, cubicQ_eq]
        have : x ≠ 0 := by linarith
        field_simp; ring
      have hxΔ : 0 ≤ Δ * x := by positivity
      linarith
    have hΔ2_le : Δ ^ 2 ≤ (1 / Real.log w) * (cubicQ a Δ / x) := by
      have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a) hΔ_pos.le
      have h1 : 1 ≤ a ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
      have h2 : Δ ≤ cubicQ a Δ / x := by
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a ^ 2) / x := by ring
          _ ≤ cubicQ a Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
      have hΔ_eq : Δ = 1 / Real.log w := rfl
      nlinarith
    have hq9 : cubicQ (a + x) Δ ≤ 9 * cubicQ a Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have : (a + x) ^ 2 + (a + x) * Δ + Δ ^ 2 / 3 ≤ 9 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith
      nlinarith
    have herr_le : cubicQ (a + x) Δ * (cA / (x ^ 2 * Real.log w)) ≤
        (9 * cA / Real.log w) * (cubicQ a Δ / x) := by
      have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
        div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
      calc cubicQ (a + x) Δ * (cA / (x ^ 2 * Real.log w))
          ≤ (9 * cubicQ a Δ) * (cA / (x * Real.log w)) :=
            mul_le_mul hq9 h1 (by positivity) (mul_nonneg (by norm_num) hQ_nn)
        _ = (9 * cA / Real.log w) * (cubicQ a Δ / x) := by ring
    have hcomb : cubicQ (a + x) Δ * ((1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w)) ≤
        (1 + cDelta) * (cubicQ a Δ / x) := by
      rw [mul_add]
      have h1 : (1 / Real.log w) * (cubicQ a Δ / x) + (9 * cA / Real.log w) * (cubicQ a Δ / x) =
          (cDelta / Real.log w) * (cubicQ a Δ / x) := by unfold cDelta; ring
      have h2 : cDelta / Real.log w ≤ cDelta := by
        rw [div_le_iff₀ hlw]; have : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
        nlinarith
      have h3 : 0 ≤ cubicQ a Δ / x := div_nonneg hQ_nn (by linarith)
      nlinarith
    have hfin := (hstep.trans hsum_le).trans
      (mul_le_mul_of_nonneg_left hm'
        (mul_nonneg (div_nonneg hCM_pos.le (sq_nonneg B)) hq_ax_nn))
    have hassoc : CM_val / B ^ 2 * cubicQ (a + x) Δ * ((1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w)) =
        CM_val / B ^ 2 * (cubicQ (a + x) Δ * ((1 / x - 2 / (a + x + Δ)) + cA / (x ^ 2 * Real.log w))) := by ring
    rw [hassoc] at hfin
    have h4 := hfin.trans (mul_le_mul_of_nonneg_left hcomb (div_nonneg hCM_pos.le (sq_nonneg B)))
    linarith [show CM_val / B ^ 2 * ((1 + cDelta) * (cubicQ a Δ / x)) =
      (1 + cDelta) * CM_val / B ^ 2 * (cubicQ a Δ / x) by ring]
  · push Not at hact
    rw [oddMass_zero_of_out hw1 M a Δ hp (Or.inr hact)]
    have : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
    positivity

set_option maxHeartbeats 600000 in
lemma slab_total_mass_le {w z G : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let M := ⌈11 * Real.log B⌉₊
    ∀ a : ℝ, 2 - Δ ≤ a →
      ∑ d ∈ (admTree w z G).filter (fun d =>
        2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ ≤
        cSlab / B ^ 2 * cubicQ a Δ := by
  intro B Δ M a ha
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith [Nat.le_ceil (11 * Real.log B)]
    exact_mod_cast this.le
  have hM_le : (M : ℝ) - 1 ≤ 22 * Real.log w := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 11 * Real.log B by linarith)
    linarith
  let CM_val := cInit * (1 + cStep / Real.log w) ^ (M - 1)
  have hCM_le : CM_val ≤ cInit * Real.exp (22 * cStep) := by
    dsimp [CM_val]
    apply mul_le_mul_of_nonneg_left _ cInit_pos.le
    have h1 : (1 + cStep / Real.log w) ^ (M - 1) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * (cStep / Real.log w)) := by
      rw [Real.exp_nat_mul]
      have hcS := cStep_pos.le
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (cStep / Real.log w)]) (M - 1)
    have h2 : ((M - 1 : ℕ) : ℝ) * (cStep / Real.log w) ≤ 22 * cStep := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      have : ((M : ℝ) - 1) * (cStep / Real.log w) ≤ (22 * Real.log w) * (cStep / Real.log w) :=
        mul_le_mul_of_nonneg_right hM_le (div_nonneg cStep_pos.le hlw.le)
      have heq : (22 * Real.log w) * (cStep / Real.log w) = 22 * cStep := by field_simp
      linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hCM_pos : 0 < CM_val := by
    dsimp [CM_val]
    have := cInit_pos; have := cStep_pos; positivity
  let S_all := (admTree w z G).filter (fun d =>
    2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_ev := S_all.filter (fun d => Even d.card)
  let S_od := S_all.filter (fun d => ¬ Even d.card)
  have hsplit : ∑ d ∈ S_all, (prodR d)⁻¹ = (∑ d ∈ S_ev, (prodR d)⁻¹) + ∑ d ∈ S_od, (prodR d)⁻¹ := by
    exact (Finset.sum_filter_add_sum_filter_not S_all (fun d => Even d.card) (fun d => (prodR d)⁻¹)).symm
  change ∑ d ∈ S_all, (prodR d)⁻¹ ≤ _
  rw [hsplit]
  have hev_le : ∑ d ∈ S_ev, (prodR d)⁻¹ ≤
      ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p := by
    have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p =
        ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
          Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold evenMass
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [hrhs]
    have hbi : S_ev = (primeSet w z).biUnion (fun p => (admTree w z G).filter (fun d =>
        Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      ext d
      simp only [S_ev, S_all, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨hdT, h2, hhi, hga, hgb⟩, hev⟩
        have hne : d.Nonempty := Finset.card_pos.mp (by omega)
        have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
        exact ⟨d.min' hne, hsub (Finset.min'_mem d hne), hdT, hev, h2, hhi, ⟨hne, rfl⟩, hga, hgb⟩
      · rintro ⟨p, _, hdT, hev, h2, hhi, _, hga, hgb⟩
        exact ⟨⟨hdT, h2, hhi, hga, hgb⟩, hev⟩
    have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
        Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      intro p₁ _ p₂ _ hne_p
      rw [Function.onFun, Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
      obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
      exact hne_p (hm₁.symm.trans hm₂)
    rw [hbi, Finset.sum_biUnion hpw]
  have hod_le : ∑ d ∈ S_od, (prodR d)⁻¹ ≤
      ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p := by
    have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p =
        ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
          ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold oddMass
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
    rw [hrhs]
    have hsub : S_od ⊆ (primeSet w z).biUnion (fun p => (admTree w z G).filter (fun d =>
        ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      intro d hd
      obtain ⟨hdSall, hodd⟩ := mem_filter.mp hd
      obtain ⟨hdT, h2, hhi, hga, hgb⟩ := mem_filter.mp hdSall
      have h3 : 3 ≤ d.card := by rw [Nat.even_iff] at hodd; omega
      have hne : d.Nonempty := Finset.card_pos.mp (by omega)
      have hsub' : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      exact mem_biUnion.mpr ⟨d.min' hne, hsub' (Finset.min'_mem d hne),
        mem_filter.mpr ⟨hdT, hodd, h3, by omega, ⟨hne, rfl⟩, hga, hgb⟩⟩
    have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
        ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
        (∃ hne : d.Nonempty, d.min' hne = p) ∧
        a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
      intro p₁ _ p₂ _ hne_p
      rw [Function.onFun, Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
      obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
      exact hne_p (hm₁.symm.trans hm₂)
    rw [← Finset.sum_biUnion hpw]
    exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub
      (fun d _ _ => by unfold prodR; positivity)
  have hsum_pe_le2 : ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
    have h1 := sum_inv_p_mul_e_le hw (le_refl (1 : ℝ)) (by linarith : (1 : ℝ) < B) (primeSet w z)
      (fun p hp => by
        have hs := mem_primeSet_spec hw1 hp
        exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩)
    unfold pExp
    have h2 : (8 * CM + 4) / (1 ^ 2 * Real.log w) ≤ 1 := by
      rw [one_pow, one_mul, div_le_one hlw]
      unfold cA at hlw_cA; linarith
    have h3 : 0 ≤ 1 / B := by positivity
    linarith
  have hbar := evenMass_barrier_le hw hz0 hlw_ge hB hG_lo hG_hi M hM1
  have hOdd_pt := oddMass_le_of_even_barrier hw hz0 hlw_ge hB hG_lo hG_hi M hM1 a ha
  have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
  have hev_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p ≤
      2 * CM_val / B ^ 2 * cubicQ a Δ := by
    calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p
        ≤ ∑ p ∈ primeSet w z, CM_val / B ^ 2 * cubicQ a Δ * ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 := mul_le_mul_of_nonneg_left (hbar a ha p hp) (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
          refine h1.trans ?_
          split_ifs
          · apply le_of_eq; dsimp [CM_val]; ring
          · rw [mul_zero, mul_zero]
            have := (mem_primeSet_spec hw1 hp).2.2.2.1
            positivity
      _ = CM_val / B ^ 2 * cubicQ a Δ * ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
          rw [← Finset.mul_sum]
      _ ≤ CM_val / B ^ 2 * cubicQ a Δ * 2 :=
          mul_le_mul_of_nonneg_left hsum_pe_le2 (by positivity)
      _ = 2 * CM_val / B ^ 2 * cubicQ a Δ := by ring
  have hod_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p ≤
      2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ := by
    calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p
        ≤ ∑ p ∈ primeSet w z, (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ *
            ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 := mul_le_mul_of_nonneg_left (hOdd_pt p hp) (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
          refine h1.trans_eq ?_; ring
      _ = (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ *
            ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by rw [← Finset.mul_sum]
      _ ≤ (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ * 2 :=
          mul_le_mul_of_nonneg_left hsum_pe_le2 (by
            have : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
            positivity)
      _ = 2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ := by ring
  have htot : (2 * CM_val / B ^ 2 * cubicQ a Δ) + (2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ) ≤
      cSlab / B ^ 2 * cubicQ a Δ := by
    have h1 : 2 * CM_val + 2 * (1 + cDelta) * CM_val ≤ 4 * (1 + cDelta) * (cInit * Real.exp (22 * cStep)) := by
      have hcD : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
      nlinarith
    have h2 : (2 * CM_val / B ^ 2 * cubicQ a Δ) + (2 * (1 + cDelta) * CM_val / B ^ 2 * cubicQ a Δ) =
        (2 * CM_val + 2 * (1 + cDelta) * CM_val) * (cubicQ a Δ / B ^ 2) := by ring
    have h3 : cSlab / B ^ 2 * cubicQ a Δ = (4 * (1 + cDelta) * (cInit * Real.exp (22 * cStep))) * (cubicQ a Δ / B ^ 2) := by
      unfold cSlab; ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (div_nonneg hQ_nn (sq_nonneg B))
  linarith only [hev_le, hod_le, hev_final, hod_final, htot]

lemma sum_cubicQ_range (a₀ Δ : ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ =
      ((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3 := by
  induction N with
  | zero => simp [cubicQ]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold cubicQ
    push_cast
    ring

set_option maxHeartbeats 600000 in

lemma tree_compact_mass_le {w z G k : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : max 20 (2 * k) ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hk : 3 ≤ k) :
    let B := Real.log z / Real.log w
    B ^ 2 * ∑ d ∈ (admTree w z G).filter (fun d => gapOf w G d ≤ k), (prodR d)⁻¹ ≤
      1 + cSlab * (k + 1) ^ 3 / 3 := by
  intro B
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hlw_cm : 4 * CM + 2 ≤ Real.log w := by unfold cA at hlw_cA; linarith [CM_pos]
  have hB20 : 20 ≤ B := (le_max_left _ _).trans hB
  have hB2k : 2 * k ≤ B := (le_max_right _ _).trans hB
  let Δ := 1 / Real.log w
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  let M := ⌈11 * Real.log B⌉₊
  let Sk := (admTree w z G).filter (fun d => gapOf w G d ≤ k)
  let Sk_mid := Sk.filter (fun d => 2 ≤ d.card ∧ d.card ≤ 2 * M)
  let Sk_hi := Sk.filter (fun d => 2 * M < d.card)
  have hSk_sub : Sk ⊆ Sk_mid ∪ Sk_hi := by
    intro d hd
    obtain ⟨hdT, hgk⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hcard2 : 2 ≤ d.card := by
      by_contra hlt; push Not at hlt
      interval_cases hc : d.card
      · have hde : d = ∅ := Finset.card_eq_zero.mp hc
        rw [hde] at hgk; simp only [gapOf, Finset.sum_empty, sub_zero] at hgk; linarith
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
        have hpP : p ∈ primeSet w z := hsub (mem_singleton_self p)
        have hep : pExp w p ≤ B := (mem_primeSet_spec hw1 hpP).2.2.2.2
        unfold gapOf at hgk; rw [Finset.sum_singleton] at hgk; linarith
    by_cases hM : d.card ≤ 2 * M
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hcard2, hM⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd, by omega⟩)
  have hsum_split : ∑ d ∈ Sk, (prodR d)⁻¹ ≤ (∑ d ∈ Sk_mid, (prodR d)⁻¹) + ∑ d ∈ Sk_hi, (prodR d)⁻¹ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hSk_sub
      (fun d _ _ => by unfold prodR; positivity)
    exact h1.trans (sum_union_le_of_nonneg (f := fun d => (prodR d)⁻¹) (fun d => by unfold prodR; positivity))
  have hhi_le : ∑ d ∈ Sk_hi, (prodR d)⁻¹ ≤ 2 / B ^ 3 := by
    have hM10 : ⌈10 * Real.log B⌉₊ ≤ M := Nat.ceil_mono (by
      have : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
      linarith)
    have hsub_hi : Sk_hi ⊆ (primeSet w z).powerset.filter (fun d => 2 * ⌈10 * Real.log B⌉₊ ≤ d.card) := by
      intro d hd
      obtain ⟨hdSk, hgt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hdSk).1).1, by omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub_hi
      (fun d _ _ => by unfold prodR; positivity)).trans (sum_large_card_le hw hz hB20 hlw_cm)
  let a₀ := 2 - Δ
  let N := ⌈(k - a₀) / Δ⌉₊
  have hN_le : a₀ + (N : ℝ) * Δ ≤ k + 1 := by
    have hka₀ : 0 ≤ k - a₀ := by dsimp [a₀]; linarith
    have h1 : (N : ℝ) < (k - a₀) / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hka₀ hΔ_pos.le)
    have h2 : (N : ℝ) * Δ < ((k - a₀) / Δ + 1) * Δ := mul_lt_mul_of_pos_right h1 hΔ_pos
    have h3 : ((k - a₀) / Δ + 1) * Δ = k - a₀ + Δ := by field_simp
    linarith
  let slab : ℕ → Finset (Finset ℕ) := fun i =>
    (admTree w z G).filter (fun d =>
      2 ≤ d.card ∧ d.card ≤ 2 * M ∧
      a₀ + (i : ℝ) * Δ < gapOf w G d ∧ gapOf w G d ≤ a₀ + (i : ℝ) * Δ + Δ)
  have hmid_sub : Sk_mid ⊆ (Finset.range N).biUnion slab := by
    intro d hd
    obtain ⟨hdSk, h2, hhi⟩ := mem_filter.mp hd
    obtain ⟨hdT, hgk⟩ := mem_filter.mp hdSk
    have hg2 : 2 ≤ gapOf w G d := admTree_gap_ge_two hw1 hB20 hG_lo hdT
    have hdiff_pos : 0 < (gapOf w G d - a₀) / Δ := div_pos (by dsimp [a₀]; linarith) hΔ_pos
    let idx := ⌈(gapOf w G d - a₀) / Δ⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈(gapOf w G d - a₀) / Δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hidx_lt : idx < N := by
      have hle : ⌈(gapOf w G d - a₀) / Δ⌉₊ ≤ N :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hΔ_pos.le)
      omega
    have hidx_cast : (idx : ℝ) = (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1 := by
      dsimp [idx]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hlo : a₀ + (idx : ℝ) * Δ < gapOf w G d := by
      rw [hidx_cast]
      have h1 : ((⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1) * Δ < (gapOf w G d - a₀) / Δ * Δ :=
        mul_lt_mul_of_pos_right (by linarith [Nat.ceil_lt_add_one hdiff_pos.le]) hΔ_pos
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1
      linarith
    have hhi' : gapOf w G d ≤ a₀ + (idx : ℝ) * Δ + Δ := by
      rw [hidx_cast]
      have h1 : (gapOf w G d - a₀) / Δ * Δ ≤ (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hΔ_pos.le
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1
      linarith
    exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, mem_filter.mpr ⟨hdT, h2, hhi, hlo, hhi'⟩⟩
  have hmid_le : ∑ d ∈ Sk_mid, (prodR d)⁻¹ ≤ cSlab / B ^ 2 * ((k + 1) ^ 3 / 3) := by
    calc ∑ d ∈ Sk_mid, (prodR d)⁻¹
        ≤ ∑ d ∈ (Finset.range N).biUnion slab, (prodR d)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hmid_sub
            (fun d _ _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, ∑ d ∈ slab i, (prodR d)⁻¹ :=
          sum_biUnion_le_of_nonneg (f := fun d => (prodR d)⁻¹) (fun d => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, cSlab / B ^ 2 * cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          apply Finset.sum_le_sum
          intro i _
          have ha_i : 2 - Δ ≤ a₀ + (i : ℝ) * Δ := by
            dsimp [a₀]
            have : 0 ≤ (i : ℝ) * Δ := by positivity
            linarith
          exact slab_total_mass_le hw hz hlw_ge hB20 hlogB hG_lo hG_hi (a₀ + (i : ℝ) * Δ) ha_i
      _ = cSlab / B ^ 2 * ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          rw [← Finset.mul_sum]
      _ = cSlab / B ^ 2 * (((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3) := by
          rw [sum_cubicQ_range]
      _ ≤ cSlab / B ^ 2 * ((k + 1) ^ 3 / 3) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg cSlab_pos.le (sq_nonneg B))
          have ha₀_pos : 0 ≤ a₀ := by dsimp [a₀]; linarith only [hΔ_le]
          have hpow : (a₀ + (N : ℝ) * Δ) ^ 3 ≤ (k + 1) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hN_le 3
          have ha₀3 : 0 ≤ a₀ ^ 3 := by positivity
          linarith only [hpow, ha₀3]
  have hB2_hi : B ^ 2 * (2 / B ^ 3) ≤ 1 := by
    have : B ^ 2 * (2 / B ^ 3) = 2 / B := by field_simp
    rw [this, div_le_one (by linarith only [hB20])]; linarith only [hB20]
  have hB2_mid : B ^ 2 * (cSlab / B ^ 2 * ((k + 1) ^ 3 / 3)) = cSlab * (k + 1) ^ 3 / 3 := by
    have : B ≠ 0 := by linarith only [hB20]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left (hsum_split.trans (add_le_add hmid_le hhi_le)) (sq_nonneg B)
  linarith only [hmul, hB2_hi, hB2_mid]

end RegWin.TreeMass

namespace RegWin.Margin
open Finset Real RegWin.Mertens RegWin.TreeMass
open scoped Classical

lemma sum_powerset_inv_prod_eq_prod (S : Finset ℕ) :
    ∑ v ∈ S.powerset, (prodR v)⁻¹ = ∏ q ∈ S, (1 + (q : ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp [prodR]
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert ha, ← ih]
    · have himg : ∑ v ∈ s.powerset.image (insert a), (prodR v)⁻¹ =
          (a : ℝ)⁻¹ * ∑ v ∈ s.powerset, (prodR v)⁻¹ := by
        rw [Finset.sum_image, Finset.mul_sum]
        · apply Finset.sum_congr rfl
          intro v hv
          have hav : a ∉ v := fun h => ha (mem_powerset.mp hv h)
          unfold prodR
          rw [Finset.prod_insert hav, mul_inv]
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 : a ∉ v₁ := fun h => ha (mem_powerset.mp hv₁ h)
          have h2 : a ∉ v₂ := fun h => ha (mem_powerset.mp hv₂ h)
          have h3 := congr_arg (fun t => t.erase a) heq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h3
      rw [himg]; ring
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨v', _, rfl⟩ := mem_image.mp hv2
      exact ha (mem_powerset.mp hv1 (mem_insert_self a v'))

lemma prod_one_add_inv_le_exp_sum (S : Finset ℕ) :
    ∏ q ∈ S, (1 + (q : ℝ)⁻¹) ≤ Real.exp (∑ q ∈ S, (q : ℝ)⁻¹) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun q _ => by positivity) (fun q _ => by
    linarith [Real.add_one_le_exp ((q : ℝ)⁻¹)])

lemma sum_powerset_primeSet_le {w : ℝ} (hw : 4 ≤ w) (hlw_cm : 4 * CM + 2 ≤ Real.log w)
    {p : ℕ} {Y₀ : ℝ} (hp : 1 < pExp w p) (hY : pExp w p ≤ Y₀) :
    ∑ v ∈ (primeSet w (p : ℝ)).powerset, (prodR v)⁻¹ ≤ Real.exp 1 * Y₀ := by
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hY1 : 1 ≤ Y₀ := by linarith
  have hS : ∀ q ∈ primeSet w (p : ℝ),
      q.Prime ∧ (1 : ℝ) < Real.log (q : ℝ) / Real.log w ∧ Real.log (q : ℝ) / Real.log w ≤ Y₀ := by
    intro q hq
    have hs := mem_primeSet_spec hw1 hq
    have hqp : (q : ℝ) ≤ (p : ℝ) := by
      have h1 : q ≤ ⌊(p : ℝ)⌋₊ := (mem_Icc.mp (mem_filter.mp hq).1).2
      rw [Nat.floor_natCast] at h1
      exact_mod_cast h1
    have hq_le_p : Real.log (q : ℝ) / Real.log w ≤ pExp w p := by
      unfold pExp
      exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hs.1.pos) hqp) hlw.le
    exact ⟨hs.1, hs.2.2.2.1, hq_le_p.trans hY⟩
  have hm := sum_inv_p_e_log_le hw le_rfl hY1 (primeSet w (p : ℝ)) hS
  rw [div_one, one_mul] at hm
  have herr : (4 * CM + 2) / Real.log w ≤ 1 := (div_le_one hlw).mpr hlw_cm
  have hsum : ∑ q ∈ primeSet w (p : ℝ), (q : ℝ)⁻¹ ≤ Real.log Y₀ + 1 := by linarith
  calc ∑ v ∈ (primeSet w (p : ℝ)).powerset, (prodR v)⁻¹
      = ∏ q ∈ primeSet w (p : ℝ), (1 + (q : ℝ)⁻¹) := sum_powerset_inv_prod_eq_prod _
    _ ≤ Real.exp (∑ q ∈ primeSet w (p : ℝ), (q : ℝ)⁻¹) := prod_one_add_inv_le_exp_sum _
    _ ≤ Real.exp (Real.log Y₀ + 1) := Real.exp_le_exp.mpr hsum
    _ = Real.exp 1 * Y₀ := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring

lemma split_at_even_prefix {w z G : ℝ} {u : Finset ℕ} (hu : u ∈ admTree w z G)
    {p : ℕ} (hp : p ∈ u) (heven : Even (u.filter (p ≤ ·)).card) :
    let s := u.filter (p ≤ ·)
    let v := u.filter (· < p)
    s ∈ admTree w z G ∧ 2 ≤ s.card ∧ (∃ hne : s.Nonempty, s.min' hne = p) ∧
    v ∈ admTree w (p : ℝ) (gapOf w G s) ∧
    gapOf w (gapOf w G s) v = gapOf w G u ∧
    u = s ∪ v ∧ Disjoint s v ∧ (prodR u)⁻¹ = (prodR s)⁻¹ * (prodR v)⁻¹ := by
  intro s v
  obtain ⟨hpow, hadm⟩ := mem_filter.mp hu
  have hsub : u ⊆ primeSet w z := mem_powerset.mp hpow
  have hps : p ∈ s := mem_filter.mpr ⟨hp, le_rfl⟩
  have hsne : s.Nonempty := ⟨p, hps⟩
  have hsmin : s.min' hsne = p := by
    apply le_antisymm
    · exact Finset.min'_le s p hps
    · exact (mem_filter.mp (Finset.min'_mem s hsne)).2
  have hs_card2 : 2 ≤ s.card := by
    have h1 : 1 ≤ s.card := Finset.card_pos.mpr hsne
    have h2 : Even s.card := heven
    rw [Nat.even_iff] at h2; omega
  have hs_adm : s ∈ admTree w z G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((Finset.filter_subset _ _).trans hsub), ?_⟩
    intro q hq
    dsimp only
    intro hevq
    have hq_u : q ∈ u := (mem_filter.mp hq).1
    have hpq : p ≤ q := (mem_filter.mp hq).2
    have hfilt : s.filter (q ≤ ·) = u.filter (q ≤ ·) := by
      ext r; simp only [s, mem_filter]; constructor
      · rintro ⟨⟨hr, _⟩, hqr⟩; exact ⟨hr, hqr⟩
      · rintro ⟨hr, hqr⟩; exact ⟨⟨hr, hpq.trans hqr⟩, hqr⟩
    rw [hfilt] at hevq ⊢
    exact hadm q hq_u hevq
  have hdisj : Disjoint s v := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    have h1 := (mem_filter.mp hr1).2
    have h2 := (mem_filter.mp hr2).2
    omega
  have hunion : u = s ∪ v := by
    ext r; simp only [s, v, mem_union, mem_filter]
    constructor
    · intro hr
      rcases le_or_gt p r with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
    · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
  have hv_sub : v ⊆ primeSet w (p : ℝ) := by
    intro q hq
    obtain ⟨hqu, hqp⟩ := mem_filter.mp hq
    have hqP := hsub hqu
    obtain ⟨hqIcc, hqpr⟩ := mem_filter.mp hqP
    obtain ⟨hqlo, _⟩ := mem_Icc.mp hqIcc
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hqlo, ?_⟩, hqpr⟩
    rw [Nat.floor_natCast]; omega
  have hv_adm : v ∈ admTree w (p : ℝ) (gapOf w G s) := by
    refine mem_filter.mpr ⟨mem_powerset.mpr hv_sub, ?_⟩
    intro q hq
    dsimp only
    intro hevq
    obtain ⟨hqu, hqp⟩ := mem_filter.mp hq
    have hdisj' : Disjoint s (v.filter (q ≤ ·)) :=
      hdisj.mono_right (Finset.filter_subset _ _)
    have hfilt : u.filter (q ≤ ·) = s ∪ v.filter (q ≤ ·) := by
      ext r; simp only [s, v, mem_union, mem_filter]
      constructor
      · rintro ⟨hr, hqr⟩
        rcases le_or_gt p r with h | h
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr ⟨⟨hr, h⟩, hqr⟩
      · rintro (⟨hr, hpr⟩ | ⟨⟨hr, _⟩, hqr⟩)
        · exact ⟨hr, by omega⟩
        · exact ⟨hr, hqr⟩
    have hevu : Even (u.filter (q ≤ ·)).card := by
      rw [hfilt, Finset.card_union_of_disjoint hdisj']
      exact Even.add heven hevq
    have hgap : gapOf w G (u.filter (q ≤ ·)) = gapOf w (gapOf w G s) (v.filter (q ≤ ·)) := by
      unfold gapOf
      rw [hfilt, Finset.sum_union hdisj']
      ring
    rw [← hgap]
    exact hadm q hqu hevu
  have hgap_all : gapOf w (gapOf w G s) v = gapOf w G u := by
    unfold gapOf
    rw [hunion, Finset.sum_union hdisj]
    ring
  have hprod : (prodR u)⁻¹ = (prodR s)⁻¹ * (prodR v)⁻¹ := by
    unfold prodR
    rw [hunion, Finset.prod_union hdisj, mul_inv]
  exact ⟨hs_adm, hs_card2, ⟨hsne, hsmin⟩, hv_adm, hgap_all, hunion, hdisj, hprod⟩

noncomputable def cMarg (k : ℝ) : ℝ :=
  let Y₀ := max 20 (2 * k)
  let cBar := cInit * Real.exp (22 * cStep)
  let cTree := 1 + cSlab * (k + 1) ^ 3 / 3
  2 * cBar * (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree)

lemma cMarg_pos (k : ℝ) (hk : 3 ≤ k) : 0 < cMarg k := by
  unfold cMarg
  have hY : 0 < max (20 : ℝ) (2 * k) := by positivity
  have hcBar : 0 < cInit * Real.exp (22 * cStep) := mul_pos cInit_pos (Real.exp_pos _)
  have hcTree : 0 < 1 + cSlab * (k + 1) ^ 3 / 3 := by
    have := cSlab_pos; positivity
  positivity

lemma margin_defect_mass_le {w z G k η : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : max 20 (2 * k) ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hk : 3 ≤ k) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let B := Real.log z / Real.log w
    let M := ⌈11 * Real.log B⌉₊
    B ^ 2 * ∑ u ∈ (admTree w z G).filter (fun u =>
        gapOf w G u ≤ k ∧ u.card ≤ 2 * M ∧
        ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
          gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η), (prodR u)⁻¹ ≤
      cMarg k * (η + 2 / Real.log w) := by
  intro B M
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hlw_cm : 4 * CM + 2 ≤ Real.log w := by unfold cA at hlw_cA; linarith [CM_pos]
  have hB20 : 20 ≤ B := (le_max_left _ _).trans hB
  have hBpos : 0 < B := by linarith
  let Δ : ℝ := 1 / Real.log w
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB20)
    rwa [Real.log_exp] at this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith [Nat.le_ceil (11 * Real.log B)]
    exact_mod_cast this.le
  have hM_le : (M : ℝ) - 1 ≤ 22 * Real.log w := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 11 * Real.log B by linarith)
    linarith
  let CM_val : ℝ := cInit * (1 + cStep / Real.log w) ^ (M - 1)
  let cBar : ℝ := cInit * Real.exp (22 * cStep)
  have hCM_le : CM_val ≤ cBar := by
    dsimp [CM_val, cBar]
    apply mul_le_mul_of_nonneg_left _ cInit_pos.le
    have h1 : (1 + cStep / Real.log w) ^ (M - 1) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * (cStep / Real.log w)) := by
      rw [Real.exp_nat_mul]
      have hcS := cStep_pos.le
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (cStep / Real.log w)]) (M - 1)
    have h2 : ((M - 1 : ℕ) : ℝ) * (cStep / Real.log w) ≤ 22 * cStep := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      have : ((M : ℝ) - 1) * (cStep / Real.log w) ≤ (22 * Real.log w) * (cStep / Real.log w) :=
        mul_le_mul_of_nonneg_right hM_le (div_nonneg cStep_pos.le hlw.le)
      have heq : (22 * Real.log w) * (cStep / Real.log w) = 22 * cStep := by field_simp
      linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hCM_pos : 0 < CM_val := by
    dsimp [CM_val]; have := cInit_pos; have := cStep_pos; positivity
  let Y₀ : ℝ := max 20 (2 * k)
  let cTree : ℝ := 1 + cSlab * (k + 1) ^ 3 / 3
  have hcTree_pos : 0 < cTree := by dsimp [cTree]; have := cSlab_pos; positivity
  have hY0_ge20 : 20 ≤ Y₀ := le_max_left _ _
  have hY0_pos : 0 < Y₀ := by linarith
  -- Bound the bad set by a biUnion over witness prime p, prefix s, and suffix v.
  let Bad := (admTree w z G).filter (fun u =>
    gapOf w G u ≤ k ∧ u.card ≤ 2 * M ∧
    ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
      gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η)
  let Pref : ℕ → Finset (Finset ℕ) := fun p => (admTree w z G).filter (fun s =>
    Even s.card ∧ 2 ≤ s.card ∧ s.card ≤ 2 * M ∧
    (∃ hne : s.Nonempty, s.min' hne = p) ∧
    max (2 * pExp w p) (pExp w p + 2) ≤ gapOf w G s ∧
    gapOf w G s ≤ max (2 * pExp w p) (pExp w p + 2) + η)
  let Suf : ℕ → Finset ℕ → Finset (Finset ℕ) := fun p s =>
    (admTree w (p : ℝ) (gapOf w G s)).filter (fun v =>
      gapOf w (gapOf w G s) v ≤ k ∧ ∀ q ∈ v, q < p)
  have hBad_sub : Bad ⊆ (primeSet w z).biUnion (fun p =>
      (Pref p).biUnion (fun s => (Suf p s).image (fun v => s ∪ v))) := by
    intro u hu
    obtain ⟨huT, hgk, hcard, p, hpu, hevp, hmarg⟩ := mem_filter.mp hu
    have hsub : u ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp huT).1
    have hsp := split_at_even_prefix huT hpu hevp
    obtain ⟨hsT, hs2, hsmin, hvT, hgap_all, hunion, _, _⟩ := hsp
    let s := u.filter (p ≤ ·)
    let v := u.filter (· < p)
    have hs_hi : s.card ≤ 2 * M := (Finset.card_le_card (Finset.filter_subset _ _)).trans hcard
    have hs_lo : max (2 * pExp w p) (pExp w p + 2) ≤ gapOf w G s :=
      (mem_filter.mp huT).2 p hpu hevp
    refine mem_biUnion.mpr ⟨p, hsub hpu, mem_biUnion.mpr ⟨s,
      mem_filter.mpr ⟨hsT, hevp, hs2, hs_hi, hsmin, hs_lo, hmarg⟩,
      mem_image.mpr ⟨v, mem_filter.mpr ⟨hvT, by rw [hgap_all]; exact hgk,
        fun q hq => (mem_filter.mp hq).2⟩, hunion.symm⟩⟩⟩
  have hBad_le : ∑ u ∈ Bad, (prodR u)⁻¹ ≤
      ∑ p ∈ primeSet w z, ∑ s ∈ Pref p, (prodR s)⁻¹ * ∑ v ∈ Suf p s, (prodR v)⁻¹ := by
    calc ∑ u ∈ Bad, (prodR u)⁻¹
        ≤ ∑ u ∈ (primeSet w z).biUnion (fun p =>
            (Pref p).biUnion (fun s => (Suf p s).image (fun v => s ∪ v))), (prodR u)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hBad_sub (fun _ _ _ => by unfold prodR; positivity)
      _ ≤ ∑ p ∈ primeSet w z, ∑ u ∈ (Pref p).biUnion (fun s => (Suf p s).image (fun v => s ∪ v)), (prodR u)⁻¹ :=
          sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity)
      _ ≤ ∑ p ∈ primeSet w z, ∑ s ∈ Pref p, ∑ u ∈ (Suf p s).image (fun v => s ∪ v), (prodR u)⁻¹ := by
          apply Finset.sum_le_sum; intro p _
          exact sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity)
      _ ≤ ∑ p ∈ primeSet w z, ∑ s ∈ Pref p, (prodR s)⁻¹ * ∑ v ∈ Suf p s, (prodR v)⁻¹ := by
          apply Finset.sum_le_sum; intro p _
          apply Finset.sum_le_sum; intro s hs
          rw [Finset.mul_sum]
          calc ∑ u ∈ (Suf p s).image (fun v => s ∪ v), (prodR u)⁻¹
              ≤ ∑ v ∈ Suf p s, (prodR (s ∪ v))⁻¹ :=
                Finset.sum_image_le_of_nonneg (fun _ _ => by unfold prodR; positivity)
            _ = ∑ v ∈ Suf p s, (prodR s)⁻¹ * (prodR v)⁻¹ := by
                apply Finset.sum_congr rfl; intro v hv
                obtain ⟨_, _, _, _, ⟨hne, hmin⟩, _, _⟩ := mem_filter.mp hs
                have hlt : ∀ q ∈ v, q < p := (mem_filter.mp hv).2.2
                have hdisj : Disjoint s v := by
                  rw [Finset.disjoint_left]
                  intro r hrs hrv
                  have h1 : p ≤ r := hmin ▸ Finset.min'_le s r hrs
                  have h2 : r < p := hlt r hrv
                  omega
                unfold prodR
                rw [Finset.prod_union hdisj, mul_inv]
  -- Bound the suffix sum uniformly in s ∈ Pref p, and bound ∑_{s ∈ Pref p} (prodR s)⁻¹ via evenMass_barrier_le.
  have hbar := evenMass_barrier_le hw hz0 hlw_ge hB20 hG_lo hG_hi M hM1
  have hpref_bound : ∀ p ∈ primeSet w z,
      ∑ s ∈ Pref p, (prodR s)⁻¹ ≤
        cBar / B ^ 2 * (η + 2 * Δ) *
          (max (2 * pExp w p) (pExp w p + 2) + η + Δ) ^ 2 / ((p : ℝ) * pExp w p) := by
    intro p hp
    have hp_spec := mem_primeSet_spec hw1 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
    let y : ℝ := pExp w p
    have hy1 : 1 < y := hp_spec.2.2.2.1
    let a₀ : ℝ := max (2 * y) (y + 2) - Δ
    let N : ℕ := ⌈η / Δ⌉₊ + 1
    have hN_le : (N : ℝ) * Δ ≤ η + 2 * Δ := by
      have h1 : (⌈η / Δ⌉₊ : ℝ) < η / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hη0.le hΔ_pos.le)
      dsimp [N]; push_cast
      have h2 : ((⌈η / Δ⌉₊ : ℝ) + 1) * Δ < (η / Δ + 2) * Δ :=
        mul_lt_mul_of_pos_right (by linarith) hΔ_pos
      have h3 : (η / Δ + 2) * Δ = η + 2 * Δ := by field_simp
      linarith
    let slab : ℕ → Finset (Finset ℕ) := fun i => (admTree w z G).filter (fun s =>
      Even s.card ∧ 2 ≤ s.card ∧ s.card ≤ 2 * M ∧
      (∃ hne : s.Nonempty, s.min' hne = p) ∧
      a₀ + (i : ℝ) * Δ < gapOf w G s ∧ gapOf w G s ≤ a₀ + (i : ℝ) * Δ + Δ)
    have hPref_sub : Pref p ⊆ (Finset.range N).biUnion slab := by
      intro s hs
      obtain ⟨hsT, hev, hs2, hshi, hsmin, hslo, hshi_g⟩ := mem_filter.mp hs
      have hdiff_pos : 0 < (gapOf w G s - a₀) / Δ := div_pos (by dsimp [a₀, y]; linarith) hΔ_pos
      let idx : ℕ := ⌈(gapOf w G s - a₀) / Δ⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈(gapOf w G s - a₀) / Δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
      have hidx_lt : idx < N := by
        have h1 : (gapOf w G s - a₀) / Δ ≤ η / Δ + 1 := by
          have hnum : gapOf w G s - a₀ ≤ η + Δ := by dsimp [a₀, y]; linarith
          have hdiv := div_le_div_of_nonneg_right hnum hΔ_pos.le
          have heq : (η + Δ) / Δ = η / Δ + 1 := by field_simp
          linarith
        have h2 : ⌈(gapOf w G s - a₀) / Δ⌉₊ ≤ ⌈η / Δ⌉₊ + 1 := by
          rw [Nat.ceil_le]
          push_cast
          linarith [Nat.le_ceil (η / Δ)]
        dsimp [idx, N]; omega
      have hidx_cast : (idx : ℝ) = (⌈(gapOf w G s - a₀) / Δ⌉₊ : ℝ) - 1 := by
        dsimp [idx]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
      have hlo : a₀ + (idx : ℝ) * Δ < gapOf w G s := by
        rw [hidx_cast]
        have h1 : ((⌈(gapOf w G s - a₀) / Δ⌉₊ : ℝ) - 1) * Δ < (gapOf w G s - a₀) / Δ * Δ :=
          mul_lt_mul_of_pos_right (by linarith [Nat.ceil_lt_add_one hdiff_pos.le]) hΔ_pos
        rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1; linarith
      have hhi' : gapOf w G s ≤ a₀ + (idx : ℝ) * Δ + Δ := by
        rw [hidx_cast]
        have h1 : (gapOf w G s - a₀) / Δ * Δ ≤ (⌈(gapOf w G s - a₀) / Δ⌉₊ : ℝ) * Δ :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) hΔ_pos.le
        rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1; linarith
      exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt,
        mem_filter.mpr ⟨hsT, hev, hs2, hshi, hsmin, hlo, hhi'⟩⟩
    have hslab_le : ∀ i ∈ Finset.range N,
        ∑ s ∈ slab i, (prodR s)⁻¹ ≤
          cBar / B ^ 2 * (Δ * (max (2 * y) (y + 2) + η + Δ) ^ 2) / ((p : ℝ) * y) := by
      intro i hi
      have hhi_i : (i : ℝ) * Δ ≤ η + Δ := by
        have hi_le : i ≤ ⌈η / Δ⌉₊ := by
          have := mem_range.mp hi; dsimp [N] at this; omega
        have h1 : (i : ℝ) ≤ (⌈η / Δ⌉₊ : ℝ) := by exact_mod_cast hi_le
        have h2 : (⌈η / Δ⌉₊ : ℝ) < η / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hη0.le hΔ_pos.le)
        have h3 : (i : ℝ) * Δ ≤ (η / Δ + 1) * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ_pos.le
        have h4 : (η / Δ + 1) * Δ = η + Δ := by field_simp
        linarith
      have hai_ge : 2 - Δ ≤ a₀ + (i : ℝ) * Δ := by
        have h1 : 2 ≤ max (2 * y) (y + 2) := (by linarith : 2 ≤ 2 * y).trans (le_max_left _ _)
        have h2 : 0 ≤ (i : ℝ) * Δ := by positivity
        dsimp [a₀]; linarith
      have hbar_i := hbar (a₀ + (i : ℝ) * Δ) hai_ge p hp
      have hsum_eq : ∑ s ∈ slab i, (prodR s)⁻¹ = (p : ℝ)⁻¹ * evenMass w z G M (a₀ + (i : ℝ) * Δ) Δ p := by
        unfold evenMass
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hsum_eq]
      have h1 := mul_le_mul_of_nonneg_left hbar_i (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      have hq_le : cubicQ (a₀ + (i : ℝ) * Δ) Δ ≤ Δ * (max (2 * y) (y + 2) + η + Δ) ^ 2 := by
        have hnn : 0 ≤ a₀ + (i : ℝ) * Δ := by linarith
        have htop : a₀ + (i : ℝ) * Δ + Δ ≤ max (2 * y) (y + 2) + η + Δ := by
          dsimp [a₀]; linarith
        have hsq : (a₀ + (i : ℝ) * Δ + Δ) ^ 2 ≤ (max (2 * y) (y + 2) + η + Δ) ^ 2 :=
          pow_le_pow_left₀ (by linarith) htop 2
        exact (cubicQ_le_mul_sq hnn hΔ_pos.le).trans (mul_le_mul_of_nonneg_left hsq hΔ_pos.le)
      refine h1.trans ?_
      split_ifs
      · have h2 : (p : ℝ)⁻¹ * (CM_val / B ^ 2 * (cubicQ (a₀ + (i : ℝ) * Δ) Δ / y)) ≤
            (p : ℝ)⁻¹ * (cBar / B ^ 2 * (Δ * (max (2 * y) (y + 2) + η + Δ) ^ 2 / y)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul (div_le_div_of_nonneg_right hCM_le (sq_nonneg B))
            (div_le_div_of_nonneg_right hq_le (by linarith))
            (div_nonneg (cubicQ_nonneg (by linarith) hΔ_pos.le) (by linarith))
            (div_nonneg (mul_nonneg cInit_pos.le (Real.exp_pos _).le) (sq_nonneg B))
        exact h2.trans_eq (by ring)
      · rw [mul_zero, mul_zero]
        have := cInit_pos
        positivity
    calc ∑ s ∈ Pref p, (prodR s)⁻¹
        ≤ ∑ s ∈ (Finset.range N).biUnion slab, (prodR s)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hPref_sub (fun _ _ _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, ∑ s ∈ slab i, (prodR s)⁻¹ :=
          sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, cBar / B ^ 2 * (Δ * (max (2 * y) (y + 2) + η + Δ) ^ 2) / ((p : ℝ) * y) :=
          Finset.sum_le_sum hslab_le
      _ = (N : ℝ) * (cBar / B ^ 2 * (Δ * (max (2 * y) (y + 2) + η + Δ) ^ 2) / ((p : ℝ) * y)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = cBar / B ^ 2 * ((N : ℝ) * Δ) * (max (2 * y) (y + 2) + η + Δ) ^ 2 / ((p : ℝ) * y) := by ring
      _ ≤ cBar / B ^ 2 * (η + 2 * Δ) * (max (2 * y) (y + 2) + η + Δ) ^ 2 / ((p : ℝ) * y) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          apply mul_le_mul_of_nonneg_left hN_le
          have := cInit_pos; positivity
  -- Bound the per-prime contribution by splitting on pExp w p < Y₀ vs Y₀ ≤ pExp w p.
  have hper_p : ∀ p ∈ primeSet w z,
      ∑ s ∈ Pref p, (prodR s)⁻¹ * ∑ v ∈ Suf p s, (prodR v)⁻¹ ≤
        cBar / B ^ 2 * (η + 2 * Δ) *
          (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) *
          ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
    intro p hp
    have hp_spec := mem_primeSet_spec hw1 hp
    let y : ℝ := pExp w p
    have hy1 : 1 < y := hp_spec.2.2.2.1
    have hyB : y ≤ B := hp_spec.2.2.2.2
    have hpref := hpref_bound p hp
    by_cases hy_lt : y < Y₀
    · have hsuf_le : ∀ s ∈ Pref p, ∑ v ∈ Suf p s, (prodR v)⁻¹ ≤ Real.exp 1 * Y₀ := by
        intro s _
        have hsub : Suf p s ⊆ (primeSet w (p : ℝ)).powerset := fun v hv =>
          (mem_filter.mp (mem_filter.mp hv).1).1
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)).trans
          (sum_powerset_primeSet_le hw hlw_cm hy1 hy_lt.le)
      have hmax_le : max (2 * y) (y + 2) + η + Δ ≤ 2 * Y₀ + 2 := by
        have h1 : max (2 * y) (y + 2) ≤ 2 * Y₀ := max_le (by linarith) (by linarith)
        linarith
      have hsq_le : (max (2 * y) (y + 2) + η + Δ) ^ 2 ≤ (2 * Y₀ + 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmax_le 2
      calc ∑ s ∈ Pref p, (prodR s)⁻¹ * ∑ v ∈ Suf p s, (prodR v)⁻¹
          ≤ ∑ s ∈ Pref p, (prodR s)⁻¹ * (Real.exp 1 * Y₀) :=
            Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hsuf_le s hs) (by unfold prodR; positivity)
        _ = (∑ s ∈ Pref p, (prodR s)⁻¹) * (Real.exp 1 * Y₀) := by rw [← Finset.sum_mul]
        _ ≤ (cBar / B ^ 2 * (η + 2 * Δ) * (max (2 * y) (y + 2) + η + Δ) ^ 2 / ((p : ℝ) * y)) *
              (Real.exp 1 * Y₀) := mul_le_mul_of_nonneg_right hpref (by positivity)
        _ ≤ (cBar / B ^ 2 * (η + 2 * Δ) * (2 * Y₀ + 2) ^ 2 / ((p : ℝ) * y)) * (Real.exp 1 * Y₀) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsq_le (by
              have := cInit_pos; positivity)
        _ = cBar / B ^ 2 * (η + 2 * Δ) * (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2) *
              ((1 : ℝ) / ((p : ℝ) * y)) := by ring
        _ ≤ cBar / B ^ 2 * (η + 2 * Δ) *
              (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) *
              ((1 : ℝ) / ((p : ℝ) * y)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (by linarith)
            have := cInit_pos; positivity
    · push Not at hy_lt
      have hsuf_le : ∀ s ∈ Pref p, ∑ v ∈ Suf p s, (prodR v)⁻¹ ≤ cTree / y ^ 2 := by
        intro s hs
        obtain ⟨_, _, _, _, _, hslo, hshi⟩ := mem_filter.mp hs
        have hmax_eq : max (2 * y) (y + 2) = 2 * y := max_eq_left (by linarith)
        rw [hmax_eq] at hslo hshi
        have hp4 : 4 ≤ (p : ℝ) := by linarith [hp_spec.2.1]
        have hBp_eq : Real.log (p : ℝ) / Real.log w = y := rfl
        have hlogBp : Real.log (Real.log (p : ℝ) / Real.log w) ≤ 2 * Real.log w := by
          rw [hBp_eq]
          exact (Real.log_le_log (by linarith) hyB).trans hlogB
        have hGp_lo : (19 : ℝ) / 10 * (Real.log (p : ℝ) / Real.log w) ≤ gapOf w G s := by
          rw [hBp_eq]; linarith
        have hGp_hi : gapOf w G s ≤ (21 : ℝ) / 10 * (Real.log (p : ℝ) / Real.log w) := by
          rw [hBp_eq]; linarith
        have htc := tree_compact_mass_le hw hp4 hlw_ge (by rw [hBp_eq]; exact hy_lt) hlogBp hGp_lo hGp_hi hk
        rw [hBp_eq] at htc
        have hsub : Suf p s ⊆ (admTree w (p : ℝ) (gapOf w G s)).filter (fun v => gapOf w (gapOf w G s) v ≤ k) := by
          intro v hv; exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v => (prodR v)⁻¹) hsub
          (fun _ _ _ => by unfold prodR; positivity)
        have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg y)
        rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < y)), mul_comm]
        exact hmul.trans htc
      have hmax_le : max (2 * y) (y + 2) + η + Δ ≤ 3 * y := by
        have h1 : max (2 * y) (y + 2) = 2 * y := max_eq_left (by linarith)
        linarith
      have hsq_le : (max (2 * y) (y + 2) + η + Δ) ^ 2 ≤ 9 * y ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hmax_le 2
        linarith [show (3 * y) ^ 2 = 9 * y ^ 2 by ring]
      calc ∑ s ∈ Pref p, (prodR s)⁻¹ * ∑ v ∈ Suf p s, (prodR v)⁻¹
          ≤ ∑ s ∈ Pref p, (prodR s)⁻¹ * (cTree / y ^ 2) :=
            Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hsuf_le s hs) (by unfold prodR; positivity)
        _ = (∑ s ∈ Pref p, (prodR s)⁻¹) * (cTree / y ^ 2) := by rw [← Finset.sum_mul]
        _ ≤ (cBar / B ^ 2 * (η + 2 * Δ) * (max (2 * y) (y + 2) + η + Δ) ^ 2 / ((p : ℝ) * y)) *
              (cTree / y ^ 2) := mul_le_mul_of_nonneg_right hpref (by positivity)
        _ ≤ (cBar / B ^ 2 * (η + 2 * Δ) * (9 * y ^ 2) / ((p : ℝ) * y)) * (cTree / y ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsq_le (by have := cInit_pos; positivity)
        _ = cBar / B ^ 2 * (η + 2 * Δ) * (9 * cTree) * ((1 : ℝ) / ((p : ℝ) * y)) := by
            have hy0 : y ≠ 0 := by linarith
            have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_spec.1.pos.ne'
            field_simp
        _ ≤ cBar / B ^ 2 * (η + 2 * Δ) *
              (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) *
              ((1 : ℝ) / ((p : ℝ) * y)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (by
              have : 0 ≤ Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 := by positivity
              linarith)
            have := cInit_pos; positivity
  have hsum_pe_le2 : ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
    have h1 := sum_inv_p_mul_e_le hw (le_refl (1 : ℝ)) (by linarith : (1 : ℝ) < B) (primeSet w z)
      (fun p hp => by
        have hs := mem_primeSet_spec hw1 hp
        exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩)
    unfold pExp
    have h2 : (8 * CM + 4) / (1 ^ 2 * Real.log w) ≤ 1 := by
      rw [one_pow, one_mul, div_le_one hlw]
      unfold cA at hlw_cA; linarith
    have h3 : 0 ≤ 1 / B := by positivity
    linarith
  have htot : ∑ u ∈ Bad, (prodR u)⁻¹ ≤
      cBar / B ^ 2 * (η + 2 * Δ) * (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) * 2 := by
    calc ∑ u ∈ Bad, (prodR u)⁻¹
        ≤ ∑ p ∈ primeSet w z, ∑ s ∈ Pref p, (prodR s)⁻¹ * ∑ v ∈ Suf p s, (prodR v)⁻¹ := hBad_le
      _ ≤ ∑ p ∈ primeSet w z, cBar / B ^ 2 * (η + 2 * Δ) *
            (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) * ((1 : ℝ) / ((p : ℝ) * pExp w p)) :=
          Finset.sum_le_sum hper_p
      _ = cBar / B ^ 2 * (η + 2 * Δ) *
            (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) *
            ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by rw [← Finset.mul_sum]
      _ ≤ cBar / B ^ 2 * (η + 2 * Δ) *
            (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) * 2 :=
          mul_le_mul_of_nonneg_left hsum_pe_le2 (by have := cInit_pos; positivity)
  have hB2 := mul_le_mul_of_nonneg_left htot (sq_nonneg B)
  have hrhs : B ^ 2 * (cBar / B ^ 2 * (η + 2 * Δ) *
      (Real.exp 1 * Y₀ * (2 * Y₀ + 2) ^ 2 + 9 * cTree) * 2) =
      cMarg k * (η + 2 / Real.log w) := by
    unfold cMarg
    dsimp [cBar, Y₀, cTree, Δ]
    have hB0 : B ≠ 0 := by linarith
    field_simp
  exact hB2.trans_eq hrhs

end RegWin.Margin

namespace RegWin.Dup
open Finset Real RegWin.Mertens RegWin.TreeMass
open scoped Classical

def hasCloseHigh (w S Δ : ℝ) (d : Finset ℕ) : Prop :=
  ∃ p ∈ d, ∃ q ∈ d, p < q ∧ S ≤ pExp w p ∧ pExp w q ≤ pExp w p + Δ

lemma hasCloseHigh_split_min {w z S Δ : ℝ} (hw : 1 < w) {d : Finset ℕ}
    (hsub : d ⊆ primeSet w z) (hne : d.Nonempty)
    (hne' : (d.erase (d.min' hne)).Nonempty)
    (hclose : hasCloseHigh w S Δ d) :
    hasCloseHigh w S Δ (d.erase (d.min' hne)) ∨
      (S ≤ pExp w (d.min' hne) ∧
        pExp w ((d.erase (d.min' hne)).min' hne') ≤ pExp w (d.min' hne) + Δ) := by
  let p := d.min' hne
  let q := (d.erase p).min' hne'
  obtain ⟨r₁, hr₁, r₂, hr₂, hr12, hSr₁, hr_close⟩ := hclose
  have hp_le_r1 : p ≤ r₁ := Finset.min'_le d r₁ hr₁
  rcases eq_or_lt_of_le hp_le_r1 with hpeq | hplt
  · right
    subst hpeq
    refine ⟨hSr₁, ?_⟩
    have hr2_er : r₂ ∈ d.erase p := mem_erase.mpr ⟨by omega, hr₂⟩
    have hq_le_r2 : q ≤ r₂ := Finset.min'_le (d.erase p) r₂ hr2_er
    have hq_d : q ∈ d := Finset.mem_of_mem_erase (Finset.min'_mem (d.erase p) hne')
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (hsub hq_d)).1.pos
    have hlw : 0 < Real.log w := Real.log_pos hw
    have hq_le_e : pExp w q ≤ pExp w r₂ := by
      unfold pExp
      exact div_le_div_of_nonneg_right (Real.log_le_log hq_pos (by exact_mod_cast hq_le_r2)) hlw.le
    exact hq_le_e.trans hr_close
  · left
    exact ⟨r₁, mem_erase.mpr ⟨by omega, hr₁⟩, r₂, mem_erase.mpr ⟨by omega, hr₂⟩, hr12, hSr₁, hr_close⟩

noncomputable def dupEvenMassGe4 (w z G S : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * m ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d), (prodR d)⁻¹

noncomputable def dupEvenMassTwo (w z G S : ℝ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    d.card = 2 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d), (prodR d)⁻¹

noncomputable def dupOddMass (w z G S : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d), (prodR d)⁻¹

lemma dupEvenMassGe4_nonneg (w z G S : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    0 ≤ dupEvenMassGe4 w z G S m a Δ p := by
  unfold dupEvenMassGe4 prodR
  exact mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ => by positivity)

lemma dupOddMass_nonneg (w z G S : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    0 ≤ dupOddMass w z G S m a Δ p := by
  unfold dupOddMass prodR
  exact mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ => by positivity)

lemma dupEvenMassGe4_le_evenMass (w z G S : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    dupEvenMassGe4 w z G S m a Δ p ≤ evenMass w z G m a Δ p := by
  unfold dupEvenMassGe4 evenMass
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
  intro d hd
  obtain ⟨hdT, hev, h4, hhi, hmin, hga, hgb, _⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hdT, hev, by omega, hhi, hmin, hga, hgb⟩

lemma dupOddMass_le_oddMass (w z G S : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    dupOddMass w z G S m a Δ p ≤ oddMass w z G m a Δ p := by
  unfold dupOddMass oddMass
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
  intro d hd
  obtain ⟨hdT, hodd, h3, hhi, hmin, hga, hgb, _⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hdT, hodd, h3, hhi, hmin, hga, hgb⟩

lemma dupEvenMassGe4_zero_of_out {w z G S : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p) :
    dupEvenMassGe4 w z G S m a Δ p = 0 := by
  have h1 := dupEvenMassGe4_le_evenMass w z G S m a Δ p
  rw [evenMass_zero_of_out hw m a Δ hp h] at h1
  exact le_antisymm h1 (dupEvenMassGe4_nonneg w z G S m a Δ p)

lemma dupOddMass_zero_of_out {w z G S : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 3 * pExp w p ≤ a ∨ a + Δ ≤ pExp w p) :
    dupOddMass w z G S m a Δ p = 0 := by
  have h1 := dupOddMass_le_oddMass w z G S m a Δ p
  rw [oddMass_zero_of_out hw m a Δ hp h] at h1
  exact le_antisymm h1 (dupOddMass_nonneg w z G S m a Δ p)

lemma dupEvenMassGe4_one_eq_zero (w z G S : ℝ) (a Δ : ℝ) (p : ℕ) :
    dupEvenMassGe4 w z G S 1 a Δ p = 0 := by
  unfold dupEvenMassGe4
  have hEmpty : (admTree w z G).filter (fun d =>
      Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * 1 ∧
      (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d _ h; omega
  rw [hEmpty, Finset.sum_empty, mul_zero]

set_option maxHeartbeats 600000 in
lemma dupOddMass_le_split {w z G S : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {q : ℕ}
    (hq : q ∈ primeSet w z) :
    dupOddMass w z G S m a Δ q ≤
      (∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassGe4 w z G S m (a + pExp w q) Δ r) +
      (∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a + pExp w q) Δ r) +
      (if S ≤ pExp w q then
        ∑ r ∈ (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ pExp w q + Δ),
          (r : ℝ)⁻¹ * evenMass w z G m (a + pExp w q) Δ r
      else 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hq).1.pos
  let S_all := (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = q) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d)
  let T_ge4 : ℕ → Finset (Finset ℕ) := fun r => (admTree w z G).filter (fun d' =>
    Even d'.card ∧ 4 ≤ d'.card ∧ d'.card ≤ 2 * m ∧
    (∃ hne : d'.Nonempty, d'.min' hne = r) ∧
    a + pExp w q < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w q + Δ ∧ hasCloseHigh w S Δ d')
  let T_two : ℕ → Finset (Finset ℕ) := fun r => (admTree w z G).filter (fun d' =>
    d'.card = 2 ∧
    (∃ hne : d'.Nonempty, d'.min' hne = r) ∧
    a + pExp w q < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w q + Δ ∧ hasCloseHigh w S Δ d')
  let T_ev : ℕ → Finset (Finset ℕ) := fun r => (admTree w z G).filter (fun d' =>
    Even d'.card ∧ 2 ≤ d'.card ∧ d'.card ≤ 2 * m ∧
    (∃ hne : d'.Nonempty, d'.min' hne = r) ∧
    a + pExp w q < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w q + Δ)
  let U1 := ((primeSet w z).filter (q < ·)).biUnion T_ge4
  let U2 := ((primeSet w z).filter (q < ·)).biUnion T_two
  let U3 := if S ≤ pExp w q then
    ((primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ pExp w q + Δ)).biUnion T_ev else ∅
  have hpw1 : (((primeSet w z).filter (q < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint T_ge4 := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
    exact hne (hm₁.symm.trans hm₂)
  have hpw2 : (((primeSet w z).filter (q < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint T_two := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.1
    exact hne (hm₁.symm.trans hm₂)
  have hpw3 : (((primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ pExp w q + Δ) : Finset ℕ) : Set ℕ).PairwiseDisjoint T_ev := by
    intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
    exact hne (hm₁.symm.trans hm₂)
  have hU1 : ∑ r ∈ (primeSet w z).filter (q < ·),
      (r : ℝ)⁻¹ * dupEvenMassGe4 w z G S m (a + pExp w q) Δ r = ∑ d' ∈ U1, (prodR d')⁻¹ := by
    dsimp [U1]; rw [Finset.sum_biUnion hpw1]; apply Finset.sum_congr rfl; intro r hr
    unfold dupEvenMassGe4
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hr).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  have hU2 : ∑ r ∈ (primeSet w z).filter (q < ·),
      (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a + pExp w q) Δ r = ∑ d' ∈ U2, (prodR d')⁻¹ := by
    dsimp [U2]; rw [Finset.sum_biUnion hpw2]; apply Finset.sum_congr rfl; intro r hr
    unfold dupEvenMassTwo
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hr).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
  have hU3 : (if S ≤ pExp w q then
      ∑ r ∈ (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ pExp w q + Δ),
        (r : ℝ)⁻¹ * evenMass w z G m (a + pExp w q) Δ r else 0) = ∑ d' ∈ U3, (prodR d')⁻¹ := by
    dsimp [U3]
    split_ifs
    · rw [Finset.sum_biUnion hpw3]; apply Finset.sum_congr rfl; intro r hr
      unfold evenMass
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hr).1).1.pos
      rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
    · simp
  rw [hU1, hU2, hU3]
  unfold dupOddMass
  change (q : ℝ) * ∑ d ∈ S_all, (prodR d)⁻¹ ≤ _
  rw [Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_all, d.erase q ∈ (U1 ∪ U2) ∪ U3 ∧
      (q : ℝ) * (prodR d)⁻¹ = (prodR (d.erase q))⁻¹ := by
    intro d hd
    obtain ⟨hdT, hodd, hcard3, hcardhi, ⟨hne, hmin⟩, hga, hgb, hclose⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hqd : q ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase q ∈ admTree w z G := by rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'card : (d.erase q).card + 1 = d.card := Finset.card_erase_add_one hqd
    have hd'ne : (d.erase q).Nonempty := Finset.card_pos.mp (by omega)
    let r := (d.erase q).min' hd'ne
    have hrd' : r ∈ d.erase q := Finset.min'_mem (d.erase q) hd'ne
    have hrd : r ∈ d := Finset.mem_of_mem_erase hrd'
    have hqr : q < r := lt_of_le_of_ne (hmin ▸ Finset.min'_le d r hrd) (Ne.symm (Finset.ne_of_mem_erase hrd'))
    have hev' : Even (d.erase q).card := by rw [Nat.even_iff] at hodd ⊢; omega
    have hga' : a + pExp w q < gapOf w G (d.erase q) := by rw [gapOf_erase hqd] at hga; linarith
    have hgb' : gapOf w G (d.erase q) ≤ a + pExp w q + Δ := by rw [gapOf_erase hqd] at hgb; linarith
    have hprod_eq : (q : ℝ) * (prodR d)⁻¹ = (prodR (d.erase q))⁻¹ := by
      unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hqd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hq_pos.ne', one_mul]
    refine ⟨?_, hprod_eq⟩
    have hsp := hasCloseHigh_split_min hw hsub hne (by simpa [hmin] using hd'ne) hclose
    simp only [hmin] at hsp
    rcases hsp with hcl' | ⟨hSq, hr_le⟩
    · apply mem_union_left
      by_cases hc2 : (d.erase q).card = 2
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hsub hrd, hqr⟩,
          mem_filter.mpr ⟨hd'T, hc2, ⟨hd'ne, rfl⟩, hga', hgb', hcl'⟩⟩)
      · have h4 : 4 ≤ (d.erase q).card := by rw [Nat.even_iff] at hev'; omega
        exact mem_union_left _ (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hsub hrd, hqr⟩,
          mem_filter.mpr ⟨hd'T, hev', h4, by omega, ⟨hd'ne, rfl⟩, hga', hgb', hcl'⟩⟩)
    · apply mem_union_right
      dsimp [U3]; rw [if_pos hSq]
      exact mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨hsub hrd, hqr, hr_le⟩,
        mem_filter.mpr ⟨hd'T, hev', by omega, by omega, ⟨hd'ne, rfl⟩, hga', hgb'⟩⟩
  have hsum_eq' : ∑ d ∈ S_all, (q : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_all, (prodR (d.erase q))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_all, (prodR (d.erase q))⁻¹ =
      ∑ d' ∈ S_all.image (fun d => d.erase q), (prodR d')⁻¹ := by
    symm; refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hq₁ : q ∈ d₁ := hm₁ ▸ Finset.min'_mem d₁ hne₁
    have hq₂ : q ∈ d₂ := hm₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hq₁, ← Finset.insert_erase hq₂, heq]
  have himg_sub : S_all.image (fun d => d.erase q) ⊆ (U1 ∪ U2) ∪ U3 := by
    intro d' hd'; obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'; exact (hinj_map d hd).1
  rw [hsum_img]
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹) himg_sub
    (fun _ _ _ => by unfold prodR; positivity)
  have h2 := sum_union_le_of_nonneg (s₁ := U1 ∪ U2) (s₂ := U3) (f := fun d' => (prodR d')⁻¹)
    (fun _ => by unfold prodR; positivity)
  have h3 := sum_union_le_of_nonneg (s₁ := U1) (s₂ := U2) (f := fun d' => (prodR d')⁻¹)
    (fun _ => by unfold prodR; positivity)
  linarith

set_option maxHeartbeats 600000 in
lemma dupEvenMassGe4_succ_le {w z G S : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    dupEvenMassGe4 w z G S (m + 1) a Δ p ≤
      (∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * dupOddMass w z G S m (a + pExp w p) Δ q) +
      (if S ≤ pExp w p then
        ∑ q ∈ (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ pExp w p + Δ),
          (q : ℝ)⁻¹ * oddMass w z G m (a + pExp w p) Δ q
      else 0) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_all := (admTree w z G).filter (fun d =>
    Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d)
  let T_dup : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    ¬ Even d'.card ∧ 3 ≤ d'.card ∧ d'.card ≤ 2 * m + 1 ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ ∧ hasCloseHigh w S Δ d')
  let T_odd : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    ¬ Even d'.card ∧ 3 ≤ d'.card ∧ d'.card ≤ 2 * m + 1 ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ)
  let U1 := ((primeSet w z).filter (p < ·)).biUnion T_dup
  let U2 := if S ≤ pExp w p then
    ((primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ pExp w p + Δ)).biUnion T_odd else ∅
  have hpw1 : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint T_dup := by
    intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
    exact hne (hm₁.symm.trans hm₂)
  have hpw2 : (((primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ pExp w p + Δ) : Finset ℕ) : Set ℕ).PairwiseDisjoint T_odd := by
    intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
    exact hne (hm₁.symm.trans hm₂)
  have hU1 : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * dupOddMass w z G S m (a + pExp w p) Δ q = ∑ d' ∈ U1, (prodR d')⁻¹ := by
    dsimp [U1]; rw [Finset.sum_biUnion hpw1]; apply Finset.sum_congr rfl; intro q hq
    unfold dupOddMass
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  have hU2 : (if S ≤ pExp w p then
      ∑ q ∈ (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ pExp w p + Δ),
        (q : ℝ)⁻¹ * oddMass w z G m (a + pExp w p) Δ q else 0) = ∑ d' ∈ U2, (prodR d')⁻¹ := by
    dsimp [U2]
    split_ifs
    · rw [Finset.sum_biUnion hpw2]; apply Finset.sum_congr rfl; intro q hq
      unfold oddMass
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
      rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
    · simp
  rw [hU1, hU2]
  unfold dupEvenMassGe4
  change (p : ℝ) * ∑ d ∈ S_all, (prodR d)⁻¹ ≤ _
  rw [Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_all, d.erase p ∈ U1 ∪ U2 ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, heven, hcard4, hcardhi, ⟨hne, hmin⟩, hga, hgb, hclose⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hqd'))
    have hodd' : ¬ Even (d.erase p).card := by rw [Nat.even_iff] at heven ⊢; omega
    have hga' : a + pExp w p < gapOf w G (d.erase p) := by rw [gapOf_erase hpd] at hga; linarith
    have hgb' : gapOf w G (d.erase p) ≤ a + pExp w p + Δ := by rw [gapOf_erase hpd] at hgb; linarith
    have hprod_eq : (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
      unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
    refine ⟨?_, hprod_eq⟩
    have hsp := hasCloseHigh_split_min hw hsub hne (by simpa [hmin] using hd'ne) hclose
    simp only [hmin] at hsp
    rcases hsp with hcl' | ⟨hSp, hq_le⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
        mem_filter.mpr ⟨hd'T, hodd', by omega, by omega, ⟨hd'ne, rfl⟩, hga', hgb', hcl'⟩⟩)
    · apply mem_union_right
      dsimp [U2]; rw [if_pos hSp]
      exact mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq, hq_le⟩,
        mem_filter.mpr ⟨hd'T, hodd', by omega, by omega, ⟨hd'ne, rfl⟩, hga', hgb'⟩⟩
  have hsum_eq' : ∑ d ∈ S_all, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_all, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_all, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_all.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm; refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hm₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hm₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_all.image (fun d => d.erase p) ⊆ U1 ∪ U2 := by
    intro d' hd'; obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'; exact (hinj_map d hd).1
  rw [hsum_img]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹) himg_sub
    (fun _ _ _ => by unfold prodR; positivity)).trans
    (sum_union_le_of_nonneg (f := fun d' => (prodR d')⁻¹) (fun _ => by unfold prodR; positivity))

noncomputable def cClose : ℝ := 4 * CM + 3

lemma cClose_pos : 0 < cClose := by unfold cClose; linarith [CM_pos]

lemma sum_close_inv_p_le {w z : ℝ} (hw : 4 ≤ w) {u : ℝ} (hu : 1 ≤ u) :
    let Δ := 1 / Real.log w
    ∑ r ∈ (primeSet w z).filter (fun r => u < pExp w r ∧ pExp w r ≤ u + Δ), (r : ℝ)⁻¹ ≤
      cClose / (u * Real.log w) := by
  intro Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hm := sum_inv_p_e_le hw hu (by linarith : u ≤ u + Δ)
    ((primeSet w z).filter (fun r => u < pExp w r ∧ pExp w r ≤ u + Δ))
    (fun r hr => by
      obtain ⟨hrP, hlo, hhi⟩ := mem_filter.mp hr
      exact ⟨(mem_primeSet_spec hw1 hrP).1, hlo, hhi⟩)
  have heq : (u + Δ - u) / u + (4 * CM + 2) / (u * Real.log w) = cClose / (u * Real.log w) := by
    unfold cClose; dsimp [Δ]
    have hu0 : u ≠ 0 := by linarith
    field_simp; ring
  linarith

lemma dupEvenMassTwo_le {w z G S : ℝ} (hw : 4 ≤ w) (hS4 : 4 ≤ S) (a : ℝ) {r : ℕ}
    (hr : r ∈ primeSet w z) :
    let Δ := 1 / Real.log w
    dupEvenMassTwo w z G S a Δ r ≤
      if S ≤ pExp w r ∧ G - 2 * pExp w r - 2 * Δ ≤ a ∧ a < G - 2 * pExp w r ∧
          2 * pExp w r ≤ a + Δ then
        cClose / (S * Real.log w)
      else 0 := by
  intro Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hr_spec := mem_primeSet_spec hw1 hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_spec.1.pos
  let y := pExp w r
  have hy1 : 1 < y := hr_spec.2.2.2.1
  let S_two := (admTree w z G).filter (fun d =>
    d.card = 2 ∧ (∃ hne : d.Nonempty, d.min' hne = r) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d)
  by_cases hcond : S ≤ y ∧ G - 2 * y - 2 * Δ ≤ a ∧ a < G - 2 * y ∧ 2 * y ≤ a + Δ
  · rw [if_pos hcond]
    unfold dupEvenMassTwo
    change (r : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ ≤ _
    rw [Finset.mul_sum]
    let Q := (primeSet w z).filter (fun s => y < pExp w s ∧ pExp w s ≤ y + Δ)
    have hmap : ∀ d ∈ S_two, ∃ s ∈ Q, d = {r, s} ∧ (r : ℝ) * (prodR d)⁻¹ = (s : ℝ)⁻¹ := by
      intro d hd
      obtain ⟨hdT, hc2, ⟨hne, hmin⟩, _, _, hclose⟩ := mem_filter.mp hd
      have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      have hrd : r ∈ d := hmin ▸ Finset.min'_mem d hne
      have hc_er : (d.erase r).card = 1 := by
        have := Finset.card_erase_add_one hrd; omega
      obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hc_er
      have hsd : s ∈ d := Finset.mem_of_mem_erase (hs_eq ▸ mem_singleton_self s)
      have hrs : r < s := lt_of_le_of_ne (hmin ▸ Finset.min'_le d s hsd)
        (Ne.symm (Finset.ne_of_mem_erase (hs_eq ▸ mem_singleton_self s)))
      have hd_eq : d = {r, s} := by
        rw [← Finset.insert_erase hrd, hs_eq]
      have hclose_rs : pExp w s ≤ y + Δ := by
        obtain ⟨r₁, hr₁, r₂, hr₂, hr12, _, hcl⟩ := hclose
        rw [hd_eq] at hr₁ hr₂
        simp only [mem_insert, mem_singleton] at hr₁ hr₂
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
        · omega
        · exact hcl
        · omega
        · omega
      have hy_lt_s : y < pExp w s := by
        unfold y pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hr_pos (by exact_mod_cast hrs)) hlw
      have hprod : (r : ℝ) * (prodR d)⁻¹ = (s : ℝ)⁻¹ := by
        rw [hd_eq]; unfold prodR
        rw [Finset.prod_pair (by omega : r ≠ s), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hr_pos.ne', one_mul]
      exact ⟨s, mem_filter.mpr ⟨hsub hsd, hy_lt_s, hclose_rs⟩, hd_eq, hprod⟩
    have hsum_le : ∑ d ∈ S_two, (r : ℝ) * (prodR d)⁻¹ ≤ ∑ s ∈ Q, (s : ℝ)⁻¹ := by
      have himg : S_two ⊆ Q.image (fun s => ({r, s} : Finset ℕ)) := by
        intro d hd
        obtain ⟨s, hsQ, hd_eq, _⟩ := hmap d hd
        exact mem_image.mpr ⟨s, hsQ, hd_eq.symm⟩
      calc ∑ d ∈ S_two, (r : ℝ) * (prodR d)⁻¹
          ≤ ∑ d ∈ Q.image (fun s => ({r, s} : Finset ℕ)), (r : ℝ) * (prodR d)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => by unfold prodR; positivity)
        _ ≤ ∑ s ∈ Q, (r : ℝ) * (prodR ({r, s} : Finset ℕ))⁻¹ :=
            Finset.sum_image_le_of_nonneg (fun _ _ => by unfold prodR; positivity)
        _ = ∑ s ∈ Q, (s : ℝ)⁻¹ := by
            apply Finset.sum_congr rfl; intro s hs
            have hys := (mem_filter.mp hs).2.1
            have hs_pos : (0 : ℝ) < (s : ℝ) := by
              exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp hs).1).1.pos
            have hrs : r ≠ s := by
              intro heq; subst heq; linarith
            unfold prodR
            rw [Finset.prod_pair hrs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    have hQ := sum_close_inv_p_le (z := z) hw hy1.le
    have hS_le_y : cClose / (y * Real.log w) ≤ cClose / (S * Real.log w) :=
      div_le_div_of_nonneg_left cClose_pos.le (by positivity) (mul_le_mul_of_nonneg_right hcond.1 hlw.le)
    exact hsum_le.trans (hQ.trans hS_le_y)
  · rw [if_neg hcond]
    have hEmpty : S_two = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hmem
      obtain ⟨hc2, ⟨hne, hmin⟩, hga, hgb, hclose⟩ := hmem
      have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hd).1
      have hrd : r ∈ d := hmin ▸ Finset.min'_mem d hne
      have hc_er : (d.erase r).card = 1 := by have := Finset.card_erase_add_one hrd; omega
      obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hc_er
      have hsd : s ∈ d := Finset.mem_of_mem_erase (hs_eq ▸ mem_singleton_self s)
      have hrs : r < s := lt_of_le_of_ne (hmin ▸ Finset.min'_le d s hsd)
        (Ne.symm (Finset.ne_of_mem_erase (hs_eq ▸ mem_singleton_self s)))
      have hd_eq : d = {r, s} := by rw [← Finset.insert_erase hrd, hs_eq]
      have hS_r : S ≤ y ∧ pExp w s ≤ y + Δ := by
        obtain ⟨r₁, hr₁, r₂, hr₂, hr12, hSr1, hcl⟩ := hclose
        rw [hd_eq] at hr₁ hr₂
        simp only [mem_insert, mem_singleton] at hr₁ hr₂
        rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl
        · omega
        · exact ⟨hSr1, hcl⟩
        · omega
        · omega
      have hy_lt_s : y < pExp w s := by
        unfold y pExp
        exact div_lt_div_of_pos_right (Real.log_lt_log hr_pos (by exact_mod_cast hrs)) hlw
      have hgap_eq : gapOf w G d = G - y - pExp w s := by
        unfold gapOf y
        rw [hd_eq, Finset.sum_pair (by omega : r ≠ s)]; ring
      have hfilt : d.filter (r ≤ ·) = d := by
        ext t; simp only [mem_filter, and_iff_left_iff_imp]; intro ht
        exact hmin ▸ Finset.min'_le d t ht
      have hadm := (mem_filter.mp hd).2 r hrd
      dsimp only at hadm
      rw [hfilt] at hadm
      have h2y : 2 * y ≤ gapOf w G d := (le_max_left _ _).trans (hadm (by rw [hc2]; exact even_two))
      exact hcond ⟨hS_r.1, by linarith, by linarith, by linarith⟩
    unfold dupEvenMassTwo
    change (r : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ ≤ 0
    rw [hEmpty, Finset.sum_empty, mul_zero]

set_option maxHeartbeats 600000 in
lemma dupEvenMassTwo_odd_sum_le {w z G S : ℝ} (hw : 4 ≤ w) (hlw4 : 4 ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hS4 : 4 ≤ S)
    {a' : ℝ} (ha' : 2 - 1 / Real.log w ≤ a') {q : ℕ} (hq : q ∈ primeSet w z)
    (hact : pExp w q < a' + 1 / Real.log w ∧ a' < G - 3 * pExp w q) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a' + pExp w q) Δ r ≤
      (26 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / pExp w q) := by
  intro B Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  let x := pExp w q
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hq).2.2.2.1
  let Rset := (primeSet w z).filter (fun r =>
    q < r ∧ S ≤ pExp w r ∧ G - 2 * pExp w r - 2 * Δ ≤ a' + x ∧
      a' + x < G - 2 * pExp w r ∧ 2 * pExp w r ≤ a' + x + Δ)
  by_cases hne : Rset.Nonempty
  · obtain ⟨r₀, hr₀⟩ := hne
    obtain ⟨hr₀P, hqr₀, hSr₀, hlo₀, hhi₀, h2r₀⟩ := mem_filter.mp hr₀
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
    have hx_lt_r0 : x < pExp w r₀ := by
      unfold x pExp
      exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr₀)) hlw
    let u₀ : ℝ := (G - a' - x) / 2 - 2 * Δ
    have hu₀_ge3 : 3 ≤ u₀ := by dsimp [u₀]; linarith only [hSr₀, hhi₀, hS4, hΔ_le]
    have hu₀_ge_half_x : x / 2 ≤ u₀ := by
      have h1 : x < u₀ + 2 * Δ := by dsimp [u₀]; linarith only [hx_lt_r0, hhi₀, hΔ_pos]
      linarith only [hu₀_ge3, h1, hΔ_le]
    have ha'_ge : (2 : ℝ) / 5 * B ≤ a' := by
      have h4r : 4 * pExp w r₀ ≤ G + Δ := by linarith only [hhi₀, h2r₀]
      have hax : (19 : ℝ) / 20 * B - 5 / 2 * Δ ≤ a' + x := by linarith only [hlo₀, h4r, hG_lo]
      linarith only [hax, hact.1, hB, hΔ_le]
    have hq_ge : (4 : ℝ) / 25 * Δ * B ^ 2 ≤ cubicQ a' Δ := by
      have h1 := cubicQ_ge_mul_sq (by linarith only [ha'_ge, hBpos] : 0 ≤ a') hΔ_pos.le
      have h2 : (4 : ℝ) / 25 * B ^ 2 ≤ a' ^ 2 := by nlinarith only [ha'_ge, hBpos]
      have h3 := mul_le_mul_of_nonneg_left h2 hΔ_pos.le
      linarith only [h1, h3]
    have hsum1 : ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a' + x) Δ r ≤
        (cClose / (S * Real.log w)) * ∑ r ∈ Rset, (r : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ (primeSet w z).filter (q < ·), (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a' + x) Δ r
          ≤ ∑ r ∈ (primeSet w z).filter (q < ·),
              (if S ≤ pExp w r ∧ G - 2 * pExp w r - 2 * Δ ≤ a' + x ∧
                  a' + x < G - 2 * pExp w r ∧ 2 * pExp w r ≤ a' + x + Δ then
                (cClose / (S * Real.log w)) * (r : ℝ)⁻¹ else 0) := by
            apply Finset.sum_le_sum; intro r hr
            have hrP := (mem_filter.mp hr).1
            have h2 := mul_le_mul_of_nonneg_left (dupEvenMassTwo_le (G := G) hw hS4 (a' + x) hrP)
              (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
            dsimp only [Δ] at h2 ⊢
            refine h2.trans ?_
            split_ifs
            · apply le_of_eq; ring
            · simp
        _ = ∑ r ∈ Rset, (cClose / (S * Real.log w)) * (r : ℝ)⁻¹ := by
            rw [← Finset.sum_filter]; congr 1; ext r; simp only [Rset, mem_filter]; tauto
    have hsum_R : ∑ r ∈ Rset, (r : ℝ)⁻¹ ≤ 4 * cClose / (x * Real.log w) := by
      have hm := sum_inv_p_e_le hw (by linarith only [hu₀_ge3] : 1 ≤ u₀)
        (by linarith only [hΔ_pos] : u₀ ≤ u₀ + 2 * Δ) Rset (fun r hr => by
          obtain ⟨hrP, _, _, hlo, hhi, _⟩ := mem_filter.mp hr
          exact ⟨(mem_primeSet_spec hw1 hrP).1, by dsimp [u₀]; unfold pExp at hlo; linarith only [hlo, hΔ_pos],
            by dsimp [u₀]; unfold pExp at hhi; linarith only [hhi]⟩)
      have h2c : (u₀ + 2 * Δ - u₀) / u₀ + (4 * CM + 2) / (u₀ * Real.log w) ≤ 2 * cClose / (u₀ * Real.log w) := by
        have heq : (u₀ + 2 * Δ - u₀) / u₀ + (4 * CM + 2) / (u₀ * Real.log w) =
            (4 * CM + 4) / (u₀ * Real.log w) := by
          dsimp [Δ]
          have hu0_ne : u₀ ≠ 0 := by linarith only [hu₀_ge3]
          field_simp; ring
        rw [heq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold cClose; linarith only [CM_pos]
      have h3 : 2 * cClose / (u₀ * Real.log w) ≤ 4 * cClose / (x * Real.log w) := by
        have heq : 4 * cClose / (x * Real.log w) = 2 * cClose / ((x / 2) * Real.log w) := by ring
        rw [heq]
        exact div_le_div_of_nonneg_left (by linarith only [cClose_pos]) (by positivity)
          (mul_le_mul_of_nonneg_right hu₀_ge_half_x hlw.le)
      exact hm.trans (h2c.trans h3)
    have hprod : (cClose / (S * Real.log w)) * (4 * cClose / (x * Real.log w)) ≤
        (26 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / x) := by
      have h1 : (cClose / (S * Real.log w)) * (4 * cClose / (x * Real.log w)) =
          (4 * cClose ^ 2 / (S * Real.log w)) * (Δ / x) := by
        dsimp [Δ]; ring
      have h2 : Δ / x ≤ (25 / 4) / B ^ 2 * (cubicQ a' Δ / x) := by
        have h3 : Δ ≤ (25 / 4) / B ^ 2 * cubicQ a' Δ := by
          rw [show (25 / 4 : ℝ) / B ^ 2 * cubicQ a' Δ = (25 / 4) * cubicQ a' Δ / B ^ 2 by ring,
            le_div_iff₀ (sq_pos_of_pos hBpos)]
          linarith only [hq_ge]
        calc Δ / x ≤ ((25 / 4) / B ^ 2 * cubicQ a' Δ) / x :=
              div_le_div_of_nonneg_right h3 (by linarith only [hx1])
          _ = (25 / 4) / B ^ 2 * (cubicQ a' Δ / x) := by ring
      have h3 : (4 * cClose ^ 2 / (S * Real.log w)) * (Δ / x) ≤
          (25 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / x) := by
        have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * cClose ^ 2 / (S * Real.log w) by
          have := cClose_pos; positivity)
        linarith only [hmul, show (4 * cClose ^ 2 / (S * Real.log w)) * ((25 / 4) / B ^ 2 * (cubicQ a' Δ / x)) =
          (25 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / x) by ring]
      have h4 : (25 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / x) ≤
          (26 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / x) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (cubicQ_nonneg (by linarith only [ha', hΔ_le]) hΔ_pos.le) (by linarith only [hx1]))
        apply div_le_div_of_nonneg_right _ (sq_nonneg B)
        apply div_le_div_of_nonneg_right _ (by positivity)
        have := sq_nonneg cClose; linarith only [this]
      linarith only [h1, h3, h4]
    exact hsum1.trans ((mul_le_mul_of_nonneg_left hsum_R (by have := cClose_pos; positivity)).trans hprod)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a' + x) Δ r ≤ 0 := by
      have hle : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a' + x) Δ r ≤
          ∑ r ∈ (primeSet w z).filter (q < ·), (0 : ℝ) := by
        apply Finset.sum_le_sum; intro r hr
        have hrP := (mem_filter.mp hr).1
        have hqr := (mem_filter.mp hr).2
        have hnot : ¬ (S ≤ pExp w r ∧ G - 2 * pExp w r - 2 * Δ ≤ a' + x ∧
            a' + x < G - 2 * pExp w r ∧ 2 * pExp w r ≤ a' + x + Δ) := by
          intro h
          have : r ∈ Rset := mem_filter.mpr ⟨hrP, hqr, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
          rw [hne] at this; exact notMem_empty r this
        have h2 := dupEvenMassTwo_le (G := G) hw hS4 (a' + x) hrP
        dsimp only [Δ] at h2 ⊢
        rw [if_neg hnot] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
        rwa [mul_zero] at h3
      simpa using hle
    have hrhs_nn : 0 ≤ (26 * cClose ^ 2 / (S * Real.log w)) / B ^ 2 * (cubicQ a' Δ / x) := by
      have := cClose_pos
      have := cubicQ_nonneg (by linarith only [ha', hΔ_le] : 0 ≤ a') hΔ_pos.le
      positivity
    exact hzero.trans hrhs_nn

noncomputable def cDup : ℝ :=
  8 * (26 * cClose ^ 2 + 9 * cClose) + 4 * (1 + cDelta) * cClose

lemma cDup_pos : 0 < cDup := by
  unfold cDup cDelta cA
  have := cClose_pos; have := CM_pos; positivity

set_option maxHeartbeats 600000 in
private lemma dupOddMass_step {w z G S Dk Ck : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hS4 : 4 ≤ S)
    (hDk_nn : 0 ≤ Dk) (hCk_ge1 : 1 ≤ Ck) (k : ℕ)
    (hEven : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
        evenMass w z G k a Δ p ≤
          Ck / B ^ 2 *
            (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0))
    (hDupEven : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
        dupEvenMassGe4 w z G S k a Δ p ≤
          Dk / B ^ 2 *
            (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
      dupOddMass w z G S k a' Δ q ≤
        (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
          Dk / B ^ 2 * (max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
            (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)) +
          ((26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * Ck) / B ^ 2 *
            (cubicQ a' Δ / pExp w q)
        else 0) := by
  intro B Δ a' ha' q hq
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  let x := pExp w q
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hq).2.2.2.1
  by_cases hact : x < a' + Δ ∧ a' < G - 3 * x
  · rw [if_pos hact]
    have hsp := dupOddMass_le_split (G := G) (S := S) hw1 k a' Δ hq
    -- Part 1: propagate dupEvenMassGe4 via the exact oddMass_step_of_even algebra.
    have hpart1 : ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassGe4 w z G S k (a' + x) Δ r ≤
        Dk / B ^ 2 * (max 0 (cubicQ a' Δ / x - Δ * x) +
          (cDelta / Real.log w) * (cubicQ a' Δ / x)) := by
      let U := (a' + x + Δ) / 2
      have hxU : x < U := by dsimp [U]; linarith
      let S_r := (primeSet w z).filter (fun r => q < r ∧ 2 * pExp w r ≤ a' + x + Δ)
      have hsum_le : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * dupEvenMassGe4 w z G S k (a' + x) Δ r ≤
          Dk / B ^ 2 * cubicQ (a' + x) Δ *
            ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
        rw [Finset.mul_sum]
        have h1 : ∑ r ∈ (primeSet w z).filter (q < ·),
            (r : ℝ)⁻¹ * dupEvenMassGe4 w z G S k (a' + x) Δ r ≤
            ∑ r ∈ (primeSet w z).filter (q < ·),
              (if 2 * pExp w r ≤ a' + x + Δ then
                Dk / B ^ 2 * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
              else 0) := by
          apply Finset.sum_le_sum; intro r hr
          have hrP := (mem_filter.mp hr).1
          have hih := hDupEven (a' + x) (by linarith) r hrP
          refine (mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)).trans ?_
          split_ifs with h1' h2' h2'
          · apply le_of_eq; ring
          · exfalso; exact h2' h1'.1
          · have : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
            have : 0 < pExp w r := by linarith [(mem_primeSet_spec hw1 hrP).2.2.2.1]
            simp only [mul_zero]; positivity
          · simp
        exact h1.trans_eq (by rw [← Finset.sum_filter]; congr 1; ext r; simp only [S_r, mem_filter]; tauto)
      have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r (fun r hr => by
        obtain ⟨hrP, hqr, hle⟩ := mem_filter.mp hr
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
        have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
          unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
        exact ⟨(mem_primeSet_spec hw1 hrP).1, hx_lt_r, by dsimp [U]; unfold pExp at hle; linarith⟩)
      have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
          (1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) := by
        have heq : 1 / U = 2 / (a' + x + Δ) := by
          dsimp [U]
          have hne : a' + x + Δ ≠ 0 := by linarith
          field_simp
        unfold pExp cA; linarith
      have hq_ax_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
      have hprod1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) ≤
          max 0 (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
        have hs_pos : 0 < a' + x + Δ := by linarith
        have hdiv_ge : Δ * (a' + x) ≤ cubicQ (a' + x) Δ / (a' + x + Δ) := by
          rw [le_div_iff₀ hs_pos, cubicQ_eq]
          have hnn : Δ ^ 3 / 3 ≥ 0 := by positivity
          nlinarith
        have hstep1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) =
            cubicQ (a' + x) Δ / x - 2 * (cubicQ (a' + x) Δ / (a' + x + Δ)) := by ring
        have hstep2 : cubicQ (a' + x) Δ / x - 2 * (Δ * (a' + x)) =
            (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
          rw [cubicQ_eq, cubicQ_eq]
          have hx0 : x ≠ 0 := by linarith
          field_simp; ring
        have hmax := le_max_right (0 : ℝ) (cubicQ a' Δ / x - Δ * x)
        linarith
      have hΔ2_le : Δ ^ 2 ≤ Δ * (cubicQ a' Δ / x) := by
        have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a') hΔ_pos.le
        have h1 : 1 ≤ a' ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
        have h2 : Δ ≤ cubicQ a' Δ / x := by
          calc Δ = Δ * 1 := by ring
            _ ≤ Δ * (a' ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
            _ = (Δ * a' ^ 2) / x := by ring
            _ ≤ cubicQ a' Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
        nlinarith
      have hq9 : cubicQ (a' + x) Δ ≤ 9 * cubicQ a' Δ := by
        rw [cubicQ_eq, cubicQ_eq]
        have hax : a' + x ≤ 3 * a' := by linarith
        have h1 : (a' + x) ^ 2 + (a' + x) * Δ + Δ ^ 2 / 3 ≤
            9 * (a' ^ 2 + a' * Δ + Δ ^ 2 / 3) := by nlinarith
        nlinarith
      have herr_le : cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w)) ≤
          (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by
        have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
        have hx2 : x ≤ x ^ 2 := by nlinarith
        have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
          div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
        calc cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w))
            ≤ (9 * cubicQ a' Δ) * (cA / (x * Real.log w)) :=
              mul_le_mul hq9 h1 (by positivity)
                (mul_nonneg (by norm_num) (cubicQ_nonneg (by linarith) hΔ_pos.le))
          _ = (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by ring
      have hcomb : cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) ≤
          max 0 (cubicQ a' Δ / x - Δ * x) + (cDelta / Real.log w) * (cubicQ a' Δ / x) := by
        have hΔ_eq : Δ * (cubicQ a' Δ / x) = (1 / Real.log w) * (cubicQ a' Δ / x) := rfl
        have hcD : (1 / Real.log w) * (cubicQ a' Δ / x) + (9 * cA / Real.log w) * (cubicQ a' Δ / x) =
            (cDelta / Real.log w) * (cubicQ a' Δ / x) := by unfold cDelta; ring
        rw [mul_add]; linarith
      have hfinal := hsum_le.trans (mul_le_mul_of_nonneg_left hm'
        (mul_nonneg (div_nonneg hDk_nn (sq_nonneg B)) hq_ax_nn))
      have hassoc : Dk / B ^ 2 * cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) =
          Dk / B ^ 2 * (cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w))) := by ring
      rw [hassoc] at hfinal
      exact hfinal.trans (mul_le_mul_of_nonneg_left hcomb (div_nonneg hDk_nn (sq_nonneg B)))
    -- Part 2: dupEvenMassTwo_odd_sum_le
    have hpart2 : ∑ r ∈ (primeSet w z).filter (q < ·),
        (r : ℝ)⁻¹ * dupEvenMassTwo w z G S (a' + x) Δ r ≤
        (26 * cClose ^ 2 / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a' Δ / x) := by
      have h1 := dupEvenMassTwo_odd_sum_le hw hlw4 hB hG_lo hS4 ha' hq hact
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (cubicQ_nonneg (by linarith) hΔ_pos.le) (by linarith))
      apply div_le_div_of_nonneg_right _ (sq_nonneg B)
      have hnn : 0 ≤ 26 * cClose ^ 2 / (S * Real.log w) := by have := cClose_pos; positivity
      nlinarith
    -- Part 3: new close pair (S ≤ x ∧ e r ≤ x + Δ) from evenMass
    have hpart3 : (if S ≤ x then
        ∑ r ∈ (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ x + Δ),
          (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r else 0) ≤
        (9 * cClose / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a' Δ / x) := by
      have hq_nn : 0 ≤ cubicQ a' Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
      split_ifs with hSx
      · have hq9 : cubicQ (a' + x) Δ ≤ 9 * cubicQ a' Δ := by
          rw [cubicQ_eq, cubicQ_eq]
          have h1 : (a' + x) ^ 2 + (a' + x) * Δ + Δ ^ 2 / 3 ≤
              9 * (a' ^ 2 + a' * Δ + Δ ^ 2 / 3) := by nlinarith
          nlinarith
        have hsum : ∑ r ∈ (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ x + Δ),
            (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
            Ck / B ^ 2 * (9 * cubicQ a' Δ / x) *
              ∑ r ∈ (primeSet w z).filter (fun r => x < pExp w r ∧ pExp w r ≤ x + Δ), (r : ℝ)⁻¹ := by
          have hsub_r : (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ x + Δ) ⊆
              (primeSet w z).filter (fun r => x < pExp w r ∧ pExp w r ≤ x + Δ) := by
            intro r hr
            obtain ⟨hrP, hqr, hle⟩ := mem_filter.mp hr
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
            have hx_lt_r : x < pExp w r := by
              unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
            exact mem_filter.mpr ⟨hrP, hx_lt_r, hle⟩
          rw [Finset.mul_sum]
          calc ∑ r ∈ (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ x + Δ),
                (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r
              ≤ ∑ r ∈ (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ x + Δ),
                  Ck / B ^ 2 * (9 * cubicQ a' Δ / x) * (r : ℝ)⁻¹ := by
                apply Finset.sum_le_sum; intro r hr
                have hrP := (mem_filter.mp hr).1
                have hqr := (mem_filter.mp hr).2.1
                have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
                have hx_lt_r : x < pExp w r := by
                  unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
                have hih := hEven (a' + x) (by linarith) r hrP
                refine (mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)).trans ?_
                split_ifs
                · have hdiv : cubicQ (a' + x) Δ / pExp w r ≤ 9 * cubicQ a' Δ / x := by
                    calc cubicQ (a' + x) Δ / pExp w r
                        ≤ (9 * cubicQ a' Δ) / pExp w r := div_le_div_of_nonneg_right hq9 (by linarith)
                      _ ≤ (9 * cubicQ a' Δ) / x := div_le_div_of_nonneg_left (by linarith) (by linarith) hx_lt_r.le
                  have hmul := mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hdiv (div_nonneg (by linarith : 0 ≤ Ck) (sq_nonneg B)))
                    (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
                  linarith [hmul, show (r : ℝ)⁻¹ * (Ck / B ^ 2 * (9 * cubicQ a' Δ / x)) =
                    Ck / B ^ 2 * (9 * cubicQ a' Δ / x) * (r : ℝ)⁻¹ by ring]
                · rw [mul_zero, mul_zero]; positivity
            _ ≤ ∑ r ∈ (primeSet w z).filter (fun r => x < pExp w r ∧ pExp w r ≤ x + Δ),
                  Ck / B ^ 2 * (9 * cubicQ a' Δ / x) * (r : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)
        have hm := sum_close_inv_p_le (z := z) hw hx1.le
        have hmS : cClose / (x * Real.log w) ≤ cClose / (S * Real.log w) :=
          div_le_div_of_nonneg_left cClose_pos.le (by positivity) (mul_le_mul_of_nonneg_right hSx hlw.le)
        have hstep := hsum.trans (mul_le_mul_of_nonneg_left (hm.trans hmS) (by positivity))
        linarith [hstep, show Ck / B ^ 2 * (9 * cubicQ a' Δ / x) * (cClose / (S * Real.log w)) =
          (9 * cClose / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a' Δ / x) by ring]
      · have := cClose_pos; positivity
    have hadd_eq : (26 * cClose ^ 2 / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a' Δ / x) +
        (9 * cClose / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a' Δ / x) =
        ((26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a' Δ / x) := by ring
    linarith
  · rw [if_neg hact]
    have hout : G - 3 * x ≤ a' ∨ a' + Δ ≤ x := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [dupOddMass_zero_of_out hw1 k a' Δ hq hout]

set_option maxHeartbeats 600000 in
private lemma dupEvenMassGe4_step {w z G S Dk Ck : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hS4 : 4 ≤ S)
    (hDk_nn : 0 ≤ Dk) (hCk_ge1 : 1 ≤ Ck) (k : ℕ)
    (hOdd : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
        oddMass w z G k a' Δ q ≤ (1 + cDelta) * Ck / B ^ 2 * (cubicQ a' Δ / pExp w q))
    (hDupOdd : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
        dupOddMass w z G S k a' Δ q ≤
          (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
            Dk / B ^ 2 * (max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
              (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)) +
            ((26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * Ck) / B ^ 2 *
              (cubicQ a' Δ / pExp w q)
          else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      dupEvenMassGe4 w z G S (k + 1) a Δ p ≤
        (Dk * (1 + cStep / Real.log w) + cDup / (S * Real.log w) * Ck) / B ^ 2 *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ a ha p hp
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hB_pow_eq_z : w ^ B = z := by
    rw [Real.rpow_def_of_pos hw0]
    have : Real.log w * B = Real.log z := by dsimp [B]; field_simp
    rw [this, Real.exp_log hz]
  let y := pExp w p
  have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
  by_cases hact : 2 * y ≤ a + Δ ∧ a < G - 2 * y
  · rw [if_pos hact]
    have hdecomp := dupEvenMassGe4_succ_le (G := G) (S := S) hw1 k a Δ hp
    have ha74 : (7 : ℝ) / 4 ≤ a := by linarith
    have hy_le_a : y ≤ a := by linarith
    have hQa_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hQ4 : cubicQ (a + y) Δ ≤ 4 * cubicQ a Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have h1 : (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 ≤
          4 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith only [hy_le_a, hy1, hΔ_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
      linarith only [h2]
    let epsOdd : ℝ := (26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * Ck
    have hepsOdd_nn : 0 ≤ epsOdd := by dsimp [epsOdd]; have := cClose_pos; positivity
    -- Bound part 2 (new close pair at even step from oddMass).
    have hpart2 : (if S ≤ y then
        ∑ q ∈ (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ y + Δ),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q else 0) ≤
        (4 * (1 + cDelta) * cClose / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a Δ / y) := by
      have hcD_nn : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
      split_ifs with hSy
      · have hsub_q : (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ y + Δ) ⊆
            (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q ≤ y + Δ) := by
          intro q hq
          obtain ⟨hqP, hpq, hle⟩ := mem_filter.mp hq
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
          have hy_lt_q : y < pExp w q := by
            unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
          exact mem_filter.mpr ⟨hqP, hy_lt_q, hle⟩
        have hsum : ∑ q ∈ (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ y + Δ),
            (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
            (1 + cDelta) * Ck / B ^ 2 * (4 * cubicQ a Δ / y) *
              ∑ q ∈ (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q ≤ y + Δ), (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]
          calc ∑ q ∈ (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ y + Δ),
                (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q
              ≤ ∑ q ∈ (primeSet w z).filter (fun q => p < q ∧ pExp w q ≤ y + Δ),
                  (1 + cDelta) * Ck / B ^ 2 * (4 * cubicQ a Δ / y) * (q : ℝ)⁻¹ := by
                apply Finset.sum_le_sum; intro q hq
                have hqP := (mem_filter.mp hq).1
                have hpq := (mem_filter.mp hq).2.1
                have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
                have hy_lt_q : y < pExp w q := by
                  unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
                have ho := hOdd (a + y) (by linarith) q hqP
                have hdiv : cubicQ (a + y) Δ / pExp w q ≤ 4 * cubicQ a Δ / y := by
                  calc cubicQ (a + y) Δ / pExp w q
                      ≤ (4 * cubicQ a Δ) / pExp w q := div_le_div_of_nonneg_right hQ4 (by linarith)
                    _ ≤ (4 * cubicQ a Δ) / y := div_le_div_of_nonneg_left (by linarith) (by linarith) hy_lt_q.le
                have h1 := mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
                have h2 := mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ (1 + cDelta) * Ck / B ^ 2))
                  (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
                linarith [h1, h2, show (q : ℝ)⁻¹ * ((1 + cDelta) * Ck / B ^ 2 * (4 * cubicQ a Δ / y)) =
                  (1 + cDelta) * Ck / B ^ 2 * (4 * cubicQ a Δ / y) * (q : ℝ)⁻¹ by ring]
            _ ≤ ∑ q ∈ (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q ≤ y + Δ),
                  (1 + cDelta) * Ck / B ^ 2 * (4 * cubicQ a Δ / y) * (q : ℝ)⁻¹ :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_q (fun _ _ _ => by positivity)
        have hm := sum_close_inv_p_le (z := z) hw hy1.le
        have hmS : cClose / (y * Real.log w) ≤ cClose / (S * Real.log w) :=
          div_le_div_of_nonneg_left cClose_pos.le (by positivity) (mul_le_mul_of_nonneg_right hSy hlw.le)
        have hstep := hsum.trans (mul_le_mul_of_nonneg_left (hm.trans hmS) (by positivity))
        linarith [hstep, show (1 + cDelta) * Ck / B ^ 2 * (4 * cubicQ a Δ / y) * (cClose / (S * Real.log w)) =
          (4 * (1 + cDelta) * cClose / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a Δ / y) by ring]
      · have := cClose_pos; positivity
    -- Bound part 1 (old defect from dupOddMass).
    let V : ℝ := min (a + y + Δ) ((G - a - y) / 3)
    have hV_le_B : V ≤ B := (min_le_right _ _).trans (by linarith)
    have hpart1 : ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * dupOddMass w z G S k (a + y) Δ q ≤
        (Dk * (1 + cStep / Real.log w) + 8 * epsOdd) / B ^ 2 * (cubicQ a Δ / y) := by
      by_cases hyV : y < V
      · let R0 : ℝ := Real.sqrt (cubicQ (a + y) Δ / Δ)
        have hQay_div : cubicQ (a + y) Δ / Δ = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
          rw [cubicQ_eq]; field_simp
        have hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
          dsimp [R0]; rw [Real.sq_sqrt (by rw [hQay_div]; positivity), hQay_div]
        have hR0_gt : a + y + Δ / 2 < R0 := by
          have h1 : (a + y + Δ / 2) ^ 2 < R0 ^ 2 := by rw [hR0_sq]; nlinarith [sq_pos_of_pos hΔ_pos]
          nlinarith [Real.sqrt_nonneg (cubicQ (a + y) Δ / Δ)]
        have hR0_pos : 0 < R0 := by linarith
        let W : ℝ := min V R0
        have hyW : y < W := lt_min hyV (by linarith)
        have hW_pow_z : w ^ W ≤ z :=
          (Real.rpow_le_rpow_of_exponent_le hw1.le ((min_le_left _ _).trans hV_le_B)).trans hB_pow_eq_z.le
        let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < V)
        let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < W)
        have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
        have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * dupOddMass w z G S k (a + y) Δ q ≤
            Dk / B ^ 2 * (
              (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
               Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
              (cDelta / Real.log w) * cubicQ (a + y) Δ *
                (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))) +
            epsOdd / B ^ 2 * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) := by
          have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
              (q : ℝ)⁻¹ * dupOddMass w z G S k (a + y) Δ q ≤
              Dk / B ^ 2 * (
                (if y < pExp w q ∧ pExp w q < W then
                  Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
                else 0) +
                (if y < pExp w q ∧ pExp w q < V then
                  (cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
                else 0)) +
              (if y < pExp w q ∧ pExp w q < V then
                epsOdd / B ^ 2 * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0) := by
            intro q hq
            have hqP := (mem_filter.mp hq).1
            have hpq := (mem_filter.mp hq).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
            have hy_lt_q : y < pExp w q := by
              unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
            have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
            have ho := hDupOdd (a + y) (by linarith) q hqP
            refine (mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)).trans ?_
            have hiffV : (pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q) ↔
                (y < pExp w q ∧ pExp w q < V) := by
              dsimp [V]; rw [lt_min_iff]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨hy_lt_q, h1, by linarith⟩
              · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
            by_cases hV : y < pExp w q ∧ pExp w q < V
            · rw [if_pos (hiffV.mpr hV), if_pos hV, if_pos hV]
              have hrearr : (q : ℝ)⁻¹ * (Dk / B ^ 2 * (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                  cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q)) +
                  epsOdd / B ^ 2 * (cubicQ (a + y) Δ / pExp w q)) =
                  Dk / B ^ 2 * ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                    cDelta / Real.log w * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))) +
                  epsOdd / B ^ 2 * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q)) := by
                dsimp [epsOdd]; ring
              rw [hrearr]
              apply add_le_add _ le_rfl
              apply mul_le_mul_of_nonneg_left _ (div_nonneg hDk_nn (sq_nonneg B))
              refine add_le_add ?_ le_rfl
              by_cases hW : y < pExp w q ∧ pExp w q < W
              · rw [if_pos hW]
                have hltR : pExp w q < R0 := hW.2.trans_le (min_le_right _ _)
                have hpos_diff : 0 ≤ cubicQ (a + y) Δ / pExp w q - Δ * pExp w q := by
                  rw [hQay_eq, sub_nonneg, le_div_iff₀ (by linarith only [hq1])]
                  have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hltR]
                  have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_right hpos_diff, hQay_eq]; apply le_of_eq; ring
              · rw [if_neg hW]
                have hgeR : R0 ≤ pExp w q := by
                  by_contra hlt; push Not at hlt; exact hW ⟨hy_lt_q, lt_min hV.2 hlt⟩
                have hle0 : cubicQ (a + y) Δ / pExp w q - Δ * pExp w q ≤ 0 := by
                  rw [hQay_eq, sub_nonpos, div_le_iff₀ (by linarith only [hq1])]
                  have hsq : R0 ^ 2 ≤ (pExp w q) ^ 2 := by nlinarith only [hR0_pos, hgeR]
                  have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_left hle0, mul_zero]
            · rw [if_neg (mt hiffV.mp hV), if_neg hV, if_neg hV]
              have hnW : ¬ (y < pExp w q ∧ pExp w q < W) := fun h => hV ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
              rw [if_neg hnW]; simp
          have hsum1 := Finset.sum_le_sum hq_step
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
          have hSW_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < W) = SW := by
            ext q; simp only [SW, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqW⟩; exact ⟨hqP, hyq, hqW⟩
            · rintro ⟨hqP, hyq, hqW⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqW⟩
          have hSV_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < V) = SV := by
            ext q; simp only [SV, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
            · rintro ⟨hqP, hyq, hqV⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqV⟩
          rw [← Finset.sum_filter, hSW_set, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_filter, hSV_set, ← Finset.mul_sum,
            ← Finset.sum_filter, hSV_set, ← Finset.mul_sum] at hsum1
          exact hsum1
        have hm1 : ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
            (1 / y - 1 / W) + cA / (y ^ 2 * Real.log w) := by
          unfold pExp cA
          exact sum_inv_p_mul_e_le hw hy1.le hyW SW (fun q hq => by
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
        have hm2 : (W - y) - (2 * CM + 1) / Real.log w ≤ ∑ q ∈ SW, pExp w q / (q : ℝ) :=
          sum_e_div_p_ge hw hy1.le hyW hW_pow_z
        have hm3 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
          have h1 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
              (1 / y - 1 / V) + cA / (y ^ 2 * Real.log w) := by
            unfold pExp cA
            exact sum_inv_p_mul_e_le hw hy1.le hyV SV (fun q hq => by
              obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
              exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
          have h2 : cA / (y ^ 2 * Real.log w) ≤ 1 / y := by
            have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
            rw [div_le_div_iff₀ (by positivity) (by linarith only [hy1])]
            have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
            nlinarith only [hlw_cA, hy2, hy1, hlw, hcA_nn]
          have hV_pos : 0 < V := by linarith only [hy1, hyV]
          have h3 : 0 ≤ 1 / V := by positivity
          linarith only [h1, h2, h3, show (1 : ℝ) / y + 1 / y = 2 / y by ring]
        have hΔ_le_Q : Δ ≤ cubicQ a Δ / y := by
          have hq_ge := cubicQ_ge_mul_sq (by linarith only [ha74] : 0 ≤ a) hΔ_pos.le
          have h1 : 1 ≤ a ^ 2 / y := by
            rw [le_div_iff₀ (by linarith only [hy1] : 0 < y)]; nlinarith only [hy_le_a, hy1, ha74]
          calc Δ = Δ * 1 := by ring
            _ ≤ Δ * (a ^ 2 / y) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
            _ = (Δ * a ^ 2) / y := by ring
            _ ≤ cubicQ a Δ / y := div_le_div_of_nonneg_right hq_ge (by linarith only [hy1])
        have hR0y : Δ * (R0 - y) ^ 2 ≤ cubicQ a Δ := by
          have h1 : Δ * (R0 - y) ^ 2 = Δ * R0 ^ 2 - 2 * Δ * y * R0 + Δ * y ^ 2 := by ring
          have h2 : Δ * R0 ^ 2 - 2 * Δ * y * (a + y + Δ / 2) + Δ * y ^ 2 = cubicQ a Δ := by
            rw [hR0_sq, cubicQ_eq]; ring
          have hmul := mul_le_mul_of_nonneg_left hR0_gt.le
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hy1] : 0 ≤ y))
          linarith only [h1, h2, hmul]
        have hmain_id : Δ * R0 ^ 2 * (1 / y - 1 / W) - Δ * (W - y) =
            Δ * (R0 - y) ^ 2 / y - Δ * (R0 - W) ^ 2 / W := by
          have hy0 : y ≠ 0 := by linarith only [hy1]
          have hW0 : W ≠ 0 := by linarith only [hy1, hyW]
          field_simp; ring
        have herr1 : Δ * R0 ^ 2 * (cA / (y ^ 2 * Real.log w)) ≤
            (4 * cA / Real.log w) * (cubicQ a Δ / y) := by
          have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
          rw [← hQay_eq]
          have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
          have h1 : cA / (y ^ 2 * Real.log w) ≤ cA / (y * Real.log w) :=
            div_le_div_of_nonneg_left hcA_nn (by positivity) (mul_le_mul_of_nonneg_right hy2 hlw.le)
          calc cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w))
              ≤ (4 * cubicQ a Δ) * (cA / (y * Real.log w)) :=
                mul_le_mul hQ4 h1 (by positivity) (mul_nonneg (by norm_num) hQa_nn)
            _ = (4 * cA / Real.log w) * (cubicQ a Δ / y) := by ring
        have herr2 : Δ * ((2 * CM + 1) / Real.log w) ≤
            ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
          have hcm_nn : 0 ≤ (2 * CM + 1) / Real.log w := div_nonneg (by linarith only [CM_pos]) hlw.le
          linarith only [mul_le_mul_of_nonneg_left hΔ_le_Q hcm_nn]
        have herr3 : (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
          have hcD_nn : 0 ≤ cDelta / Real.log w := div_nonneg (by unfold cDelta cA; linarith only [CM_pos]) hlw.le
          calc (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
              ≤ (cDelta / Real.log w) * (4 * cubicQ a Δ) * (2 / y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hQ4 hcD_nn) hm3
                  (Finset.sum_nonneg (fun q hq => by
                    have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                  (mul_nonneg hcD_nn (mul_nonneg (by norm_num) hQa_nn))
            _ = (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by ring
        have heps_bd : epsOdd / B ^ 2 * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (8 * epsOdd) / B ^ 2 * (cubicQ a Δ / y) := by
          calc epsOdd / B ^ 2 * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
              ≤ epsOdd / B ^ 2 * (4 * cubicQ a Δ) * (2 / y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hQ4 (by positivity)) hm3
                  (Finset.sum_nonneg (fun q hq => by
                    have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                  (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hQa_nn))
            _ = (8 * epsOdd) / B ^ 2 * (cubicQ a Δ / y) := by ring
        have hW_pos : 0 < W := by linarith only [hy1, hyW]
        have hdef_nn : 0 ≤ Δ * (R0 - W) ^ 2 / W := by positivity
        have hDk_part : (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
            Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
            (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (1 + cStep / Real.log w) * (cubicQ a Δ / y) := by
          have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ Δ * R0 ^ 2)
          have h2 := mul_le_mul_of_nonneg_left hm2 hΔ_pos.le
          have h3 : Δ * (R0 - y) ^ 2 / y ≤ cubicQ a Δ / y :=
            div_le_div_of_nonneg_right hR0y (by linarith only [hy1])
          rw [mul_add] at h1
          have hstep_sum : (4 * cA / Real.log w) * (cubicQ a Δ / y) +
              ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
              (8 * cDelta / Real.log w) * (cubicQ a Δ / y) =
              (cStep / Real.log w) * (cubicQ a Δ / y) := by unfold cStep; ring
          linarith only [h1, h2, h3, hmain_id, herr1, herr2, herr3, hdef_nn, hstep_sum,
            show (1 + cStep / Real.log w) * (cubicQ a Δ / y) =
              cubicQ a Δ / y + (cStep / Real.log w) * (cubicQ a Δ / y) by ring]
        have hmul := mul_le_mul_of_nonneg_left hDk_part (div_nonneg hDk_nn (sq_nonneg B))
        linarith only [hOdd_sum, hmul, heps_bd,
          show Dk / B ^ 2 * ((1 + cStep / Real.log w) * (cubicQ a Δ / y)) +
            (8 * epsOdd) / B ^ 2 * (cubicQ a Δ / y) =
            (Dk * (1 + cStep / Real.log w) + 8 * epsOdd) / B ^ 2 * (cubicQ a Δ / y) by ring]
      · push Not at hyV
        have hsum_zero : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * dupOddMass w z G S k (a + y) Δ q = 0 := by
          apply Finset.sum_eq_zero; intro q hq
          have hqP := (mem_filter.mp hq).1
          have hpq := (mem_filter.mp hq).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
          have hy_lt_q : y < pExp w q := by
            unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
          have hV_le_q : V < pExp w q := hyV.trans_lt hy_lt_q
          have hout : G - 3 * pExp w q ≤ a + y ∨ a + y + Δ ≤ pExp w q := by
            dsimp [V] at hV_le_q
            rcases min_cases (a + y + Δ) ((G - a - y) / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin] at hV_le_q; exact Or.inr hV_le_q.le
            · rw [hmin] at hV_le_q; exact Or.inl (by linarith)
          rw [dupOddMass_zero_of_out hw1 k (a + y) Δ hqP hout, mul_zero]
        rw [hsum_zero]
        have := cStep_pos; positivity
    have hcDup_eq : (Dk * (1 + cStep / Real.log w) + 8 * epsOdd) / B ^ 2 * (cubicQ a Δ / y) +
        (4 * (1 + cDelta) * cClose / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a Δ / y) =
        (Dk * (1 + cStep / Real.log w) + cDup / (S * Real.log w) * Ck) / B ^ 2 * (cubicQ a Δ / y) := by
      unfold cDup; dsimp [epsOdd]; ring
    linarith only [hdecomp, hpart1, hpart2, hcDup_eq]
  · rw [if_neg hact, mul_zero]
    have hout : G - 2 * y ≤ a ∨ a + Δ < 2 * y := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [dupEvenMassGe4_zero_of_out hw1 (k + 1) a Δ hp hout]

lemma dupEvenMassGe4_barrier_le {w z G S : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hS4 : 4 ≤ S) (m : ℕ) (hm : 1 ≤ m) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let Cm := cInit * (1 + cStep / Real.log w) ^ (m - 1)
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      dupEvenMassGe4 w z G S m a Δ p ≤
        (((m - 1 : ℕ) : ℝ) * (cDup / (S * Real.log w)) * Cm) / B ^ 2 *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hstep_ge1 : 1 ≤ 1 + cStep / Real.log w := by
    have := cStep_pos; linarith [div_nonneg this.le hlw.le]
  induction m, hm using Nat.le_induction with
  | base =>
    intro Cm a _ p _
    rw [dupEvenMassGe4_one_eq_zero]
    simp
  | succ k hk ih =>
    let Ck : ℝ := cInit * (1 + cStep / Real.log w) ^ (k - 1)
    let Dk : ℝ := ((k - 1 : ℕ) : ℝ) * (cDup / (S * Real.log w)) * Ck
    have hCk_ge1 : 1 ≤ Ck := by
      dsimp [Ck]
      have h1 : 1 ≤ cInit := by unfold cInit; linarith [CM_pos]
      have h2 : 1 ≤ (1 + cStep / Real.log w) ^ (k - 1) := one_le_pow₀ hstep_ge1
      nlinarith
    have hDk_nn : 0 ≤ Dk := by dsimp [Dk]; have := cDup_pos; positivity
    have hEven := evenMass_barrier_le hw hz hlw_ge hB hG_lo hG_hi k hk
    have hOdd := oddMass_le_of_even_barrier hw hz hlw_ge hB hG_lo hG_hi k hk
    have hDupOdd := dupOddMass_step hw hlw_ge hB hG_lo hS4 hDk_nn hCk_ge1 k hEven ih
    have hDupEv := dupEvenMassGe4_step hw hz hlw_ge hB hG_hi hS4 hDk_nn hCk_ge1 k hOdd hDupOdd
    intro Cm a ha p hp
    have hstep := hDupEv a ha p hp
    refine hstep.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by
      split_ifs
      · have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
        have hhlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
        have hΔ_le : Δ ≤ 1 / 4 := by dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hhlw4
        exact div_nonneg (cubicQ_nonneg (by linarith) hΔ_pos.le)
          (by linarith [(mem_primeSet_spec hw1 hp).2.2.2.1])
      · exact le_rfl)
    apply div_le_div_of_nonneg_right _ (sq_nonneg B)
    have hCsucc : cInit * (1 + cStep / Real.log w) ^ (k + 1 - 1) = Ck * (1 + cStep / Real.log w) := by
      dsimp [Ck]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    dsimp only [Cm]
    rw [hCsucc, Nat.add_sub_cancel]
    have h1 : cDup / (S * Real.log w) * Ck ≤ cDup / (S * Real.log w) * (Ck * (1 + cStep / Real.log w)) := by
      have hc_nn : 0 ≤ cDup / (S * Real.log w) := by have := cDup_pos; positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hCk_ge1, hstep_ge1]) hc_nn
    have h2 : Dk * (1 + cStep / Real.log w) + cDup / (S * Real.log w) * (Ck * (1 + cStep / Real.log w)) =
        (k : ℝ) * (cDup / (S * Real.log w)) * (Ck * (1 + cStep / Real.log w)) := by
      dsimp [Dk]
      have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub hk, Nat.cast_one]; ring
      linear_combination (cDup / (S * Real.log w)) * (Ck * (1 + cStep / Real.log w)) * hk_cast
    linarith

noncomputable def cDupTot : ℝ :=
  4 * (25 * (1 + cDelta) * cDup + 26 * cClose ^ 2 + 9 * cClose) *
    (cInit * Real.exp (22 * cStep))

lemma cDupTot_pos : 0 < cDupTot := by
  unfold cDupTot cDelta cA
  have := cDup_pos; have := cClose_pos; have := cInit_pos; have := CM_pos
  have := Real.exp_pos (22 * cStep); positivity

set_option maxHeartbeats 800000 in
lemma dup_defect_mass_le {w z G k S : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : max 20 (2 * k) ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hk : 3 ≤ k) (hS4 : 4 ≤ S) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let M := ⌈11 * Real.log B⌉₊
    B ^ 2 * ∑ u ∈ (admTree w z G).filter (fun u =>
        gapOf w G u ≤ k ∧ 2 ≤ u.card ∧ u.card ≤ 2 * M ∧ hasCloseHigh w S Δ u), (prodR u)⁻¹ ≤
      cDupTot / S * ((k + 1) ^ 3 / 3) := by
  intro B Δ M
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hB20 : 20 ≤ B := (le_max_left _ _).trans hB
  have hB2k : 2 * k ≤ B := (le_max_right _ _).trans hB
  have hBpos : 0 < B := by linarith
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB20)
    rwa [Real.log_exp] at this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith [Nat.le_ceil (11 * Real.log B)]
    exact_mod_cast this.le
  have hM_le : (M : ℝ) - 1 ≤ 22 * Real.log w := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 11 * Real.log B by linarith)
    linarith
  let CM_val : ℝ := cInit * (1 + cStep / Real.log w) ^ (M - 1)
  let cBar : ℝ := cInit * Real.exp (22 * cStep)
  have hCM_le : CM_val ≤ cBar := by
    dsimp [CM_val, cBar]
    apply mul_le_mul_of_nonneg_left _ cInit_pos.le
    have h1 : (1 + cStep / Real.log w) ^ (M - 1) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * (cStep / Real.log w)) := by
      rw [Real.exp_nat_mul]
      have hcS := cStep_pos.le
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (cStep / Real.log w)]) (M - 1)
    have h2 : ((M - 1 : ℕ) : ℝ) * (cStep / Real.log w) ≤ 22 * cStep := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      have : ((M : ℝ) - 1) * (cStep / Real.log w) ≤ (22 * Real.log w) * (cStep / Real.log w) :=
        mul_le_mul_of_nonneg_right hM_le (div_nonneg cStep_pos.le hlw.le)
      have heq : (22 * Real.log w) * (cStep / Real.log w) = 22 * cStep := by field_simp
      linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hstep_ge1 : 1 ≤ 1 + cStep / Real.log w := by
    have := cStep_pos; linarith [div_nonneg this.le hlw.le]
  have hCM_ge1 : 1 ≤ CM_val := by
    dsimp [CM_val]
    have h1 : 1 ≤ cInit := by unfold cInit; linarith [CM_pos]
    have h2 : 1 ≤ (1 + cStep / Real.log w) ^ (M - 1) := one_le_pow₀ hstep_ge1
    nlinarith
  let DM : ℝ := ((M - 1 : ℕ) : ℝ) * (cDup / (S * Real.log w)) * CM_val
  have hDM_nn : 0 ≤ DM := by dsimp [DM]; have := cDup_pos; positivity
  have hDM_le : DM ≤ 22 * cDup / S * cBar := by
    dsimp [DM]
    have h1 : ((M - 1 : ℕ) : ℝ) * (cDup / (S * Real.log w)) ≤ 22 * cDup / S := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      calc ((M : ℝ) - 1) * (cDup / (S * Real.log w))
          ≤ (22 * Real.log w) * (cDup / (S * Real.log w)) :=
            mul_le_mul_of_nonneg_right hM_le (by have := cDup_pos; positivity)
        _ = 22 * cDup / S := by field_simp
    exact mul_le_mul h1 hCM_le (by linarith) (by have := cDup_pos; positivity)
  -- No cardinality-2 history with hasCloseHigh has gapOf ≤ k.
  have hno_card2 : ∀ u ∈ admTree w z G, gapOf w G u ≤ k → hasCloseHigh w S Δ u → u.card ≠ 2 := by
    intro u hu hgk hclose hc2
    obtain ⟨r₁, hr₁, r₂, hr₂, hr12, _, hcl⟩ := hclose
    have hu_eq : u = {r₁, r₂} := by
      have hsub : ({r₁, r₂} : Finset ℕ) ⊆ u := by
        intro t ht; simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair (by omega : r₁ ≠ r₂), hc2])).symm
    have hfilt : u.filter (r₁ ≤ ·) = u := by
      ext t; rw [hu_eq]; simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> omega
    have hadm := (mem_filter.mp hu).2 r₁ hr₁
    dsimp only at hadm
    rw [hfilt] at hadm
    have h2r1 : 2 * pExp w r₁ ≤ gapOf w G u := (le_max_left _ _).trans (hadm (by rw [hc2]; exact even_two))
    have hgap_eq : gapOf w G u = G - pExp w r₁ - pExp w r₂ := by
      unfold gapOf; rw [hu_eq, Finset.sum_pair (by omega : r₁ ≠ r₂)]; ring
    linarith
  have hEven := evenMass_barrier_le hw hz0 hlw_ge hB20 hG_lo hG_hi M hM1
  have hDupEv := dupEvenMassGe4_barrier_le hw hz0 hlw_ge hB20 hG_lo hG_hi hS4 M hM1
  have hDupOdd := dupOddMass_step hw hlw_ge hB20 hG_lo hS4 hDM_nn hCM_ge1 M hEven hDupEv
  have hsum_pe_le2 : ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
    have h1 := sum_inv_p_mul_e_le hw (le_refl (1 : ℝ)) (by linarith : (1 : ℝ) < B) (primeSet w z)
      (fun p hp => by
        have hs := mem_primeSet_spec hw1 hp
        exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩)
    unfold pExp
    have h2 : (8 * CM + 4) / (1 ^ 2 * Real.log w) ≤ 1 := by
      rw [one_pow, one_mul, div_le_one hlw]; unfold cA at hlw_cA; linarith
    have h3 : 0 ≤ 1 / B := by positivity
    linarith
  -- Slab bound for dup histories with 3 ≤ card ≤ 2*M.
  have hslab : ∀ a : ℝ, 2 - Δ ≤ a →
      ∑ d ∈ (admTree w z G).filter (fun d =>
        3 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d),
        (prodR d)⁻¹ ≤
      (cDupTot / S) / B ^ 2 * cubicQ a Δ := by
    intro a ha
    let S_all := (admTree w z G).filter (fun d =>
      3 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d)
    let S_ev := S_all.filter (fun d => Even d.card)
    let S_od := S_all.filter (fun d => ¬ Even d.card)
    have hsplit : ∑ d ∈ S_all, (prodR d)⁻¹ = (∑ d ∈ S_ev, (prodR d)⁻¹) + ∑ d ∈ S_od, (prodR d)⁻¹ :=
      (Finset.sum_filter_add_sum_filter_not S_all (fun d => Even d.card) (fun d => (prodR d)⁻¹)).symm
    change ∑ d ∈ S_all, (prodR d)⁻¹ ≤ _
    rw [hsplit]
    have hev_le : ∑ d ∈ S_ev, (prodR d)⁻¹ ≤
        ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupEvenMassGe4 w z G S M a Δ p := by
      have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupEvenMassGe4 w z G S M a Δ p =
          ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
            Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * M ∧
            (∃ hne : d.Nonempty, d.min' hne = p) ∧
            a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d), (prodR d)⁻¹ := by
        apply Finset.sum_congr rfl; intro p hp
        unfold dupEvenMassGe4
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hrhs]
      have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
          Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * M ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d)) := by
        intro p₁ _ p₂ _ hne_p; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
        obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
        obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
        exact hne_p (hm₁.symm.trans hm₂)
      rw [← Finset.sum_biUnion hpw]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
      intro d hd
      obtain ⟨hdSall, hev⟩ := mem_filter.mp hd
      obtain ⟨hdT, h3, hhi, hga, hgb, hcl⟩ := mem_filter.mp hdSall
      have h4 : 4 ≤ d.card := by rw [Nat.even_iff] at hev; omega
      have hne : d.Nonempty := Finset.card_pos.mp (by omega)
      have hsub' : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      exact mem_biUnion.mpr ⟨d.min' hne, hsub' (Finset.min'_mem d hne),
        mem_filter.mpr ⟨hdT, hev, h4, hhi, ⟨hne, rfl⟩, hga, hgb, hcl⟩⟩
    have hod_le : ∑ d ∈ S_od, (prodR d)⁻¹ ≤
        ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupOddMass w z G S M a Δ p := by
      have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupOddMass w z G S M a Δ p =
          ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
            ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
            (∃ hne : d.Nonempty, d.min' hne = p) ∧
            a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d), (prodR d)⁻¹ := by
        apply Finset.sum_congr rfl; intro p hp
        unfold dupOddMass
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hrhs]
      have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
          ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ hasCloseHigh w S Δ d)) := by
        intro p₁ _ p₂ _ hne_p; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
        obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
        obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
        exact hne_p (hm₁.symm.trans hm₂)
      rw [← Finset.sum_biUnion hpw]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
      intro d hd
      obtain ⟨hdSall, hodd⟩ := mem_filter.mp hd
      obtain ⟨hdT, h3, hhi, hga, hgb, hcl⟩ := mem_filter.mp hdSall
      have hne : d.Nonempty := Finset.card_pos.mp (by omega)
      have hsub' : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      exact mem_biUnion.mpr ⟨d.min' hne, hsub' (Finset.min'_mem d hne),
        mem_filter.mpr ⟨hdT, hodd, h3, by omega, ⟨hne, rfl⟩, hga, hgb, hcl⟩⟩
    have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hev_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupEvenMassGe4 w z G S M a Δ p ≤
        2 * DM / B ^ 2 * cubicQ a Δ := by
      calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupEvenMassGe4 w z G S M a Δ p
          ≤ ∑ p ∈ primeSet w z, DM / B ^ 2 * cubicQ a Δ * ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
            apply Finset.sum_le_sum; intro p hp
            refine (mul_le_mul_of_nonneg_left (hDupEv a ha p hp) (by positivity)).trans ?_
            split_ifs
            · apply le_of_eq; dsimp [DM, CM_val]; ring
            · rw [mul_zero, mul_zero]
              have := (mem_primeSet_spec hw1 hp).2.2.2.1; positivity
        _ = DM / B ^ 2 * cubicQ a Δ * ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
            rw [← Finset.mul_sum]
        _ ≤ DM / B ^ 2 * cubicQ a Δ * 2 := mul_le_mul_of_nonneg_left hsum_pe_le2 (by positivity)
        _ = 2 * DM / B ^ 2 * cubicQ a Δ := by ring
    let epsOdd : ℝ := (26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * CM_val
    have hepsOdd_le : epsOdd ≤ (26 * cClose ^ 2 + 9 * cClose) / S * cBar := by
      dsimp [epsOdd]
      have h1 : (26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) ≤ (26 * cClose ^ 2 + 9 * cClose) / S := by
        apply div_le_div_of_nonneg_left (by have := cClose_pos; positivity) (by linarith)
        nlinarith
      exact mul_le_mul h1 hCM_le (by linarith) (by have := cClose_pos; positivity)
    have hod_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupOddMass w z G S M a Δ p ≤
        2 * ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ := by
      have hcD_nn : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
      have h_each : ∀ p ∈ primeSet w z,
          dupOddMass w z G S M a Δ p ≤ ((1 + cDelta) * DM + epsOdd) / B ^ 2 * (cubicQ a Δ / pExp w p) := by
        intro p hp
        have h1 := hDupOdd a ha p hp
        refine h1.trans ?_
        split_ifs
        · have hp1 : 1 < pExp w p := (mem_primeSet_spec hw1 hp).2.2.2.1
          have hmax : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) ≤ cubicQ a Δ / pExp w p := by
            apply max_le (div_nonneg hQ_nn (by linarith))
            have : 0 ≤ Δ * pExp w p := by positivity
            linarith
          have hcD_div : cDelta / Real.log w ≤ cDelta := div_le_self hcD_nn (by linarith)
          have h2 : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) +
              (cDelta / Real.log w) * (cubicQ a Δ / pExp w p) ≤
              (1 + cDelta) * (cubicQ a Δ / pExp w p) := by
            have h3 : (cDelta / Real.log w) * (cubicQ a Δ / pExp w p) ≤
                cDelta * (cubicQ a Δ / pExp w p) :=
              mul_le_mul_of_nonneg_right hcD_div (div_nonneg hQ_nn (by linarith))
            linarith
          have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg hDM_nn (sq_nonneg B))
          dsimp [epsOdd]
          linarith [h4, show DM / B ^ 2 * ((1 + cDelta) * (cubicQ a Δ / pExp w p)) +
            ((26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * CM_val) / B ^ 2 * (cubicQ a Δ / pExp w p) =
            ((1 + cDelta) * DM + ((26 * cClose ^ 2 + 9 * cClose) / (S * Real.log w) * CM_val)) / B ^ 2 *
              (cubicQ a Δ / pExp w p) by ring]
        · have hp1 : 1 < pExp w p := (mem_primeSet_spec hw1 hp).2.2.2.1
          dsimp [epsOdd]; have := cClose_pos; positivity
      calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * dupOddMass w z G S M a Δ p
          ≤ ∑ p ∈ primeSet w z, ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ *
              ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
            apply Finset.sum_le_sum; intro p hp
            exact (mul_le_mul_of_nonneg_left (h_each p hp) (by positivity)).trans_eq (by ring)
        _ = ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ *
              ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by rw [← Finset.mul_sum]
        _ ≤ ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ * 2 :=
            mul_le_mul_of_nonneg_left hsum_pe_le2 (by dsimp [epsOdd]; have := cClose_pos; positivity)
        _ = 2 * ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ := by ring
    have hcoeff : 2 * DM + 2 * ((1 + cDelta) * DM + epsOdd) ≤ cDupTot / S := by
      have hcD_nn : 0 ≤ cDelta := by unfold cDelta cA; linarith only [CM_pos]
      have h1 : 2 * DM + 2 * ((1 + cDelta) * DM + epsOdd) ≤
          4 * (1 + cDelta) * (22 * cDup / S * cBar) + 2 * ((26 * cClose ^ 2 + 9 * cClose) / S * cBar) := by
        have h2 : 2 * DM ≤ 2 * (1 + cDelta) * DM := by nlinarith only [hcD_nn, hDM_nn]
        nlinarith only [h2, hDM_le, hepsOdd_le, hcD_nn]
      have h2 : 4 * (1 + cDelta) * (22 * cDup / S * cBar) + 2 * ((26 * cClose ^ 2 + 9 * cClose) / S * cBar) ≤
          cDupTot / S := by
        unfold cDupTot; dsimp [cBar]
        have h3 : (4 * (1 + cDelta) * (22 * cDup) + 2 * (26 * cClose ^ 2 + 9 * cClose)) ≤
            4 * (25 * (1 + cDelta) * cDup + 26 * cClose ^ 2 + 9 * cClose) := by
          have hc1 := cDup_pos; have hc2 := cClose_pos; have hc3 := sq_nonneg cClose
          nlinarith only [hcD_nn, hc1, hc2, hc3]
        have h4 : 0 ≤ cInit * Real.exp (22 * cStep) / S := by have := cInit_pos; positivity
        have h5 := mul_le_mul_of_nonneg_right h3 h4
        linarith only [h5, show (4 * (1 + cDelta) * (22 * cDup) + 2 * (26 * cClose ^ 2 + 9 * cClose)) *
          (cInit * Real.exp (22 * cStep) / S) =
          4 * (1 + cDelta) * (22 * cDup / S * (cInit * Real.exp (22 * cStep))) +
            2 * ((26 * cClose ^ 2 + 9 * cClose) / S * (cInit * Real.exp (22 * cStep))) by ring,
          show 4 * (25 * (1 + cDelta) * cDup + 26 * cClose ^ 2 + 9 * cClose) *
            (cInit * Real.exp (22 * cStep) / S) =
            4 * (25 * (1 + cDelta) * cDup + 26 * cClose ^ 2 + 9 * cClose) *
              (cInit * Real.exp (22 * cStep)) / S by ring]
      linarith only [h1, h2]
    have hcomb : 2 * DM / B ^ 2 * cubicQ a Δ + 2 * ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ ≤
        (cDupTot / S) / B ^ 2 * cubicQ a Δ := by
      have h1 := mul_le_mul_of_nonneg_right hcoeff (div_nonneg hQ_nn (sq_nonneg B))
      linarith only [h1, show (2 * DM + 2 * ((1 + cDelta) * DM + epsOdd)) * (cubicQ a Δ / B ^ 2) =
        2 * DM / B ^ 2 * cubicQ a Δ + 2 * ((1 + cDelta) * DM + epsOdd) / B ^ 2 * cubicQ a Δ by ring,
        show cDupTot / S * (cubicQ a Δ / B ^ 2) = (cDupTot / S) / B ^ 2 * cubicQ a Δ by ring]
    linarith only [hev_le, hod_le, hev_final, hod_final, hcomb]
  -- Sum slabs from a₀ = 2 - Δ to k.
  let a₀ : ℝ := 2 - Δ
  let N : ℕ := ⌈(k - a₀) / Δ⌉₊
  have hN_le : a₀ + (N : ℝ) * Δ ≤ k + 1 := by
    have hka₀ : 0 ≤ k - a₀ := by dsimp [a₀]; linarith
    have h1 : (N : ℝ) < (k - a₀) / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hka₀ hΔ_pos.le)
    have h2 : (N : ℝ) * Δ < ((k - a₀) / Δ + 1) * Δ := mul_lt_mul_of_pos_right h1 hΔ_pos
    have h3 : ((k - a₀) / Δ + 1) * Δ = k - a₀ + Δ := by field_simp
    linarith
  let slab : ℕ → Finset (Finset ℕ) := fun i =>
    (admTree w z G).filter (fun d =>
      3 ≤ d.card ∧ d.card ≤ 2 * M ∧
      a₀ + (i : ℝ) * Δ < gapOf w G d ∧ gapOf w G d ≤ a₀ + (i : ℝ) * Δ + Δ ∧ hasCloseHigh w S Δ d)
  let Target := (admTree w z G).filter (fun u =>
    gapOf w G u ≤ k ∧ 2 ≤ u.card ∧ u.card ≤ 2 * M ∧ hasCloseHigh w S Δ u)
  have hsub : Target ⊆ (Finset.range N).biUnion slab := by
    intro d hd
    obtain ⟨hdT, hgk, h2, hhi, hcl⟩ := mem_filter.mp hd
    have hne2 : d.card ≠ 2 := hno_card2 d hdT hgk hcl
    have h3 : 3 ≤ d.card := by omega
    have hg2 : 2 ≤ gapOf w G d := admTree_gap_ge_two hw1 hB20 hG_lo hdT
    have hdiff_pos : 0 < (gapOf w G d - a₀) / Δ := div_pos (by dsimp [a₀]; linarith) hΔ_pos
    let idx := ⌈(gapOf w G d - a₀) / Δ⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈(gapOf w G d - a₀) / Δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hidx_lt : idx < N := by
      have hle : ⌈(gapOf w G d - a₀) / Δ⌉₊ ≤ N :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hΔ_pos.le)
      omega
    have hidx_cast : (idx : ℝ) = (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1 := by
      dsimp [idx]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hlo : a₀ + (idx : ℝ) * Δ < gapOf w G d := by
      rw [hidx_cast]
      have h1 : ((⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1) * Δ < (gapOf w G d - a₀) / Δ * Δ :=
        mul_lt_mul_of_pos_right (by linarith [Nat.ceil_lt_add_one hdiff_pos.le]) hΔ_pos
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1; linarith
    have hhi' : gapOf w G d ≤ a₀ + (idx : ℝ) * Δ + Δ := by
      rw [hidx_cast]
      have h1 : (gapOf w G d - a₀) / Δ * Δ ≤ (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hΔ_pos.le
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1; linarith
    exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, mem_filter.mpr ⟨hdT, h3, hhi, hlo, hhi', hcl⟩⟩
  have hsum_le : ∑ u ∈ Target, (prodR u)⁻¹ ≤ (cDupTot / S) / B ^ 2 * ((k + 1) ^ 3 / 3) := by
    calc ∑ u ∈ Target, (prodR u)⁻¹
        ≤ ∑ u ∈ (Finset.range N).biUnion slab, (prodR u)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, ∑ u ∈ slab i, (prodR u)⁻¹ :=
          sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, (cDupTot / S) / B ^ 2 * cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          apply Finset.sum_le_sum; intro i _
          have ha_i : 2 - Δ ≤ a₀ + (i : ℝ) * Δ := by
            dsimp [a₀]
            have hnn : 0 ≤ (i : ℝ) * Δ := by positivity
            linarith
          exact hslab (a₀ + (i : ℝ) * Δ) ha_i
      _ = (cDupTot / S) / B ^ 2 * ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          rw [← Finset.mul_sum]
      _ = (cDupTot / S) / B ^ 2 * (((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3) := by
          rw [sum_cubicQ_range]
      _ ≤ (cDupTot / S) / B ^ 2 * ((k + 1) ^ 3 / 3) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (div_nonneg cDupTot_pos.le (by linarith)) (sq_nonneg B))
          have ha₀_nn : 0 ≤ a₀ := by dsimp [a₀]; linarith
          have hpow : (a₀ + (N : ℝ) * Δ) ^ 3 ≤ (k + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hN_le 3
          have ha₀3 : 0 ≤ a₀ ^ 3 := by positivity
          linarith only [hpow, ha₀3]
  have hB2 := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg B)
  have heq : B ^ 2 * ((cDupTot / S) / B ^ 2 * ((k + 1) ^ 3 / 3)) = cDupTot / S * ((k + 1) ^ 3 / 3) := by
    have hBne : B ≠ 0 := by linarith
    field_simp
  exact hB2.trans_eq heq

end RegWin.Dup

namespace RegWin.NoWin
open Finset Real RegWin.Mertens RegWin.TreeMass
open scoped Classical

def avoidWin (w G b₀ b₁ : ℝ) (d : Finset ℕ) : Prop :=
  ∀ r ∈ d, Even (d.filter (r ≤ ·)).card →
    b₀ ≤ pExp w r → pExp w r ≤ b₁ →
    ¬ (207 / 100 * pExp w r ≤ gapOf w G (d.filter (r ≤ ·)) ∧
       gapOf w G (d.filter (r ≤ ·)) ≤ 215 / 100 * pExp w r)

lemma avoidWin_erase_min {w G b₀ b₁ : ℝ} {d : Finset ℕ} (hne : d.Nonempty)
    (h : avoidWin w G b₀ b₁ d) :
    avoidWin w G b₀ b₁ (d.erase (d.min' hne)) := by
  intro r hr hev hlo hhi
  have hrd : r ∈ d := Finset.mem_of_mem_erase hr
  have hr_ne : r ≠ d.min' hne := Finset.ne_of_mem_erase hr
  have hmin_lt : d.min' hne < r := lt_of_le_of_ne (Finset.min'_le d r hrd) hr_ne.symm
  have hfilt : (d.erase (d.min' hne)).filter (r ≤ ·) = d.filter (r ≤ ·) := by
    ext q; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, hqd⟩, hrq⟩; exact ⟨hqd, hrq⟩
    · rintro ⟨hqd, hrq⟩; exact ⟨⟨by omega, hqd⟩, hrq⟩
  rw [hfilt] at hev ⊢
  exact h r hrd hev hlo hhi

noncomputable def nwEvenMass (w z G b₀ b₁ : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * m ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d), (prodR d)⁻¹

noncomputable def nwOddMass (w z G b₀ b₁ : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * ∑ d ∈ (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d), (prodR d)⁻¹

lemma nwEvenMass_nonneg (w z G b₀ b₁ : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    0 ≤ nwEvenMass w z G b₀ b₁ m a Δ p := by
  unfold nwEvenMass prodR
  exact mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ => by positivity)

lemma nwOddMass_nonneg (w z G b₀ b₁ : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    0 ≤ nwOddMass w z G b₀ b₁ m a Δ p := by
  unfold nwOddMass prodR
  exact mul_nonneg (Nat.cast_nonneg p) (Finset.sum_nonneg fun _ _ => by positivity)

lemma nwEvenMass_le_evenMass (w z G b₀ b₁ : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    nwEvenMass w z G b₀ b₁ m a Δ p ≤ evenMass w z G m a Δ p := by
  unfold nwEvenMass evenMass
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
  intro d hd
  obtain ⟨hdT, hev, h2, hhi, hmin, hga, hgb, _⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hdT, hev, h2, hhi, hmin, hga, hgb⟩

lemma nwOddMass_le_oddMass (w z G b₀ b₁ : ℝ) (m : ℕ) (a Δ : ℝ) (p : ℕ) :
    nwOddMass w z G b₀ b₁ m a Δ p ≤ oddMass w z G m a Δ p := by
  unfold nwOddMass oddMass
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
  intro d hd
  obtain ⟨hdT, hodd, h3, hhi, hmin, hga, hgb, _⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hdT, hodd, h3, hhi, hmin, hga, hgb⟩

lemma nwEvenMass_zero_of_out {w z G b₀ b₁ : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p) :
    nwEvenMass w z G b₀ b₁ m a Δ p = 0 := by
  have h1 := nwEvenMass_le_evenMass w z G b₀ b₁ m a Δ p
  rw [evenMass_zero_of_out hw m a Δ hp h] at h1
  exact le_antisymm h1 (nwEvenMass_nonneg w z G b₀ b₁ m a Δ p)

lemma nwOddMass_zero_of_out {w z G b₀ b₁ : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) (h : G - 3 * pExp w p ≤ a ∨ a + Δ ≤ pExp w p) :
    nwOddMass w z G b₀ b₁ m a Δ p = 0 := by
  have h1 := nwOddMass_le_oddMass w z G b₀ b₁ m a Δ p
  rw [oddMass_zero_of_out hw m a Δ hp h] at h1
  exact le_antisymm h1 (nwOddMass_nonneg w z G b₀ b₁ m a Δ p)

lemma nwEvenMass_zero_of_win {w z G b₀ b₁ : ℝ} (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hlo : b₀ ≤ pExp w p) (hhi : pExp w p ≤ b₁)
    (hga : 207 / 100 * pExp w p ≤ a) (hgb : a + Δ ≤ 215 / 100 * pExp w p) :
    nwEvenMass w z G b₀ b₁ m a Δ p = 0 := by
  unfold nwEvenMass
  have hEmpty : (admTree w z G).filter (fun d =>
      Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * m ∧
      (∃ hne : d.Nonempty, d.min' hne = p) ∧
      a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d _ hcond
    obtain ⟨hev, _, _, ⟨hne, hmin⟩, h1, h2, hav⟩ := hcond
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hfilt : d.filter (p ≤ ·) = d := by
      ext q; simp only [mem_filter, and_iff_left_iff_imp]; intro hq
      exact hmin ▸ Finset.min'_le d q hq
    have hbad := hav p hpd (by rw [hfilt]; exact hev) hlo hhi
    rw [hfilt] at hbad
    exact hbad ⟨by linarith, by linarith⟩
  rw [hEmpty, Finset.sum_empty, mul_zero]

lemma nwOddMass_le_sum_nwEvenMass {w z G b₀ b₁ : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    nwOddMass w z G b₀ b₁ m a Δ p ≤
      ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ m (a + pExp w p) Δ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_odd := (admTree w z G).filter (fun d =>
    ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * m + 1 ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d)
  let S_even : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    Even d'.card ∧ 2 ≤ d'.card ∧ d'.card ≤ 2 * m ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ ∧ avoidWin w G b₀ b₁ d')
  unfold nwOddMass nwEvenMass
  have hpw : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_even := by
    intro q₁ _ q₂ _ hne_q; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
    exact hne_q (hm₁.symm.trans hm₂)
  have hrhs : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * ((q : ℝ) * ∑ d' ∈ S_even q, (prodR d')⁻¹) =
      ∑ d' ∈ ((primeSet w z).filter (p < ·)).biUnion S_even, (prodR d')⁻¹ := by
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl; intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrhs, Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_odd, d.erase p ∈ ((primeSet w z).filter (p < ·)).biUnion S_even ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, hodd, hcard3, hcardhi, ⟨hne, hmin⟩, hga, hgb, hav⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'av : avoidWin w G b₀ b₁ (d.erase p) := by rw [← hmin]; exact avoidWin_erase_min hne hav
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hqd'))
    refine ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
      mem_filter.mpr ⟨hd'T, ?_, by omega, by omega, ⟨hd'ne, rfl⟩, ?_, ?_, hd'av⟩⟩, ?_⟩
    · rw [Nat.even_iff] at hodd ⊢; omega
    · rw [gapOf_erase hpd] at hga; linarith
    · rw [gapOf_erase hpd] at hgb; linarith
    · unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsum_eq' : ∑ d ∈ S_odd, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_odd, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_odd, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_odd.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm; refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hmin₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hmin₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hmin₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hmin₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_odd.image (fun d => d.erase p) ⊆ ((primeSet w z).filter (p < ·)).biUnion S_even := by
    intro d' hd'; obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'; exact (hinj_map d hd).1
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹)
    himg_sub (fun _ _ _ => by unfold prodR; positivity)

set_option maxHeartbeats 600000 in
lemma nwEvenMass_succ_le {w z G b₀ b₁ : ℝ} (hw : 1 < w) (m : ℕ) (a Δ : ℝ) {p : ℕ}
    (hp : p ∈ primeSet w z) :
    nwEvenMass w z G b₀ b₁ (m + 1) a Δ p ≤
      evenMassTwo w z G a Δ p +
      ∑ q ∈ (primeSet w z).filter (p < ·),
        (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ m (a + pExp w p) Δ q := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw hp).1.pos
  let S_all := (admTree w z G).filter (fun d =>
    Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d)
  let S_two := (admTree w z G).filter (fun d =>
    d.card = 2 ∧ (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
  let S_ge4 := (admTree w z G).filter (fun d =>
    Even d.card ∧ 4 ≤ d.card ∧ d.card ≤ 2 * (m + 1) ∧
    (∃ hne : d.Nonempty, d.min' hne = p) ∧
    a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d)
  have hsub_all : S_all ⊆ S_two ∪ S_ge4 := by
    intro d hd
    obtain ⟨hdT, hev, h2, hhi, hmin, hga, hgb, hav⟩ := mem_filter.mp hd
    rcases eq_or_lt_of_le h2 with hc2 | hcgt
    · exact mem_union_left _ (mem_filter.mpr ⟨hdT, hc2.symm, hmin, hga, hgb⟩)
    · have h4 : 4 ≤ d.card := by rw [Nat.even_iff] at hev; omega
      exact mem_union_right _ (mem_filter.mpr ⟨hdT, hev, h4, hhi, hmin, hga, hgb, hav⟩)
  unfold nwEvenMass evenMassTwo nwOddMass
  change (p : ℝ) * ∑ d ∈ S_all, (prodR d)⁻¹ ≤ (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ + _
  have hsplit : (p : ℝ) * ∑ d ∈ S_all, (prodR d)⁻¹ ≤
      (p : ℝ) * ∑ d ∈ S_two, (prodR d)⁻¹ + (p : ℝ) * ∑ d ∈ S_ge4, (prodR d)⁻¹ := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hp_pos.le
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => by unfold prodR; positivity)).trans
      (sum_union_le_of_nonneg (fun _ => by unfold prodR; positivity))
  refine hsplit.trans (add_le_add le_rfl ?_)
  let S_odd : ℕ → Finset (Finset ℕ) := fun q => (admTree w z G).filter (fun d' =>
    ¬ Even d'.card ∧ 3 ≤ d'.card ∧ d'.card ≤ 2 * m + 1 ∧
    (∃ hne : d'.Nonempty, d'.min' hne = q) ∧
    a + pExp w p < gapOf w G d' ∧ gapOf w G d' ≤ a + pExp w p + Δ ∧ avoidWin w G b₀ b₁ d')
  have hpw : (((primeSet w z).filter (p < ·) : Finset ℕ) : Set ℕ).PairwiseDisjoint S_odd := by
    intro q₁ _ q₂ _ hne_q; rw [Function.onFun, Finset.disjoint_left]; intro d' h1 h2
    obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
    obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
    exact hne_q (hm₁.symm.trans hm₂)
  have hrhs : ∑ q ∈ (primeSet w z).filter (p < ·),
      (q : ℝ)⁻¹ * ((q : ℝ) * ∑ d' ∈ S_odd q, (prodR d')⁻¹) =
      ∑ d' ∈ ((primeSet w z).filter (p < ·)).biUnion S_odd, (prodR d')⁻¹ := by
    rw [Finset.sum_biUnion hpw]
    apply Finset.sum_congr rfl; intro q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw (mem_filter.mp hq).1).1.pos
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [hrhs, Finset.mul_sum]
  have hinj_map : ∀ d ∈ S_ge4, d.erase p ∈ ((primeSet w z).filter (p < ·)).biUnion S_odd ∧
      (p : ℝ) * (prodR d)⁻¹ = (prodR (d.erase p))⁻¹ := by
    intro d hd
    obtain ⟨hdT, heven, hcard4, hcardhi, ⟨hne, hmin⟩, hga, hgb, hav⟩ := mem_filter.mp hd
    have hsub : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
    have hpd : p ∈ d := hmin ▸ Finset.min'_mem d hne
    have hd'T : d.erase p ∈ admTree w z G := by rw [← hmin]; exact admTree_erase_min hdT hne
    have hd'av : avoidWin w G b₀ b₁ (d.erase p) := by rw [← hmin]; exact avoidWin_erase_min hne hav
    have hd'card : (d.erase p).card + 1 = d.card := Finset.card_erase_add_one hpd
    have hd'ne : (d.erase p).Nonempty := Finset.card_pos.mp (by omega)
    let q := (d.erase p).min' hd'ne
    have hqd' : q ∈ d.erase p := Finset.min'_mem (d.erase p) hd'ne
    have hqd : q ∈ d := Finset.mem_of_mem_erase hqd'
    have hpq : p < q := lt_of_le_of_ne (hmin ▸ Finset.min'_le d q hqd) (Ne.symm (Finset.ne_of_mem_erase hqd'))
    refine ⟨mem_biUnion.mpr ⟨q, mem_filter.mpr ⟨hsub hqd, hpq⟩,
      mem_filter.mpr ⟨hd'T, ?_, by omega, by omega, ⟨hd'ne, rfl⟩, ?_, ?_, hd'av⟩⟩, ?_⟩
    · rw [Nat.even_iff] at heven ⊢; omega
    · rw [gapOf_erase hpd] at hga; linarith
    · rw [gapOf_erase hpd] at hgb; linarith
    · unfold prodR
      rw [← Finset.mul_prod_erase d (fun x => (x : ℝ)) hpd, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ hp_pos.ne', one_mul]
  have hsum_eq' : ∑ d ∈ S_ge4, (p : ℝ) * (prodR d)⁻¹ = ∑ d ∈ S_ge4, (prodR (d.erase p))⁻¹ :=
    Finset.sum_congr rfl (fun d hd => (hinj_map d hd).2)
  rw [hsum_eq']
  have hsum_img : ∑ d ∈ S_ge4, (prodR (d.erase p))⁻¹ =
      ∑ d' ∈ S_ge4.image (fun d => d.erase p), (prodR d')⁻¹ := by
    symm; refine Finset.sum_image ?_
    intro d₁ h₁ d₂ h₂ heq
    obtain ⟨hne₁, hmin₁⟩ := (mem_filter.mp h₁).2.2.2.2.1
    obtain ⟨hne₂, hmin₂⟩ := (mem_filter.mp h₂).2.2.2.2.1
    have hp₁ : p ∈ d₁ := hmin₁ ▸ Finset.min'_mem d₁ hne₁
    have hp₂ : p ∈ d₂ := hmin₂ ▸ Finset.min'_mem d₂ hne₂
    dsimp only at heq
    rw [← Finset.insert_erase hp₁, ← Finset.insert_erase hp₂, heq]
  have himg_sub : S_ge4.image (fun d => d.erase p) ⊆ ((primeSet w z).filter (p < ·)).biUnion S_odd := by
    intro d' hd'; obtain ⟨d, hd, rfl⟩ := mem_image.mp hd'; exact (hinj_map d hd).1
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun d' => (prodR d')⁻¹)
    himg_sub (fun _ _ _ => by unfold prodR; positivity)

noncomputable def killWt (b₀ b₁ a : ℝ) : ℝ :=
  let b0p := 6 * b₀ + 1
  let b1p := (13 : ℝ) / 20 * b₁
  min 1 (max ((b0p / b1p) ^ ((1 : ℝ) / 200)) ((a / b1p) ^ ((1 : ℝ) / 200)))

lemma rpow_bernoulli_le {u ε : ℝ} (hu : 0 ≤ u) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (1 + u) ^ ε ≤ 1 + ε * u := by
  have h := Real.geom_mean_le_arith_mean2_weighted hε0 (by linarith : 0 ≤ 1 - ε)
    (by linarith : 0 ≤ 1 + u) zero_le_one (by ring : ε + (1 - ε) = 1)
  rw [Real.one_rpow, mul_one] at h
  linarith

lemma killWt_pos {b₀ b₁ : ℝ} (hb0 : 2 ≤ b₀) (hb1 : 10 * b₀ ≤ b₁) (a : ℝ) :
    0 < killWt b₀ b₁ a := by
  unfold killWt
  have hb0p : 0 < 6 * b₀ + 1 := by linarith
  have hb1p : 0 < (13 : ℝ) / 20 * b₁ := by linarith
  exact lt_min zero_lt_one (lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hb0p hb1p) _) (le_max_left _ _))

lemma killWt_le_one (b₀ b₁ a : ℝ) : killWt b₀ b₁ a ≤ 1 := min_le_left _ _

lemma killWt_mono {b₀ b₁ a₁ a₂ : ℝ} (hb1 : 0 < b₁) (ha1 : 0 ≤ a₁) (h12 : a₁ ≤ a₂) :
    killWt b₀ b₁ a₁ ≤ killWt b₀ b₁ a₂ := by
  unfold killWt
  have hb1p : 0 < (13 : ℝ) / 20 * b₁ := by linarith
  refine min_le_min le_rfl (max_le_max le_rfl ?_)
  exact Real.rpow_le_rpow (div_nonneg ha1 hb1p.le) (div_le_div_of_nonneg_right h12 hb1p.le) (by norm_num)

lemma killWt_eq_one_of_ge {b₀ b₁ a : ℝ} (hb1 : 0 < b₁) (ha : (13 : ℝ) / 20 * b₁ ≤ a) :
    killWt b₀ b₁ a = 1 := by
  unfold killWt
  have hb1p : 0 < (13 : ℝ) / 20 * b₁ := by linarith
  apply min_eq_left
  refine le_trans ?_ (le_max_right _ _)
  have h1 : 1 ≤ a / ((13 : ℝ) / 20 * b₁) := (one_le_div hb1p).mpr ha
  exact Real.one_le_rpow h1 (by norm_num)

lemma killWt_eq_floor_of_le {b₀ b₁ a : ℝ} (hb0 : 2 ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (ha0 : 0 ≤ a) (ha : a ≤ 6 * b₀ + 1) :
    killWt b₀ b₁ a = ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) := by
  unfold killWt; dsimp only
  have hb0p : 0 < 6 * b₀ + 1 := by linarith
  have hb1p : 0 < (13 : ℝ) / 20 * b₁ := by linarith
  have hle1 : (6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁) ≤ 1 := (div_le_one hb1p).mpr (by linarith)
  have hpow1 : ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hb0p.le hb1p.le) hle1 (by norm_num)
  have hmax : (a / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) ≤
      ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) :=
    Real.rpow_le_rpow (div_nonneg ha0 hb1p.le) (div_le_div_of_nonneg_right ha hb1p.le) (by norm_num)
  rw [max_eq_left hmax, min_eq_right hpow1]

lemma killWt_ratio_le {b₀ b₁ a h : ℝ} (hb0 : 2 ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (ha : 0 < a) (hh : 0 ≤ h) :
    killWt b₀ b₁ (a + h) ≤ killWt b₀ b₁ a * (1 + (1 : ℝ) / 200 * (h / a)) := by
  let b0p := 6 * b₀ + 1
  let b1p := (13 : ℝ) / 20 * b₁
  have hb0p : 0 < b0p := by dsimp [b0p]; linarith
  have hb1p : 0 < b1p := by dsimp [b1p]; linarith
  have h01 : b0p ≤ b1p := by dsimp [b0p, b1p]; linarith
  have hwt_pos : 0 < killWt b₀ b₁ a := killWt_pos hb0 hb1 a
  by_cases h1 : b1p ≤ a
  · rw [killWt_eq_one_of_ge (by linarith) h1]
    have h2 : killWt b₀ b₁ (a + h) ≤ 1 := killWt_le_one _ _ _
    have h3 : 0 ≤ (1 : ℝ) / 200 * (h / a) := by positivity
    linarith
  · push Not at h1
    by_cases h2 : b0p ≤ a
    · have hwa : killWt b₀ b₁ a = (a / b1p) ^ ((1 : ℝ) / 200) := by
        unfold killWt; dsimp only
        have hmax : (b0p / b1p) ^ ((1 : ℝ) / 200) ≤ (a / b1p) ^ ((1 : ℝ) / 200) :=
          Real.rpow_le_rpow (div_nonneg hb0p.le hb1p.le) (div_le_div_of_nonneg_right h2 hb1p.le) (by norm_num)
        have hmin : (a / b1p) ^ ((1 : ℝ) / 200) ≤ 1 :=
          Real.rpow_le_one (div_nonneg ha.le hb1p.le) ((div_le_one hb1p).mpr h1.le) (by norm_num)
        dsimp [b0p, b1p] at hmax hmin ⊢
        rw [max_eq_right hmax, min_eq_right hmin]
      have hwah : killWt b₀ b₁ (a + h) ≤ ((a + h) / b1p) ^ ((1 : ℝ) / 200) := by
        unfold killWt; dsimp only
        have hmax : (b0p / b1p) ^ ((1 : ℝ) / 200) ≤ ((a + h) / b1p) ^ ((1 : ℝ) / 200) :=
          Real.rpow_le_rpow (div_nonneg hb0p.le hb1p.le) (div_le_div_of_nonneg_right (by linarith) hb1p.le) (by norm_num)
        dsimp [b0p, b1p] at hmax ⊢
        exact (min_le_right _ _).trans_eq (max_eq_right hmax)
      have hfac : ((a + h) / b1p) ^ ((1 : ℝ) / 200) = (a / b1p) ^ ((1 : ℝ) / 200) * (1 + h / a) ^ ((1 : ℝ) / 200) := by
        rw [← Real.mul_rpow (div_nonneg ha.le hb1p.le) (by positivity)]
        congr 1; field_simp
      rw [hwa]; refine hwah.trans ?_; rw [hfac]
      exact mul_le_mul_of_nonneg_left (rpow_bernoulli_le (div_nonneg hh ha.le) (by norm_num) (by norm_num))
        (Real.rpow_nonneg (div_nonneg ha.le hb1p.le) _)
    · push Not at h2
      by_cases h3 : a + h ≤ b0p
      · rw [killWt_eq_floor_of_le hb0 hb1 (by linarith) h3, killWt_eq_floor_of_le hb0 hb1 ha.le h2.le]
        have hpos : 0 ≤ ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) :=
          Real.rpow_nonneg (div_nonneg hb0p.le hb1p.le) _
        have : 0 ≤ (1 : ℝ) / 200 * (h / a) := by positivity
        nlinarith
      · push Not at h3
        have hwa : killWt b₀ b₁ a = (b0p / b1p) ^ ((1 : ℝ) / 200) :=
          killWt_eq_floor_of_le hb0 hb1 ha.le h2.le
        have hwah : killWt b₀ b₁ (a + h) ≤ ((a + h) / b1p) ^ ((1 : ℝ) / 200) := by
          unfold killWt; dsimp only
          have hmax : (b0p / b1p) ^ ((1 : ℝ) / 200) ≤ ((a + h) / b1p) ^ ((1 : ℝ) / 200) :=
            Real.rpow_le_rpow (div_nonneg hb0p.le hb1p.le) (div_le_div_of_nonneg_right h3.le hb1p.le) (by norm_num)
          dsimp [b0p, b1p] at hmax ⊢
          exact (min_le_right _ _).trans_eq (max_eq_right hmax)
        have hfac : ((a + h) / b1p) ^ ((1 : ℝ) / 200) = (b0p / b1p) ^ ((1 : ℝ) / 200) * ((a + h) / b0p) ^ ((1 : ℝ) / 200) := by
          rw [← Real.mul_rpow (div_nonneg hb0p.le hb1p.le) (by positivity)]
          congr 1; field_simp
        have hdiv : (a + h) / b0p ≤ 1 + h / a := by
          have h4 : (a + h) / b0p ≤ (a + h) / a :=
            div_le_div_of_nonneg_left (by linarith) ha h2.le
          have h5 : (a + h) / a = 1 + h / a := by field_simp
          linarith
        have hpow : ((a + h) / b0p) ^ ((1 : ℝ) / 200) ≤ (1 + h / a) ^ ((1 : ℝ) / 200) :=
          Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
        rw [hwa]; refine hwah.trans ?_; rw [hfac]
        exact mul_le_mul_of_nonneg_left
          (hpow.trans (rpow_bernoulli_le (div_nonneg hh ha.le) (by norm_num) (by norm_num)))
          (Real.rpow_nonneg (div_nonneg hb0p.le hb1p.le) _)

lemma killWt_le_two_mul {b₀ b₁ a h : ℝ} (hb0 : 2 ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (ha : 0 < a) (hh0 : 0 ≤ h) (hh3 : h ≤ 3 * a) :
    killWt b₀ b₁ (a + h) ≤ 2 * killWt b₀ b₁ a := by
  have h1 := killWt_ratio_le hb0 hb1 ha hh0
  have h2 : h / a ≤ 3 := (div_le_iff₀ ha).mpr hh3
  have h3 : 1 + (1 : ℝ) / 200 * (h / a) ≤ 2 := by linarith
  have hpos := (killWt_pos hb0 hb1 a).le
  nlinarith

lemma sum_kill_window_ge {w z b₀ b₁ a : ℝ} (hw : 4 ≤ w) (hlw4 : 4 ≤ Real.log w)
    (hb0 : 1000 * (2 * CM + 1) ≤ b₀) (hb1_B : 2 * b₁ ≤ Real.log z / Real.log w)
    (ha_lo : 3 * b₀ ≤ a) (ha_hi : a ≤ 2 * b₁) (hz : 0 < z) :
    let Δ := 1 / Real.log w
    let u₁ := (a + Δ) / (215 / 100)
    let u₂ := a / (207 / 100)
    1 / (20 * a) ≤ ∑ r ∈ (primeSet w z).filter (fun r => u₁ < pExp w r ∧ pExp w r < u₂),
      (1 : ℝ) / ((r : ℝ) * pExp w r) := by
  intro Δ u₁ u₂
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have ha_ge : 3000 * (2 * CM + 1) ≤ a := by linarith
  have hcm_ge1 : 1 ≤ 2 * CM + 1 := by linarith [CM_pos]
  have ha_pos : 0 < a := by linarith
  have hu1_ge1 : 1 ≤ u₁ := by dsimp [u₁]; linarith
  have hu12 : u₁ < u₂ := by dsimp [u₁, u₂]; linarith
  have hu2_pos : 0 < u₂ := by linarith
  have hwu2_le_z : w ^ u₂ ≤ z := by
    have hB_eq : w ^ (Real.log z / Real.log w) = z := by
      rw [Real.rpow_def_of_pos hw0]
      have : Real.log w * (Real.log z / Real.log w) = Real.log z := by field_simp
      rw [this, Real.exp_log hz]
    have hu2_le_B : u₂ ≤ Real.log z / Real.log w := by dsimp [u₂]; linarith
    exact (Real.rpow_le_rpow_of_exponent_le hw1.le hu2_le_B).trans hB_eq.le
  have hge := sum_e_div_p_ge hw hu1_ge1 hu12 hwu2_le_z
  have hlow : (1 : ℝ) / u₂ ^ 2 * ∑ r ∈ (primeSet w z).filter (fun r => u₁ < pExp w r ∧ pExp w r < u₂),
      pExp w r / (r : ℝ) ≤
      ∑ r ∈ (primeSet w z).filter (fun r => u₁ < pExp w r ∧ pExp w r < u₂),
        (1 : ℝ) / ((r : ℝ) * pExp w r) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r hr
    obtain ⟨hrP, hlo, hhi⟩ := mem_filter.mp hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hrP).1.pos
    have her_pos : 0 < pExp w r := by linarith
    have hsq : (pExp w r) ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ her_pos.le hhi.le 2
    rw [show (1 : ℝ) / u₂ ^ 2 * (pExp w r / (r : ℝ)) = pExp w r / ((r : ℝ) * u₂ ^ 2) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : pExp w r * ((r : ℝ) * pExp w r) = (r : ℝ) * (pExp w r) ^ 2 := by ring
    nlinarith
  have herr_le : (2 * CM + 1) / Real.log w ≤ (1 : ℝ) / 1000 * a := by
    have h1 : (2 * CM + 1) / Real.log w ≤ (2 * CM + 1) / 4 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hlw4
    linarith
  have hnum_ge : (3 : ℝ) / 200 * a ≤ (u₂ - u₁) - (2 * CM + 1) / Real.log w := by
    dsimp [u₁, u₂]; linarith
  have hdiv_ge : 1 / (20 * a) ≤ (1 : ℝ) / u₂ ^ 2 * ((3 : ℝ) / 200 * a) := by
    dsimp [u₂]
    rw [show (1 : ℝ) / (a / (207 / 100)) ^ 2 * (3 / 200 * a) =
        ((207 / 100) ^ 2 * 3 / 200) / a by field_simp]
    rw [show 1 / (20 * a) = (1 / 20 : ℝ) / a by ring]
    exact div_le_div_of_nonneg_right (by norm_num) ha_pos.le
  exact hdiv_ge.trans ((mul_le_mul_of_nonneg_left (hnum_ge.trans hge) (by positivity)).trans hlow)

noncomputable def cStepW : ℝ := 4 * cA + (2 * CM + 1) + 16 * cDelta

lemma cStepW_pos : 0 < cStepW := by unfold cStepW cDelta cA; linarith [CM_pos]

set_option maxHeartbeats 800000 in
private lemma nwOddMass_step_of_even {w z G b₀ b₁ Ck : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hb0 : 1000 * (2 * CM + 1) ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (hb1_B : 2 * b₁ ≤ Real.log z / Real.log w)
    (hCk_pos : 0 < Ck) (k : ℕ)
    (hEven : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
        nwEvenMass w z G b₀ b₁ k a Δ p ≤
          Ck / B ^ 2 * killWt b₀ b₁ a *
            (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
      nwOddMass w z G b₀ b₁ k a' Δ q ≤
        Ck / B ^ 2 * killWt b₀ b₁ (a' + pExp w q) *
          (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
            max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) -
              (if 3 * b₀ ≤ a' + pExp w q ∧ a' + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ (17 : ℝ) / 20 * a' then
                (1 : ℝ) / 20 * Δ * a' else 0) +
              (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)
          else 0) := by
  intro B Δ a' ha' q hq
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hb0_1 : 2 ≤ b₀ := by linarith [CM_pos]
  let x := pExp w q
  have hx1 : 1 < x := (mem_primeSet_spec hw1 hq).2.2.2.1
  have hwt_pos : 0 < killWt b₀ b₁ (a' + x) := killWt_pos hb0_1 hb1 (a' + x)
  by_cases hact : x < a' + Δ ∧ a' < G - 3 * x
  · rw [if_pos hact]
    have hstep := nwOddMass_le_sum_nwEvenMass (G := G) (b₀ := b₀) (b₁ := b₁) hw1 k a' Δ hq
    let U := (a' + x + Δ) / 2
    have hxU : x < U := by dsimp [U]; linarith
    let S_r := (primeSet w z).filter (fun r => q < r ∧ 2 * pExp w r ≤ a' + x + Δ)
    let u₁ := (a' + x + Δ) / (215 / 100)
    let u₂ := (a' + x) / (207 / 100)
    let S_kill := (primeSet w z).filter (fun r => u₁ < pExp w r ∧ pExp w r < u₂)
    have hS_r_spec : ∀ r ∈ S_r, r.Prime ∧ x < Real.log (r : ℝ) / Real.log w ∧
        Real.log (r : ℝ) / Real.log w ≤ U := by
      intro r hr
      obtain ⟨hrP, hqr, hle⟩ := mem_filter.mp hr
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
      have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
        unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
      exact ⟨(mem_primeSet_spec hw1 hrP).1, hx_lt_r, by dsimp [U]; unfold pExp at hle; linarith⟩
    have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r hS_r_spec
    have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
        (1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) := by
      have heq : 1 / U = 2 / (a' + x + Δ) := by
        dsimp [U]
        have hne : a' + x + Δ ≠ 0 := by linarith
        field_simp
      unfold pExp cA; linarith
    -- Common algebraic bounds from oddMass_step_of_even:
    have hq_ax_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hprod1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) ≤
        max 0 (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
      have hs_pos : 0 < a' + x + Δ := by linarith
      have hdiv_ge : Δ * (a' + x) ≤ cubicQ (a' + x) Δ / (a' + x + Δ) := by
        rw [le_div_iff₀ hs_pos, cubicQ_eq]
        have hnn : Δ ^ 3 / 3 ≥ 0 := by positivity
        nlinarith
      have hstep1 : cubicQ (a' + x) Δ * (1 / x - 2 / (a' + x + Δ)) =
          cubicQ (a' + x) Δ / x - 2 * (cubicQ (a' + x) Δ / (a' + x + Δ)) := by ring
      have hstep2 : cubicQ (a' + x) Δ / x - 2 * (Δ * (a' + x)) =
          (cubicQ a' Δ / x - Δ * x) + Δ ^ 2 := by
        rw [cubicQ_eq, cubicQ_eq]
        have hx0 : x ≠ 0 := by linarith
        field_simp; ring
      have hmax := le_max_right (0 : ℝ) (cubicQ a' Δ / x - Δ * x)
      linarith
    have hΔ2_le : Δ ^ 2 ≤ Δ * (cubicQ a' Δ / x) := by
      have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a') hΔ_pos.le
      have h1 : 1 ≤ a' ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
      have h2 : Δ ≤ cubicQ a' Δ / x := by
        calc Δ = Δ * 1 := by ring
          _ ≤ Δ * (a' ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          _ = (Δ * a' ^ 2) / x := by ring
          _ ≤ cubicQ a' Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
      nlinarith
    have hq9 : cubicQ (a' + x) Δ ≤ 9 * cubicQ a' Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have h1 : (a' + x) ^ 2 + (a' + x) * Δ + Δ ^ 2 / 3 ≤
          9 * (a' ^ 2 + a' * Δ + Δ ^ 2 / 3) := by nlinarith
      nlinarith
    have herr_le : cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w)) ≤
        (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by
      have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
        div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
      calc cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w))
          ≤ (9 * cubicQ a' Δ) * (cA / (x * Real.log w)) :=
            mul_le_mul hq9 h1 (by positivity)
              (mul_nonneg (by norm_num) (cubicQ_nonneg (by linarith) hΔ_pos.le))
        _ = (9 * cA / Real.log w) * (cubicQ a' Δ / x) := by ring
    have hcomb_base : cubicQ (a' + x) Δ * ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) ≤
        max 0 (cubicQ a' Δ / x - Δ * x) + (cDelta / Real.log w) * (cubicQ a' Δ / x) := by
      have hΔ_eq : Δ * (cubicQ a' Δ / x) = (1 / Real.log w) * (cubicQ a' Δ / x) := rfl
      have hcD : (1 / Real.log w) * (cubicQ a' Δ / x) + (9 * cA / Real.log w) * (cubicQ a' Δ / x) =
          (cDelta / Real.log w) * (cubicQ a' Δ / x) := by unfold cDelta; ring
      rw [mul_add]; linarith
    by_cases hkill : 3 * b₀ ≤ a' + x ∧ a' + x ≤ 2 * b₁ ∧ x ≤ (17 : ℝ) / 20 * a'
    · rw [if_pos hkill]
      have hSkill_sub : S_kill ⊆ S_r := by
        intro r hr
        obtain ⟨hrP, hlo, hhi⟩ := mem_filter.mp hr
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hq).1.pos
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hrP).1.pos
        have hx_lt_u1 : x < u₁ := by dsimp [u₁]; linarith
        have hqr : q < r := by
          have h1 : x < pExp w r := hx_lt_u1.trans hlo
          unfold x pExp at h1
          exact_mod_cast (Real.log_lt_log_iff hq_pos hr_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp h1)
        exact mem_filter.mpr ⟨hrP, hqr, by dsimp [u₂] at hhi; linarith⟩
      have hsum_le : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ k (a' + x) Δ r ≤
          Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * cubicQ (a' + x) Δ *
            ∑ r ∈ S_r \ S_kill, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
        rw [Finset.mul_sum]
        have h1 : ∑ r ∈ (primeSet w z).filter (q < ·),
            (r : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ k (a' + x) Δ r ≤
            ∑ r ∈ (primeSet w z).filter (q < ·),
              (if 2 * pExp w r ≤ a' + x + Δ ∧ r ∉ S_kill then
                Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
              else 0) := by
          apply Finset.sum_le_sum; intro r hr
          have hrP := (mem_filter.mp hr).1
          by_cases hrk : r ∈ S_kill
          · obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hrk
            have hzero : nwEvenMass w z G b₀ b₁ k (a' + x) Δ r = 0 :=
              nwEvenMass_zero_of_win k (a' + x) Δ
                (by dsimp [u₁] at hlo; linarith) (by dsimp [u₂] at hhi; linarith)
                (by dsimp [u₂] at hhi; linarith) (by dsimp [u₁] at hlo; linarith)
            rw [hzero, mul_zero, if_neg (by tauto)]
          · have hih := hEven (a' + x) (by linarith) r hrP
            refine (mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)).trans ?_
            split_ifs with h1' h2' h2'
            · apply le_of_eq; ring
            · exfalso; exact h2' ⟨h1'.1, hrk⟩
            · have : 0 < pExp w r := by linarith [(mem_primeSet_spec hw1 hrP).2.2.2.1]
              simp only [mul_zero]; positivity
            · simp
        refine h1.trans_eq ?_
        rw [← Finset.sum_filter]; congr 1; ext r; simp only [S_r, mem_sdiff, mem_filter]; tauto
      have hkill_ge : 1 / (20 * (a' + x)) ≤ ∑ r ∈ S_kill, (1 : ℝ) / ((r : ℝ) * pExp w r) :=
        sum_kill_window_ge hw hlw4 hb0 hb1_B hkill.1 hkill.2.1 hz
      have hsdiff_eq : ∑ r ∈ S_r \ S_kill, (1 : ℝ) / ((r : ℝ) * pExp w r) =
          (∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r)) - ∑ r ∈ S_kill, (1 : ℝ) / ((r : ℝ) * pExp w r) :=
        Finset.sum_sdiff_eq_sub hSkill_sub
      have hsum_bd : ∑ r ∈ S_r \ S_kill, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
          (1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) - 1 / (20 * (a' + x)) := by
        linarith only [hm', hkill_ge, hsdiff_eq]
      have hkill_prod : (1 : ℝ) / 20 * Δ * a' ≤ cubicQ (a' + x) Δ * (1 / (20 * (a' + x))) := by
        have h1 := cubicQ_ge_mul_sq (by linarith : 0 ≤ a' + x) hΔ_pos.le
        have hax_pos : 0 < a' + x := by linarith
        have h2 : Δ * (a' + x) ^ 2 * (1 / (20 * (a' + x))) = (1 : ℝ) / 20 * Δ * (a' + x) := by
          field_simp
        have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 / (20 * (a' + x)) by positivity)
        have h4 : (1 : ℝ) / 20 * Δ * a' ≤ (1 : ℝ) / 20 * Δ * (a' + x) := by nlinarith only [hΔ_pos, hx1]
        linarith only [h2, h3, h4]
      have hcomb : cubicQ (a' + x) Δ *
          ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) - 1 / (20 * (a' + x))) ≤
          max 0 (cubicQ a' Δ / x - Δ * x) - (1 : ℝ) / 20 * Δ * a' +
            (cDelta / Real.log w) * (cubicQ a' Δ / x) := by
        rw [mul_sub]; linarith
      have hfinal := (hstep.trans hsum_le).trans (mul_le_mul_of_nonneg_left hsum_bd
        (mul_nonneg (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_pos.le) hq_ax_nn))
      have hassoc : Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * cubicQ (a' + x) Δ *
          ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) - 1 / (20 * (a' + x))) =
          Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * (cubicQ (a' + x) Δ *
          ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w) - 1 / (20 * (a' + x)))) := by ring
      rw [hassoc] at hfinal
      exact hfinal.trans (mul_le_mul_of_nonneg_left hcomb
        (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_pos.le))
    · rw [if_neg hkill, sub_zero]
      have hsum_le : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ k (a' + x) Δ r ≤
          Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * cubicQ (a' + x) Δ *
            ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
        rw [Finset.mul_sum]
        have h1 : ∑ r ∈ (primeSet w z).filter (q < ·),
            (r : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ k (a' + x) Δ r ≤
            ∑ r ∈ (primeSet w z).filter (q < ·),
              (if 2 * pExp w r ≤ a' + x + Δ then
                Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * cubicQ (a' + x) Δ * ((1 : ℝ) / ((r : ℝ) * pExp w r))
              else 0) := by
          apply Finset.sum_le_sum; intro r hr
          have hrP := (mem_filter.mp hr).1
          have hih := hEven (a' + x) (by linarith) r hrP
          refine (mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)).trans ?_
          split_ifs with h1' h2' h2'
          · apply le_of_eq; ring
          · exfalso; exact h2' h1'.1
          · have : 0 < pExp w r := by linarith [(mem_primeSet_spec hw1 hrP).2.2.2.1]
            simp only [mul_zero]; positivity
          · simp
        exact h1.trans_eq (by rw [← Finset.sum_filter]; congr 1; ext r; simp only [S_r, mem_filter]; tauto)
      have hfinal := (hstep.trans hsum_le).trans (mul_le_mul_of_nonneg_left hm'
        (mul_nonneg (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_pos.le) hq_ax_nn))
      have hassoc : Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * cubicQ (a' + x) Δ *
          ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w)) =
          Ck / B ^ 2 * killWt b₀ b₁ (a' + x) * (cubicQ (a' + x) Δ *
          ((1 / x - 2 / (a' + x + Δ)) + cA / (x ^ 2 * Real.log w))) := by ring
      rw [hassoc] at hfinal
      exact hfinal.trans (mul_le_mul_of_nonneg_left hcomb_base
        (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_pos.le))
  · rw [if_neg hact, mul_zero]
    have hout : G - 3 * x ≤ a' ∨ a' + Δ ≤ x := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [nwOddMass_zero_of_out hw1 k a' Δ hq hout]

-- Helper for Case 3: LOSS ≤ GAIN when a < (13/20)*b₁ and 3*b₀ < a + y.
set_option maxHeartbeats 400000 in
private lemma nw_loss_le_gain {w z b₀ b₁ a y R0 : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_nw : max (max 4 (cA + 1)) (100 * (4 * CM + 4)) ≤ Real.log w)
    (hb0 : 1000 * (2 * CM + 1) ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (hb1_B : 10 * b₁ ≤ Real.log z / Real.log w)
    (hy1 : 1 < y) (h2y : 2 * y ≤ a + 1 / Real.log w)
    (ha_hi : a < (13 : ℝ) / 20 * b₁) (hay_lo : 3 * b₀ < a + y)
    (hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * (1 / Real.log w) + (1 / Real.log w) ^ 2 / 3)
    (hR0_pos : 0 < R0) :
    let Δ := 1 / Real.log w
    let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < R0)
    let SK := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < (17 : ℝ) / 20 * (a + y))
    (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) *
        (y * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) + ∑ q ∈ SW, (q : ℝ)⁻¹) ≤
      (1 : ℝ) / 20 * Δ * (a + y) * ∑ q ∈ SK, (q : ℝ)⁻¹ := by
  intro Δ SW SK
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := ((le_max_left _ _).trans (le_max_left _ _)).trans hlw_nw
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_right _ _).trans (le_max_left _ _)).trans hlw_nw
  have hlw_100 : 100 * (4 * CM + 4) ≤ Real.log w := (le_max_right _ _).trans hlw_nw
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hb0_ge1000 : 1000 ≤ b₀ := by linarith [CM_pos]
  have hay_ge3000 : 3000 ≤ a + y := by linarith
  have ha_ge1000 : 1000 ≤ a := by linarith
  have hR0_gt : a + y < R0 := by
    have h1 : (a + y) ^ 2 < R0 ^ 2 := by rw [hR0_sq]; nlinarith [hΔ_pos]
    nlinarith
  have hR0_le : R0 ≤ a + y + Δ := by
    have h1 : R0 ^ 2 ≤ (a + y + Δ) ^ 2 := by rw [hR0_sq]; nlinarith [hΔ_pos]
    nlinarith
  have hyR0 : y < R0 := by linarith
  have hR0_sq_bd : R0 ^ 2 / a ≤ (151 : ℝ) / 100 * (a + y) := by
    rw [div_le_iff₀ (by linarith only [ha_ge1000] : 0 < a)]
    have h1 : R0 ^ 2 ≤ (a + y) ^ 2 + (a + y) := by
      rw [hR0_sq]
      nlinarith only [hΔ_pos, hΔ_le, hay_ge3000]
    have h2 : a + y ≤ (3 : ℝ) / 2 * a + 1 / 8 := by linarith only [h2y, hΔ_le]
    nlinarith only [h1, h2, ha_ge1000, hay_ge3000]
  -- Bound u = log ((a + y) / y) ≥ 1.
  let u : ℝ := Real.log ((a + y) / y)
  have hrat_ge : (11 : ℝ) / 4 ≤ (a + y) / y := by
    rw [le_div_iff₀ (by linarith : 0 < y)]; linarith
  have hu_ge1 : 1 ≤ u := by
    have he : Real.exp 1 ≤ (11 : ℝ) / 4 := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) (he.trans hrat_ge)
    rwa [Real.log_exp] at this
  -- Upper bound on SW sums.
  have hSW1 : y * ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 := by
    have hm := sum_inv_p_mul_e_le hw hy1.le hyR0 SW (fun q hq => by
      obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
      exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
    have h2 : cA / (y ^ 2 * Real.log w) ≤ 1 / y := by
      have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hy1])]
      have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
      nlinarith only [hlw_cA, hy2, hy1, hlw, hcA_nn]
    have h3 : 0 ≤ 1 / R0 := by positivity
    have h4 : ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
      unfold pExp; unfold cA at h2
      linarith only [hm, h2, h3, show (1 : ℝ) / y + 1 / y = 2 / y by ring]
    have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ y)
    have h6 : y * (2 / y) = 2 := by field_simp
    linarith
  have hSW2 : ∑ q ∈ SW, (q : ℝ)⁻¹ ≤ u + 1 := by
    have hm := sum_inv_p_e_log_le hw hy1.le hyR0.le SW (fun q hq => by
      obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
      exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
    have hlog_sp : Real.log (R0 / y) = u + Real.log (R0 / (a + y)) := by
      dsimp [u]
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have hlog_err : Real.log (R0 / (a + y)) ≤ 1 / 2 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < R0 / (a + y) by positivity)
      have h2 : R0 / (a + y) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
    have hcm_err : (4 * CM + 2) / (y * Real.log w) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 4 * CM + 2 ≤ Real.log w / 2 := by linarith [CM_pos]
      nlinarith
    linarith
  -- Lower bound on SK sum.
  have hSK_ge : u - 1 / 4 ≤ ∑ q ∈ SK, (q : ℝ)⁻¹ := by
    have hy_lt_k : y < (17 : ℝ) / 20 * (a + y) := by linarith
    have hk_le_z : w ^ ((17 : ℝ) / 20 * (a + y)) ≤ z := by
      have hB_eq : w ^ (Real.log z / Real.log w) = z := by
        rw [Real.rpow_def_of_pos hw0]
        have : Real.log w * (Real.log z / Real.log w) = Real.log z := by field_simp
        rw [this, Real.exp_log hz]
      have hk_le_B : (17 : ℝ) / 20 * (a + y) ≤ Real.log z / Real.log w := by linarith
      exact (Real.rpow_le_rpow_of_exponent_le hw1.le hk_le_B).trans hB_eq.le
    have hge := sum_inv_p_e_ge hw hy1.le hy_lt_k hk_le_z
    have hlog_eq : Real.log ((17 : ℝ) / 20 * (a + y) / y) = u - Real.log ((20 : ℝ) / 17) := by
      dsimp [u]
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; ring
    have hlog_17 : Real.log ((20 : ℝ) / 17) ≤ 1 / 5 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20 / 17)
      linarith
    have herr : (4 * CM + 4) / (y * Real.log w) ≤ 1 / 20 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 4 * CM + 4 ≤ (1 : ℝ) / 20 * Real.log w := by linarith [CM_pos]
      nlinarith
    have hSK_eq : ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
        (fun (p : ℕ) => y < Real.log (p : ℝ) / Real.log w ∧
          Real.log (p : ℝ) / Real.log w < (17 : ℝ) / 20 * (a + y)) = SK := rfl
    rw [hSK_eq] at hge
    linarith
  -- Combine: LOSS ≤ (8/1000) * Δ * (a+y) * (u + 3) ≤ (1/20) * Δ * (a+y) * (u - 1/4) ≤ GAIN.
  have hloss : (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) *
      (y * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) + ∑ q ∈ SW, (q : ℝ)⁻¹) ≤
      (8 : ℝ) / 1000 * Δ * (a + y) * (u + 3) := by
    have hsum_nn : 0 ≤ y * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) + ∑ q ∈ SW, (q : ℝ)⁻¹ := by
      have h1 : 0 ≤ ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) :=
        Finset.sum_nonneg fun q hq => by
          have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity
      have h2 : 0 ≤ ∑ q ∈ SW, (q : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
      positivity
    have hfac : (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) ≤ (8 : ℝ) / 1000 * Δ * (a + y) := by
      have h1 : Δ * (R0 ^ 2 / a) ≤ Δ * ((151 : ℝ) / 100 * (a + y)) :=
        mul_le_mul_of_nonneg_left hR0_sq_bd hΔ_pos.le
      have h2 : (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) = (1 : ℝ) / 200 * (Δ * (R0 ^ 2 / a)) := by ring
      nlinarith only [h1, h2, hΔ_pos, hay_ge3000]
    exact mul_le_mul hfac (by linarith) hsum_nn (by positivity)
  have hgain : (1 : ℝ) / 20 * Δ * (a + y) * (u - 1 / 4) ≤
      (1 : ℝ) / 20 * Δ * (a + y) * ∑ q ∈ SK, (q : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hSK_ge (by positivity)
  have hcmp : (8 : ℝ) / 1000 * (u + 3) ≤ (1 : ℝ) / 20 * (u - 1 / 4) := by linarith
  have hcmp2 := mul_le_mul_of_nonneg_left hcmp (show 0 ≤ Δ * (a + y) by positivity)
  linarith [hloss, hgain, hcmp2,
    show (Δ * (a + y)) * ((8 : ℝ) / 1000 * (u + 3)) = (8 : ℝ) / 1000 * Δ * (a + y) * (u + 3) by ring,
    show (Δ * (a + y)) * ((1 : ℝ) / 20 * (u - 1 / 4)) = (1 : ℝ) / 20 * Δ * (a + y) * (u - 1 / 4) by ring]

set_option maxHeartbeats 1200000 in
private lemma nwEvenMass_step_of_odd {w z G b₀ b₁ Ck : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_nw : max (max 4 (cA + 1)) (100 * (4 * CM + 4)) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hb0 : 1000 * (2 * CM + 1) ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (hb1_B : 10 * b₁ ≤ Real.log z / Real.log w)
    (hCk_ge : cInit ≤ Ck) (k : ℕ)
    (hOdd : let B := Real.log z / Real.log w
      let Δ := 1 / Real.log w
      ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
        nwOddMass w z G b₀ b₁ k a' Δ q ≤
          Ck / B ^ 2 * killWt b₀ b₁ (a' + pExp w q) *
            (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
              max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) -
                (if 3 * b₀ ≤ a' + pExp w q ∧ a' + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ (17 : ℝ) / 20 * a' then
                  (1 : ℝ) / 20 * Δ * a' else 0) +
                (cDelta / Real.log w) * (cubicQ a' Δ / pExp w q)
            else 0)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      nwEvenMass w z G b₀ b₁ (k + 1) a Δ p ≤
        Ck * (1 + cStepW / Real.log w) / B ^ 2 * killWt b₀ b₁ a *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ a ha p hp
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := ((le_max_left _ _).trans (le_max_left _ _)).trans hlw_nw
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_right _ _).trans (le_max_left _ _)).trans hlw_nw
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hCk_pos : 0 < Ck := cInit_pos.trans_le hCk_ge
  have hb0_1 : 2 ≤ b₀ := by linarith [CM_pos]
  have hb1_pos : 0 < b₁ := by linarith
  have hB_pow_eq_z : w ^ B = z := by
    rw [Real.rpow_def_of_pos hw0]
    have : Real.log w * B = Real.log z := by dsimp [B]; field_simp
    rw [this, Real.exp_log hz]
  let y := pExp w p
  have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
  have hwt_a_pos : 0 < killWt b₀ b₁ a := killWt_pos hb0_1 hb1 a
  by_cases hact : 2 * y ≤ a + Δ ∧ a < G - 2 * y
  · rw [if_pos hact]
    have hdecomp := nwEvenMass_succ_le (G := G) (b₀ := b₀) (b₁ := b₁) hw1 k a Δ hp
    have ha74 : (7 : ℝ) / 4 ≤ a := by linarith
    have hy_le_a : y ≤ a := by linarith
    have hQa_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hQ4 : cubicQ (a + y) Δ ≤ 4 * cubicQ a Δ := by
      rw [cubicQ_eq, cubicQ_eq]
      have h1 : (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 ≤
          4 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith only [hy_le_a, hy1, hΔ_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
      linarith only [h2]
    have hΔ_le_Q : Δ ≤ cubicQ a Δ / y := by
      have hq_ge := cubicQ_ge_mul_sq (by linarith only [ha74] : 0 ≤ a) hΔ_pos.le
      have h1 : 1 ≤ a ^ 2 / y := by
        rw [le_div_iff₀ (by linarith only [hy1] : 0 < y)]; nlinarith only [hy_le_a, hy1, ha74]
      calc Δ = Δ * 1 := by ring
        _ ≤ Δ * (a ^ 2 / y) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
        _ = (Δ * a ^ 2) / y := by ring
        _ ≤ cubicQ a Δ / y := div_le_div_of_nonneg_right hq_ge (by linarith only [hy1])
    let V : ℝ := min (a + y + Δ) ((G - a - y) / 3)
    have hV_le_B : V ≤ B := (min_le_right _ _).trans (by linarith)
    -- Split into Case A (no gain needed: (13/20)*b₁ ≤ a OR a + y ≤ 3*b₀) vs Case B (gain needed).
    by_cases hnogain : (13 : ℝ) / 20 * b₁ ≤ a ∨ a + y ≤ 3 * b₀
    · -- In both branches of hnogain, for every q with y < e q < V, killWt(a+y+x) ≤ killWt(a)!
      have hwt_le : ∀ q ∈ (primeSet w z).filter (p < ·),
          pExp w q < a + y + Δ → killWt b₀ b₁ (a + y + pExp w q) ≤ killWt b₀ b₁ a := by
        intro q hq hqx
        have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1
        rcases hnogain with hhi | hlo
        · rw [killWt_eq_one_of_ge hb1_pos hhi]; exact killWt_le_one _ _ _
        · have h1 : a + y + pExp w q ≤ 6 * b₀ + 1 := by linarith
          have h2 : a ≤ 6 * b₀ + 1 := by linarith
          rw [killWt_eq_floor_of_le hb0_1 hb1 (by linarith) h1,
              killWt_eq_floor_of_le hb0_1 hb1 (by linarith) h2]
      by_cases hyV : y < V
      · let R0 : ℝ := Real.sqrt (cubicQ (a + y) Δ / Δ)
        have hQay_div : cubicQ (a + y) Δ / Δ = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
          rw [cubicQ_eq]; field_simp
        have hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
          dsimp [R0]; rw [Real.sq_sqrt (by rw [hQay_div]; positivity), hQay_div]
        have hR0_gt : a + y + Δ / 2 < R0 := by
          have h1 : (a + y + Δ / 2) ^ 2 < R0 ^ 2 := by rw [hR0_sq]; nlinarith [sq_pos_of_pos hΔ_pos]
          nlinarith [Real.sqrt_nonneg (cubicQ (a + y) Δ / Δ)]
        have hR0_pos : 0 < R0 := by linarith
        let W : ℝ := min V R0
        have hyW : y < W := lt_min hyV (by linarith)
        have hW_pow_z : w ^ W ≤ z :=
          (Real.rpow_le_rpow_of_exponent_le hw1.le ((min_le_left _ _).trans hV_le_B)).trans hB_pow_eq_z.le
        let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < V)
        let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < W)
        have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
        have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ k (a + y) Δ q ≤
            Ck / B ^ 2 * killWt b₀ b₁ a * (
              (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
               Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
              (cDelta / Real.log w) * cubicQ (a + y) Δ *
                (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))) := by
          have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
              (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ k (a + y) Δ q ≤
              Ck / B ^ 2 * killWt b₀ b₁ a * (
                (if y < pExp w q ∧ pExp w q < W then
                  Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
                else 0) +
                (if y < pExp w q ∧ pExp w q < V then
                  (cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
                else 0)) := by
            intro q hq
            have hqP := (mem_filter.mp hq).1
            have hpq := (mem_filter.mp hq).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
            have hy_lt_q : y < pExp w q := by
              unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
            have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
            have ho := hOdd (a + y) (by linarith) q hqP
            refine (mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)).trans ?_
            have hiffV : (pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q) ↔
                (y < pExp w q ∧ pExp w q < V) := by
              dsimp [V]; rw [lt_min_iff]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨hy_lt_q, h1, by linarith⟩
              · rintro ⟨_, h1, h2⟩; exact ⟨h1, by linarith⟩
            by_cases hV : y < pExp w q ∧ pExp w q < V
            · rw [if_pos (hiffV.mpr hV), if_pos hV]
              have hqx : pExp w q < a + y + Δ := hV.2.trans_le (min_le_left _ _)
              have hdrop : max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) -
                  (if 3 * b₀ ≤ a + y + pExp w q ∧ a + y + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ 17 / 20 * (a + y) then
                    (1 : ℝ) / 20 * Δ * (a + y) else 0) +
                  cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q) ≤
                  max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                  cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q) := by
                have : 0 ≤ (if 3 * b₀ ≤ a + y + pExp w q ∧ a + y + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ 17 / 20 * (a + y) then
                    (1 : ℝ) / 20 * Δ * (a + y) else 0) := by split_ifs <;> positivity
                linarith
              have hinner_nn : 0 ≤ max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                  cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q) := by
                have hcD : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
                have hQnn : 0 ≤ cubicQ (a + y) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
                have := le_max_left (0 : ℝ) (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q)
                positivity
              have hwt_q := hwt_le q hq hqx
              have hstep1 : (q : ℝ)⁻¹ * (Ck / B ^ 2 * killWt b₀ b₁ (a + y + pExp w q) *
                  (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) -
                    (if 3 * b₀ ≤ a + y + pExp w q ∧ a + y + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ 17 / 20 * (a + y) then
                      (1 : ℝ) / 20 * Δ * (a + y) else 0) +
                    cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q))) ≤
                  (q : ℝ)⁻¹ * (Ck / B ^ 2 * killWt b₀ b₁ a *
                    (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                      cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                calc Ck / B ^ 2 * killWt b₀ b₁ (a + y + pExp w q) * _
                    ≤ Ck / B ^ 2 * killWt b₀ b₁ (a + y + pExp w q) *
                        (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                          cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q)) :=
                      mul_le_mul_of_nonneg_left hdrop (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B))
                        (killWt_pos hb0_1 hb1 _).le)
                  _ ≤ Ck / B ^ 2 * killWt b₀ b₁ a *
                        (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                          cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q)) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt_q
                        (div_nonneg hCk_pos.le (sq_nonneg B))) hinner_nn
              refine hstep1.trans ?_
              have hrearr : (q : ℝ)⁻¹ * (Ck / B ^ 2 * killWt b₀ b₁ a *
                  (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                    cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q))) =
                  Ck / B ^ 2 * killWt b₀ b₁ a * ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                    cDelta / Real.log w * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))) := by ring
              rw [hrearr]
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_a_pos.le)
              refine add_le_add ?_ le_rfl
              by_cases hW : y < pExp w q ∧ pExp w q < W
              · rw [if_pos hW]
                have hltR : pExp w q < R0 := hW.2.trans_le (min_le_right _ _)
                have hpos_diff : 0 ≤ cubicQ (a + y) Δ / pExp w q - Δ * pExp w q := by
                  rw [hQay_eq, sub_nonneg, le_div_iff₀ (by linarith only [hq1])]
                  have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hltR]
                  have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_right hpos_diff, hQay_eq]; apply le_of_eq; ring
              · rw [if_neg hW]
                have hgeR : R0 ≤ pExp w q := by
                  by_contra hlt; push Not at hlt; exact hW ⟨hy_lt_q, lt_min hV.2 hlt⟩
                have hle0 : cubicQ (a + y) Δ / pExp w q - Δ * pExp w q ≤ 0 := by
                  rw [hQay_eq, sub_nonpos, div_le_iff₀ (by linarith only [hq1])]
                  have hsq : R0 ^ 2 ≤ (pExp w q) ^ 2 := by nlinarith only [hR0_pos, hgeR]
                  have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_left hle0, mul_zero]
            · rw [if_neg (mt hiffV.mp hV), if_neg hV]
              have hnW : ¬ (y < pExp w q ∧ pExp w q < W) := fun h => hV ⟨h.1, h.2.trans_le (min_le_left _ _)⟩
              rw [if_neg hnW]; simp
          have hsum1 := Finset.sum_le_sum hq_step
          rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
          have hSW_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < W) = SW := by
            ext q; simp only [SW, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqW⟩; exact ⟨hqP, hyq, hqW⟩
            · rintro ⟨hqP, hyq, hqW⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqW⟩
          have hSV_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < V) = SV := by
            ext q; simp only [SV, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
            · rintro ⟨hqP, hyq, hqV⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqV⟩
          rw [← Finset.sum_filter, hSW_set, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.sum_filter, hSV_set, ← Finset.mul_sum] at hsum1
          exact hsum1
        have hm1 : ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
            (1 / y - 1 / W) + cA / (y ^ 2 * Real.log w) := by
          unfold pExp cA
          exact sum_inv_p_mul_e_le hw hy1.le hyW SW (fun q hq => by
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
        have hm2 : (W - y) - (2 * CM + 1) / Real.log w ≤ ∑ q ∈ SW, pExp w q / (q : ℝ) :=
          sum_e_div_p_ge hw hy1.le hyW hW_pow_z
        have hm3 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
          have h1 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
              (1 / y - 1 / V) + cA / (y ^ 2 * Real.log w) := by
            unfold pExp cA
            exact sum_inv_p_mul_e_le hw hy1.le hyV SV (fun q hq => by
              obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
              exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
          have h2 : cA / (y ^ 2 * Real.log w) ≤ 1 / y := by
            have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
            rw [div_le_div_iff₀ (by positivity) (by linarith only [hy1])]
            have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
            nlinarith only [hlw_cA, hy2, hy1, hlw, hcA_nn]
          have hV_pos : 0 < V := by linarith only [hy1, hyV]
          have h3 : 0 ≤ 1 / V := by positivity
          linarith only [h1, h2, h3, show (1 : ℝ) / y + 1 / y = 2 / y by ring]
        have hR0y : Δ * (R0 - y) ^ 2 ≤ cubicQ a Δ := by
          have h1 : Δ * (R0 - y) ^ 2 = Δ * R0 ^ 2 - 2 * Δ * y * R0 + Δ * y ^ 2 := by ring
          have h2 : Δ * R0 ^ 2 - 2 * Δ * y * (a + y + Δ / 2) + Δ * y ^ 2 = cubicQ a Δ := by
            rw [hR0_sq, cubicQ_eq]; ring
          have hmul := mul_le_mul_of_nonneg_left hR0_gt.le
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hy1] : 0 ≤ y))
          linarith only [h1, h2, hmul]
        have hmain_id : Δ * R0 ^ 2 * (1 / y - 1 / W) - Δ * (W - y) =
            Δ * (R0 - y) ^ 2 / y - Δ * (R0 - W) ^ 2 / W := by
          have hy0 : y ≠ 0 := by linarith only [hy1]
          have hW0 : W ≠ 0 := by linarith only [hy1, hyW]
          field_simp; ring
        have herr1 : Δ * R0 ^ 2 * (cA / (y ^ 2 * Real.log w)) ≤
            (4 * cA / Real.log w) * (cubicQ a Δ / y) := by
          have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
          rw [← hQay_eq]
          have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
          have h1 : cA / (y ^ 2 * Real.log w) ≤ cA / (y * Real.log w) :=
            div_le_div_of_nonneg_left hcA_nn (by positivity) (mul_le_mul_of_nonneg_right hy2 hlw.le)
          calc cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w))
              ≤ (4 * cubicQ a Δ) * (cA / (y * Real.log w)) :=
                mul_le_mul hQ4 h1 (by positivity) (mul_nonneg (by norm_num) hQa_nn)
            _ = (4 * cA / Real.log w) * (cubicQ a Δ / y) := by ring
        have herr2 : Δ * ((2 * CM + 1) / Real.log w) ≤
            ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
          have hcm_nn : 0 ≤ (2 * CM + 1) / Real.log w := div_nonneg (by linarith only [CM_pos]) hlw.le
          linarith only [mul_le_mul_of_nonneg_left hΔ_le_Q hcm_nn]
        have herr3 : (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (16 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
          have hcD_nn : 0 ≤ cDelta / Real.log w := div_nonneg (by unfold cDelta cA; linarith only [CM_pos]) hlw.le
          have h8 : (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
              (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
            calc (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
                ≤ (cDelta / Real.log w) * (4 * cubicQ a Δ) * (2 / y) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hQ4 hcD_nn) hm3
                    (Finset.sum_nonneg (fun q hq => by
                      have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                    (mul_nonneg hcD_nn (mul_nonneg (by norm_num) hQa_nn))
              _ = (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by ring
          have hnn : 0 ≤ (8 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
            have : 0 ≤ cDelta := by unfold cDelta cA; linarith only [CM_pos]
            positivity
          linarith only [h8, hnn, show (16 * cDelta / Real.log w) * (cubicQ a Δ / y) =
            2 * ((8 * cDelta / Real.log w) * (cubicQ a Δ / y)) by ring]
        have hstep_sum : (4 * cA / Real.log w) * (cubicQ a Δ / y) +
            ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
            (16 * cDelta / Real.log w) * (cubicQ a Δ / y) =
            (cStepW / Real.log w) * (cubicQ a Δ / y) := by unfold cStepW; ring
        have hK2_bound : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ k (a + y) Δ q ≤
            Ck * (1 + cStepW / Real.log w) / B ^ 2 * killWt b₀ b₁ a * (cubicQ a Δ / y) -
              Ck / B ^ 2 * killWt b₀ b₁ a * (Δ * (R0 - W) ^ 2 / W) := by
          have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ Δ * R0 ^ 2)
          have h2 := mul_le_mul_of_nonneg_left hm2 hΔ_pos.le
          have h3 : Δ * (R0 - y) ^ 2 / y ≤ cubicQ a Δ / y :=
            div_le_div_of_nonneg_right hR0y (by linarith only [hy1])
          rw [mul_add] at h1
          have h4 : (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
              Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
              (cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
              (1 + cStepW / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W := by
            linarith only [h1, h2, h3, hmain_id, herr1, herr2, herr3, hstep_sum,
              show (1 + cStepW / Real.log w) * (cubicQ a Δ / y) =
                cubicQ a Δ / y + (cStepW / Real.log w) * (cubicQ a Δ / y) by ring]
          have h5 := hOdd_sum.trans (mul_le_mul_of_nonneg_left h4
            (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_a_pos.le))
          linarith only [h5, show Ck / B ^ 2 * killWt b₀ b₁ a *
              ((1 + cStepW / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W) =
            Ck * (1 + cStepW / Real.log w) / B ^ 2 * killWt b₀ b₁ a * (cubicQ a Δ / y) -
              Ck / B ^ 2 * killWt b₀ b₁ a * (Δ * (R0 - W) ^ 2 / W) by ring]
        by_cases hlt : a + Δ + y < G - B
        · have he2_zero := evenMassTwo_eq_zero_of_lt hw1 a Δ hlt
          have hW_pos : 0 < W := by linarith only [hy1, hyW]
          have hdef_nn : 0 ≤ Ck / B ^ 2 * killWt b₀ b₁ a * (Δ * (R0 - W) ^ 2 / W) := by positivity
          linarith only [hdecomp, he2_zero, hK2_bound, hdef_nn]
        · push Not at hlt
          -- Since a + Δ + y ≥ G - B ≥ (9/10)*B and 10*b₁ ≤ B, we MUST be in the a ≥ (13/20)*b₁ branch, so killWt = 1!
          have hwt_eq1 : killWt b₀ b₁ a = 1 := by
            apply killWt_eq_one_of_ge hb1_pos
            have : (13 : ℝ) / 20 * b₁ ≤ a := by linarith
            exact this
          rw [hwt_eq1] at hK2_bound ⊢
          simp only [mul_one] at hK2_bound ⊢
          have hay_ge : (71 : ℝ) / 80 * B ≤ a + y := by linarith only [hlt, hG_lo, hΔ_le, hB]
          have hhi_le : (G - a - y) / 3 ≤ (97 : ℝ) / 240 * B := by linarith only [hay_ge, hG_hi]
          have hW_eq : W = (G - a - y) / 3 := by
            dsimp [W, V]
            have h1 : (G - a - y) / 3 ≤ a + y + Δ := by linarith only [hay_ge, hhi_le, hΔ_pos, hB]
            have h2 : (G - a - y) / 3 ≤ R0 := by linarith only [hR0_gt, hay_ge, hhi_le, hΔ_pos, hB]
            rw [min_eq_right h1, min_eq_left h2]
          have hR0W : B / 3 ≤ R0 - W := by linarith only [hR0_gt, hay_ge, hW_eq, hhi_le, hΔ_pos, hB]
          have hW_pos : 0 < W := by linarith only [hy1, hyW]
          have hdef_ge : (Ck / 9) * Δ / W ≤ Ck / B ^ 2 * (Δ * (R0 - W) ^ 2 / W) := by
            have hsq : B ^ 2 / 9 ≤ (R0 - W) ^ 2 := by nlinarith only [hR0W, hBpos]
            have h1 : (Ck / 9) * Δ / W = Ck / B ^ 2 * (Δ * (B ^ 2 / 9) / W) := by field_simp
            rw [h1]
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hCk_pos.le (sq_nonneg B))
            apply div_le_div_of_nonneg_right _ hW_pos.le
            exact mul_le_mul_of_nonneg_left hsq hΔ_pos.le
          have hmax_ge : 2 * W ≤ max y (G - a - Δ - y) := by
            have h1 : 3 * W = G - a - y := by rw [hW_eq]; ring
            have hW1 : 1 < W := hy1.trans hyW
            have h2 : 2 * W ≤ G - a - Δ - y := by linarith only [h1, hW1, hΔ_le]
            exact h2.trans (le_max_right _ _)
          have he2 := evenMassTwo_le G hw a hp
          have hcm0 : 0 ≤ CM := CM_pos.le
          have he2_le : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / (2 * W) :=
            he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith only [hW_pos]) hmax_ge)
          have hdom : (4 * CM + 4) * Δ / (2 * W) ≤ (Ck / 9) * Δ / W := by
            have h1 : (4 * CM + 4) * Δ / (2 * W) = ((4 * CM + 4) / 2) * (Δ / W) := by ring
            have h2 : (Ck / 9) * Δ / W = (Ck / 9) * (Δ / W) := by ring
            rw [h1, h2]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            unfold cInit at hCk_ge; linarith only [hCk_ge, CM_pos]
          linarith only [hdecomp, hK2_bound, hdef_ge, he2_le, hdom]
      · push Not at hyV
        have hsum_zero : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ k (a + y) Δ q = 0 := by
          apply Finset.sum_eq_zero; intro q hq
          have hqP := (mem_filter.mp hq).1
          have hpq := (mem_filter.mp hq).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
          have hy_lt_q : y < pExp w q := by
            unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
          have hV_le_q : V < pExp w q := hyV.trans_lt hy_lt_q
          have hout : G - 3 * pExp w q ≤ a + y ∨ a + y + Δ ≤ pExp w q := by
            dsimp [V] at hV_le_q
            rcases min_cases (a + y + Δ) ((G - a - y) / 3) with ⟨hmin, _⟩ | ⟨hmin, _⟩
            · rw [hmin] at hV_le_q; exact Or.inr hV_le_q.le
            · rw [hmin] at hV_le_q; exact Or.inl (by linarith)
          rw [nwOddMass_zero_of_out hw1 k (a + y) Δ hqP hout, mul_zero]
        rw [hsum_zero, add_zero] at hdecomp
        by_cases hlt : a + Δ + y < G - B
        · rw [evenMassTwo_eq_zero_of_lt hw1 a Δ hlt] at hdecomp
          have hstep_pos : 0 < 1 + cStepW / Real.log w := by have := cStepW_pos; positivity
          exact hdecomp.trans (by positivity)
        · push Not at hlt
          have hwt_eq1 : killWt b₀ b₁ a = 1 := killWt_eq_one_of_ge hb1_pos (by linarith)
          rw [hwt_eq1, mul_one]
          have ha_ge_half : B / 2 ≤ a := by linarith
          have hq_ge : Δ * (B ^ 2 / 4) ≤ cubicQ a Δ := by
            have h1 := cubicQ_ge_mul_sq (by linarith : 0 ≤ a) hΔ_pos.le
            have h2 : B ^ 2 / 4 ≤ a ^ 2 := by nlinarith
            nlinarith
          have he2 := evenMassTwo_le G hw a hp
          have hcm0 : 0 ≤ CM := CM_pos.le
          have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
            he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
          have hstep_ge1 : 1 ≤ 1 + cStepW / Real.log w := by
            have := cStepW_pos; linarith [div_nonneg this.le hlw.le]
          have hCk_succ : cInit ≤ Ck * (1 + cStepW / Real.log w) := by nlinarith
          have hrhs : (cInit / 4) * Δ / y ≤ Ck * (1 + cStepW / Real.log w) / B ^ 2 * (cubicQ a Δ / y) := by
            have h1 : (cInit / 4) * Δ / y = cInit / B ^ 2 * (Δ * (B ^ 2 / 4) / y) := by field_simp
            rw [h1]
            apply mul_le_mul (div_le_div_of_nonneg_right hCk_succ (sq_nonneg B))
              (div_le_div_of_nonneg_right hq_ge (by linarith)) (by positivity)
              (div_nonneg (mul_nonneg hCk_pos.le (by linarith)) (sq_nonneg B))
          have hcinit_eq : (cInit / 4) * Δ / y = (9 / 2 : ℝ) * ((4 * CM + 4) * Δ / y) := by unfold cInit; ring
          have hnn : 0 ≤ (4 * CM + 4) * Δ / y := by positivity
          linarith
    · -- Case B: a < (13/20)*b₁ AND 3*b₀ < a + y. Use killing gain to absorb killWt growth!
      push Not at hnogain
      obtain ⟨ha_lt_b1p, hay_gt_3b0⟩ := hnogain
      have he2_zero : evenMassTwo w z G a Δ p = 0 :=
        evenMassTwo_eq_zero_of_lt hw1 a Δ (by linarith)
      rw [he2_zero, zero_add] at hdecomp
      have hV_eq : V = a + y + Δ := min_eq_left (by linarith)
      let R0 : ℝ := Real.sqrt (cubicQ (a + y) Δ / Δ)
      have hQay_div : cubicQ (a + y) Δ / Δ = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
        rw [cubicQ_eq]; field_simp
      have hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
        dsimp [R0]; rw [Real.sq_sqrt (by rw [hQay_div]; positivity), hQay_div]
      have hR0_gt : a + y + Δ / 2 < R0 := by
        have h1 : (a + y + Δ / 2) ^ 2 < R0 ^ 2 := by rw [hR0_sq]; nlinarith only [hΔ_pos]
        have h2 : 0 ≤ R0 := Real.sqrt_nonneg _
        nlinarith only [h1, h2, ha74, hy1, hΔ_pos]
      have hR0_lt : R0 < a + y + Δ := by
        have h1 : R0 ^ 2 < (a + y + Δ) ^ 2 := by rw [hR0_sq]; nlinarith only [hΔ_pos, ha74, hy1]
        have h2 : 0 ≤ R0 := Real.sqrt_nonneg _
        nlinarith only [h1, h2, ha74, hy1, hΔ_pos]
      have hR0_pos : 0 < R0 := by linarith only [hR0_gt, ha74, hy1, hΔ_pos]
      have hyR0 : y < R0 := by linarith only [hR0_gt, ha74, hy1, hΔ_pos]
      have hyV : y < V := by rw [hV_eq]; linarith only [ha74, hy1, hΔ_pos]
      have hR0_pow_z : w ^ R0 ≤ z := by
        have hR0_le_B : R0 ≤ B := by linarith only [hR0_lt, ha_lt_b1p, hy_le_a, hb1_B, hΔ_le, hB]
        exact (Real.rpow_le_rpow_of_exponent_le hw1.le hR0_le_B).trans hB_pow_eq_z.le
      let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < a + y + Δ)
      let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < R0)
      let SK := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q < (17 : ℝ) / 20 * (a + y))
      have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
      have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ k (a + y) Δ q ≤
          Ck / B ^ 2 * killWt b₀ b₁ a * (
            (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
             Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
            ((1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) *
              (y * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) + ∑ q ∈ SW, (q : ℝ)⁻¹) -
             (1 : ℝ) / 20 * Δ * (a + y) * (∑ q ∈ SK, (q : ℝ)⁻¹)) +
            (2 * cDelta / Real.log w) * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))) := by
        have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ k (a + y) Δ q ≤
            Ck / B ^ 2 * killWt b₀ b₁ a * (
              (if y < pExp w q ∧ pExp w q < R0 then
                Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
              else 0) +
              ((if y < pExp w q ∧ pExp w q < R0 then
                (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * ((1 : ℝ) / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹)
              else 0) -
              (if y < pExp w q ∧ pExp w q < (17 : ℝ) / 20 * (a + y) then
                (1 : ℝ) / 20 * Δ * (a + y) * (q : ℝ)⁻¹
              else 0)) +
              (if y < pExp w q ∧ pExp w q < a + y + Δ then
                (2 * cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0)) := by
          intro q hq
          have hqP := (mem_filter.mp hq).1
          have hpq := (mem_filter.mp hq).2
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
          have hy_lt_q : y < pExp w q := by
            unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
          have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
          have ho := hOdd (a + y) (by linarith) q hqP
          refine (mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)).trans ?_
          have hiffV : (pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q) ↔
              (y < pExp w q ∧ pExp w q < a + y + Δ) := by
            constructor
            · rintro ⟨h1, _⟩; exact ⟨hy_lt_q, h1⟩
            · rintro ⟨_, h1⟩; exact ⟨h1, by linarith⟩
          by_cases hV : y < pExp w q ∧ pExp w q < a + y + Δ
          · rw [if_pos (hiffV.mpr hV), if_pos hV]
            have hqx := hV.2
            have hwt_ratio : killWt b₀ b₁ (a + y + pExp w q) ≤
                killWt b₀ b₁ a * (1 + (1 : ℝ) / 200 * ((y + pExp w q) / a)) := by
              rw [add_assoc]
              exact killWt_ratio_le hb0_1 hb1 (by linarith) (by linarith)
            have hwt_two : killWt b₀ b₁ (a + y + pExp w q) ≤ 2 * killWt b₀ b₁ a := by
              rw [add_assoc]
              exact killWt_le_two_mul hb0_1 hb1 (by linarith) (by linarith) (by linarith)
            have hwt_mono : killWt b₀ b₁ a ≤ killWt b₀ b₁ (a + y + pExp w q) :=
              killWt_mono hb1_pos (by linarith) (by linarith)
            -- Rewrite LHS by factoring Ck / B^2 and q⁻¹:
            have hlhs : (q : ℝ)⁻¹ * (Ck / B ^ 2 * killWt b₀ b₁ (a + y + pExp w q) *
                (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) -
                  (if 3 * b₀ ≤ a + y + pExp w q ∧ a + y + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ 17 / 20 * (a + y) then
                    (1 : ℝ) / 20 * Δ * (a + y) else 0) +
                  cDelta / Real.log w * (cubicQ (a + y) Δ / pExp w q))) =
                Ck / B ^ 2 * (
                  killWt b₀ b₁ (a + y + pExp w q) * ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q)) -
                  killWt b₀ b₁ (a + y + pExp w q) * ((q : ℝ)⁻¹ *
                    (if 3 * b₀ ≤ a + y + pExp w q ∧ a + y + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ 17 / 20 * (a + y) then
                      (1 : ℝ) / 20 * Δ * (a + y) else 0)) +
                  killWt b₀ b₁ (a + y + pExp w q) * ((cDelta / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q)))) := by ring
            rw [hlhs]
            have hrhs_eq : Ck / B ^ 2 * killWt b₀ b₁ a *
                ((if y < pExp w q ∧ pExp w q < R0 then
                    Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ)) else 0) +
                  ((if y < pExp w q ∧ pExp w q < R0 then
                    (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (1 / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹) else 0) -
                   (if y < pExp w q ∧ pExp w q < 17 / 20 * (a + y) then
                    (1 : ℝ) / 20 * Δ * (a + y) * (q : ℝ)⁻¹ else 0)) +
                  2 * cDelta / Real.log w * cubicQ (a + y) Δ * (1 / ((q : ℝ) * pExp w q))) =
                Ck / B ^ 2 * (
                  killWt b₀ b₁ a * ((if y < pExp w q ∧ pExp w q < R0 then
                    Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ)) else 0) +
                    (if y < pExp w q ∧ pExp w q < R0 then
                    (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (1 / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹) else 0)) -
                  killWt b₀ b₁ a * (if y < pExp w q ∧ pExp w q < 17 / 20 * (a + y) then
                    (1 : ℝ) / 20 * Δ * (a + y) * (q : ℝ)⁻¹ else 0) +
                  (2 * killWt b₀ b₁ a) * ((cDelta / Real.log w) * cubicQ (a + y) Δ * (1 / ((q : ℝ) * pExp w q)))) := by ring
            rw [hrhs_eq]
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hCk_pos.le (sq_nonneg B))
            -- Bound each of the 3 pieces!
            have hp3 : killWt b₀ b₁ (a + y + pExp w q) *
                (cDelta / Real.log w * cubicQ (a + y) Δ * (1 / ((q : ℝ) * pExp w q))) ≤
                (2 * killWt b₀ b₁ a) *
                (cDelta / Real.log w * cubicQ (a + y) Δ * (1 / ((q : ℝ) * pExp w q))) := by
              have hcD : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
              have hQnn : 0 ≤ cubicQ (a + y) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
              exact mul_le_mul_of_nonneg_right hwt_two (by positivity)
            have hp2 : killWt b₀ b₁ a * (if y < pExp w q ∧ pExp w q < 17 / 20 * (a + y) then
                  (1 : ℝ) / 20 * Δ * (a + y) * (q : ℝ)⁻¹ else 0) ≤
                killWt b₀ b₁ (a + y + pExp w q) * ((q : ℝ)⁻¹ *
                  (if 3 * b₀ ≤ a + y + pExp w q ∧ a + y + pExp w q ≤ 2 * b₁ ∧ pExp w q ≤ 17 / 20 * (a + y) then
                    (1 : ℝ) / 20 * Δ * (a + y) else 0)) := by
              by_cases hK : y < pExp w q ∧ pExp w q < 17 / 20 * (a + y)
              · rw [if_pos hK, if_pos ⟨by linarith, by linarith, hK.2.le⟩]
                have h1 : (q : ℝ)⁻¹ * ((1 : ℝ) / 20 * Δ * (a + y)) = (1 : ℝ) / 20 * Δ * (a + y) * (q : ℝ)⁻¹ := by ring
                rw [h1]
                exact mul_le_mul_of_nonneg_right hwt_mono (by positivity)
              · rw [if_neg hK, mul_zero]
                have : 0 ≤ killWt b₀ b₁ (a + y + pExp w q) := (killWt_pos hb0_1 hb1 _).le
                split_ifs <;> positivity
            have hp1 : killWt b₀ b₁ (a + y + pExp w q) *
                  ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q)) ≤
                killWt b₀ b₁ a *
                  ((if y < pExp w q ∧ pExp w q < R0 then
                    Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ)) else 0) +
                   (if y < pExp w q ∧ pExp w q < R0 then
                    (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (1 / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹) else 0)) := by
              by_cases hW : y < pExp w q ∧ pExp w q < R0
              · rw [if_pos hW, if_pos hW]
                have hpos_diff : 0 ≤ cubicQ (a + y) Δ / pExp w q - Δ * pExp w q := by
                  rw [hQay_eq, sub_nonneg, le_div_iff₀ (by linarith only [hq1])]
                  have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hW.2]
                  have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_right hpos_diff, hQay_eq]
                have hval_nn : 0 ≤ (q : ℝ)⁻¹ * (Δ * R0 ^ 2 / pExp w q - Δ * pExp w q) :=
                  mul_nonneg (by positivity) (by rw [← hQay_eq]; exact hpos_diff)
                have hstep1 := mul_le_mul_of_nonneg_right hwt_ratio hval_nn
                have hval_eq : (q : ℝ)⁻¹ * (Δ * R0 ^ 2 / pExp w q - Δ * pExp w q) =
                    Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ)) := by ring
                have hval_le : (q : ℝ)⁻¹ * (Δ * R0 ^ 2 / pExp w q - Δ * pExp w q) ≤
                    Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) := by
                  rw [hval_eq]
                  have hnn : 0 ≤ Δ * (pExp w q / (q : ℝ)) := by positivity
                  linarith only [hnn]
                have hlin : (1 + (1 : ℝ) / 200 * ((y + pExp w q) / a)) *
                      ((q : ℝ)⁻¹ * (Δ * R0 ^ 2 / pExp w q - Δ * pExp w q)) ≤
                    (Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))) +
                    (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (1 / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹) := by
                  have h2 : (1 : ℝ) / 200 * ((y + pExp w q) / a) *
                      ((q : ℝ)⁻¹ * (Δ * R0 ^ 2 / pExp w q - Δ * pExp w q)) ≤
                      (1 : ℝ) / 200 * ((y + pExp w q) / a) * (Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q))) :=
                    mul_le_mul_of_nonneg_left hval_le (by positivity)
                  have h3 : (1 : ℝ) / 200 * ((y + pExp w q) / a) * (Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q))) =
                      (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (1 / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹) := by
                    have hq0 : pExp w q ≠ 0 := by linarith only [hq1]
                    field_simp
                  rw [add_mul, one_mul]
                  rw [hval_eq] at h2 ⊢
                  linarith only [h2, h3]
                refine hstep1.trans ?_
                rw [mul_assoc]
                exact mul_le_mul_of_nonneg_left hlin hwt_a_pos.le
              · rw [if_neg hW, if_neg hW, add_zero, mul_zero]
                have hgeR : R0 ≤ pExp w q := by
                  by_contra hlt; push Not at hlt; exact hW ⟨hy_lt_q, hlt⟩
                have hle0 : cubicQ (a + y) Δ / pExp w q - Δ * pExp w q ≤ 0 := by
                  rw [hQay_eq, sub_nonpos, div_le_iff₀ (by linarith only [hq1])]
                  have hsq : R0 ^ 2 ≤ (pExp w q) ^ 2 := by nlinarith only [hR0_pos, hgeR]
                  have hmul := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul, show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_left hle0, mul_zero, mul_zero]
            linarith
          · rw [if_neg (mt hiffV.mp hV), if_neg hV]
            have hnW : ¬ (y < pExp w q ∧ pExp w q < R0) := fun h => hV ⟨h.1, h.2.trans hR0_lt⟩
            have hnK : ¬ (y < pExp w q ∧ pExp w q < 17 / 20 * (a + y)) := fun h => hV ⟨h.1, by linarith⟩
            rw [if_neg hnW, if_neg hnW, if_neg hnK]; simp
        have hsum1 := Finset.sum_le_sum hq_step
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum1
        have hSW_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < R0) = SW := by
          ext q; simp only [SW, mem_filter]
          constructor
          · rintro ⟨⟨hqP, _⟩, hyq, hqR⟩; exact ⟨hqP, hyq, hqR⟩
          · rintro ⟨hqP, hyq, hqR⟩
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
            have hpq : p < q := by
              unfold y pExp at hyq
              exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
            exact ⟨⟨hqP, hpq⟩, hyq, hqR⟩
        have hSK_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < 17 / 20 * (a + y)) = SK := by
          ext q; simp only [SK, mem_filter]
          constructor
          · rintro ⟨⟨hqP, _⟩, hyq, hqK⟩; exact ⟨hqP, hyq, hqK⟩
          · rintro ⟨hqP, hyq, hqK⟩
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
            have hpq : p < q := by
              unfold y pExp at hyq
              exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
            exact ⟨⟨hqP, hpq⟩, hyq, hqK⟩
        have hSV_set : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q < a + y + Δ) = SV := by
          ext q; simp only [SV, mem_filter]
          constructor
          · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
          · rintro ⟨hqP, hyq, hqV⟩
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
            have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
            have hpq : p < q := by
              unfold y pExp at hyq
              exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
            exact ⟨⟨hqP, hpq⟩, hyq, hqV⟩
        have hS1 : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < R0 then
              Δ * R0 ^ 2 * (1 / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ)) else 0) =
            Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (∑ q ∈ SW, pExp w q / (q : ℝ)) := by
          rw [← Finset.sum_filter, hSW_set, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hS2 : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < R0 then
              (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (1 / ((q : ℝ) * pExp w q)) + (q : ℝ)⁻¹) else 0) =
            (1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) * (y * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) + ∑ q ∈ SW, (q : ℝ)⁻¹) := by
          rw [← Finset.sum_filter, hSW_set, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hS3 : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < 17 / 20 * (a + y) then
              (1 : ℝ) / 20 * Δ * (a + y) * (q : ℝ)⁻¹ else 0) =
            (1 : ℝ) / 20 * Δ * (a + y) * ∑ q ∈ SK, (q : ℝ)⁻¹ := by
          rw [← Finset.sum_filter, hSK_set, ← Finset.mul_sum]
        have hS4 : ∑ q ∈ (primeSet w z).filter (p < ·),
            (if y < pExp w q ∧ pExp w q < a + y + Δ then
              (2 * cDelta / Real.log w) * cubicQ (a + y) Δ * (1 / ((q : ℝ) * pExp w q)) else 0) =
            (2 * cDelta / Real.log w) * cubicQ (a + y) Δ * ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) := by
          rw [← Finset.sum_filter, hSV_set, ← Finset.mul_sum]
        rw [hS1, hS2, hS3, hS4] at hsum1
        exact hsum1
      have hlg := nw_loss_le_gain hw hz hlw_nw hb0 hb1 hb1_B hy1 hact.1 ha_lt_b1p hay_gt_3b0 hR0_sq hR0_pos
      have hm1 : ∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
          (1 / y - 1 / R0) + cA / (y ^ 2 * Real.log w) := by
        unfold pExp cA
        exact sum_inv_p_mul_e_le hw hy1.le hyR0 SW (fun q hq => by
          obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
          exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
      have hm2 : (R0 - y) - (2 * CM + 1) / Real.log w ≤ ∑ q ∈ SW, pExp w q / (q : ℝ) :=
        sum_e_div_p_ge hw hy1.le hyR0 hR0_pow_z
      have hm3 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
        have h1 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
            (1 / y - 1 / (a + y + Δ)) + cA / (y ^ 2 * Real.log w) := by
          unfold pExp cA
          exact sum_inv_p_mul_e_le hw hy1.le (by linarith) SV (fun q hq => by
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi.le⟩)
        have h2 : cA / (y ^ 2 * Real.log w) ≤ 1 / y := by
          have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
          rw [div_le_div_iff₀ (by positivity) (by linarith only [hy1])]
          have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
          nlinarith only [hlw_cA, hy2, hy1, hlw, hcA_nn]
        have h3 : 0 ≤ 1 / (a + y + Δ) := by positivity
        linarith only [h1, h2, h3, show (1 : ℝ) / y + 1 / y = 2 / y by ring]
      have hR0y : Δ * (R0 - y) ^ 2 ≤ cubicQ a Δ := by
        have h1 : Δ * (R0 - y) ^ 2 = Δ * R0 ^ 2 - 2 * Δ * y * R0 + Δ * y ^ 2 := by ring
        have h2 : Δ * R0 ^ 2 - 2 * Δ * y * (a + y + Δ / 2) + Δ * y ^ 2 = cubicQ a Δ := by
          rw [hR0_sq, cubicQ_eq]; ring
        have hmul := mul_le_mul_of_nonneg_left hR0_gt.le
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hy1] : 0 ≤ y))
        linarith only [h1, h2, hmul]
      have hmain_id : Δ * R0 ^ 2 * (1 / y - 1 / R0) - Δ * (R0 - y) = Δ * (R0 - y) ^ 2 / y := by
        have hy0 : y ≠ 0 := by linarith only [hy1]
        have hR00 : R0 ≠ 0 := hR0_pos.ne'
        field_simp
      have herr1 : Δ * R0 ^ 2 * (cA / (y ^ 2 * Real.log w)) ≤
          (4 * cA / Real.log w) * (cubicQ a Δ / y) := by
        have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
        rw [← hQay_eq]
        have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
        have h1 : cA / (y ^ 2 * Real.log w) ≤ cA / (y * Real.log w) :=
          div_le_div_of_nonneg_left hcA_nn (by positivity) (mul_le_mul_of_nonneg_right hy2 hlw.le)
        calc cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w))
            ≤ (4 * cubicQ a Δ) * (cA / (y * Real.log w)) :=
              mul_le_mul hQ4 h1 (by positivity) (mul_nonneg (by norm_num) hQa_nn)
          _ = (4 * cA / Real.log w) * (cubicQ a Δ / y) := by ring
      have herr2 : Δ * ((2 * CM + 1) / Real.log w) ≤
          ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) := by
        have hcm_nn : 0 ≤ (2 * CM + 1) / Real.log w := div_nonneg (by linarith only [CM_pos]) hlw.le
        linarith only [mul_le_mul_of_nonneg_left hΔ_le_Q hcm_nn]
      have herr3 : (2 * cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
          (16 * cDelta / Real.log w) * (cubicQ a Δ / y) := by
        have hcD_nn : 0 ≤ 2 * cDelta / Real.log w := div_nonneg (by unfold cDelta cA; linarith only [CM_pos]) hlw.le
        calc (2 * cDelta / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
            ≤ (2 * cDelta / Real.log w) * (4 * cubicQ a Δ) * (2 / y) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hQ4 hcD_nn) hm3
                (Finset.sum_nonneg (fun q hq => by
                  have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                (mul_nonneg hcD_nn (mul_nonneg (by norm_num) hQa_nn))
          _ = (16 * cDelta / Real.log w) * (cubicQ a Δ / y) := by ring
      have hstep_sum : (4 * cA / Real.log w) * (cubicQ a Δ / y) +
          ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
          (16 * cDelta / Real.log w) * (cubicQ a Δ / y) =
          (cStepW / Real.log w) * (cubicQ a Δ / y) := by unfold cStepW; ring
      have h1 := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ Δ * R0 ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hm2 hΔ_pos.le
      have h3 : Δ * (R0 - y) ^ 2 / y ≤ cubicQ a Δ / y :=
        div_le_div_of_nonneg_right hR0y (by linarith only [hy1])
      rw [mul_add] at h1
      have hinner : (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
          Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
          ((1 : ℝ) / 200 * (Δ * R0 ^ 2 / a) *
            (y * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) + ∑ q ∈ SW, (q : ℝ)⁻¹) -
           (1 : ℝ) / 20 * Δ * (a + y) * (∑ q ∈ SK, (q : ℝ)⁻¹)) +
          (2 * cDelta / Real.log w) * cubicQ (a + y) Δ *
            (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
          (1 + cStepW / Real.log w) * (cubicQ a Δ / y) := by
        linarith only [h1, h2, h3, hmain_id, herr1, herr2, herr3, hstep_sum, hlg,
          show (1 + cStepW / Real.log w) * (cubicQ a Δ / y) =
            cubicQ a Δ / y + (cStepW / Real.log w) * (cubicQ a Δ / y) by ring]
      have hfinal := (hdecomp.trans hOdd_sum).trans (mul_le_mul_of_nonneg_left hinner
        (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg B)) hwt_a_pos.le))
      linarith only [hfinal, show Ck / B ^ 2 * killWt b₀ b₁ a * ((1 + cStepW / Real.log w) * (cubicQ a Δ / y)) =
        Ck * (1 + cStepW / Real.log w) / B ^ 2 * killWt b₀ b₁ a * (cubicQ a Δ / y) by ring]
  · rw [if_neg hact, mul_zero]
    have hout : G - 2 * y ≤ a ∨ a + Δ < 2 * y := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [nwEvenMass_zero_of_out hw1 (k + 1) a Δ hp hout]

lemma nwEvenMass_barrier_le {w z G b₀ b₁ : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_nw : max (max 4 (cA + 1)) (100 * (4 * CM + 4)) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hb0 : 1000 * (2 * CM + 1) ≤ b₀) (hb1 : 10 * b₀ ≤ b₁)
    (hb1_B : 10 * b₁ ≤ Real.log z / Real.log w)
    (m : ℕ) (hm : 1 ≤ m) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      nwEvenMass w z G b₀ b₁ m a Δ p ≤
        cInit * (1 + cStepW / Real.log w) ^ (m - 1) / B ^ 2 * killWt b₀ b₁ a *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro B Δ
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := ((le_max_left _ _).trans (le_max_left _ _)).trans hlw_nw
  have hlw_ge : max 4 (cA + 1) ≤ Real.log w := (le_max_left _ _).trans hlw_nw
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hb0_1 : 2 ≤ b₀ := by linarith [CM_pos]
  have hb1_pos : 0 < b₁ := by linarith
  have hstep_ge1 : 1 ≤ 1 + cStepW / Real.log w := by
    have := cStepW_pos; linarith [div_nonneg this.le hlw.le]
  induction m, hm using Nat.le_induction with
  | base =>
    intro a ha p hp
    simp only [Nat.sub_self, pow_zero, mul_one]
    have hle_two : nwEvenMass w z G b₀ b₁ 1 a Δ p ≤ evenMassTwo w z G a Δ p := by
      have h1 := nwEvenMass_le_evenMass w z G b₀ b₁ 1 a Δ p
      have heq_two : evenMass w z G 1 a Δ p = evenMassTwo w z G a Δ p := by
        unfold evenMass evenMassTwo; congr 1
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext d; simp only [mem_filter]
        constructor
        · rintro ⟨hd, _, h2, hle, hrest⟩; exact ⟨hd, by omega, hrest⟩
        · rintro ⟨hd, hc2, hrest⟩; exact ⟨hd, by rw [hc2]; exact even_two, by omega, by omega, hrest⟩
      rwa [heq_two] at h1
    by_cases hact : 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p
    · rw [if_pos hact]
      let y := pExp w p
      have hy1 : 1 < y := (mem_primeSet_spec hw1 hp).2.2.2.1
      have ha_nn : 0 ≤ a := by linarith
      by_cases hlt : a + Δ + y < G - B
      · have h0 := evenMassTwo_eq_zero_of_lt hw1 a Δ hlt
        rw [h0] at hle_two
        have hq : 0 ≤ cubicQ a Δ := cubicQ_nonneg ha_nn hΔ_pos.le
        have hwt := (killWt_pos hb0_1 hb1 a).le
        have := cInit_pos
        exact hle_two.trans (by positivity)
      · push Not at hlt
        have ha_ge_half : B / 2 ≤ a := by linarith
        have hwt_eq1 : killWt b₀ b₁ a = 1 := killWt_eq_one_of_ge hb1_pos (by linarith)
        rw [hwt_eq1, mul_one]
        have hq_ge : Δ * (B ^ 2 / 4) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq ha_nn hΔ_pos.le
          have h2 : B ^ 2 / 4 ≤ a ^ 2 := by nlinarith
          nlinarith
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
        have hrhs : (cInit / 4) * Δ / y ≤ cInit / B ^ 2 * (cubicQ a Δ / y) := by
          have h1 : (cInit / 4) * Δ / y = cInit / B ^ 2 * (Δ * (B ^ 2 / 4) / y) := by field_simp
          rw [h1]
          apply mul_le_mul_of_nonneg_left _ (div_nonneg cInit_pos.le (sq_nonneg B))
          exact div_le_div_of_nonneg_right hq_ge (by linarith)
        have hcinit_eq : (cInit / 4) * Δ / y = (9 / 2 : ℝ) * ((4 * CM + 4) * Δ / y) := by unfold cInit; ring
        have hnn : 0 ≤ (4 * CM + 4) * Δ / y := by positivity
        linarith
    · rw [if_neg hact, mul_zero]
      have hout : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p := by
        by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
      rw [nwEvenMass_zero_of_out hw1 1 a Δ hp hout]
  | succ k hk ih =>
    let Ck : ℝ := cInit * (1 + cStepW / Real.log w) ^ (k - 1)
    have hCk_ge : cInit ≤ Ck := by
      dsimp [Ck]
      have hpow : 1 ≤ (1 + cStepW / Real.log w) ^ (k - 1) := one_le_pow₀ hstep_ge1
      nlinarith [cInit_pos]
    have hCk_pos : 0 < Ck := cInit_pos.trans_le hCk_ge
    have hOdd := nwOddMass_step_of_even hw hz hlw_ge hB hb0 hb1 (by linarith) hCk_pos k ih
    have hEven := nwEvenMass_step_of_odd hw hz hlw_nw hB hG_lo hG_hi hb0 hb1 hb1_B hCk_ge k hOdd
    intro a ha p hp
    have hpow_eq : cInit * (1 + cStepW / Real.log w) ^ (k + 1 - 1) =
        Ck * (1 + cStepW / Real.log w) := by
      dsimp [Ck]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_eq]
    exact hEven a ha p hp

noncomputable def cSlabW : ℝ := 4 * (1 + cDelta) * cInit * Real.exp (22 * cStepW)

lemma cSlabW_pos : 0 < cSlabW := by
  unfold cSlabW cDelta cA
  have := cInit_pos; have := Real.exp_pos (22 * cStepW); have := CM_pos; positivity

set_option maxHeartbeats 800000 in
lemma nowin_defect_mass_le {w z G k b₀ b₁ : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_nw : max (max 4 (cA + 1)) (100 * (4 * CM + 4)) ≤ Real.log w)
    (hB : max 20 (2 * k) ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ (21 : ℝ) / 10 * (Real.log z / Real.log w))
    (hk : 3 ≤ k)
    (hb0 : max (1000 * (2 * CM + 1)) (2 * k + 2) ≤ b₀)
    (hb1 : 10 * b₀ ≤ b₁)
    (hb1_B : 10 * b₁ ≤ Real.log z / Real.log w) :
    let B := Real.log z / Real.log w
    let M := ⌈11 * Real.log B⌉₊
    B ^ 2 * ∑ u ∈ (admTree w z G).filter (fun u =>
        gapOf w G u ≤ k ∧ 2 ≤ u.card ∧ u.card ≤ 2 * M ∧ avoidWin w G b₀ b₁ u), (prodR u)⁻¹ ≤
      ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) * cSlabW * ((k + 1) ^ 3 / 3) := by
  intro B M
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := ((le_max_left _ _).trans (le_max_left _ _)).trans hlw_nw
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_right _ _).trans (le_max_left _ _)).trans hlw_nw
  have hlw_ge : max 4 (cA + 1) ≤ Real.log w := (le_max_left _ _).trans hlw_nw
  let Δ : ℝ := 1 / Real.log w
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hB20 : 20 ≤ B := (le_max_left _ _).trans hB
  have hBpos : 0 < B := by linarith
  have hb0_cm : 1000 * (2 * CM + 1) ≤ b₀ := (le_max_left _ _).trans hb0
  have hb0_k : 2 * k + 2 ≤ b₀ := (le_max_right _ _).trans hb0
  have hb0_1 : 2 ≤ b₀ := by linarith
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB20)
    rwa [Real.log_exp] at this
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := by linarith [Nat.le_ceil (11 * Real.log B)]
    exact_mod_cast this.le
  have hM_le : (M : ℝ) - 1 ≤ 22 * Real.log w := by
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ 11 * Real.log B by linarith)
    linarith
  let CM_val : ℝ := cInit * (1 + cStepW / Real.log w) ^ (M - 1)
  have hCM_le : CM_val ≤ cInit * Real.exp (22 * cStepW) := by
    dsimp [CM_val]
    apply mul_le_mul_of_nonneg_left _ cInit_pos.le
    have h1 : (1 + cStepW / Real.log w) ^ (M - 1) ≤ Real.exp (((M - 1 : ℕ) : ℝ) * (cStepW / Real.log w)) := by
      rw [Real.exp_nat_mul]
      have hcS := cStepW_pos.le
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (cStepW / Real.log w)]) (M - 1)
    have h2 : ((M - 1 : ℕ) : ℝ) * (cStepW / Real.log w) ≤ 22 * cStepW := by
      rw [Nat.cast_sub hM1, Nat.cast_one]
      have : ((M : ℝ) - 1) * (cStepW / Real.log w) ≤ (22 * Real.log w) * (cStepW / Real.log w) :=
        mul_le_mul_of_nonneg_right hM_le (div_nonneg cStepW_pos.le hlw.le)
      have heq : (22 * Real.log w) * (cStepW / Real.log w) = 22 * cStepW := by field_simp
      linarith
    exact h1.trans (Real.exp_le_exp.mpr h2)
  have hCM_pos : 0 < CM_val := by
    dsimp [CM_val]; have := cInit_pos; have := cStepW_pos; positivity
  let fl : ℝ := ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200)
  have hfl_pos : 0 < fl := by
    dsimp [fl]; apply Real.rpow_pos_of_pos; apply div_pos <;> linarith
  have hbar := nwEvenMass_barrier_le hw hz0 hlw_nw hB20 hG_lo hG_hi hb0_cm hb1 hb1_B M hM1
  have hOdd := nwOddMass_step_of_even hw hz0 hlw_ge hB20 hb0_cm hb1 (by linarith) hCM_pos M hbar
  have hsum_pe_le2 : ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
    have h1 := sum_inv_p_mul_e_le hw (le_refl (1 : ℝ)) (by linarith : (1 : ℝ) < B) (primeSet w z)
      (fun p hp => by
        have hs := mem_primeSet_spec hw1 hp
        exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩)
    unfold pExp
    have h2 : (8 * CM + 4) / (1 ^ 2 * Real.log w) ≤ 1 := by
      rw [one_pow, one_mul, div_le_one hlw]; unfold cA at hlw_cA; linarith
    have h3 : 0 ≤ 1 / B := by positivity
    linarith
  have hslab : ∀ a : ℝ, 2 - Δ ≤ a → a ≤ k + 1 →
      ∑ d ∈ (admTree w z G).filter (fun d =>
        2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d),
        (prodR d)⁻¹ ≤ fl * cSlabW / B ^ 2 * cubicQ a Δ := by
    intro a ha ha_hi
    let S_all := (admTree w z G).filter (fun d =>
      2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d)
    let S_ev := S_all.filter (fun d => Even d.card)
    let S_od := S_all.filter (fun d => ¬ Even d.card)
    have hsplit : ∑ d ∈ S_all, (prodR d)⁻¹ = (∑ d ∈ S_ev, (prodR d)⁻¹) + ∑ d ∈ S_od, (prodR d)⁻¹ :=
      (Finset.sum_filter_add_sum_filter_not S_all (fun d => Even d.card) (fun d => (prodR d)⁻¹)).symm
    change ∑ d ∈ S_all, (prodR d)⁻¹ ≤ _
    rw [hsplit]
    have hev_le : ∑ d ∈ S_ev, (prodR d)⁻¹ ≤
        ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ M a Δ p := by
      have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ M a Δ p =
          ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
            Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
            (∃ hne : d.Nonempty, d.min' hne = p) ∧
            a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d), (prodR d)⁻¹ := by
        apply Finset.sum_congr rfl; intro p hp
        unfold nwEvenMass
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hrhs]
      have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
          Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d)) := by
        intro p₁ _ p₂ _ hne_p; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
        obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
        obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
        exact hne_p (hm₁.symm.trans hm₂)
      rw [← Finset.sum_biUnion hpw]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
      intro d hd
      obtain ⟨hdSall, hev⟩ := mem_filter.mp hd
      obtain ⟨hdT, h2, hhi, hga, hgb, hav⟩ := mem_filter.mp hdSall
      have hne : d.Nonempty := Finset.card_pos.mp (by omega)
      have hsub' : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      exact mem_biUnion.mpr ⟨d.min' hne, hsub' (Finset.min'_mem d hne),
        mem_filter.mpr ⟨hdT, hev, h2, hhi, ⟨hne, rfl⟩, hga, hgb, hav⟩⟩
    have hod_le : ∑ d ∈ S_od, (prodR d)⁻¹ ≤
        ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ M a Δ p := by
      have hrhs : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ M a Δ p =
          ∑ p ∈ primeSet w z, ∑ d ∈ (admTree w z G).filter (fun d =>
            ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
            (∃ hne : d.Nonempty, d.min' hne = p) ∧
            a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d), (prodR d)⁻¹ := by
        apply Finset.sum_congr rfl; intro p hp
        unfold nwOddMass
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hrhs]
      have hpw : (primeSet w z : Set ℕ).PairwiseDisjoint (fun p => (admTree w z G).filter (fun d =>
          ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧
          a < gapOf w G d ∧ gapOf w G d ≤ a + Δ ∧ avoidWin w G b₀ b₁ d)) := by
        intro p₁ _ p₂ _ hne_p; rw [Function.onFun, Finset.disjoint_left]; intro d h1 h2
        obtain ⟨hne₁, hm₁⟩ := (mem_filter.mp h1).2.2.2.2.1
        obtain ⟨hne₂, hm₂⟩ := (mem_filter.mp h2).2.2.2.2.1
        exact hne_p (hm₁.symm.trans hm₂)
      rw [← Finset.sum_biUnion hpw]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold prodR; positivity)
      intro d hd
      obtain ⟨hdSall, hodd⟩ := mem_filter.mp hd
      obtain ⟨hdT, h2, hhi, hga, hgb, hav⟩ := mem_filter.mp hdSall
      have h3 : 3 ≤ d.card := by rw [Nat.even_iff] at hodd; omega
      have hne : d.Nonempty := Finset.card_pos.mp (by omega)
      have hsub' : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
      exact mem_biUnion.mpr ⟨d.min' hne, hsub' (Finset.min'_mem d hne),
        mem_filter.mpr ⟨hdT, hodd, h3, by omega, ⟨hne, rfl⟩, hga, hgb, hav⟩⟩
    have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hwt_a : killWt b₀ b₁ a = fl :=
      killWt_eq_floor_of_le hb0_1 hb1 (by linarith) (by linarith)
    have hev_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ M a Δ p ≤
        2 * fl * CM_val / B ^ 2 * cubicQ a Δ := by
      calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwEvenMass w z G b₀ b₁ M a Δ p
          ≤ ∑ p ∈ primeSet w z, fl * CM_val / B ^ 2 * cubicQ a Δ * ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
            apply Finset.sum_le_sum; intro p hp
            have h1 := hbar a ha p hp
            rw [hwt_a] at h1
            refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
            split_ifs
            · apply le_of_eq; dsimp [CM_val]; ring
            · rw [mul_zero, mul_zero]
              have := (mem_primeSet_spec hw1 hp).2.2.2.1; positivity
        _ = fl * CM_val / B ^ 2 * cubicQ a Δ * ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
            rw [← Finset.mul_sum]
        _ ≤ fl * CM_val / B ^ 2 * cubicQ a Δ * 2 := mul_le_mul_of_nonneg_left hsum_pe_le2 (by positivity)
        _ = 2 * fl * CM_val / B ^ 2 * cubicQ a Δ := by ring
    have hod_final : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ M a Δ p ≤
        2 * (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ := by
      have hcD_nn : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
      have h_each : ∀ p ∈ primeSet w z,
          nwOddMass w z G b₀ b₁ M a Δ p ≤ (1 + cDelta) * fl * CM_val / B ^ 2 * (cubicQ a Δ / pExp w p) := by
        intro p hp
        have hp1 : 1 < pExp w p := (mem_primeSet_spec hw1 hp).2.2.2.1
        have ha_nn : 0 ≤ a := by linarith
        have h1 := hOdd a ha p hp
        refine h1.trans ?_
        by_cases hact : pExp w p < a + Δ ∧ a < G - 3 * pExp w p
        · rw [if_pos hact]
          have hwt_ap : killWt b₀ b₁ (a + pExp w p) = fl :=
            killWt_eq_floor_of_le hb0_1 hb1 (by linarith) (by linarith)
          rw [hwt_ap]
          have hmax : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) ≤ cubicQ a Δ / pExp w p := by
            apply max_le (div_nonneg hQ_nn (by linarith))
            have : 0 ≤ Δ * pExp w p := by positivity
            linarith
          have hsub_nn : 0 ≤ (if 3 * b₀ ≤ a + pExp w p ∧ a + pExp w p ≤ 2 * b₁ ∧ pExp w p ≤ 17 / 20 * a then
              (1 : ℝ) / 20 * Δ * a else 0) := by split_ifs <;> positivity
          have hcD_div : cDelta / Real.log w ≤ cDelta := div_le_self hcD_nn (by linarith)
          have h2 : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) -
              (if 3 * b₀ ≤ a + pExp w p ∧ a + pExp w p ≤ 2 * b₁ ∧ pExp w p ≤ 17 / 20 * a then
                (1 : ℝ) / 20 * Δ * a else 0) +
              (cDelta / Real.log w) * (cubicQ a Δ / pExp w p) ≤
              (1 + cDelta) * (cubicQ a Δ / pExp w p) := by
            have h3 : (cDelta / Real.log w) * (cubicQ a Δ / pExp w p) ≤
                cDelta * (cubicQ a Δ / pExp w p) :=
              mul_le_mul_of_nonneg_right hcD_div (div_nonneg hQ_nn (by linarith))
            linarith
          have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_nonneg hCM_pos.le (sq_nonneg B)) hfl_pos.le)
          linarith [h4, show CM_val / B ^ 2 * fl * ((1 + cDelta) * (cubicQ a Δ / pExp w p)) =
            (1 + cDelta) * fl * CM_val / B ^ 2 * (cubicQ a Δ / pExp w p) by ring]
        · rw [if_neg hact, mul_zero]
          positivity
      calc ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * nwOddMass w z G b₀ b₁ M a Δ p
          ≤ ∑ p ∈ primeSet w z, (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ *
              ((1 : ℝ) / ((p : ℝ) * pExp w p)) := by
            apply Finset.sum_le_sum; intro p hp
            exact (mul_le_mul_of_nonneg_left (h_each p hp) (by positivity)).trans_eq (by ring)
        _ = (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ *
              ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by rw [← Finset.mul_sum]
        _ ≤ (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ * 2 :=
            mul_le_mul_of_nonneg_left hsum_pe_le2 (by positivity)
        _ = 2 * (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ := by ring
    have htot : 2 * fl * CM_val / B ^ 2 * cubicQ a Δ +
        2 * (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ ≤
        fl * cSlabW / B ^ 2 * cubicQ a Δ := by
      have hcD : 0 ≤ cDelta := by unfold cDelta cA; linarith [CM_pos]
      have h1 : 2 * CM_val + 2 * (1 + cDelta) * CM_val ≤ cSlabW := by
        unfold cSlabW; nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ fl * cubicQ a Δ / B ^ 2 by positivity)
      linarith [h2,
        show (2 * CM_val + 2 * (1 + cDelta) * CM_val) * (fl * cubicQ a Δ / B ^ 2) =
          2 * fl * CM_val / B ^ 2 * cubicQ a Δ + 2 * (1 + cDelta) * fl * CM_val / B ^ 2 * cubicQ a Δ by ring,
        show cSlabW * (fl * cubicQ a Δ / B ^ 2) = fl * cSlabW / B ^ 2 * cubicQ a Δ by ring]
    linarith only [hev_le, hod_le, hev_final, hod_final, htot]
  -- Sum slabs from a₀ = 2 - Δ to k.
  let a₀ : ℝ := 2 - Δ
  let N : ℕ := ⌈(k - a₀) / Δ⌉₊
  have hN_le : a₀ + (N : ℝ) * Δ ≤ k + 1 := by
    have hka₀ : 0 ≤ k - a₀ := by dsimp [a₀]; linarith
    have h1 : (N : ℝ) < (k - a₀) / Δ + 1 := Nat.ceil_lt_add_one (div_nonneg hka₀ hΔ_pos.le)
    have h2 : (N : ℝ) * Δ < ((k - a₀) / Δ + 1) * Δ := mul_lt_mul_of_pos_right h1 hΔ_pos
    have h3 : ((k - a₀) / Δ + 1) * Δ = k - a₀ + Δ := by field_simp
    linarith
  let slab : ℕ → Finset (Finset ℕ) := fun i =>
    (admTree w z G).filter (fun d =>
      2 ≤ d.card ∧ d.card ≤ 2 * M ∧
      a₀ + (i : ℝ) * Δ < gapOf w G d ∧ gapOf w G d ≤ a₀ + (i : ℝ) * Δ + Δ ∧ avoidWin w G b₀ b₁ d)
  let Target := (admTree w z G).filter (fun u =>
    gapOf w G u ≤ k ∧ 2 ≤ u.card ∧ u.card ≤ 2 * M ∧ avoidWin w G b₀ b₁ u)
  have hsub : Target ⊆ (Finset.range N).biUnion slab := by
    intro d hd
    obtain ⟨hdT, hgk, h2, hhi, hav⟩ := mem_filter.mp hd
    have hg2 : 2 ≤ gapOf w G d := admTree_gap_ge_two hw1 hB20 hG_lo hdT
    have hdiff_pos : 0 < (gapOf w G d - a₀) / Δ := div_pos (by dsimp [a₀]; linarith) hΔ_pos
    let idx := ⌈(gapOf w G d - a₀) / Δ⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈(gapOf w G d - a₀) / Δ⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0; have := Nat.ceil_eq_zero.mp h0; linarith)
    have hidx_lt : idx < N := by
      have hle : ⌈(gapOf w G d - a₀) / Δ⌉₊ ≤ N :=
        Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hΔ_pos.le)
      omega
    have hidx_cast : (idx : ℝ) = (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1 := by
      dsimp [idx]; rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hlo : a₀ + (idx : ℝ) * Δ < gapOf w G d := by
      rw [hidx_cast]
      have h1 : ((⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) - 1) * Δ < (gapOf w G d - a₀) / Δ * Δ :=
        mul_lt_mul_of_pos_right (by linarith [Nat.ceil_lt_add_one hdiff_pos.le]) hΔ_pos
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1; linarith
    have hhi' : gapOf w G d ≤ a₀ + (idx : ℝ) * Δ + Δ := by
      rw [hidx_cast]
      have h1 : (gapOf w G d - a₀) / Δ * Δ ≤ (⌈(gapOf w G d - a₀) / Δ⌉₊ : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hΔ_pos.le
      rw [div_mul_cancel₀ _ hΔ_pos.ne'] at h1; linarith
    exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, mem_filter.mpr ⟨hdT, h2, hhi, hlo, hhi', hav⟩⟩
  have hsum_le : ∑ u ∈ Target, (prodR u)⁻¹ ≤ fl * cSlabW / B ^ 2 * ((k + 1) ^ 3 / 3) := by
    calc ∑ u ∈ Target, (prodR u)⁻¹
        ≤ ∑ u ∈ (Finset.range N).biUnion slab, (prodR u)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, ∑ u ∈ slab i, (prodR u)⁻¹ :=
          sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, fl * cSlabW / B ^ 2 * cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          apply Finset.sum_le_sum; intro i hi
          have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_range.mp hi).le
          have ha_i : 2 - Δ ≤ a₀ + (i : ℝ) * Δ := by
            dsimp [a₀]
            have hnn : 0 ≤ (i : ℝ) * Δ := by positivity
            linarith
          have ha_i_hi : a₀ + (i : ℝ) * Δ ≤ k + 1 := by
            have := mul_le_mul_of_nonneg_right hiN hΔ_pos.le; linarith
          exact hslab (a₀ + (i : ℝ) * Δ) ha_i ha_i_hi
      _ = fl * cSlabW / B ^ 2 * ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          rw [← Finset.mul_sum]
      _ = fl * cSlabW / B ^ 2 * (((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3) := by
          rw [sum_cubicQ_range]
      _ ≤ fl * cSlabW / B ^ 2 * ((k + 1) ^ 3 / 3) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg hfl_pos.le cSlabW_pos.le) (sq_nonneg B))
          have ha₀_nn : 0 ≤ a₀ := by dsimp [a₀]; linarith
          have hpow : (a₀ + (N : ℝ) * Δ) ^ 3 ≤ (k + 1) ^ 3 := pow_le_pow_left₀ (by positivity) hN_le 3
          have ha₀3 : 0 ≤ a₀ ^ 3 := by positivity
          linarith only [hpow, ha₀3]
  have hB2 := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg B)
  have heq : B ^ 2 * (fl * cSlabW / B ^ 2 * ((k + 1) ^ 3 / 3)) = fl * cSlabW * ((k + 1) ^ 3 / 3) := by
    have hBne : B ≠ 0 := by linarith
    field_simp
  exact hB2.trans_eq heq

end RegWin.NoWin

namespace RegWin.Main
open Filter Finset Real RegWin.Mertens RegWin.TreeMass RegWin.Margin RegWin.Dup RegWin.NoWin
open scoped Classical

private lemma log_le_rpow_div_self {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 : Real.log (L ^ p) ≤ L ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

private lemma prime_interval (a b : ℕ) : Nat.primesLE b \ Nat.primesLE a =
    (Finset.Icc (a + 1) b).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp]
  omega

private lemma bin_geometry {w z x : ℝ} (hw : 4 ≤ w) (hwz : w < z) (hx0 : 0 < x) :
    let M := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
    let δl := Real.log (z / w) / (M : ℝ)
    let lo := fun i : ℕ => w * Real.exp ((i : ℝ) * δl)
    let lab := fun p : ℕ => min (M - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
    let rep := fun p : ℕ => 1 + ((lab p : ℝ) + 1) * δl / Real.log w
    0 < δl ∧ δl ≤ x ∧
    ∀ p ∈ primeSet w z,
      lo (lab p) < (p : ℝ) ∧ (p : ℝ) ≤ lo (lab p + 1) ∧
      pExp w p ≤ rep p ∧ rep p < pExp w p + δl / Real.log w := by
  intro M δl lo lab rep
  have hw0 : 0 < w := by linarith
  have hw1 : 1 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlogzw : 0 < Real.log (z / w) := Real.log_pos ((one_lt_div hw0).mpr hwz)
  have hlog1x : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hlog1x_le : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
    linarith
  have hM_pos : 1 ≤ M := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    have : 0 < Real.log (z / w) / Real.log (1 + x) := div_pos hlogzw hlog1x
    linarith
  have hMr_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hδl_pos : 0 < δl := div_pos hlogzw hMr_pos
  have hδl_le : δl ≤ x := by
    have hM_ge : Real.log (z / w) / Real.log (1 + x) ≤ (M : ℝ) := Nat.le_ceil _
    have h1 : δl ≤ Real.log (1 + x) := by
      dsimp [δl]
      rw [div_le_iff₀ hMr_pos]
      have h2 := (div_le_iff₀ hlog1x).mp hM_ge
      linarith
    exact h1.trans hlog1x_le
  refine ⟨hδl_pos, hδl_le, ?_⟩
  intro p hp
  have hp_spec := mem_primeSet_spec hw1 hp
  have hwp : w < (p : ℝ) := hp_spec.2.1
  have hpz : (p : ℝ) ≤ z := hp_spec.2.2.1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogpw_pos : 0 < Real.log ((p : ℝ) / w) := Real.log_pos ((one_lt_div hw0).mpr hwp)
  have ht_pos : 0 < Real.log ((p : ℝ) / w) / δl := div_pos hlogpw_pos hδl_pos
  let c_idx : ℕ := ⌈Real.log ((p : ℝ) / w) / δl⌉₊
  have hc_pos : 1 ≤ c_idx := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h0
    have := Nat.ceil_eq_zero.mp h0
    linarith
  have hlab_lt : (lab p : ℝ) < Real.log ((p : ℝ) / w) / δl := by
    have hle_nat : lab p ≤ c_idx - 1 := Nat.min_le_right _ _
    have hle_r : (lab p : ℝ) ≤ ((c_idx - 1 : ℕ) : ℝ) := by exact_mod_cast hle_nat
    rw [Nat.cast_sub hc_pos, Nat.cast_one] at hle_r
    have hlt := Nat.ceil_lt_add_one ht_pos.le
    dsimp [c_idx] at hle_r; linarith
  have hlo_lt : lo (lab p) < (p : ℝ) := by
    dsimp [lo]
    have h1 : (lab p : ℝ) * δl < Real.log ((p : ℝ) / w) := (lt_div_iff₀ hδl_pos).mp hlab_lt
    have h2 : w * Real.exp ((lab p : ℝ) * δl) < w * Real.exp (Real.log ((p : ℝ) / w)) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) hw0
    rw [Real.exp_log (div_pos hp_pos hw0), mul_div_cancel₀ _ hw0.ne'] at h2
    exact h2
  have hle_hi : (p : ℝ) ≤ lo (lab p + 1) := by
    dsimp [lo]
    by_cases hcase : c_idx - 1 ≤ M - 1
    · have hlab_eq : lab p = c_idx - 1 := min_eq_right hcase
      have hlab1 : lab p + 1 = c_idx := by omega
      rw [hlab1]
      have h1 : Real.log ((p : ℝ) / w) ≤ (c_idx : ℝ) * δl :=
        (div_le_iff₀ hδl_pos).mp (Nat.le_ceil _)
      have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hw0.le
      rwa [Real.exp_log (div_pos hp_pos hw0), mul_div_cancel₀ _ hw0.ne'] at h2
    · push Not at hcase
      have hlab_eq : lab p = M - 1 := min_eq_left hcase.le
      have hlab1 : lab p + 1 = M := by omega
      rw [hlab1]
      have hMδ : (M : ℝ) * δl = Real.log (z / w) := by
        dsimp [δl]; field_simp
      rw [hMδ, Real.exp_log (div_pos hz0 hw0), mul_div_cancel₀ _ hw0.ne']
      exact hpz
  have hlog_lo : Real.log (lo (lab p)) = Real.log w + (lab p : ℝ) * δl := by
    dsimp [lo]; rw [Real.log_mul hw0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog_hi : Real.log (lo (lab p + 1)) = Real.log w + ((lab p : ℝ) + 1) * δl := by
    dsimp [lo]; rw [Real.log_mul hw0.ne' (Real.exp_pos _).ne', Real.log_exp]; push_cast; ring
  have hpe_le_rep : pExp w p ≤ rep p := by
    have h1 := Real.log_le_log hp_pos hle_hi
    rw [hlog_hi] at h1
    unfold pExp; dsimp [rep]
    have h2 := div_le_div_of_nonneg_right h1 hlw.le
    have h3 : (Real.log w + ((lab p : ℝ) + 1) * δl) / Real.log w =
        1 + ((lab p : ℝ) + 1) * δl / Real.log w := by field_simp
    linarith
  have hrep_lt : rep p < pExp w p + δl / Real.log w := by
    have h1 := Real.log_lt_log (by dsimp [lo]; positivity) hlo_lt
    rw [hlog_lo] at h1
    unfold pExp; dsimp [rep]
    have h2 := div_lt_div_of_pos_right h1 hlw
    have h3 : (Real.log w + (lab p : ℝ) * δl) / Real.log w =
        1 + (lab p : ℝ) * δl / Real.log w := by field_simp
    have h4 : 1 + ((lab p : ℝ) + 1) * δl / Real.log w =
        (1 + (lab p : ℝ) * δl / Real.log w) + δl / Real.log w := by ring
    linarith
  exact ⟨hlo_lt, hle_hi, hpe_le_rep, hrep_lt⟩

private lemma scale_bounds_of_large {W₀ B₀ z : ℝ} (hW0 : 16 ≤ W₀) (hB0 : 60 ≤ B₀)
    (hz : Real.exp (max (max 12 ((64 : ℝ) ^ 4)) (max ((64 * W₀) ^ 2) ((2 * B₀) ^ 2))) ≤ z) :
    let L := Real.log z
    let Y := ⌊z ^ 2 / L ^ 2⌋₊
    let w := L / (Real.log L) ^ 2
    let B := L / Real.log w
    let G := Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100
    4 ≤ z ∧ (0 : ℝ) < (Y : ℝ) ∧ W₀ ≤ w ∧ B₀ ≤ B ∧
    Real.log B ≤ 2 * Real.log w ∧ w ≤ B ∧ w < z ∧
    (19 : ℝ) / 10 * B ≤ G ∧ G ≤ (21 : ℝ) / 10 * B := by
  intro L Y w B G
  set L₀ : ℝ := max (max 12 ((64 : ℝ) ^ 4)) (max ((64 * W₀) ^ 2) ((2 * B₀) ^ 2))
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos L₀) hz
    rwa [Real.log_exp] at h1
  have hL12 : 12 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hL64 : (64 : ℝ) ^ 4 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hLW0 : (64 * W₀) ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hLB0 : (2 * B₀) ^ 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_pos : 0 < L := by linarith only [hL12]
  have hL1 : 1 ≤ L := by linarith only [hL12]
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos L₀) hz
  have hz_ge_poly : 2 * L ^ 2 ≤ z := by
    have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [Real.exp_log hz_pos] at hsum
    have hL3 : 2 * L ^ 2 ≤ L ^ 3 / 6 := by nlinarith only [hL12]
    have hnn : 0 ≤ 1 + L + L ^ 2 / 2 := by positivity
    linarith only [hsum, hL3, hnn]
  have hz4 : 4 ≤ z := by nlinarith only [hz_ge_poly, hL12]
  have hz2L2_ge2 : 2 ≤ z ^ 2 / L ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]
    nlinarith only [hz_ge_poly, hL12, hz4]
  have hY_lo : (1 / 2 : ℝ) * (z ^ 2 / L ^ 2) ≤ (Y : ℝ) := by
    have h1 : z ^ 2 / L ^ 2 - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _
    linarith only [h1, hz2L2_ge2]
  have hY_hi : (Y : ℝ) ≤ z ^ 2 / L ^ 2 := Nat.floor_le (by positivity)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith only [hY_lo, hz2L2_ge2]
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9, hL12]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlogL_pos : 0 < Real.log L := by linarith only [hlogL_ge1]
  have hlogL_le_rpow8 : Real.log L ≤ 8 * L ^ ((1 : ℝ) / 8) := by
    have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 8)
    linarith only [h, show L ^ ((1 : ℝ) / 8) / ((1 : ℝ) / 8) = 8 * L ^ ((1 : ℝ) / 8) by ring]
  have hw_ge_rpow : L ^ ((3 : ℝ) / 4) / 64 ≤ w := by
    dsimp [w]
    have hsq : (Real.log L) ^ 2 ≤ 64 * L ^ ((1 : ℝ) / 4) := by
      have h1 : (Real.log L) ^ 2 ≤ (8 * L ^ ((1 : ℝ) / 8)) ^ 2 :=
        pow_le_pow_left₀ hlogL_pos.le hlogL_le_rpow8 2
      have h2 : (8 * L ^ ((1 : ℝ) / 8)) ^ 2 = 64 * (L ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      have h3 : (L ^ ((1 : ℝ) / 8)) ^ 2 = L ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; norm_num
      linarith only [h1, h2, h3]
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlogL_pos)]
    have hmul : L ^ ((3 : ℝ) / 4) * (64 * L ^ ((1 : ℝ) / 4)) = 64 * L := by
      have : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
      linarith only [this, show L ^ ((3 : ℝ) / 4) * (64 * L ^ ((1 : ℝ) / 4)) =
        64 * (L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) by ring]
    have hstep := mul_le_mul_of_nonneg_left hsq (Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 4)).le
    linarith only [hmul, hstep]
  have hw_ge_W0 : W₀ ≤ w := by
    have h1 : 64 * W₀ ≤ L ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc 64 * W₀ = Real.sqrt ((64 * W₀) ^ 2) := (Real.sqrt_sq (by linarith only [hW0])).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLW0
    have h2 : L ^ ((1 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith only [h1, h2, hw_ge_rpow]
  have hw1 : 1 < w := by linarith only [hw_ge_W0, hW0]
  have hlw_pos : 0 < Real.log w := Real.log_pos hw1
  have hlw_le_logL : Real.log w ≤ Real.log L := by
    apply Real.log_le_log (by linarith only [hw1])
    dsimp [w]; exact div_le_self hL_pos.le (by nlinarith only [hlogL_ge1])
  have hhalf_logL_le_lw : (1 / 2 : ℝ) * Real.log L ≤ Real.log w := by
    have h1 : Real.log (L ^ ((3 : ℝ) / 4) / 64) ≤ Real.log w :=
      Real.log_le_log (by positivity) hw_ge_rpow
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL_pos] at h1
    have h2 : 4 * Real.log 64 ≤ Real.log L := by
      have := Real.log_le_log (by positivity) hL64
      rw [Real.log_pow] at this; push_cast at this; linarith only [this]
    linarith only [h1, h2]
  have hB_ge_B0 : B₀ ≤ B := by
    have hlogL_le_half : Real.log L ≤ 2 * L ^ ((1 : ℝ) / 2) := by
      have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
      linarith only [h, show L ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * L ^ ((1 : ℝ) / 2) by ring]
    have h1 : 2 * B₀ ≤ L ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc 2 * B₀ = Real.sqrt ((2 * B₀) ^ 2) := (Real.sqrt_sq (by linarith only [hB0])).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLB0
    dsimp [B]; rw [le_div_iff₀ hlw_pos]
    have hsq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h2 : B₀ * Real.log w ≤ B₀ * (2 * L ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hlw_le_logL.trans hlogL_le_half) (by linarith only [hB0])
    have hrp : 0 < L ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hL_pos _
    nlinarith only [h1, h2, hsq, hrp]
  have hB_pos : 0 < B := by linarith only [hB_ge_B0, hB0]
  have hlw1 : 1 ≤ Real.log w := by
    have h1 : Real.exp 1 ≤ w := by linarith [Real.exp_one_lt_d9, hw_ge_W0, hW0]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlogB_le : Real.log B ≤ 2 * Real.log w := by
    have hB_le_L : B ≤ L := by dsimp [B]; exact div_le_self hL_pos.le hlw1
    have h1 := Real.log_le_log hB_pos hB_le_L
    linarith only [h1, hhalf_logL_le_lw]
  have hw_le_B : w ≤ B := by
    dsimp [w, B]
    apply div_le_div_of_nonneg_left hL_pos.le hlw_pos
    have : Real.log L ≤ (Real.log L) ^ 2 := by nlinarith only [hlogL_ge1]
    linarith only [hlw_le_logL, this]
  have hw_lt_z : w < z := by
    have hw_le_L : w ≤ L := by dsimp [w]; exact div_le_self hL_pos.le (by nlinarith only [hlogL_ge1])
    nlinarith only [hw_le_L, hz_ge_poly, hL12]
  have hG_hi : G ≤ (21 : ℝ) / 10 * B := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (z ^ 2 / L ^ 2) := Real.log_le_log hY_pos hY_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (Y : ℝ) / Real.log w ≤ 2 * B - 2 * (Real.log L / Real.log w) := by
      rw [show 2 * B - 2 * (Real.log L / Real.log w) = (2 * L - 2 * Real.log L) / Real.log w by dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h1 hlw_pos.le
    have h3 : 1 ≤ Real.log L / Real.log w := (one_le_div hlw_pos).mpr hlw_le_logL
    dsimp [G]; linarith only [h2, h3, hB_pos]
  have hG_lo : (19 : ℝ) / 10 * B ≤ G := by
    have h1 : Real.log ((1 / 2 : ℝ) * (z ^ 2 / L ^ 2)) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by positivity) hY_lo
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hlog2_le : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith only [hL12])
    have h2 : 2 * L - 3 * Real.log L ≤ Real.log (Y : ℝ) := by linarith only [h1, hlog2_le]
    have h3 : 2 * B - 3 * (Real.log L / Real.log w) ≤ Real.log (Y : ℝ) / Real.log w := by
      rw [show 2 * B - 3 * (Real.log L / Real.log w) = (2 * L - 3 * Real.log L) / Real.log w by dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h2 hlw_pos.le
    have h4 : Real.log L / Real.log w ≤ 2 := by rw [div_le_iff₀ hlw_pos]; linarith only [hhalf_logL_le_lw]
    dsimp [G]; linarith only [h3, h4, hB_ge_B0, hB0]
  exact ⟨hz4, hY_pos, hw_ge_W0, hB_ge_B0, hlogB_le, hw_le_B, hw_lt_z, hG_lo, hG_hi⟩

set_option maxHeartbeats 800000 in
theorem main_result :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k δ C x₀ hk3 hδ0 hC0 hx0
  let c : ℝ := 22
  have hc1 : 1 ≤ c := by dsimp [c]; norm_num
  have hc_pos : 0 < c := by dsimp [c]; norm_num
  have hcMarg_pos : 0 < cMarg k := cMarg_pos k hk3
  let x : ℝ := min (min 1 x₀) (min (1 / (20 * c)) (δ / (8 * 20 * c * cMarg k)))
  have hx_pos : 0 < x := by
    dsimp [x]; exact lt_min (lt_min zero_lt_one hx0) (lt_min (by positivity) (by positivity))
  have hx_le_min : x ≤ min 1 x₀ := min_le_left _ _
  have hx_le1 : x ≤ 1 := hx_le_min.trans (min_le_left _ _)
  have h20cx : 20 * c * x ≤ 1 := by
    have h1 : x ≤ 1 / (20 * c) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ (show 0 < 20 * c by positivity)).mp h1
    linarith only [h2]
  have h2cx : 2 * c * x ≤ 1 := by nlinarith only [h20cx, hc_pos, hx_pos]
  have hmarg_x : cMarg k * (20 * c * x) ≤ δ / 8 := by
    have h1 : x ≤ δ / (8 * 20 * c * cMarg k) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (le_div_iff₀ (show 0 < 8 * 20 * c * cMarg k by positivity)).mp h1
    linarith only [h2]
  let Tρ : ℝ := 4 * cSlabW * ((k + 1) ^ 3 / 3) / δ + 1
  have hTρ_pos : 0 < Tρ := by dsimp [Tρ]; have := cSlabW_pos; positivity
  let ρ : ℝ := max 25 (12 * Tρ ^ 200)
  have hρ25 : 25 ≤ ρ := le_max_left _ _
  have hρ10 : 10 < ρ := by linarith only [hρ25]
  have hρ_T : 12 * Tρ ^ 200 ≤ ρ := le_max_right _ _
  refine ⟨c, x, ρ, hc1, hx_pos, hx_le_min, h2cx, hρ10, ?_⟩
  intro K hK
  let lwMin1 : ℝ := max (max 4 (cA + 1)) (100 * (4 * CM + 4))
  let lwMin2 : ℝ := max (16 * cMarg k / δ)
    (Real.sqrt (max (max (1000 * (2 * CM + 1)) (2 * k + 2)) (max (C + 1) 400) / ((201 : ℝ) / 100 * K)) +
     Real.sqrt (100 / K) + 1)
  let lwMin : ℝ := max lwMin1 lwMin2
  let Smin : ℝ := max 16 (4 * cDupTot * ((k + 1) ^ 3 / 3) / δ + 1)
  let W₀ : ℝ := max (max (Real.exp lwMin) (Smin ^ 4)) ((512 * ρ * K + 1) ^ 8)
  let B₀ : ℝ := max (max 60 (2 * k)) (8 / δ)
  have hSmin16 : 16 ≤ Smin := le_max_left _ _
  have hW0_16 : 16 ≤ W₀ := by
    have h1 : (16 : ℝ) ≤ 16 ^ 4 := by norm_num
    have h2 : (16 : ℝ) ^ 4 ≤ Smin ^ 4 := pow_le_pow_left₀ (by norm_num) hSmin16 4
    exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hB0_60 : 60 ≤ B₀ := (le_max_left _ _).trans (le_max_left _ _)
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp (max (max 12 ((64 : ℝ) ^ 4)) (max ((64 * W₀) ^ 2) ((2 * B₀) ^ 2))), fun z hz => ?_⟩
  dsimp only
  rw [prime_interval]
  set L : ℝ := Real.log z
  set Y : ℕ := ⌊z ^ 2 / L ^ 2⌋₊
  set w : ℝ := L / (Real.log L) ^ 2
  set B : ℝ := L / Real.log w
  set P : Finset ℕ := (Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime
  set D : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (p : ℝ)
  set g : Finset ℕ → ℝ := fun s => Real.log ((Y : ℝ) / D s) / Real.log w + 2 - 1 / 100
  set e : ℕ → ℝ := fun p => Real.log (p : ℝ) / Real.log w
  set T : Finset (Finset ℕ) := P.powerset.filter fun s => ∀ p ∈ s,
    Even (s.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) ≤ g (s.filter (p ≤ ·))
  set Mbin : ℕ := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
  set δl : ℝ := Real.log (z / w) / (Mbin : ℝ)
  set lo : ℕ → ℝ := fun i => w * Real.exp ((i : ℝ) * δl)
  set lab : ℕ → ℕ := fun p => min (Mbin - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
  set rep : ℕ → ℝ := fun p => 1 + ((lab p : ℝ) + 1) * δl / Real.log w
  set gr : Finset ℕ → ℝ := fun s => Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100 - ∑ p ∈ s, rep p
  set search : ℕ → Prop := fun p => Real.exp (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ lo (lab p)
  set reg : Finset ℕ → Prop := fun u => (u.card : ℝ) ≤ c * Real.log B ∧
    (∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·))) ∧
    ∀ p ∈ u, search p → (u.filter (fun q => lab q = lab p)).card = 1
  set front : Finset ℕ → Prop := fun u => u.Nonempty ∧ Even u.card ∧ (u.card : ℝ) ≤ c * Real.log B ∧
    (∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2 * rep p) (rep p + 2) + 6 * c * x ≤ gr (u.filter (p ≤ ·))) ∧
    (∀ m ∈ u, (∀ q ∈ u, m ≤ q) → 2 * K * (Real.log w) ^ 2 ≤ rep m ∧ rep m ≤ 2 * ρ * K * (Real.log w) ^ 2 ∧
      206 / 100 ≤ gr u / rep m ∧ gr u / rep m ≤ 216 / 100)
  set win : Finset ℕ → Prop := fun u => ∃ m ∈ u, let v := u.filter (m ≤ ·)
    front v ∧ (∀ p ∈ v, C < e p) ∧ ∀ p ∈ u, search p → p ∈ v
  set G : ℝ := Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100
  obtain ⟨hz4, hY_pos, hw_ge_W0, hB_ge_B0, hlogB_le, hw_le_B, hw_lt_z, hG_lo, hG_hi⟩ :=
    scale_bounds_of_large hW0_16 hB0_60 hz
  change (0 : ℝ) < (Y : ℝ) at hY_pos
  change W₀ ≤ w at hw_ge_W0
  change B₀ ≤ B at hB_ge_B0
  change Real.log B ≤ 2 * Real.log w at hlogB_le
  change w ≤ B at hw_le_B
  change w < z at hw_lt_z
  change (19 : ℝ) / 10 * B ≤ G at hG_lo
  change G ≤ (21 : ℝ) / 10 * B at hG_hi
  have hw_ge_exp : Real.exp lwMin ≤ w := ((le_max_left _ _).trans (le_max_left _ _)).trans hw_ge_W0
  have hw_ge_Smin4 : Smin ^ 4 ≤ w := ((le_max_right _ _).trans (le_max_left _ _)).trans hw_ge_W0
  have hw_ge_b1 : (512 * ρ * K + 1) ^ 8 ≤ w := (le_max_right _ _).trans hw_ge_W0
  have hw4 : 4 ≤ w := by linarith only [hw_ge_W0, hW0_16]
  have hw1 : 1 < w := by linarith only [hw4]
  have hw_pos : 0 < w := by linarith only [hw4]
  have hlw_ge_min : lwMin ≤ Real.log w := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos lwMin) hw_ge_exp
  have hlw_nw : max (max 4 (cA + 1)) (100 * (4 * CM + 4)) ≤ Real.log w :=
    (le_max_left _ _).trans hlw_ge_min
  have hlw_ge' : max 4 (cA + 1) ≤ Real.log w := (le_max_left _ _).trans hlw_nw
  have hlw_cm : 4 * CM + 2 ≤ Real.log w := by
    have := (le_max_right 4 (cA + 1)).trans hlw_ge'; unfold cA at this; linarith only [this, CM_pos]
  have hlw_pos : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge'
  have hB60 : 60 ≤ B := hB0_60.trans hB_ge_B0
  have hB20 : 20 ≤ B := by linarith only [hB60]
  have hB2k : 2 * k ≤ B := ((le_max_right _ _).trans (le_max_left _ _)).trans hB_ge_B0
  have hB_δ : 8 / δ ≤ B := (le_max_right _ _).trans hB_ge_B0
  have hB_pos : 0 < B := by linarith only [hB20]
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [h1, h2, Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB20)
    rwa [Real.log_exp] at this
  have hg_eq : ∀ s ⊆ P, g s = gapOf w G s := by
    intro s hs
    have hdp : ∀ p ∈ s, p.Prime := fun p hp => (mem_filter.mp (hs hp)).2
    have hD_pos : 0 < D s := Finset.prod_pos fun p hp => by exact_mod_cast (hdp p hp).pos
    have hlogD : Real.log (D s) = ∑ p ∈ s, Real.log (p : ℝ) := by
      dsimp [D]; exact Real.log_prod fun p hp => by exact_mod_cast (hdp p hp).pos.ne'
    dsimp [g, G]; unfold gapOf pExp
    rw [Real.log_div hY_pos.ne' hD_pos.ne', hlogD, sub_div, Finset.sum_div]; ring
  have hT_eq : T = admTree w z G := by
    ext s; simp only [T, admTree, primeSet, P, mem_filter, mem_powerset]
    refine and_congr_right fun hs => forall₂_congr fun p _ => ?_
    have hAsub : s.filter (p ≤ ·) ⊆ P := (Finset.filter_subset _ _).trans hs
    rw [hg_eq _ hAsub]; rfl
  obtain ⟨hδl_pos, hδl_le_x, hbin_p⟩ := bin_geometry hw4 hw_lt_z hx_pos
  change 0 < δl at hδl_pos
  change δl ≤ x at hδl_le_x
  change ∀ p ∈ primeSet w z, lo (lab p) < (p : ℝ) ∧ (p : ℝ) ≤ lo (lab p + 1) ∧
    pExp w p ≤ rep p ∧ rep p < pExp w p + δl / Real.log w at hbin_p
  let S : ℝ := w ^ ((1 : ℝ) / 4)
  have hS_ge_Smin : Smin ≤ S := by
    dsimp [S]
    have h1 := Real.rpow_le_rpow (by positivity) hw_ge_Smin4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (Smin ^ 4) ^ ((1 : ℝ) / 4) = Smin := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith only [hSmin16])]; norm_num
    linarith only [h1, h2]
  have hS16 : 16 ≤ S := hSmin16.trans hS_ge_Smin
  have hS4 : 4 ≤ S := by linarith only [hS16]
  let b₀ : ℝ := (201 : ℝ) / 100 * K * (Real.log w) ^ 2
  let b₁ : ℝ := (199 : ℝ) / 100 * ρ * K * (Real.log w) ^ 2
  have hlw_ge2 : lwMin2 ≤ Real.log w := (le_max_right _ _).trans hlw_ge_min
  have hlw_marg : 16 * cMarg k / δ ≤ Real.log w := (le_max_left _ _).trans hlw_ge2
  have hlw_b0 : Real.sqrt (max (max (1000 * (2 * CM + 1)) (2 * k + 2)) (max (C + 1) 400) / ((201 : ℝ) / 100 * K)) +
      Real.sqrt (100 / K) + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge2
  have hb0_big : max (max (1000 * (2 * CM + 1)) (2 * k + 2)) (max (C + 1) 400) ≤ b₀ := by
    set R := max (max (1000 * (2 * CM + 1)) (2 * k + 2)) (max (C + 1) 400)
    have hR_nn : 0 ≤ R := le_trans (by norm_num : (0 : ℝ) ≤ 400) ((le_max_right _ _).trans (le_max_right _ _))
    have h1 : Real.sqrt (R / ((201 : ℝ) / 100 * K)) ≤ Real.log w := by
      have := Real.sqrt_nonneg (100 / K); linarith only [hlw_b0, this]
    have h2 : R / ((201 : ℝ) / 100 * K) ≤ (Real.log w) ^ 2 := by
      calc R / ((201 : ℝ) / 100 * K) = (Real.sqrt (R / ((201 : ℝ) / 100 * K))) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hR_nn (by positivity))).symm
        _ ≤ (Real.log w) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h3 := (div_le_iff₀ (show 0 < (201 : ℝ) / 100 * K by positivity)).mp h2
    dsimp [b₀]; linarith only [h3]
  have hb0_nw : max (1000 * (2 * CM + 1)) (2 * k + 2) ≤ b₀ := (le_max_left _ _).trans hb0_big
  have hb0_C : C + 1 ≤ b₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hb0_big
  have hb0_400 : 400 ≤ b₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hb0_big
  have hKlw2_ge100 : 100 ≤ K * (Real.log w) ^ 2 := by
    have h1 : Real.sqrt (100 / K) ≤ Real.log w := by
      have := Real.sqrt_nonneg (max (max (1000 * (2 * CM + 1)) (2 * k + 2)) (max (C + 1) 400) / ((201 : ℝ) / 100 * K))
      linarith only [hlw_b0, this]
    have h2 : 100 / K ≤ (Real.log w) ^ 2 := by
      calc 100 / K = (Real.sqrt (100 / K)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.log w) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have h3 := (div_le_iff₀ hK).mp h2
    linarith only [h3]
  have hb1_lt_S : b₁ < S := by
    have hlw_16 : Real.log w ≤ 16 * w ^ ((1 : ℝ) / 16) := by
      have h := log_le_rpow_div_self hw_pos (by norm_num : (0 : ℝ) < 1 / 16)
      linarith only [h, show w ^ ((1 : ℝ) / 16) / ((1 : ℝ) / 16) = 16 * w ^ ((1 : ℝ) / 16) by ring]
    have hlw2_le : (Real.log w) ^ 2 ≤ 256 * w ^ ((1 : ℝ) / 8) := by
      have h1 := pow_le_pow_left₀ hlw_pos.le hlw_16 2
      have h2 : (16 * w ^ ((1 : ℝ) / 16)) ^ 2 = 256 * (w ^ ((1 : ℝ) / 16)) ^ 2 := by ring
      have h3 : (w ^ ((1 : ℝ) / 16)) ^ 2 = w ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hw_pos.le]; congr 1; norm_num
      linarith only [h1, h2, h3]
    have hw8_ge : 512 * ρ * K + 1 ≤ w ^ ((1 : ℝ) / 8) := by
      have h1 := Real.rpow_le_rpow (by positivity) hw_ge_b1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have h2 : ((512 * ρ * K + 1) ^ 8) ^ ((1 : ℝ) / 8) = 512 * ρ * K + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      linarith only [h1, h2]
    have hprod : w ^ ((1 : ℝ) / 8) * w ^ ((1 : ℝ) / 8) = S := by
      dsimp [S]; rw [← Real.rpow_add hw_pos]; norm_num
    have hw8_pos : 0 < w ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hw_pos _
    have h1 : b₁ ≤ 512 * ρ * K * w ^ ((1 : ℝ) / 8) := by
      dsimp [b₁]
      have hmul := mul_le_mul_of_nonneg_left hlw2_le (show 0 ≤ (199 : ℝ) / 100 * ρ * K by positivity)
      have hcoef : (199 : ℝ) / 100 * ρ * K * (256 * w ^ ((1 : ℝ) / 8)) ≤ 512 * ρ * K * w ^ ((1 : ℝ) / 8) := by
        have hnn : 0 ≤ ρ * K * w ^ ((1 : ℝ) / 8) := by positivity
        linarith only [mul_le_mul_of_nonneg_right (by norm_num : (199 : ℝ) / 100 * 256 ≤ 512) hnn,
          show (199 : ℝ) / 100 * ρ * K * (256 * w ^ ((1 : ℝ) / 8)) = ((199 : ℝ) / 100 * 256) * (ρ * K * w ^ ((1 : ℝ) / 8)) by ring,
          show 512 * ρ * K * w ^ ((1 : ℝ) / 8) = 512 * (ρ * K * w ^ ((1 : ℝ) / 8)) by ring]
      linarith only [hmul, hcoef]
    have h2 : 512 * ρ * K * w ^ ((1 : ℝ) / 8) < (512 * ρ * K + 1) * w ^ ((1 : ℝ) / 8) := by
      nlinarith only [hw8_pos]
    have h3 : (512 * ρ * K + 1) * w ^ ((1 : ℝ) / 8) ≤ w ^ ((1 : ℝ) / 8) * w ^ ((1 : ℝ) / 8) :=
      mul_le_mul_of_nonneg_right hw8_ge hw8_pos.le
    linarith only [h1, h2, h3, hprod]
  have hb1_lo : 10 * b₀ ≤ b₁ := by
    dsimp [b₀, b₁]
    have hnn : 0 ≤ K * (Real.log w) ^ 2 := by positivity
    have hcoef : (2010 : ℝ) / 100 ≤ (199 : ℝ) / 100 * ρ := by linarith only [hρ25]
    have hmul := mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hmul, show 10 * ((201 : ℝ) / 100 * K * (Real.log w) ^ 2) = (2010 : ℝ) / 100 * (K * (Real.log w) ^ 2) by ring,
      show (199 : ℝ) / 100 * ρ * K * (Real.log w) ^ 2 = ((199 : ℝ) / 100 * ρ) * (K * (Real.log w) ^ 2) by ring]
  have hb1_B : 10 * b₁ ≤ B := by
    have hS3 : 10 * S ≤ w := by
      have hpow : S * S * S * S = w := by
        dsimp [S]
        have h1 : w ^ ((1 : ℝ) / 4) * w ^ ((1 : ℝ) / 4) = w ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_add hw_pos]; norm_num
        have h2 : w ^ ((1 : ℝ) / 2) * w ^ ((1 : ℝ) / 2) = w := by
          rw [← Real.rpow_add hw_pos]; norm_num
        calc S * S * S * S = (w ^ ((1 : ℝ) / 4) * w ^ ((1 : ℝ) / 4)) *
              (w ^ ((1 : ℝ) / 4) * w ^ ((1 : ℝ) / 4)) := by dsimp [S]; ring
          _ = w ^ ((1 : ℝ) / 2) * w ^ ((1 : ℝ) / 2) := by rw [h1]
          _ = w := h2
      have hS2 : 16 * 16 ≤ S * S := by nlinarith only [hS16]
      have hS3' : 10 * S ≤ S * S * S * S := by nlinarith only [hS16, hS2]
      linarith only [hS3', hpow]
    linarith only [hb1_lt_S, hS3, hw_le_B]
  -- Combinatorial decomposition of bad histories into the 4 defect sets.
  let Mcard : ℕ := ⌈11 * Real.log B⌉₊
  let B1 := (primeSet w z).powerset.filter (fun u => 2 * ⌈10 * Real.log B⌉₊ ≤ u.card)
  let B2 := (admTree w z G).filter (fun u =>
    gapOf w G u ≤ k ∧ u.card ≤ 2 * Mcard ∧
    ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
      gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + 20 * c * x)
  let B3 := (admTree w z G).filter (fun u =>
    gapOf w G u ≤ k ∧ 2 ≤ u.card ∧ u.card ≤ 2 * Mcard ∧ hasCloseHigh w S (1 / Real.log w) u)
  let B4 := (admTree w z G).filter (fun u =>
    gapOf w G u ≤ k ∧ 2 ≤ u.card ∧ u.card ≤ 2 * Mcard ∧ avoidWin w G b₀ b₁ u)
  have hsub_4 : T.filter (fun u => g u ≤ k ∧ ¬ (reg u ∧ win u)) ⊆ (B1 ∪ B2) ∪ (B3 ∪ B4) := by
    intro u hu
    obtain ⟨huT, hgk, hbad⟩ := mem_filter.mp hu
    have hu_adm : u ∈ admTree w z G := hT_eq ▸ huT
    have hu_sub : u ⊆ P := mem_powerset.mp (mem_filter.mp huT).1
    have hgk' : gapOf w G u ≤ k := by rwa [← hg_eq u hu_sub]
    have hcard2 : 2 ≤ u.card := by
      by_contra hlt; push Not at hlt
      interval_cases hc : u.card
      · have hue : u = ∅ := Finset.card_eq_zero.mp hc
        rw [hue] at hgk'; simp only [gapOf, Finset.sum_empty, sub_zero] at hgk'
        linarith only [hgk', hG_lo, hB2k, hB20]
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hc
        have hep : pExp w p ≤ B := (mem_primeSet_spec hw1 (hu_sub (mem_singleton_self p))).2.2.2.2
        unfold gapOf at hgk'; rw [Finset.sum_singleton] at hgk'
        linarith only [hgk', hep, hG_lo, hB2k, hB20]
    by_cases hcard_ok : (u.card : ℝ) ≤ c * Real.log B
    · have hcard_M : u.card ≤ 2 * Mcard := by
        have h1 : 11 * Real.log B ≤ (Mcard : ℝ) := Nat.le_ceil _
        have h2 : (u.card : ℝ) ≤ (2 * Mcard : ℕ) := by push_cast; dsimp [c] at hcard_ok; linarith only [h1, hcard_ok]
        exact_mod_cast h2
      by_cases hmarg_ok : ∀ p ∈ u, Even (u.filter (p ≤ ·)).card →
          max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·))
      · by_cases hdup_ok : ∀ p ∈ u, search p → (u.filter (fun q => lab q = lab p)).card = 1
        · have hreg : reg u := ⟨hcard_ok, hmarg_ok, hdup_ok⟩
          have hnwin : ¬ win u := fun hw' => hbad ⟨hreg, hw'⟩
          apply mem_union_right; apply mem_union_right
          refine mem_filter.mpr ⟨hu_adm, hgk', hcard2, hcard_M, ?_⟩
          intro m hm hevm hm_lo hm_hi hratio
          apply hnwin
          refine ⟨m, hm, ?_⟩
          let v := u.filter (m ≤ ·)
          have hmv : m ∈ v := mem_filter.mpr ⟨hm, le_rfl⟩
          have hv_sub : v ⊆ P := (Finset.filter_subset _ _).trans hu_sub
          have hv_card : (v.card : ℝ) ≤ c * Real.log B := by
            have h1 : (v.card : ℝ) ≤ (u.card : ℝ) := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
            linarith only [h1, hcard_ok]
          have hg_gr_diff : ∀ s ⊆ u, 0 ≤ g s - gr s ∧ g s - gr s ≤ 2 * c * x := by
            intro s hs
            have hsP : s ⊆ P := hs.trans hu_sub
            have hdiff_eq : g s - gr s = ∑ q ∈ s, (rep q - pExp w q) := by
              rw [hg_eq s hsP]; unfold gapOf; dsimp [gr, G]
              rw [Finset.sum_sub_distrib]; ring
            rw [hdiff_eq]
            refine ⟨Finset.sum_nonneg fun q hq => by linarith only [(hbin_p q (hsP hq)).2.2.1], ?_⟩
            have h1 : ∑ q ∈ s, (rep q - pExp w q) ≤ ∑ _q ∈ s, (x / Real.log w) := by
              apply Finset.sum_le_sum; intro q hq
              have hq_b := (hbin_p q (hsP hq)).2.2.2
              have hδ_div : δl / Real.log w ≤ x / Real.log w := div_le_div_of_nonneg_right hδl_le_x hlw_pos.le
              linarith only [hq_b, hδ_div]
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            have hs_card : (s.card : ℝ) ≤ c * Real.log B :=
              (by exact_mod_cast Finset.card_le_card hs : (s.card : ℝ) ≤ (u.card : ℝ)).trans hcard_ok
            calc ∑ q ∈ s, (rep q - pExp w q) ≤ (s.card : ℝ) * (x / Real.log w) := h1
              _ ≤ (c * Real.log B) * (x / Real.log w) := mul_le_mul_of_nonneg_right hs_card (by positivity)
              _ ≤ (c * (2 * Real.log w)) * (x / Real.log w) := by
                  apply mul_le_mul_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_left hlogB_le hc_pos.le
              _ = 2 * c * x := by field_simp
          refine ⟨⟨⟨m, hmv⟩, hevm, hv_card, ?_, ?_⟩, ?_, ?_⟩
          · intro p hp hevp
            have hpu : p ∈ u := (mem_filter.mp hp).1
            have hmp : m ≤ p := (mem_filter.mp hp).2
            have hfilt : v.filter (p ≤ ·) = u.filter (p ≤ ·) := by
              ext q; simp only [v, mem_filter]; constructor
              · rintro ⟨⟨hq, _⟩, hpq⟩; exact ⟨hq, hpq⟩
              · rintro ⟨hq, hpq⟩; exact ⟨⟨hq, hmp.trans hpq⟩, hpq⟩
            rw [hfilt] at hevp ⊢
            have hm_u := hmarg_ok p hpu hevp
            have hcx_nn : 0 ≤ c * x := mul_nonneg hc_pos.le hx_pos.le
            have hrep_le : rep p ≤ e p + c * x := by
              have h1 := (hbin_p p (hu_sub hpu)).2.2.2
              have h2 : δl / Real.log w ≤ x := (div_le_self hδl_pos.le (by linarith only [hlw4])).trans hδl_le_x
              have h3 : x ≤ c * x := by nlinarith only [hc1, hx_pos]
              have he_eq : pExp w p = e p := rfl
              rw [he_eq] at h1
              linarith only [h1, h2, h3]
            have hmax_le : max (2 * rep p) (rep p + 2) ≤ max (2 * e p) (e p + 2) + 2 * c * x :=
              max_le (by linarith only [hrep_le, le_max_left (2 * e p) (e p + 2)])
                (by linarith only [hrep_le, hcx_nn, le_max_right (2 * e p) (e p + 2)])
            have hdg := (hg_gr_diff (u.filter (p ≤ ·)) (Finset.filter_subset _ _)).2
            linarith only [hm_u, hmax_le, hdg, hcx_nn]
          · intro m' hm' hmin'
            have heqm : m' = m := le_antisymm (hmin' m hmv) (mem_filter.mp hm').2
            rw [heqm]
            have hm_b := hbin_p m (hu_sub hm)
            have hrep_lo : pExp w m ≤ rep m := hm_b.2.2.1
            have hrep_hi : rep m ≤ pExp w m + 1 := by
              have h1 := hm_b.2.2.2
              have h2 : δl / Real.log w ≤ 1 := by rw [div_le_one hlw_pos]; linarith only [hδl_le_x, hx_le1, hlw4]
              linarith only [h1, h2]
            have hdg := hg_gr_diff v (Finset.filter_subset _ _)
            have hgv_eq : g v = gapOf w G v := hg_eq v hv_sub
            rw [← hgv_eq] at hratio
            have hrep_pos : 0 < rep m := by linarith only [hrep_lo, hm_lo, hb0_400]
            refine ⟨?_, ?_, ?_, ?_⟩
            · dsimp [b₀] at hm_lo; linarith only [hrep_lo, hm_lo, hKlw2_ge100]
            · dsimp [b₁] at hm_hi
              have hρ_Klw : 100 ≤ ρ * K * (Real.log w) ^ 2 := by
                have := mul_le_mul_of_nonneg_left hKlw2_ge100 (show 0 ≤ ρ by linarith only [hρ25])
                linarith only [this, hρ25,
                  show ρ * (K * (Real.log w) ^ 2) = ρ * K * (Real.log w) ^ 2 by ring]
              linarith only [hrep_hi, hm_hi, hρ_Klw]
            · change 206 / 100 ≤ gr v / rep m
              rw [le_div_iff₀ hrep_pos]
              linarith only [hratio.1, hdg.2, h2cx, hb0_400, hm_lo, hrep_hi]
            · change gr v / rep m ≤ 216 / 100
              rw [div_le_iff₀ hrep_pos]
              linarith only [hratio.2, hdg.1, hrep_lo, hm_lo, hb0_400]
          · intro p hp
            have hpu : p ∈ u := (mem_filter.mp hp).1
            have hmp : m ≤ p := (mem_filter.mp hp).2
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (hu_sub hm)).1.pos
            have he_le : pExp w m ≤ e p := by
              unfold pExp; dsimp [e]
              exact div_le_div_of_nonneg_right (Real.log_le_log hm_pos (by exact_mod_cast hmp)) hlw_pos.le
            linarith only [he_le, hm_lo, hb0_C]
          · intro p hpu hsp
            refine mem_filter.mpr ⟨hpu, ?_⟩
            have hlo_lt := (hbin_p p (hu_sub hpu)).1
            have hep_gt_S : S < pExp w p := by
              have h1 : Real.exp (S * Real.log w) < (p : ℝ) := hsp.trans_lt hlo_lt
              have h2 := Real.log_lt_log (Real.exp_pos _) h1
              rw [Real.log_exp] at h2
              unfold pExp; exact (lt_div_iff₀ hlw_pos).mpr h2
            have hem_lt_ep : pExp w m < pExp w p := by linarith only [hm_hi, hb1_lt_S, hep_gt_S]
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (hu_sub hm)).1.pos
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (hu_sub hpu)).1.pos
            have hmp : m < p := by
              unfold pExp at hem_lt_ep
              exact_mod_cast (Real.log_lt_log_iff hm_pos hp_pos).mp ((div_lt_div_iff_of_pos_right hlw_pos).mp hem_lt_ep)
            omega
        · push Not at hdup_ok
          obtain ⟨p, hpu, hsp, hcard_ne1⟩ := hdup_ok
          have hp_mem : p ∈ u.filter (fun q => lab q = lab p) := mem_filter.mpr ⟨hpu, rfl⟩
          have hcard_ge2 : 2 ≤ (u.filter (fun q => lab q = lab p)).card := by
            have := Finset.card_pos.mpr ⟨p, hp_mem⟩; omega
          obtain ⟨q, hq_f, hqp_ne⟩ := Finset.exists_mem_ne (by omega : 1 < (u.filter (fun q => lab q = lab p)).card) p
          obtain ⟨hqu, hlab_eq⟩ := mem_filter.mp hq_f
          have hclose : hasCloseHigh w S (1 / Real.log w) u := by
            have hclose_pair : ∀ a ∈ u, ∀ b ∈ u, a < b → search a → lab b = lab a →
                hasCloseHigh w S (1 / Real.log w) u := by
              intro a hau b hbu hab hsa hlab_ab
              have ha_b := hbin_p a (hu_sub hau)
              have hb_b := hbin_p b (hu_sub hbu)
              have hSa : S ≤ pExp w a := by
                have h1 : Real.exp (S * Real.log w) < (a : ℝ) := hsa.trans_lt ha_b.1
                have h2 := Real.log_lt_log (Real.exp_pos _) h1
                rw [Real.log_exp] at h2
                unfold pExp; exact ((lt_div_iff₀ hlw_pos).mpr h2).le
              have hba_close : pExp w b ≤ pExp w a + 1 / Real.log w := by
                have hrep_eq : rep b = rep a := by dsimp [rep]; rw [hlab_ab]
                have h1 : pExp w b ≤ rep a := hrep_eq ▸ hb_b.2.2.1
                have h2 : rep a < pExp w a + δl / Real.log w := ha_b.2.2.2
                have h3 : δl / Real.log w ≤ 1 / Real.log w :=
                  div_le_div_of_nonneg_right (hδl_le_x.trans hx_le1) hlw_pos.le
                linarith only [h1, h2, h3]
              exact ⟨a, hau, b, hbu, hab, hSa, hba_close⟩
            rcases lt_or_gt_of_ne hqp_ne with hqp | hpq
            · have hsq : search q := by dsimp [search]; rw [hlab_eq]; exact hsp
              exact hclose_pair q hqu p hpu hqp hsq hlab_eq.symm
            · exact hclose_pair p hpu q hqu hpq hsp hlab_eq
          apply mem_union_right; apply mem_union_left
          exact mem_filter.mpr ⟨hu_adm, hgk', hcard2, hcard_M, hclose⟩
      · push Not at hmarg_ok
        obtain ⟨p, hpu, hevp, hmarg_le⟩ := hmarg_ok
        have hgap_eq := hg_eq (u.filter (p ≤ ·)) ((Finset.filter_subset _ _).trans hu_sub)
        rw [hgap_eq] at hmarg_le
        apply mem_union_left; apply mem_union_right
        exact mem_filter.mpr ⟨hu_adm, hgk', hcard_M, p, hpu, hevp, hmarg_le⟩
    · push Not at hcard_ok
      apply mem_union_left; apply mem_union_left
      refine mem_filter.mpr ⟨mem_powerset.mpr hu_sub, ?_⟩
      have h1 : (⌈10 * Real.log B⌉₊ : ℝ) < 10 * Real.log B + 1 := Nat.ceil_lt_add_one (by linarith only [hlogB_ge2])
      have h2 : (2 * ⌈10 * Real.log B⌉₊ : ℝ) < (u.card : ℝ) := by dsimp [c] at hcard_ok; linarith only [h1, hcard_ok, hlogB_ge2]
      exact_mod_cast h2.le
  -- Bound each of the 4 defect sets by δ / 4.
  have h1_le : B ^ 2 * ∑ u ∈ B1, (D u)⁻¹ ≤ δ / 4 := by
    have hsum : ∑ u ∈ B1, (D u)⁻¹ ≤ 2 / B ^ 3 := sum_large_card_le hw4 hz4 hB20 hlw_cm
    have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg B)
    have hB2 : B ^ 2 * (2 / B ^ 3) = 2 / B := by field_simp
    have h2B : 2 / B ≤ δ / 4 := by
      rw [div_le_div_iff₀ hB_pos (by norm_num)]
      have h1 := (div_le_iff₀ hδ0).mp hB_δ
      linarith only [h1]
    linarith only [hmul, hB2, h2B]
  have h2_le : B ^ 2 * ∑ u ∈ B2, (D u)⁻¹ ≤ δ / 4 := by
    have hsum := margin_defect_mass_le hw4 hz4 hlw_ge' (max_le hB20 hB2k) hlogB_le hG_lo hG_hi hk3
      (by positivity : 0 < 20 * c * x) h20cx
    have herr : cMarg k * (2 / Real.log w) ≤ δ / 8 := by
      have h1 := (div_le_iff₀ hδ0).mp hlw_marg
      rw [show cMarg k * (2 / Real.log w) = 2 * cMarg k / Real.log w by ring,
        div_le_div_iff₀ hlw_pos (by norm_num)]
      linarith only [h1]
    have hmul : cMarg k * (20 * c * x + 2 / Real.log w) =
        cMarg k * (20 * c * x) + cMarg k * (2 / Real.log w) := by ring
    exact hsum.trans (by linarith only [hmarg_x, herr, hmul])
  have h3_le : B ^ 2 * ∑ u ∈ B3, (D u)⁻¹ ≤ δ / 4 := by
    have hsum := dup_defect_mass_le hw4 hz4 hlw_ge' (max_le hB20 hB2k) hlogB_le hG_lo hG_hi hk3 hS4
    have hS_bd : 4 * cDupTot * ((k + 1) ^ 3 / 3) / δ ≤ S := by
      have h1 : 4 * cDupTot * ((k + 1) ^ 3 / 3) / δ + 1 ≤ Smin := le_max_right _ _
      linarith only [h1, hS_ge_Smin]
    have h1 := (div_le_iff₀ hδ0).mp hS_bd
    have h2 : cDupTot / S * ((k + 1) ^ 3 / 3) ≤ δ / 4 := by
      rw [show cDupTot / S * ((k + 1) ^ 3 / 3) = (cDupTot * ((k + 1) ^ 3 / 3)) / S by ring,
        div_le_div_iff₀ (by linarith only [hS4] : 0 < S) (by norm_num)]
      linarith only [h1]
    exact hsum.trans h2
  have h4_le : B ^ 2 * ∑ u ∈ B4, (D u)⁻¹ ≤ δ / 4 := by
    have hsum := nowin_defect_mass_le hw4 hz4 hlw_nw (max_le hB20 hB2k) hlogB_le hG_lo hG_hi hk3 hb0_nw hb1_lo hb1_B
    have hfrac_le : (6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁) ≤ 12 / ρ := by
      have hb0_pos : 0 < b₀ := by linarith only [hb0_400]
      have hb1_pos : 0 < b₁ := by linarith only [hb1_lo, hb0_pos]
      have hρ_pos : 0 < ρ := by linarith only [hρ25]
      rw [div_le_div_iff₀ (by positivity) hρ_pos]
      have h6b0 : 6 * b₀ + 1 ≤ 7 * b₀ := by linarith only [hb0_400]
      have hb1_eq : b₁ = (199 : ℝ) / 201 * ρ * b₀ := by dsimp [b₀, b₁]; ring
      rw [hb1_eq]
      have h1 : (6 * b₀ + 1) * ρ ≤ 7 * b₀ * ρ := mul_le_mul_of_nonneg_right h6b0 hρ_pos.le
      have h2 : 7 * (b₀ * ρ) ≤ (12 * ((13 : ℝ) / 20 * ((199 : ℝ) / 201))) * (b₀ * ρ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hb0_pos.le hρ_pos.le)
      linarith only [h1, h2, show 7 * b₀ * ρ = 7 * (b₀ * ρ) by ring,
        show 12 * ((13 : ℝ) / 20 * ((199 : ℝ) / 201 * ρ * b₀)) =
          (12 * ((13 : ℝ) / 20 * ((199 : ℝ) / 201))) * (b₀ * ρ) by ring]
    have h12_le : 12 / ρ ≤ (Tρ⁻¹) ^ (200 : ℕ) := by
      rw [inv_pow, ← one_div, div_le_div_iff₀ (by linarith only [hρ25] : 0 < ρ) (pow_pos hTρ_pos 200)]
      simpa only [one_mul] using hρ_T
    have hrpow_le : ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) ≤ Tρ⁻¹ := by
      have hb0_pos : 0 < b₀ := by linarith only [hb0_400]
      have hb1_pos : 0 < b₁ := by linarith only [hb1_lo, hb0_pos]
      have h1 : ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) ≤
          ((Tρ⁻¹) ^ (200 : ℕ)) ^ ((1 : ℝ) / 200) :=
        Real.rpow_le_rpow (by positivity) (hfrac_le.trans h12_le) (by norm_num)
      have h2 : ((Tρ⁻¹) ^ (200 : ℕ)) ^ ((1 : ℝ) / 200) = Tρ⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [h2] at h1; exact h1
    have hTρ_bd : Tρ⁻¹ * cSlabW * ((k + 1) ^ 3 / 3) ≤ δ / 4 := by
      have h1 : 4 * cSlabW * ((k + 1) ^ 3 / 3) / δ ≤ Tρ := by dsimp [Tρ]; linarith only
      have h2 := (div_le_iff₀ hδ0).mp h1
      rw [show Tρ⁻¹ * cSlabW * ((k + 1) ^ 3 / 3) = (cSlabW * ((k + 1) ^ 3 / 3)) / Tρ by ring,
        div_le_div_iff₀ hTρ_pos (by norm_num)]
      linarith only [h2]
    have h4 : ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) * cSlabW * ((k + 1) ^ 3 / 3) ≤
        Tρ⁻¹ * cSlabW * ((k + 1) ^ 3 / 3) := by
      have hnn : 0 ≤ cSlabW * ((k + 1) ^ 3 / 3) := by have := cSlabW_pos; positivity
      have h5 := mul_le_mul_of_nonneg_right hrpow_le hnn
      linarith only [h5,
        show ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) * (cSlabW * ((k + 1) ^ 3 / 3)) =
          ((6 * b₀ + 1) / ((13 : ℝ) / 20 * b₁)) ^ ((1 : ℝ) / 200) * cSlabW * ((k + 1) ^ 3 / 3) by ring,
        show Tρ⁻¹ * (cSlabW * ((k + 1) ^ 3 / 3)) = Tρ⁻¹ * cSlabW * ((k + 1) ^ 3 / 3) by ring]
    exact hsum.trans (h4.trans hTρ_bd)
  have hsum_all : ∑ u ∈ T.filter (fun u => g u ≤ k ∧ ¬ (reg u ∧ win u)), (D u)⁻¹ ≤
      (∑ u ∈ B1, (D u)⁻¹) + (∑ u ∈ B2, (D u)⁻¹) + ((∑ u ∈ B3, (D u)⁻¹) + ∑ u ∈ B4, (D u)⁻¹) := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => (D u)⁻¹) hsub_4
      (fun _ _ _ => by dsimp [D]; positivity)
    have hU := sum_union_le_of_nonneg (s₁ := B1 ∪ B2) (s₂ := B3 ∪ B4) (f := fun u => (D u)⁻¹)
      (fun _ => by dsimp [D]; positivity)
    have hU1 := sum_union_le_of_nonneg (s₁ := B1) (s₂ := B2) (f := fun u => (D u)⁻¹)
      (fun _ => by dsimp [D]; positivity)
    have hU2 := sum_union_le_of_nonneg (s₁ := B3) (s₂ := B4) (f := fun u => (D u)⁻¹)
      (fun _ => by dsimp [D]; positivity)
    linarith only [h0, hU, hU1, hU2]
  have hmul_all := mul_le_mul_of_nonneg_left hsum_all (sq_nonneg B)
  change B ^ 2 * ∑ u ∈ T.filter (fun u => g u ≤ k ∧ ¬ (reg u ∧ win u)), (D u)⁻¹ ≤ δ
  linarith only [hmul_all, h1_le, h2_le, h3_le, h4_le]

end RegWin.Main

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  RegWin.Main.main_result
