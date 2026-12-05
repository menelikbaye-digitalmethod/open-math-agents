import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1
-- Credit: @carterleffen

/-!
# Geometric regularity defect bound via tilted prime-tree slabs

We prove that outside a geometric defect of arbitrarily small B-squared reciprocal mass,
every admissible compact history has bounded length, strict even-prefix gap clearance,
an isolated prime in a prescribed macro-scale bin, and singleton bins at all search
positions and bounded compact tail edges. The proof extends the elementary Mertens
prime-tree slab barrier with an exponential tilt for subtrees with small prime cutoff.
-/
namespace Erdos687H2.Mertens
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

lemma sum_inv_p_e_le {w u₁ u₂ : ℝ} (hw : 4 ≤ w) (hu₁ : 1 ≤ u₁) (hu12 : u₁ ≤ u₂)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ u₁ < Real.log p / Real.log w ∧ Real.log p / Real.log w ≤ u₂) :
    ∑ p ∈ S, (p : ℝ)⁻¹ ≤
      (u₂ - u₁) / u₁ + (4 * CM + 2) / (u₁ * Real.log w) := by
  have hm := sum_inv_p_e_log_le hw hu₁ hu12 S hS
  have hlog_u : Real.log (u₂ / u₁) ≤ (u₂ - u₁) / u₁ := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith) : 0 < u₂ / u₁)
    have heq : u₂ / u₁ - 1 = (u₂ - u₁) / u₁ := by
      have : u₁ ≠ 0 := by linarith
      field_simp
    linarith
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

end Erdos687H2.Mertens

namespace Erdos687H2.TreeMass
open Finset Real Erdos687H2.Mertens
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


lemma geom_exp_slab_le {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (hαΔ : α * Δ ≤ 1) (N : ℕ) :
    Δ * ∑ i ∈ Finset.range N, (Real.exp (-α * Δ)) ^ i ≤ 2 / α := by
  have hpos_prod : 0 < α * Δ := mul_pos hα hΔ
  have hr_lt1 : Real.exp (-α * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hr_ne1 : Real.exp (-α * Δ) ≠ 1 := hr_lt1.ne
  rw [geom_sum_eq hr_ne1]
  have hden_ge : α * Δ / 2 ≤ 1 - Real.exp (-α * Δ) := by
    have h1 : 1 + α * Δ ≤ Real.exp (α * Δ) := by linarith [Real.add_one_le_exp (α * Δ)]
    have h2 : Real.exp (-α * Δ) ≤ 1 / (1 + α * Δ) := by
      rw [neg_mul, Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) h1
    have h3 : 1 / (1 + α * Δ) ≤ 1 - α * Δ / 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 + α * Δ)]
      nlinarith
    linarith
  have hnum_le : 1 - (Real.exp (-α * Δ)) ^ N ≤ 1 := by
    have : 0 ≤ (Real.exp (-α * Δ)) ^ N := by positivity
    linarith
  have hdiv_eq : ((Real.exp (-α * Δ)) ^ N - 1) / (Real.exp (-α * Δ) - 1) =
      (1 - (Real.exp (-α * Δ)) ^ N) / (1 - Real.exp (-α * Δ)) := by
    have hne1 : Real.exp (-α * Δ) - 1 ≠ 0 := sub_ne_zero.mpr hr_ne1
    have hne2 : 1 - Real.exp (-α * Δ) ≠ 0 := by linarith
    rw [div_eq_div_iff hne1 hne2]
    ring
  rw [hdiv_eq]
  calc Δ * ((1 - (Real.exp (-α * Δ)) ^ N) / (1 - Real.exp (-α * Δ)))
      ≤ Δ * (1 / (α * Δ / 2)) := by
        apply mul_le_mul_of_nonneg_left _ hΔ.le
        exact div_le_div₀ zero_le_one hnum_le (by positivity) hden_ge
    _ = 2 / α := by field_simp

end Erdos687H2.TreeMass

namespace Erdos687H2.TiltTree
open Finset Real Erdos687H2.Mertens Erdos687H2.TreeMass

noncomputable def tiltPhi (X a : ℝ) : ℝ :=
  Real.exp ((1 / (8 * X)) * max (a - 4 * X) 0)

lemma tiltPhi_pos (X a : ℝ) : 0 < tiltPhi X a := Real.exp_pos _

lemma tiltPhi_eq_one {X a : ℝ} (ha : a ≤ 4 * X) : tiltPhi X a = 1 := by
  unfold tiltPhi
  rw [max_eq_right (by linarith), mul_zero, Real.exp_zero]

lemma tiltPhi_div_le {X a t : ℝ} (hX : 0 < X) (ht : 0 ≤ t) :
    tiltPhi X (a + t) / tiltPhi X a ≤ Real.exp (t / (8 * X)) := by
  unfold tiltPhi
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hmax : max (a + t - 4 * X) 0 - max (a - 4 * X) 0 ≤ t := by
    apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith [le_max_left (a - 4 * X) 0]
    · linarith [le_max_right (a - 4 * X) 0]
  have h1 : (1 / (8 * X)) * max (a + t - 4 * X) 0 - (1 / (8 * X)) * max (a - 4 * X) 0 =
      (1 / (8 * X)) * (max (a + t - 4 * X) 0 - max (a - 4 * X) 0) := by ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 1 / (8 * X))
  linarith [show (1 / (8 * X)) * t = t / (8 * X) by ring]

lemma tiltPhi_div_ge {X a G : ℝ} (hX : 0 < X) (haG : a ≤ G) :
    Real.exp ((a - G) / (8 * X)) ≤ tiltPhi X a / tiltPhi X G := by
  unfold tiltPhi
  rw [← Real.exp_sub]
  apply Real.exp_le_exp.mpr
  have hmax : a - G ≤ max (a - 4 * X) 0 - max (G - 4 * X) 0 := by
    have h1 : max (G - 4 * X) 0 ≤ max (a - 4 * X) 0 + (G - a) := by
      apply max_le
      · linarith [le_max_left (a - 4 * X) 0]
      · linarith [le_max_right (a - 4 * X) 0]
    linarith
  have h1 : (1 / (8 * X)) * max (a - 4 * X) 0 - (1 / (8 * X)) * max (G - 4 * X) 0 =
      (1 / (8 * X)) * (max (a - 4 * X) 0 - max (G - 4 * X) 0) := by ring
  rw [h1]
  have h2 := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 1 / (8 * X))
  linarith [show (1 / (8 * X)) * (a - G) = (a - G) / (8 * X) by ring]

lemma exp_neg_le_one_sub_div {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 5 / 24) :
    Real.exp (-t) ≤ 1 - (24 / 29 : ℝ) * t := by
  have h1 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have h2 : Real.exp (-t) ≤ (1 + t)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) h1
  have h3 : (1 + t)⁻¹ ≤ 1 - (24 / 29 : ℝ) * t := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  exact h2.trans h3

lemma three_factor_exp_le {X a t : ℝ} (hX : 0 < X) (ht0 : 0 < t) (htX : t ≤ X) (ha : 3 * X < a) :
    Real.exp (t / (8 * X)) * (1 + t / a) ^ 2 * (1 - t / X) ≤ Real.exp (-(5 * t) / (24 * X)) := by
  have h1 : 1 + t / a ≤ Real.exp (t / (3 * X)) := by
    have ha1 : t / a ≤ t / (3 * X) := div_le_div_of_nonneg_left ht0.le (by positivity) ha.le
    exact (by linarith : 1 + t / a ≤ 1 + t / (3 * X)).trans (by linarith [Real.add_one_le_exp (t / (3 * X))])
  have h1sq : (1 + t / a) ^ 2 ≤ Real.exp (2 * t / (3 * X)) := by
    have ha0 : 0 < a := by linarith
    have hnn : 0 ≤ 1 + t / a := by positivity
    have hsq := pow_le_pow_left₀ hnn h1 2
    have heq : (Real.exp (t / (3 * X))) ^ 2 = Real.exp (2 * t / (3 * X)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rwa [heq] at hsq
  have h2 : 1 - t / X ≤ Real.exp (-t / X) := by
    have := Real.add_one_le_exp (-t / X)
    linarith [show (-t / X) + 1 = 1 - t / X by ring]
  have h1m : Real.exp (t / (8 * X)) * (1 + t / a) ^ 2 ≤ Real.exp (t / (8 * X) + 2 * t / (3 * X)) := by
    rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_left h1sq (Real.exp_pos _).le
  have h3 : 0 ≤ 1 - t / X := by
    have : t / X ≤ 1 := (div_le_one hX).mpr htX
    linarith
  have hprod : Real.exp (t / (8 * X)) * (1 + t / a) ^ 2 * (1 - t / X) ≤
      Real.exp (t / (8 * X) + 2 * t / (3 * X)) * Real.exp (-t / X) :=
    mul_le_mul h1m h2 h3 (Real.exp_pos _).le
  rw [← Real.exp_add] at hprod
  refine hprod.trans (le_of_eq ?_)
  congr 1; ring

lemma cubicQ_shift_le_ratio {a t Δ : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    cubicQ (a + t) Δ ≤ (1 + t / a) ^ 2 * cubicQ a Δ := by
  rw [cubicQ_eq, cubicQ_eq]
  have h1 : 1 ≤ 1 + t / a := by have : 0 ≤ t / a := div_nonneg ht ha.le; linarith
  have hsq : (a + t) ^ 2 = (1 + t / a) ^ 2 * a ^ 2 := by field_simp
  have hlin : (a + t) * Δ ≤ (1 + t / a) ^ 2 * (a * Δ) := by
    have heq : (a + t) * Δ = (1 + t / a) * (a * Δ) := by field_simp
    rw [heq]
    have hnn : 0 ≤ a * Δ := mul_nonneg ha.le hΔ
    have h1sq : 1 + t / a ≤ (1 + t / a) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right h1sq hnn
  have hcon : Δ ^ 2 / 3 ≤ (1 + t / a) ^ 2 * (Δ ^ 2 / 3) := by
    have hnn : 0 ≤ Δ ^ 2 / 3 := by positivity
    nlinarith
  have hsum : (a + t) ^ 2 + (a + t) * Δ + Δ ^ 2 / 3 ≤
      (1 + t / a) ^ 2 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsum hΔ
  linarith [show Δ * ((1 + t / a) ^ 2 * (a ^ 2 + a * Δ + Δ ^ 2 / 3)) =
    (1 + t / a) ^ 2 * (Δ * (a ^ 2 + a * Δ + Δ ^ 2 / 3)) by ring]

noncomputable def cDeltaT : ℝ := 1 + 18 * cA
noncomputable def cStepT : ℝ := 16 * cA + (2 * CM + 1) + 16 * cDeltaT
noncomputable def cInitT : ℝ := 512 * (4 * CM + 4)

lemma cDeltaT_pos : 0 < cDeltaT := by unfold cDeltaT cA; linarith [CM_pos]
lemma cStepT_pos : 0 < cStepT := by unfold cStepT cDeltaT cA; linarith [CM_pos]
lemma cInitT_pos : 0 < cInitT := by unfold cInitT; linarith [CM_pos]

set_option maxHeartbeats 800000 in
lemma oddMass_step_of_even_tilt {w X G Ck : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hX : 20 ≤ X) (hG_lo : (19 : ℝ) / 10 * X ≤ G)
    (hCk_pos : 0 < Ck) (k : ℕ)
    (hEven : let z := w ^ X
      let Δ := 1 / Real.log w
      ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
        evenMass w z G k a Δ p ≤
          Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) *
            (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0)) :
    let z := w ^ X
    let Δ := 1 / Real.log w
    ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
      oddMass w z G k a' Δ q ≤
        Ck / G ^ 2 * (tiltPhi X a' / tiltPhi X G) *
          (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
            max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
              (cDeltaT / Real.log w) * (cubicQ a' Δ / pExp w q)
          else 0) := by
  intro z Δ a' ha' q hq
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hXpos : 0 < X := by linarith
  have hGpos : 0 < G := by linarith
  have hz_log : Real.log z / Real.log w = X := by
    dsimp [z]; rw [Real.log_rpow hw0]; field_simp
  let x := pExp w q
  have hq_spec := mem_primeSet_spec hw1 hq
  have hx1 : 1 < x := hq_spec.2.2.2.1
  have hxX : x ≤ X := by have := hq_spec.2.2.2.2; rwa [hz_log] at this
  have hPhiG_pos : 0 < tiltPhi X G := tiltPhi_pos X G
  have hPhiA_pos : 0 < tiltPhi X a' := tiltPhi_pos X a'
  have hcoeff_nn : 0 ≤ Ck / G ^ 2 * (tiltPhi X a' / tiltPhi X G) := by positivity
  by_cases hact : x < a' + Δ ∧ a' < G - 3 * x
  · rw [if_pos hact]
    have hstep := oddMass_le_sum_evenMass (G := G) hw1 k a' Δ hq
    let U := min ((a' + x + Δ) / 2) X
    have hU_pos : 0 < U := lt_min (by linarith) hXpos
    by_cases hxU : x < U
    · let S_r := (primeSet w z).filter (fun r => q < r ∧ pExp w r ≤ U)
      have hsum_le : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
          Ck / G ^ 2 * (tiltPhi X (a' + x) / tiltPhi X G) * cubicQ (a' + x) Δ *
            ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) := by
        rw [Finset.mul_sum]
        have h1 : ∑ r ∈ (primeSet w z).filter (q < ·),
            (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r ≤
            ∑ r ∈ (primeSet w z).filter (q < ·),
              (if pExp w r ≤ U then
                Ck / G ^ 2 * (tiltPhi X (a' + x) / tiltPhi X G) * cubicQ (a' + x) Δ *
                  ((1 : ℝ) / ((r : ℝ) * pExp w r))
              else 0) := by
          apply Finset.sum_le_sum
          intro r hr
          have hrP : r ∈ primeSet w z := (mem_filter.mp hr).1
          have hrX : pExp w r ≤ X := by have := (mem_primeSet_spec hw1 hrP).2.2.2.2; rwa [hz_log] at this
          have hih := hEven (a' + x) (by linarith) r hrP
          have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ (r : ℝ)⁻¹)
          refine hmul.trans ?_
          split_ifs with h1' h2' h2'
          · apply le_of_eq; ring
          · exfalso; exact h2' (le_min (by linarith [h1'.1]) hrX)
          · have hq_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
            have hr1 : 1 < pExp w r := (mem_primeSet_spec hw1 hrP).2.2.2.1
            have hPhi_ax := tiltPhi_pos X (a' + x)
            simp only [mul_zero]; positivity
          · simp
        have h2 : ∑ r ∈ (primeSet w z).filter (q < ·),
            (if pExp w r ≤ U then
              Ck / G ^ 2 * (tiltPhi X (a' + x) / tiltPhi X G) * cubicQ (a' + x) Δ *
                ((1 : ℝ) / ((r : ℝ) * pExp w r))
            else 0) =
            ∑ r ∈ S_r, Ck / G ^ 2 * (tiltPhi X (a' + x) / tiltPhi X G) * cubicQ (a' + x) Δ *
              ((1 : ℝ) / ((r : ℝ) * pExp w r)) := by
          rw [← Finset.sum_filter]; congr 1; ext r; simp only [S_r, mem_filter]; tauto
        exact h1.trans_eq h2
      have hS_r_spec : ∀ r ∈ S_r, r.Prime ∧ x < Real.log (r : ℝ) / Real.log w ∧
          Real.log (r : ℝ) / Real.log w ≤ U := by
        intro r hr
        obtain ⟨hrP, hqr, hle⟩ := mem_filter.mp hr
        have hr_spec := mem_primeSet_spec hw1 hrP
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_spec.1.pos
        have hx_lt_r : x < Real.log (r : ℝ) / Real.log w := by
          unfold x pExp
          exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
        exact ⟨hr_spec.1, hx_lt_r, hle⟩
      have hm := sum_inv_p_mul_e_le hw hx1.le hxU S_r hS_r_spec
      have hm' : ∑ r ∈ S_r, (1 : ℝ) / ((r : ℝ) * pExp w r) ≤
          (1 / x - 1 / U) + cA / (x ^ 2 * Real.log w) := by unfold pExp cA; linarith
      have hq_ax_nn : 0 ≤ cubicQ (a' + x) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
      have hq_a_nn : 0 ≤ cubicQ a' Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
      have hPhi_ratio_le2 : tiltPhi X (a' + x) / tiltPhi X a' ≤ 2 := by
        have h1 := tiltPhi_div_le (a := a') hXpos (by linarith : 0 ≤ x)
        have h2 : x / (8 * X) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h3 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
          have hexp1 : Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
      have ha'74 : (7 : ℝ) / 4 ≤ a' := by linarith
      have hx_le : x ≤ a' + 1 / 4 := by linarith
      have hq9 : cubicQ (a' + x) Δ ≤ 9 * cubicQ a' Δ := by
        rw [cubicQ_eq, cubicQ_eq]
        have hax : a' + x ≤ 3 * a' := by linarith
        have h1 : (a' + x) ^ 2 + (a' + x) * Δ + Δ ^ 2 / 3 ≤
            9 * (a' ^ 2 + a' * Δ + Δ ^ 2 / 3) := by nlinarith
        nlinarith
      have herr_le : (tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ *
          (cA / (x ^ 2 * Real.log w)) ≤ (18 * cA / Real.log w) * (cubicQ a' Δ / x) := by
        have hcA_nn : 0 ≤ cA := by unfold cA; linarith [CM_pos]
        have hx2 : x ≤ x ^ 2 := by nlinarith
        have h1 : cA / (x ^ 2 * Real.log w) ≤ cA / (x * Real.log w) :=
          div_le_div_of_nonneg_left hcA_nn (by positivity) (by nlinarith)
        have h2 : (tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ ≤ 18 * cubicQ a' Δ := by
          have := mul_le_mul hPhi_ratio_le2 hq9 hq_ax_nn (by norm_num)
          linarith
        calc (tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ * (cA / (x ^ 2 * Real.log w))
            ≤ (18 * cubicQ a' Δ) * (cA / (x * Real.log w)) :=
              mul_le_mul h2 h1 (by positivity) (by positivity)
          _ = (18 * cA / Real.log w) * (cubicQ a' Δ / x) := by ring
      have hmain_part : (tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ * (1 / x - 1 / U) ≤
          max 0 (cubicQ a' Δ / x - Δ * x) + (1 / Real.log w) * (cubicQ a' Δ / x) := by
        by_cases h4X : a' + x ≤ 4 * X
        · rw [tiltPhi_eq_one h4X, tiltPhi_eq_one (by linarith), div_one, one_mul]
          have hU_le : U ≤ (a' + x + Δ) / 2 := min_le_left _ _
          have hinv : 1 / x - 1 / U ≤ 1 / x - 2 / (a' + x + Δ) := by
            have h1 : 2 / (a' + x + Δ) ≤ 1 / U := by
              rw [div_le_div_iff₀ (by linarith) hU_pos]; linarith
            linarith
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
          have hΔ2_le : Δ ^ 2 ≤ (1 / Real.log w) * (cubicQ a' Δ / x) := by
            have hq_ge := cubicQ_ge_mul_sq (by linarith : 0 ≤ a') hΔ_pos.le
            have h1 : 1 ≤ a' ^ 2 / x := by rw [le_div_iff₀ (by linarith : 0 < x)]; nlinarith
            have h2 : Δ ≤ cubicQ a' Δ / x := by
              calc Δ = Δ * 1 := by ring
                _ ≤ Δ * (a' ^ 2 / x) := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
                _ = (Δ * a' ^ 2) / x := by ring
                _ ≤ cubicQ a' Δ / x := div_le_div_of_nonneg_right hq_ge (by linarith)
            have hΔ_eq : Δ = 1 / Real.log w := rfl
            nlinarith
          have hmul1 := mul_le_mul_of_nonneg_left hinv hq_ax_nn
          have hmax := le_max_right (0 : ℝ) (cubicQ a' Δ / x - Δ * x)
          linarith
        · push Not at h4X
          have ha3X : 3 * X < a' := by linarith
          have hU_eq : U = X := min_eq_right (by linarith)
          rw [hU_eq]
          have hphi := tiltPhi_div_le (a := a') hXpos (by linarith : 0 ≤ x)
          have hq_rat := cubicQ_shift_le_ratio (by linarith : 0 < a') (by linarith : 0 ≤ x) hΔ_pos.le
          have hinv_eq : 1 / x - 1 / X = (1 - x / X) / x := by
            have hx0 : x ≠ 0 := by linarith
            field_simp
          have h3f := three_factor_exp_le hXpos (by linarith : 0 < x) hxX ha3X
          have hexp_sub : Real.exp (-(5 * x) / (24 * X)) ≤ 1 - (5 / 29 : ℝ) * (x / X) := by
            have ht0 : 0 ≤ 5 * x / (24 * X) := by positivity
            have ht1 : 5 * x / (24 * X) ≤ 5 / 24 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have he := exp_neg_le_one_sub_div ht0 ht1
            rw [show -(5 * x / (24 * X)) = -(5 * x) / (24 * X) by ring] at he
            linarith [show (24 / 29 : ℝ) * (5 * x / (24 * X)) = (5 / 29 : ℝ) * (x / X) by ring]
          have h1xX : 0 ≤ 1 - x / X := by
            have : x / X ≤ 1 := (div_le_one hXpos).mpr hxX
            linarith
          have hstep1 : (tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ * (1 / x - 1 / X) ≤
              (Real.exp (x / (8 * X)) * (1 + x / a') ^ 2 * (1 - x / X)) * (cubicQ a' Δ / x) := by
            rw [hinv_eq]
            have h1 := mul_le_mul hphi hq_rat hq_ax_nn (Real.exp_pos _).le
            have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg h1xX (by linarith : 0 ≤ x))
            linarith [show Real.exp (x / (8 * X)) * ((1 + x / a') ^ 2 * cubicQ a' Δ) * ((1 - x / X) / x) =
              Real.exp (x / (8 * X)) * (1 + x / a') ^ 2 * (1 - x / X) * (cubicQ a' Δ / x) by ring]
          have hstep2 : (Real.exp (x / (8 * X)) * (1 + x / a') ^ 2 * (1 - x / X)) * (cubicQ a' Δ / x) ≤
              (1 - (5 / 29 : ℝ) * (x / X)) * (cubicQ a' Δ / x) :=
            mul_le_mul_of_nonneg_right (h3f.trans hexp_sub) (div_nonneg hq_a_nn (by linarith))
          have hslack : Δ * x ≤ (5 / 29 : ℝ) * (x / X) * (cubicQ a' Δ / x) := by
            have hq_ge : Δ * (9 * X ^ 2) ≤ cubicQ a' Δ := by
              have h1 := cubicQ_ge_mul_sq (by linarith only [ha3X, hXpos] : 0 ≤ a') hΔ_pos.le
              have h2 : 9 * X ^ 2 ≤ a' ^ 2 := by nlinarith only [ha3X, hXpos]
              have h3 := mul_le_mul_of_nonneg_left h2 hΔ_pos.le
              linarith only [h1, h3]
            have heq : (5 / 29 : ℝ) * (x / X) * (cubicQ a' Δ / x) = (5 / 29 : ℝ) * (cubicQ a' Δ / X) := by
              have hx0 : x ≠ 0 := by linarith only [hx1]
              field_simp
            rw [heq]
            have h1 : (5 / 29 : ℝ) * (Δ * (9 * X ^ 2) / X) ≤ (5 / 29 : ℝ) * (cubicQ a' Δ / X) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_ge hXpos.le) (by norm_num)
            have h2 : (5 / 29 : ℝ) * (Δ * (9 * X ^ 2) / X) = (45 / 29 : ℝ) * Δ * X := by
              have hX0 : X ≠ 0 := hXpos.ne'
              field_simp; ring
            rw [h2] at h1
            have h3 : Δ * x ≤ Δ * X := mul_le_mul_of_nonneg_left hxX hΔ_pos.le
            have h4 : 0 ≤ Δ * X := mul_nonneg hΔ_pos.le hXpos.le
            linarith only [h1, h3, h4]
          have hnn_err : 0 ≤ (1 / Real.log w) * (cubicQ a' Δ / x) :=
            mul_nonneg (div_nonneg zero_le_one hlw.le) (div_nonneg hq_a_nn (by linarith only [hx1]))
          have hmax := le_max_right (0 : ℝ) (cubicQ a' Δ / x - Δ * x)
          have hsub : (1 - (5 / 29 : ℝ) * (x / X)) * (cubicQ a' Δ / x) =
              cubicQ a' Δ / x - (5 / 29 : ℝ) * (x / X) * (cubicQ a' Δ / x) := by ring
          linarith only [hstep1, hstep2, hslack, hnn_err, hmax, hsub]
      have hcomb : (tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ *
          ((1 / x - 1 / U) + cA / (x ^ 2 * Real.log w)) ≤
          max 0 (cubicQ a' Δ / x - Δ * x) + (cDeltaT / Real.log w) * (cubicQ a' Δ / x) := by
        rw [mul_add]
        have hcD : (1 / Real.log w) * (cubicQ a' Δ / x) + (18 * cA / Real.log w) * (cubicQ a' Δ / x) =
            (cDeltaT / Real.log w) * (cubicQ a' Δ / x) := by unfold cDeltaT; ring
        linarith only [hmain_part, herr_le, hcD]
      have hfinal := (hstep.trans hsum_le).trans
        (mul_le_mul_of_nonneg_left hm' (by
          have h1 := tiltPhi_pos X (a' + x)
          exact mul_nonneg (mul_nonneg (div_nonneg hCk_pos.le (sq_nonneg G)) (div_nonneg h1.le hPhiG_pos.le)) hq_ax_nn))
      have hrearr : Ck / G ^ 2 * (tiltPhi X (a' + x) / tiltPhi X G) * cubicQ (a' + x) Δ *
          ((1 / x - 1 / U) + cA / (x ^ 2 * Real.log w)) =
          Ck / G ^ 2 * (tiltPhi X a' / tiltPhi X G) *
            ((tiltPhi X (a' + x) / tiltPhi X a') * cubicQ (a' + x) Δ *
              ((1 / x - 1 / U) + cA / (x ^ 2 * Real.log w))) := by
        field_simp [hPhiA_pos.ne', hPhiG_pos.ne']
      rw [hrearr] at hfinal
      exact hfinal.trans (mul_le_mul_of_nonneg_left hcomb hcoeff_nn)
    · push Not at hxU
      have hstep := oddMass_le_sum_evenMass (G := G) hw1 k a' Δ hq
      have hsum_zero : ∑ r ∈ (primeSet w z).filter (q < ·),
          (r : ℝ)⁻¹ * evenMass w z G k (a' + x) Δ r = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        have hrP : r ∈ primeSet w z := (mem_filter.mp hr).1
        have hqr : q < r := (mem_filter.mp hr).2
        have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_spec.1.pos
        have hx_lt_r : x < pExp w r := by
          unfold x pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hq_pos (by exact_mod_cast hqr)) hlw
        have hrX : pExp w r ≤ X := by have := (mem_primeSet_spec hw1 hrP).2.2.2.2; rwa [hz_log] at this
        have hU_lt_r : U < pExp w r := hxU.trans_lt hx_lt_r
        have hnot : (a' + x) + Δ < 2 * pExp w r := by
          dsimp [U] at hU_lt_r
          rcases min_cases ((a' + x + Δ) / 2) X with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hU_lt_r; linarith
          · rw [hmin] at hU_lt_r; linarith
        rw [evenMass_zero_of_out hw1 k (a' + x) Δ hrP (Or.inr hnot), mul_zero]
      rw [hsum_zero] at hstep
      have hnn1 : 0 ≤ max 0 (cubicQ a' Δ / x - Δ * x) := le_max_left _ _
      have hnn2 : 0 ≤ (cDeltaT / Real.log w) * (cubicQ a' Δ / x) := by
        have := cDeltaT_pos; have := cubicQ_nonneg (by linarith : 0 ≤ a') hΔ_pos.le; positivity
      exact hstep.trans (mul_nonneg hcoeff_nn (add_nonneg hnn1 hnn2))
  · rw [if_neg hact, mul_zero]
    have hout : G - 3 * x ≤ a' ∨ a' + Δ ≤ x := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [oddMass_zero_of_out hw1 k a' Δ hq hout]

set_option maxHeartbeats 1200000 in
lemma evenMass_step_of_odd_tilt {w X G Ck : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hX : 20 ≤ X) (hG_lo : (19 : ℝ) / 10 * X ≤ G)
    (hCk_ge : cInitT ≤ Ck) (k : ℕ)
    (hOdd : let z := w ^ X
      let Δ := 1 / Real.log w
      ∀ (a' : ℝ), 2 - Δ ≤ a' → ∀ q ∈ primeSet w z,
        oddMass w z G k a' Δ q ≤
          Ck / G ^ 2 * (tiltPhi X a' / tiltPhi X G) *
            (if pExp w q < a' + Δ ∧ a' < G - 3 * pExp w q then
              max 0 (cubicQ a' Δ / pExp w q - Δ * pExp w q) +
                (cDeltaT / Real.log w) * (cubicQ a' Δ / pExp w q)
            else 0)) :
    let z := w ^ X
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      evenMass w z G (k + 1) a Δ p ≤
        Ck * (1 + cStepT / Real.log w) / G ^ 2 * (tiltPhi X a / tiltPhi X G) *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro z Δ a ha p hp
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hXpos : 0 < X := by linarith
  have hGpos : 0 < G := by linarith
  have hCk_pos : 0 < Ck := cInitT_pos.trans_le hCk_ge
  have hz_log : Real.log z / Real.log w = X := by
    dsimp [z]; rw [Real.log_rpow hw0]; field_simp
  have hPhiG_pos : 0 < tiltPhi X G := tiltPhi_pos X G
  have hPhiA_pos : 0 < tiltPhi X a := tiltPhi_pos X a
  let y := pExp w p
  have hp_spec := mem_primeSet_spec hw1 hp
  have hy1 : 1 < y := hp_spec.2.2.2.1
  have hyX : y ≤ X := by have := hp_spec.2.2.2.2; rwa [hz_log] at this
  by_cases hact : 2 * y ≤ a + Δ ∧ a < G - 2 * y
  · rw [if_pos hact]
    have hdecomp := evenMass_succ_le (G := G) hw1 k a Δ hp
    have ha74 : (7 : ℝ) / 4 ≤ a := by linarith
    have hy_le_a : y ≤ a := by linarith
    have hQa_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hQay_nn : 0 ≤ cubicQ (a + y) Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    let V : ℝ := min (min (a + y + Δ) ((G - a - y) / 3)) X
    have hV_le_X : V ≤ X := min_le_right _ _
    have hPhi_div_ge_half : a + Δ + y ≥ G - X → (1 / 2 : ℝ) ≤ tiltPhi X a / tiltPhi X G := by
      intro hge
      have h1 := tiltPhi_div_ge hXpos (by linarith : a ≤ G)
      have h2 : -(1 / 2 : ℝ) ≤ (a - G) / (8 * X) := by
        rw [le_div_iff₀ (by positivity : 0 < 8 * X)]; linarith
      have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (1 / 2 : ℝ)
        rw [Real.exp_neg]
        have hlt : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have := inv_anti₀ (Real.exp_pos _) hlt
        linarith
      exact h3.trans ((Real.exp_le_exp.mpr h2).trans h1)
    by_cases hyV : y < V
    · have hV_pos : 0 < V := by linarith
      by_cases h4X : a + y ≤ 4 * X
      · -- Case 1: a + y ≤ 4 * X, so tiltPhi X (a + y) = tiltPhi X a = 1
        have hPhi_a1 : tiltPhi X a = 1 := tiltPhi_eq_one (by linarith)
        have hPhi_ay1 : tiltPhi X (a + y) = 1 := tiltPhi_eq_one h4X
        let R0 : ℝ := Real.sqrt (cubicQ (a + y) Δ / Δ)
        have hQay_div : cubicQ (a + y) Δ / Δ = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
          rw [cubicQ_eq]; field_simp
        have hR0_sq : R0 ^ 2 = (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 := by
          dsimp [R0]; rw [Real.sq_sqrt (by rw [hQay_div]; positivity), hQay_div]
        have hR0_gt : a + y + Δ / 2 < R0 := by
          have h1 : (a + y + Δ / 2) ^ 2 < R0 ^ 2 := by rw [hR0_sq]; nlinarith [sq_pos_of_pos hΔ_pos]
          have h2 : 0 ≤ a + y + Δ / 2 := by linarith
          nlinarith [Real.sqrt_nonneg (cubicQ (a + y) Δ / Δ)]
        have hR0_pos : 0 < R0 := by linarith
        let W : ℝ := min V R0
        have hyW : y < W := lt_min hyV (by linarith)
        have hW_le_X : W ≤ X := (min_le_left _ _).trans hV_le_X
        have hW_pow_z : w ^ W ≤ z := Real.rpow_le_rpow_of_exponent_le hw1.le hW_le_X
        let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q ≤ V)
        let SW := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q ≤ W)
        have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
            Ck / G ^ 2 * (1 / tiltPhi X G) * (
              (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
               Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
              (cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))) := by
          have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
              (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
              Ck / G ^ 2 * (1 / tiltPhi X G) * (
                (if y < pExp w q ∧ pExp w q ≤ W then
                  Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
                else 0) +
                (if y < pExp w q ∧ pExp w q ≤ V then
                  (cDeltaT / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
                else 0)) := by
            intro q hq
            have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
            have hpq : p < q := (mem_filter.mp hq).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
            have hy_lt_q : y < pExp w q := by
              unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
            have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
            have hqX : pExp w q ≤ X := by have := (mem_primeSet_spec hw1 hqP).2.2.2.2; rwa [hz_log] at this
            have ho := hOdd (a + y) (by linarith) q hqP
            rw [hPhi_ay1] at ho
            have hmul := mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
            refine hmul.trans ?_
            have hQay_eq : cubicQ (a + y) Δ = Δ * R0 ^ 2 := by rw [hR0_sq, cubicQ_eq]
            by_cases hVcond : pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q
            · have hVq : y < pExp w q ∧ pExp w q ≤ V :=
                ⟨hy_lt_q, le_min (le_min hVcond.1.le (by linarith [hVcond.2])) hqX⟩
              rw [if_pos hVcond, if_pos hVq]
              have hrearr : (q : ℝ)⁻¹ * (Ck / G ^ 2 * (1 / tiltPhi X G) *
                  (max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                    cDeltaT / Real.log w * (cubicQ (a + y) Δ / pExp w q))) =
                  Ck / G ^ 2 * (1 / tiltPhi X G) *
                    ((q : ℝ)⁻¹ * max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                      cDeltaT / Real.log w * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))) := by ring
              rw [hrearr]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              refine add_le_add ?_ le_rfl
              by_cases hW : y < pExp w q ∧ pExp w q ≤ W
              · rw [if_pos hW]
                have hleR : pExp w q ≤ R0 := hW.2.trans (min_le_right _ _)
                have hpos_diff : 0 ≤ cubicQ (a + y) Δ / pExp w q - Δ * pExp w q := by
                  rw [hQay_eq, sub_nonneg, le_div_iff₀ (by linarith only [hq1])]
                  have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hleR]
                  have hmul' := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul', show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_right hpos_diff, hQay_eq]; apply le_of_eq; ring
              · rw [if_neg hW]
                have hgeR : R0 ≤ pExp w q := by
                  by_contra hlt; push Not at hlt; exact hW ⟨hy_lt_q, le_min hVq.2 hlt.le⟩
                have hle0 : cubicQ (a + y) Δ / pExp w q - Δ * pExp w q ≤ 0 := by
                  rw [hQay_eq, sub_nonpos, div_le_iff₀ (by linarith only [hq1])]
                  have hsq : R0 ^ 2 ≤ (pExp w q) ^ 2 := by nlinarith only [hR0_pos, hgeR]
                  have hmul' := mul_le_mul_of_nonneg_left hsq hΔ_pos.le
                  linarith only [hmul', show Δ * pExp w q * pExp w q = Δ * (pExp w q) ^ 2 by ring]
                rw [max_eq_left hle0, mul_zero]
            · rw [if_neg hVcond, mul_zero, mul_zero]
              apply mul_nonneg (by positivity)
              apply add_nonneg
              · split_ifs with hW
                · have hleR : pExp w q ≤ R0 := hW.2.trans (min_le_right _ _)
                  have hsq : (pExp w q) ^ 2 ≤ R0 ^ 2 := by nlinarith only [hq1, hleR]
                  have h1 : Δ * (pExp w q / (q : ℝ)) ≤ Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) := by
                    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
                    have h2 : pExp w q / (q : ℝ) ≤ R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) := by
                      rw [div_le_iff₀ hqpos]
                      have h3 : R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) * (q : ℝ) = R0 ^ 2 / pExp w q := by
                        field_simp
                      rw [h3, le_div_iff₀ (by linarith only [hq1])]
                      nlinarith only [hsq]
                    have hmul' := mul_le_mul_of_nonneg_left h2 hΔ_pos.le
                    linarith only [hmul', show Δ * (R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q))) =
                      Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) by ring]
                  linarith only [h1]
                · exact le_refl 0
              · split_ifs with hVq
                · have := cDeltaT_pos; positivity
                · exact le_refl 0
          have hsum1 := Finset.sum_le_sum hq_step
          rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum1
          have hSW_eq : ∑ q ∈ (primeSet w z).filter (p < ·),
              (if y < pExp w q ∧ pExp w q ≤ W then
                Δ * R0 ^ 2 * ((1 : ℝ) / ((q : ℝ) * pExp w q)) - Δ * (pExp w q / (q : ℝ))
              else 0) =
              Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
                Δ * (∑ q ∈ SW, pExp w q / (q : ℝ)) := by
            rw [← Finset.sum_filter, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            have hset : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q ≤ W) = SW := by
              ext q; simp only [SW, mem_filter]
              constructor
              · rintro ⟨⟨hqP, _⟩, hyq, hqW⟩; exact ⟨hqP, hyq, hqW⟩
              · rintro ⟨hqP, hyq, hqW⟩
                have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
                have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
                have hpq : p < q := by
                  unfold y pExp at hyq
                  exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
                exact ⟨⟨hqP, hpq⟩, hyq, hqW⟩
            rw [hset]
          have hSV_eq : ∑ q ∈ (primeSet w z).filter (p < ·),
              (if y < pExp w q ∧ pExp w q ≤ V then
                (cDeltaT / Real.log w) * cubicQ (a + y) Δ * ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0) =
              (cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) := by
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            have hset : ((primeSet w z).filter (p < ·)).filter (fun q => y < pExp w q ∧ pExp w q ≤ V) = SV := by
              ext q; simp only [SV, mem_filter]
              constructor
              · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
              · rintro ⟨hqP, hyq, hqV⟩
                have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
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
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi⟩)
        have hm2 : (W - y) - (2 * CM + 1) / Real.log w ≤ ∑ q ∈ SW, pExp w q / (q : ℝ) := by
          have hsub : ((Finset.Icc (⌊w⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime).filter
              (fun q : ℕ => y < Real.log (q : ℝ) / Real.log w ∧ Real.log (q : ℝ) / Real.log w < W) ⊆ SW := by
            intro q hq
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨hqP, hlo, hhi.le⟩
          exact (sum_e_div_p_ge hw hy1.le hyW hW_pow_z).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => by
              have hqP := (mem_filter.mp hq).1
              have hq1 : 1 < Real.log (q : ℝ) / Real.log w := (mem_primeSet_spec hw1 hqP).2.2.2.1
              have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              change 0 ≤ (Real.log (q : ℝ) / Real.log w) / (q : ℝ)
              positivity))
        have hm3 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤ 2 / y := by
          have h1 : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
              (1 / y - 1 / V) + cA / (y ^ 2 * Real.log w) := by
            unfold pExp cA
            exact sum_inv_p_mul_e_le hw hy1.le hyV SV (fun q hq => by
              obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
              exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi⟩)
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
          have hmul := mul_le_mul_of_nonneg_left hR0_gt.le
            (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ_pos.le) (by linarith only [hy1] : 0 ≤ y))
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
        have herr3 : (cDeltaT / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
            (8 * cDeltaT / Real.log w) * (cubicQ a Δ / y) := by
          have hcD_nn : 0 ≤ cDeltaT / Real.log w := div_nonneg cDeltaT_pos.le hlw.le
          calc (cDeltaT / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q))
              ≤ (cDeltaT / Real.log w) * (4 * cubicQ a Δ) * (2 / y) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hQ4 hcD_nn) hm3
                  (Finset.sum_nonneg (fun q hq => by
                    have := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1; positivity))
                  (mul_nonneg hcD_nn (mul_nonneg (by norm_num) hQa_nn))
            _ = (8 * cDeltaT / Real.log w) * (cubicQ a Δ / y) := by ring
        have hstep_le : (4 * cA / Real.log w) * (cubicQ a Δ / y) +
            ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
            (8 * cDeltaT / Real.log w) * (cubicQ a Δ / y) ≤
            (cStepT / Real.log w) * (cubicQ a Δ / y) := by
          have hqyn : 0 ≤ cubicQ a Δ / y := div_nonneg hQa_nn (by linarith only [hy1])
          have h1 : 4 * cA + (2 * CM + 1) + 8 * cDeltaT ≤ cStepT := by
            unfold cStepT cDeltaT cA; linarith only [CM_pos]
          have h2 : (4 * cA + (2 * CM + 1) + 8 * cDeltaT) / Real.log w ≤ cStepT / Real.log w :=
            div_le_div_of_nonneg_right h1 hlw.le
          have h3 := mul_le_mul_of_nonneg_right h2 hqyn
          linarith only [h3, show (4 * cA + (2 * CM + 1) + 8 * cDeltaT) / Real.log w * (cubicQ a Δ / y) =
            (4 * cA / Real.log w) * (cubicQ a Δ / y) + ((2 * CM + 1) / Real.log w) * (cubicQ a Δ / y) +
            (8 * cDeltaT / Real.log w) * (cubicQ a Δ / y) by ring]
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
        have hK2_bound : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
            Ck * (1 + cStepT / Real.log w) / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (cubicQ a Δ / y) -
              Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (Δ * (R0 - W) ^ 2 / W) := by
          rw [hPhi_a1]
          have h1 : (Δ * R0 ^ 2 * (∑ q ∈ SW, (1 : ℝ) / ((q : ℝ) * pExp w q)) -
              Δ * (∑ q ∈ SW, pExp w q / (q : ℝ))) +
              (cDeltaT / Real.log w) * cubicQ (a + y) Δ * (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) ≤
              (1 + cStepT / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W := by
            linarith only [hpart1_le, herr3, hstep_le,
              show (1 + cStepT / Real.log w) * (cubicQ a Δ / y) = cubicQ a Δ / y + (cStepT / Real.log w) * (cubicQ a Δ / y) by ring]
          have h2 := hOdd_sum.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
          linarith only [h2, show Ck / G ^ 2 * (1 / tiltPhi X G) *
              ((1 + cStepT / Real.log w) * (cubicQ a Δ / y) - Δ * (R0 - W) ^ 2 / W) =
            Ck * (1 + cStepT / Real.log w) / G ^ 2 * (1 / tiltPhi X G) * (cubicQ a Δ / y) -
              Ck / G ^ 2 * (1 / tiltPhi X G) * (Δ * (R0 - W) ^ 2 / W) by ring]
        by_cases hlt : a + Δ + y < G - X
        · have he2_zero : evenMassTwo w z G a Δ p = 0 := by
            have hlt' : a + Δ + y < G - Real.log z / Real.log w := by rwa [hz_log]
            exact evenMassTwo_eq_zero_of_lt hw1 a Δ hlt'
          have hW_pos : 0 < W := by linarith only [hy1, hyW]
          have hdef_nn : 0 ≤ Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (Δ * (R0 - W) ^ 2 / W) := by positivity
          linarith only [hdecomp, he2_zero, hK2_bound, hdef_nn]
        · push Not at hlt
          have hW_eq : W = (G - a - y) / 3 := by
            dsimp [W, V]
            have h1 : (G - a - y) / 3 ≤ a + y + Δ := by linarith only [hlt, hG_lo, hX, hΔ_le, hΔ_pos]
            have h2 : (G - a - y) / 3 ≤ X := by linarith only [hlt, hX, hΔ_le]
            have h3 : (G - a - y) / 3 ≤ R0 := by linarith only [hR0_gt, hlt, hG_lo, hX, hΔ_le, hΔ_pos]
            rw [min_eq_right h1, min_eq_left h2, min_eq_left h3]
          have hR0W : G / 12 ≤ R0 - W := by linarith only [hR0_gt, hlt, h4X, hG_lo, hX, hΔ_le, hW_eq]
          have hW_pos : 0 < W := by linarith only [hy1, hyW]
          have hPhi_half := hPhi_div_ge_half hlt
          have hdef_ge : (Ck / 288) * Δ / W ≤
              Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (Δ * (R0 - W) ^ 2 / W) := by
            have hsq : G ^ 2 / 144 ≤ (R0 - W) ^ 2 := by nlinarith only [hR0W, hGpos]
            have h1 : (Ck / 288) * Δ / W = Ck / G ^ 2 * (1 / 2) * (Δ * (G ^ 2 / 144) / W) := by field_simp; ring
            rw [h1]
            refine mul_le_mul (mul_le_mul_of_nonneg_left hPhi_half (by positivity))
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hΔ_pos.le) hW_pos.le)
              (by positivity) (by positivity)
          have hmax_ge : 2 * W ≤ max y (G - a - Δ - y) := by
            have h1 : 3 * W = G - a - y := by rw [hW_eq]; ring
            have hW1 : 1 < W := hy1.trans hyW
            have h2 : 2 * W ≤ G - a - Δ - y := by linarith only [h1, hW1, hΔ_le]
            exact h2.trans (le_max_right _ _)
          have he2 := evenMassTwo_le G hw a hp
          have hcm0 : 0 ≤ CM := CM_pos.le
          have he2_le : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / (2 * W) :=
            he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith only [hW_pos]) hmax_ge)
          have hdom : (4 * CM + 4) * Δ / (2 * W) ≤ (Ck / 288) * Δ / W := by
            have h1 : (4 * CM + 4) * Δ / (2 * W) = ((4 * CM + 4) / 2) * (Δ / W) := by ring
            have h2 : (Ck / 288) * Δ / W = (Ck / 288) * (Δ / W) := by ring
            rw [h1, h2]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            unfold cInitT at hCk_ge; linarith only [hCk_ge, CM_pos]
          linarith only [hdecomp, hK2_bound, hdef_ge, he2_le, hdom]
      · -- Case 2: a + y > 4 * X, so a > 3 * X and V ≤ X; use 3-factor bound directly!
        push Not at h4X
        have ha3X : 3 * X < a := by linarith
        let SV := (primeSet w z).filter (fun q => y < pExp w q ∧ pExp w q ≤ V)
        have hOdd_sum : ∑ q ∈ (primeSet w z).filter (p < ·),
            (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
            Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) *
              (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
              (∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q)) := by
          rw [Finset.mul_sum]
          have hq_step : ∀ q ∈ (primeSet w z).filter (p < ·),
              (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q ≤
              if y < pExp w q ∧ pExp w q ≤ V then
                Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) *
                  (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                  ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0 := by
            intro q hq
            have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
            have hpq : p < q := (mem_filter.mp hq).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
            have hy_lt_q : y < pExp w q := by
              unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
            have hq1 : 1 < pExp w q := (mem_primeSet_spec hw1 hqP).2.2.2.1
            have hqX : pExp w q ≤ X := by have := (mem_primeSet_spec hw1 hqP).2.2.2.2; rwa [hz_log] at this
            have ho := hOdd (a + y) (by linarith) q hqP
            have hmul := mul_le_mul_of_nonneg_left ho (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
            refine hmul.trans ?_
            by_cases hVcond : pExp w q < a + y + Δ ∧ a + y < G - 3 * pExp w q
            · have hVq : y < pExp w q ∧ pExp w q ≤ V :=
                ⟨hy_lt_q, le_min (le_min hVcond.1.le (by linarith [hVcond.2])) hqX⟩
              rw [if_pos hVcond, if_pos hVq]
              have hmax_le : max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) ≤ cubicQ (a + y) Δ / pExp w q :=
                max_le (div_nonneg hQay_nn (by linarith)) (by nlinarith)
              have hsum_le : max 0 (cubicQ (a + y) Δ / pExp w q - Δ * pExp w q) +
                  cDeltaT / Real.log w * (cubicQ (a + y) Δ / pExp w q) ≤
                  (1 + cDeltaT / Real.log w) * (cubicQ (a + y) Δ / pExp w q) := by linarith
              have hPhi_ay := tiltPhi_pos X (a + y)
              have h1 := mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G)))
                (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
              refine h1.trans (le_of_eq ?_); ring
            · rw [if_neg hVcond, mul_zero, mul_zero]
              split_ifs with hVq
              · have := tiltPhi_pos X (a + y); have := cDeltaT_pos; positivity
              · exact le_refl 0
          have h1 := Finset.sum_le_sum hq_step
          have h2 : ∑ q ∈ (primeSet w z).filter (p < ·),
              (if y < pExp w q ∧ pExp w q ≤ V then
                Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) *
                  (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                  ((1 : ℝ) / ((q : ℝ) * pExp w q))
              else 0) =
              ∑ q ∈ SV, Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) *
                (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                ((1 : ℝ) / ((q : ℝ) * pExp w q)) := by
            rw [← Finset.sum_filter]
            congr 1; ext q; simp only [SV, mem_filter]
            constructor
            · rintro ⟨⟨hqP, _⟩, hyq, hqV⟩; exact ⟨hqP, hyq, hqV⟩
            · rintro ⟨hqP, hyq, hqV⟩
              have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hqP).1.pos
              have hpq : p < q := by
                unfold y pExp at hyq
                exact_mod_cast (Real.log_lt_log_iff hp_pos hq_pos).mp ((div_lt_div_iff_of_pos_right hlw).mp hyq)
              exact ⟨⟨hqP, hpq⟩, hyq, hqV⟩
          exact h1.trans_eq h2
        have hmV : ∑ q ∈ SV, (1 : ℝ) / ((q : ℝ) * pExp w q) ≤
            (1 / y - 1 / V) + cA / (y ^ 2 * Real.log w) := by
          unfold pExp cA
          exact sum_inv_p_mul_e_le hw hy1.le hyV SV (fun q hq => by
            obtain ⟨hqP, hlo, hhi⟩ := mem_filter.mp hq
            exact ⟨(mem_primeSet_spec hw1 hqP).1, hlo, hhi⟩)
        have hPhi_ratio_le2 : tiltPhi X (a + y) / tiltPhi X a ≤ 2 := by
          have h1 := tiltPhi_div_le (a := a) hXpos (by linarith : 0 ≤ y)
          have h2 : y / (8 * X) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          have h3 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
            have hexp1 : Real.exp (1 / 8 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
        have hQ4 : cubicQ (a + y) Δ ≤ 4 * cubicQ a Δ := by
          rw [cubicQ_eq, cubicQ_eq]
          have h1 : (a + y) ^ 2 + (a + y) * Δ + Δ ^ 2 / 3 ≤
              4 * (a ^ 2 + a * Δ + Δ ^ 2 / 3) := by nlinarith only [hy_le_a, hy1, hΔ_pos]
          have h2 := mul_le_mul_of_nonneg_left h1 hΔ_pos.le
          linarith only [h2]
        have h3f_main : (tiltPhi X (a + y) / tiltPhi X a) * cubicQ (a + y) Δ * (1 / y - 1 / X) ≤
            cubicQ a Δ / y := by
          have hphi := tiltPhi_div_le (a := a) hXpos (by linarith : 0 ≤ y)
          have hq_rat := cubicQ_shift_le_ratio (by linarith : 0 < a) (by linarith : 0 ≤ y) hΔ_pos.le
          have hinv_eq : 1 / y - 1 / X = (1 - y / X) / y := by
            have hy0 : y ≠ 0 := by linarith
            field_simp
          have h3f := (three_factor_exp_le hXpos (by linarith : 0 < y) hyX ha3X).trans
            (Real.exp_le_one_iff.mpr (by
              have hnn : 0 ≤ 5 * y / (24 * X) := by positivity
              have : -(5 * y) / (24 * X) = -(5 * y / (24 * X)) := by ring
              linarith))
          have h1yX : 0 ≤ 1 - y / X := by have : y / X ≤ 1 := (div_le_one hXpos).mpr hyX; linarith
          rw [hinv_eq]
          have h1 := mul_le_mul hphi hq_rat hQay_nn (Real.exp_pos _).le
          have h2 := mul_le_mul_of_nonneg_right h1 (div_nonneg h1yX (by linarith : 0 ≤ y))
          have h3 := mul_le_mul_of_nonneg_right h3f (div_nonneg hQa_nn (by linarith : 0 ≤ y))
          linarith [show Real.exp (y / (8 * X)) * ((1 + y / a) ^ 2 * cubicQ a Δ) * ((1 - y / X) / y) =
            Real.exp (y / (8 * X)) * (1 + y / a) ^ 2 * (1 - y / X) * (cubicQ a Δ / y) by ring]
        have hprod_le : (tiltPhi X (a + y) / tiltPhi X a) * (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
            ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w)) ≤
            (1 + cStepT / Real.log w) * (cubicQ a Δ / y) := by
          have hcA_nn : 0 ≤ cA := by unfold cA; linarith only [CM_pos]
          have h1yX_nn : 0 ≤ 1 / y - 1 / X := by
            rw [sub_nonneg]; exact one_div_le_one_div_of_le (by linarith) hyX
          have h2 : (tiltPhi X (a + y) / tiltPhi X a) * cubicQ (a + y) Δ ≤ 8 * cubicQ a Δ := by
            have := mul_le_mul hPhi_ratio_le2 hQ4 hQay_nn (by norm_num); linarith
          have hcA_bound : (tiltPhi X (a + y) / tiltPhi X a) * cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w)) ≤
              (8 * cA / Real.log w) * (cubicQ a Δ / y) := by
            have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
            have hle : cA / (y ^ 2 * Real.log w) ≤ cA / (y * Real.log w) :=
              div_le_div_of_nonneg_left hcA_nn (by positivity) (mul_le_mul_of_nonneg_right hy2 hlw.le)
            calc (tiltPhi X (a + y) / tiltPhi X a) * cubicQ (a + y) Δ * (cA / (y ^ 2 * Real.log w))
                ≤ (8 * cubicQ a Δ) * (cA / (y * Real.log w)) :=
                  mul_le_mul h2 hle (by positivity) (by positivity)
              _ = (8 * cA / Real.log w) * (cubicQ a Δ / y) := by ring
          have hsum_in : (tiltPhi X (a + y) / tiltPhi X a) * cubicQ (a + y) Δ *
              ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w)) ≤
              (1 + 8 * cA / Real.log w) * (cubicQ a Δ / y) := by
            rw [mul_add]; linarith [show (1 + 8 * cA / Real.log w) * (cubicQ a Δ / y) =
              cubicQ a Δ / y + (8 * cA / Real.log w) * (cubicQ a Δ / y) by ring]
          have hmul_cD := mul_le_mul_of_nonneg_left hsum_in (by have := cDeltaT_pos; positivity : 0 ≤ 1 + cDeltaT / Real.log w)
          have hrearr : (1 + cDeltaT / Real.log w) *
              ((tiltPhi X (a + y) / tiltPhi X a) * cubicQ (a + y) Δ *
                ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w))) =
              (tiltPhi X (a + y) / tiltPhi X a) * (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w)) := by ring
          rw [hrearr] at hmul_cD
          have h8cA_le1 : 8 * cA / Real.log w ≤ 8 := by
            rw [div_le_iff₀ hlw]; nlinarith [hlw_cA, hcA_nn]
          have hstep_ineq : (1 + cDeltaT / Real.log w) * (1 + 8 * cA / Real.log w) ≤
              1 + cStepT / Real.log w := by
            have h1 : (1 + cDeltaT / Real.log w) * (1 + 8 * cA / Real.log w) =
                1 + (8 * cA + cDeltaT + cDeltaT * (8 * cA / Real.log w)) / Real.log w := by
              field_simp; ring
            rw [h1]
            have h2 : cDeltaT * (8 * cA / Real.log w) ≤ 8 * cDeltaT := by
              nlinarith [cDeltaT_pos]
            have h3 : 8 * cA + cDeltaT + cDeltaT * (8 * cA / Real.log w) ≤ cStepT := by
              unfold cStepT; linarith [CM_pos, cDeltaT_pos, hcA_nn]
            have h4 := div_le_div_of_nonneg_right h3 hlw.le
            linarith
          have hqyn : 0 ≤ cubicQ a Δ / y := div_nonneg hQa_nn (by linarith)
          exact hmul_cD.trans (by
            have := mul_le_mul_of_nonneg_right hstep_ineq hqyn
            linarith [show (1 + cDeltaT / Real.log w) * ((1 + 8 * cA / Real.log w) * (cubicQ a Δ / y)) =
              ((1 + cDeltaT / Real.log w) * (1 + 8 * cA / Real.log w)) * (cubicQ a Δ / y) by ring])
        by_cases hlt : a + Δ + y < G - X
        · have he2_zero : evenMassTwo w z G a Δ p = 0 := by
            have hlt' : a + Δ + y < G - Real.log z / Real.log w := by rwa [hz_log]
            exact evenMassTwo_eq_zero_of_lt hw1 a Δ hlt'
          have hinv_le : 1 / y - 1 / V ≤ 1 / y - 1 / X := by
            have : 1 / X ≤ 1 / V := one_div_le_one_div_of_le hV_pos hV_le_X
            linarith
          have hsum_bound := (hOdd_sum.trans (mul_le_mul_of_nonneg_left (hmV.trans (add_le_add hinv_le le_rfl))
            (by have := tiltPhi_pos X (a + y); have := cDeltaT_pos; positivity)))
          have hrearr : Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) * (1 + cDeltaT / Real.log w) *
              cubicQ (a + y) Δ * ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w)) =
              Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) *
                ((tiltPhi X (a + y) / tiltPhi X a) * (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                  ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w))) := by
            field_simp [hPhiA_pos.ne', hPhiG_pos.ne']
          rw [hrearr] at hsum_bound
          have hfin := hsum_bound.trans (mul_le_mul_of_nonneg_left hprod_le (by positivity))
          linarith only [hdecomp, he2_zero, hfin,
            show Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) * ((1 + cStepT / Real.log w) * (cubicQ a Δ / y)) =
              Ck * (1 + cStepT / Real.log w) / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (cubicQ a Δ / y) by ring]
        · push Not at hlt
          have hV_eq : V = (G - a - y) / 3 := by
            dsimp [V]
            have h1 : (G - a - y) / 3 ≤ a + y + Δ := by linarith only [hlt, h4X, hX, hΔ_le, hΔ_pos]
            have h2 : (G - a - y) / 3 ≤ X := by linarith only [hlt, hX, hΔ_le]
            rw [min_eq_right h1, min_eq_left h2]
          have hV_le_halfX : V ≤ X / 2 := by rw [hV_eq]; linarith only [hlt, hX, hΔ_le]
          have hinv_split : 1 / y - 1 / V ≤ (1 / y - 1 / X) - 1 / (2 * V) := by
            have h1 : 1 / (2 * V) ≤ 1 / V - 1 / X := by
              have h2 : 1 / X ≤ 1 / (2 * V) := one_div_le_one_div_of_le (by positivity) (by linarith)
              have h3 : 1 / V - 1 / (2 * V) = 1 / (2 * V) := by field_simp; ring
              linarith
            linarith
          have hsum_bound := hOdd_sum.trans (mul_le_mul_of_nonneg_left (hmV.trans (add_le_add hinv_split le_rfl))
            (by have := tiltPhi_pos X (a + y); have := cDeltaT_pos; positivity))
          have hsplit_eq : Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) * (1 + cDeltaT / Real.log w) *
              cubicQ (a + y) Δ * (((1 / y - 1 / X) - 1 / (2 * V)) + cA / (y ^ 2 * Real.log w)) =
              Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) *
                ((tiltPhi X (a + y) / tiltPhi X a) * (1 + cDeltaT / Real.log w) * cubicQ (a + y) Δ *
                  ((1 / y - 1 / X) + cA / (y ^ 2 * Real.log w))) -
              Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) * (1 + cDeltaT / Real.log w) *
                cubicQ (a + y) Δ / (2 * V) := by
            field_simp [hPhiA_pos.ne', hPhiG_pos.ne']; ring
          rw [hsplit_eq] at hsum_bound
          have hPhi_ay_ge : (1 / 2 : ℝ) ≤ tiltPhi X (a + y) / tiltPhi X G := by
            have h1 := hPhi_div_ge_half hlt
            have hmono : tiltPhi X a ≤ tiltPhi X (a + y) := by
              unfold tiltPhi; apply Real.exp_le_exp.mpr
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact max_le_max_right 0 (by linarith)
            exact h1.trans (div_le_div_of_nonneg_right hmono hPhiG_pos.le)
          have hay_ge_halfG : G / 2 ≤ a + y := by linarith only [hlt, h4X, hX, hΔ_le]
          have hQay_ge : Δ * (G ^ 2 / 4) ≤ cubicQ (a + y) Δ := by
            have h1 := cubicQ_ge_mul_sq (by linarith : 0 ≤ a + y) hΔ_pos.le
            have h2 : G ^ 2 / 4 ≤ (a + y) ^ 2 := by nlinarith only [hay_ge_halfG, hGpos]
            nlinarith only [h1, h2, hΔ_pos]
          have hdef_ge : (Ck / 16) * Δ / V ≤
              Ck / G ^ 2 * (tiltPhi X (a + y) / tiltPhi X G) * (1 + cDeltaT / Real.log w) *
                cubicQ (a + y) Δ / (2 * V) := by
            have h1 : (Ck / 16) * Δ / V = Ck / G ^ 2 * (1 / 2) * 1 * (Δ * (G ^ 2 / 4)) / (2 * V) := by
              field_simp; ring
            rw [h1]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have hcD1 : 1 ≤ 1 + cDeltaT / Real.log w := by have := cDeltaT_pos; linarith [div_nonneg this.le hlw.le]
            exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hPhi_ay_ge (by positivity))
              hcD1 (by norm_num) (by positivity)) hQay_ge (by positivity) (by positivity)
          have hmax_ge : 2 * V ≤ max y (G - a - Δ - y) := by
            have h1 : 3 * V = G - a - y := by rw [hV_eq]; ring
            have hV1 : 1 < V := hy1.trans hyV
            have h2 : 2 * V ≤ G - a - Δ - y := by linarith only [h1, hV1, hΔ_le]
            exact h2.trans (le_max_right _ _)
          have he2 := evenMassTwo_le G hw a hp
          have hcm0 : 0 ≤ CM := CM_pos.le
          have he2_le : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / (2 * V) :=
            he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith only [hV_pos]) hmax_ge)
          have hdom : (4 * CM + 4) * Δ / (2 * V) ≤ (Ck / 16) * Δ / V := by
            have h1 : (4 * CM + 4) * Δ / (2 * V) = ((4 * CM + 4) / 2) * (Δ / V) := by ring
            have h2 : (Ck / 16) * Δ / V = (Ck / 16) * (Δ / V) := by ring
            rw [h1, h2]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            unfold cInitT at hCk_ge; linarith only [hCk_ge, CM_pos]
          have hterm1 := mul_le_mul_of_nonneg_left hprod_le (by positivity : 0 ≤ Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G))
          linarith only [hdecomp, hsum_bound, hterm1, hdef_ge, he2_le, hdom,
            show Ck / G ^ 2 * (tiltPhi X a / tiltPhi X G) * ((1 + cStepT / Real.log w) * (cubicQ a Δ / y)) =
              Ck * (1 + cStepT / Real.log w) / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (cubicQ a Δ / y) by ring]
    · push Not at hyV
      have hsum_zero : ∑ q ∈ (primeSet w z).filter (p < ·),
          (q : ℝ)⁻¹ * oddMass w z G k (a + y) Δ q = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqP : q ∈ primeSet w z := (mem_filter.mp hq).1
        have hpq : p < q := (mem_filter.mp hq).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_spec.1.pos
        have hy_lt_q : y < pExp w q := by
          unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hp_pos (by exact_mod_cast hpq)) hlw
        have hqX : pExp w q ≤ X := by have := (mem_primeSet_spec hw1 hqP).2.2.2.2; rwa [hz_log] at this
        have hV_lt_q : V < pExp w q := hyV.trans_lt hy_lt_q
        have hout : G - 3 * pExp w q ≤ a + y ∨ a + y + Δ ≤ pExp w q := by
          dsimp [V] at hV_lt_q
          rcases min_cases (min (a + y + Δ) ((G - a - y) / 3)) X with ⟨hmin, _⟩ | ⟨hmin, _⟩
          · rw [hmin] at hV_lt_q
            rcases min_cases (a + y + Δ) ((G - a - y) / 3) with ⟨hmin2, _⟩ | ⟨hmin2, _⟩
            · rw [hmin2] at hV_lt_q; exact Or.inr hV_lt_q.le
            · rw [hmin2] at hV_lt_q; exact Or.inl (by linarith)
          · rw [hmin] at hV_lt_q; linarith
        rw [oddMass_zero_of_out hw1 k (a + y) Δ hqP hout, mul_zero]
      rw [hsum_zero, add_zero] at hdecomp
      by_cases hlt : a + Δ + y < G - X
      · have he2_zero : evenMassTwo w z G a Δ p = 0 := by
          have hlt' : a + Δ + y < G - Real.log z / Real.log w := by rwa [hz_log]
          exact evenMassTwo_eq_zero_of_lt hw1 a Δ hlt'
        rw [he2_zero] at hdecomp
        have hstep_pos : 0 < 1 + cStepT / Real.log w := by have := cStepT_pos; positivity
        exact hdecomp.trans (by positivity)
      · push Not at hlt
        have ha_ge : G / 8 ≤ a := by
          by_cases hG4 : G ≤ 4 * X
          · linarith only [hlt, hact.1, hG_lo, hG4, hX, hΔ_le]
          · push Not at hG4; linarith only [hlt, hyX, hG4, hX, hΔ_le]
        have hq_ge : Δ * (G ^ 2 / 64) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq (by linarith : 0 ≤ a) hΔ_pos.le
          have h2 : G ^ 2 / 64 ≤ a ^ 2 := by nlinarith only [ha_ge, hGpos]
          nlinarith only [h1, h2, hΔ_pos]
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
        have hPhi_half := hPhi_div_ge_half hlt
        have hstep_ge1 : 1 ≤ 1 + cStepT / Real.log w := by
          have := cStepT_pos; linarith [div_nonneg this.le hlw.le]
        have hCk_succ : cInitT ≤ Ck * (1 + cStepT / Real.log w) := by nlinarith
        have hrhs : (cInitT / 128) * Δ / y ≤
            Ck * (1 + cStepT / Real.log w) / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (cubicQ a Δ / y) := by
          have h1 : (cInitT / 128) * Δ / y = cInitT / G ^ 2 * (1 / 2) * (Δ * (G ^ 2 / 64) / y) := by
            field_simp; ring
          rw [h1]
          exact mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right hCk_succ (sq_nonneg G))
            hPhi_half (by norm_num) (by positivity))
            (div_le_div_of_nonneg_right hq_ge (by linarith)) (by positivity) (by positivity)
        have hdom : (4 * CM + 4) * Δ / y ≤ (cInitT / 128) * Δ / y := by
          have : 4 * CM + 4 ≤ cInitT / 128 := by unfold cInitT; linarith only [CM_pos]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hΔ_pos.le) (by linarith)
        linarith only [hdecomp, he2', hdom, hrhs]
  · rw [if_neg hact, mul_zero]
    have hout : G - 2 * y ≤ a ∨ a + Δ < 2 * y := by
      by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
    rw [evenMass_zero_of_out hw1 (k + 1) a Δ hp hout]

set_option maxHeartbeats 800000 in
lemma evenMass_tilt_barrier_le {w X G : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hX : 20 ≤ X) (hG_lo : (19 : ℝ) / 10 * X ≤ G)
    (m : ℕ) (hm : 1 ≤ m) :
    let z := w ^ X
    let Δ := 1 / Real.log w
    ∀ (a : ℝ), 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      evenMass w z G m a Δ p ≤
        cInitT * (1 + cStepT / Real.log w) ^ (m - 1) / G ^ 2 * (tiltPhi X a / tiltPhi X G) *
          (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) := by
  intro z Δ
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hXpos : 0 < X := by linarith
  have hGpos : 0 < G := by linarith
  have hz_log : Real.log z / Real.log w = X := by
    dsimp [z]; rw [Real.log_rpow hw0]; field_simp
  have hstep_ge1 : 1 ≤ 1 + cStepT / Real.log w := by
    have : 0 ≤ cStepT / Real.log w := div_nonneg cStepT_pos.le hlw.le; linarith
  induction m, hm using Nat.le_induction with
  | base =>
    intro a ha p hp
    simp only [Nat.sub_self, pow_zero, mul_one]
    have heq_two : evenMass w z G 1 a Δ p = evenMassTwo w z G a Δ p := by
      unfold evenMass evenMassTwo; congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext d; simp only [mem_filter]
      constructor
      · rintro ⟨hd, _, h2, hle, hrest⟩; exact ⟨hd, by omega, hrest⟩
      · rintro ⟨hd, hc2, hrest⟩; exact ⟨hd, by rw [hc2]; exact even_two, by omega, by omega, hrest⟩
    by_cases hact : 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p
    · rw [if_pos hact, heq_two]
      let y := pExp w p
      have hp_spec := mem_primeSet_spec hw1 hp
      have hy1 : 1 < y := hp_spec.2.2.2.1
      have hyX : y ≤ X := by have := hp_spec.2.2.2.2; rwa [hz_log] at this
      have ha_nn : 0 ≤ a := by linarith
      by_cases hlt : a + Δ + y < G - X
      · have hlt' : a + Δ + y < G - Real.log z / Real.log w := by rwa [hz_log]
        rw [evenMassTwo_eq_zero_of_lt hw1 a Δ hlt']
        have := cubicQ_nonneg ha_nn hΔ_pos.le
        have := cInitT_pos; have := tiltPhi_pos X a; have := tiltPhi_pos X G
        positivity
      · push Not at hlt
        have ha_ge : G / 8 ≤ a := by
          by_cases hG4 : G ≤ 4 * X
          · linarith only [hlt, hact.1, hG_lo, hG4, hX, hΔ_le]
          · push Not at hG4; linarith only [hlt, hyX, hG4, hX, hΔ_le]
        have hq_ge : Δ * (G ^ 2 / 64) ≤ cubicQ a Δ := by
          have h1 := cubicQ_ge_mul_sq ha_nn hΔ_pos.le
          have h2 : G ^ 2 / 64 ≤ a ^ 2 := by nlinarith only [ha_ge, hGpos]
          nlinarith only [h1, h2, hΔ_pos]
        have hPhi_half : (1 / 2 : ℝ) ≤ tiltPhi X a / tiltPhi X G := by
          have h1 := tiltPhi_div_ge hXpos (by linarith : a ≤ G)
          have h2 : -(1 / 2 : ℝ) ≤ (a - G) / (8 * X) := by
            rw [le_div_iff₀ (by positivity : 0 < 8 * X)]; linarith
          have h3 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            rw [Real.exp_neg]
            have hlt' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
              have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              have he3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
            have := inv_anti₀ (Real.exp_pos _) hlt'
            linarith
          exact h3.trans ((Real.exp_le_exp.mpr h2).trans h1)
        have he2 := evenMassTwo_le G hw a hp
        have hcm0 : 0 ≤ CM := CM_pos.le
        have he2' : evenMassTwo w z G a Δ p ≤ (4 * CM + 4) * Δ / y :=
          he2.trans (div_le_div_of_nonneg_left (by positivity) (by linarith) (le_max_left _ _))
        have hrhs : (cInitT / 128) * Δ / y ≤
            cInitT / G ^ 2 * (tiltPhi X a / tiltPhi X G) * (cubicQ a Δ / y) := by
          have h1 : (cInitT / 128) * Δ / y = cInitT / G ^ 2 * (1 / 2) * (Δ * (G ^ 2 / 64) / y) := by
            field_simp; ring
          rw [h1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hPhi_half (by have := cInitT_pos; positivity))
            (div_le_div_of_nonneg_right hq_ge (by linarith)) (by positivity)
            (by have := cInitT_pos; have := tiltPhi_pos X a; have := tiltPhi_pos X G; positivity)
        have hdom : (4 * CM + 4) * Δ / y ≤ (cInitT / 128) * Δ / y := by
          have : 4 * CM + 4 ≤ cInitT / 128 := by unfold cInitT; linarith only [CM_pos]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hΔ_pos.le) (by linarith)
        linarith only [he2', hdom, hrhs]
    · rw [if_neg hact, mul_zero]
      have hout : G - 2 * pExp w p ≤ a ∨ a + Δ < 2 * pExp w p := by
        by_contra h; push Not at h; exact hact ⟨h.2, h.1⟩
      rw [evenMass_zero_of_out hw1 1 a Δ hp hout]
  | succ k hk ih =>
    let Ck : ℝ := cInitT * (1 + cStepT / Real.log w) ^ (k - 1)
    have hCk_ge : cInitT ≤ Ck := by
      dsimp [Ck]; have hpow : 1 ≤ (1 + cStepT / Real.log w) ^ (k - 1) := one_le_pow₀ hstep_ge1
      nlinarith [cInitT_pos]
    have hCk_pos : 0 < Ck := cInitT_pos.trans_le hCk_ge
    have hOdd := oddMass_step_of_even_tilt hw hlw_ge hX hG_lo hCk_pos k ih
    have hEven := evenMass_step_of_odd_tilt hw hlw_ge hX hG_lo hCk_ge k hOdd
    intro a ha p hp
    have hpow_eq : cInitT * (1 + cStepT / Real.log w) ^ (k + 1 - 1) =
        Ck * (1 + cStepT / Real.log w) := by
      dsimp [Ck]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow_eq]
    exact hEven a ha p hp

noncomputable def cSlab : ℝ := 4 * (1 + cDeltaT) * cInitT * Real.exp (22 * cStepT)

lemma cSlab_pos : 0 < cSlab := by
  unfold cSlab; have := cDeltaT_pos; have := cInitT_pos; positivity

lemma cSlab_ge_one : 1 ≤ cSlab := by
  unfold cSlab
  have h1 : 1 ≤ 1 + cDeltaT := by linarith [cDeltaT_pos]
  have h2 : 1 ≤ cInitT := by unfold cInitT; linarith [CM_pos]
  have h3 : 1 ≤ Real.exp (22 * cStepT) := Real.one_le_exp (by have := cStepT_pos; positivity)
  have h12 : 1 ≤ (1 + cDeltaT) * cInitT := one_le_mul_of_one_le_of_one_le h1 h2
  have h123 : 1 ≤ (1 + cDeltaT) * cInitT * Real.exp (22 * cStepT) := one_le_mul_of_one_le_of_one_le h12 h3
  linarith [show 4 * (1 + cDeltaT) * cInitT * Real.exp (22 * cStepT) =
    4 * ((1 + cDeltaT) * cInitT * Real.exp (22 * cStepT)) by ring]

noncomputable def cTilt : ℝ := 100 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT)

lemma cTilt_pos : 0 < cTilt := by
  unfold cTilt; have := cDeltaT_pos; have := cInitT_pos; have := Real.exp_pos (25 * cStepT); positivity

set_option maxHeartbeats 1200000 in
lemma tree_tilt_compact_mass_le {w X G k : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w)
    (hX : 20 ≤ X) (hG_lo : (19 : ℝ) / 10 * X ≤ G)
    (hG_k : 4 * k ≤ G)
    (hlogG : Real.log G ≤ 2 * Real.log w)
    (hk : 3 ≤ k) :
    let z := w ^ X
    ∑ d ∈ (admTree w z G).filter (fun d => gapOf w G d ≤ k), (prodR d)⁻¹ ≤
      cTilt * (k + 1) ^ 3 / G ^ 2 * Real.exp (-G / (16 * X)) := by
  intro z
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge
  have hlw_step : 16 * cStepT ≤ Real.log w := ((le_max_right _ _).trans (le_max_right _ _)).trans hlw_ge
  have hlw_ge' : max 4 (cA + 1) ≤ Real.log w := max_le hlw4 hlw_cA
  have hlw_cm : 4 * CM + 2 ≤ Real.log w := by unfold cA at hlw_cA; linarith [CM_pos]
  have hXpos : 0 < X := by linarith
  have hGpos : 0 < G := by linarith
  have hz_log : Real.log z / Real.log w = X := by
    dsimp [z]; rw [Real.log_rpow hw0]; field_simp
  have hz4 : 4 ≤ z := by
    calc (4 : ℝ) = 4 ^ (1 : ℝ) := (Real.rpow_one 4).symm
      _ ≤ w ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hw (by norm_num)
      _ ≤ w ^ X := Real.rpow_le_rpow_of_exponent_le hw1.le (by linarith)
  let Δ := 1 / Real.log w
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ_le : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hlogG_ge2 : 2 ≤ Real.log G := by
    have he2 : Real.exp 2 ≤ 38 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans (by linarith : 38 ≤ G))
    rwa [Real.log_exp] at this
  let M := ⌈10 * Real.log G + G / (4 * X)⌉₊
  have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 10 * Real.log G + G / (4 * X) ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le : (M : ℝ) ≤ 10 * Real.log G + G / (4 * X) + 1 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log G + G / (4 * X) by positivity)]
  -- Split Sk into 2 ≤ card ≤ 2*M and card > 2*M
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
        have hep : pExp w p ≤ X := by have := (mem_primeSet_spec hw1 hpP).2.2.2.2; rwa [hz_log] at this
        unfold gapOf at hgk; rw [Finset.sum_singleton] at hgk
        linarith
    by_cases hM : d.card ≤ 2 * M
    · exact mem_union_left _ (mem_filter.mpr ⟨hd, hcard2, hM⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd, by omega⟩)
  have hsum_split : ∑ d ∈ Sk, (prodR d)⁻¹ ≤ (∑ d ∈ Sk_mid, (prodR d)⁻¹) + ∑ d ∈ Sk_hi, (prodR d)⁻¹ := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hSk_sub
      (fun d _ _ => by unfold prodR; positivity)
    exact h1.trans (sum_union_le_of_nonneg (f := fun d => (prodR d)⁻¹) (fun d => by unfold prodR; positivity))
  -- Tail bound for d.card > 2 * M:
  have hhi_le : ∑ d ∈ Sk_hi, (prodR d)⁻¹ ≤ 2 / G ^ 2 * Real.exp (-G / (16 * X)) := by
    have hsub_hi : Sk_hi ⊆ (primeSet w z).powerset.filter (fun d => 2 * M ≤ d.card) := by
      intro d hd
      obtain ⟨hdSk, hgt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hdSk).1).1, by omega⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg (f := fun d => (prodR d)⁻¹) hsub_hi
      (fun d _ _ => by unfold prodR; positivity)).trans ?_
    let K := 2 * M
    have hS : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ 2 * Real.log X := by
      have := sum_primeSet_inv_le hw hz4 (by rwa [hz_log]) hlw_cm
      rwa [hz_log] at this
    have hS_le : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ ≤ 2 * Real.log G :=
      hS.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hXpos (by linarith)) (by norm_num))
    have hS_nn : 0 ≤ ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
    have hK_ge : 20 * Real.log G + G / (2 * X) ≤ (K : ℝ) := by
      dsimp [K]; push_cast
      linarith [hM_ge, show 2 * (10 * Real.log G + G / (4 * X)) = 20 * Real.log G + G / (2 * X) by ring]
    let N := (primeSet w z).card
    have hpart : (primeSet w z).powerset.filter (fun d => K ≤ d.card) =
        (Finset.Icc K N).biUnion (fun j => (primeSet w z).powersetCard j) := by
      ext d; simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
      constructor
      · rintro ⟨hd, hK⟩; exact ⟨d.card, ⟨hK, Finset.card_le_card hd⟩, hd, rfl⟩
      · rintro ⟨j, ⟨hK, _⟩, hd, rfl⟩; exact ⟨hd, hK⟩
    have hpw : (Finset.Icc K N : Set ℕ).PairwiseDisjoint (fun j => (primeSet w z).powersetCard j) := by
      intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro d hi hj; exact hij ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
    rw [hpart, Finset.sum_biUnion hpw]
    have hterm : ∀ j ∈ Finset.Icc K N, ∑ d ∈ (primeSet w z).powersetCard j, (prodR d)⁻¹ ≤ (1 / 3 : ℝ) ^ j := by
      intro j hj
      have hj_ge : 20 * Real.log G ≤ (j : ℝ) := by
        have h1 : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
        have h2 : 0 ≤ G / (2 * X) := by positivity
        linarith
      have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
      have h1 := sum_powersetCard_inv_prod_le (primeSet w z) j
      have hpow_le : (∑ p ∈ primeSet w z, (p : ℝ)⁻¹) ^ j ≤ (2 * Real.log G) ^ j :=
        pow_le_pow_left₀ hS_nn hS_le j
      have hfac_ge : ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) := by
        have hlog := log_factorial_ge j
        have hpos_f : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
        have h2 := Real.exp_le_exp.mpr hlog
        rw [Real.exp_log hpos_f] at h2
        have h3 : Real.exp ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ)) = ((j : ℝ) / Real.exp 1) ^ j := by
          rw [div_pow, ← Real.exp_nat_mul, mul_one, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hj_pos]
        rw [← h3]; exact h2
      have hdiv : (2 * Real.log G) ^ j / (j.factorial : ℝ) ≤ (1 / 3 : ℝ) ^ j := by
        calc (2 * Real.log G) ^ j / (j.factorial : ℝ)
            ≤ (2 * Real.log G) ^ j / ((j : ℝ) / Real.exp 1) ^ j :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_ge
          _ = (2 * Real.log G * Real.exp 1 / (j : ℝ)) ^ j := by rw [← div_pow]; congr 1; field_simp
          _ ≤ (1 / 3 : ℝ) ^ j := by
              apply pow_le_pow_left₀ (by positivity)
              rw [div_le_div_iff₀ hj_pos (by norm_num)]
              have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
              nlinarith
      exact h1.trans ((div_le_div_of_nonneg_right hpow_le (by positivity)).trans hdiv)
    have hgeom_le : ∑ j ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ j ≤ 2 * (1 / 3 : ℝ) ^ K := by
      by_cases hKN : K ≤ N
      · have hgeom : ∑ j ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ j =
            (1 / 3 : ℝ) ^ K * ∑ i ∈ Finset.range (N - K + 1), (1 / 3 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j - K) ?_ ?_ ?_ ?_
          · intro j hj; rw [mem_range]; have := mem_Icc.mp hj; omega
          · intro j₁ h₁ j₂ h₂ heq; have := (mem_Icc.mp h₁).1; have := (mem_Icc.mp h₂).1; omega
          · intro i hi; refine ⟨K + i, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, by omega⟩
          · intro j hj; rw [← pow_add, Nat.add_sub_cancel' (mem_Icc.mp hj).1]
        rw [hgeom, geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (N - K + 1) := by positivity
        have h1 : ((1 / 3 : ℝ) ^ (N - K + 1) - 1) / ((1 / 3 : ℝ) - 1) ≤ 2 := by
          have heq : ((1 / 3 : ℝ) ^ (N - K + 1) - 1) / ((1 / 3 : ℝ) - 1) =
              3 / 2 * (1 - (1 / 3 : ℝ) ^ (N - K + 1)) := by ring
          rw [heq]; linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) K]
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have h3exp : (1 / 3 : ℝ) ^ K ≤ 1 / G ^ 2 * Real.exp (-G / (16 * X)) := by
      have h3_ge : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hpow3 : Real.exp (K : ℝ) ≤ (3 : ℝ) ^ K := by
        have : Real.exp (K : ℝ) = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
        rw [this]; exact pow_le_pow_left₀ (Real.exp_pos 1).le h3_ge K
      have hinv3 : (1 / 3 : ℝ) ^ K ≤ Real.exp (-(K : ℝ)) := by
        rw [one_div, inv_pow, Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hpow3
      have hG2 : Real.exp (-(K : ℝ)) ≤ 1 / G ^ 2 * Real.exp (-G / (16 * X)) := by
        have h1 : 1 / G ^ 2 * Real.exp (-G / (16 * X)) = Real.exp (-(2 * Real.log G + G / (16 * X))) := by
          rw [one_div, show G ^ 2 = Real.exp (2 * Real.log G) by
            rw [mul_comm, Real.exp_mul, Real.exp_log hGpos]; norm_cast]
          rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        rw [h1]; apply Real.exp_le_exp.mpr
        have h16 : 0 ≤ G / (16 * X) := by positivity
        linarith only [hK_ge, hlogG_ge2, h16, show G / (2 * X) = 8 * (G / (16 * X)) by ring]
      exact hinv3.trans hG2
    calc ∑ j ∈ Finset.Icc K N, ∑ d ∈ (primeSet w z).powersetCard j, (prodR d)⁻¹
        ≤ ∑ j ∈ Finset.Icc K N, (1 / 3 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ ≤ 2 * (1 / 3 : ℝ) ^ K := hgeom_le
      _ ≤ 2 * (1 / G ^ 2 * Real.exp (-G / (16 * X))) := mul_le_mul_of_nonneg_left h3exp (by norm_num)
      _ = 2 / G ^ 2 * Real.exp (-G / (16 * X)) := by ring
  -- Now bound Sk_mid using evenMass_tilt_barrier_le + oddMass_step_of_even_tilt!
  let CM_val : ℝ := cInitT * (1 + cStepT / Real.log w) ^ (M - 1)
  have hCM_pos : 0 < CM_val := by have := cInitT_pos; have := cStepT_pos; positivity
  have hCM_bound : CM_val / tiltPhi X G ≤ cInitT * Real.exp (25 * cStepT) * Real.exp (-G / (16 * X)) := by
    have hpow_le : (1 + cStepT / Real.log w) ^ (M - 1) ≤ Real.exp ((M : ℝ) * (cStepT / Real.log w)) := by
      have h1 : 1 + cStepT / Real.log w ≤ Real.exp (cStepT / Real.log w) := by
        linarith [Real.add_one_le_exp (cStepT / Real.log w)]
      have h2 := pow_le_pow_left₀ (by have := cStepT_pos; positivity) h1 (M - 1)
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      exact mul_le_mul_of_nonneg_right hle (by have := cStepT_pos; positivity)
    have hexp_M : (M : ℝ) * (cStepT / Real.log w) ≤ 21 * cStepT + G / (16 * X) := by
      have h1 : (M : ℝ) * (cStepT / Real.log w) ≤ (10 * Real.log G + G / (4 * X) + 1) * (cStepT / Real.log w) :=
        mul_le_mul_of_nonneg_right hM_le (by have := cStepT_pos; positivity)
      have h2 : 10 * Real.log G * (cStepT / Real.log w) ≤ 20 * cStepT := by
        have hrat : Real.log G / Real.log w ≤ 2 := (div_le_iff₀ hlw).mpr hlogG
        have heq : 10 * Real.log G * (cStepT / Real.log w) = 10 * cStepT * (Real.log G / Real.log w) := by ring
        rw [heq]; nlinarith [cStepT_pos]
      have h3 : (G / (4 * X)) * (cStepT / Real.log w) ≤ G / (16 * X) := by
        have hrat : cStepT / Real.log w ≤ 1 / 4 := by
          rw [div_le_div_iff₀ hlw (by norm_num)]; linarith
        have heq : (G / (4 * X)) * (cStepT / Real.log w) = (G / (4 * X)) * (cStepT / Real.log w) := rfl
        have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ G / (4 * X))
        linarith [show (G / (4 * X)) * (1 / 4) = G / (16 * X) by ring]
      have h4 : 1 * (cStepT / Real.log w) ≤ cStepT := by
        have : cStepT / Real.log w ≤ cStepT := div_le_self cStepT_pos.le (by linarith)
        linarith
      linarith
    have hPhiG_ge : Real.exp (G / (8 * X) - 1 / 2) ≤ tiltPhi X G := by
      unfold tiltPhi
      apply Real.exp_le_exp.mpr
      have h1 : G - 4 * X ≤ max (G - 4 * X) 0 := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (8 * X))
      linarith [show (1 / (8 * X)) * (G - 4 * X) = G / (8 * X) - 1 / 2 by field_simp; ring]
    have hdiv : CM_val / tiltPhi X G ≤
        (cInitT * Real.exp (21 * cStepT + G / (16 * X))) / Real.exp (G / (8 * X) - 1 / 2) := by
      refine div_le_div₀ (by have := cInitT_pos; positivity) ?_ (Real.exp_pos _) hPhiG_ge
      dsimp [CM_val]
      exact mul_le_mul_of_nonneg_left (hpow_le.trans (Real.exp_le_exp.mpr hexp_M)) cInitT_pos.le
    refine hdiv.trans ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    have hsub : (21 * cStepT + G / (16 * X)) - (G / (8 * X) - 1 / 2) =
        (21 * cStepT + 1 / 2) + (-G / (16 * X)) := by ring
    rw [hsub, Real.exp_add, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul_of_nonneg_left _ cInitT_pos.le
    apply Real.exp_le_exp.mpr
    have hc1 : 1 ≤ cStepT := by unfold cStepT cDeltaT cA; linarith [CM_pos]
    linarith
  have hPhi_ratio_slab : ∀ a : ℝ, a ≤ k + 1 →
      CM_val * (tiltPhi X a / tiltPhi X G) ≤ cInitT * Real.exp (25 * cStepT) * Real.exp (-G / (16 * X)) := by
    intro a ha
    have hpow_le : (1 + cStepT / Real.log w) ^ (M - 1) ≤ Real.exp (21 * cStepT + G / (64 * X)) := by
      have h1 : 1 + cStepT / Real.log w ≤ Real.exp (cStepT / Real.log w) := by
        linarith [Real.add_one_le_exp (cStepT / Real.log w)]
      have h2 := pow_le_pow_left₀ (by have := cStepT_pos; positivity) h1 (M - 1)
      rw [← Real.exp_nat_mul] at h2
      refine h2.trans (Real.exp_le_exp.mpr ?_)
      have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      have hcstep_nn : 0 ≤ cStepT / Real.log w := div_nonneg cStepT_pos.le hlw.le
      have h3 := (mul_le_mul_of_nonneg_right hle hcstep_nn).trans (mul_le_mul_of_nonneg_right hM_le hcstep_nn)
      have h4 : 10 * Real.log G * (cStepT / Real.log w) ≤ 20 * cStepT := by
        have hrat : Real.log G / Real.log w ≤ 2 := (div_le_iff₀ hlw).mpr hlogG
        have heq : 10 * Real.log G * (cStepT / Real.log w) = 10 * cStepT * (Real.log G / Real.log w) := by ring
        rw [heq]; nlinarith [cStepT_pos]
      have h5 : (G / (4 * X)) * (cStepT / Real.log w) ≤ G / (64 * X) := by
        have hrat : cStepT / Real.log w ≤ 1 / 16 := by rw [div_le_div_iff₀ hlw (by norm_num)]; linarith
        have hmul := mul_le_mul_of_nonneg_left hrat (by positivity : 0 ≤ G / (4 * X))
        linarith [show (G / (4 * X)) * (1 / 16) = G / (64 * X) by ring]
      have h6 : 1 * (cStepT / Real.log w) ≤ cStepT := by
        have : cStepT / Real.log w ≤ cStepT := div_le_self cStepT_pos.le (by linarith); linarith
      linarith only [h3, h4, h5, h6, show (10 * Real.log G + G / (4 * X) + 1) * (cStepT / Real.log w) =
        10 * Real.log G * (cStepT / Real.log w) + (G / (4 * X)) * (cStepT / Real.log w) + 1 * (cStepT / Real.log w) by ring]
    by_cases h4 : a ≤ 4 * X
    · rw [tiltPhi_eq_one h4, mul_one_div]
      exact hCM_bound
    · push Not at h4
      have hG4 : 4 * X < G := by linarith
      have hratio : tiltPhi X a / tiltPhi X G ≤ Real.exp (-G / (12 * X)) := by
        unfold tiltPhi
        rw [max_eq_left (by linarith : 0 ≤ a - 4 * X), max_eq_left (by linarith : 0 ≤ G - 4 * X),
            ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        have h1 : (1 / (8 * X)) * (a - 4 * X) - (1 / (8 * X)) * (G - 4 * X) = (a - G) / (8 * X) := by ring
        rw [h1]
        have haG : a - G ≤ -(2 * G) / 3 := by linarith
        have h2 := div_le_div_of_nonneg_right haG (by positivity : 0 ≤ 8 * X)
        linarith [show (-(2 * G) / 3) / (8 * X) = -G / (12 * X) by ring]
      have h1 : CM_val * (tiltPhi X a / tiltPhi X G) ≤
          (cInitT * Real.exp (21 * cStepT + G / (64 * X))) * Real.exp (-G / (12 * X)) := by
        dsimp [CM_val]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le cInitT_pos.le) hratio
          (by have := tiltPhi_pos X a; have := tiltPhi_pos X G; positivity) (by have := cInitT_pos; positivity)
      refine h1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      have h2 : cInitT * Real.exp (25 * cStepT) * Real.exp (-G / (16 * X)) =
          cInitT * Real.exp (25 * cStepT + (-G / (16 * X))) := by rw [mul_assoc, Real.exp_add]
      rw [h2]
      apply mul_le_mul_of_nonneg_left _ cInitT_pos.le
      apply Real.exp_le_exp.mpr
      have hGX : 0 ≤ G / X := by positivity
      have hstep_nn : 0 ≤ cStepT := cStepT_pos.le
      have hsub : G / (64 * X) + (-G / (12 * X)) ≤ -G / (16 * X) := by
        have : G / (64 * X) + (-G / (12 * X)) - (-G / (16 * X)) = -(1 / 192 : ℝ) * (G / X) := by ring
        linarith
      linarith
  -- Slab summation identical to tree_compact_mass_le:
  have hbar_even := evenMass_tilt_barrier_le hw hlw_ge' hX hG_lo M hM1
  have hbar_odd := oddMass_step_of_even_tilt hw hlw_ge' hX hG_lo hCM_pos M hbar_even
  have hslab_le : ∀ a : ℝ, 2 - Δ ≤ a → a ≤ k + 1 →
      ∑ d ∈ (admTree w z G).filter (fun d =>
        2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ), (prodR d)⁻¹ ≤
        4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ := by
    intro a ha hak
    let S := (admTree w z G).filter (fun d =>
      2 ≤ d.card ∧ d.card ≤ 2 * M ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)
    let Se := S.filter (fun d => Even d.card)
    let So := S.filter (fun d => ¬ Even d.card)
    have hsplit : ∑ d ∈ S, (prodR d)⁻¹ = (∑ d ∈ Se, (prodR d)⁻¹) + ∑ d ∈ So, (prodR d)⁻¹ :=
      (Finset.sum_filter_add_sum_filter_not S (fun d => Even d.card) (fun d => (prodR d)⁻¹)).symm
    have hSe_le : ∑ d ∈ Se, (prodR d)⁻¹ ≤
        ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p := by
      have hsub : Se ⊆ (primeSet w z).biUnion (fun p => (admTree w z G).filter (fun d =>
          Even d.card ∧ 2 ≤ d.card ∧ d.card ≤ 2 * M ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
        intro d hd
        obtain ⟨hdS, hev⟩ := mem_filter.mp hd
        obtain ⟨hdT, h2, hhi, hga, hgb⟩ := mem_filter.mp hdS
        have hne : d.Nonempty := Finset.card_pos.mp (by omega)
        have hsubP : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
        exact mem_biUnion.mpr ⟨d.min' hne, hsubP (Finset.min'_mem d hne),
          mem_filter.mpr ⟨hdT, hev, h2, hhi, ⟨hne, rfl⟩, hga, hgb⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by unfold prodR; positivity)).trans ?_
      refine (sum_biUnion_le_of_nonneg (fun d => by unfold prodR; positivity)).trans ?_
      apply Finset.sum_le_sum; intro p hp
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      unfold evenMass; rw [← mul_assoc, inv_mul_cancel₀ hppos.ne', one_mul]
    have hSo_le : ∑ d ∈ So, (prodR d)⁻¹ ≤
        ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p := by
      have hsub : So ⊆ (primeSet w z).biUnion (fun p => (admTree w z G).filter (fun d =>
          ¬ Even d.card ∧ 3 ≤ d.card ∧ d.card ≤ 2 * M + 1 ∧
          (∃ hne : d.Nonempty, d.min' hne = p) ∧ a < gapOf w G d ∧ gapOf w G d ≤ a + Δ)) := by
        intro d hd
        obtain ⟨hdS, hodd⟩ := mem_filter.mp hd
        obtain ⟨hdT, h2, hhi, hga, hgb⟩ := mem_filter.mp hdS
        have hne : d.Nonempty := Finset.card_pos.mp (by omega)
        have hsubP : d ⊆ primeSet w z := mem_powerset.mp (mem_filter.mp hdT).1
        have h3 : 3 ≤ d.card := by
          by_contra hlt; have : d.card = 2 := by omega
          exact hodd (by rw [this]; exact even_two)
        exact mem_biUnion.mpr ⟨d.min' hne, hsubP (Finset.min'_mem d hne),
          mem_filter.mpr ⟨hdT, hodd, h3, by omega, ⟨hne, rfl⟩, hga, hgb⟩⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => by unfold prodR; positivity)).trans ?_
      refine (sum_biUnion_le_of_nonneg (fun d => by unfold prodR; positivity)).trans ?_
      apply Finset.sum_le_sum; intro p hp
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
      unfold oddMass; rw [← mul_assoc, inv_mul_cancel₀ hppos.ne', one_mul]
    have hsum_inv_e : ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
      have hm := sum_inv_p_mul_e_le hw (le_refl 1) (by linarith : (1 : ℝ) < X) (primeSet w z) (fun p hp => by
        have hs := mem_primeSet_spec hw1 hp
        have hle : Real.log (p : ℝ) / Real.log w ≤ X := by have := hs.2.2.2.2; rwa [hz_log] at this
        exact ⟨hs.1, hs.2.2.2.1, hle⟩)
      have hcA_le : (8 * CM + 4) / (1 ^ 2 * Real.log w) ≤ 1 := by
        have hcA_eq : cA = 8 * CM + 4 := rfl
        rw [one_pow, one_mul, div_le_one hlw]; linarith [hlw_cA, hcA_eq]
      have hX_nn : 0 ≤ 1 / X := by positivity
      unfold pExp; linarith
    have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) hΔ_pos.le
    have hC_slab := hPhi_ratio_slab a hak
    have hev_bound : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p ≤
        2 * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ := by
      have h1 : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * evenMass w z G M a Δ p ≤
          (CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * cubicQ a Δ) *
            ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro p hp
        have hih := hbar_even a ha p hp
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : 0 ≤ (p : ℝ)⁻¹)
        refine hmul.trans ?_
        split_ifs
        · apply le_of_eq; ring
        · have hp1 := (mem_primeSet_spec hw1 hp).2.2.2.1
          have := tiltPhi_pos X a; have := tiltPhi_pos X G
          simp only [mul_zero]; positivity
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_inv_e
        (by have := tiltPhi_pos X a; have := tiltPhi_pos X G; positivity))
      have h3 : CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * cubicQ a Δ * 2 ≤
          2 * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ := by
        have h4 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_slab (sq_nonneg G))
          (mul_nonneg hQ_nn (by norm_num : (0 : ℝ) ≤ 2))
        linarith [show CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * (cubicQ a Δ * 2) =
          CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * cubicQ a Δ * 2 by ring,
          show cInitT * Real.exp (25 * cStepT) * Real.exp (-G / (16 * X)) / G ^ 2 * (cubicQ a Δ * 2) =
          2 * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ by ring]
      exact h2.trans h3
    have hod_bound : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p ≤
        2 * (1 + cDeltaT) * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ := by
      have h1 : ∑ p ∈ primeSet w z, (p : ℝ)⁻¹ * oddMass w z G M a Δ p ≤
          (CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * (1 + cDeltaT) * cubicQ a Δ) *
            ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro p hp
        have hih := hbar_odd a ha p hp
        have hmul := mul_le_mul_of_nonneg_left hih (by positivity : 0 ≤ (p : ℝ)⁻¹)
        refine hmul.trans ?_
        have hp1 := (mem_primeSet_spec hw1 hp).2.2.2.1
        split_ifs
        · have hmax_le : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) ≤ cubicQ a Δ / pExp w p :=
            max_le (div_nonneg hQ_nn (by linarith)) (by nlinarith)
          have hcD_le : cDeltaT / Real.log w ≤ cDeltaT := div_le_self cDeltaT_pos.le (by linarith)
          have hsum' : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) +
              cDeltaT / Real.log w * (cubicQ a Δ / pExp w p) ≤ (1 + cDeltaT) * (cubicQ a Δ / pExp w p) := by
            have := mul_le_mul_of_nonneg_right hcD_le (div_nonneg hQ_nn (by linarith : 0 ≤ pExp w p))
            linarith
          have hPhi_nn : 0 ≤ CM_val / G ^ 2 * (tiltPhi X a / tiltPhi X G) := by
            have := tiltPhi_pos X a; have := tiltPhi_pos X G; positivity
          have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum' hPhi_nn) (by positivity : 0 ≤ (p : ℝ)⁻¹)
          refine h2.trans (le_of_eq ?_); ring
        · have := tiltPhi_pos X a; have := tiltPhi_pos X G; have := cDeltaT_pos
          simp only [mul_zero]; positivity
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_inv_e
        (by have := tiltPhi_pos X a; have := tiltPhi_pos X G; have := cDeltaT_pos; positivity))
      have h3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hC_slab (sq_nonneg G))
        (mul_nonneg (mul_nonneg (by have := cDeltaT_pos; positivity : 0 ≤ 1 + cDeltaT) hQ_nn) (by norm_num : (0 : ℝ) ≤ 2))
      exact h2.trans (by
        linarith [show CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * ((1 + cDeltaT) * cubicQ a Δ * 2) =
          CM_val * (tiltPhi X a / tiltPhi X G) / G ^ 2 * (1 + cDeltaT) * cubicQ a Δ * 2 by ring,
          show cInitT * Real.exp (25 * cStepT) * Real.exp (-G / (16 * X)) / G ^ 2 * ((1 + cDeltaT) * cubicQ a Δ * 2) =
          2 * (1 + cDeltaT) * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ by ring])
    have hcD_nn : 0 ≤ cDeltaT := cDeltaT_pos.le
    have hcoeff_le : 2 * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ +
        2 * (1 + cDeltaT) * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ ≤
        4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ := by
      have hnn : 0 ≤ cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ := by
        have := cInitT_pos; positivity
      have h1 : 2 * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ +
          2 * (1 + cDeltaT) * (cInitT * Real.exp (25 * cStepT)) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ =
          (4 + 2 * cDeltaT) * (cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ) := by ring
      have h2 : 4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ =
          (4 + 4 * cDeltaT) * (cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * cubicQ a Δ) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hcD_nn]) hnn
    linarith only [hsplit, hSe_le, hSo_le, hev_bound, hod_bound, hcoeff_le]
  -- Sum over slabs covering [2 - Δ, k]:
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
    have hg2 : 2 ≤ gapOf w G d := by
      have hB20 : 20 ≤ Real.log z / Real.log w := by rwa [hz_log]
      have hGlo' : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G := by rwa [hz_log]
      exact admTree_gap_ge_two hw1 hB20 hGlo' hdT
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
    exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, mem_filter.mpr ⟨hdT, h2, hhi, hlo, hhi'⟩⟩
  have hmid_le : ∑ d ∈ Sk_mid, (prodR d)⁻¹ ≤
      4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * ((k + 1) ^ 3 / 3) := by
    calc ∑ d ∈ Sk_mid, (prodR d)⁻¹
        ≤ ∑ d ∈ (Finset.range N).biUnion slab, (prodR d)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hmid_sub (fun d _ _ => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N, ∑ d ∈ slab i, (prodR d)⁻¹ :=
          sum_biUnion_le_of_nonneg (fun d => by unfold prodR; positivity)
      _ ≤ ∑ i ∈ Finset.range N,
            4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) *
              cubicQ (a₀ + (i : ℝ) * Δ) Δ := by
          apply Finset.sum_le_sum; intro i hi
          have hiN : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_range.mp hi).le
          have ha_lo : 2 - Δ ≤ a₀ + (i : ℝ) * Δ := by
            have hi0 : 0 ≤ (i : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le
            dsimp only [a₀]; linarith only [hi0]
          have ha_hi : a₀ + (i : ℝ) * Δ ≤ k + 1 := by
            have hmul := mul_le_mul_of_nonneg_right hiN hΔ_pos.le
            linarith only [hmul, hN_le]
          exact hslab_le (a₀ + (i : ℝ) * Δ) ha_lo ha_hi
      _ = 4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) *
            ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ := by rw [← Finset.mul_sum]
      _ = 4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) *
            (((a₀ + (N : ℝ) * Δ) ^ 3 - a₀ ^ 3) / 3) := by rw [sum_cubicQ_range]
      _ ≤ 4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) *
            ((k + 1) ^ 3 / 3) := by
          apply mul_le_mul_of_nonneg_left _ (by have := cDeltaT_pos; have := cInitT_pos; positivity)
          have ha₀_nn : 0 ≤ a₀ := by dsimp only [a₀]; linarith only [hΔ_le]
          have hpow := pow_le_pow_left₀ (by positivity) hN_le 3
          have ha₀3 : 0 ≤ a₀ ^ 3 := by positivity
          linarith only [hpow, ha₀3]
  -- Combine Sk_mid and Sk_hi!
  have hfinal := hsum_split.trans (add_le_add hmid_le hhi_le)
  refine hfinal.trans ?_
  have hfac : 2 ≤ (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) * (k + 1) ^ 3 := by
    have h1 : 1 ≤ 1 + cDeltaT := by linarith only [cDeltaT_pos]
    have h2 : 1 ≤ cInitT := by unfold cInitT; linarith only [CM_pos]
    have h3 : 1 ≤ Real.exp (25 * cStepT) := Real.one_le_exp (by have := cStepT_pos; positivity)
    have h4 : 2 ≤ (k + 1) ^ 3 := by
      have hk4 : 4 ≤ k + 1 := by linarith only [hk]
      have hsq : 16 ≤ (k + 1) ^ 2 := by nlinarith only [hk4]
      nlinarith only [hk4, hsq]
    have h12 : 1 ≤ (1 + cDeltaT) * cInitT := by nlinarith only [h1, h2]
    have h123 : 1 ≤ (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) := by nlinarith only [h12, h3]
    nlinarith only [h123, h4]
  have hge0 : 0 ≤ Real.exp (-G / (16 * X)) / G ^ 2 := by positivity
  unfold cTilt
  have h1 : 4 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) / G ^ 2 * Real.exp (-G / (16 * X)) * ((k + 1) ^ 3 / 3) +
      2 / G ^ 2 * Real.exp (-G / (16 * X)) =
      (4 / 3 * ((1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) * (k + 1) ^ 3) + 2) *
        (Real.exp (-G / (16 * X)) / G ^ 2) := by ring
  have h2 : 100 * (1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) * (k + 1) ^ 3 / G ^ 2 * Real.exp (-G / (16 * X)) =
      (100 * ((1 + cDeltaT) * cInitT * Real.exp (25 * cStepT) * (k + 1) ^ 3)) *
        (Real.exp (-G / (16 * X)) / G ^ 2) := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (by linarith only [hfac]) hge0

end Erdos687H2.TiltTree


namespace Erdos687H2.GeometricRegularity
open Filter Finset Real Erdos687H2.Mertens Erdos687H2.TreeMass Erdos687H2.TiltTree
open scoped Classical

lemma sum_powerset_inv_prod_eq (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    ∑ d ∈ S.powerset, (prodR d)⁻¹ = ∏ p ∈ S, (1 + (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on with
  | empty => simp [prodR]
  | insert a s ha ih =>
    have hpos_a : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hS a (mem_insert_self a s)
    have hS' : ∀ p ∈ s, 0 < p := fun p hp => hS p (mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have himg : ∑ d ∈ s.powerset, (prodR (insert a d))⁻¹ =
            (a : ℝ)⁻¹ * ∑ d ∈ s.powerset, (prodR d)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro d hd
          have had : a ∉ d := fun h => ha (mem_powerset.mp hd h)
          unfold prodR; rw [Finset.prod_insert had, mul_inv]
        rw [himg, ih hS']; ring
      · intro d₁ h₁ d₂ h₂ heq
        have h1a : a ∉ d₁ := fun h => ha (mem_powerset.mp h₁ h)
        have h2a : a ∉ d₂ := fun h => ha (mem_powerset.mp h₂ h)
        have := congrArg (fun t => t.erase a) heq
        simpa only [Finset.erase_insert h1a, Finset.erase_insert h2a] using this
    · rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp himg
      exact ha (mem_powerset.mp hd (mem_insert_self a d'))

lemma euler_powerset_le {w U : ℝ} (hw : 4 ≤ w) (hlw_cA : cA + 1 ≤ Real.log w)
    (hU : 1 ≤ U) (S : Finset ℕ) (hS : S ⊆ primeSet w (w ^ U)) :
    ∑ d ∈ S.powerset, (prodR d)⁻¹ ≤ 3 * U := by
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hSpos : ∀ p ∈ S, 0 < p := fun p hp => (mem_primeSet_spec hw1 (hS hp)).1.pos
  rw [sum_powerset_inv_prod_eq S hSpos]
  have hprod_le : ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ≤ Real.exp (∑ p ∈ S, (p : ℝ)⁻¹) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((p : ℝ)⁻¹)])
  have hz_log : Real.log (w ^ U) / Real.log w = U := by rw [Real.log_rpow hw0]; field_simp
  have hsum : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ Real.log U + 1 := by
    have hm := sum_inv_p_e_log_le hw (le_refl 1) hU S (fun p hp => by
      have hs := mem_primeSet_spec hw1 (hS hp)
      have hle : Real.log (p : ℝ) / Real.log w ≤ U := by have := hs.2.2.2.2; rwa [hz_log] at this
      exact ⟨hs.1, hs.2.2.2.1, hle⟩)
    rw [div_one] at hm
    have herr : (4 * CM + 2) / (1 * Real.log w) ≤ 1 := by
      rw [one_mul, div_le_one hlw]; unfold cA at hlw_cA; linarith [CM_pos]
    linarith
  calc ∏ p ∈ S, (1 + (p : ℝ)⁻¹) ≤ Real.exp (∑ p ∈ S, (p : ℝ)⁻¹) := hprod_le
    _ ≤ Real.exp (Real.log U + 1) := Real.exp_le_exp.mpr hsum
    _ = U * Real.exp 1 := by rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ 3 * U := by nlinarith [Real.exp_one_lt_d9]

lemma sum_e_div_p_le {w U : ℝ} (hw : 4 ≤ w) (hU : 1 ≤ U) (S : Finset ℕ)
    (hS : S ⊆ primeSet w (w ^ U)) :
    ∑ p ∈ S, pExp w p / (p : ℝ) ≤ U + Real.log 4 / Real.log w := by
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hsub : S ⊆ Nat.primesLE ⌊w ^ U⌋₊ := by
    intro p hp
    have hs := mem_primeSet_spec hw1 (hS hp)
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 U).le).mpr hs.2.2.1, hs.1⟩
  have h1 : ∑ p ∈ S, pExp w p / (p : ℝ) = (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) / Real.log w := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro p _; unfold pExp; ring
  rw [h1]
  have h2 : ∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ) ≤ ∑ p ∈ Nat.primesLE ⌊w ^ U⌋₊, Real.log (p : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
      have hpp := (Nat.mem_primesLE.mp hp).2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)) (Nat.cast_nonneg _))
  have h3 := sum_log_div_le_nat ⌊w ^ U⌋₊
  have h4 : Real.log (⌊w ^ U⌋₊ : ℝ) ≤ U * Real.log w := by
    have hfl_le : (⌊w ^ U⌋₊ : ℝ) ≤ w ^ U := Nat.floor_le (Real.rpow_pos_of_pos hw0 U).le
    have hfl_pos : (0 : ℝ) < (⌊w ^ U⌋₊ : ℝ) := by
      have h1' : 1 ≤ w ^ U := Real.one_le_rpow hw1.le (by linarith)
      exact_mod_cast Nat.floor_pos.mpr h1'
    have := Real.log_le_log hfl_pos hfl_le
    rwa [Real.log_rpow hw0] at this
  have h5 : (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ U * Real.log w + Real.log 4 := by linarith
  have h6 := div_le_div_of_nonneg_right h5 hlw.le
  rw [add_div, mul_div_cancel_right₀ _ hlw.ne'] at h6
  exact h6

lemma admTree_split_even {w z G : ℝ} {v w' : Finset ℕ}
    (hdisj : ∀ a ∈ v, ∀ b ∈ w', b < a)
    (heven : Even v.card)
    (hvw : v ∪ w' ∈ admTree w z G)
    {z' : ℝ} (hw'sub : w' ⊆ primeSet w z') :
    w' ∈ admTree w z' (gapOf w G v) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr hw'sub, ?_⟩
  intro q hq
  dsimp only
  intro hqeven
  have hadm := (mem_filter.mp hvw).2 q (mem_union_right _ hq)
  dsimp only at hadm
  have hfilt : (v ∪ w').filter (q ≤ ·) = v ∪ w'.filter (q ≤ ·) := by
    ext x; simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx | hx, hqx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨hx, hqx⟩
    · rintro (hx | ⟨hx, hqx⟩)
      · exact ⟨Or.inl hx, (hdisj x hx q hq).le⟩
      · exact ⟨Or.inr hx, hqx⟩
  have hdisj' : Disjoint v (w'.filter (q ≤ ·)) := by
    rw [Finset.disjoint_left]; intro x hxv hxw
    exact lt_irrefl x (hdisj x hxv x (mem_filter.mp hxw).1)
  have hcard : ((v ∪ w').filter (q ≤ ·)).card = v.card + (w'.filter (q ≤ ·)).card := by
    rw [hfilt, Finset.card_union_of_disjoint hdisj']
  have hgap : gapOf w G ((v ∪ w').filter (q ≤ ·)) = gapOf w (gapOf w G v) (w'.filter (q ≤ ·)) := by
    rw [hfilt]; unfold gapOf; rw [Finset.sum_union hdisj']; ring
  rw [← hgap]
  exact hadm (by rw [hcard]; exact heven.add hqeven)

lemma admTree_upper_segment {w z G : ℝ} {u v : Finset ℕ}
    (hu : u ∈ admTree w z G) (hvu : v ⊆ u) (hupper : ∀ a ∈ v, ∀ b ∈ u, a ≤ b → b ∈ v) :
    v ∈ admTree w z G := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (hvu.trans (mem_powerset.mp (mem_filter.mp hu).1)), ?_⟩
  intro p hp
  dsimp only
  intro hev
  have hfilt : v.filter (p ≤ ·) = u.filter (p ≤ ·) := by
    ext x; simp only [mem_filter]
    constructor
    · rintro ⟨hxv, hpx⟩; exact ⟨hvu hxv, hpx⟩
    · rintro ⟨hxu, hpx⟩; exact ⟨hupper p hp x hxu hpx, hpx⟩
  rw [hfilt] at hev ⊢
  have hadm := (mem_filter.mp hu).2 p (hvu hp)
  dsimp only at hadm
  exact hadm hev

lemma sum_prod_split_le
    (S : Finset (Finset ℕ)) (f : Finset ℕ → Finset ℕ) (g : Finset ℕ → Finset ℕ)
    (hsplit : ∀ u ∈ S, f u ∪ g u = u ∧ Disjoint (f u) (g u))
    (A : Finset (Finset ℕ)) (B : Finset ℕ → Finset (Finset ℕ))
    (hA : ∀ u ∈ S, f u ∈ A) (hB : ∀ u ∈ S, g u ∈ B (f u)) :
    ∑ u ∈ S, (prodR u)⁻¹ ≤ ∑ v ∈ A, (prodR v)⁻¹ * ∑ w' ∈ B v, (prodR w')⁻¹ := by
  let phi : Finset ℕ → (_ : Finset ℕ) × Finset ℕ := fun u => ⟨f u, g u⟩
  have hinj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, phi u₁ = phi u₂ → u₁ = u₂ := by
    intro u₁ h₁ u₂ h₂ heq
    have hf : f u₁ = f u₂ := congrArg Sigma.fst heq
    have hg : g u₁ = g u₂ := congrArg Sigma.snd heq
    rw [← (hsplit u₁ h₁).1, ← (hsplit u₂ h₂).1, hf, hg]
  have hsub : S.image phi ⊆ A.sigma B := by
    intro p hp
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨hA u hu, hB u hu⟩
  have hsum_img : ∑ u ∈ S, (prodR u)⁻¹ =
      ∑ p ∈ S.image phi, (prodR p.1)⁻¹ * (prodR p.2)⁻¹ := by
    rw [Finset.sum_image (fun u₁ h₁ u₂ h₂ heq => hinj u₁ h₁ u₂ h₂ heq)]
    apply Finset.sum_congr rfl; intro u hu
    obtain ⟨hun, hdj⟩ := hsplit u hu
    unfold prodR
    conv_lhs => rw [← hun, Finset.prod_union hdj]
    rw [mul_inv]
  rw [hsum_img]
  have hle : ∑ p ∈ S.image phi, (prodR p.1)⁻¹ * (prodR p.2)⁻¹ ≤
      ∑ p ∈ A.sigma B, (prodR p.1)⁻¹ * (prodR p.2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by unfold prodR; positivity)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.mul_sum]

noncomputable def cOddCont : ℝ := 500 * cTilt

lemma cOddCont_pos : 0 < cOddCont := by unfold cOddCont; linarith [cTilt_pos]

set_option maxHeartbeats 900000 in
lemma contMass_odd_le {w z G k y r : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w)
    (hk : 3 ≤ k) (hy : 20 ≤ y) (hr : max 100 (8 * k) ≤ r)
    (hlogr : Real.log r ≤ 2 * Real.log w)
    (v : Finset ℕ) (hodd : ¬ Even v.card) (hgr : gapOf w G v = r) :
    ∑ w' ∈ (primeSet w (w ^ y)).powerset.filter (fun w' =>
        (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k),
      (prodR w')⁻¹ ≤ cOddCont * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) := by
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge
  have hypos : 0 < y := by linarith
  have hr100 : 100 ≤ r := (le_max_left _ _).trans hr
  have hr8k : 8 * k ≤ r := (le_max_right _ _).trans hr
  have hrpos : 0 < r := by linarith
  have hz_log_y : Real.log (w ^ y) / Real.log w = y := by rw [Real.log_rpow hw0]; field_simp
  set Sw := (primeSet w (w ^ y)).powerset.filter (fun w' =>
    (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k)
  have hne_all : ∀ w' ∈ Sw, w'.Nonempty := by
    intro w' hw'
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hgk := (mem_filter.mp hw').2.2.2
    rw [hemp, union_empty, hgr] at hgk; linarith
  -- Partition Sw by q₁ = w'.max'
  let P1 := (primeSet w (w ^ (min y (r / 3)))).filter (fun q₁ => 3 * pExp w q₁ ≤ r)
  have hq1_mem : ∀ w' ∈ Sw, ∀ hne : w'.Nonempty, w'.max' hne ∈ P1 := by
    intro w' hw' hne
    obtain ⟨hw'P, hdisj, hvw, _⟩ := mem_filter.mp hw'
    set q₁ := w'.max' hne
    have hq₁w' : q₁ ∈ w' := Finset.max'_mem w' hne
    have hq₁Py : q₁ ∈ primeSet w (w ^ y) := mem_powerset.mp hw'P hq₁w'
    have hq₁_spec := mem_primeSet_spec hw1 hq₁Py
    have hfilt : (v ∪ w').filter (q₁ ≤ ·) = insert q₁ v := by
      ext x; simp only [mem_filter, mem_union, mem_insert]
      constructor
      · rintro ⟨hxv | hxw', hqx⟩
        · exact Or.inr hxv
        · have hle : x ≤ q₁ := Finset.le_max' w' x hxw'
          exact Or.inl (le_antisymm hle hqx)
      · rintro (rfl | hxv)
        · exact ⟨Or.inr hq₁w', le_refl _⟩
        · exact ⟨Or.inl hxv, (hdisj x hxv q₁ hq₁w').le⟩
    have hq₁v : q₁ ∉ v := fun h => lt_irrefl q₁ (hdisj q₁ h q₁ hq₁w')
    have hcard_ev : Even ((v ∪ w').filter (q₁ ≤ ·)).card := by
      rw [hfilt, Finset.card_insert_of_notMem hq₁v]
      obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hodd
      exact ⟨t + 1, by omega⟩
    have hadm := (mem_filter.mp hvw).2 q₁ (mem_union_right _ hq₁w') hcard_ev
    have hgap_ins : gapOf w G ((v ∪ w').filter (q₁ ≤ ·)) = r - pExp w q₁ := by
      rw [hfilt]; unfold gapOf; rw [Finset.sum_insert hq₁v]; unfold gapOf at hgr; linarith
    rw [hgap_ins] at hadm
    have h3q : 3 * pExp w q₁ ≤ r := by linarith [le_max_left (2 * pExp w q₁) (pExp w q₁ + 2)]
    have hq₁_le_y : pExp w q₁ ≤ y := by have := hq₁_spec.2.2.2.2; rwa [hz_log_y] at this
    have hq₁_min : pExp w q₁ ≤ min y (r / 3) := le_min hq₁_le_y (by linarith)
    have hq₁_pow : (q₁ : ℝ) ≤ w ^ (min y (r / 3)) := by
      have h1 : Real.log (q₁ : ℝ) ≤ min y (r / 3) * Real.log w := (div_le_iff₀ hlw).mp hq₁_min
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log (by exact_mod_cast hq₁_spec.1.pos), mul_comm, ← Real.rpow_def_of_pos hw0] at h2
      exact h2
    refine mem_filter.mpr ⟨?_, h3q⟩
    unfold primeSet; rw [mem_filter, mem_Icc]
    refine ⟨⟨?_, (Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 _).le).mpr hq₁_pow⟩, hq₁_spec.1⟩
    exact (mem_Icc.mp (mem_filter.mp hq₁Py).1).1
  -- Decompose Sw using sum_prod_split_le with f w' = {max'} and g w' = erase max'
  let f : Finset ℕ → Finset ℕ := fun w' => if hne : w'.Nonempty then {w'.max' hne} else ∅
  let g : Finset ℕ → Finset ℕ := fun w' => if hne : w'.Nonempty then w'.erase (w'.max' hne) else ∅
  have hsplit : ∀ w' ∈ Sw, f w' ∪ g w' = w' ∧ Disjoint (f w') (g w') := by
    intro w' hw'
    have hne := hne_all w' hw'
    simp only [f, g, dif_pos hne]
    constructor
    · rw [singleton_union, Finset.insert_erase (Finset.max'_mem w' hne)]
    · rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase _ _
  let Bfn : Finset ℕ → Finset (Finset ℕ) := fun s =>
    if hs : s.Nonempty then
      let q₁ := s.max' hs
      (admTree w (w ^ max 20 (pExp w q₁)) (r - pExp w q₁)).filter (fun w'' => gapOf w (r - pExp w q₁) w'' ≤ k)
    else ∅
  have hle_sum := sum_prod_split_le Sw f g hsplit (P1.image (fun q₁ => {q₁})) Bfn
    (fun w' hw' => by
      have hne := hne_all w' hw'
      simp only [f, dif_pos hne]
      exact mem_image_of_mem _ (hq1_mem w' hw' hne))
    (fun w' hw' => by
      have hne := hne_all w' hw'
      set q₁ := w'.max' hne
      have hq₁m : q₁ ∈ w' := Finset.max'_mem w' hne
      have hq₁P : q₁ ∈ P1 := hq1_mem w' hw' hne
      simp only [f, g, Bfn, dif_pos hne, Finset.singleton_nonempty, Finset.max'_singleton]
      obtain ⟨hw'P, hdisj, hvw, hgk⟩ := mem_filter.mp hw'
      have hq₁v : q₁ ∉ v := fun h => lt_irrefl q₁ (hdisj q₁ h q₁ hq₁m)
      have hdisj2 : ∀ a ∈ insert q₁ v, ∀ b ∈ w'.erase q₁, b < a := by
        intro a ha b hb
        have hbw : b ∈ w' := mem_of_mem_erase hb
        have hbn : b ≠ q₁ := ne_of_mem_erase hb
        rcases mem_insert.mp ha with rfl | hav
        · exact lt_of_le_of_ne (Finset.le_max' w' b hbw) hbn
        · exact hdisj a hav b hbw
      have hev_ins : Even (insert q₁ v).card := by
        rw [Finset.card_insert_of_notMem hq₁v]
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hodd
        exact ⟨t + 1, by omega⟩
      have hun_eq : insert q₁ v ∪ w'.erase q₁ = v ∪ w' := by
        ext x; simp only [mem_union, mem_insert, mem_erase]
        by_cases hxq : x = q₁
        · subst hxq; simp [hq₁m]
        · tauto
      have hgap_ins : gapOf w G (insert q₁ v) = r - pExp w q₁ := by
        unfold gapOf; rw [Finset.sum_insert hq₁v]; unfold gapOf at hgr; linarith
      have hw''_sub : w'.erase q₁ ⊆ primeSet w (w ^ max 20 (pExp w q₁)) := by
        intro b hb
        have hbw : b ∈ w' := mem_of_mem_erase hb
        have hbP : b ∈ primeSet w (w ^ y) := mem_powerset.mp hw'P hbw
        have hbs := mem_primeSet_spec hw1 hbP
        have hbq : b < q₁ := lt_of_le_of_ne (Finset.le_max' w' b hbw) (ne_of_mem_erase hb)
        have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (mem_filter.mp hq₁P).1).1.pos
        have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
        have hbp : pExp w b ≤ max 20 (pExp w q₁) :=
          (div_le_div_of_nonneg_right (Real.log_le_log hbpos (by exact_mod_cast hbq.le)) hlw.le).trans (le_max_right _ _)
        have hbpow : (b : ℝ) ≤ w ^ max 20 (pExp w q₁) := by
          have h1 : Real.log (b : ℝ) ≤ max 20 (pExp w q₁) * Real.log w := (div_le_iff₀ hlw).mp hbp
          have h2 := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log hbpos, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
        unfold primeSet; rw [mem_filter, mem_Icc]
        exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 _).le).mpr hbpow⟩, hbs.1⟩
      have hadm2 := admTree_split_even hdisj2 hev_ins (hun_eq.symm ▸ hvw) hw''_sub
      rw [hgap_ins] at hadm2
      refine mem_filter.mpr ⟨hadm2, ?_⟩
      have hdisj_er : Disjoint (insert q₁ v) (w'.erase q₁) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; exact lt_irrefl x (hdisj2 x hx1 x hx2)
      have hgap_tot : gapOf w G (v ∪ w') = gapOf w (r - pExp w q₁) (w'.erase q₁) := by
        rw [← hun_eq]; unfold gapOf; rw [Finset.sum_union hdisj_er]; unfold gapOf at hgap_ins; linarith
      linarith)
  rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)] at hle_sum
  -- Apply tree_tilt_compact_mass_le to each q₁ ∈ P1!
  have hterm : ∀ q₁ ∈ P1,
      (prodR ({q₁} : Finset ℕ))⁻¹ * ∑ w'' ∈ Bfn {q₁}, (prodR w'')⁻¹ ≤
        (9 / 4 : ℝ) * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) *
          ((48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ))) := by
    intro q₁ hq₁
    obtain ⟨hq₁P, h3q⟩ := mem_filter.mp hq₁
    have hq₁s := mem_primeSet_spec hw1 hq₁P
    have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁s.1.pos
    have hq₁_le_min : pExp w q₁ ≤ min y (r / 3) := by
      have := hq₁s.2.2.2.2; rwa [Real.log_rpow hw0, mul_div_cancel_right₀ _ hlw.ne'] at this
    have hq₁_le_y : pExp w q₁ ≤ y := hq₁_le_min.trans (min_le_left _ _)
    set X₁ := max 20 (pExp w q₁)
    set r' := r - pExp w q₁
    have hX₁20 : 20 ≤ X₁ := le_max_left _ _
    have hX₁_le_y : X₁ ≤ y := max_le hy hq₁_le_y
    have hr'_ge : (2 / 3 : ℝ) * r ≤ r' := by dsimp [r']; linarith
    have hr'_lo : (19 : ℝ) / 10 * X₁ ≤ r' := by
      dsimp [X₁]; rcases max_cases 20 (pExp w q₁) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; linarith
      · rw [hm]; dsimp [r']; linarith
    have hr'_k : 4 * k ≤ r' := by linarith
    have hlogr' : Real.log r' ≤ 2 * Real.log w := (Real.log_le_log (by linarith) (by dsimp [r']; linarith [hq₁s.2.2.2.1])).trans hlogr
    have htilt := tree_tilt_compact_mass_le hw hlw_ge hX₁20 hr'_lo hr'_k hlogr' hk
    have hprod_q : (prodR ({q₁} : Finset ℕ))⁻¹ = (q₁ : ℝ)⁻¹ := by unfold prodR; simp
    have hBfn_eq : Bfn {q₁} = (admTree w (w ^ X₁) r').filter (fun w'' => gapOf w r' w'' ≤ k) := by
      simp only [Bfn, Finset.singleton_nonempty, dite_true, Finset.max'_singleton]; rfl
    rw [hprod_q, hBfn_eq]
    have h1 := mul_le_mul_of_nonneg_left htilt (by positivity : 0 ≤ (q₁ : ℝ)⁻¹)
    refine h1.trans ?_
    have hr'_sq : 1 / r' ^ 2 ≤ (9 / 4 : ℝ) / r ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < r')) (sq_pos_of_pos hrpos)]
      nlinarith [hr'_ge]
    have hexp_split : Real.exp (-r' / (16 * X₁)) ≤
        Real.exp (-r / (48 * y)) * (48 * X₁ / r) := by
      have hX₁pos : 0 < X₁ := by linarith
      have h24 : -r' / (16 * X₁) ≤ -r / (24 * X₁) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hsum : -r / (24 * X₁) = (-r / (48 * X₁)) + (-r / (48 * X₁)) := by ring
      have hle1 : Real.exp (-r / (48 * X₁)) ≤ Real.exp (-r / (48 * y)) := by
        apply Real.exp_le_exp.mpr
        have : r / (48 * y) ≤ r / (48 * X₁) := div_le_div_of_nonneg_left hrpos.le (by positivity) (by linarith)
        rw [neg_div, neg_div]; linarith
      have hle2 : Real.exp (-r / (48 * X₁)) ≤ 48 * X₁ / r := by
        have hpos_u : 0 < r / (48 * X₁) := by positivity
        have he := Real.add_one_le_exp (r / (48 * X₁))
        have hinv : (Real.exp (r / (48 * X₁)))⁻¹ ≤ (r / (48 * X₁))⁻¹ :=
          inv_anti₀ hpos_u (by linarith)
        rw [← Real.exp_neg, inv_div] at hinv
        rwa [show -(r / (48 * X₁)) = -r / (48 * X₁) by ring] at hinv
      calc Real.exp (-r' / (16 * X₁))
          ≤ Real.exp (-r / (24 * X₁)) := Real.exp_le_exp.mpr h24
        _ = Real.exp (-r / (48 * X₁)) * Real.exp (-r / (48 * X₁)) := by rw [hsum, Real.exp_add]
        _ ≤ Real.exp (-r / (48 * y)) * (48 * X₁ / r) := mul_le_mul hle1 hle2 (Real.exp_pos _).le (Real.exp_pos _).le
    have hcoeff_nn : 0 ≤ cTilt * (k + 1) ^ 3 := by have := cTilt_pos; positivity
    have hrearr1 : (q₁ : ℝ)⁻¹ * (cTilt * (k + 1) ^ 3 / r' ^ 2 * Real.exp (-r' / (16 * X₁))) =
        (q₁ : ℝ)⁻¹ * (cTilt * (k + 1) ^ 3) * (1 / r' ^ 2) * Real.exp (-r' / (16 * X₁)) := by ring
    have hrearr2 : (9 / 4 : ℝ) * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) *
        (48 * X₁ / (r * (q₁ : ℝ))) =
        (q₁ : ℝ)⁻¹ * (cTilt * (k + 1) ^ 3) * ((9 / 4 : ℝ) / r ^ 2) *
          (Real.exp (-r / (48 * y)) * (48 * X₁ / r)) := by field_simp
    rw [hrearr1, hrearr2]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr'_sq (by positivity)) hexp_split
      (Real.exp_pos _).le (by positivity)
  have hsum_q : ∑ q₁ ∈ P1, (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) ≤ 100 := by
    have hsplit_q : ∀ q₁ ∈ P1,
        (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) ≤
          (960 / r) * (q₁ : ℝ)⁻¹ + (48 / r) * (pExp w q₁ / (q₁ : ℝ)) := by
      intro q₁ hq₁
      have hq₁s := mem_primeSet_spec hw1 (mem_filter.mp hq₁).1
      have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁s.1.pos
      have hmax : max 20 (pExp w q₁) ≤ 20 + pExp w q₁ := max_le (by linarith [hq₁s.2.2.2.1]) (by linarith)
      have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 48))
        (by positivity : 0 ≤ r * (q₁ : ℝ))
      refine h1.trans (le_of_eq ?_); field_simp; ring
    have hsub20 : P1.filter (fun q₁ => pExp w q₁ ≤ 20) ⊆ primeSet w (w ^ (20 : ℝ)) := by
      intro q₁ hq₁
      have hq₁P := (mem_filter.mp (mem_filter.mp hq₁).1).1
      have hle20 := (mem_filter.mp hq₁).2
      have hq₁s := mem_primeSet_spec hw1 hq₁P
      have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁s.1.pos
      have hpow : (q₁ : ℝ) ≤ w ^ (20 : ℝ) := by
        have h1 : Real.log (q₁ : ℝ) ≤ 20 * Real.log w := (div_le_iff₀ hlw).mp hle20
        have h2 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hq₁pos, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
      unfold primeSet; rw [mem_filter, mem_Icc]
      exact ⟨⟨(mem_Icc.mp (mem_filter.mp hq₁P).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hq₁s.1⟩
    -- Even simpler: split P1 into e ≤ 20 and e > 20!
    rw [← Finset.sum_filter_add_sum_filter_not P1 (fun q₁ => pExp w q₁ ≤ 20)]
    have hlo : ∑ q₁ ∈ P1.filter (fun q₁ => pExp w q₁ ≤ 20), (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) ≤ 50 := by
      have heq : ∑ q₁ ∈ P1.filter (fun q₁ => pExp w q₁ ≤ 20), (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) =
          (960 / r) * ∑ q₁ ∈ P1.filter (fun q₁ => pExp w q₁ ≤ 20), (q₁ : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q₁ hq₁
        rw [max_eq_left (mem_filter.mp hq₁).2]; ring
      rw [heq]
      have hinv := sum_inv_p_e_log_le hw (le_refl 1) (by norm_num : (1 : ℝ) ≤ 20)
        (P1.filter (fun q₁ => pExp w q₁ ≤ 20)) (fun q₁ hq₁ => by
          have hs := mem_primeSet_spec hw1 (hsub20 hq₁)
          exact ⟨hs.1, hs.2.2.2.1, (mem_filter.mp hq₁).2⟩)
      rw [div_one] at hinv
      have hlog20 : Real.log 20 ≤ 4 := by
        have h1 : (20 : ℝ) ≤ Real.exp 4 := by
          have he2 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h4 : Real.exp 4 = (Real.exp 1 ^ 2) ^ 2 := by rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
          have hsq : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
          rw [h4]; nlinarith
        simpa [Real.log_exp] using Real.log_le_log (by norm_num) h1
      have herr : (4 * CM + 2) / (1 * Real.log w) ≤ 1 := by
        rw [one_mul, div_le_one hlw]; unfold cA at hlw_cA; linarith [CM_pos]
      have hsum5 : ∑ q₁ ∈ P1.filter (fun q₁ => pExp w q₁ ≤ 20), (q₁ : ℝ)⁻¹ ≤ 5 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hsum5 (by positivity : 0 ≤ 960 / r)
      have h2 : 960 / r * 5 ≤ 50 := by rw [div_mul_eq_mul_div, div_le_iff₀ hrpos]; linarith
      linarith
    have hhi : ∑ q₁ ∈ P1.filter (fun q₁ => ¬ pExp w q₁ ≤ 20), (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) ≤ 50 := by
      have heq : ∑ q₁ ∈ P1.filter (fun q₁ => ¬ pExp w q₁ ≤ 20), (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) =
          (48 / r) * ∑ q₁ ∈ P1.filter (fun q₁ => ¬ pExp w q₁ ≤ 20), pExp w q₁ / (q₁ : ℝ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q₁ hq₁
        have hgt : 20 ≤ pExp w q₁ := le_of_not_ge (mem_filter.mp hq₁).2
        rw [max_eq_right hgt]; ring
      rw [heq]
      have hsub_r3 : P1.filter (fun q₁ => ¬ pExp w q₁ ≤ 20) ⊆ primeSet w (w ^ (r / 3)) := by
        intro q₁ hq₁
        have hq₁P := (mem_filter.mp (mem_filter.mp hq₁).1).1
        have hq₁s := mem_primeSet_spec hw1 hq₁P
        have hle_r3 : pExp w q₁ ≤ r / 3 := by linarith [(mem_filter.mp (mem_filter.mp hq₁).1).2]
        have hq₁pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq₁s.1.pos
        have hpow : (q₁ : ℝ) ≤ w ^ (r / 3) := by
          have h1 : Real.log (q₁ : ℝ) ≤ (r / 3) * Real.log w := (div_le_iff₀ hlw).mp hle_r3
          have h2 := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log hq₁pos, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
        unfold primeSet; rw [mem_filter, mem_Icc]
        exact ⟨⟨(mem_Icc.mp (mem_filter.mp hq₁P).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hq₁s.1⟩
      have hesum := sum_e_div_p_le hw (by linarith : 1 ≤ r / 3) _ hsub_r3
      have hlog4 : Real.log 4 / Real.log w ≤ 1 := by
        rw [div_le_one hlw]
        exact Real.log_le_log (by norm_num) hw
      have hsum_le : ∑ q₁ ∈ P1.filter (fun q₁ => ¬ pExp w q₁ ≤ 20), pExp w q₁ / (q₁ : ℝ) ≤ r / 3 + 1 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 48 / r)
      have h2 : 48 / r * (r / 3 + 1) ≤ 50 := by
        have : 48 / r * (r / 3 + 1) = 16 + 48 / r := by field_simp; ring
        rw [this]
        have : 48 / r ≤ 1 := by rw [div_le_one hrpos]; linarith
        linarith
      linarith
    linarith
  calc ∑ w' ∈ Sw, (prodR w')⁻¹
      ≤ ∑ q₁ ∈ P1, (prodR ({q₁} : Finset ℕ))⁻¹ * ∑ w'' ∈ Bfn {q₁}, (prodR w'')⁻¹ := hle_sum
    _ ≤ ∑ q₁ ∈ P1, (9 / 4 : ℝ) * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) *
          ((48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ))) := Finset.sum_le_sum hterm
    _ = (9 / 4 : ℝ) * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) *
          ∑ q₁ ∈ P1, (48 * max 20 (pExp w q₁)) / (r * (q₁ : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ (9 / 4 : ℝ) * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) * 100 :=
          mul_le_mul_of_nonneg_left hsum_q (by have := cTilt_pos; positivity)
    _ ≤ cOddCont * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) := by
          unfold cOddCont
          have hnn : 0 ≤ cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) := by
            have := cTilt_pos; positivity
          linarith [show (9 / 4 : ℝ) * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) * 100 =
            225 * (cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y))) by ring,
            show 500 * cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) =
            500 * (cTilt * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y))) by ring]

lemma prefix_slab_le {w z G : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w)) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    ∀ a : ℝ, 2 - Δ ≤ a → ∀ p ∈ primeSet w z,
      ∑ v ∈ (admTree w z G).filter (fun v =>
          2 ≤ v.card ∧ v.card ≤ 2 * M ∧ (∃ hne : v.Nonempty, v.min' hne = p) ∧
          a < gapOf w G v ∧ gapOf w G v ≤ a + Δ), (prodR v)⁻¹ ≤
        (cSlab / 2) / B ^ 2 * (cubicQ a Δ / ((p : ℝ) * pExp w p)) := by
  intro B Δ M a ha p hp
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hBpos : 0 < B := by linarith
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hp).1.pos
  have hp1 : 1 < pExp w p := (mem_primeSet_spec hw1 hp).2.2.2.1
  have hΔ4 : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hQ_nn : 0 ≤ cubicQ a Δ := cubicQ_nonneg (by linarith) (by dsimp [Δ]; positivity)
  set S := (admTree w z G).filter (fun v =>
    2 ≤ v.card ∧ v.card ≤ 2 * M ∧ (∃ hne : v.Nonempty, v.min' hne = p) ∧
    a < gapOf w G v ∧ gapOf w G v ≤ a + Δ)
  by_cases haG : G ≤ a
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro v hv
      obtain ⟨hvT, _, _, _, hga, _⟩ := mem_filter.mp hv
      have hgle : gapOf w G v ≤ G := by
        unfold gapOf; have : 0 ≤ ∑ q ∈ v, pExp w q := Finset.sum_nonneg (fun q hq => by
          linarith [(mem_primeSet_spec hw1 (mem_powerset.mp (mem_filter.mp hvT).1 hq)).2.2.2.1])
        linarith
      linarith
    rw [hemp, Finset.sum_empty]; have := cSlab_pos; positivity
  push Not at haG
  have hwB : w ^ B = z := by
    rw [Real.rpow_def_of_pos hw0]
    have : Real.log w * B = Real.log z := by dsimp [B]; field_simp
    rw [this, Real.exp_log hz]
  have hlogB_ge2 : 2 ≤ Real.log B := by
    have he2 : Real.exp 2 ≤ 20 := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) (he2.trans hB)
    rwa [Real.log_exp] at this
  have hM1 : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_le : (M : ℝ) ≤ 10 * Real.log B + 1 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log B by positivity)]
  have hpow_exp : (1 + cStepT / Real.log w) ^ (M - 1) ≤ Real.exp (22 * cStepT) := by
    have h1 : 1 + cStepT / Real.log w ≤ Real.exp (cStepT / Real.log w) := by
      linarith [Real.add_one_le_exp (cStepT / Real.log w)]
    have h2 := pow_le_pow_left₀ (by have := cStepT_pos; positivity) h1 (M - 1)
    rw [← Real.exp_nat_mul] at h2
    refine h2.trans (Real.exp_le_exp.mpr ?_)
    have hle : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    have hcs_nn : 0 ≤ cStepT / Real.log w := div_nonneg cStepT_pos.le hlw.le
    have h3 := (mul_le_mul_of_nonneg_right hle hcs_nn).trans (mul_le_mul_of_nonneg_right hM_le hcs_nn)
    have h4 : 10 * Real.log B * (cStepT / Real.log w) ≤ 20 * cStepT := by
      have hrat : Real.log B / Real.log w ≤ 2 := (div_le_iff₀ hlw).mpr hlogB
      have heq : 10 * Real.log B * (cStepT / Real.log w) = 10 * cStepT * (Real.log B / Real.log w) := by ring
      rw [heq]; nlinarith [cStepT_pos]
    have h5 : 1 * (cStepT / Real.log w) ≤ cStepT := by
      have : cStepT / Real.log w ≤ cStepT := div_le_self cStepT_pos.le (by linarith)
      linarith
    linarith only [h3, h4, h5, cStepT_pos, show (10 * Real.log B + 1) * (cStepT / Real.log w) =
      10 * Real.log B * (cStepT / Real.log w) + 1 * (cStepT / Real.log w) by ring]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun v => Even v.card)]
  have hEv_sub : S.filter (fun v => Even v.card) ⊆ (admTree w z G).filter (fun v =>
      Even v.card ∧ 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
      (∃ hne : v.Nonempty, v.min' hne = p) ∧ a < gapOf w G v ∧ gapOf w G v ≤ a + Δ) := by
    intro v hv; obtain ⟨hvS, hev⟩ := mem_filter.mp hv; obtain ⟨hvT, h2, hhi, hmin, hga, hgb⟩ := mem_filter.mp hvS
    exact mem_filter.mpr ⟨hvT, hev, h2, hhi, hmin, hga, hgb⟩
  have hOd_sub : S.filter (fun v => ¬ Even v.card) ⊆ (admTree w z G).filter (fun v =>
      ¬ Even v.card ∧ 3 ≤ v.card ∧ v.card ≤ 2 * M + 1 ∧
      (∃ hne : v.Nonempty, v.min' hne = p) ∧ a < gapOf w G v ∧ gapOf w G v ≤ a + Δ) := by
    intro v hv; obtain ⟨hvS, hod⟩ := mem_filter.mp hv; obtain ⟨hvT, h2, hhi, hmin, hga, hgb⟩ := mem_filter.mp hvS
    have h3 : 3 ≤ v.card := by
      by_contra hlt
      have hv2 : v.card = 2 := by omega
      exact hod (by rw [hv2]; exact even_two)
    exact mem_filter.mpr ⟨hvT, hod, h3, by omega, hmin, hga, hgb⟩
  have hev_le : ∑ v ∈ S.filter (fun v => Even v.card), (prodR v)⁻¹ ≤
      (p : ℝ)⁻¹ * evenMass w z G M a Δ p := by
    unfold evenMass; rw [← mul_assoc, inv_mul_cancel₀ hppos.ne', one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg hEv_sub (fun _ _ _ => by unfold prodR; positivity)
  have hod_le : ∑ v ∈ S.filter (fun v => ¬ Even v.card), (prodR v)⁻¹ ≤
      (p : ℝ)⁻¹ * oddMass w z G M a Δ p := by
    unfold oddMass; rw [← mul_assoc, inv_mul_cancel₀ hppos.ne', one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg hOd_sub (fun _ _ _ => by unfold prodR; positivity)
  set Ck := cInitT * (1 + cStepT / Real.log w) ^ (M - 1)
  have hCk_pos : 0 < Ck := by dsimp [Ck]; have := cInitT_pos; have := cStepT_pos; positivity
  have hCk_le : Ck ≤ cInitT * Real.exp (22 * cStepT) :=
    mul_le_mul_of_nonneg_left hpow_exp cInitT_pos.le
  have hGsq : 1 / G ^ 2 ≤ 1 / B ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hBpos) (by nlinarith)
  have hphi_eq : tiltPhi B a / tiltPhi B G = 1 := by
    rw [tiltPhi_eq_one (by linarith : a ≤ 4 * B), tiltPhi_eq_one (by linarith : G ≤ 4 * B), div_one]
  have hEven_all := evenMass_tilt_barrier_le hw hlw_ge hB hG_lo M hM1
  have hbarE_raw := hEven_all a ha p (hwB.symm ▸ hp)
  have hbarO_raw := oddMass_step_of_even_tilt hw hlw_ge hB hG_lo hCk_pos M hEven_all a ha p (hwB.symm ▸ hp)
  rw [hwB, hphi_eq, mul_one] at hbarE_raw hbarO_raw
  have hCk_div : Ck / G ^ 2 ≤ cInitT * Real.exp (22 * cStepT) / B ^ 2 := by
    have h1 : Ck / G ^ 2 ≤ Ck / B ^ 2 := by
      have := mul_le_mul_of_nonneg_left hGsq hCk_pos.le
      linarith only [this, show Ck * (1 / G ^ 2) = Ck / G ^ 2 by ring, show Ck * (1 / B ^ 2) = Ck / B ^ 2 by ring]
    exact h1.trans (div_le_div_of_nonneg_right hCk_le (sq_nonneg B))
  have hbarE' : evenMass w z G M a Δ p ≤ cInitT * Real.exp (22 * cStepT) / B ^ 2 * (cubicQ a Δ / pExp w p) := by
    refine hbarE_raw.trans ?_
    have hite : (if 2 * pExp w p ≤ a + Δ ∧ a < G - 2 * pExp w p then cubicQ a Δ / pExp w p else 0) ≤
        cubicQ a Δ / pExp w p := by split_ifs; exact le_rfl; exact div_nonneg hQ_nn (by linarith)
    exact (mul_le_mul_of_nonneg_left hite (div_nonneg hCk_pos.le (sq_nonneg G))).trans
      (mul_le_mul_of_nonneg_right hCk_div (div_nonneg hQ_nn (by linarith)))
  have hbarO' : oddMass w z G M a Δ p ≤
      (1 + cDeltaT) * cInitT * Real.exp (22 * cStepT) / B ^ 2 * (cubicQ a Δ / pExp w p) := by
    refine hbarO_raw.trans ?_
    have hbr : (if pExp w p < a + Δ ∧ a < G - 3 * pExp w p then
          max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) + cDeltaT / Real.log w * (cubicQ a Δ / pExp w p) else 0) ≤
        (1 + cDeltaT) * (cubicQ a Δ / pExp w p) := by
      split_ifs
      · have hmax : max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) ≤ cubicQ a Δ / pExp w p :=
          max_le (div_nonneg hQ_nn (by linarith)) (by
            have : 0 ≤ Δ * pExp w p := by dsimp [Δ]; positivity
            linarith)
        have hcD : cDeltaT / Real.log w ≤ cDeltaT := div_le_self cDeltaT_pos.le (by linarith)
        have h2 := mul_le_mul_of_nonneg_right hcD (div_nonneg hQ_nn (by linarith only [hp1] : 0 ≤ pExp w p))
        linarith [show (1 + cDeltaT) * (cubicQ a Δ / pExp w p) =
          cubicQ a Δ / pExp w p + cDeltaT * (cubicQ a Δ / pExp w p) by ring]
      · exact mul_nonneg (by linarith [cDeltaT_pos]) (div_nonneg hQ_nn (by linarith only [hp1] : 0 ≤ pExp w p))
    have h1 := mul_le_mul_of_nonneg_left hbr (div_nonneg hCk_pos.le (sq_nonneg G))
    have h2 := mul_le_mul_of_nonneg_right hCk_div
      (mul_nonneg (by linarith only [cDeltaT_pos] : 0 ≤ 1 + cDeltaT) (div_nonneg hQ_nn (by linarith only [hp1] : 0 ≤ pExp w p)))
    have h1' : Ck / G ^ 2 * (if pExp w p < a + Δ ∧ a < G - 3 * pExp w p then
        max 0 (cubicQ a Δ / pExp w p - Δ * pExp w p) + cDeltaT / Real.log w * (cubicQ a Δ / pExp w p) else 0) ≤
        cInitT * Real.exp (22 * cStepT) / B ^ 2 * ((1 + cDeltaT) * (cubicQ a Δ / pExp w p)) := h1.trans h2
    refine h1'.trans (le_of_eq ?_); ring
  have hcD1 : 1 ≤ 1 + cDeltaT := by linarith [cDeltaT_pos]
  have hsum_EO : evenMass w z G M a Δ p + oddMass w z G M a Δ p ≤
      (cSlab / 2) / B ^ 2 * (cubicQ a Δ / pExp w p) := by
    have hnn : 0 ≤ cInitT * Real.exp (22 * cStepT) / B ^ 2 * (cubicQ a Δ / pExp w p) := by
      have := cInitT_pos; positivity
    have h1 : (1 + cDeltaT) * cInitT * Real.exp (22 * cStepT) / B ^ 2 * (cubicQ a Δ / pExp w p) =
        (1 + cDeltaT) * (cInitT * Real.exp (22 * cStepT) / B ^ 2 * (cubicQ a Δ / pExp w p)) := by ring
    have h2 : (cSlab / 2) / B ^ 2 * (cubicQ a Δ / pExp w p) =
        (2 * (1 + cDeltaT)) * (cInitT * Real.exp (22 * cStepT) / B ^ 2 * (cubicQ a Δ / pExp w p)) := by
      unfold cSlab; ring
    rw [h1] at hbarO'; rw [h2]
    nlinarith only [hbarE', hbarO', hcD1, hnn]
  have hmul := mul_le_mul_of_nonneg_left hsum_EO (by positivity : 0 ≤ (p : ℝ)⁻¹)
  linarith only [hev_le, hod_le, hmul,
    show (p : ℝ)⁻¹ * ((cSlab / 2) / B ^ 2 * (cubicQ a Δ / pExp w p)) =
      (cSlab / 2) / B ^ 2 * (cubicQ a Δ / ((p : ℝ) * pExp w p)) by field_simp]

lemma same_bin_sum_le {w z h : ℝ} (hw : 4 ≤ w) (hlw4 : 4 ≤ Real.log w)
    (hh0 : 0 < h) (hh : h ≤ 1 / Real.log w) {q : ℕ} (hq : q ∈ primeSet w z) :
    ∑ p ∈ (primeSet w z).filter (fun p => p < q ∧ pExp w q - h ≤ pExp w p), (p : ℝ)⁻¹ ≤
      (8 * CM + 8) / (pExp w q * Real.log w) := by
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hh4 : h ≤ 1 / 4 := hh.trans (by rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4)
  set y := pExp w q
  have hqs := mem_primeSet_spec hw1 hq
  have hy1 : 1 < y := hqs.2.2.2.1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqs.1.pos
  set Sp := (primeSet w z).filter (fun p => p < q ∧ y - h ≤ pExp w p)
  by_cases hyh : y - 2 * h ≤ 1
  · have hy2 : y ≤ 2 := by linarith
    have hm := sum_inv_p_e_le hw (le_refl 1) hy1.le Sp (fun p hp => by
      obtain ⟨hpP, hpq, _⟩ := mem_filter.mp hp
      have hps := mem_primeSet_spec hw1 hpP
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
      have hlt : Real.log (p : ℝ) / Real.log w < y := by
        unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
      exact ⟨hps.1, hps.2.2.2.1, hlt.le⟩)
    rw [div_one, one_mul] at hm
    have hy1_le : y - 1 ≤ 2 / Real.log w := by
      have : 2 * h ≤ 2 / Real.log w := by
        have := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (1 / Real.log w) = 2 / Real.log w by ring]
      linarith
    have hsum1 : ∑ p ∈ Sp, (p : ℝ)⁻¹ ≤ (4 * CM + 4) / Real.log w := by
      have : (4 * CM + 2) / Real.log w + 2 / Real.log w = (4 * CM + 4) / Real.log w := by ring
      linarith
    have h2 : (4 * CM + 4) / Real.log w ≤ (8 * CM + 8) / (y * Real.log w) := by
      rw [div_le_div_iff₀ hlw (by positivity)]
      have hcm := CM_pos
      have hprod : (4 * CM + 4) * y ≤ 8 * CM + 8 := by nlinarith
      have := mul_le_mul_of_nonneg_right hprod hlw.le
      linarith [show (4 * CM + 4) * (y * Real.log w) = (4 * CM + 4) * y * Real.log w by ring]
    exact hsum1.trans h2
  · push Not at hyh
    have hy2h_half : y / 2 ≤ y - 2 * h := by linarith
    have hm := sum_inv_p_e_le hw hyh.le (by linarith : y - 2 * h ≤ y) Sp (fun p hp => by
      obtain ⟨hpP, hpq, hlo⟩ := mem_filter.mp hp
      have hps := mem_primeSet_spec hw1 hpP
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
      have hlt : Real.log (p : ℝ) / Real.log w < y := by
        unfold y pExp; exact div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
      have hgt : y - 2 * h < Real.log (p : ℝ) / Real.log w := by
        unfold pExp at hlo; linarith
      exact ⟨hps.1, hgt, hlt.le⟩)
    have hmain_le : (y - (y - 2 * h)) / (y - 2 * h) ≤ 4 / (y * Real.log w) := by
      have h2 : (y - (y - 2 * h)) / (y - 2 * h) = (2 * h) / (y - 2 * h) := by ring
      rw [h2]
      have h3 : (2 * h) / (y - 2 * h) ≤ (4 * h) / y := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h4 : (4 * h) / y ≤ 4 / (y * Real.log w) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]
        have : h * Real.log w ≤ 1 := (le_div_iff₀ hlw).mp hh
        nlinarith
      linarith
    have herr_le : (4 * CM + 2) / ((y - 2 * h) * Real.log w) ≤ (8 * CM + 4) / (y * Real.log w) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcm := CM_pos
      have hprod : (4 * CM + 2) * y ≤ (8 * CM + 4) * (y - 2 * h) := by nlinarith
      have := mul_le_mul_of_nonneg_right hprod hlw.le
      linarith [show (4 * CM + 2) * (y * Real.log w) = (4 * CM + 2) * y * Real.log w by ring,
        show (8 * CM + 4) * ((y - 2 * h) * Real.log w) = (8 * CM + 4) * (y - 2 * h) * Real.log w by ring]
    have hsum_eq : 4 / (y * Real.log w) + (8 * CM + 4) / (y * Real.log w) =
        (8 * CM + 8) / (y * Real.log w) := by ring
    linarith

lemma sum_inv_p_mul_e_primeSet_le {w z : ℝ} (hw : 4 ≤ w) (hlw_cA : cA + 1 ≤ Real.log w)
    (hB : 2 ≤ Real.log z / Real.log w) (S : Finset ℕ) (hS : S ⊆ primeSet w z) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 2 := by
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  set B := Real.log z / Real.log w
  have hm := sum_inv_p_mul_e_le hw (le_refl 1) (by linarith : (1 : ℝ) < B) S (fun p hp => by
    have hs := mem_primeSet_spec hw1 (hS hp)
    exact ⟨hs.1, hs.2.2.2.1, hs.2.2.2.2⟩)
  have h1 : 1 / (1 : ℝ) - 1 / B ≤ 1 := by
    have : 0 ≤ 1 / B := by positivity
    linarith
  have h2 : (8 * CM + 4) / ((1 : ℝ) ^ 2 * Real.log w) ≤ 1 := by
    rw [one_pow, one_mul, div_le_one hlw]; unfold cA at hlw_cA; linarith
  simpa only [pExp] using hm.trans (by linarith)

lemma sum_inv_p_mul_e_tail_le {w z u₀ : ℝ} (hw : 4 ≤ w) (hlw_cA : cA + 1 ≤ Real.log w)
    (hu₀ : 2 ≤ u₀) (hB : u₀ ≤ Real.log z / Real.log w)
    (S : Finset ℕ) (hS : S ⊆ primeSet w z) (hlo : ∀ p ∈ S, u₀ ≤ pExp w p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 4 / u₀ := by
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  set B := Real.log z / Real.log w
  have hm := sum_inv_p_mul_e_le hw (by linarith : (1 : ℝ) ≤ u₀ / 2) (by linarith : u₀ / 2 < B) S (fun p hp => by
    have hs := mem_primeSet_spec hw1 (hS hp)
    have hp_lo := hlo p hp
    unfold pExp at hp_lo
    exact ⟨hs.1, by linarith, hs.2.2.2.2⟩)
  have h1 : 1 / (u₀ / 2) - 1 / B ≤ 2 / u₀ := by
    have h1a : 1 / (u₀ / 2) = 2 / u₀ := by field_simp
    have h1b : 0 ≤ 1 / B := div_nonneg zero_le_one (by linarith)
    linarith
  have h2 : (8 * CM + 4) / ((u₀ / 2) ^ 2 * Real.log w) ≤ 2 / u₀ := by
    have hcA : (8 * CM + 4) / Real.log w ≤ 1 := by
      rw [div_le_one hlw]; unfold cA at hlw_cA; linarith
    have heq : (8 * CM + 4) / ((u₀ / 2) ^ 2 * Real.log w) = ((8 * CM + 4) / Real.log w) * (4 / u₀ ^ 2) := by
      field_simp; ring
    rw [heq]
    have h4 : 4 / u₀ ^ 2 ≤ 2 / u₀ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
      nlinarith
    have h1' := mul_le_mul_of_nonneg_right hcA (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg u₀))
    linarith
  have hsum4 : 2 / u₀ + 2 / u₀ = 4 / u₀ := by ring
  simpa only [pExp] using hm.trans (by linarith)

lemma card_ge_two_of_gap_le {w z G L : ℝ} (hw : 1 < w)
    (hB0 : 0 ≤ Real.log z / Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hLB : L < (9 : ℝ) / 10 * (Real.log z / Real.log w))
    {u : Finset ℕ} (hu : u ⊆ primeSet w z) (hgu : gapOf w G u ≤ L) :
    2 ≤ u.card := by
  by_contra hlt
  have hc : u.card = 0 ∨ u.card = 1 := by omega
  rcases hc with h0 | h1
  · have hemp : u = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp] at hgu; unfold gapOf at hgu; simp at hgu
    linarith
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1
    have hqP : q ∈ primeSet w z := hu (mem_singleton_self q)
    have hqe : pExp w q ≤ Real.log z / Real.log w := (mem_primeSet_spec hw hqP).2.2.2.2
    unfold gapOf at hgu; simp at hgu; linarith

lemma cubicQ_div_sq_le {a Δ : ℝ} (ha : 100 ≤ a) (hΔ0 : 0 < Δ) (hΔ4 : Δ ≤ 1 / 4) :
    cubicQ a Δ / a ^ 2 ≤ 2 * Δ := by
  have ha0 : 0 < a := by linarith
  have h1 := cubicQ_le_mul_sq ha0.le hΔ0.le
  rw [div_le_iff₀ (sq_pos_of_pos ha0)]
  have h2 : (a + Δ) ^ 2 ≤ 2 * a ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hΔ0.le
  linarith [show Δ * (2 * a ^ 2) = 2 * Δ * a ^ 2 by ring]

lemma sum_prod_split_insert_le (p : ℕ) (hp : 0 < p)
    (S : Finset (Finset ℕ)) (f : Finset ℕ → Finset ℕ) (g : Finset ℕ → Finset ℕ)
    (hsplit : ∀ u ∈ S, insert p (f u ∪ g u) = u ∧ p ∉ f u ∧ p ∉ g u ∧ Disjoint (f u) (g u))
    (A : Finset (Finset ℕ)) (B : Finset ℕ → Finset (Finset ℕ))
    (hA : ∀ u ∈ S, f u ∈ A) (hB : ∀ u ∈ S, g u ∈ B (f u)) :
    ∑ u ∈ S, (prodR u)⁻¹ ≤ (p : ℝ)⁻¹ * ∑ v ∈ A, (prodR v)⁻¹ * ∑ w' ∈ B v, (prodR w')⁻¹ := by
  let phi : Finset ℕ → (_ : Finset ℕ) × Finset ℕ := fun u => ⟨f u, g u⟩
  have hinj : ∀ u₁ ∈ S, ∀ u₂ ∈ S, phi u₁ = phi u₂ → u₁ = u₂ := by
    intro u₁ h₁ u₂ h₂ heq
    have hf : f u₁ = f u₂ := congrArg Sigma.fst heq
    have hg : g u₁ = g u₂ := congrArg Sigma.snd heq
    rw [← (hsplit u₁ h₁).1, ← (hsplit u₂ h₂).1, hf, hg]
  have hsub : S.image phi ⊆ A.sigma B := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    exact mem_sigma.mpr ⟨hA u hu, hB u hu⟩
  have hsum_img : ∑ u ∈ S, (prodR u)⁻¹ =
      (p : ℝ)⁻¹ * ∑ x ∈ S.image phi, (prodR x.1)⁻¹ * (prodR x.2)⁻¹ := by
    rw [Finset.sum_image (fun u₁ h₁ u₂ h₂ heq => hinj u₁ h₁ u₂ h₂ heq), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    obtain ⟨hun, hpf, hpg, hdj⟩ := hsplit u hu
    have hpfg : p ∉ f u ∪ g u := by simp [hpf, hpg]
    unfold prodR
    conv_lhs => rw [← hun, Finset.prod_insert hpfg, Finset.prod_union hdj]
    rw [mul_inv, mul_inv]
  rw [hsum_img]
  have hp_nn : 0 ≤ (p : ℝ)⁻¹ := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hp_nn
  have hle : ∑ x ∈ S.image phi, (prodR x.1)⁻¹ * (prodR x.2)⁻¹ ≤
      ∑ x ∈ A.sigma B, (prodR x.1)⁻¹ * (prodR x.2)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)
  refine hle.trans (le_of_eq ?_)
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.mul_sum]

lemma contMass_any_le {w z G k y r : ℝ} (hw : 4 ≤ w)
    (hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w)
    (hk : 3 ≤ k) (hy : 20 ≤ y) (hr_lo : (19 : ℝ) / 10 * y ≤ r) (hr : max 100 (8 * k) ≤ r)
    (hlogr : Real.log r ≤ 2 * Real.log w)
    (v : Finset ℕ) (hgr : gapOf w G v = r) :
    ∑ w' ∈ (primeSet w (w ^ y)).powerset.filter (fun w' =>
        (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k),
      (prodR w')⁻¹ ≤ cOddCont * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * y)) := by
  by_cases hev : Even v.card
  · set Sw := (primeSet w (w ^ y)).powerset.filter (fun w' =>
      (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k)
    have hsub : Sw ⊆ (admTree w (w ^ y) r).filter (fun w' => gapOf w r w' ≤ k) := by
      intro w' hw'
      obtain ⟨hw'P, hdisj, hvw, hgk⟩ := mem_filter.mp hw'
      have hadm := admTree_split_even hdisj hev hvw (mem_powerset.mp hw'P)
      rw [hgr] at hadm
      have hdj : Disjoint v w' := by
        rw [Finset.disjoint_left]; intro x hxv hxw; exact lt_irrefl x (hdisj x hxv x hxw)
      have hgap : gapOf w G (v ∪ w') = gapOf w r w' := by
        unfold gapOf; rw [Finset.sum_union hdj]; unfold gapOf at hgr; linarith
      exact mem_filter.mpr ⟨hadm, hgap ▸ hgk⟩
    have hle : ∑ w' ∈ Sw, (prodR w')⁻¹ ≤
        ∑ w' ∈ (admTree w (w ^ y) r).filter (fun w' => gapOf w r w' ≤ k), (prodR w')⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)
    have hr4k : 4 * k ≤ r := by linarith [(le_max_right (100 : ℝ) (8 * k)).trans hr]
    have htilt := tree_tilt_compact_mass_le hw hlw_ge hy hr_lo hr4k hlogr hk
    refine (hle.trans htilt).trans ?_
    have hrpos : 0 < r := by linarith [(le_max_left (100 : ℝ) (8 * k)).trans hr]
    have hypos : 0 < y := by linarith
    have hexp : Real.exp (-r / (16 * y)) ≤ Real.exp (-r / (48 * y)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      have : r / (48 * y) ≤ r / (16 * y) := div_le_div_of_nonneg_left hrpos.le (by positivity) (by linarith)
      linarith
    have hc : cTilt ≤ cOddCont := by unfold cOddCont; linarith [cTilt_pos]
    have h1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (k + 1) ^ 3)) (sq_nonneg r))
      (Real.exp_pos (-r / (16 * y))).le
    have h2 := mul_le_mul_of_nonneg_left hexp (by have := cOddCont_pos; positivity : 0 ≤ cOddCont * (k + 1) ^ 3 / r ^ 2)
    exact h1.trans h2
  · exact contMass_odd_le hw hlw_ge hk hy hr hlogr v hev hgr

lemma prefix_weighted_slab_le {w z G a₀ b : ℝ} (hw : 4 ≤ w) (hz : 0 < z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (ha₀ : 2 - 1 / Real.log w ≤ a₀) (_hab : a₀ ≤ b)
    (p : ℕ) (hp : p ∈ primeSet w z)
    (S : Finset (Finset ℕ))
    (hS : S ⊆ (admTree w z G).filter (fun v =>
      2 ≤ v.card ∧ v.card ≤ 2 * ⌈10 * Real.log (Real.log z / Real.log w)⌉₊ ∧
      (∃ hne : v.Nonempty, v.min' hne = p) ∧ a₀ < gapOf w G v ∧ gapOf w G v ≤ b))
    (wgt : Finset ℕ → ℝ) (F : ℝ → ℝ)
    (hwgt_nn : ∀ v ∈ S, 0 ≤ wgt v)
    (hwgt_le : ∀ v ∈ S, wgt v ≤ F (gapOf w G v))
    (hF_nn : ∀ r, a₀ ≤ r → 0 ≤ F r)
    (hF_anti : ∀ r₁ r₂, a₀ ≤ r₁ → r₁ ≤ r₂ → F r₂ ≤ F r₁) :
    let B := Real.log z / Real.log w
    let Δ := 1 / Real.log w
    let N := ⌈(b - a₀) / Δ⌉₊
    ∑ v ∈ S, (prodR v)⁻¹ * wgt v ≤
      (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
        ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ) := by
  intro B Δ N
  have hw1 : 1 < w := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  set M := ⌈10 * Real.log B⌉₊
  have hcov : S ⊆ (Finset.range N).biUnion (fun i =>
      S.filter (fun v => a₀ + (i : ℝ) * Δ < gapOf w G v ∧ gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ)) := by
    intro v hv
    obtain ⟨_, _, _, _, hga, hgb⟩ := mem_filter.mp (hS hv)
    set t := (gapOf w G v - a₀) / Δ
    have ht_pos : 0 < t := div_pos (by linarith) hΔpos
    set m := ⌈t⌉₊
    have hm1 : 1 ≤ m := Nat.ceil_pos.mpr ht_pos
    have hmN : m ≤ N := Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hΔpos.le)
    refine mem_biUnion.mpr ⟨m - 1, mem_range.mpr (by omega), mem_filter.mpr ⟨hv, ?_, ?_⟩⟩
    · have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
      have hlt : (m : ℝ) - 1 < t := by linarith [Nat.ceil_lt_add_one ht_pos.le]
      rw [hcast]
      have := (lt_div_iff₀ hΔpos).mp hlt
      linarith
    · have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by rw [Nat.cast_sub hm1, Nat.cast_one]; ring
      have hle : t ≤ (m : ℝ) := Nat.le_ceil t
      rw [hcast]
      have := (div_le_iff₀ hΔpos).mp hle
      linarith
  have h1 : ∑ v ∈ S, (prodR v)⁻¹ * wgt v ≤
      ∑ i ∈ Finset.range N, ∑ v ∈ S.filter (fun v => a₀ + (i : ℝ) * Δ < gapOf w G v ∧
          gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ), (prodR v)⁻¹ * wgt v := by
    let gfun : Finset ℕ → ℝ := fun v => if v ∈ S then (prodR v)⁻¹ * wgt v else 0
    have hgfun_nn : ∀ v, 0 ≤ gfun v := by
      intro v; dsimp [gfun]; split_ifs with hv
      · exact mul_nonneg (by unfold prodR; positivity) (hwgt_nn v hv)
      · exact le_rfl
    have hlhs : ∑ v ∈ S, (prodR v)⁻¹ * wgt v = ∑ v ∈ S, gfun v :=
      Finset.sum_congr rfl (fun v hv => by dsimp [gfun]; rw [if_pos hv])
    have hrhs : ∑ i ∈ Finset.range N, ∑ v ∈ S.filter (fun v => a₀ + (i : ℝ) * Δ < gapOf w G v ∧
          gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ), (prodR v)⁻¹ * wgt v =
        ∑ i ∈ Finset.range N, ∑ v ∈ S.filter (fun v => a₀ + (i : ℝ) * Δ < gapOf w G v ∧
          gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ), gfun v :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v hv => by
        dsimp [gfun]; rw [if_pos (mem_filter.mp hv).1]))
    rw [hlhs, hrhs]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun v _ _ => hgfun_nn v)).trans
      (sum_biUnion_le_of_nonneg hgfun_nn)
  have h2 : ∀ i ∈ Finset.range N,
      ∑ v ∈ S.filter (fun v => a₀ + (i : ℝ) * Δ < gapOf w G v ∧ gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ),
        (prodR v)⁻¹ * wgt v ≤
      (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
        (cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ)) := by
    intro i _
    set ai := a₀ + (i : ℝ) * Δ
    have hai_ge : a₀ ≤ ai := by dsimp [ai]; linarith [mul_nonneg (Nat.cast_nonneg i) hΔpos.le]
    have hai_2 : 2 - Δ ≤ ai := ha₀.trans hai_ge
    have hF_i_nn : 0 ≤ F ai := hF_nn ai hai_ge
    have hpull : ∑ v ∈ S.filter (fun v => ai < gapOf w G v ∧ gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ),
        (prodR v)⁻¹ * wgt v ≤
        (∑ v ∈ S.filter (fun v => ai < gapOf w G v ∧ gapOf w G v ≤ ai + Δ), (prodR v)⁻¹) * F ai := by
      have hfeq : S.filter (fun v => ai < gapOf w G v ∧ gapOf w G v ≤ a₀ + ((i : ℝ) + 1) * Δ) =
          S.filter (fun v => ai < gapOf w G v ∧ gapOf w G v ≤ ai + Δ) := by
        congr 1; ext v; simp only [ai]; constructor <;> (rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩)
      rw [hfeq, Finset.sum_mul]
      apply Finset.sum_le_sum; intro v hv
      obtain ⟨hvS, hva, _⟩ := mem_filter.mp hv
      exact mul_le_mul_of_nonneg_left ((hwgt_le v hvS).trans (hF_anti ai (gapOf w G v) hai_ge hva.le))
        (by unfold prodR; positivity)
    have hsub_i : S.filter (fun v => ai < gapOf w G v ∧ gapOf w G v ≤ ai + Δ) ⊆
        (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
          (∃ hne : v.Nonempty, v.min' hne = p) ∧ ai < gapOf w G v ∧ gapOf w G v ≤ ai + Δ) := by
      intro v hv
      obtain ⟨hvS, hva, hvb⟩ := mem_filter.mp hv
      obtain ⟨hvT, h2c, hMc, hmin, _, _⟩ := mem_filter.mp (hS hvS)
      exact mem_filter.mpr ⟨hvT, h2c, hMc, hmin, hva, hvb⟩
    have hpslab := prefix_slab_le hw hz hlw_ge hB hlogB hG_lo hG_hi ai hai_2 p hp
    have hsum_i := (Finset.sum_le_sum_of_subset_of_nonneg hsub_i (fun _ _ _ => by unfold prodR; positivity)).trans hpslab
    refine hpull.trans ((mul_le_mul_of_nonneg_right hsum_i hF_i_nn).trans (le_of_eq ?_))
    ring
  calc ∑ v ∈ S, (prodR v)⁻¹ * wgt v
      ≤ ∑ i ∈ Finset.range N, ((cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
          (cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ))) := h1.trans (Finset.sum_le_sum h2)
    _ = (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
          ∑ i ∈ Finset.range N, cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ) := by
        rw [← Finset.mul_sum]

-- Defect 1: Large cardinality (> 2 * M)
lemma defect1_le {w z G k : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hB : 20 ≤ Real.log z / Real.log w) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    ∑ u ∈ ((admTree w z G).filter (fun u => gapOf w G u ≤ k)).filter (fun u => 2 * M < u.card),
      (prodR u)⁻¹ ≤ 2 / B ^ 3 := by
  intro B M
  have hcm : 4 * CM + 2 ≤ Real.log w := by
    have := (le_max_right 4 (cA + 1)).trans hlw_ge; unfold cA at this; linarith [CM_pos]
  have hsub : ((admTree w z G).filter (fun u => gapOf w G u ≤ k)).filter (fun u => 2 * M < u.card) ⊆
      (primeSet w z).powerset.filter (fun d => 2 * M ≤ d.card) := by
    intro u hu
    obtain ⟨huU, hcard⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp huU).1).1, hcard.le⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)).trans
    (sum_large_card_le hw hz hB hcm)

-- Defect 2: No prime with exponent in [2 * α * B, B / 200]
set_option maxHeartbeats 2200000 in
lemma defect2_le {w z G k α : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w)
    (hk : 3 ≤ k) (hα0 : 0 < α) (hα_hi : α ≤ 1 / 40000)
    (hB_α : 20 ≤ 2 * α * (Real.log z / Real.log w))
    (hB_sq : max 100 (8 * k) ≤ Real.sqrt (2 * α) * (Real.log z / Real.log w))
    (hlog2B : Real.log (2 * (Real.log z / Real.log w)) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w)) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    let U_mid := ((admTree w z G).filter (fun u => gapOf w G u ≤ k)).filter (fun u => u.card ≤ 2 * M)
    let r₀ := max 100 (8 * k)
    ∑ u ∈ U_mid.filter (fun u => ∀ p ∈ u, pExp w p < 2 * α * B ∨ B / 200 < pExp w p), (prodR u)⁻¹ ≤
      (800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) +
        1620 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) +
        400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B) / B ^ 2 := by
  intro B M U_mid r₀
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge
  have hlw_base : max 4 (cA + 1) ≤ Real.log w := max_le hlw4 hlw_cA
  set Δ := 1 / Real.log w
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ4 : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hsq_pos : 0 < Real.sqrt (2 * α) := Real.sqrt_pos.mpr (by linarith)
  have hsq_lt : Real.sqrt (2 * α) < 1 / 100 := by
    rw [show (1 / 100 : ℝ) = Real.sqrt (1 / 10000) by norm_num]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have hr₀100 : 100 ≤ r₀ := le_max_left _ _
  have hr₀8k : 8 * k ≤ r₀ := le_max_right _ _
  have hB_ge_10000 : 10000 ≤ B := by nlinarith
  have hB20 : 20 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hlogB : Real.log B ≤ 2 * Real.log w := (Real.log_le_log hBpos (by linarith : B ≤ 2 * B)).trans hlog2B
  have hlogG : Real.log G ≤ 2 * Real.log w := (Real.log_le_log (by linarith) hG_hi).trans hlog2B
  have hcSlab_ge1 : 1 ≤ cSlab := cSlab_ge_one
  have hcTilt_le : cTilt ≤ cOddCont := by unfold cOddCont; linarith [cTilt_pos]
  set D2 := U_mid.filter (fun u => ∀ p ∈ u, pExp w p < 2 * α * B ∨ B / 200 < pExp w p)
  let u_hi : Finset ℕ → Finset ℕ := fun u => u.filter (fun p => B / 200 < pExp w p)
  let u_lo : Finset ℕ → Finset ℕ := fun u => u.filter (fun p => pExp w p < 2 * α * B)
  have h2αB_le : 2 * α * B ≤ B / 200 := by nlinarith only [hα_hi, hBpos]
  have hsplit_D2 : ∀ u ∈ D2, u_hi u ∪ u_lo u = u ∧ Disjoint (u_hi u) (u_lo u) ∧
      (∀ a ∈ u_hi u, ∀ b ∈ u_lo u, b < a) ∧ u_lo u ⊆ primeSet w (w ^ (2 * α * B)) ∧
      u_hi u ∈ admTree w z G := by
    intro u hu
    obtain ⟨huM, hgap_band⟩ := mem_filter.mp hu
    have huT := (mem_filter.mp (mem_filter.mp huM).1).1
    have huP := mem_powerset.mp (mem_filter.mp huT).1
    have hun : u_hi u ∪ u_lo u = u := by
      ext p; simp only [u_hi, u_lo, mem_union, mem_filter]
      constructor
      · rintro (⟨hpu, _⟩ | ⟨hpu, _⟩) <;> exact hpu
      · intro hpu; rcases hgap_band p hpu with h1 | h2
        · exact Or.inr ⟨hpu, h1⟩
        · exact Or.inl ⟨hpu, h2⟩
    have hdj : Disjoint (u_hi u) (u_lo u) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
      linarith only [h1', h2', h2αB_le]
    have hord : ∀ a ∈ u_hi u, ∀ b ∈ u_lo u, b < a := by
      intro a ha b hb
      have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (huP (mem_filter.mp ha).1)).1.pos
      have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (huP (mem_filter.mp hb).1)).1.pos
      have he : pExp w b < pExp w a := by
        have h1' := (mem_filter.mp ha).2; have h2' := (mem_filter.mp hb).2
        linarith only [h1', h2', h2αB_le]
      unfold pExp at he
      exact_mod_cast (Real.log_lt_log_iff hbp hap).mp ((div_lt_div_iff_of_pos_right hlw).mp he)
    have hlo_sub : u_lo u ⊆ primeSet w (w ^ (2 * α * B)) := by
      intro b hb
      have hbP := huP (mem_filter.mp hb).1
      have hbs := mem_primeSet_spec hw1 hbP
      have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
      have hbe : pExp w b < 2 * α * B := (mem_filter.mp hb).2
      have hpow : (b : ℝ) ≤ w ^ (2 * α * B) := by
        have h1 : Real.log (b : ℝ) ≤ (2 * α * B) * Real.log w := (div_le_iff₀ hlw).mp hbe.le
        have h2 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hbp, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
      unfold primeSet; rw [mem_filter, mem_Icc]
      exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hbs.1⟩
    have hhi_adm : u_hi u ∈ admTree w z G := by
      refine admTree_upper_segment huT (Finset.filter_subset _ u) ?_
      intro a ha b hbu hab
      have hap : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (huP (mem_filter.mp ha).1)).1.pos
      have hle : pExp w a ≤ pExp w b :=
        div_le_div_of_nonneg_right (Real.log_le_log hap (by exact_mod_cast hab)) hlw.le
      exact mem_filter.mpr ⟨hbu, lt_of_lt_of_le (mem_filter.mp ha).2 hle⟩
    exact ⟨hun, hdj, hord, hlo_sub, hhi_adm⟩
  set P_hi := (primeSet w z).filter (fun p => B / 200 < pExp w p)
  have hPhi_tail : ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) * pExp w p) ≤ 800 / B := by
    have h1 := sum_inv_p_mul_e_tail_le hw hlw_cA (by linarith : 2 ≤ B / 200) (by linarith : B / 200 ≤ B)
      P_hi (Finset.filter_subset _ _) (fun p hp => (mem_filter.mp hp).2.le)
    refine h1.trans (le_of_eq ?_); field_simp; ring
  have hPhi_inv : ∑ p ∈ P_hi, (p : ℝ)⁻¹ ≤ 7 := by
    have h1 := sum_inv_p_e_log_le hw (by linarith : 1 ≤ B / 200) (by linarith : B / 200 ≤ B)
      P_hi (fun p hp => by
        have hs := mem_primeSet_spec hw1 (mem_filter.mp hp).1
        exact ⟨hs.1, (mem_filter.mp hp).2, hs.2.2.2.2⟩)
    have hrat : B / (B / 200) = 200 := by field_simp
    rw [hrat] at h1
    have hlog200 : Real.log 200 ≤ 6 := by
      have h200 : (200 : ℝ) ≤ Real.exp 6 := by
        have he2 : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h6 : Real.exp 6 = (Real.exp 1 ^ 2) ^ 3 := by rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
        have hsq : (7 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
        have hcb : (7 : ℝ) ^ 3 ≤ (Real.exp 1 ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) hsq 3
        rw [h6]; linarith [show (7 : ℝ) ^ 3 = 343 by norm_num]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h200
    have herr : (4 * CM + 2) / ((B / 200) * Real.log w) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h4cm : 4 * CM + 2 ≤ Real.log w := by unfold cA at hlw_cA; linarith [CM_pos]
      have hB200 : 1 ≤ B / 200 := by linarith
      nlinarith
    linarith
  -- Partition D2 into D2a, D2b, D2c1, D2c2, D2d
  set D2a := D2.filter (fun u => (u_hi u).card = 0)
  set D2b := D2.filter (fun u => (u_hi u).card = 1)
  set D2c1 := D2.filter (fun u => 2 ≤ (u_hi u).card ∧ gapOf w G (u_hi u) ≤ r₀)
  set D2c2 := D2.filter (fun u => 2 ≤ (u_hi u).card ∧ r₀ < gapOf w G (u_hi u) ∧ gapOf w G (u_hi u) ≤ Real.sqrt (2 * α) * B)
  set D2d := D2.filter (fun u => 2 ≤ (u_hi u).card ∧ Real.sqrt (2 * α) * B < gapOf w G (u_hi u))
  have hcov : D2 ⊆ D2a ∪ (D2b ∪ (D2c1 ∪ (D2c2 ∪ D2d))) := by
    intro u hu
    by_cases h0 : (u_hi u).card = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hu, h0⟩)
    · refine mem_union_right _ ?_
      by_cases h1 : (u_hi u).card = 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hu, h1⟩)
      · refine mem_union_right _ ?_
        have h2 : 2 ≤ (u_hi u).card := by omega
        by_cases hr1 : gapOf w G (u_hi u) ≤ r₀
        · exact mem_union_left _ (mem_filter.mpr ⟨hu, h2, hr1⟩)
        · refine mem_union_right _ ?_
          push Not at hr1
          by_cases hr2 : gapOf w G (u_hi u) ≤ Real.sqrt (2 * α) * B
          · exact mem_union_left _ (mem_filter.mpr ⟨hu, h2, hr1, hr2⟩)
          · push Not at hr2; exact mem_union_right _ (mem_filter.mpr ⟨hu, h2, hr2⟩)
  have hpart : ∑ u ∈ D2, (prodR u)⁻¹ ≤
      (∑ u ∈ D2a, (prodR u)⁻¹) + (∑ u ∈ D2b, (prodR u)⁻¹) +
      (∑ u ∈ D2c1, (prodR u)⁻¹) + (∑ u ∈ D2c2, (prodR u)⁻¹) + (∑ u ∈ D2d, (prodR u)⁻¹) := by
    have hnn : ∀ u : Finset ℕ, 0 ≤ (prodR u)⁻¹ := fun _ => by unfold prodR; positivity
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov (fun u _ _ => hnn u)
    have h2 := sum_union_le_of_nonneg (s₁ := D2a) (s₂ := D2b ∪ (D2c1 ∪ (D2c2 ∪ D2d))) hnn
    have h3 := sum_union_le_of_nonneg (s₁ := D2b) (s₂ := D2c1 ∪ (D2c2 ∪ D2d)) hnn
    have h4 := sum_union_le_of_nonneg (s₁ := D2c1) (s₂ := D2c2 ∪ D2d) hnn
    have h5 := sum_union_le_of_nonneg (s₁ := D2c2) (s₂ := D2d) hnn
    linarith only [h1, h2, h3, h4, h5]
  -- Helper inequality on exponentials
  have hexp_α : Real.exp (-1 / (120 * α)) ≤ Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div]
    have hle : 1 / (96 * Real.sqrt (2 * α)) ≤ 1 / (120 * α) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq2 : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
      nlinarith
    linarith
  -- Bound D2a
  have hD2a : ∑ u ∈ D2a, (prodR u)⁻¹ ≤
      cTilt * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
    have hsub : D2a ⊆ (admTree w (w ^ (2 * α * B)) G).filter (fun u => gapOf w G u ≤ k) := by
      intro u hu
      obtain ⟨huD, h0⟩ := mem_filter.mp hu
      obtain ⟨hun, _, _, hlo_sub, _⟩ := hsplit_D2 u huD
      have hemp : u_hi u = ∅ := Finset.card_eq_zero.mp h0
      have hu_eq : u = u_lo u := by conv_lhs => rw [← hun, hemp, empty_union]
      have hu_sub : u ⊆ primeSet w (w ^ (2 * α * B)) := by rwa [hu_eq]
      have huU := (mem_filter.mp (mem_filter.mp huD).1).1
      have huT := (mem_filter.mp huU).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr hu_sub, (mem_filter.mp huT).2⟩, (mem_filter.mp huU).2⟩
    have hle : ∑ u ∈ D2a, (prodR u)⁻¹ ≤
        ∑ u ∈ (admTree w (w ^ (2 * α * B)) G).filter (fun u => gapOf w G u ≤ k), (prodR u)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold prodR; positivity)
    have h4k_G : 4 * k ≤ G := by
      have h1 : 8 * k ≤ Real.sqrt (2 * α) * B := hr₀8k.trans hB_sq
      have h2 : 8 * k ≤ B := by nlinarith only [h1, hsq_lt, hBpos]
      linarith only [h2, hG_lo, hBpos]
    have htilt := tree_tilt_compact_mass_le hw hlw_ge hB_α (by nlinarith only [h2αB_le, hG_lo, hBpos] : (19 : ℝ) / 10 * (2 * α * B) ≤ G)
      h4k_G hlogG hk
    refine (hle.trans htilt).trans ?_
    have hGsq : 1 / G ^ 2 ≤ 1 / B ^ 2 := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hBpos) (by nlinarith)
    have hexp : Real.exp (-G / (16 * (2 * α * B))) ≤ Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
      refine (Real.exp_le_exp.mpr ?_).trans hexp_α
      rw [neg_div, neg_div]
      have : 1 / (120 * α) ≤ G / (16 * (2 * α * B)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hGsq (by have := cTilt_pos; positivity : 0 ≤ cTilt * (k + 1) ^ 3))
      hexp (Real.exp_pos _).le (by have := cTilt_pos; positivity)
    linarith only [h1,
      show cTilt * (k + 1) ^ 3 * (1 / G ^ 2) * Real.exp (-G / (16 * (2 * α * B))) =
        cTilt * (k + 1) ^ 3 / G ^ 2 * Real.exp (-G / (16 * (2 * α * B))) by ring,
      show cTilt * (k + 1) ^ 3 * (1 / B ^ 2) * Real.exp (-1 / (96 * Real.sqrt (2 * α))) =
        cTilt * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) by ring]
  -- Bound D2b
  have hD2b : ∑ u ∈ D2b, (prodR u)⁻¹ ≤
      14 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
    let Bfn : Finset ℕ → Finset (Finset ℕ) := fun v =>
      (primeSet w (w ^ (2 * α * B))).powerset.filter (fun w' =>
        (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k)
    have hsum := sum_prod_split_le D2b u_hi u_lo
      (fun u hu => let h := hsplit_D2 u (mem_filter.mp hu).1; ⟨h.1, h.2.1⟩)
      (P_hi.image (fun q => {q})) Bfn
      (fun u hu => by
        obtain ⟨huD, h1⟩ := mem_filter.mp hu
        obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp h1
        have hq_in : q ∈ u_hi u := hqeq ▸ mem_singleton_self q
        have hqP : q ∈ P_hi := by
          have huP := mem_powerset.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp huD).1).1).1).1
          exact mem_filter.mpr ⟨huP (mem_filter.mp hq_in).1, (mem_filter.mp hq_in).2⟩
        rw [hqeq]; exact mem_image_of_mem _ hqP)
      (fun u hu => by
        obtain ⟨huD, _⟩ := mem_filter.mp hu
        obtain ⟨hun, _, hord, hlo_sub, _⟩ := hsplit_D2 u huD
        have huU := (mem_filter.mp (mem_filter.mp huD).1).1
        exact mem_filter.mpr ⟨mem_powerset.mpr hlo_sub, hord, hun.symm ▸ (mem_filter.mp huU).1, hun.symm ▸ (mem_filter.mp huU).2⟩)
    rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)] at hsum
    have hterm : ∀ q ∈ P_hi, (prodR ({q} : Finset ℕ))⁻¹ * ∑ w' ∈ Bfn {q}, (prodR w')⁻¹ ≤
        (q : ℝ)⁻¹ * (2 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α)))) := by
      intro q hq
      have hprod : (prodR ({q} : Finset ℕ))⁻¹ = (q : ℝ)⁻¹ := by unfold prodR; simp
      rw [hprod]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      set r := gapOf w G ({q} : Finset ℕ)
      have hqe : pExp w q ≤ B := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.2
      have hqe1 : 1 < pExp w q := (mem_primeSet_spec hw1 (mem_filter.mp hq).1).2.2.2.1
      have hr_eq : r = G - pExp w q := by unfold r gapOf; simp
      have hr_lo : (9 : ℝ) / 10 * B ≤ r := by linarith
      have hr_r0 : max 100 (8 * k) ≤ r := by nlinarith
      have hlogr : Real.log r ≤ 2 * Real.log w := (Real.log_le_log (by linarith) (by linarith : r ≤ G)).trans hlogG
      have hodd : ¬ Even ({q} : Finset ℕ).card := by simp
      dsimp [Bfn]
      have hcont := contMass_odd_le (z := z) hw hlw_ge hk hB_α hr_r0 hlogr {q} hodd rfl
      refine hcont.trans ?_
      have hrsq : 1 / r ^ 2 ≤ 2 / B ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hBpos)]
        nlinarith
      have hexp : Real.exp (-r / (48 * (2 * α * B))) ≤ Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
        refine (Real.exp_le_exp.mpr ?_).trans hexp_α
        rw [neg_div, neg_div]
        have : 1 / (120 * α) ≤ r / (48 * (2 * α * B)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      have h1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hrsq (by have := cOddCont_pos; positivity : 0 ≤ cOddCont * (k + 1) ^ 3))
        hexp (Real.exp_pos _).le (by have := cOddCont_pos; positivity)
      linarith only [h1,
        show cOddCont * (k + 1) ^ 3 * (1 / r ^ 2) * Real.exp (-r / (48 * (2 * α * B))) =
          cOddCont * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (48 * (2 * α * B))) by ring,
        show cOddCont * (k + 1) ^ 3 * (2 / B ^ 2) * Real.exp (-1 / (96 * Real.sqrt (2 * α))) =
          2 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) by ring]
    calc ∑ u ∈ D2b, (prodR u)⁻¹
        ≤ ∑ q ∈ P_hi, (q : ℝ)⁻¹ * (2 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α)))) :=
            hsum.trans (Finset.sum_le_sum hterm)
      _ = (∑ q ∈ P_hi, (q : ℝ)⁻¹) * (2 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α)))) := by
            rw [← Finset.sum_mul]
      _ ≤ 7 * (2 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α)))) :=
            mul_le_mul_of_nonneg_right hPhi_inv (by have := cOddCont_pos; positivity)
      _ = 14 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by ring
  -- Bound D2c1
  have hD2c1 : ∑ u ∈ D2c1, (prodR u)⁻¹ ≤ 400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B ^ 3 := by
    let A1 := (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
      (∀ q ∈ v, B / 200 < pExp w q) ∧ 2 - Δ < gapOf w G v ∧ gapOf w G v ≤ r₀)
    have hsum := sum_prod_split_le D2c1 u_hi u_lo
      (fun u hu => let h := hsplit_D2 u (mem_filter.mp hu).1; ⟨h.1, h.2.1⟩)
      A1 (fun _ => (primeSet w (w ^ r₀)).powerset)
      (fun u hu => by
        obtain ⟨huD, h2c, hgr⟩ := mem_filter.mp hu
        have huM := (mem_filter.mp huD).1
        have hcard_le : (u_hi u).card ≤ 2 * M := (Finset.card_filter_le _ _).trans (mem_filter.mp huM).2
        have hhi_adm := (hsplit_D2 u huD).2.2.2.2
        have hgap2 := admTree_gap_ge_two hw1 hB20 hG_lo hhi_adm
        exact mem_filter.mpr ⟨hhi_adm, h2c, hcard_le, fun q hq => (mem_filter.mp hq).2, by linarith, hgr⟩)
      (fun u hu => by
        obtain ⟨huD, _, hgr⟩ := mem_filter.mp hu
        obtain ⟨hun, hdj, _, _, _⟩ := hsplit_D2 u huD
        have huT := (mem_filter.mp (mem_filter.mp (mem_filter.mp huD).1).1).1
        have huP := mem_powerset.mp (mem_filter.mp huT).1
        have hgap_u := admTree_gap_ge_two hw1 hB20 hG_lo huT
        refine mem_powerset.mpr (fun b hb => ?_)
        have hbP := huP (mem_filter.mp hb).1
        have hbs := mem_primeSet_spec hw1 hbP
        have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
        have hsum_lo : ∑ q ∈ u_lo u, pExp w q ≤ r₀ := by
          have hgu : gapOf w G u = gapOf w G (u_hi u) - ∑ q ∈ u_lo u, pExp w q := by
            unfold gapOf; conv_lhs => rw [← hun, Finset.sum_union hdj]
            ring
          linarith
        have hbe : pExp w b ≤ r₀ := by
          have hle := Finset.single_le_sum (fun q hq => (by linarith [(mem_primeSet_spec hw1 (huP (mem_filter.mp hq).1)).2.2.2.1] : 0 ≤ pExp w q)) hb
          linarith
        have hpow : (b : ℝ) ≤ w ^ r₀ := by
          have h1 : Real.log (b : ℝ) ≤ r₀ * Real.log w := (div_le_iff₀ hlw).mp hbe
          have h2 := Real.exp_le_exp.mpr h1
          rwa [Real.exp_log hbp, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
        unfold primeSet; rw [mem_filter, mem_Icc]
        exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hbs.1⟩)
    have heul : ∑ w' ∈ (primeSet w (w ^ r₀)).powerset, (prodR w')⁻¹ ≤ 3 * r₀ :=
      euler_powerset_le hw hlw_cA (by linarith) _ Subset.rfl
    have hA1_cov : A1 ⊆ P_hi.biUnion (fun p => A1.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p)) := by
      intro v hv
      obtain ⟨hvT, h2c, _, hgt, _, _⟩ := mem_filter.mp hv
      have hne : v.Nonempty := Finset.card_pos.mp (by omega)
      set p := v.min' hne
      have hpv : p ∈ v := Finset.min'_mem v hne
      have hpP : p ∈ P_hi := mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp hvT).1 hpv, hgt p hpv⟩
      exact mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr ⟨hv, hne, rfl⟩⟩
    have hA1_sum : ∑ v ∈ A1, (prodR v)⁻¹ ≤ (cSlab / 2) / B ^ 2 * ((r₀ + 1) ^ 3 / 3) * (800 / B) := by
      have h1 : ∑ v ∈ A1, (prodR v)⁻¹ ≤
          ∑ p ∈ P_hi, ∑ v ∈ A1.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p), (prodR v)⁻¹ :=
        (Finset.sum_le_sum_of_subset_of_nonneg hA1_cov (fun _ _ _ => by unfold prodR; positivity)).trans
          (sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity))
      have hper : ∀ p ∈ P_hi, ∑ v ∈ A1.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p), (prodR v)⁻¹ ≤
          (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) * ((r₀ + 1) ^ 3 / 3) := by
        intro p hp
        set Sp := A1.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p)
        have heq1 : ∑ v ∈ Sp, (prodR v)⁻¹ = ∑ v ∈ Sp, (prodR v)⁻¹ * (1 : ℝ) := by simp
        rw [heq1]
        have hsubSp : Sp ⊆ (admTree w z G).filter (fun v =>
            2 ≤ v.card ∧ v.card ≤ 2 * M ∧ (∃ hne : v.Nonempty, v.min' hne = p) ∧
            2 - Δ < gapOf w G v ∧ gapOf w G v ≤ r₀) := by
          intro v hv; obtain ⟨hvA, hmin⟩ := mem_filter.mp hv; obtain ⟨hvT, h2c, hMc, _, hga, hgb⟩ := mem_filter.mp hvA
          exact mem_filter.mpr ⟨hvT, h2c, hMc, hmin, hga, hgb⟩
        have hwslab := prefix_weighted_slab_le hw hz0 hlw_base hB20 hlogB hG_lo hG_hi
          (le_refl (2 - Δ)) (by linarith : 2 - Δ ≤ r₀) p (mem_filter.mp hp).1 Sp hsubSp
          (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
          (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)
        refine hwslab.trans (mul_le_mul_of_nonneg_left ?_ (by
          have := cSlab_pos; have hps := mem_primeSet_spec hw1 (mem_filter.mp hp).1
          have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
          have : 0 < pExp w p := by linarith [hps.2.2.2.1]
          positivity))
        simp only [mul_one]
        rw [sum_cubicQ_range]
        set N1 := ⌈(r₀ - (2 - Δ)) / Δ⌉₊
        have hN1 : (2 - Δ) + (N1 : ℝ) * Δ ≤ r₀ + 1 := by
          have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ r₀ - (2 - Δ)) hΔpos.le)
          have hmul := mul_le_mul_of_nonneg_right hceil.le hΔpos.le
          have hcancel : (r₀ - (2 - Δ)) / Δ * Δ = r₀ - (2 - Δ) := div_mul_cancel₀ _ hΔpos.ne'
          linarith [show ((r₀ - (2 - Δ)) / Δ + 1) * Δ = (r₀ - (2 - Δ)) / Δ * Δ + Δ by ring]
        have hpos1 : 0 ≤ (2 - Δ) + (N1 : ℝ) * Δ := by linarith [mul_nonneg (Nat.cast_nonneg N1) hΔpos.le]
        have hpow3 : ((2 - Δ) + (N1 : ℝ) * Δ) ^ 3 ≤ (r₀ + 1) ^ 3 := pow_le_pow_left₀ hpos1 hN1 3
        have hlow3 : 0 ≤ (2 - Δ) ^ 3 := pow_nonneg (by linarith) 3
        linarith
      calc ∑ v ∈ A1, (prodR v)⁻¹
          ≤ ∑ p ∈ P_hi, (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) * ((r₀ + 1) ^ 3 / 3) :=
              h1.trans (Finset.sum_le_sum hper)
        _ = (cSlab / 2) / B ^ 2 * ((r₀ + 1) ^ 3 / 3) * ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (cSlab / 2) / B ^ 2 * ((r₀ + 1) ^ 3 / 3) * (800 / B) :=
              mul_le_mul_of_nonneg_left hPhi_tail (by have := cSlab_pos; positivity)
    calc ∑ u ∈ D2c1, (prodR u)⁻¹
        ≤ ∑ v ∈ A1, (prodR v)⁻¹ * ∑ w' ∈ (primeSet w (w ^ r₀)).powerset, (prodR w')⁻¹ := hsum
      _ ≤ (∑ v ∈ A1, (prodR v)⁻¹) * (3 * r₀) := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left heul (by unfold prodR; positivity))
      _ ≤ ((cSlab / 2) / B ^ 2 * ((r₀ + 1) ^ 3 / 3) * (800 / B)) * (3 * r₀) :=
            mul_le_mul_of_nonneg_right hA1_sum (by linarith)
      _ = 400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B ^ 3 := by ring
  -- Bound D2c2
  have hD2c2 : ∑ u ∈ D2c2, (prodR u)⁻¹ ≤
      800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) / B ^ 2 := by
    let A2 := (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
      (∀ q ∈ v, B / 200 < pExp w q) ∧ r₀ < gapOf w G v ∧ gapOf w G v ≤ Real.sqrt (2 * α) * B)
    let Bfn : Finset ℕ → Finset (Finset ℕ) := fun v =>
      (primeSet w (w ^ (2 * α * B))).powerset.filter (fun w' =>
        (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k)
    have hsum := sum_prod_split_le D2c2 u_hi u_lo
      (fun u hu => let h := hsplit_D2 u (mem_filter.mp hu).1; ⟨h.1, h.2.1⟩)
      A2 Bfn
      (fun u hu => by
        obtain ⟨huD, h2c, hga, hgb⟩ := mem_filter.mp hu
        have hcard_le : (u_hi u).card ≤ 2 * M := (Finset.card_filter_le _ _).trans (mem_filter.mp (mem_filter.mp huD).1).2
        exact mem_filter.mpr ⟨(hsplit_D2 u huD).2.2.2.2, h2c, hcard_le, fun q hq => (mem_filter.mp hq).2, hga, hgb⟩)
      (fun u hu => by
        obtain ⟨huD, _, _, _⟩ := mem_filter.mp hu
        obtain ⟨hun, _, hord, hlo_sub, _⟩ := hsplit_D2 u huD
        have huU := (mem_filter.mp (mem_filter.mp huD).1).1
        exact mem_filter.mpr ⟨mem_powerset.mpr hlo_sub, hord, hun.symm ▸ (mem_filter.mp huU).1, hun.symm ▸ (mem_filter.mp huU).2⟩)
    have hA2_cov : A2 ⊆ P_hi.biUnion (fun p => A2.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p)) := by
      intro v hv
      obtain ⟨hvT, h2c, _, hgt, _, _⟩ := mem_filter.mp hv
      have hne : v.Nonempty := Finset.card_pos.mp (by omega)
      set p := v.min' hne
      have hpv : p ∈ v := Finset.min'_mem v hne
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp hvT).1 hpv, hgt p hpv⟩,
        mem_filter.mpr ⟨hv, hne, rfl⟩⟩
    have hA2_odd : ∀ v ∈ A2, ¬ Even v.card := by
      intro v hv hev
      obtain ⟨hvT, h2c, _, hgt, _, hgb⟩ := mem_filter.mp hv
      have hne : v.Nonempty := Finset.card_pos.mp (by omega)
      set p := v.min' hne
      have hpv : p ∈ v := Finset.min'_mem v hne
      have hfilt : v.filter (p ≤ ·) = v := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp]; exact fun hx => Finset.min'_le v x hx
      have hadm := (mem_filter.mp hvT).2 p hpv
      dsimp only at hadm; rw [hfilt] at hadm
      have h2p := (le_max_left (2 * pExp w p) (pExp w p + 2)).trans (hadm hev)
      have hpB : B / 200 < pExp w p := hgt p hpv
      nlinarith
    have hper : ∀ p ∈ P_hi, ∑ v ∈ A2.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p),
        (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹ ≤
        (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
          (cOddCont * (k + 1) ^ 3 * (2 * Real.sqrt (2 * α) * B)) := by
      intro p hp
      set Sp := A2.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p)
      have hsubSp : Sp ⊆ (admTree w z G).filter (fun v =>
          2 ≤ v.card ∧ v.card ≤ 2 * M ∧ (∃ hne : v.Nonempty, v.min' hne = p) ∧
          r₀ < gapOf w G v ∧ gapOf w G v ≤ Real.sqrt (2 * α) * B) := by
        intro v hv; obtain ⟨hvA, hmin⟩ := mem_filter.mp hv; obtain ⟨hvT, h2c, hMc, _, hga, hgb⟩ := mem_filter.mp hvA
        exact mem_filter.mpr ⟨hvT, h2c, hMc, hmin, hga, hgb⟩
      let F : ℝ → ℝ := fun r => cOddCont * (k + 1) ^ 3 / r ^ 2
      have hwslab := prefix_weighted_slab_le hw hz0 hlw_base hB20 hlogB hG_lo hG_hi
        (by linarith : 2 - Δ ≤ r₀) hB_sq p (mem_filter.mp hp).1 Sp hsubSp
        (fun v => ∑ w' ∈ Bfn v, (prodR w')⁻¹) F
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
        (fun v hv => by
          have hvA := (mem_filter.mp hv).1
          obtain ⟨hvT, _, _, _, hga, _⟩ := mem_filter.mp hvA
          have hgr_le_G : gapOf w G v ≤ G := by
            unfold gapOf; have : 0 ≤ ∑ q ∈ v, pExp w q := Finset.sum_nonneg (fun q hq => by
              linarith [(mem_primeSet_spec hw1 (mem_powerset.mp (mem_filter.mp hvT).1 hq)).2.2.2.1])
            linarith
          have hlogr : Real.log (gapOf w G v) ≤ 2 * Real.log w :=
            (Real.log_le_log (by linarith) hgr_le_G).trans hlogG
          dsimp [Bfn]
          have hc := contMass_odd_le (z := z) hw hlw_ge hk hB_α hga.le hlogr v (hA2_odd v hvA) rfl
          refine hc.trans ?_
          have hexp1 : Real.exp (-gapOf w G v / (48 * (2 * α * B))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith only [hga, hr₀100]) (by positivity))
          have hnn : 0 ≤ F (gapOf w G v) := by dsimp [F]; have := cOddCont_pos; positivity
          have hmul1 := mul_le_mul_of_nonneg_left hexp1 hnn
          dsimp [F] at hmul1 ⊢; linarith only [hmul1])
        (fun r _ => by dsimp [F]; have := cOddCont_pos; positivity)
        (fun r₁ r₂ hr₁ hr12 => by
          dsimp [F]; exact div_le_div_of_nonneg_left (by have := cOddCont_pos; positivity)
            (sq_pos_of_pos (by linarith only [hr₁, hr₀100])) (by nlinarith only [hr₁, hr12, hr₀100]))
      refine hwslab.trans (mul_le_mul_of_nonneg_left ?_ (by
        have := cSlab_pos; have hps := mem_primeSet_spec hw1 (mem_filter.mp hp).1
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
        have : 0 < pExp w p := by linarith [hps.2.2.2.1]
        positivity))
      set N2 := ⌈(Real.sqrt (2 * α) * B - r₀) / Δ⌉₊
      have hterm_i : ∀ i ∈ Finset.range N2,
          cubicQ (r₀ + (i : ℝ) * Δ) Δ * F (r₀ + (i : ℝ) * Δ) ≤ cOddCont * (k + 1) ^ 3 * (2 * Δ) := by
        intro i _
        set ai := r₀ + (i : ℝ) * Δ
        have hai100 : 100 ≤ ai := by dsimp [ai]; linarith [mul_nonneg (Nat.cast_nonneg i) hΔpos.le]
        have hq := cubicQ_div_sq_le hai100 hΔpos hΔ4
        have heq : cubicQ ai Δ * F ai = cOddCont * (k + 1) ^ 3 * (cubicQ ai Δ / ai ^ 2) := by dsimp [F]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hq (by have := cOddCont_pos; positivity)
      have hsum_i := Finset.sum_le_sum hterm_i
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_i
      refine hsum_i.trans ?_
      have hN2 : (N2 : ℝ) * (2 * Δ) ≤ 2 * Real.sqrt (2 * α) * B := by
        have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ Real.sqrt (2 * α) * B - r₀) hΔpos.le)
        have hmul := mul_le_mul_of_nonneg_right hceil.le (by positivity : 0 ≤ 2 * Δ)
        have hcancel : (Real.sqrt (2 * α) * B - r₀) / Δ * (2 * Δ) = 2 * (Real.sqrt (2 * α) * B - r₀) := by
          field_simp
        linarith [show ((Real.sqrt (2 * α) * B - r₀) / Δ + 1) * (2 * Δ) =
          (Real.sqrt (2 * α) * B - r₀) / Δ * (2 * Δ) + 2 * Δ by ring]
      have h1 := mul_le_mul_of_nonneg_left hN2 (by have := cOddCont_pos; positivity : 0 ≤ cOddCont * (k + 1) ^ 3)
      linarith only [h1,
        show (N2 : ℝ) * (cOddCont * (k + 1) ^ 3 * (2 * Δ)) = cOddCont * (k + 1) ^ 3 * ((N2 : ℝ) * (2 * Δ)) by ring]
    have hA2_all : ∑ v ∈ A2, (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹ ≤
        800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) / B ^ 2 := by
      have hnn_v : ∀ v : Finset ℕ, 0 ≤ (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹ := fun _ =>
        mul_nonneg (by unfold prodR; positivity) (Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hA2_cov (fun v _ _ => hnn_v v)).trans
        (sum_biUnion_le_of_nonneg hnn_v)
      calc ∑ v ∈ A2, (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹
          ≤ ∑ p ∈ P_hi, (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
              (cOddCont * (k + 1) ^ 3 * (2 * Real.sqrt (2 * α) * B)) := h1.trans (Finset.sum_le_sum hper)
        _ = (cSlab / 2) / B ^ 2 * (cOddCont * (k + 1) ^ 3 * (2 * Real.sqrt (2 * α) * B)) *
              ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (cSlab / 2) / B ^ 2 * (cOddCont * (k + 1) ^ 3 * (2 * Real.sqrt (2 * α) * B)) * (800 / B) :=
              mul_le_mul_of_nonneg_left hPhi_tail (by have := cSlab_pos; have := cOddCont_pos; positivity)
        _ = 800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) / B ^ 2 := by field_simp
    exact hsum.trans hA2_all
  -- Bound D2d
  have hD2d : ∑ u ∈ D2d, (prodR u)⁻¹ ≤
      1600 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 := by
    set a₀ := Real.sqrt (2 * α) * B
    have ha₀_r0 : r₀ ≤ a₀ := hB_sq
    have ha₀_le_2B : a₀ ≤ 2 * B := by nlinarith
    let A3 := (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
      (∀ q ∈ v, B / 200 < pExp w q) ∧ a₀ < gapOf w G v ∧ gapOf w G v ≤ 2 * B)
    let Bfn : Finset ℕ → Finset (Finset ℕ) := fun v =>
      (primeSet w (w ^ (2 * α * B))).powerset.filter (fun w' =>
        (∀ a ∈ v, ∀ b ∈ w', b < a) ∧ v ∪ w' ∈ admTree w z G ∧ gapOf w G (v ∪ w') ≤ k)
    have hsum := sum_prod_split_le D2d u_hi u_lo
      (fun u hu => let h := hsplit_D2 u (mem_filter.mp hu).1; ⟨h.1, h.2.1⟩)
      A3 Bfn
      (fun u hu => by
        obtain ⟨huD, h2c, hga⟩ := mem_filter.mp hu
        have hhi_adm := (hsplit_D2 u huD).2.2.2.2
        have hcard_le : (u_hi u).card ≤ 2 * M := (Finset.card_filter_le _ _).trans (mem_filter.mp (mem_filter.mp huD).1).2
        have hgb : gapOf w G (u_hi u) ≤ 2 * B := by
          unfold gapOf; have : 0 ≤ ∑ q ∈ u_hi u, pExp w q := Finset.sum_nonneg (fun q hq => by
            linarith [(mem_primeSet_spec hw1 (mem_powerset.mp (mem_filter.mp hhi_adm).1 hq)).2.2.2.1])
          linarith
        exact mem_filter.mpr ⟨hhi_adm, h2c, hcard_le, fun q hq => (mem_filter.mp hq).2, hga, hgb⟩)
      (fun u hu => by
        obtain ⟨huD, _, _⟩ := mem_filter.mp hu
        obtain ⟨hun, _, hord, hlo_sub, _⟩ := hsplit_D2 u huD
        have huU := (mem_filter.mp (mem_filter.mp huD).1).1
        exact mem_filter.mpr ⟨mem_powerset.mpr hlo_sub, hord, hun.symm ▸ (mem_filter.mp huU).1, hun.symm ▸ (mem_filter.mp huU).2⟩)
    have hA3_cov : A3 ⊆ P_hi.biUnion (fun p => A3.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p)) := by
      intro v hv
      obtain ⟨hvT, h2c, _, hgt, _, _⟩ := mem_filter.mp hv
      have hne : v.Nonempty := Finset.card_pos.mp (by omega)
      set p := v.min' hne
      have hpv : p ∈ v := Finset.min'_mem v hne
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_powerset.mp (mem_filter.mp hvT).1 hpv, hgt p hpv⟩,
        mem_filter.mpr ⟨hv, hne, rfl⟩⟩
    have hexp_d : Real.exp (-a₀ / (48 * (2 * α * B))) ≤ Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
      apply Real.exp_le_exp.mpr
      have heq : -a₀ / (48 * (2 * α * B)) = -1 / (48 * Real.sqrt (2 * α)) := by
        have hsq2 : Real.sqrt (2 * α) * Real.sqrt (2 * α) = 2 * α := Real.mul_self_sqrt (by linarith)
        dsimp [a₀]
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have : -(Real.sqrt (2 * α) * B) * (48 * Real.sqrt (2 * α)) = -(48 * (Real.sqrt (2 * α) * Real.sqrt (2 * α)) * B) := by ring
        rw [this, hsq2]; ring
      rw [heq, neg_div, neg_div]
      have : 1 / (96 * Real.sqrt (2 * α)) ≤ 1 / (48 * Real.sqrt (2 * α)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      linarith
    have hper : ∀ p ∈ P_hi, ∑ v ∈ A3.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p),
        (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹ ≤
        (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
          (cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (4 * B)) := by
      intro p hp
      set Sp := A3.filter (fun v => ∃ hne : v.Nonempty, v.min' hne = p)
      have hsubSp : Sp ⊆ (admTree w z G).filter (fun v =>
          2 ≤ v.card ∧ v.card ≤ 2 * M ∧ (∃ hne : v.Nonempty, v.min' hne = p) ∧
          a₀ < gapOf w G v ∧ gapOf w G v ≤ 2 * B) := by
        intro v hv; obtain ⟨hvA, hmin⟩ := mem_filter.mp hv; obtain ⟨hvT, h2c, hMc, _, hga, hgb⟩ := mem_filter.mp hvA
        exact mem_filter.mpr ⟨hvT, h2c, hMc, hmin, hga, hgb⟩
      let F : ℝ → ℝ := fun r => cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / r ^ 2
      have hwslab := prefix_weighted_slab_le hw hz0 hlw_base hB20 hlogB hG_lo hG_hi
        (by linarith : 2 - Δ ≤ a₀) ha₀_le_2B p (mem_filter.mp hp).1 Sp hsubSp
        (fun v => ∑ w' ∈ Bfn v, (prodR w')⁻¹) F
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
        (fun v hv => by
          have hvA := (mem_filter.mp hv).1
          obtain ⟨_, _, _, _, hga, hgb⟩ := mem_filter.mp hvA
          have h19 : (19 : ℝ) / 10 * (2 * α * B) ≤ gapOf w G v := by
            have hsq2 : Real.sqrt (2 * α) ^ 2 = 2 * α := Real.sq_sqrt (by linarith)
            nlinarith
          have hlogr : Real.log (gapOf w G v) ≤ 2 * Real.log w :=
            (Real.log_le_log (by linarith) hgb).trans hlog2B
          dsimp [Bfn]
          have hc := contMass_any_le (z := z) hw hlw_ge hk hB_α h19 (by linarith only [hga, ha₀_r0]) hlogr v rfl
          refine hc.trans ?_
          have hexp_v : Real.exp (-gapOf w G v / (48 * (2 * α * B))) ≤ Real.exp (-1 / (96 * Real.sqrt (2 * α))) := by
            refine (Real.exp_le_exp.mpr ?_).trans hexp_d
            exact div_le_div_of_nonneg_right (by linarith only [hga]) (by positivity)
          have h1 := mul_le_mul_of_nonneg_left hexp_v
            (by have := cOddCont_pos; positivity : 0 ≤ cOddCont * (k + 1) ^ 3 / (gapOf w G v) ^ 2)
          dsimp [F]; linarith only [h1,
            show cOddCont * (k + 1) ^ 3 / gapOf w G v ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) =
              cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / gapOf w G v ^ 2 by ring])
        (fun r _ => by dsimp [F]; have := cOddCont_pos; positivity)
        (fun r₁ r₂ hr₁ hr12 => by
          dsimp [F]; exact div_le_div_of_nonneg_left (by have := cOddCont_pos; positivity)
            (sq_pos_of_pos (by linarith only [hr₁, ha₀_r0, hr₀100])) (by nlinarith only [hr₁, hr12, ha₀_r0, hr₀100]))
      refine hwslab.trans (mul_le_mul_of_nonneg_left ?_ (by
        have := cSlab_pos; have hps := mem_primeSet_spec hw1 (mem_filter.mp hp).1
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
        have : 0 < pExp w p := by linarith [hps.2.2.2.1]
        positivity))
      set N3 := ⌈(2 * B - a₀) / Δ⌉₊
      have hterm_i : ∀ i ∈ Finset.range N3,
          cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ) ≤
            cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (2 * Δ) := by
        intro i _
        set ai := a₀ + (i : ℝ) * Δ
        have hai100 : 100 ≤ ai := by dsimp [ai]; linarith [mul_nonneg (Nat.cast_nonneg i) hΔpos.le]
        have hq := cubicQ_div_sq_le hai100 hΔpos hΔ4
        have heq : cubicQ ai Δ * F ai =
            cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (cubicQ ai Δ / ai ^ 2) := by
          dsimp [F]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_left hq (by have := cOddCont_pos; positivity)
      have hsum_i := Finset.sum_le_sum hterm_i
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_i
      refine hsum_i.trans ?_
      have hN3 : (N3 : ℝ) * (2 * Δ) ≤ 4 * B := by
        have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith only [ha₀_le_2B] : 0 ≤ 2 * B - a₀) hΔpos.le)
        have hmul := mul_le_mul_of_nonneg_right hceil.le (by linarith only [hΔpos] : 0 ≤ 2 * Δ)
        have hcancel : (2 * B - a₀) / Δ * (2 * Δ) = 2 * (2 * B - a₀) := by
          rw [mul_comm 2 Δ, ← mul_assoc, div_mul_cancel₀ _ hΔpos.ne', mul_comm]
        linarith only [hmul, hcancel, hΔ4, ha₀_r0, hr₀100,
          show ((2 * B - a₀) / Δ + 1) * (2 * Δ) = (2 * B - a₀) / Δ * (2 * Δ) + 2 * Δ by ring]
      have h1 := mul_le_mul_of_nonneg_left hN3
        (by have := cOddCont_pos; positivity : 0 ≤ cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))))
      linarith only [h1,
        show (N3 : ℝ) * (cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (2 * Δ)) =
          cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * ((N3 : ℝ) * (2 * Δ)) by ring]
    have hA3_all : ∑ v ∈ A3, (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹ ≤
        1600 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 := by
      have hnn_v : ∀ v : Finset ℕ, 0 ≤ (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹ := fun _ =>
        mul_nonneg (by unfold prodR; positivity) (Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
      have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hA3_cov (fun v _ _ => hnn_v v)).trans
        (sum_biUnion_le_of_nonneg hnn_v)
      calc ∑ v ∈ A3, (prodR v)⁻¹ * ∑ w' ∈ Bfn v, (prodR w')⁻¹
          ≤ ∑ p ∈ P_hi, (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) *
              (cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (4 * B)) :=
              h1.trans (Finset.sum_le_sum hper)
        _ = (cSlab / 2) / B ^ 2 * (cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (4 * B)) *
              ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (cSlab / 2) / B ^ 2 * (cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) * (4 * B)) * (800 / B) :=
              mul_le_mul_of_nonneg_left hPhi_tail (by have := cSlab_pos; have := cOddCont_pos; positivity)
        _ = 1600 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 := by field_simp; ring
    exact hsum.trans hA3_all
  -- Combine all 5 bounds!
  have h15 : cTilt * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) +
      14 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) ≤
      20 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 := by
    have hnn : 0 ≤ (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 := by positivity
    have hc15 : cTilt + 14 * cOddCont ≤ 20 * cSlab * cOddCont := by
      have := cOddCont_pos; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hc15 hnn
    linarith only [hmul,
      show (cTilt + 14 * cOddCont) * ((k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2) =
        cTilt * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) +
        14 * cOddCont * (k + 1) ^ 3 / B ^ 2 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) by ring,
      show 20 * cSlab * cOddCont * ((k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2) =
        20 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 by ring]
  have hrearr : (800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) +
        1620 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) +
        400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B) / B ^ 2 =
      800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) / B ^ 2 +
      (20 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2 +
       1600 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) / B ^ 2) +
      400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B ^ 3 := by field_simp; ring
  linarith only [hpart, hD2a, hD2b, hD2c1, hD2c2, hD2d, h15, hrearr]

-- Defect 3: Near-threshold even prefix
noncomputable def cD3 (k : ℝ) : ℝ :=
  max (3 * max 20 (2 * k) * (2 * max 20 (2 * k) + 3) ^ 2) (3 * cTilt * (k + 1) ^ 3)

lemma cD3_pos {k : ℝ} (hk : 3 ≤ k) : 0 < cD3 k := by
  unfold cD3
  have : 0 < 3 * cTilt * (k + 1) ^ 3 := by have := cTilt_pos; positivity
  exact lt_of_lt_of_le this (le_max_right _ _)

set_option maxHeartbeats 900000 in
lemma defect3_le {w z G k η : ℝ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w)
    (hk : 3 ≤ k) (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hB : 20 ≤ Real.log z / Real.log w)
    (hlog2B : Real.log (2 * (Real.log z / Real.log w)) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w)) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    let U_mid := ((admTree w z G).filter (fun u => gapOf w G u ≤ k)).filter (fun u => u.card ≤ 2 * M)
    ∑ u ∈ U_mid.filter (fun u => ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
        gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η), (prodR u)⁻¹ ≤
      cSlab * cD3 k * (η + 2 / Real.log w) / B ^ 2 := by
  intro B M U_mid
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge
  have hlw_base : max 4 (cA + 1) ≤ Real.log w := max_le hlw4 hlw_cA
  set Δ := 1 / Real.log w
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ4 : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hBpos : 0 < B := by linarith
  have hlogB : Real.log B ≤ 2 * Real.log w := (Real.log_le_log hBpos (by linarith : B ≤ 2 * B)).trans hlog2B
  have hlogG : Real.log G ≤ 2 * Real.log w := (Real.log_le_log (by linarith) hG_hi).trans hlog2B
  set D3 := U_mid.filter (fun u => ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
    gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η)
  let D3p : ℕ → Finset (Finset ℕ) := fun p => U_mid.filter (fun u => p ∈ u ∧
    Even (u.filter (p ≤ ·)).card ∧ gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η)
  have hcov : D3 ⊆ (primeSet w z).biUnion D3p := by
    intro u hu
    obtain ⟨huM, p, hpu, hev, hle⟩ := mem_filter.mp hu
    have hpP := mem_powerset.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp huM).1).1).1 hpu
    exact mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr ⟨huM, hpu, hev, hle⟩⟩
  have hper : ∀ p ∈ primeSet w z, ∑ u ∈ D3p p, (prodR u)⁻¹ ≤
      (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) * (cD3 k * (η + 2 * Δ)) := by
    intro p hp
    set y := pExp w p
    have hps := mem_primeSet_spec hw1 hp
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
    have hy1 : 1 < y := hps.2.2.2.1
    set H := max (2 * y) (y + 2)
    have hH3 : 3 < H := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    let Ap := (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
      (∃ hne : v.Nonempty, v.min' hne = p) ∧ Even v.card ∧ H - Δ < gapOf w G v ∧ gapOf w G v ≤ H + η)
    let Bfn : Finset ℕ → Finset (Finset ℕ) := fun v =>
      (admTree w (w ^ y) (gapOf w G v)).filter (fun w' => gapOf w (gapOf w G v) w' ≤ k)
    have hsplit3 : ∀ u ∈ D3p p, u.filter (p ≤ ·) ∪ u.filter (· < p) = u ∧
        Disjoint (u.filter (p ≤ ·)) (u.filter (· < p)) := by
      intro u _
      constructor
      · ext x; simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases hpx : p ≤ x
          · exact Or.inl ⟨h, hpx⟩
          · exact Or.inr ⟨h, by omega⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hsum := sum_prod_split_le (D3p p) (fun u => u.filter (p ≤ ·)) (fun u => u.filter (· < p))
      hsplit3
      Ap Bfn
      (fun u hu => by
        obtain ⟨huM, hpu, hev, hle⟩ := mem_filter.mp hu
        have huT := (mem_filter.mp (mem_filter.mp huM).1).1
        set v := u.filter (p ≤ ·)
        have hv_adm : v ∈ admTree w z G := admTree_upper_segment huT (Finset.filter_subset _ _)
          (fun a ha b hbu hab => mem_filter.mpr ⟨hbu, (mem_filter.mp ha).2.trans hab⟩)
        have hpv : p ∈ v := mem_filter.mpr ⟨hpu, le_refl p⟩
        have hne : v.Nonempty := ⟨p, hpv⟩
        have hmin : v.min' hne = p := le_antisymm (Finset.min'_le v p hpv)
          (Finset.le_min' v hne p (fun x hx => (mem_filter.mp hx).2))
        have h2c : 2 ≤ v.card := by
          have hpos : 0 < v.card := Finset.card_pos.mpr hne
          by_contra hlt; have h1 : v.card = 1 := by omega
          rw [h1] at hev; exact Nat.not_even_one hev
        have hMc : v.card ≤ 2 * M := (Finset.card_filter_le _ _).trans (mem_filter.mp huM).2
        have hH_le : H ≤ gapOf w G v := by
          have hadm := (mem_filter.mp huT).2 p hpu; dsimp only at hadm; exact hadm hev
        exact mem_filter.mpr ⟨hv_adm, h2c, hMc, ⟨hne, hmin⟩, hev, by linarith, hle⟩)
      (fun u hu => by
        obtain ⟨huM, hpu, hev, _⟩ := mem_filter.mp hu
        have huU := (mem_filter.mp huM).1
        have huT := (mem_filter.mp huU).1
        have huP := mem_powerset.mp (mem_filter.mp huT).1
        set v := u.filter (p ≤ ·)
        set w' := u.filter (· < p)
        have hun : v ∪ w' = u := by
          ext x; simp only [v, w', mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hpx : p ≤ x
            · exact Or.inl ⟨h, hpx⟩
            · exact Or.inr ⟨h, by omega⟩
        have hord : ∀ a ∈ v, ∀ b ∈ w', b < a := fun a ha b hb =>
          lt_of_lt_of_le (mem_filter.mp hb).2 (mem_filter.mp ha).2
        have hw'_sub : w' ⊆ primeSet w (w ^ y) := by
          intro b hb
          have hbP := huP (mem_filter.mp hb).1
          have hbs := mem_primeSet_spec hw1 hbP
          have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
          have hbe : pExp w b ≤ y :=
            div_le_div_of_nonneg_right (Real.log_le_log hbp (by exact_mod_cast (mem_filter.mp hb).2.le)) hlw.le
          have hpow : (b : ℝ) ≤ w ^ y := by
            have h1 : Real.log (b : ℝ) ≤ y * Real.log w := (div_le_iff₀ hlw).mp hbe
            have h2 := Real.exp_le_exp.mpr h1
            rwa [Real.exp_log hbp, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
          unfold primeSet; rw [mem_filter, mem_Icc]
          exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hbs.1⟩
        have hadm' := admTree_split_even hord hev (hun.symm ▸ huT) hw'_sub
        have hdj : Disjoint v w' := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; exact lt_irrefl x (hord x hx1 x hx2)
        have hgap : gapOf w G u = gapOf w (gapOf w G v) w' := by
          unfold gapOf; rw [← hun, Finset.sum_union hdj]; ring
        exact mem_filter.mpr ⟨hadm', hgap ▸ (mem_filter.mp huU).2⟩)
    -- Bound the sum over v ∈ Ap via prefix_weighted_slab_le!
    have hsubAp : Ap ⊆ (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
        (∃ hne : v.Nonempty, v.min' hne = p) ∧ H - Δ < gapOf w G v ∧ gapOf w G v ≤ H + η) := by
      intro v hv; obtain ⟨hvT, h2c, hMc, hmin, _, hga, hgb⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hvT, h2c, hMc, hmin, hga, hgb⟩
    set Nη := ⌈((H + η) - (H - Δ)) / Δ⌉₊
    have hNη : (Nη : ℝ) * Δ ≤ η + 2 * Δ := by
      have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ (H + η) - (H - Δ)) hΔpos.le)
      have hmul := mul_le_mul_of_nonneg_right hceil.le hΔpos.le
      have hcancel : ((H + η) - (H - Δ)) / Δ * Δ = η + Δ := by
        rw [div_mul_cancel₀ _ hΔpos.ne']; ring
      linarith [show (((H + η) - (H - Δ)) / Δ + 1) * Δ = ((H + η) - (H - Δ)) / Δ * Δ + Δ by ring]
    have hsumQ : ∑ i ∈ Finset.range Nη, cubicQ ((H - Δ) + (i : ℝ) * Δ) Δ ≤ (η + 2 * Δ) * (H + 1) ^ 2 := by
      rw [sum_cubicQ_range]
      have hq : (((H - Δ) + (Nη : ℝ) * Δ) ^ 3 - (H - Δ) ^ 3) / 3 = cubicQ (H - Δ) ((Nη : ℝ) * Δ) := rfl
      rw [hq]
      have h1 := cubicQ_le_mul_sq (by linarith : 0 ≤ H - Δ) (mul_nonneg (Nat.cast_nonneg Nη) hΔpos.le)
      have h2 : (H - Δ) + (Nη : ℝ) * Δ ≤ H + 1 := by linarith
      have h3 : ((H - Δ) + (Nη : ℝ) * Δ) ^ 2 ≤ (H + 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith [mul_nonneg (Nat.cast_nonneg Nη) hΔpos.le]) h2 2
      have h4 := mul_le_mul hNη h3 (sq_nonneg _) (by linarith)
      exact h1.trans h4
    have hcoeff_nn : 0 ≤ (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * y)) := by have := cSlab_pos; positivity
    by_cases hy_small : y < max 20 (2 * k)
    · set Y0 := max 20 (2 * k)
      have hyY0 : y < Y0 := hy_small
      have hY0_1 : 1 ≤ Y0 := le_trans (by norm_num) (le_max_left 20 (2 * k))
      have hH_le : H + 1 ≤ 2 * Y0 + 3 := by
        have hmax : H ≤ 2 * Y0 + 2 := max_le (by linarith only [hyY0]) (by linarith only [hyY0, hY0_1])
        linarith only [hmax]
      have hcont : ∀ v ∈ Ap, ∑ w' ∈ Bfn v, (prodR w')⁻¹ ≤ 3 * Y0 := by
        intro v _
        have hsub_w : Bfn v ⊆ (primeSet w (w ^ Y0)).powerset := by
          intro w' hw'
          have hw'sub := mem_powerset.mp (mem_filter.mp (mem_filter.mp hw').1).1
          refine mem_powerset.mpr (fun q hq => ?_)
          have hqP := hw'sub hq
          have hqs := mem_primeSet_spec hw1 hqP
          have hqpow : (q : ℝ) ≤ w ^ Y0 := hqs.2.2.1.trans (Real.rpow_le_rpow_of_exponent_le hw1.le hy_small.le)
          unfold primeSet; rw [mem_filter, mem_Icc]
          exact ⟨⟨(mem_Icc.mp (mem_filter.mp hqP).1).1, (Nat.le_floor_iff (by positivity)).mpr hqpow⟩, hqs.1⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_w (fun _ _ _ => by unfold prodR; positivity)).trans
          (euler_powerset_le hw hlw_cA hY0_1 _ Subset.rfl)
      have hwslab := prefix_weighted_slab_le hw hz0 hlw_base hB hlogB hG_lo hG_hi
        (by linarith : 2 - Δ ≤ H - Δ) (by linarith : H - Δ ≤ H + η) p hp Ap hsubAp
        (fun v => ∑ w' ∈ Bfn v, (prodR w')⁻¹) (fun _ => 3 * Y0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
        hcont (fun _ _ => by linarith) (fun _ _ _ _ => le_rfl)
      refine (hsum.trans hwslab).trans (mul_le_mul_of_nonneg_left ?_ hcoeff_nn)
      rw [← Finset.sum_mul]
      have h1 := mul_le_mul_of_nonneg_right hsumQ (by linarith : 0 ≤ 3 * Y0)
      have h2 : (H + 1) ^ 2 ≤ (2 * Y0 + 3) ^ 2 := pow_le_pow_left₀ (by linarith) hH_le 2
      have h3 : (η + 2 * Δ) * (H + 1) ^ 2 * (3 * Y0) ≤ (3 * Y0 * (2 * Y0 + 3) ^ 2) * (η + 2 * Δ) := by
        have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (η + 2 * Δ) * (3 * Y0))
        linarith only [this,
          show (η + 2 * Δ) * (3 * Y0) * (H + 1) ^ 2 = (η + 2 * Δ) * (H + 1) ^ 2 * (3 * Y0) by ring,
          show (η + 2 * Δ) * (3 * Y0) * (2 * Y0 + 3) ^ 2 = (3 * Y0 * (2 * Y0 + 3) ^ 2) * (η + 2 * Δ) by ring]
      have h4 : 3 * Y0 * (2 * Y0 + 3) ^ 2 ≤ cD3 k := le_max_left _ _
      exact (h1.trans h3).trans (mul_le_mul_of_nonneg_right h4 (by linarith))
    · push Not at hy_small
      have hy20 : 20 ≤ y := (le_max_left _ _).trans hy_small
      have hy2k : 2 * k ≤ y := (le_max_right _ _).trans hy_small
      have hH_eq : H = 2 * y := max_eq_left (by linarith)
      have hcont : ∀ v ∈ Ap, ∑ w' ∈ Bfn v, (prodR w')⁻¹ ≤ cTilt * (k + 1) ^ 3 / (4 * y ^ 2) := by
        intro v hv
        obtain ⟨hvT, _, _, ⟨hne, hmin⟩, hev, _, _⟩ := mem_filter.mp hv
        have hpv : p ∈ v := hmin ▸ Finset.min'_mem v hne
        have hfilt : v.filter (p ≤ ·) = v := by
          ext x; simp only [mem_filter, and_iff_left_iff_imp]; exact fun hx => hmin ▸ Finset.min'_le v x hx
        have hadm' := (mem_filter.mp hvT).2 p hpv; dsimp only at hadm'; rw [hfilt] at hadm'
        have hr_ge : 2 * y ≤ gapOf w G v := (le_max_left (2 * y) (y + 2)).trans (hadm' hev)
        have hr_le_G : gapOf w G v ≤ G := by
          unfold gapOf; have : 0 ≤ ∑ q ∈ v, pExp w q := Finset.sum_nonneg (fun q hq => by
            linarith [(mem_primeSet_spec hw1 (mem_powerset.mp (mem_filter.mp hvT).1 hq)).2.2.2.1])
          linarith
        have hlogr : Real.log (gapOf w G v) ≤ 2 * Real.log w :=
          (Real.log_le_log (by linarith) hr_le_G).trans hlogG
        have htilt := tree_tilt_compact_mass_le hw hlw_ge hy20 (by linarith : (19 : ℝ) / 10 * y ≤ gapOf w G v)
          (by linarith : 4 * k ≤ gapOf w G v) hlogr hk
        refine htilt.trans ?_
        have hsq : 4 * y ^ 2 ≤ (gapOf w G v) ^ 2 := by nlinarith
        have hexp1 : Real.exp (-gapOf w G v / (16 * y)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
        have h1 := div_le_div_of_nonneg_left (by have := cTilt_pos; positivity : 0 ≤ cTilt * (k + 1) ^ 3)
          (by positivity : 0 < 4 * y ^ 2) hsq
        have h2 := mul_le_mul_of_nonneg_left hexp1 (by have := cTilt_pos; positivity : 0 ≤ cTilt * (k + 1) ^ 3 / (gapOf w G v) ^ 2)
        linarith
      have hwslab := prefix_weighted_slab_le hw hz0 hlw_base hB hlogB hG_lo hG_hi
        (by linarith : 2 - Δ ≤ H - Δ) (by linarith : H - Δ ≤ H + η) p hp Ap hsubAp
        (fun v => ∑ w' ∈ Bfn v, (prodR w')⁻¹) (fun _ => cTilt * (k + 1) ^ 3 / (4 * y ^ 2))
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
        hcont (fun _ _ => by have := cTilt_pos; positivity) (fun _ _ _ _ => le_rfl)
      refine (hsum.trans hwslab).trans (mul_le_mul_of_nonneg_left ?_ hcoeff_nn)
      rw [← Finset.sum_mul]
      have h1 := mul_le_mul_of_nonneg_right hsumQ (by have := cTilt_pos; positivity : 0 ≤ cTilt * (k + 1) ^ 3 / (4 * y ^ 2))
      have hH9 : (H + 1) ^ 2 ≤ 9 * y ^ 2 := by rw [hH_eq]; nlinarith
      have h2 : (η + 2 * Δ) * (H + 1) ^ 2 * (cTilt * (k + 1) ^ 3 / (4 * y ^ 2)) ≤
          (3 * cTilt * (k + 1) ^ 3) * (η + 2 * Δ) := by
        have hmul := mul_le_mul_of_nonneg_left hH9
          (by have := cTilt_pos; positivity : 0 ≤ (η + 2 * Δ) * (cTilt * (k + 1) ^ 3 / (4 * y ^ 2)))
        have hcancel : (η + 2 * Δ) * (cTilt * (k + 1) ^ 3 / (4 * y ^ 2)) * (9 * y ^ 2) =
            (9 / 4 : ℝ) * (cTilt * (k + 1) ^ 3 * (η + 2 * Δ)) := by
          have hy0 : y ≠ 0 := by linarith
          field_simp
        have hnn : 0 ≤ cTilt * (k + 1) ^ 3 * (η + 2 * Δ) := by have := cTilt_pos; positivity
        linarith only [hmul, hcancel, hnn,
          show (η + 2 * Δ) * (cTilt * (k + 1) ^ 3 / (4 * y ^ 2)) * (H + 1) ^ 2 =
            (η + 2 * Δ) * (H + 1) ^ 2 * (cTilt * (k + 1) ^ 3 / (4 * y ^ 2)) by ring,
          show (3 * cTilt * (k + 1) ^ 3) * (η + 2 * Δ) = 3 * (cTilt * (k + 1) ^ 3 * (η + 2 * Δ)) by ring]
      have h3 : 3 * cTilt * (k + 1) ^ 3 ≤ cD3 k := le_max_right _ _
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (by linarith))
  have h1 : ∑ u ∈ D3, (prodR u)⁻¹ ≤ ∑ p ∈ primeSet w z, ∑ u ∈ D3p p, (prodR u)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by unfold prodR; positivity)).trans
      (sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity))
  calc ∑ u ∈ D3, (prodR u)⁻¹
      ≤ ∑ p ∈ primeSet w z, (cSlab / 2) / B ^ 2 * (1 / ((p : ℝ) * pExp w p)) * (cD3 k * (η + 2 * Δ)) :=
          h1.trans (Finset.sum_le_sum hper)
    _ = (cSlab / 2) / B ^ 2 * (cD3 k * (η + 2 * Δ)) * ∑ p ∈ primeSet w z, (1 : ℝ) / ((p : ℝ) * pExp w p) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
    _ ≤ (cSlab / 2) / B ^ 2 * (cD3 k * (η + 2 * Δ)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_p_mul_e_primeSet_le hw hlw_cA (by linarith) _ Subset.rfl)
            (by have := cSlab_pos; have := cD3_pos hk; positivity)
    _ = cSlab * cD3 k * (η + 2 / Real.log w) / B ^ 2 := by dsimp [Δ]; ring

-- Defect 4: Repeated bin with search exponent w^(1/4) ≤ e p
noncomputable def cD4 (k : ℝ) : ℝ :=
  3200 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3

lemma cD4_pos {k : ℝ} (hk : 3 ≤ k) : 0 < cD4 k := by
  unfold cD4; have := CM_pos; have := cSlab_pos; have := cOddCont_pos; positivity

set_option maxHeartbeats 1200000 in
lemma defect4_le {w z G k h : ℝ} {lab : ℕ → ℕ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w)
    (hk : 3 ≤ k) (hh0 : 0 < h) (hh : h ≤ 1 / Real.log w)
    (hw_q : max 100 (8 * k) ≤ w ^ ((1 : ℝ) / 4))
    (hw_B : w ^ ((1 : ℝ) / 4) ≤ Real.log z / Real.log w)
    (hlog2B : Real.log (2 * (Real.log z / Real.log w)) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (hmono : ∀ p ∈ primeSet w z, ∀ q ∈ primeSet w z, p ≤ q → lab p ≤ lab q)
    (hdiff : ∀ p ∈ primeSet w z, ∀ q ∈ primeSet w z, lab p = lab q → |pExp w p - pExp w q| ≤ h) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    let U_mid := ((admTree w z G).filter (fun u => gapOf w G u ≤ k)).filter (fun u => u.card ≤ 2 * M)
    ∑ u ∈ U_mid.filter (fun u => ∃ p ∈ u, w ^ ((1 : ℝ) / 4) ≤ pExp w p ∧
        2 ≤ (u.filter (fun q => lab q = lab p)).card), (prodR u)⁻¹ ≤
      cD4 k / (w ^ ((1 : ℝ) / 4) * Real.log w * B ^ 2) := by
  intro B M U_mid
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge
  have hlw_base : max 4 (cA + 1) ≤ Real.log w := max_le hlw4 hlw_cA
  set Δ := 1 / Real.log w
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ4 : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hh4 : h ≤ 1 / 4 := hh.trans hΔ4
  set W4 := w ^ ((1 : ℝ) / 4)
  have hW4_100 : 100 ≤ W4 := (le_max_left _ _).trans hw_q
  have hW4_8k : 8 * k ≤ W4 := (le_max_right _ _).trans hw_q
  have hB100 : 100 ≤ B := hW4_100.trans hw_B
  have hB20 : 20 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hlogB : Real.log B ≤ 2 * Real.log w := (Real.log_le_log hBpos (by linarith : B ≤ 2 * B)).trans hlog2B
  have hlogG : Real.log G ≤ 2 * Real.log w := (Real.log_le_log (by linarith) hG_hi).trans hlog2B
  have hcSlab_ge1 : 1 ≤ cSlab := cSlab_ge_one
  have hcTilt_le : cTilt ≤ cOddCont := by unfold cOddCont; linarith [cTilt_pos]
  set D4 := U_mid.filter (fun u => ∃ p ∈ u, W4 ≤ pExp w p ∧ 2 ≤ (u.filter (fun q => lab q = lab p)).card)
  set P_hi4 := (primeSet w z).filter (fun q => W4 ≤ pExp w q)
  let Sp : ℕ → Finset ℕ := fun q => (primeSet w z).filter (fun p => p < q ∧ pExp w q - h ≤ pExp w p)
  let D4qp : ℕ → ℕ → Finset (Finset ℕ) := fun q p =>
    U_mid.filter (fun u => p ∈ u ∧ q ∈ u ∧ u.filter (p < ·) = u.filter (q ≤ ·))
  have hcov : D4 ⊆ P_hi4.biUnion (fun q => (Sp q).biUnion (fun p => D4qp q p)) := by
    intro u hu
    obtain ⟨huM, p₀, hp₀u, hp₀W, hcard2⟩ := mem_filter.mp hu
    have huP := mem_powerset.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp huM).1).1).1
    set Sb := u.filter (fun q => lab q = lab p₀)
    have hne1 : Sb.Nonempty := Finset.card_pos.mp (by omega)
    set q₁ := Sb.max' hne1
    have hq₁Sb : q₁ ∈ Sb := Finset.max'_mem Sb hne1
    have hq₁u : q₁ ∈ u := (mem_filter.mp hq₁Sb).1
    have hq₁lab : lab q₁ = lab p₀ := (mem_filter.mp hq₁Sb).2
    have hne2 : (Sb.erase q₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hq₁Sb]; omega
    set p₁ := (Sb.erase q₁).max' hne2
    have hp₁er : p₁ ∈ Sb.erase q₁ := Finset.max'_mem _ hne2
    have hp₁Sb : p₁ ∈ Sb := mem_of_mem_erase hp₁er
    have hp₁u : p₁ ∈ u := (mem_filter.mp hp₁Sb).1
    have hp₁lab : lab p₁ = lab p₀ := (mem_filter.mp hp₁Sb).2
    have hp₁lt : p₁ < q₁ := lt_of_le_of_ne (Finset.le_max' Sb p₁ hp₁Sb) (ne_of_mem_erase hp₁er)
    have hq₁W : W4 ≤ pExp w q₁ := by
      have hp₀le : p₀ ≤ q₁ := Finset.le_max' Sb p₀ (mem_filter.mpr ⟨hp₀u, rfl⟩)
      have hp₀pos : (0 : ℝ) < (p₀ : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 (huP hp₀u)).1.pos
      have hle : pExp w p₀ ≤ pExp w q₁ :=
        div_le_div_of_nonneg_right (Real.log_le_log hp₀pos (by exact_mod_cast hp₀le)) hlw.le
      linarith
    have hq₁P : q₁ ∈ P_hi4 := mem_filter.mpr ⟨huP hq₁u, hq₁W⟩
    have hp₁Sp : p₁ ∈ Sp q₁ := by
      have hd := hdiff p₁ (huP hp₁u) q₁ (huP hq₁u) (hp₁lab.trans hq₁lab.symm)
      rw [abs_le] at hd
      exact mem_filter.mpr ⟨huP hp₁u, hp₁lt, by linarith⟩
    have hfilt_eq : u.filter (p₁ < ·) = u.filter (q₁ ≤ ·) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hxu, hp₁x⟩
        refine ⟨hxu, ?_⟩
        by_contra hlt; push Not at hlt
        have hl1 : lab p₁ ≤ lab x := hmono p₁ (huP hp₁u) x (huP hxu) hp₁x.le
        have hl2 : lab x ≤ lab q₁ := hmono x (huP hxu) q₁ (huP hq₁u) hlt.le
        have hlx : lab x = lab p₀ := by omega
        have hx_er : x ∈ Sb.erase q₁ := mem_erase.mpr ⟨hlt.ne, mem_filter.mpr ⟨hxu, hlx⟩⟩
        have hx_le : x ≤ p₁ := Finset.le_max' (Sb.erase q₁) x hx_er
        omega
      · rintro ⟨hxu, hq₁x⟩; exact ⟨hxu, lt_of_lt_of_le hp₁lt hq₁x⟩
    exact mem_biUnion.mpr ⟨q₁, hq₁P, mem_biUnion.mpr ⟨p₁, hp₁Sp, mem_filter.mpr ⟨huM, hp₁u, hq₁u, hfilt_eq⟩⟩⟩
  -- Bound ∑_{u ∈ D4qp q p} for fixed q ∈ P_hi4 and p ∈ Sp q
  have hper_qp : ∀ q ∈ P_hi4, ∀ p ∈ Sp q,
      ∑ u ∈ D4qp q p, (prodR u)⁻¹ ≤
        (p : ℝ)⁻¹ * (1 / ((q : ℝ) * pExp w q)) *
          ((2 * cTilt * (k + 1) ^ 3 / B ^ 2) * pExp w q +
           768 * cSlab * cOddCont * (k + 1) ^ 3 / B ^ 2 * pExp w q) := by
    intro q hq p hp
    have hqP := (mem_filter.mp hq).1
    have hqW := (mem_filter.mp hq).2
    obtain ⟨hpP, hpq, hpe_lo⟩ := mem_filter.mp hp
    have hqs := mem_primeSet_spec hw1 hqP
    have hps := mem_primeSet_spec hw1 hpP
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqs.1.pos
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hps.1.pos
    set y := pExp w q
    have hy100 : 100 ≤ y := hW4_100.trans hqW
    have hy8k : 8 * k ≤ y := hW4_8k.trans hqW
    have hpe_lt : pExp w p < y :=
      div_lt_div_of_pos_right (Real.log_lt_log hppos (by exact_mod_cast hpq)) hlw
    set Sqp := D4qp q p
    -- Split Sqp by whether (u.filter (q ≤ ·)).card = 1 or ≥ 2
    rw [← Finset.sum_filter_add_sum_filter_not Sqp (fun u => (u.filter (q ≤ ·)).card = 1)]
    have hsplit_qp : ∀ u ∈ Sqp,
        insert p (u.filter (q ≤ ·) ∪ u.filter (· < p)) = u ∧
        p ∉ u.filter (q ≤ ·) ∧ p ∉ u.filter (· < p) ∧
        Disjoint (u.filter (q ≤ ·)) (u.filter (· < p)) := by
      intro u hu
      obtain ⟨_, hpu, hqu, hfeq⟩ := mem_filter.mp hu
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext x; simp only [mem_insert, mem_union, mem_filter]
        constructor
        · rintro (rfl | ⟨hxu, _⟩ | ⟨hxu, _⟩) <;> assumption
        · intro hxu
          rcases lt_trichotomy x p with hlt | rfl | hgt
          · exact Or.inr (Or.inr ⟨hxu, hlt⟩)
          · exact Or.inl rfl
          · have hxmem : x ∈ u.filter (q ≤ ·) := hfeq ▸ mem_filter.mpr ⟨hxu, hgt⟩
            exact Or.inr (Or.inl (mem_filter.mp hxmem))
      · intro h; have := (mem_filter.mp h).2; omega
      · intro h; have := (mem_filter.mp h).2; omega
      · rw [Finset.disjoint_left]; intro x h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    -- Subcase 4a: (u.filter (q ≤ ·)).card = 1 (so u.filter (q ≤ ·) = {q})
    have h4a : ∑ u ∈ Sqp.filter (fun u => (u.filter (q ≤ ·)).card = 1), (prodR u)⁻¹ ≤
        (p : ℝ)⁻¹ * (1 / ((q : ℝ) * y)) * ((2 * cTilt * (k + 1) ^ 3 / B ^ 2) * y) := by
      set S4a := Sqp.filter (fun u => (u.filter (q ≤ ·)).card = 1)
      by_cases hemp : S4a = ∅
      · rw [hemp, Finset.sum_empty]; have := cTilt_pos; positivity
      · obtain ⟨u₀, hu₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨hu₀S, hc1⟩ := mem_filter.mp hu₀
        obtain ⟨hu₀M, hp₀u, hq₀u, hfeq₀⟩ := mem_filter.mp hu₀S
        have hu₀T := (mem_filter.mp (mem_filter.mp hu₀M).1).1
        have hv₀_eq : u₀.filter (q ≤ ·) = {q} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
          have hqin : q ∈ u₀.filter (q ≤ ·) := mem_filter.mpr ⟨hq₀u, le_refl q⟩
          rw [ha, mem_singleton] at hqin; subst hqin; exact ha
        have hfilt_p₀ : u₀.filter (p ≤ ·) = insert p {q} := by
          ext x; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hxu, hpx⟩
            by_cases hxp : x = p
            · exact Or.inl hxp
            · have : x ∈ u₀.filter (q ≤ ·) := hfeq₀ ▸ mem_filter.mpr ⟨hxu, lt_of_le_of_ne hpx (Ne.symm hxp)⟩
              rw [hv₀_eq, mem_singleton] at this; exact Or.inr this
          · rintro (rfl | rfl)
            · exact ⟨hp₀u, le_refl _⟩
            · exact ⟨hq₀u, hpq.le⟩
        have hp_ne_q : p ≠ q := hpq.ne
        have hev2 : Even (u₀.filter (p ≤ ·)).card := by
          rw [hfilt_p₀, Finset.card_insert_of_notMem (by simp [hp_ne_q]), Finset.card_singleton]
          exact even_two
        have hadm₀ := (mem_filter.mp hu₀T).2 p hp₀u; dsimp only at hadm₀
        have hr'_ge_2p : 2 * pExp w p ≤ gapOf w G (insert p {q}) := by
          rw [hfilt_p₀] at hadm₀ hev2; exact (le_max_left _ _).trans (hadm₀ hev2)
        set r' := gapOf w G (insert p {q})
        have hr'_eq : r' = G - y - pExp w p := by
          unfold r' gapOf; rw [Finset.sum_insert (by simp [hp_ne_q]), Finset.sum_singleton]; ring
        have hr'_lo : (19 : ℝ) / 10 * y ≤ r' := by linarith
        have hr'_8B : (8 : ℝ) / 10 * B ≤ r' := by linarith
        have hr'_4k : 4 * k ≤ r' := by linarith
        have hlogr' : Real.log r' ≤ 2 * Real.log w :=
          (Real.log_le_log (by linarith) (by linarith : r' ≤ G)).trans hlogG
        let B4a := (admTree w (w ^ y) r').filter (fun w' => gapOf w r' w' ≤ k)
        have hsum4a := sum_prod_split_insert_le p hps.1.pos S4a
          (fun u => u.filter (q ≤ ·)) (fun u => u.filter (· < p))
          (fun u hu => hsplit_qp u (mem_filter.mp hu).1)
          {{q}} (fun _ => B4a)
          (fun u hu => by
            obtain ⟨huS, hc⟩ := mem_filter.mp hu
            have hqu := (mem_filter.mp huS).2.2.1
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
            have hqin : q ∈ u.filter (q ≤ ·) := mem_filter.mpr ⟨hqu, le_refl q⟩
            rw [ha, mem_singleton] at hqin; subst hqin; rw [ha]; exact mem_singleton_self _)
          (fun u hu => by
            obtain ⟨huS, hc⟩ := mem_filter.mp hu
            obtain ⟨huM, hpu, hqu, hfeq⟩ := mem_filter.mp huS
            have huU := (mem_filter.mp huM).1
            have huT := (mem_filter.mp huU).1
            have huP := mem_powerset.mp (mem_filter.mp huT).1
            have hv_eq : u.filter (q ≤ ·) = {q} := by
              obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
              have hqin : q ∈ u.filter (q ≤ ·) := mem_filter.mpr ⟨hqu, le_refl q⟩
              rw [ha, mem_singleton] at hqin; subst hqin; exact ha
            set w' := u.filter (· < p)
            have hun : insert p {q} ∪ w' = u := by
              have hs := (hsplit_qp u huS).1
              rw [hv_eq] at hs; rwa [← insert_union] at hs
            have hord : ∀ a ∈ insert p ({q} : Finset ℕ), ∀ b ∈ w', b < a := by
              intro a ha b hb
              have hbp : b < p := (mem_filter.mp hb).2
              rcases mem_insert.mp ha with rfl | hq'
              · exact hbp
              · rw [mem_singleton.mp hq']; exact hbp.trans hpq
            have hw'_sub : w' ⊆ primeSet w (w ^ y) := by
              intro b hb
              have hbP := huP (mem_filter.mp hb).1
              have hbs := mem_primeSet_spec hw1 hbP
              have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
              have hbe : pExp w b ≤ y :=
                div_le_div_of_nonneg_right (Real.log_le_log hbp (by exact_mod_cast ((mem_filter.mp hb).2.trans hpq).le)) hlw.le
              have hpow : (b : ℝ) ≤ w ^ y := by
                have h1 : Real.log (b : ℝ) ≤ y * Real.log w := (div_le_iff₀ hlw).mp hbe
                have h2 := Real.exp_le_exp.mpr h1
                rwa [Real.exp_log hbp, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
              unfold primeSet; rw [mem_filter, mem_Icc]
              exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hbs.1⟩
            have hev_pq : Even (insert p ({q} : Finset ℕ)).card := by
              rw [Finset.card_insert_of_notMem (by simp [hp_ne_q]), Finset.card_singleton]; exact even_two
            have hadm' := admTree_split_even hord hev_pq (hun.symm ▸ huT) hw'_sub
            have hdj : Disjoint (insert p ({q} : Finset ℕ)) w' := by
              rw [Finset.disjoint_left]; intro x hx1 hx2; exact lt_irrefl x (hord x hx1 x hx2)
            have hgap : gapOf w G u = gapOf w r' w' := by
              unfold gapOf; rw [← hun, Finset.sum_union hdj]; unfold r' gapOf; ring
            exact mem_filter.mpr ⟨hadm', hgap ▸ (mem_filter.mp huU).2⟩)
        rw [Finset.sum_singleton] at hsum4a
        have hprod_q : (prodR ({q} : Finset ℕ))⁻¹ = (q : ℝ)⁻¹ := by unfold prodR; simp
        rw [hprod_q] at hsum4a
        have htilt := tree_tilt_compact_mass_le hw hlw_ge (by linarith : 20 ≤ y) hr'_lo hr'_4k hlogr' hk
        have hB4a_le : ∑ w' ∈ B4a, (prodR w')⁻¹ ≤ 2 * cTilt * (k + 1) ^ 3 / B ^ 2 := by
          refine htilt.trans ?_
          have hrsq : 1 / r' ^ 2 ≤ 2 / B ^ 2 := by
            rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hBpos)]; nlinarith
          have hexp1 : Real.exp (-r' / (16 * y)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
          have h1 := mul_le_mul
            (mul_le_mul_of_nonneg_left hrsq (by have := cTilt_pos; positivity : 0 ≤ cTilt * (k + 1) ^ 3))
            hexp1 (Real.exp_pos _).le (by have := cTilt_pos; positivity)
          linarith only [h1,
            show cTilt * (k + 1) ^ 3 * (1 / r' ^ 2) * Real.exp (-r' / (16 * y)) =
              cTilt * (k + 1) ^ 3 / r' ^ 2 * Real.exp (-r' / (16 * y)) by ring,
            show cTilt * (k + 1) ^ 3 * (2 / B ^ 2) * 1 = 2 * cTilt * (k + 1) ^ 3 / B ^ 2 by ring]
        refine hsum4a.trans ?_
        have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB4a_le (by positivity : 0 ≤ (q : ℝ)⁻¹))
          (by positivity : 0 ≤ (p : ℝ)⁻¹)
        refine hmul.trans (le_of_eq ?_)
        have hy0 : y ≠ 0 := by linarith
        field_simp
    -- Subcase 4b: 2 ≤ (u.filter (q ≤ ·)).card
    have h4b : ∑ u ∈ Sqp.filter (fun u => ¬ (u.filter (q ≤ ·)).card = 1), (prodR u)⁻¹ ≤
        (p : ℝ)⁻¹ * (1 / ((q : ℝ) * y)) * (768 * cSlab * cOddCont * (k + 1) ^ 3 / B ^ 2 * y) := by
      set S4b := Sqp.filter (fun u => ¬ (u.filter (q ≤ ·)).card = 1)
      let A4b := (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
        (∃ hne : v.Nonempty, v.min' hne = q) ∧ 2 * y - Δ < gapOf w G v ∧ gapOf w G v ≤ 2 * B ∧
        (Even v.card ∨ 2 * pExp w p ≤ gapOf w G v - pExp w p))
      let B4b : Finset ℕ → Finset (Finset ℕ) := fun v =>
        (primeSet w (w ^ y)).powerset.filter (fun w' =>
          (∀ a ∈ insert p v, ∀ b ∈ w', b < a) ∧ insert p v ∪ w' ∈ admTree w z G ∧
          gapOf w G (insert p v ∪ w') ≤ k)
      have hsum4b := sum_prod_split_insert_le p hps.1.pos S4b
        (fun u => u.filter (q ≤ ·)) (fun u => u.filter (· < p))
        (fun u hu => hsplit_qp u (mem_filter.mp hu).1)
        A4b B4b
        (fun u hu => by
          obtain ⟨huS, hne1⟩ := mem_filter.mp hu
          obtain ⟨huM, hpu, hqu, hfeq⟩ := mem_filter.mp huS
          have huT := (mem_filter.mp (mem_filter.mp huM).1).1
          set v := u.filter (q ≤ ·)
          have hv_adm : v ∈ admTree w z G := admTree_upper_segment huT (Finset.filter_subset _ _)
            (fun a ha b hbu hab => mem_filter.mpr ⟨hbu, (mem_filter.mp ha).2.trans hab⟩)
          have hqv : q ∈ v := mem_filter.mpr ⟨hqu, le_refl q⟩
          have hne : v.Nonempty := ⟨q, hqv⟩
          have hmin : v.min' hne = q := le_antisymm (Finset.min'_le v q hqv)
            (Finset.le_min' v hne q (fun x hx => (mem_filter.mp hx).2))
          have h2c : 2 ≤ v.card := by have := Finset.card_pos.mpr hne; omega
          have hMc : v.card ≤ 2 * M := (Finset.card_filter_le _ _).trans (mem_filter.mp huM).2
          have hgb : gapOf w G v ≤ 2 * B := by
            unfold gapOf; have : 0 ≤ ∑ x ∈ v, pExp w x := Finset.sum_nonneg (fun x hx => by
              linarith [(mem_primeSet_spec hw1 (mem_powerset.mp (mem_filter.mp hv_adm).1 hx)).2.2.2.1])
            linarith
          have hpv : p ∉ v := (hsplit_qp u huS).2.1
          have hfilt_p : u.filter (p ≤ ·) = insert p v := by
            ext x; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨hxu, hpx⟩
              by_cases hxp : x = p
              · exact Or.inl hxp
              · exact Or.inr (hfeq ▸ mem_filter.mpr ⟨hxu, lt_of_le_of_ne hpx (Ne.symm hxp)⟩)
            · rintro (rfl | hxv)
              · exact ⟨hpu, le_refl _⟩
              · exact ⟨(mem_filter.mp hxv).1, (lt_of_lt_of_le hpq (mem_filter.mp hxv).2).le⟩
          have hpar : Even v.card ∨ 2 * pExp w p ≤ gapOf w G v - pExp w p := by
            by_cases hev : Even v.card
            · exact Or.inl hev
            · right
              have hev_p : Even (u.filter (p ≤ ·)).card := by
                rw [hfilt_p, Finset.card_insert_of_notMem hpv]
                obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev
                exact ⟨t + 1, by omega⟩
              have hadm := (mem_filter.mp huT).2 p hpu; dsimp only at hadm
              have hgap_ins : gapOf w G (u.filter (p ≤ ·)) = gapOf w G v - pExp w p := by
                rw [hfilt_p]; unfold gapOf; rw [Finset.sum_insert hpv]; ring
              rw [hgap_ins] at hadm
              exact (le_max_left _ _).trans (hadm hev_p)
          have hga : 2 * y - Δ < gapOf w G v := by
            rcases hpar with hev | hodd_bd
            · have hadm := (mem_filter.mp huT).2 q hqu; dsimp only at hadm
              have := (le_max_left (2 * y) (y + 2)).trans (hadm hev)
              linarith
            · linarith
          exact mem_filter.mpr ⟨hv_adm, h2c, hMc, ⟨hne, hmin⟩, hga, hgb, hpar⟩)
        (fun u hu => by
          obtain ⟨huS, _⟩ := mem_filter.mp hu
          obtain ⟨huM, _, _, _⟩ := mem_filter.mp huS
          have huU := (mem_filter.mp huM).1
          have huT := (mem_filter.mp huU).1
          have huP := mem_powerset.mp (mem_filter.mp huT).1
          set v := u.filter (q ≤ ·)
          set w' := u.filter (· < p)
          have hun : insert p v ∪ w' = u := by
            have := (hsplit_qp u huS).1; rwa [← insert_union] at this
          have hord : ∀ a ∈ insert p v, ∀ b ∈ w', b < a := by
            intro a ha b hb
            have hbp : b < p := (mem_filter.mp hb).2
            rcases mem_insert.mp ha with rfl | hav
            · exact hbp
            · exact hbp.trans (lt_of_lt_of_le hpq (mem_filter.mp hav).2)
          have hw'_sub : w' ⊆ primeSet w (w ^ y) := by
            intro b hb
            have hbP := huP (mem_filter.mp hb).1
            have hbs := mem_primeSet_spec hw1 hbP
            have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
            have hbe : pExp w b ≤ y :=
              div_le_div_of_nonneg_right (Real.log_le_log hbp (by exact_mod_cast ((mem_filter.mp hb).2.trans hpq).le)) hlw.le
            have hpow : (b : ℝ) ≤ w ^ y := by
              have h1 : Real.log (b : ℝ) ≤ y * Real.log w := (div_le_iff₀ hlw).mp hbe
              have h2 := Real.exp_le_exp.mpr h1
              rwa [Real.exp_log hbp, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
            unfold primeSet; rw [mem_filter, mem_Icc]
            exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hbs.1⟩
          exact mem_filter.mpr ⟨mem_powerset.mpr hw'_sub, hord, hun.symm ▸ huT, hun.symm ▸ (mem_filter.mp huU).2⟩)
      rw [mul_assoc]
      refine hsum4b.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (p : ℝ)⁻¹))
      set a₀ := 2 * y - Δ
      by_cases ha₀_2B : 2 * B < a₀
      · have hA4b_emp : A4b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv; obtain ⟨_, _, _, _, hga, hgb, _⟩ := mem_filter.mp hv; linarith
        rw [hA4b_emp, Finset.sum_empty]
        have := cSlab_pos; have := cOddCont_pos; positivity
      · push Not at ha₀_2B
        have hsubA4b : A4b ⊆ (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
            (∃ hne : v.Nonempty, v.min' hne = q) ∧ a₀ < gapOf w G v ∧ gapOf w G v ≤ 2 * B) := by
          intro v hv; obtain ⟨hvT, h2c, hMc, hmin, hga, hgb, _⟩ := mem_filter.mp hv
          exact mem_filter.mpr ⟨hvT, h2c, hMc, hmin, hga, hgb⟩
        let F : ℝ → ℝ := fun r => 4 * cOddCont * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (96 * y))
        have hwslab := prefix_weighted_slab_le hw hz0 hlw_base hB20 hlogB hG_lo hG_hi
          (by linarith : 2 - Δ ≤ a₀) ha₀_2B q hqP A4b hsubA4b
          (fun v => ∑ w' ∈ B4b v, (prodR w')⁻¹) F
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
          (fun v hv => by
            obtain ⟨hvT, _, _, ⟨hne, hmin⟩, hga, hgb, hpar⟩ := mem_filter.mp hv
            have hpv : p ∉ v := fun hpv => by
              have := hmin ▸ Finset.min'_le v p hpv; omega
            set r := gapOf w G v
            set r' := gapOf w G (insert p v)
            have hr'_eq : r' = r - pExp w p := by unfold r' r gapOf; rw [Finset.sum_insert hpv]; ring
            have hr'_half : r / 2 ≤ r' := by
              rcases hpar with hev | hodd_bd
              · have hqv : q ∈ v := hmin ▸ Finset.min'_mem v hne
                have hfilt : v.filter (q ≤ ·) = v := by
                  ext x; simp only [mem_filter, and_iff_left_iff_imp]; exact fun hx => hmin ▸ Finset.min'_le v x hx
                have hadm := (mem_filter.mp hvT).2 q hqv; dsimp only at hadm; rw [hfilt] at hadm
                have h2y : 2 * y ≤ r := (le_max_left _ _).trans (hadm hev)
                linarith
              · linarith
            have hr'_y : y ≤ r' := by
              rcases hpar with hev | hodd_bd
              · have hqv : q ∈ v := hmin ▸ Finset.min'_mem v hne
                have hfilt : v.filter (q ≤ ·) = v := by
                  ext x; simp only [mem_filter, and_iff_left_iff_imp]; exact fun hx => hmin ▸ Finset.min'_le v x hx
                have hadm := (mem_filter.mp hvT).2 q hqv; dsimp only at hadm; rw [hfilt] at hadm
                have h2y : 2 * y ≤ r := (le_max_left _ _).trans (hadm hev)
                linarith
              · linarith
            have hr'_r0 : max 100 (8 * k) ≤ r' := max_le (by linarith) (by linarith)
            have hlogr' : Real.log r' ≤ 2 * Real.log w :=
              (Real.log_le_log (by linarith) (by linarith : r' ≤ 2 * B)).trans hlog2B
            have hcont : ∑ w' ∈ B4b v, (prodR w')⁻¹ ≤
                cOddCont * (k + 1) ^ 3 / r' ^ 2 * Real.exp (-r' / (48 * y)) := by
              by_cases hev : Even v.card
              · have hodd_ins : ¬ Even (insert p v).card := by
                  rw [Finset.card_insert_of_notMem hpv]
                  obtain ⟨t, ht⟩ := hev; intro ⟨s, hs⟩; omega
                exact contMass_odd_le hw hlw_ge hk (by linarith : 20 ≤ y) hr'_r0 hlogr' (insert p v) hodd_ins rfl
              · have hodd_bd : 2 * pExp w p ≤ r - pExp w p := by
                  rcases hpar with h | h
                  · exact absurd h hev
                  · exact h
                have h19 : (19 : ℝ) / 10 * y ≤ r' := by linarith
                exact contMass_any_le hw hlw_ge hk (by linarith : 20 ≤ y) h19 hr'_r0 hlogr' (insert p v) rfl
            refine hcont.trans ?_
            have hrsq : 1 / r' ^ 2 ≤ 4 / r ^ 2 := by
              rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith only [hr'_y, hy100]))
                (sq_pos_of_pos (by linarith only [hga, hy100, hΔ4]))]
              nlinarith only [hr'_half, hr'_y, hy100, hga, hΔ4]
            have hexp : Real.exp (-r' / (48 * y)) ≤ Real.exp (-r / (96 * y)) := by
              apply Real.exp_le_exp.mpr
              rw [div_le_div_iff₀ (by linarith only [hy100]) (by linarith only [hy100])]
              nlinarith only [hr'_half, hy100]
            have h1 := mul_le_mul
              (mul_le_mul_of_nonneg_left hrsq (by have := cOddCont_pos; positivity : 0 ≤ cOddCont * (k + 1) ^ 3))
              hexp (Real.exp_pos _).le (by have := cOddCont_pos; positivity)
            dsimp [F]
            linarith only [h1,
              show cOddCont * (k + 1) ^ 3 * (1 / r' ^ 2) * Real.exp (-r' / (48 * y)) =
                cOddCont * (k + 1) ^ 3 / r' ^ 2 * Real.exp (-r' / (48 * y)) by ring,
              show cOddCont * (k + 1) ^ 3 * (4 / r ^ 2) * Real.exp (-r / (96 * y)) =
                4 * cOddCont * (k + 1) ^ 3 / r ^ 2 * Real.exp (-r / (96 * y)) by ring])
          (fun r _ => by dsimp [F]; have := cOddCont_pos; positivity)
          (fun r₁ r₂ hr₁ hr12 => by
            dsimp [F]
            have hr₁pos : 0 < r₁ := by dsimp [a₀] at hr₁; linarith only [hr₁, hy100, hΔ4]
            have h1 : 4 * cOddCont * (k + 1) ^ 3 / r₂ ^ 2 ≤ 4 * cOddCont * (k + 1) ^ 3 / r₁ ^ 2 :=
              div_le_div_of_nonneg_left (by have := cOddCont_pos; positivity) (sq_pos_of_pos hr₁pos)
                (by nlinarith only [hr₁pos, hr12])
            have h2 : Real.exp (-r₂ / (96 * y)) ≤ Real.exp (-r₁ / (96 * y)) :=
              Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hr12]) (by linarith only [hy100]))
            exact mul_le_mul h1 h2 (Real.exp_pos _).le (by have := cOddCont_pos; positivity))
        set N4 := ⌈(2 * B - a₀) / Δ⌉₊
        have hgeom_sum : ∑ i ∈ Finset.range N4, cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ) ≤
            1536 * cOddCont * (k + 1) ^ 3 * y := by
          have hterm_i : ∀ i ∈ Finset.range N4,
              cubicQ (a₀ + (i : ℝ) * Δ) Δ * F (a₀ + (i : ℝ) * Δ) ≤
                8 * cOddCont * (k + 1) ^ 3 * (Δ * (Real.exp (-(1 / (96 * y)) * Δ)) ^ i) := by
            intro i _
            set ai := a₀ + (i : ℝ) * Δ
            have hai100 : 100 ≤ ai := by dsimp [ai, a₀]; linarith [mul_nonneg (Nat.cast_nonneg i) hΔpos.le]
            have hq := cubicQ_div_sq_le hai100 hΔpos hΔ4
            have hexp_i : Real.exp (-ai / (96 * y)) ≤ (Real.exp (-(1 / (96 * y)) * Δ)) ^ i := by
              rw [← Real.exp_nat_mul]
              apply Real.exp_le_exp.mpr
              have heq : -ai / (96 * y) = -a₀ / (96 * y) + (i : ℝ) * (-(1 / (96 * y)) * Δ) := by
                dsimp [ai]; field_simp; ring
              rw [heq]
              have : -a₀ / (96 * y) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by dsimp [a₀]; linarith) (by positivity)
              linarith
            have heq : cubicQ ai Δ * F ai =
                (4 * cOddCont * (k + 1) ^ 3) * (cubicQ ai Δ / ai ^ 2) * Real.exp (-ai / (96 * y)) := by
              dsimp [F]; ring
            rw [heq]
            have h1 := mul_le_mul
              (mul_le_mul_of_nonneg_left hq (by have := cOddCont_pos; positivity : 0 ≤ 4 * cOddCont * (k + 1) ^ 3))
              hexp_i (Real.exp_pos _).le (by have := cOddCont_pos; positivity)
            linarith only [h1,
              show 4 * cOddCont * (k + 1) ^ 3 * (2 * Δ) * (Real.exp (-(1 / (96 * y)) * Δ)) ^ i =
                8 * cOddCont * (k + 1) ^ 3 * (Δ * (Real.exp (-(1 / (96 * y)) * Δ)) ^ i) by ring]
          have h1 := Finset.sum_le_sum hterm_i
          have h2 : ∑ i ∈ Finset.range N4, 8 * cOddCont * (k + 1) ^ 3 * (Δ * (Real.exp (-(1 / (96 * y)) * Δ)) ^ i) =
              8 * cOddCont * (k + 1) ^ 3 * (Δ * ∑ i ∈ Finset.range N4, (Real.exp (-(1 / (96 * y)) * Δ)) ^ i) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [h2] at h1
          have hg := geom_exp_slab_le (show 0 < 1 / (96 * y) by positivity) hΔpos
            (by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith : (1 / (96 * y)) * Δ ≤ 1) N4
          have h2div : 2 / (1 / (96 * y)) = 192 * y := by field_simp; ring
          rw [h2div] at hg
          refine h1.trans ?_
          have h3 := mul_le_mul_of_nonneg_left hg (by have := cOddCont_pos; positivity : 0 ≤ 8 * cOddCont * (k + 1) ^ 3)
          linarith only [h3,
            show 8 * cOddCont * (k + 1) ^ 3 * (192 * y) = 1536 * cOddCont * (k + 1) ^ 3 * y by ring]
        refine hwslab.trans ?_
        have hmul := mul_le_mul_of_nonneg_left hgeom_sum (by have := cSlab_pos; positivity : 0 ≤ (cSlab / 2) / B ^ 2 * (1 / ((q : ℝ) * y)))
        refine hmul.trans (le_of_eq ?_); ring
    -- Combine 4a + 4b
    linarith only [h4a, h4b,
      show (p : ℝ)⁻¹ * (1 / ((q : ℝ) * y)) * ((2 * cTilt * (k + 1) ^ 3 / B ^ 2) * y) +
        (p : ℝ)⁻¹ * (1 / ((q : ℝ) * y)) * (768 * cSlab * cOddCont * (k + 1) ^ 3 / B ^ 2 * y) =
        (p : ℝ)⁻¹ * (1 / ((q : ℝ) * y)) *
          ((2 * cTilt * (k + 1) ^ 3 / B ^ 2) * y + 768 * cSlab * cOddCont * (k + 1) ^ 3 / B ^ 2 * y) by ring]
  -- Sum over p ∈ Sp q then q ∈ P_hi4!
  have h1 : ∑ u ∈ D4, (prodR u)⁻¹ ≤ ∑ q ∈ P_hi4, ∑ u ∈ (Sp q).biUnion (fun p => D4qp q p), (prodR u)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by unfold prodR; positivity)).trans
      (sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity))
  have hper_q : ∀ q ∈ P_hi4, ∑ u ∈ (Sp q).biUnion (fun p => D4qp q p), (prodR u)⁻¹ ≤
      (800 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3 / (Real.log w * B ^ 2)) *
        (1 / ((q : ℝ) * pExp w q)) := by
    intro q hq
    have hqP := (mem_filter.mp hq).1
    have hqs := mem_primeSet_spec hw1 hqP
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqs.1.pos
    have hy1 : 1 < pExp w q := hqs.2.2.2.1
    have hsb := same_bin_sum_le hw hlw4 hh0 hh hqP
    have h2 : ∑ u ∈ (Sp q).biUnion (fun p => D4qp q p), (prodR u)⁻¹ ≤
        ∑ p ∈ Sp q, (p : ℝ)⁻¹ * (1 / ((q : ℝ) * pExp w q)) *
          ((2 * cTilt * (k + 1) ^ 3 / B ^ 2) * pExp w q +
           768 * cSlab * cOddCont * (k + 1) ^ 3 / B ^ 2 * pExp w q) :=
      (sum_biUnion_le_of_nonneg (s := Sp q) (t := fun p => D4qp q p)
        (fun _ => by unfold prodR; positivity)).trans (Finset.sum_le_sum (hper_qp q hq))
    have hfactor : ∑ p ∈ Sp q, (p : ℝ)⁻¹ * (1 / ((q : ℝ) * pExp w q)) *
          ((2 * cTilt * (k + 1) ^ 3 / B ^ 2) * pExp w q +
           768 * cSlab * cOddCont * (k + 1) ^ 3 / B ^ 2 * pExp w q) =
        (∑ p ∈ Sp q, (p : ℝ)⁻¹) * (1 / ((q : ℝ) * pExp w q)) *
          ((2 * cTilt + 768 * cSlab * cOddCont) * (k + 1) ^ 3 / B ^ 2 * pExp w q) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hfactor] at h2
    have hc_le : 2 * cTilt + 768 * cSlab * cOddCont ≤ 800 * cSlab * cOddCont := by
      have := cOddCont_pos; nlinarith
    have hsb_mul := mul_le_mul_of_nonneg_right hsb
      (by have := cTilt_pos; have := cSlab_pos; have := cOddCont_pos; positivity :
        0 ≤ (1 / ((q : ℝ) * pExp w q)) * ((2 * cTilt + 768 * cSlab * cOddCont) * (k + 1) ^ 3 / B ^ 2 * pExp w q))
    have hrearr1 : (8 * CM + 8) / (pExp w q * Real.log w) * (1 / ((q : ℝ) * pExp w q)) *
          ((2 * cTilt + 768 * cSlab * cOddCont) * (k + 1) ^ 3 / B ^ 2 * pExp w q) =
        (2 * cTilt + 768 * cSlab * cOddCont) * ((8 * CM + 8) * (k + 1) ^ 3 / (Real.log w * B ^ 2) *
          (1 / ((q : ℝ) * pExp w q))) := by
      have hy0 : pExp w q ≠ 0 := by linarith
      field_simp
    have hrearr2 : (800 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3 / (Real.log w * B ^ 2)) *
          (1 / ((q : ℝ) * pExp w q)) =
        (800 * cSlab * cOddCont) * ((8 * CM + 8) * (k + 1) ^ 3 / (Real.log w * B ^ 2) *
          (1 / ((q : ℝ) * pExp w q))) := by ring
    calc ∑ u ∈ (Sp q).biUnion (fun p => D4qp q p), (prodR u)⁻¹
        ≤ (∑ p ∈ Sp q, (p : ℝ)⁻¹) *
            ((1 / ((q : ℝ) * pExp w q)) * ((2 * cTilt + 768 * cSlab * cOddCont) * (k + 1) ^ 3 / B ^ 2 * pExp w q)) := by
            rw [← mul_assoc]; exact h2
      _ ≤ (8 * CM + 8) / (pExp w q * Real.log w) *
            ((1 / ((q : ℝ) * pExp w q)) * ((2 * cTilt + 768 * cSlab * cOddCont) * (k + 1) ^ 3 / B ^ 2 * pExp w q)) := hsb_mul
      _ = (2 * cTilt + 768 * cSlab * cOddCont) * ((8 * CM + 8) * (k + 1) ^ 3 / (Real.log w * B ^ 2) *
            (1 / ((q : ℝ) * pExp w q))) := by rw [← mul_assoc, hrearr1]
      _ ≤ (800 * cSlab * cOddCont) * ((8 * CM + 8) * (k + 1) ^ 3 / (Real.log w * B ^ 2) *
            (1 / ((q : ℝ) * pExp w q))) :=
            mul_le_mul_of_nonneg_right hc_le (by have := CM_pos; positivity)
      _ = (800 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3 / (Real.log w * B ^ 2)) *
            (1 / ((q : ℝ) * pExp w q)) := hrearr2.symm
  have htail := sum_inv_p_mul_e_tail_le hw hlw_cA (by linarith : 2 ≤ W4) hw_B P_hi4
    (Finset.filter_subset _ _) (fun q hq => (mem_filter.mp hq).2)
  calc ∑ u ∈ D4, (prodR u)⁻¹
      ≤ ∑ q ∈ P_hi4, (800 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3 / (Real.log w * B ^ 2)) *
          (1 / ((q : ℝ) * pExp w q)) := h1.trans (Finset.sum_le_sum hper_q)
    _ = (800 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3 / (Real.log w * B ^ 2)) *
          ∑ q ∈ P_hi4, (1 : ℝ) / ((q : ℝ) * pExp w q) := by rw [← Finset.mul_sum]
    _ ≤ (800 * (8 * CM + 8) * cSlab * cOddCont * (k + 1) ^ 3 / (Real.log w * B ^ 2)) * (4 / W4) :=
          mul_le_mul_of_nonneg_left htail (by have := CM_pos; have := cSlab_pos; have := cOddCont_pos; positivity)
    _ = cD4 k / (W4 * Real.log w * B ^ 2) := by unfold cD4; ring

-- Defect 5: Repeated compact-tail bin (e p ≤ L0 and gapOf w G (u.filter (p < ·)) ≤ L0 + 2)
set_option maxHeartbeats 900000 in
lemma defect5_le {w z G k L0 h : ℝ} {lab : ℕ → ℕ} (hw : 4 ≤ w) (hz : 4 ≤ z)
    (hlw_ge : max 4 (cA + 1) ≤ Real.log w)
    (hL0 : 0 ≤ L0) (hh0 : 0 < h) (hh : h ≤ 1 / Real.log w)
    (hB : max 20 (2 * (L0 + 2)) ≤ Real.log z / Real.log w)
    (hlogB : Real.log (Real.log z / Real.log w) ≤ 2 * Real.log w)
    (hG_lo : (19 : ℝ) / 10 * (Real.log z / Real.log w) ≤ G)
    (hG_hi : G ≤ 2 * (Real.log z / Real.log w))
    (hmono : ∀ p ∈ primeSet w z, ∀ q ∈ primeSet w z, p ≤ q → lab p ≤ lab q)
    (hdiff : ∀ p ∈ primeSet w z, ∀ q ∈ primeSet w z, lab p = lab q → |pExp w p - pExp w q| ≤ h) :
    let B := Real.log z / Real.log w
    let M := ⌈10 * Real.log B⌉₊
    let U_mid := ((admTree w z G).filter (fun u => gapOf w G u ≤ k)).filter (fun u => u.card ≤ 2 * M)
    ∑ u ∈ U_mid.filter (fun u => ∃ p ∈ u, pExp w p ≤ L0 ∧ gapOf w G (u.filter (p < ·)) ≤ L0 + 2 ∧
        2 ≤ (u.filter (fun q => lab q = lab p)).card), (prodR u)⁻¹ ≤
      cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2) := by
  intro B M U_mid
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlw : 0 < Real.log w := Real.log_pos hw1
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := (le_max_right _ _).trans hlw_ge
  set Δ := 1 / Real.log w
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ4 : Δ ≤ 1 / 4 := by
    dsimp [Δ]; rw [one_div, inv_le_comm₀ hlw (by norm_num)]; norm_num; exact hlw4
  have hh4 : h ≤ 1 / 4 := hh.trans hΔ4
  have hB20 : 20 ≤ B := (le_max_left _ _).trans hB
  have hB_L0 : 2 * (L0 + 2) ≤ B := (le_max_right _ _).trans hB
  have hBpos : 0 < B := by linarith
  set D5 := U_mid.filter (fun u => ∃ p ∈ u, pExp w p ≤ L0 ∧ gapOf w G (u.filter (p < ·)) ≤ L0 + 2 ∧
    2 ≤ (u.filter (fun q => lab q = lab p)).card)
  let Sp : ℕ → Finset ℕ := fun q => (primeSet w z).filter (fun p => p < q ∧ pExp w q - h ≤ pExp w p)
  let D5qp : ℕ → ℕ → Finset (Finset ℕ) := fun q p =>
    U_mid.filter (fun u => p ∈ u ∧ q ∈ u ∧ u.filter (p < ·) = u.filter (q ≤ ·) ∧
      gapOf w G (u.filter (q ≤ ·)) ≤ L0 + 2 ∧ pExp w q ≤ L0 + 1)
  have hcov : D5 ⊆ (primeSet w z).biUnion (fun q => (Sp q).biUnion (fun p => D5qp q p)) := by
    intro u hu
    obtain ⟨huM, p₀, hp₀u, hp₀L, hgap₀, hcard2⟩ := mem_filter.mp hu
    have huP := mem_powerset.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp huM).1).1).1
    set Sb := u.filter (fun q => lab q = lab p₀)
    have hne1 : Sb.Nonempty := Finset.card_pos.mp (by omega)
    set p₁ := Sb.min' hne1
    have hp₁Sb : p₁ ∈ Sb := Finset.min'_mem Sb hne1
    have hp₁u : p₁ ∈ u := (mem_filter.mp hp₁Sb).1
    have hp₁lab : lab p₁ = lab p₀ := (mem_filter.mp hp₁Sb).2
    have hne2 : (Sb.erase p₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hp₁Sb]; omega
    set q₁ := (Sb.erase p₁).min' hne2
    have hq₁er : q₁ ∈ Sb.erase p₁ := Finset.min'_mem _ hne2
    have hq₁Sb : q₁ ∈ Sb := mem_of_mem_erase hq₁er
    have hq₁u : q₁ ∈ u := (mem_filter.mp hq₁Sb).1
    have hq₁lab : lab q₁ = lab p₀ := (mem_filter.mp hq₁Sb).2
    have hp₁lt : p₁ < q₁ := lt_of_le_of_ne (Finset.min'_le Sb q₁ hq₁Sb) (ne_of_mem_erase hq₁er).symm
    have hfilt_eq : u.filter (p₁ < ·) = u.filter (q₁ ≤ ·) := by
      ext x; simp only [mem_filter]
      constructor
      · rintro ⟨hxu, hp₁x⟩
        refine ⟨hxu, ?_⟩
        by_contra hlt; push Not at hlt
        have hl1 : lab p₁ ≤ lab x := hmono p₁ (huP hp₁u) x (huP hxu) hp₁x.le
        have hl2 : lab x ≤ lab q₁ := hmono x (huP hxu) q₁ (huP hq₁u) hlt.le
        have hlx : lab x = lab p₀ := by omega
        have hx_er : x ∈ Sb.erase p₁ := mem_erase.mpr ⟨hp₁x.ne', mem_filter.mpr ⟨hxu, hlx⟩⟩
        have hq₁le : q₁ ≤ x := Finset.min'_le (Sb.erase p₁) x hx_er
        omega
      · rintro ⟨hxu, hq₁x⟩; exact ⟨hxu, lt_of_lt_of_le hp₁lt hq₁x⟩
    have hsub_gt : u.filter (p₀ < ·) ⊆ u.filter (q₁ ≤ ·) := by
      rw [← hfilt_eq]
      intro x hx
      have hp₁le : p₁ ≤ p₀ := Finset.min'_le Sb p₀ (mem_filter.mpr ⟨hp₀u, rfl⟩)
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1, lt_of_le_of_lt hp₁le (mem_filter.mp hx).2⟩
    have hgap_q₁ : gapOf w G (u.filter (q₁ ≤ ·)) ≤ L0 + 2 := by
      have hsum_le : ∑ x ∈ u.filter (p₀ < ·), pExp w x ≤ ∑ x ∈ u.filter (q₁ ≤ ·), pExp w x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_gt (fun x hx _ => by
          linarith [(mem_primeSet_spec hw1 (huP (mem_filter.mp hx).1)).2.2.2.1])
      unfold gapOf at hgap₀ ⊢; linarith
    have hq₁_L : pExp w q₁ ≤ L0 + 1 := by
      have hd := hdiff q₁ (huP hq₁u) p₀ (huP hp₀u) hq₁lab
      rw [abs_le] at hd; linarith
    have hp₁Sp : p₁ ∈ Sp q₁ := by
      have hd := hdiff p₁ (huP hp₁u) q₁ (huP hq₁u) (hp₁lab.trans hq₁lab.symm)
      rw [abs_le] at hd
      exact mem_filter.mpr ⟨huP hp₁u, hp₁lt, by linarith⟩
    exact mem_biUnion.mpr ⟨q₁, huP hq₁u, mem_biUnion.mpr ⟨p₁, hp₁Sp,
      mem_filter.mpr ⟨huM, hp₁u, hq₁u, hfilt_eq, hgap_q₁, hq₁_L⟩⟩⟩
  have hper_q : ∀ q ∈ primeSet w z, ∑ u ∈ (Sp q).biUnion (fun p => D5qp q p), (prodR u)⁻¹ ≤
      (cSlab / 2) * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2) *
        (1 / ((q : ℝ) * pExp w q)) := by
    intro q hq
    have hqs := mem_primeSet_spec hw1 hq
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqs.1.pos
    have hy1 : 1 < pExp w q := hqs.2.2.2.1
    have hper_qp : ∀ p ∈ Sp q, ∑ u ∈ D5qp q p, (prodR u)⁻¹ ≤
        (p : ℝ)⁻¹ * ((cSlab / 2) / B ^ 2 * (1 / ((q : ℝ) * pExp w q)) * ((L0 + 3) ^ 3 / 3) * (3 * (L0 + 1))) := by
      intro p hp
      obtain ⟨hpP, hpq, _⟩ := mem_filter.mp hp
      have hps := mem_primeSet_spec hw1 hpP
      by_cases hqL : L0 + 1 < pExp w q
      · have hemp : D5qp q p = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu; linarith [(mem_filter.mp hu).2.2.2.2.2]
        rw [hemp, Finset.sum_empty]; have := cSlab_pos; positivity
      · push Not at hqL
        let A5 := (admTree w z G).filter (fun v => 2 ≤ v.card ∧ v.card ≤ 2 * M ∧
          (∃ hne : v.Nonempty, v.min' hne = q) ∧ 2 - Δ < gapOf w G v ∧ gapOf w G v ≤ L0 + 2)
        have hsum := sum_prod_split_insert_le p hps.1.pos (D5qp q p)
          (fun u => u.filter (q ≤ ·)) (fun u => u.filter (· < p))
          (fun u hu => by
            obtain ⟨_, hpu, _, hfeq, _, _⟩ := mem_filter.mp hu
            refine ⟨?_, ?_, ?_, ?_⟩
            · ext x; simp only [mem_insert, mem_union, mem_filter]
              constructor
              · rintro (rfl | ⟨hxu, _⟩ | ⟨hxu, _⟩) <;> assumption
              · intro hxu
                rcases lt_trichotomy x p with hlt | rfl | hgt
                · exact Or.inr (Or.inr ⟨hxu, hlt⟩)
                · exact Or.inl rfl
                · exact Or.inr (Or.inl (mem_filter.mp (hfeq ▸ mem_filter.mpr ⟨hxu, hgt⟩)))
            · intro h; have := (mem_filter.mp h).2; omega
            · intro h; have := (mem_filter.mp h).2; omega
            · rw [Finset.disjoint_left]; intro x h1 h2
              have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)
          A5 (fun _ => (primeSet w (w ^ (L0 + 1))).powerset)
          (fun u hu => by
            obtain ⟨huM, _, hqu, _, hgap_q, _⟩ := mem_filter.mp hu
            have huT := (mem_filter.mp (mem_filter.mp huM).1).1
            set v := u.filter (q ≤ ·)
            have hv_adm : v ∈ admTree w z G := admTree_upper_segment huT (Finset.filter_subset _ _)
              (fun a ha b hbu hab => mem_filter.mpr ⟨hbu, (mem_filter.mp ha).2.trans hab⟩)
            have hqv : q ∈ v := mem_filter.mpr ⟨hqu, le_refl q⟩
            have hne : v.Nonempty := ⟨q, hqv⟩
            have hmin : v.min' hne = q := le_antisymm (Finset.min'_le v q hqv)
              (Finset.le_min' v hne q (fun x hx => (mem_filter.mp hx).2))
            have h2c : 2 ≤ v.card := card_ge_two_of_gap_le hw1 hBpos.le hG_lo (by linarith)
              (mem_powerset.mp (mem_filter.mp hv_adm).1) hgap_q
            have hMc : v.card ≤ 2 * M := (Finset.card_filter_le _ _).trans (mem_filter.mp huM).2
            have hgap2 := admTree_gap_ge_two hw1 hB20 hG_lo hv_adm
            exact mem_filter.mpr ⟨hv_adm, h2c, hMc, ⟨hne, hmin⟩, by linarith, hgap_q⟩)
          (fun u hu => by
            obtain ⟨huM, _, _, _, _, _⟩ := mem_filter.mp hu
            have huP := mem_powerset.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp huM).1).1).1
            refine mem_powerset.mpr (fun b hb => ?_)
            have hbP := huP (mem_filter.mp hb).1
            have hbs := mem_primeSet_spec hw1 hbP
            have hbp : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbs.1.pos
            have hbe : pExp w b ≤ L0 + 1 :=
              (div_le_div_of_nonneg_right (Real.log_le_log hbp (by exact_mod_cast ((mem_filter.mp hb).2.trans hpq).le)) hlw.le).trans hqL
            have hpow : (b : ℝ) ≤ w ^ (L0 + 1) := by
              have h1 : Real.log (b : ℝ) ≤ (L0 + 1) * Real.log w := (div_le_iff₀ hlw).mp hbe
              have h2 := Real.exp_le_exp.mpr h1
              rwa [Real.exp_log hbp, mul_comm, ← Real.rpow_def_of_pos hw0] at h2
            unfold primeSet; rw [mem_filter, mem_Icc]
            exact ⟨⟨(mem_Icc.mp (mem_filter.mp hbP).1).1, (Nat.le_floor_iff (by positivity)).mpr hpow⟩, hbs.1⟩)
        refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have heul := euler_powerset_le hw hlw_cA (by linarith : 1 ≤ L0 + 1) _ Subset.rfl
        have hwslab := prefix_weighted_slab_le hw hz0 hlw_ge hB20 hlogB hG_lo hG_hi
          (le_refl (2 - Δ)) (by linarith : 2 - Δ ≤ L0 + 2) q hq A5 Subset.rfl
          (fun _ => ∑ w' ∈ (primeSet w (w ^ (L0 + 1))).powerset, (prodR w')⁻¹)
          (fun _ => 3 * (L0 + 1))
          (fun _ _ => Finset.sum_nonneg (fun _ _ => by unfold prodR; positivity))
          (fun _ _ => heul) (fun _ _ => by linarith) (fun _ _ _ _ => le_rfl)
        refine hwslab.trans ?_
        rw [← Finset.sum_mul, sum_cubicQ_range]
        set N5 := ⌈((L0 + 2) - (2 - Δ)) / Δ⌉₊
        have hN5 : (2 - Δ) + (N5 : ℝ) * Δ ≤ L0 + 3 := by
          have hceil := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ (L0 + 2) - (2 - Δ)) hΔpos.le)
          have hmul := mul_le_mul_of_nonneg_right hceil.le hΔpos.le
          have hcancel : ((L0 + 2) - (2 - Δ)) / Δ * Δ = (L0 + 2) - (2 - Δ) := div_mul_cancel₀ _ hΔpos.ne'
          linarith [show (((L0 + 2) - (2 - Δ)) / Δ + 1) * Δ = ((L0 + 2) - (2 - Δ)) / Δ * Δ + Δ by ring]
        have hpow3 : ((2 - Δ) + (N5 : ℝ) * Δ) ^ 3 ≤ (L0 + 3) ^ 3 :=
          pow_le_pow_left₀ (by linarith [mul_nonneg (Nat.cast_nonneg N5) hΔpos.le]) hN5 3
        have hlow3 : 0 ≤ (2 - Δ) ^ 3 := pow_nonneg (by linarith) 3
        have hq3 : (((2 - Δ) + (N5 : ℝ) * Δ) ^ 3 - (2 - Δ) ^ 3) / 3 ≤ (L0 + 3) ^ 3 / 3 := by linarith
        have hmul1 := mul_le_mul_of_nonneg_right hq3 (by linarith : 0 ≤ 3 * (L0 + 1))
        have hmul2 := mul_le_mul_of_nonneg_left hmul1
          (by have := cSlab_pos; positivity : 0 ≤ (cSlab / 2) / B ^ 2 * (1 / ((q : ℝ) * pExp w q)))
        linarith only [hmul2,
          show (cSlab / 2) / B ^ 2 * (1 / ((q : ℝ) * pExp w q)) * ((L0 + 3) ^ 3 / 3 * (3 * (L0 + 1))) =
            (cSlab / 2) / B ^ 2 * (1 / ((q : ℝ) * pExp w q)) * ((L0 + 3) ^ 3 / 3) * (3 * (L0 + 1)) by ring]
    have hsb := same_bin_sum_le hw hlw4 hh0 hh hq
    have hsb_1 : (8 * CM + 8) / (pExp w q * Real.log w) ≤ (8 * CM + 8) / Real.log w := by
      apply div_le_div_of_nonneg_left (by have := CM_pos; positivity) hlw
      nlinarith
    have h2 : ∑ u ∈ (Sp q).biUnion (fun p => D5qp q p), (prodR u)⁻¹ ≤
        ∑ p ∈ Sp q, (p : ℝ)⁻¹ * ((cSlab / 2) / B ^ 2 * (1 / ((q : ℝ) * pExp w q)) * ((L0 + 3) ^ 3 / 3) * (3 * (L0 + 1))) :=
      (sum_biUnion_le_of_nonneg (s := Sp q) (t := fun p => D5qp q p)
        (fun _ => by unfold prodR; positivity)).trans (Finset.sum_le_sum hper_qp)
    rw [← Finset.sum_mul] at h2
    refine (h2.trans (mul_le_mul_of_nonneg_right (hsb.trans hsb_1)
      (by have := cSlab_pos; positivity))).trans (le_of_eq ?_)
    ring
  have h1 : ∑ u ∈ D5, (prodR u)⁻¹ ≤ ∑ q ∈ primeSet w z, ∑ u ∈ (Sp q).biUnion (fun p => D5qp q p), (prodR u)⁻¹ :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by unfold prodR; positivity)).trans
      (sum_biUnion_le_of_nonneg (fun _ => by unfold prodR; positivity))
  calc ∑ u ∈ D5, (prodR u)⁻¹
      ≤ ∑ q ∈ primeSet w z, (cSlab / 2) * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2) *
          (1 / ((q : ℝ) * pExp w q)) := h1.trans (Finset.sum_le_sum hper_q)
    _ = ((cSlab / 2) * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2)) *
          ∑ q ∈ primeSet w z, (1 : ℝ) / ((q : ℝ) * pExp w q) := by rw [← Finset.mul_sum]
    _ ≤ ((cSlab / 2) * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2)) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_p_mul_e_primeSet_le hw hlw_cA (by linarith) _ Subset.rfl)
            (by have := cSlab_pos; have := CM_pos; positivity)
    _ = cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2) := by ring

lemma log_le_rpow_div_self {L p : ℝ} (hL : 0 < L) (hp : 0 < p) :
    Real.log L ≤ L ^ p / p := by
  have h1 : Real.log (L ^ p) ≤ L ^ p - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL p)
  rw [Real.log_rpow hL] at h1
  rw [le_div_iff₀ hp]
  linarith

lemma prime_interval_eq (a b : ℕ) : Nat.primesLE b \ Nat.primesLE a =
    (Finset.Icc (a + 1) b).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
  by_cases hp : p.Prime <;> simp [hp]
  omega

lemma lab_interval_bounds {w z x : ℝ} (hw : 1 < w) (hwz : w < z) (hx : 0 < x) :
    let M := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
    let δl := Real.log (z / w) / (M : ℝ)
    let lab := fun p : ℕ => min (M - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
    ∀ p ∈ primeSet w z,
      (lab p : ℝ) * δl < Real.log ((p : ℝ) / w) ∧ Real.log ((p : ℝ) / w) ≤ ((lab p : ℝ) + 1) * δl := by
  intro M δl lab p hp
  have hw0 : 0 < w := by linarith
  have hz0 : 0 < z := by linarith
  have hlogzw : 0 < Real.log (z / w) := Real.log_pos ((one_lt_div hw0).mpr hwz)
  have hlog1x : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (div_pos hlogzw hlog1x)
  have hMr_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hδl_pos : 0 < δl := div_pos hlogzw hMr_pos
  have hps := mem_primeSet_spec hw hp
  have h1 : 1 < (p : ℝ) / w := (one_lt_div hw0).mpr hps.2.1
  have h2 : (p : ℝ) / w ≤ z / w := div_le_div_of_nonneg_right hps.2.2.1 hw0.le
  have hlp : 0 < Real.log ((p : ℝ) / w) := Real.log_pos h1
  have hlp_le : Real.log ((p : ℝ) / w) ≤ Real.log (z / w) := Real.log_le_log (by linarith) h2
  have hratio_pos : 0 < Real.log ((p : ℝ) / w) / δl := div_pos hlp hδl_pos
  have hratio_le : Real.log ((p : ℝ) / w) / δl ≤ (M : ℝ) := by
    rw [div_le_iff₀ hδl_pos]
    have hMδ : (M : ℝ) * δl = Real.log (z / w) := by dsimp [δl]; field_simp [hMr_pos.ne']
    linarith
  set c : ℕ := ⌈Real.log ((p : ℝ) / w) / δl⌉₊
  have hc_pos : 1 ≤ c := Nat.ceil_pos.mpr hratio_pos
  have hc_le : c ≤ M := Nat.ceil_le.mpr hratio_le
  have hlab_eq : lab p = c - 1 := Nat.min_eq_right (by omega)
  have hlo : (c - 1 : ℝ) < Real.log ((p : ℝ) / w) / δl := by
    have := Nat.ceil_lt_add_one hratio_pos.le; dsimp only [c]; linarith
  have hhi : Real.log ((p : ℝ) / w) / δl ≤ (c : ℝ) := Nat.le_ceil _
  have hcast : (lab p : ℝ) = (c : ℝ) - 1 := by rw [hlab_eq, Nat.cast_sub hc_pos, Nat.cast_one]
  rw [hcast]
  constructor
  · exact (lt_div_iff₀ hδl_pos).mp hlo
  · have : (c : ℝ) - 1 + 1 = (c : ℝ) := by ring
    rw [this]; exact (div_le_iff₀ hδl_pos).mp hhi

set_option maxHeartbeats 1200000 in
theorem geometric_regularity_H1 :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k δ hk3 hδ0
  let c : ℝ := 21
  let r₀ : ℝ := max 100 (8 * k)
  let Cα : ℝ := (800 + 1620 * 96) * cSlab * cOddCont * (k + 1) ^ 3
  have hCα_pos : 0 < Cα := by dsimp [Cα]; have := cSlab_pos; have := cOddCont_pos; positivity
  let α : ℝ := min (1 / 40000) ((δ / (10 * Cα)) ^ 2 / 2)
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_40000 : α ≤ 1 / 40000 := min_le_left _ _
  have hα_400 : α ≤ 1 / 400 := hα_40000.trans (by norm_num)
  have hsqα_le : Real.sqrt (2 * α) ≤ δ / (10 * Cα) := by
    have h1 : 2 * α ≤ (δ / (10 * Cα)) ^ 2 := by
      have := min_le_right (1 / 40000 : ℝ) ((δ / (10 * Cα)) ^ 2 / 2); linarith
    calc Real.sqrt (2 * α) ≤ Real.sqrt ((δ / (10 * Cα)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = δ / (10 * Cα) := Real.sqrt_sq (by positivity)
  let x₁ : ℝ := min (1 / (800 * c)) (δ / (10 * cSlab * cD3 k * (20 * c)))
  have hx₁_pos : 0 < x₁ := lt_min (by dsimp [c]; norm_num) (by
    dsimp [c]; have := cSlab_pos; have := cD3_pos hk3; positivity)
  have hx₁_800 : 800 * c * x₁ ≤ 1 := by
    have h1 : x₁ ≤ 1 / (800 * c) := min_le_left _ _
    dsimp [c] at h1 ⊢; linarith
  have hx₁_le1 : x₁ ≤ 1 := by dsimp [c] at hx₁_800; linarith
  refine ⟨c, α, x₁, by dsimp [c]; norm_num, hα_pos, hα_400, hx₁_pos, hx₁_le1, hx₁_800, ?_⟩
  intro L0 hL0 x hx0 hxx₁
  -- Choose asymptotic threshold L₀_th so all 5 defect bounds are ≤ δ / 5!
  let logW_req : ℝ := max (max 4 (max (cA + 1) (16 * cStepT)))
    (max (20 * cSlab * cD3 k / δ)
      (max (5 * cD4 k / δ) (5 * cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / δ)))
  let W₀ : ℝ := max (max 16 (r₀ ^ 4)) (Real.exp logW_req)
  let B₀ : ℝ := max (max 200 (2 * (L0 + 2)))
    (max (max (10 / α) (r₀ / Real.sqrt (2 * α)))
      (max (10 / δ) (4000 * cSlab * r₀ * (r₀ + 1) ^ 3 / δ)))
  let L₀ : ℝ := max (max 16 ((64 : ℝ) ^ 12)) (max ((64 * W₀) ^ 2) ((2 * B₀) ^ 2))
  rw [Filter.eventually_atTop]
  refine ⟨Real.exp L₀, fun z hz => ?_⟩
  dsimp only
  set L : ℝ := Real.log z
  set Y : ℕ := ⌊z ^ 2 / L ^ 2⌋₊
  set w : ℝ := L / (Real.log L) ^ 2
  set B : ℝ := L / Real.log w
  set Q : Finset ℕ := Nat.primesLE ⌊w⌋₊
  set P : Finset ℕ := Nat.primesLE ⌊z⌋₊ \ Q
  set D : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (p : ℝ)
  set g : Finset ℕ → ℝ := fun s => Real.log ((Y : ℝ) / D s) / Real.log w + 2 - 1 / 100
  set e : ℕ → ℝ := fun p => Real.log (p : ℝ) / Real.log w
  set T : Finset (Finset ℕ) := P.powerset.filter fun s => ∀ p ∈ s,
    Even (s.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) ≤ g (s.filter (p ≤ ·))
  set M_bin : ℕ := ⌈Real.log (z / w) / Real.log (1 + x)⌉₊
  set δl : ℝ := Real.log (z / w) / (M_bin : ℝ)
  set lab : ℕ → ℕ := fun p => min (M_bin - 1) (⌈Real.log ((p : ℝ) / w) / δl⌉₊ - 1)
  set Reg : Finset (Finset ℕ) := T.filter fun u => g u ≤ k ∧ (u.card : ℝ) ≤ c * Real.log B ∧
    (∀ p ∈ u, Even (u.filter (p ≤ ·)).card → max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·))) ∧
    (∃ p ∈ u, z ^ α ≤ w * Real.exp ((lab p : ℝ) * δl) ∧ w * Real.exp ((lab p : ℝ) * δl) ≤ z ^ ((1 : ℝ) / 100)) ∧
    (∀ p ∈ u, (w ^ ((1 : ℝ) / 4) ≤ e p ∨ (e p ≤ L0 ∧ g (u.filter (p < ·)) ≤ L0 + 2)) →
      (u.filter (fun q => lab q = lab p)).card = 1)
  -- Establish all asymptotic parameter inequalities from `Real.exp L₀ ≤ z`.
  have hL_ge : L₀ ≤ L := by
    have h1 := Real.log_le_log (Real.exp_pos L₀) hz; rwa [Real.log_exp] at h1
  have hL16 : 16 ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge
  have hL64 : (64 : ℝ) ^ 12 ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hLW0 : (64 * W₀) ^ 2 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge
  have hLB0 : (2 * B₀) ^ 2 ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_ge
  have hL_pos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.exp_pos L₀) hz
  have hz_ge_poly : 2 * L ^ 2 ≤ z := by
    have hsum := Real.sum_le_exp_of_nonneg hL_pos.le 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    rw [Real.exp_log hz_pos] at hsum
    have hL3 : 2 * L ^ 2 ≤ L ^ 3 / 6 := by nlinarith
    have hnn : 0 ≤ 1 + L + L ^ 2 / 2 := by positivity
    linarith
  have hz4 : 4 ≤ z := by nlinarith
  have hz2L2_ge2 : 2 ≤ z ^ 2 / L ^ 2 := by rw [le_div_iff₀ (sq_pos_of_pos hL_pos)]; nlinarith
  have hY_lo : (1 / 2 : ℝ) * (z ^ 2 / L ^ 2) ≤ (Y : ℝ) := by
    have h1 : z ^ 2 / L ^ 2 - 1 < (Y : ℝ) := Nat.sub_one_lt_floor _; linarith
  have hY_hi : (Y : ℝ) ≤ z ^ 2 / L ^ 2 := Nat.floor_le (by positivity)
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have h1 : Real.exp 1 ≤ L := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlogL_pos : 0 < Real.log L := by linarith
  have hlogL_le_rpow8 : Real.log L ≤ 8 * L ^ ((1 : ℝ) / 8) := by
    have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 8)
    linarith [show L ^ ((1 : ℝ) / 8) / ((1 : ℝ) / 8) = 8 * L ^ ((1 : ℝ) / 8) by ring]
  have hw_ge_rpow : L ^ ((3 : ℝ) / 4) / 64 ≤ w := by
    dsimp [w]
    have hsq : (Real.log L) ^ 2 ≤ 64 * L ^ ((1 : ℝ) / 4) := by
      have h1 := pow_le_pow_left₀ hlogL_pos.le hlogL_le_rpow8 2
      have h2 : (8 * L ^ ((1 : ℝ) / 8)) ^ 2 = 64 * (L ^ ((1 : ℝ) / 8)) ^ 2 := by ring
      have h3 : (L ^ ((1 : ℝ) / 8)) ^ 2 = L ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]; congr 1; norm_num
      linarith
    rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hlogL_pos)]
    have hmul : L ^ ((3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have hstep := mul_le_mul_of_nonneg_left hsq (Real.rpow_pos_of_pos hL_pos ((3 : ℝ) / 4)).le
    nlinarith
  have hW0_pos : 0 < W₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  have hw_ge_W0 : W₀ ≤ w := by
    have h1 : 64 * W₀ ≤ L ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc 64 * W₀ = Real.sqrt ((64 * W₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLW0
    have h2 : L ^ ((1 : ℝ) / 2) ≤ L ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  have hw16 : 16 ≤ w := ((le_max_left _ _).trans (le_max_left _ _)).trans hw_ge_W0
  have hw4 : 4 ≤ w := by linarith
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hw_r0 : r₀ ≤ w ^ ((1 : ℝ) / 4) := by
    have h1 : r₀ ^ 4 ≤ w := ((le_max_right _ _).trans (le_max_left _ _)).trans hw_ge_W0
    have h2 : (r₀ ^ 4) ^ ((1 : ℝ) / 4) ≤ w ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have h3 : (r₀ ^ 4) ^ ((1 : ℝ) / 4) = r₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by dsimp [r₀]; linarith [le_max_left (100 : ℝ) (8 * k)])]
      norm_num
    linarith
  have hlw_req : logW_req ≤ Real.log w := by
    have h1 : Real.exp logW_req ≤ w := (le_max_right _ _).trans hw_ge_W0
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hlw_ge : max 4 (max (cA + 1) (16 * cStepT)) ≤ Real.log w := (le_max_left _ _).trans hlw_req
  have hlw4 : 4 ≤ Real.log w := (le_max_left _ _).trans hlw_ge
  have hlw_cA : cA + 1 ≤ Real.log w := ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_ge
  have hlw_base : max 4 (cA + 1) ≤ Real.log w := max_le hlw4 hlw_cA
  have hlw_pos : 0 < Real.log w := Real.log_pos hw1
  have hw_le_L : w ≤ L := div_le_self hL_pos.le (by nlinarith)
  have hw_lt_z : w < z := by nlinarith
  have hlw_le_logL : Real.log w ≤ Real.log L := Real.log_le_log hw0 hw_le_L
  have htwothirds_logL : (2 / 3 : ℝ) * Real.log L ≤ Real.log w := by
    have h1 : Real.log (L ^ ((3 : ℝ) / 4) / 64) ≤ Real.log w := Real.log_le_log (by positivity) hw_ge_rpow
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL_pos] at h1
    have h2 : 12 * Real.log 64 ≤ Real.log L := by
      have := Real.log_le_log (by positivity) hL64
      rw [Real.log_pow] at this; push_cast at this; linarith
    linarith
  have hB0_pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  have hB_ge_B0 : B₀ ≤ B := by
    have hlogL_le_half : Real.log L ≤ 2 * L ^ ((1 : ℝ) / 2) := by
      have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
      linarith [show L ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * L ^ ((1 : ℝ) / 2) by ring]
    have h1 : 2 * B₀ ≤ L ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      calc 2 * B₀ = Real.sqrt ((2 * B₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hLB0
    dsimp [B]; rw [le_div_iff₀ hlw_pos]
    have hsq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by rw [← Real.rpow_add hL_pos]; norm_num
    have h2 : B₀ * Real.log w ≤ B₀ * (2 * L ^ ((1 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (hlw_le_logL.trans hlogL_le_half) hB0_pos.le
    nlinarith [Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 2)]
  have hB200 : 200 ≤ B := ((le_max_left _ _).trans (le_max_left _ _)).trans hB_ge_B0
  have hB20 : 20 ≤ B := by linarith
  have hBpos : 0 < B := by linarith
  have hB_le_L : B ≤ L := div_le_self hL_pos.le (by linarith)
  have hlog2B : Real.log (2 * B) ≤ 2 * Real.log w := by
    rw [Real.log_mul (by norm_num) hBpos.ne']
    have hlog2 : Real.log 2 ≤ 2 := by
      have h2e : (2 : ℝ) ≤ Real.exp 2 := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [hsq]; nlinarith
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) h2e
    have hlogBL : Real.log B ≤ Real.log L := Real.log_le_log hBpos hB_le_L
    linarith
  have hlogB : Real.log B ≤ 2 * Real.log w := (Real.log_le_log hBpos (by linarith : B ≤ 2 * B)).trans hlog2B
  have hw4_le_B : w ^ ((1 : ℝ) / 4) ≤ B := by
    have h1 : w ^ ((1 : ℝ) / 4) ≤ L ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hw0.le hw_le_L (by norm_num)
    have hlogL_half : Real.log L ≤ 2 * L ^ ((1 : ℝ) / 2) := by
      have h := log_le_rpow_div_self hL_pos (by norm_num : (0 : ℝ) < 1 / 2)
      linarith [show L ^ ((1 : ℝ) / 2) / ((1 : ℝ) / 2) = 2 * L ^ ((1 : ℝ) / 2) by ring]
    have h2 : L ^ ((1 : ℝ) / 4) ≤ B := by
      dsimp [B]; rw [le_div_iff₀ hlw_pos]
      have hL14_ge2 : 2 ≤ L ^ ((1 : ℝ) / 4) := by
        have h16 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← h16]; exact Real.rpow_le_rpow (by norm_num) hL16 (by norm_num)
      have hmul : L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 4) = L := by
        rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; norm_num
      have hstep1 : L ^ ((1 : ℝ) / 4) * Real.log w ≤ L ^ ((1 : ℝ) / 4) * (2 * L ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hlw_le_logL.trans hlogL_half) (Real.rpow_pos_of_pos hL_pos _).le
      have hstep2 : L ^ ((1 : ℝ) / 4) * (2 * L ^ ((1 : ℝ) / 2)) ≤ L ^ ((1 : ℝ) / 4) * (L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL14_ge2 (Real.rpow_pos_of_pos hL_pos _).le)
          (Real.rpow_pos_of_pos hL_pos _).le
      have hmul' : L ^ ((1 : ℝ) / 4) * (L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2)) = L := by
        linarith only [hmul, show L ^ ((1 : ℝ) / 4) * (L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2)) =
          L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 4) by ring]
      linarith only [hstep1, hstep2, hmul']
    exact h1.trans h2
  -- Define G and verify (19/10)*B ≤ G ≤ 2*B
  set G : ℝ := Real.log (Y : ℝ) / Real.log w + 2 - 1 / 100
  have hG_hi : G ≤ 2 * B := by
    have h1 := Real.log_le_log hY_pos hY_hi
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log (Y : ℝ) / Real.log w ≤ 2 * B - 2 * (Real.log L / Real.log w) := by
      rw [show 2 * B - 2 * (Real.log L / Real.log w) = (2 * L - 2 * Real.log L) / Real.log w by dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h1 hlw_pos.le
    have h3 : 1 ≤ Real.log L / Real.log w := (one_le_div hlw_pos).mpr hlw_le_logL
    dsimp [G]; linarith
  have hG_lo : (19 : ℝ) / 10 * B ≤ G := by
    have h1 := Real.log_le_log (by positivity) hY_lo
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have hlog2_le : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) (by linarith)
    have h2 : 2 * L - 3 * Real.log L ≤ Real.log (Y : ℝ) := by linarith
    have h3 : 2 * B - 3 * (Real.log L / Real.log w) ≤ Real.log (Y : ℝ) / Real.log w := by
      rw [show 2 * B - 3 * (Real.log L / Real.log w) = (2 * L - 3 * Real.log L) / Real.log w by dsimp [B]; ring]
      exact div_le_div_of_nonneg_right h2 hlw_pos.le
    have h4 : Real.log L / Real.log w ≤ 2 := by rw [div_le_iff₀ hlw_pos]; linarith
    dsimp [G]; linarith
  -- Match P = primeSet w z, g = gapOf w G, T = admTree w z G
  have hP_eq : P = primeSet w z := prime_interval_eq ⌊w⌋₊ ⌊z⌋₊
  have hg_eq : ∀ d ⊆ P, g d = gapOf w G d := by
    intro d hd
    have hdp : ∀ p ∈ d, p.Prime := fun p hp => (mem_filter.mp (hP_eq ▸ hd hp)).2
    have hD_pos : 0 < D d := Finset.prod_pos fun p hp => by exact_mod_cast (hdp p hp).pos
    have hlogD : Real.log (D d) = ∑ p ∈ d, Real.log (p : ℝ) := by
      dsimp [D]; exact Real.log_prod fun p hp => by exact_mod_cast (hdp p hp).pos.ne'
    dsimp [g, G]; unfold gapOf pExp
    rw [Real.log_div hY_pos.ne' hD_pos.ne', hlogD, sub_div, Finset.sum_div]; ring
  have hT_eq : T = admTree w z G := by
    ext d
    simp only [T, admTree, hP_eq, mem_filter, mem_powerset]
    refine and_congr_right fun hd => ?_
    refine forall₂_congr fun p _ => ?_
    have hAsub : d.filter (p ≤ ·) ⊆ P := by rw [hP_eq]; exact (Finset.filter_subset _ _).trans hd
    rw [hg_eq _ hAsub]; rfl
  -- Obtain lab monotonicity and bounds from frozen reduction + lab_interval_bounds
  obtain ⟨hδl_pos, hδl_le_x, hlab_mono_P, hlab_diff_P⟩ :=
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.lab_mono_and_bound
      hw1 hw_lt_z hx0
  have hlab_mono : ∀ p ∈ primeSet w z, ∀ q ∈ primeSet w z, p ≤ q → lab p ≤ lab q := fun p hp q hq hpq =>
    hlab_mono_P p (by rwa [← hP_eq] at hp) q (by rwa [← hP_eq] at hq) hpq
  set h_bin := δl / Real.log w
  have hh0 : 0 < h_bin := div_pos hδl_pos hlw_pos
  have hh_le : h_bin ≤ 1 / Real.log w := div_le_div_of_nonneg_right (hδl_le_x.trans (hxx₁.trans hx₁_le1)) hlw_pos.le
  have hlab_diff : ∀ p ∈ primeSet w z, ∀ q ∈ primeSet w z, lab p = lab q → |pExp w p - pExp w q| ≤ h_bin := by
    intro p hp q hq heq
    have hd := hlab_diff_P p (by rwa [← hP_eq] at hp) q (by rwa [← hP_eq] at hq) heq
    unfold pExp h_bin
    rw [← sub_div, abs_div, abs_of_pos hlw_pos]
    exact div_le_div_of_nonneg_right hd hlw_pos.le
  have hlab_int := lab_interval_bounds hw1 hw_lt_z hx0
  -- Define the 5 defect sets inside admTree w z G and show `(T.filter (g ≤ k)) \ Reg` is covered by them
  set M_c := ⌈10 * Real.log B⌉₊
  set U := (admTree w z G).filter (fun u => gapOf w G u ≤ k)
  set U_mid := U.filter (fun u => u.card ≤ 2 * M_c)
  set η := 20 * c * x
  set D1 := U.filter (fun u => 2 * M_c < u.card)
  set D2 := U_mid.filter (fun u => ∀ p ∈ u, pExp w p < 2 * α * B ∨ B / 200 < pExp w p)
  set D3 := U_mid.filter (fun u => ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
    gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η)
  set D4 := U_mid.filter (fun u => ∃ p ∈ u, w ^ ((1 : ℝ) / 4) ≤ pExp w p ∧
    2 ≤ (u.filter (fun q => lab q = lab p)).card)
  set D5 := U_mid.filter (fun u => ∃ p ∈ u, pExp w p ≤ L0 ∧ gapOf w G (u.filter (p < ·)) ≤ L0 + 2 ∧
    2 ≤ (u.filter (fun q => lab q = lab p)).card)
  have h2Mc_le_c : (2 * M_c : ℝ) ≤ c * Real.log B := by
    have hlogB_ge2 : 2 ≤ Real.log B := by
      have he2 : Real.exp 2 ≤ 20 := by
        have h1 : Real.exp 1 < 3 := by linarith only [Real.exp_one_lt_d9]
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [h1, h2, Real.exp_pos 1]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (he2.trans hB20)
    have hM_lt := Nat.ceil_lt_add_one (show 0 ≤ 10 * Real.log B by linarith only [hlogB_ge2])
    dsimp [c, M_c]; linarith only [hlogB_ge2, hM_lt]
  have hB_α : 20 ≤ 2 * α * B := by
    have h1 : 10 / α ≤ B := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hB_ge_B0
    have h2 := (div_le_iff₀ hα_pos).mp h1
    linarith only [h2]
  have hB_sq : r₀ ≤ Real.sqrt (2 * α) * B := by
    have h1 : r₀ / Real.sqrt (2 * α) ≤ B :=
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hB_ge_B0
    have h2 := (div_le_iff₀ (Real.sqrt_pos.mpr (by linarith only [hα_pos]))).mp h1
    rw [mul_comm]; exact h2
  have hcov_all : (T.filter (fun u => g u ≤ k)) \ Reg ⊆ D1 ∪ (D2 ∪ (D3 ∪ (D4 ∪ D5))) := by
    intro u hu
    obtain ⟨huF, huNR⟩ := mem_sdiff.mp hu
    obtain ⟨huT, hugk⟩ := mem_filter.mp huF
    have huP : u ⊆ P := mem_powerset.mp (mem_filter.mp huT).1
    have huU : u ∈ U := mem_filter.mpr ⟨hT_eq ▸ huT, (hg_eq u huP) ▸ hugk⟩
    by_cases hcard : 2 * M_c < u.card
    · exact mem_union_left _ (mem_filter.mpr ⟨huU, hcard⟩)
    · push Not at hcard
      have huMid : u ∈ U_mid := mem_filter.mpr ⟨huU, hcard⟩
      refine mem_union_right _ ?_
      have hcard_c : (u.card : ℝ) ≤ c * Real.log B := by
        have hcast : (u.card : ℝ) ≤ (2 * M_c : ℝ) := by exact_mod_cast hcard
        linarith only [hcast, h2Mc_le_c]
      by_cases h2 : ∀ p ∈ u, pExp w p < 2 * α * B ∨ B / 200 < pExp w p
      · exact mem_union_left _ (mem_filter.mpr ⟨huMid, h2⟩)
      · refine mem_union_right _ ?_
        push Not at h2
        obtain ⟨p_mid, hp_mid_u, hpm_lo, hpm_hi⟩ := h2
        have hband : ∃ p ∈ u, z ^ α ≤ w * Real.exp ((lab p : ℝ) * δl) ∧
            w * Real.exp ((lab p : ℝ) * δl) ≤ z ^ ((1 : ℝ) / 100) := by
          refine ⟨p_mid, hp_mid_u, ?_, ?_⟩
          · have hpP : p_mid ∈ primeSet w z := hP_eq ▸ huP hp_mid_u
            have hp_pos : (0 : ℝ) < (p_mid : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hpP).1.pos
            have hint : Real.log ((p_mid : ℝ) / w) ≤ ((lab p_mid : ℝ) + 1) * δl := (hlab_int p_mid hpP).2
            rw [Real.log_div hp_pos.ne' hw0.ne'] at hint
            have hBL : B * Real.log w = L := div_mul_cancel₀ L hlw_pos.ne'
            have hlog_p : 2 * α * L ≤ Real.log (p_mid : ℝ) := by
              have h1 : (2 * α * B) * Real.log w ≤ Real.log (p_mid : ℝ) := (le_div_iff₀ hlw_pos).mp hpm_lo
              have h2 : (2 * α * B) * Real.log w = 2 * α * L := by rw [mul_assoc, hBL]
              linarith only [h1, h2]
            have hαL1 : 1 ≤ α * L := by
              have h2 : (2 * α * B) * Real.log w = 2 * α * L := by rw [mul_assoc, hBL]
              nlinarith only [h2, hB_α, hlw4]
            have hlog_ge : α * L ≤ Real.log (w * Real.exp ((lab p_mid : ℝ) * δl)) := by
              rw [Real.log_mul hw0.ne' (Real.exp_pos _).ne', Real.log_exp]
              have hδl1 : δl ≤ 1 := hδl_le_x.trans (hxx₁.trans hx₁_le1)
              linarith only [hint, hlog_p, hαL1, hδl1]
            calc z ^ α = Real.exp (α * L) := by rw [Real.rpow_def_of_pos hz_pos, mul_comm]
              _ ≤ Real.exp (Real.log (w * Real.exp ((lab p_mid : ℝ) * δl))) := Real.exp_le_exp.mpr hlog_ge
              _ = w * Real.exp ((lab p_mid : ℝ) * δl) := Real.exp_log (by positivity)
          · have hpP : p_mid ∈ primeSet w z := hP_eq ▸ huP hp_mid_u
            have hp_pos : (0 : ℝ) < (p_mid : ℝ) := by exact_mod_cast (mem_primeSet_spec hw1 hpP).1.pos
            have hint : (lab p_mid : ℝ) * δl < Real.log ((p_mid : ℝ) / w) := (hlab_int p_mid hpP).1
            rw [Real.log_div hp_pos.ne' hw0.ne'] at hint
            have hBL : B * Real.log w = L := div_mul_cancel₀ L hlw_pos.ne'
            have hlog_p : Real.log (p_mid : ℝ) ≤ (1 / 100 : ℝ) * L := by
              have h1 : Real.log (p_mid : ℝ) ≤ (B / 200) * Real.log w := (div_le_iff₀ hlw_pos).mp hpm_hi
              have h2 : (B / 200) * Real.log w = (1 / 200 : ℝ) * L := by
                rw [div_mul_eq_mul_div, hBL]; ring
              linarith only [h1, h2, hL_pos]
            have hlog_le : Real.log (w * Real.exp ((lab p_mid : ℝ) * δl)) ≤ (1 / 100 : ℝ) * L := by
              rw [Real.log_mul hw0.ne' (Real.exp_pos _).ne', Real.log_exp]
              linarith only [hint, hlog_p]
            calc w * Real.exp ((lab p_mid : ℝ) * δl)
                = Real.exp (Real.log (w * Real.exp ((lab p_mid : ℝ) * δl))) := (Real.exp_log (by positivity)).symm
              _ ≤ Real.exp ((1 / 100 : ℝ) * L) := Real.exp_le_exp.mpr hlog_le
              _ = z ^ ((1 : ℝ) / 100) := by rw [Real.rpow_def_of_pos hz_pos, mul_comm]
        by_cases h3 : ∃ p ∈ u, Even (u.filter (p ≤ ·)).card ∧
            gapOf w G (u.filter (p ≤ ·)) ≤ max (2 * pExp w p) (pExp w p + 2) + η
        · exact mem_union_left _ (mem_filter.mpr ⟨huMid, h3⟩)
        · refine mem_union_right _ ?_
          have hsep : ∀ p ∈ u, Even (u.filter (p ≤ ·)).card →
              max (2 * e p) (e p + 2) + 20 * c * x < g (u.filter (p ≤ ·)) := by
            intro p hpu hev
            by_contra hle; push Not at hle
            have hsub : u.filter (p ≤ ·) ⊆ P := (Finset.filter_subset _ _).trans huP
            rw [hg_eq _ hsub] at hle
            exact h3 ⟨p, hpu, hev, hle⟩
          -- Since u ∉ Reg, the last Reg condition MUST fail!
          have hlast_fail : ¬ (∀ p ∈ u, (w ^ ((1 : ℝ) / 4) ≤ e p ∨ (e p ≤ L0 ∧ g (u.filter (p < ·)) ≤ L0 + 2)) →
              (u.filter (fun q => lab q = lab p)).card = 1) := by
            intro hgood
            exact huNR (mem_filter.mpr ⟨huT, hugk, hcard_c, hsep, hband, hgood⟩)
          push Not at hlast_fail
          obtain ⟨p, hpu, hcase, hcard_ne1⟩ := hlast_fail
          have hcard2 : 2 ≤ (u.filter (fun q => lab q = lab p)).card := by
            have hpos : 0 < (u.filter (fun q => lab q = lab p)).card :=
              Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨hpu, rfl⟩⟩
            omega
          rcases hcase with hhi | ⟨hlo, hgap_lt⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨huMid, p, hpu, hhi, hcard2⟩)
          · have hsub_lt : u.filter (p < ·) ⊆ P := (Finset.filter_subset _ _).trans huP
            rw [hg_eq _ hsub_lt] at hgap_lt
            exact mem_union_right _ (mem_filter.mpr ⟨huMid, p, hpu, hlo, hgap_lt, hcard2⟩)
  -- Sum the 5 defect bounds (each ≤ δ / 5 after multiplying by B ^ 2)!
  have hsum_split : ∑ u ∈ (T.filter (fun u => g u ≤ k)) \ Reg, (D u)⁻¹ ≤
      (∑ u ∈ D1, (prodR u)⁻¹) + (∑ u ∈ D2, (prodR u)⁻¹) +
      (∑ u ∈ D3, (prodR u)⁻¹) + (∑ u ∈ D4, (prodR u)⁻¹) + (∑ u ∈ D5, (prodR u)⁻¹) := by
    have hD_eq : ∀ s : Finset (Finset ℕ), ∑ u ∈ s, (D u)⁻¹ = ∑ u ∈ s, (prodR u)⁻¹ := fun _ => rfl
    rw [hD_eq]
    have hnn' : ∀ u : Finset ℕ, 0 ≤ (prodR u)⁻¹ := fun _ => by unfold prodR; positivity
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcov_all (fun u _ _ => hnn' u)
    have h2 := sum_union_le_of_nonneg (s₁ := D1) (s₂ := D2 ∪ (D3 ∪ (D4 ∪ D5))) hnn'
    have h3 := sum_union_le_of_nonneg (s₁ := D2) (s₂ := D3 ∪ (D4 ∪ D5)) hnn'
    have h4 := sum_union_le_of_nonneg (s₁ := D3) (s₂ := D4 ∪ D5) hnn'
    have h5 := sum_union_le_of_nonneg (s₁ := D4) (s₂ := D5) hnn'
    linarith only [h1, h2, h3, h4, h5]
  -- Bound 1: B ^ 2 * D1 ≤ δ / 5
  have hB2_D1 : B ^ 2 * ∑ u ∈ D1, (prodR u)⁻¹ ≤ δ / 5 := by
    have hd1 : ∑ u ∈ D1, (prodR u)⁻¹ ≤ 2 / B ^ 3 := defect1_le (G := G) (k := k) hw4 hz4 hlw_base hB20
    have hmul := mul_le_mul_of_nonneg_left hd1 (sq_nonneg B)
    have hsimp : B ^ 2 * (2 / B ^ 3) = 2 / B := by
      have hB0' : B ≠ 0 := hBpos.ne'
      field_simp
    have hB_δ : 10 / δ ≤ B :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB_ge_B0
    have hle : 2 / B ≤ δ / 5 := by
      rw [div_le_div_iff₀ hBpos (by norm_num)]
      have h1 := (div_le_iff₀ hδ0).mp hB_δ
      linarith only [h1]
    linarith only [hmul, hsimp, hle]
  -- Bound 2: B ^ 2 * D2 ≤ δ / 5
  have hB2_D2 : B ^ 2 * ∑ u ∈ D2, (prodR u)⁻¹ ≤ δ / 5 := by
    have hd2 : ∑ u ∈ D2, (prodR u)⁻¹ ≤
        (800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) +
          1620 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) +
          400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B) / B ^ 2 :=
      defect2_le hw4 hz4 hlw_ge hk3 hα_pos hα_40000 hB_α hB_sq hlog2B hG_lo hG_hi
    have hmul := mul_le_mul_of_nonneg_left hd2 (sq_nonneg B)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hBpos).ne'] at hmul
    have hexp_t : Real.exp (-1 / (96 * Real.sqrt (2 * α))) ≤ 96 * Real.sqrt (2 * α) := by
      set t := 96 * Real.sqrt (2 * α)
      have ht0 : 0 < t := by dsimp [t]; positivity
      have h1 : 1 / t ≤ Real.exp (1 / t) := by linarith only [Real.add_one_le_exp (1 / t)]
      have h2 := inv_anti₀ (div_pos zero_lt_one ht0) h1
      rw [← Real.exp_neg, inv_div, div_one] at h2
      rwa [show -(1 / t) = -1 / t by ring] at h2
    have hterm12 : 800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) +
        1620 * cSlab * cOddCont * (k + 1) ^ 3 * Real.exp (-1 / (96 * Real.sqrt (2 * α))) ≤ δ / 10 := by
      have h1 := mul_le_mul_of_nonneg_left hexp_t
        (by have := cSlab_pos; have := cOddCont_pos; positivity : 0 ≤ 1620 * cSlab * cOddCont * (k + 1) ^ 3)
      have h2 : 800 * cSlab * cOddCont * (k + 1) ^ 3 * Real.sqrt (2 * α) +
          1620 * cSlab * cOddCont * (k + 1) ^ 3 * (96 * Real.sqrt (2 * α)) = Cα * Real.sqrt (2 * α) := by
        dsimp [Cα]; ring
      have h3 := mul_le_mul_of_nonneg_left hsqα_le hCα_pos.le
      have h4 : Cα * (δ / (10 * Cα)) = δ / 10 := by field_simp
      linarith only [h1, h2, h3, h4]
    have hterm3 : 400 * cSlab * r₀ * (r₀ + 1) ^ 3 / B ≤ δ / 10 := by
      have hB_r0 : 4000 * cSlab * r₀ * (r₀ + 1) ^ 3 / δ ≤ B :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hB_ge_B0
      rw [div_le_div_iff₀ hBpos (by norm_num)]
      have h1 := (div_le_iff₀ hδ0).mp hB_r0
      linarith only [h1]
    linarith only [hmul, hterm12, hterm3]
  -- Bound 3: B ^ 2 * D3 ≤ δ / 5
  have hB2_D3 : B ^ 2 * ∑ u ∈ D3, (prodR u)⁻¹ ≤ δ / 5 := by
    have hη0 : 0 < η := by dsimp [η, c]; positivity
    have hη4 : η ≤ 1 / 4 := by
      dsimp [η]
      have h800 : 800 * c * x ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hxx₁ (by dsimp [c]; norm_num : (0 : ℝ) ≤ 800 * c)
        linarith only [h1, hx₁_800]
      linarith only [h800]
    have hd3 : ∑ u ∈ D3, (prodR u)⁻¹ ≤ cSlab * cD3 k * (η + 2 / Real.log w) / B ^ 2 :=
      defect3_le hw4 hz4 hlw_ge hk3 hη0 hη4 hB20 hlog2B hG_lo hG_hi
    have hmul := mul_le_mul_of_nonneg_left hd3 (sq_nonneg B)
    rw [mul_div_cancel₀ _ (sq_pos_of_pos hBpos).ne'] at hmul
    have ht1 : cSlab * cD3 k * η ≤ δ / 10 := by
      have hx_bd : x ≤ δ / (10 * cSlab * cD3 k * (20 * c)) :=
        hxx₁.trans (min_le_right _ _)
      have hcD3 := cD3_pos hk3
      have h1 := mul_le_mul_of_nonneg_left hx_bd
        (by dsimp [c]; have := cSlab_pos; positivity : 0 ≤ cSlab * cD3 k * (20 * c))
      have h2 : cSlab * cD3 k * (20 * c) * (δ / (10 * cSlab * cD3 k * (20 * c))) = δ / 10 := by
        dsimp [c]; have := cSlab_pos.ne'; have := hcD3.ne'; field_simp
      dsimp [η]
      linarith only [h1, h2, show cSlab * cD3 k * (20 * c * x) = cSlab * cD3 k * (20 * c) * x by ring]
    have ht2 : cSlab * cD3 k * (2 / Real.log w) ≤ δ / 10 := by
      have hlw_d3 : 20 * cSlab * cD3 k / δ ≤ Real.log w :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hlw_req
      have h1 := (div_le_iff₀ hδ0).mp hlw_d3
      rw [show cSlab * cD3 k * (2 / Real.log w) = (2 * cSlab * cD3 k) / Real.log w by ring,
        div_le_div_iff₀ hlw_pos (by norm_num)]
      linarith only [h1]
    linarith only [hmul, ht1, ht2,
      show cSlab * cD3 k * (η + 2 / Real.log w) = cSlab * cD3 k * η + cSlab * cD3 k * (2 / Real.log w) by ring]
  -- Bound 4: B ^ 2 * D4 ≤ δ / 5
  have hB2_D4 : B ^ 2 * ∑ u ∈ D4, (prodR u)⁻¹ ≤ δ / 5 := by
    have hd4 : ∑ u ∈ D4, (prodR u)⁻¹ ≤ cD4 k / (w ^ ((1 : ℝ) / 4) * Real.log w * B ^ 2) :=
      defect4_le hw4 hz4 hlw_ge hk3 hh0 hh_le hw_r0 hw4_le_B hlog2B hG_lo hG_hi hlab_mono hlab_diff
    have hmul := mul_le_mul_of_nonneg_left hd4 (sq_nonneg B)
    have hcancel : B ^ 2 * (cD4 k / (w ^ ((1 : ℝ) / 4) * Real.log w * B ^ 2)) =
        cD4 k / (w ^ ((1 : ℝ) / 4) * Real.log w) := by
      have hB0' : B ≠ 0 := hBpos.ne'
      field_simp
    rw [hcancel] at hmul
    have hw4_ge1 : 1 ≤ w ^ ((1 : ℝ) / 4) := Real.one_le_rpow hw1.le (by norm_num)
    have hlw_d4 : 5 * cD4 k / δ ≤ Real.log w :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlw_req
    have h1 := (div_le_iff₀ hδ0).mp hlw_d4
    have hle : cD4 k / (w ^ ((1 : ℝ) / 4) * Real.log w) ≤ δ / 5 := by
      rw [div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hw0 _) hlw_pos) (by norm_num)]
      have h2 : Real.log w ≤ w ^ ((1 : ℝ) / 4) * Real.log w := by nlinarith only [hw4_ge1, hlw_pos]
      nlinarith only [h1, h2, hδ0]
    linarith only [hmul, hle]
  -- Bound 5: B ^ 2 * D5 ≤ δ / 5
  have hB2_D5 : B ^ 2 * ∑ u ∈ D5, (prodR u)⁻¹ ≤ δ / 5 := by
    have hB_L0 : max 20 (2 * (L0 + 2)) ≤ B :=
      max_le hB20 (((le_max_right _ _).trans (le_max_left _ _)).trans hB_ge_B0)
    have hd5 : ∑ u ∈ D5, (prodR u)⁻¹ ≤ cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2) :=
      defect5_le (k := k) hw4 hz4 hlw_base hL0 hh0 hh_le hB_L0 hlogB hG_lo hG_hi hlab_mono hlab_diff
    have hmul := mul_le_mul_of_nonneg_left hd5 (sq_nonneg B)
    have hcancel : B ^ 2 * (cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / (Real.log w * B ^ 2)) =
        cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / Real.log w := by
      have hB0' : B ≠ 0 := hBpos.ne'
      field_simp
    rw [hcancel] at hmul
    have hlw_d5 : 5 * cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / δ ≤ Real.log w :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hlw_req
    have h1 := (div_le_iff₀ hδ0).mp hlw_d5
    have hle : cSlab * (8 * CM + 8) * (L0 + 1) * (L0 + 3) ^ 3 / Real.log w ≤ δ / 5 := by
      rw [div_le_div_iff₀ hlw_pos (by norm_num)]; linarith only [h1]
    linarith only [hmul, hle]
  have htot := mul_le_mul_of_nonneg_left hsum_split (sq_nonneg B)
  linarith only [htot, hB2_D1, hB2_D2, hB2_D3, hB2_D4, hB2_D5,
    show B ^ 2 * ((∑ u ∈ D1, (prodR u)⁻¹) + (∑ u ∈ D2, (prodR u)⁻¹) +
      (∑ u ∈ D3, (prodR u)⁻¹) + (∑ u ∈ D4, (prodR u)⁻¹) + (∑ u ∈ D5, (prodR u)⁻¹)) =
      B ^ 2 * (∑ u ∈ D1, (prodR u)⁻¹) + B ^ 2 * (∑ u ∈ D2, (prodR u)⁻¹) +
      B ^ 2 * (∑ u ∈ D3, (prodR u)⁻¹) + B ^ 2 * (∑ u ∈ D4, (prodR u)⁻¹) +
      B ^ 2 * (∑ u ∈ D5, (prodR u)⁻¹) by ring]

end Erdos687H2.GeometricRegularity

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Erdos687H2.GeometricRegularity.geometric_regularity_H1

