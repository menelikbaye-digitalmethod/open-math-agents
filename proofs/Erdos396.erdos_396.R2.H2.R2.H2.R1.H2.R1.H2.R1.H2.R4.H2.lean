import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4
import Mathlib

/-!
Author: Robert Leshner (rleshner), with AI assistance.
Proof of Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R4.H2
(uniform normalized decay of the prime-power carry weight sum via Mertens upper bound on dyadic exponent bands).
-/

open Finset
open scoped BigOperators

private lemma fact_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)

private lemma log_fact_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ (Icc 1 n).filter Nat.Prime, (padicValNat p n.factorial : ℝ) * Real.log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : (n.factorial : ℝ) =
      ∏ p ∈ n.factorial.primeFactors, (p : ℝ) ^ (n.factorial.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hne
    rw [Finsupp.prod] at h
    have h' : (n.factorial : ℝ) =
        ((∏ p ∈ n.factorial.factorization.support, p ^ n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    rw [h', Nat.support_factorization, Nat.cast_prod]
    exact prod_congr rfl (fun p _ => by push_cast; rfl)
  rw [hprod, Real.log_prod]
  · have hpf : n.factorial.primeFactors = (Icc 1 n).filter Nat.Prime := by
      ext p
      simp only [Nat.mem_primeFactors, mem_filter, mem_Icc, ne_eq, hne, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hdvd⟩
        exact ⟨⟨hp.one_le, (hp.dvd_factorial).mp hdvd⟩, hp⟩
      · rintro ⟨⟨_, hpn⟩, hp⟩
        exact ⟨hp, (hp.dvd_factorial).mpr hpn⟩
    rw [hpf]
    refine sum_congr rfl (fun p hp => ?_)
    have hprime : p.Prime := (mem_filter.mp hp).2
    rw [Real.log_pow, Nat.factorization_def n.factorial hprime]
  · intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hprime.ne_zero)

private lemma mertens_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ) ≤ Real.log n + Real.log 4 := by
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ub : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
    have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast fact_le_pow n
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hterm : ∀ p ∈ (Icc 1 n).filter Nat.Prime,
      (n : ℝ) * (Real.log p / (p : ℝ)) - Real.log p ≤ (padicValNat p n.factorial : ℝ) * Real.log p := by
    intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hpn : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
    have : Fact p.Prime := ⟨hprime⟩
    have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hdiv_le : n / p ≤ padicValNat p n.factorial := by
      rw [padicValNat_factorial (Nat.lt_succ_self (Nat.log p n))]
      have h1mem : 1 ∈ Ico 1 (Nat.log p n + 1) := by
        rw [mem_Ico]
        exact ⟨le_rfl, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hprime.one_lt (by simpa using hpn))⟩
      have hle := single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1mem
      simpa using hle
    have hfloor : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < p * (n / p + 1) := by
        have := Nat.div_add_mod n p
        have := Nat.mod_lt n hprime.pos
        nlinarith
      have hltR : (n : ℝ) < (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hprime.pos
      have h1 : (n : ℝ) / (p : ℝ) < ((n / p : ℕ) : ℝ) + 1 := (div_lt_iff₀ hppos).mpr (by linarith)
      linarith
    have hleR : ((n / p : ℕ) : ℝ) ≤ (padicValNat p n.factorial : ℝ) := by exact_mod_cast hdiv_le
    have hdiff : (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p n.factorial : ℝ) := hfloor.trans hleR
    have hmul := mul_le_mul_of_nonneg_right hdiff hlogp
    linarith [show ((n : ℝ) / (p : ℝ) - 1) * Real.log p = (n : ℝ) * (Real.log p / (p : ℝ)) - Real.log p by ring]
  have hsum_lb : (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) -
      (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_fact_eq_sum, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum hterm
  have htheta : ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p ≤ (n : ℝ) * Real.log 4 := by
    have hprim_eq : ((primorial n : ℕ) : ℝ) = ∏ p ∈ (Icc 1 n).filter Nat.Prime, (p : ℝ) := by
      rw [primorial, Nat.cast_prod]
      refine prod_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [mem_filter, mem_range, mem_Icc]
      constructor
      · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, Nat.lt_succ_iff.mp hlt⟩, hp⟩
      · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨Nat.lt_succ_iff.mpr hle, hp⟩
    have hlog_prim : ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p = Real.log (primorial n : ℝ) := by
      rw [hprim_eq, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (mem_filter.mp hp).2.ne_zero
    rw [hlog_prim]
    have h4 : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
    have hpos : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
    calc Real.log (primorial n : ℝ) ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos h4
      _ = (n : ℝ) * Real.log 4 := by rw [Real.log_pow]
  have hcomb : (n : ℝ) * (∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log p / (p : ℝ)) ≤
      (n : ℝ) * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hnR

private lemma band_recip_ub {y : ℝ} {N : ℕ} (hy : 2 ≤ y) (hN : (N : ℝ) ≤ y ^ 2)
    {B : Finset ℕ} (hB : ∀ p ∈ B, p.Prime ∧ y < (p : ℝ) ∧ p ≤ N) :
    ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 4 := by
  by_cases hN0 : N = 0
  · have hBe : B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have := (hB p hp).1.pos
      have := (hB p hp).2.2
      omega
    rw [hBe, Finset.sum_empty]
    norm_num
  · have hN1 : 1 ≤ N := by omega
    have hlogy_pos : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
    have hBsub : B ⊆ (Icc 1 N).filter Nat.Prime := by
      intro p hp
      have h := hB p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1.one_le, h.2.2⟩, h.1⟩
    have hmul : Real.log y * ∑ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log y := by
      calc Real.log y * ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
          = ∑ p ∈ B, Real.log y / (p : ℝ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _; ring
        _ ≤ ∑ p ∈ B, Real.log p / (p : ℝ) := by
            apply Finset.sum_le_sum
            intro p hp
            have h := hB p hp
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast h.1.pos
            exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) h.2.1.le) hp_pos.le
        _ ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime, Real.log p / (p : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hBsub
            intro p hp _
            have hprime := (Finset.mem_filter.mp hp).2
            have h1 : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_le)
            have h2 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
            exact div_nonneg h1 h2
        _ ≤ Real.log N + Real.log 4 := mertens_upper N hN1
        _ ≤ Real.log (y ^ 2) + Real.log (y ^ 2) := by
            have h1 : Real.log (N : ℝ) ≤ Real.log (y ^ 2) :=
              Real.log_le_log (by positivity) hN
            have h2 : Real.log (4 : ℝ) ≤ Real.log (y ^ 2) :=
              Real.log_le_log (by norm_num) (by nlinarith)
            linarith
        _ = 4 * Real.log y := by
            rw [Real.log_pow]
            ring
    nlinarith

private lemma term_le_two_div_p {p X : ℕ} (hp : p.Prime) (hpX : p ≤ X) :
    let d := Nat.log p (X / p)
    (((X / p / p ^ d + 1) * ((p + 1) / 2) ^ d : ℕ) : ℝ) ≤
      2 * (X : ℝ) / (p : ℝ) * (2 / 3 : ℝ) ^ d := by
  intro d
  have hXp_pos : 1 ≤ X / p := Nat.div_pos hpX hp.pos
  have hpow_le : p ^ d ≤ X / p := Nat.pow_log_le_self p (by omega)
  have hq_pos : 1 ≤ X / p / p ^ d := Nat.div_pos hpow_le (pow_pos hp.pos d)
  have hq_le : (X / p / p ^ d + 1) * p ^ d ≤ 2 * (X / p) := by
    have h1 : X / p / p ^ d + 1 ≤ 2 * (X / p / p ^ d) := by omega
    have h2 : (X / p / p ^ d) * p ^ d ≤ X / p := Nat.div_mul_le_self (X / p) (p ^ d)
    calc (X / p / p ^ d + 1) * p ^ d
        ≤ (2 * (X / p / p ^ d)) * p ^ d := Nat.mul_le_mul_right _ h1
      _ = 2 * ((X / p / p ^ d) * p ^ d) := by ring
      _ ≤ 2 * (X / p) := Nat.mul_le_mul_left 2 h2
  have hq_leR : ((X / p / p ^ d + 1 : ℕ) : ℝ) * (p : ℝ) ^ d ≤ 2 * (X : ℝ) / (p : ℝ) := by
    have hcast : ((X / p / p ^ d + 1 : ℕ) : ℝ) * (p : ℝ) ^ d ≤ 2 * ((X / p : ℕ) : ℝ) := by
      exact_mod_cast hq_le
    have hdiv : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / (p : ℝ) := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self X p
    have h2div : 2 * ((X : ℝ) / (p : ℝ)) = 2 * (X : ℝ) / (p : ℝ) := by ring
    linarith
  have hhalf_le : (((p + 1) / 2 : ℕ) : ℝ) ≤ (2 / 3 : ℝ) * (p : ℝ) := by
    have hnat : 3 * ((p + 1) / 2) ≤ 2 * p := by
      have := hp.two_le
      omega
    have hR : (3 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow_half : (((p + 1) / 2 : ℕ) : ℝ) ^ d ≤ (2 / 3 : ℝ) ^ d * (p : ℝ) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hhalf_le d
  push_cast
  calc ((X / p / p ^ d : ℕ) + 1 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ^ d
      ≤ ((X / p / p ^ d : ℕ) + 1 : ℝ) * ((2 / 3 : ℝ) ^ d * (p : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_left hpow_half (by positivity)
    _ = (((X / p / p ^ d + 1 : ℕ) : ℝ) * (p : ℝ) ^ d) * (2 / 3 : ℝ) ^ d := by push_cast; ring
    _ ≤ (2 * (X : ℝ) / (p : ℝ)) * (2 / 3 : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right hq_leR (by positivity)

private lemma geom_two_thirds_sum_le (s n : ℕ) :
    ∑ m ∈ Ico s (s + n), (2 / 3 : ℝ) ^ m ≤ 3 * (2 / 3 : ℝ) ^ s := by
  induction n with
  | zero => simp; positivity
  | succ k ih =>
    have hsplit : Ico s (s + (k + 1)) = insert (s + k) (Ico s (s + k)) := by
      ext x; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsum_exact : ∑ m ∈ Ico s (s + k), (2 / 3 : ℝ) ^ m =
        3 * (2 / 3 : ℝ) ^ s - 3 * (2 / 3 : ℝ) ^ (s + k) := by
      clear ih hsplit
      induction k with
      | zero => simp
      | succ j ihj =>
        have hsp : Ico s (s + (j + 1)) = insert (s + j) (Ico s (s + j)) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ihj]
        have hpow : (2 / 3 : ℝ) ^ (s + (j + 1)) = (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ (s + j) := by
          rw [show s + (j + 1) = (s + j) + 1 by omega, pow_succ]
          ring
        linarith
    rw [hsum_exact]
    have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (s + k) := by positivity
    linarith

private lemma succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R4.H2 := by
  intro K
  have hlt1 : (2 / 3 : ℝ) < 1 := by norm_num
  have hpos_eps : (0 : ℝ) < 1 / (30 * ((K : ℝ) + 1)) := by positivity
  obtain ⟨s0, hs0⟩ := exists_pow_lt_of_lt_one hpos_eps hlt1
  set s := s0 + 1
  have hs_bound : (30 : ℝ) * (K : ℝ) * (2 / 3 : ℝ) ^ s ≤ 1 := by
    have hpow_le : (2 / 3 : ℝ) ^ s ≤ (2 / 3 : ℝ) ^ s0 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have hlt : (2 / 3 : ℝ) ^ s < 1 / (30 * ((K : ℝ) + 1)) := lt_of_le_of_lt hpow_le hs0
    have hden : (0 : ℝ) < 30 * ((K : ℝ) + 1) := by positivity
    have hmul : (2 / 3 : ℝ) ^ s * (30 * ((K : ℝ) + 1)) < 1 := (lt_div_iff₀ hden).mp hlt
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hpow_nn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ s := by positivity
    nlinarith
  refine ⟨2 ^ s, 2, ?_⟩
  intro X hX2
  set D := 2 ^ s
  have hD1 : 1 ≤ D := Nat.one_le_two_pow
  set P := (range (X + 1)).filter (fun p => p.Prime ∧ p ^ D ≤ X)
  set P_small := P.filter (· ≤ 3)
  set P_big := P.filter (5 ≤ ·)
  have hP_split : P = P_small ∪ P_big := by
    ext p
    simp only [P_small, P_big, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hpP
      have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2.1
      by_cases h3 : p ≤ 3
      · exact Or.inl ⟨hpP, h3⟩
      · right
        refine ⟨hpP, ?_⟩
        have hne4 : p ≠ 4 := fun h => by rw [h] at hp_prime; norm_num at hp_prime
        omega
    · rintro (⟨hpP, _⟩ | ⟨hpP, _⟩) <;> exact hpP
  have hdisj_sb : Disjoint P_small P_big := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  let f : ℕ → ℕ := fun p =>
    let d := Nat.log p (X / p)
    (X / p / p ^ d + 1) * ((p + 1) / 2) ^ d
  have hXpos : (0 : ℝ) < (X : ℝ) := by positivity
  -- Bound on P_small (at most {2, 3})
  have hsmall_le : (∑ p ∈ P_small, (f p : ℝ)) ≤ 2 * (X : ℝ) * (2 / 3 : ℝ) ^ s := by
    have hcard_sm : P_small.card ≤ 2 := by
      have hsub : P_small ⊆ ({2, 3} : Finset ℕ) := by
        intro p hp
        have hpP := (Finset.mem_filter.mp hp).1
        have hp_p := (Finset.mem_filter.mp hpP).2.1
        have hp3 := (Finset.mem_filter.mp hp).2
        have hp2 := hp_p.two_le
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact (Finset.card_le_card hsub).trans (by decide)
    have heach : ∀ p ∈ P_small, (f p : ℝ) ≤ (X : ℝ) * (2 / 3 : ℝ) ^ s := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      have hp_p := (Finset.mem_filter.mp hpP).2.1
      have hpD := (Finset.mem_filter.mp hpP).2.2
      have hpX : p ≤ X := (Nat.le_self_pow (by omega : D ≠ 0) p).trans hpD
      have htb := term_le_two_div_p hp_p hpX
      have hd_ge : s ≤ Nat.log p (X / p) := by
        have hD_sub : p ^ (D - 1) ≤ X / p := by
          rw [Nat.le_div_iff_mul_le hp_p.pos]
          calc p ^ (D - 1) * p = p ^ (D - 1 + 1) := (pow_succ p (D - 1)).symm
            _ = p ^ D := by rw [Nat.sub_add_cancel hD1]
            _ ≤ X := hpD
        have h1 : D - 1 ≤ Nat.log p (X / p) := Nat.le_log_of_pow_le hp_p.one_lt hD_sub
        have h2 : s + 1 ≤ D := succ_le_two_pow s
        omega
      have hpow_le : (2 / 3 : ℝ) ^ Nat.log p (X / p) ≤ (2 / 3 : ℝ) ^ s :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hd_ge
      have h2p : 2 * (X : ℝ) / (p : ℝ) ≤ (X : ℝ) := by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_p.two_le
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      dsimp only [f]
      calc (((X / p / p ^ Nat.log p (X / p) + 1) * ((p + 1) / 2) ^ Nat.log p (X / p) : ℕ) : ℝ)
          ≤ 2 * (X : ℝ) / (p : ℝ) * (2 / 3 : ℝ) ^ Nat.log p (X / p) := htb
        _ ≤ (X : ℝ) * (2 / 3 : ℝ) ^ s :=
            mul_le_mul h2p hpow_le (by positivity) hXpos.le
    calc ∑ p ∈ P_small, (f p : ℝ)
        ≤ ∑ _p ∈ P_small, ((X : ℝ) * (2 / 3 : ℝ) ^ s) := Finset.sum_le_sum heach
      _ = (P_small.card : ℝ) * ((X : ℝ) * (2 / 3 : ℝ) ^ s) := by simp
      _ ≤ 2 * ((X : ℝ) * (2 / 3 : ℝ) ^ s) := by
          have hcardR : (P_small.card : ℝ) ≤ 2 := by exact_mod_cast hcard_sm
          nlinarith [show (0 : ℝ) ≤ (X : ℝ) * (2 / 3 : ℝ) ^ s by positivity]
      _ = 2 * (X : ℝ) * (2 / 3 : ℝ) ^ s := by ring
  -- Bound on P_big using dyadic exponent bands m in [s, s + M)
  set M := Nat.log 2 X + 2
  let Band : ℕ → Finset ℕ := fun m =>
    P_big.filter (fun p => p ^ (2 ^ m) ≤ X ∧ X < p ^ (2 ^ (m + 1)))
  have hcover_big : P_big ⊆ (Ico s (s + M)).biUnion Band := by
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    have hp_p := (Finset.mem_filter.mp hpP).2.1
    have hpD := (Finset.mem_filter.mp hpP).2.2
    have hlogp_ge : 2 ^ s ≤ Nat.log p X := Nat.le_log_of_pow_le hp_p.one_lt hpD
    set m := Nat.log 2 (Nat.log p X)
    have hm_ge : s ≤ m := Nat.le_log_of_pow_le (by decide) hlogp_ge
    have hlogp_le : Nat.log p X ≤ X := Nat.log_le_self p X
    have hm_lt : m < s + M := by
      have h1 : m ≤ Nat.log 2 X := Nat.log_mono_right hlogp_le
      omega
    have hm_lo : 2 ^ m ≤ Nat.log p X := Nat.pow_log_le_self 2 (by omega)
    have hm_hi : Nat.log p X < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) (Nat.log p X)
    have hp_lo : p ^ (2 ^ m) ≤ X :=
      (Nat.pow_le_pow_right hp_p.pos hm_lo).trans (Nat.pow_log_le_self p (by omega))
    have hp_hi : X < p ^ (2 ^ (m + 1)) := by
      have hlt1 : X < p ^ (Nat.log p X + 1) := Nat.lt_pow_succ_log_self hp_p.one_lt X
      exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right hp_p.pos (by omega))
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm_ge, hm_lt⟩,
      Finset.mem_filter.mpr ⟨hp, hp_lo, hp_hi⟩⟩
  have hband_le : ∀ m ∈ Ico s (s + M),
      ∑ p ∈ Band m, (f p : ℝ) ≤ 8 * (X : ℝ) * (2 / 3 : ℝ) ^ m := by
    intro m _hm
    by_cases hne : (Band m).Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0_big := (Finset.mem_filter.mp hp0).1
      have hp0_ge5 : 5 ≤ p0 := (Finset.mem_filter.mp hp0_big).2
      have hp0_lo : p0 ^ (2 ^ m) ≤ X := (Finset.mem_filter.mp hp0).2.1
      set y : ℝ := (X : ℝ) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ))
      have hy_ge2 : 2 ≤ y := by
        have h2pow_pos : (0 : ℝ) < (2 ^ (m + 1) : ℝ) := by positivity
        have h4pow : (2 : ℝ) ^ (2 ^ (m + 1)) ≤ (X : ℝ) := by
          have hnat : 2 ^ (2 ^ (m + 1)) ≤ X := by
            calc 2 ^ (2 ^ (m + 1)) = (2 ^ 2) ^ (2 ^ m) := by
                  rw [← pow_mul, show 2 * 2 ^ m = 2 ^ (m + 1) by rw [pow_succ]; ring]
              _ = 4 ^ (2 ^ m) := by norm_num
              _ ≤ p0 ^ (2 ^ m) := Nat.pow_le_pow_left (by omega) _
              _ ≤ X := hp0_lo
          exact_mod_cast hnat
        have hrpow := Real.rpow_le_rpow (by positivity) h4pow (by positivity : (0 : ℝ) ≤ 1 / (2 ^ (m + 1) : ℝ))
        have hlhs : ((2 : ℝ) ^ (2 ^ (m + 1))) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) = 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          push_cast
          rw [mul_one_div_cancel (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0), Real.rpow_one]
        rwa [hlhs] at hrpow
      set N := Nat.floor (y ^ 2)
      have hN_le : (N : ℝ) ≤ y ^ 2 := Nat.floor_le (by positivity)
      have hy_sq : y ^ 2 = (X : ℝ) ^ ((1 : ℝ) / (2 ^ m : ℝ)) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        congr 1
        push_cast
        rw [pow_succ]
        field_simp
      have hB_spec : ∀ p ∈ Band m, p.Prime ∧ y < (p : ℝ) ∧ p ≤ N := by
        intro p hp
        have hp_big := (Finset.mem_filter.mp hp).1
        have hpP := (Finset.mem_filter.mp hp_big).1
        have hp_p := (Finset.mem_filter.mp hpP).2.1
        have hp_lo := (Finset.mem_filter.mp hp).2.1
        have hp_hi := (Finset.mem_filter.mp hp).2.2
        have hy_lt : y < (p : ℝ) := by
          have hXlt : (X : ℝ) < (p : ℝ) ^ (2 ^ (m + 1)) := by exact_mod_cast hp_hi
          have hrpow := Real.rpow_lt_rpow hXpos.le hXlt (by positivity : (0 : ℝ) < 1 / (2 ^ (m + 1) : ℝ))
          have hrhs : ((p : ℝ) ^ (2 ^ (m + 1))) ^ ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) = (p : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
            push_cast
            rw [mul_one_div_cancel (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0), Real.rpow_one]
          rwa [hrhs] at hrpow
        have hp_le_sq : (p : ℝ) ≤ y ^ 2 := by
          have hpX : (p : ℝ) ^ (2 ^ m) ≤ (X : ℝ) := by exact_mod_cast hp_lo
          have hrpow := Real.rpow_le_rpow (by positivity) hpX (by positivity : (0 : ℝ) ≤ 1 / (2 ^ m : ℝ))
          have hlhs : ((p : ℝ) ^ (2 ^ m)) ^ ((1 : ℝ) / (2 ^ m : ℝ)) = (p : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
            push_cast
            rw [mul_one_div_cancel (by positivity : (2 : ℝ) ^ m ≠ 0), Real.rpow_one]
          rw [hlhs, ← hy_sq] at hrpow
          exact hrpow
        exact ⟨hp_p, hy_lt, Nat.le_floor hp_le_sq⟩
      have hrecip := band_recip_ub hy_ge2 hN_le hB_spec
      have heach : ∀ p ∈ Band m, (f p : ℝ) ≤ (2 * (X : ℝ) * (2 / 3 : ℝ) ^ m) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_big := (Finset.mem_filter.mp hp).1
        have hpP := (Finset.mem_filter.mp hp_big).1
        have hp_p := (Finset.mem_filter.mp hpP).2.1
        have hp_lo := (Finset.mem_filter.mp hp).2.1
        have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hpX : p ≤ X := (Nat.le_self_pow (by omega : 2 ^ m ≠ 0) p).trans hp_lo
        have htb := term_le_two_div_p hp_p hpX
        have hd_ge : m ≤ Nat.log p (X / p) := by
          have hsub : p ^ (2 ^ m - 1) ≤ X / p := by
            rw [Nat.le_div_iff_mul_le hp_p.pos]
            calc p ^ (2 ^ m - 1) * p = p ^ (2 ^ m - 1 + 1) := (pow_succ p _).symm
              _ = p ^ (2 ^ m) := by rw [Nat.sub_add_cancel h2m1]
              _ ≤ X := hp_lo
          have h1 : 2 ^ m - 1 ≤ Nat.log p (X / p) := Nat.le_log_of_pow_le hp_p.one_lt hsub
          have h2 : m + 1 ≤ 2 ^ m := succ_le_two_pow m
          omega
        have hpow_le : (2 / 3 : ℝ) ^ Nat.log p (X / p) ≤ (2 / 3 : ℝ) ^ m :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hd_ge
        dsimp only [f]
        calc (((X / p / p ^ Nat.log p (X / p) + 1) * ((p + 1) / 2) ^ Nat.log p (X / p) : ℕ) : ℝ)
            ≤ 2 * (X : ℝ) / (p : ℝ) * (2 / 3 : ℝ) ^ Nat.log p (X / p) := htb
          _ ≤ 2 * (X : ℝ) / (p : ℝ) * (2 / 3 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = (2 * (X : ℝ) * (2 / 3 : ℝ) ^ m) * ((1 : ℝ) / (p : ℝ)) := by ring
      calc ∑ p ∈ Band m, (f p : ℝ)
          ≤ ∑ p ∈ Band m, ((2 * (X : ℝ) * (2 / 3 : ℝ) ^ m) * ((1 : ℝ) / (p : ℝ))) :=
            Finset.sum_le_sum heach
        _ = (2 * (X : ℝ) * (2 / 3 : ℝ) ^ m) * ∑ p ∈ Band m, ((1 : ℝ) / (p : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (2 * (X : ℝ) * (2 / 3 : ℝ) ^ m) * 4 :=
            mul_le_mul_of_nonneg_left hrecip (by positivity)
        _ = 8 * (X : ℝ) * (2 / 3 : ℝ) ^ m := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hbig_le : (∑ p ∈ P_big, (f p : ℝ)) ≤ 24 * (X : ℝ) * (2 / 3 : ℝ) ^ s := by
    calc ∑ p ∈ P_big, (f p : ℝ)
        ≤ ∑ p ∈ (Ico s (s + M)).biUnion Band, (f p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover_big (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ ∑ m ∈ Ico s (s + M), ∑ p ∈ Band m, (f p : ℝ) := by
          have hbi : ∀ S : Finset ℕ, ∑ p ∈ S.biUnion Band, (f p : ℝ) ≤ ∑ m ∈ S, ∑ p ∈ Band m, (f p : ℝ) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ihS =>
              rw [Finset.biUnion_insert, Finset.sum_insert ha]
              have hu := Finset.sum_union_inter (s₁ := Band a) (s₂ := S.biUnion Band) (f := fun p => (f p : ℝ))
              have hinter : 0 ≤ ∑ p ∈ Band a ∩ S.biUnion Band, (f p : ℝ) :=
                Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
              linarith
          exact hbi _
      _ ≤ ∑ m ∈ Ico s (s + M), (8 * (X : ℝ) * (2 / 3 : ℝ) ^ m) :=
          Finset.sum_le_sum hband_le
      _ = (8 * (X : ℝ)) * ∑ m ∈ Ico s (s + M), (2 / 3 : ℝ) ^ m := by
          rw [Finset.mul_sum]
      _ ≤ (8 * (X : ℝ)) * (3 * (2 / 3 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left (geom_two_thirds_sum_le s M) (by positivity)
      _ = 24 * (X : ℝ) * (2 / 3 : ℝ) ^ s := by ring
  have htotR : (K : ℝ) * ((∑ p ∈ P, f p : ℕ) : ℝ) ≤ (X : ℝ) := by
    rw [Nat.cast_sum, hP_split, Finset.sum_union hdisj_sb]
    have hsum_le : (∑ p ∈ P_small, (f p : ℝ)) + (∑ p ∈ P_big, (f p : ℝ)) ≤
        30 * (X : ℝ) * (2 / 3 : ℝ) ^ s := by
      have hnn : (0 : ℝ) ≤ (X : ℝ) * (2 / 3 : ℝ) ^ s := by positivity
      linarith
    calc (K : ℝ) * ((∑ p ∈ P_small, (f p : ℝ)) + (∑ p ∈ P_big, (f p : ℝ)))
        ≤ (K : ℝ) * (30 * (X : ℝ) * (2 / 3 : ℝ) ^ s) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg K)
      _ = ((30 : ℝ) * (K : ℝ) * (2 / 3 : ℝ) ^ s) * (X : ℝ) := by ring
      _ ≤ 1 * (X : ℝ) := mul_le_mul_of_nonneg_right hs_bound hXpos.le
      _ = (X : ℝ) := one_mul _
  exact_mod_cast htotR
