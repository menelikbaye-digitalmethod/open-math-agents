import OMAReductions.R_PartitionParity_ahlgren_even_R1
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.ahlgren.even.R1.H1 (Serre's mod-2 sparsity theorem for integer
q-expansion cusp forms on Gamma_1(L), L'Enseignement Math. 22 (1976), Section 4.7):
1. Reduces mod-2 density-zero to Deligne-Serre Frobenian Hecke nilpotency along primes splitting a
   monic separable integer polynomial f mod p (H1) together with Frobenius's divergent reciprocal
   series over completely split primes (H2).
2. Proves unconditionally by induction on Nodup prime lists and exact first-power divisibility that
   every positive index n with Odd (b n) has fewer than R primes p in s dividing n to the exact
   first power.
3. Proves unconditionally the Turan-Kubilius / Chebyshev second-moment variance inequality over
   [1, N] via exact coprime divisibility inclusion-exclusion, showing
   sum_{n=1}^N (f_s(n) - mu_s)^2 <= N * mu_s + 2 * |s|^2 + 2 * mu_s * |s|, and passes to N -> infty.
-/

namespace OMA.R_PartitionParity_ahlgren_even_R1_H1_R1

open Filter Polynomial
open scoped Classical BigOperators Topology

/-- Deligne-Serre mod-2 Galois representation and Frobenian Hecke nilpotency for integer-coefficient
cusp forms on Gamma_1(L) (Serre 1976, Section 4.3): there exist a monic separable polynomial f over
Z, a ramification/level modulus M >= 1, a nilpotency order R >= 1, and mod-2 weights c such that
any R-fold composition of mod-2 Hecke operators at primes p not dividing M that split f mod p
annihilates b mod 2. -/
def H1 : Prop :=
  ∀ (L : ℕ), 0 < L → ∀ (k : ℤ)
    (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
    (b : ℕ → ℤ),
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff n = (b n : ℂ)) →
    ∃ (f : Polynomial ℤ) (M R : ℕ) (c : ℕ → ZMod 2),
      f.Monic ∧ 1 ≤ f.natDegree ∧ Squarefree (Polynomial.map (algebraMap ℤ ℚ) f) ∧
      1 ≤ M ∧ 1 ≤ R ∧
      ∀ (l : List ℕ), l.length = R →
        (∀ p ∈ l, Nat.Prime p ∧ ¬ p ∣ M ∧
          Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X) →
        ∀ u : ℕ,
          l.foldr (fun p (a : ℕ → ZMod 2) r => a (r * p) + if p ∣ r then c p * a (r / p) else 0)
            (fun n => (b n : ZMod 2)) u = 0

/-- Frobenius / Chebotarev divergent reciprocal series over primes splitting a monic separable
polynomial f over Z (Frobenius 1896): for every bound B, there exists a finite set s of primes not
dividing M that split f into distinct linear factors mod p with sum_{p in s} 1/p >= B. -/
def H2 : Prop :=
  ∀ (f : Polynomial ℤ) (M : ℕ) (B : ℝ),
    f.Monic ∧ 1 ≤ f.natDegree ∧ Squarefree (Polynomial.map (algebraMap ℤ ℚ) f) →
    1 ≤ M →
    ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ M ∧
        Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X) ∧
      B ≤ ∑ p ∈ s, (1 / (p : ℝ))

section Helpers

private lemma odd_int_zmod2_ne_zero {z : ℤ} (hz : Odd z) : (z : ZMod 2) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hz
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]
  decide

private lemma hecke_fold_nodup_weighted (c : ℕ → ZMod 2) (a : ℕ → ZMod 2) :
    ∀ (l : List ℕ) (u : ℕ), l.Nodup → (∀ p ∈ l, Nat.Prime p ∧ ¬ p ∣ u) →
      l.foldr (fun p (g : ℕ → ZMod 2) r => g (r * p) + if p ∣ r then c p * g (r / p) else 0) a u =
        a (u * l.prod) := by
  intro l
  induction l with
  | nil =>
    intro u _ _
    simp
  | cons p l ih =>
    intro u hnodup hcop
    obtain ⟨hp_not_mem, hnodup_l⟩ := List.nodup_cons.mp hnodup
    obtain ⟨hp_prime, hp_ndvd_u⟩ := hcop p List.mem_cons_self
    simp only [List.foldr_cons, if_neg hp_ndvd_u, add_zero, List.prod_cons]
    have hcop' : ∀ q ∈ l, Nat.Prime q ∧ ¬ q ∣ u * p := by
      intro q hq
      obtain ⟨hq_prime, hq_ndvd_u⟩ := hcop q (List.mem_cons_of_mem p hq)
      refine ⟨hq_prime, fun hqp => ?_⟩
      rcases hq_prime.dvd_mul.mp hqp with hqu | hqp'
      · exact hq_ndvd_u hqu
      · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp hqp'
        exact hp_not_mem (hqp_eq ▸ hq)
    rw [ih (u * p) hnodup_l hcop', mul_assoc]

private lemma prod_primes_dvd_exact {N : ℕ} :
    ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N) →
      (∏ p ∈ s, p) ∣ N ∧ ∀ p ∈ s, ¬ p ∣ (N / ∏ q ∈ s, q) := by
  intro s
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro p s hp_not_mem ih hs
    have hs_sub : ∀ q ∈ s, Nat.Prime q ∧ q ∣ N ∧ ¬ q ^ 2 ∣ N :=
      fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hprod_dvd, hcop_quot⟩ := ih hs_sub
    obtain ⟨hp_prime, hp_dvd, hp_nsq⟩ := hs p (Finset.mem_insert_self p s)
    let P := ∏ q ∈ s, q
    have hN_eq : N = P * (N / P) := (Nat.mul_div_cancel' hprod_dvd).symm
    have hp_not_dvd_P : ¬ p ∣ P := by
      intro hpP
      rw [Prime.dvd_finsetProd_iff hp_prime.prime] at hpP
      obtain ⟨q, hq_mem, hpq⟩ := hpP
      have hq_prime := (hs_sub q hq_mem).1
      have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      exact hp_not_mem (this ▸ hq_mem)
    have hp_dvd_quot : p ∣ N / P := by
      rw [hN_eq] at hp_dvd
      rcases hp_prime.dvd_mul.mp hp_dvd with hpP | hpQ
      · exact absurd hpP hp_not_dvd_P
      · exact hpQ
    rw [Finset.prod_insert hp_not_mem]
    have hins_dvd : p * P ∣ N := by
      obtain ⟨u, hu⟩ := hp_dvd_quot
      refine ⟨u, ?_⟩
      rw [hN_eq, hu]
      ring
    refine ⟨hins_dvd, ?_⟩
    intro q hq
    have hquot_eq : N / (p * P) = (N / P) / p := by
      rw [mul_comm p P, Nat.div_div_eq_div_mul]
    rw [hquot_eq]
    rcases Finset.mem_insert.mp hq with hqp | hq_s
    · subst q
      intro hp_u
      obtain ⟨u, hu⟩ := hp_dvd_quot
      have hp_pos : 0 < p := hp_prime.pos
      have hu_eq : (N / P) / p = u := by rw [hu, Nat.mul_div_cancel_left u hp_pos]
      rw [hu_eq] at hp_u
      obtain ⟨v, hv⟩ := hp_u
      apply hp_nsq
      refine ⟨P * v, ?_⟩
      rw [hN_eq, hu, hv]
      ring
    · intro hq_u
      apply hcop_quot q hq_s
      obtain ⟨u, hu⟩ := hp_dvd_quot
      have hp_pos : 0 < p := hp_prime.pos
      have hu_eq : (N / P) / p = u := by rw [hu, Nat.mul_div_cancel_left u hp_pos]
      rw [hu_eq] at hq_u
      rw [hu]
      exact dvd_mul_of_dvd_right hq_u p

private noncomputable def dvdInd (d n : ℕ) : ℝ := if d ∣ n then 1 else 0

private noncomputable def exactInd (p n : ℕ) : ℝ := if p ∣ n ∧ ¬ p ^ 2 ∣ n then 1 else 0

private noncomputable def primeWt (p : ℕ) : ℝ := ((p : ℝ) - 1) / ((p : ℝ) ^ 2)

private lemma card_Icc_dvd {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
  have hinj : Function.Injective (fun k : ℕ => d * k) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hd h
  have himg : (Finset.Icc 1 (N / d)).image (fun k => d * k) =
      (Finset.Icc 1 N).filter (fun n => d ∣ n) := by
    ext n
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, dvd_mul_right d k⟩
      · exact le_trans hk1 (Nat.le_mul_of_pos_left k hd)
      · exact le_trans (Nat.mul_le_mul_left d hk2) (Nat.mul_div_le N d)
    · rintro ⟨⟨hn1, hn2⟩, k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      have hk2 : k ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by linarith)
      exact ⟨k, ⟨hk1, hk2⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_dvdInd_bounds {d : ℕ} (hd : 0 < d) (N : ℕ) :
    (N : ℝ) / (d : ℝ) - 1 ≤ ∑ n ∈ Finset.Icc 1 N, dvdInd d n ∧
      ∑ n ∈ Finset.Icc 1 N, dvdInd d n ≤ (N : ℝ) / (d : ℝ) := by
  have hsum : ∑ n ∈ Finset.Icc 1 N, dvdInd d n = ((N / d : ℕ) : ℝ) := by
    unfold dvdInd
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, card_Icc_dvd hd]
  rw [hsum]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h1 : d * (N / d) ≤ N := Nat.mul_div_le N d
  have h2 : N ≤ d * (N / d) + d := by
    have hmod := Nat.div_add_mod N d
    have hlt := Nat.mod_lt N hd
    omega
  have h1r : (d : ℝ) * ((N / d : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
  have h2r : (N : ℝ) ≤ (d : ℝ) * ((N / d : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
    linarith
  · rw [le_div_iff₀ hd_pos]
    linarith

private lemma exactInd_eq_sub {p : ℕ} (_hp : Nat.Prime p) (n : ℕ) :
    exactInd p n = dvdInd p n - dvdInd (p ^ 2) n := by
  unfold exactInd dvdInd
  by_cases h1 : p ∣ n <;> by_cases h2 : p ^ 2 ∣ n
  · simp [h1, h2]
  · simp [h1, h2]
  · exfalso
    apply h1
    rw [sq] at h2
    exact dvd_of_mul_right_dvd h2
  · simp [h1, h2]

private lemma dvdInd_mul_coprime {a b : ℕ} (hcop : Nat.Coprime a b) (n : ℕ) :
    dvdInd a n * dvdInd b n = dvdInd (a * b) n := by
  unfold dvdInd
  have hiff : (a * b ∣ n) ↔ (a ∣ n ∧ b ∣ n) :=
    ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
     fun ⟨ha, hb⟩ => hcop.mul_dvd_of_dvd_of_dvd ha hb⟩
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n <;> simp [hiff, ha, hb]

private lemma sum_exactInd_bounds {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    (N : ℝ) * primeWt p - 1 ≤ ∑ n ∈ Finset.Icc 1 N, exactInd p n ∧
      ∑ n ∈ Finset.Icc 1 N, exactInd p n ≤ (N : ℝ) * primeWt p + 1 := by
  have heq : ∀ n ∈ Finset.Icc 1 N, exactInd p n = dvdInd p n - dvdInd (p ^ 2) n :=
    fun n _ => exactInd_eq_sub hp n
  rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib]
  have hp_pos : 0 < p := hp.pos
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  obtain ⟨hl1, hu1⟩ := sum_dvdInd_bounds hp_pos N
  obtain ⟨hl2, hu2⟩ := sum_dvdInd_bounds hp2_pos N
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hwt : (N : ℝ) / (p : ℝ) - (N : ℝ) / (((p ^ 2 : ℕ) : ℝ)) = (N : ℝ) * primeWt p := by
    unfold primeWt
    push_cast
    field_simp
  exact ⟨by linarith, by linarith⟩

private lemma sum_exactInd_pair_le {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, exactInd p n * exactInd q n ≤
      (N : ℝ) * primeWt p * primeWt q + (if p = q then (N : ℝ) * primeWt p else 0) + 2 := by
  have hwt_nonneg : ∀ r : ℕ, Nat.Prime r → 0 ≤ primeWt r := by
    intro r hr
    unfold primeWt
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.two_le
    exact div_nonneg (by linarith) (sq_nonneg _)
  by_cases hpq : p = q
  · subst q
    simp only [ite_true]
    have hsq : ∀ n ∈ Finset.Icc 1 N, exactInd p n * exactInd p n = exactInd p n := by
      intro n _
      unfold exactInd
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsq]
    have hu := (sum_exactInd_bounds hp N).2
    have hnonneg : 0 ≤ (N : ℝ) * primeWt p * primeWt p :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (hwt_nonneg p hp)) (hwt_nonneg p hp)
    linarith
  · simp only [if_neg hpq, add_zero]
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have hprod : ∀ n ∈ Finset.Icc 1 N,
        exactInd p n * exactInd q n =
          dvdInd (p * q) n - dvdInd (p ^ 2 * q) n - dvdInd (p * q ^ 2) n + dvdInd (p ^ 2 * q ^ 2) n := by
      intro n _
      rw [exactInd_eq_sub hp, exactInd_eq_sub hq]
      have h11 := dvdInd_mul_coprime hcop n
      have h21 := dvdInd_mul_coprime (hcop.pow_left 2) n
      have h12 := dvdInd_mul_coprime (hcop.pow_right 2) n
      have h22 := dvdInd_mul_coprime (hcop.pow 2 2) n
      linear_combination h11 - h21 - h12 + h22
    rw [Finset.sum_congr rfl hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hp_pos : 0 < p := hp.pos
    have hq_pos : 0 < q := hq.pos
    obtain ⟨_, hu11⟩ := sum_dvdInd_bounds (mul_pos hp_pos hq_pos) N
    obtain ⟨hl21, _⟩ := sum_dvdInd_bounds (mul_pos (pow_pos hp_pos 2) hq_pos) N
    obtain ⟨hl12, _⟩ := sum_dvdInd_bounds (mul_pos hp_pos (pow_pos hq_pos 2)) N
    obtain ⟨_, hu22⟩ := sum_dvdInd_bounds (mul_pos (pow_pos hp_pos 2) (pow_pos hq_pos 2)) N
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
    have alg : (N : ℝ) / ((p * q : ℕ) : ℝ) - (N : ℝ) / ((p ^ 2 * q : ℕ) : ℝ) -
        (N : ℝ) / ((p * q ^ 2 : ℕ) : ℝ) + (N : ℝ) / ((p ^ 2 * q ^ 2 : ℕ) : ℝ) =
        (N : ℝ) * primeWt p * primeWt q := by
      unfold primeWt
      push_cast
      field_simp
      ring
    linarith

private lemma variance_bound (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) (N : ℕ) :
    let μ := ∑ p ∈ s, primeWt p
    ∑ n ∈ Finset.Icc 1 N, ((∑ p ∈ s, exactInd p n) - μ) ^ 2 ≤
      (N : ℝ) * μ + 2 * (s.card : ℝ) ^ 2 + 2 * μ * (s.card : ℝ) := by
  intro μ
  have hμ_nonneg : 0 ≤ μ := by
    refine Finset.sum_nonneg fun p hp => ?_
    unfold primeWt
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hs p hp).two_le
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hexpand : ∀ n ∈ Finset.Icc 1 N,
      ((∑ p ∈ s, exactInd p n) - μ) ^ 2 =
        (∑ p ∈ s, exactInd p n) ^ 2 - 2 * μ * (∑ p ∈ s, exactInd p n) + μ ^ 2 :=
    fun _ _ => by ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
  have hfirst : (N : ℝ) * μ - (s.card : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ s, exactInd p n := by
    rw [Finset.sum_comm]
    have hterm : ∀ p ∈ s, (N : ℝ) * primeWt p - 1 ≤ ∑ n ∈ Finset.Icc 1 N, exactInd p n :=
      fun p hp => (sum_exactInd_bounds (hs p hp) N).1
    calc (N : ℝ) * μ - (s.card : ℝ)
        = (∑ p ∈ s, (N : ℝ) * primeWt p) - ∑ _p ∈ s, (1 : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ p ∈ s, ((N : ℝ) * primeWt p - 1) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ p ∈ s, ∑ n ∈ Finset.Icc 1 N, exactInd p n := Finset.sum_le_sum hterm
  have hsecond : ∑ n ∈ Finset.Icc 1 N, (∑ p ∈ s, exactInd p n) ^ 2 ≤
      (N : ℝ) * μ ^ 2 + (N : ℝ) * μ + 2 * (s.card : ℝ) ^ 2 := by
    have hsq_sum : ∀ n ∈ Finset.Icc 1 N,
        (∑ p ∈ s, exactInd p n) ^ 2 = ∑ p ∈ s, ∑ q ∈ s, exactInd p n * exactInd q n := by
      intro n _
      rw [sq, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl hsq_sum, Finset.sum_comm]
    have hswap : ∀ p ∈ s,
        ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ s, exactInd p n * exactInd q n ≤
          (N : ℝ) * primeWt p * μ + (N : ℝ) * primeWt p + 2 * (s.card : ℝ) := by
      intro p hp
      rw [Finset.sum_comm]
      have hq_le : ∀ q ∈ s,
          ∑ n ∈ Finset.Icc 1 N, exactInd p n * exactInd q n ≤
            (N : ℝ) * primeWt p * primeWt q + (if p = q then (N : ℝ) * primeWt p else 0) + 2 :=
        fun q hq => sum_exactInd_pair_le (hs p hp) (hs q hq) N
      refine le_trans (Finset.sum_le_sum hq_le) ?_
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq s p (fun _ => (N : ℝ) * primeWt p), if_pos hp,
          Finset.sum_const, nsmul_eq_mul]
      linarith
    refine le_trans (Finset.sum_le_sum hswap) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmul_mu : ∑ p ∈ s, (N : ℝ) * primeWt p * μ = (N : ℝ) * μ ^ 2 := by
      calc ∑ p ∈ s, (N : ℝ) * primeWt p * μ
          = (∑ p ∈ s, (N : ℝ) * primeWt p) * μ := (Finset.sum_mul _ _ _).symm
        _ = ((N : ℝ) * μ) * μ := by rw [← Finset.mul_sum]
        _ = (N : ℝ) * μ ^ 2 := by ring
    rw [hmul_mu, ← Finset.mul_sum]
    nlinarith
  nlinarith

private lemma half_inv_le_primeWt {p : ℕ} (hp : Nat.Prime p) :
    (1 / 2 : ℝ) * (1 / (p : ℝ)) ≤ primeWt p := by
  unfold primeWt
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [show (1 / 2 : ℝ) * (1 / (p : ℝ)) = (p : ℝ) / (2 * (p : ℝ) ^ 2) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end Helpers

theorem main : H1 → H2 → OMA.R_PartitionParity_ahlgren_even_R1.H1 := by
  intro hds hfrob L hL k F b hqexp
  obtain ⟨f, M, R, c, hmon, hdeg, hsqf, hM, hR, hnilp⟩ := hds L hL k F b hqexp
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := 2 * max (2 * (R : ℝ) + 1) (16 / ε)
  obtain ⟨s, hs_props, hB_le⟩ := hfrob f M B ⟨hmon, hdeg, hsqf⟩ hM
  have hs_prime : ∀ p ∈ s, Nat.Prime p := fun p hp => (hs_props p hp).1
  let μ : ℝ := ∑ p ∈ s, primeWt p
  have hμ_ge : max (2 * (R : ℝ) + 1) (16 / ε) ≤ μ := by
    have hsum_half : (1 / 2 : ℝ) * ∑ p ∈ s, (1 / (p : ℝ)) ≤ μ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp => half_inv_le_primeWt (hs_prime p hp)
    linarith
  have hμ_ge_2R : 2 * (R : ℝ) + 1 ≤ μ := le_trans (le_max_left _ _) hμ_ge
  have hμ_ge_eps : 16 / ε ≤ μ := le_trans (le_max_right _ _) hμ_ge
  have hμ_pos : 0 < μ := by
    have : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    linarith
  have h4_div_μ : 4 / μ ≤ ε / 4 := by
    rw [div_le_div_iff₀ hμ_pos (by positivity)]
    have h16 : 16 ≤ μ * ε := (div_le_iff₀ hε).mp hμ_ge_eps
    linarith
  let C_const : ℝ := 1 + 4 * (2 * (s.card : ℝ) ^ 2 + 2 * μ * (s.card : ℝ)) / (μ ^ 2)
  have hC_pos : 0 < C_const := by
    dsimp [C_const]
    positivity
  let N₀ : ℕ := ⌊2 * C_const / ε⌋₊ + 1
  refine ⟨N₀, fun N hN => ?_⟩
  have hN_pos_nat : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hN_gt : 2 * C_const / ε < (N : ℝ) := by
    have : 2 * C_const / ε < ((⌊2 * C_const / ε⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    exact lt_of_lt_of_le this (by exact_mod_cast hN)
  have hC_div_N : C_const / (N : ℝ) < ε / 2 := by
    rw [div_lt_div_iff₀ hN_pos (by positivity)]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  let Bad := (Finset.Icc 1 N).filter (fun n => Odd (b n))
  have hBad_f_lt : ∀ n ∈ Bad, ∑ p ∈ s, exactInd p n ≤ (R : ℝ) := by
    intro n hn
    obtain ⟨hn_Icc, hodd_bn⟩ := Finset.mem_filter.mp hn
    have hn_pos : 1 ≤ n := (Finset.mem_Icc.mp hn_Icc).1
    let sp := s.filter (fun p => p ∣ n ∧ ¬ p ^ 2 ∣ n)
    have hsum_eq_card : ∑ p ∈ s, exactInd p n = (sp.card : ℝ) := by
      unfold exactInd
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq_card]
    have hcard_lt : sp.card < R := by
      by_contra hge
      have hge' : R ≤ sp.card := by omega
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hge'
      have ht_exact : ∀ p ∈ t, Nat.Prime p ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n := by
        intro p hp
        have hpsp := ht_sub hp
        obtain ⟨hps, hp_dvd, hp_nsq⟩ := Finset.mem_filter.mp hpsp
        exact ⟨hs_prime p hps, hp_dvd, hp_nsq⟩
      obtain ⟨hprod_dvd, hcop_quot⟩ := prod_primes_dvd_exact t ht_exact
      let u := n / ∏ q ∈ t, q
      let l := t.toList
      have hl_len : l.length = R := by rw [Finset.length_toList, ht_card]
      have hl_props : ∀ p ∈ l, Nat.Prime p ∧ ¬ p ∣ M ∧
          Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X := by
        intro p hp
        exact hs_props p (Finset.mem_of_mem_filter p (ht_sub (Finset.mem_toList.mp hp)))
      have hl_cop : ∀ p ∈ l, Nat.Prime p ∧ ¬ p ∣ u := by
        intro p hp
        have hpt := Finset.mem_toList.mp hp
        exact ⟨(ht_exact p hpt).1, hcop_quot p hpt⟩
      have hzero := hnilp l hl_len hl_props u
      rw [hecke_fold_nodup_weighted c _ l u (Finset.nodup_toList t) hl_cop,
          Finset.prod_toList t, Nat.div_mul_cancel hprod_dvd] at hzero
      exact odd_int_zmod2_ne_zero hodd_bn hzero
    exact_mod_cast le_of_lt hcard_lt
  have hBad_sq : (Bad.card : ℝ) * (μ ^ 2 / 4) ≤
      ∑ n ∈ Finset.Icc 1 N, ((∑ p ∈ s, exactInd p n) - μ) ^ 2 := by
    have hsub : Bad ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
    have hterm : ∀ n ∈ Bad, μ ^ 2 / 4 ≤ ((∑ p ∈ s, exactInd p n) - μ) ^ 2 := by
      intro n hn
      have hle := hBad_f_lt n hn
      have hdiff : μ / 2 ≤ μ - ∑ p ∈ s, exactInd p n := by linarith
      nlinarith
    calc (Bad.card : ℝ) * (μ ^ 2 / 4)
        = ∑ _n ∈ Bad, (μ ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Bad, ((∑ p ∈ s, exactInd p n) - μ) ^ 2 := Finset.sum_le_sum hterm
  have hvar := variance_bound s hs_prime N
  have hBad_card_le : (Bad.card : ℝ) ≤
      4 * (N : ℝ) / μ + 4 * (2 * (s.card : ℝ) ^ 2 + 2 * μ * (s.card : ℝ)) / (μ ^ 2) := by
    have hcomb : (Bad.card : ℝ) * (μ ^ 2 / 4) ≤
        (N : ℝ) * μ + 2 * (s.card : ℝ) ^ 2 + 2 * μ * (s.card : ℝ) :=
      le_trans hBad_sq hvar
    have hμ2_pos : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
    rw [← le_div_iff₀ (by positivity : 0 < μ ^ 2 / 4)] at hcomb
    have heq_rhs : ((N : ℝ) * μ + 2 * (s.card : ℝ) ^ 2 + 2 * μ * (s.card : ℝ)) / (μ ^ 2 / 4) =
        4 * (N : ℝ) / μ + 4 * (2 * (s.card : ℝ) ^ 2 + 2 * μ * (s.card : ℝ)) / (μ ^ 2) := by
      field_simp
      ring
    linarith
  have hrange_le : (((Finset.range (N + 1)).filter (fun n => Odd (b n))).card : ℝ) ≤
      1 + (Bad.card : ℝ) := by
    have hsub_ins : (Finset.range (N + 1)).filter (fun n => Odd (b n)) ⊆ insert 0 Bad := by
      intro n hn
      obtain ⟨hn_r, hodd⟩ := Finset.mem_filter.mp hn
      rw [Finset.mem_range] at hn_r
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Finset.mem_insert_self 0 Bad
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, by omega⟩, hodd⟩)
    have hcard_nat : ((Finset.range (N + 1)).filter (fun n => Odd (b n))).card ≤ 1 + Bad.card := by
      have h1 := Finset.card_le_card hsub_ins
      have h2 := Finset.card_insert_le 0 Bad
      omega
    exact_mod_cast hcard_nat
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hN_pos))]
  have hdiv_le : (((Finset.range (N + 1)).filter (fun n => Odd (b n))).card : ℝ) / (N : ℝ) ≤
      4 / μ + C_const / (N : ℝ) := by
    rw [div_le_iff₀ hN_pos]
    have hmul : (4 / μ + C_const / (N : ℝ)) * (N : ℝ) =
        4 * (N : ℝ) / μ + C_const := by
      field_simp
    rw [hmul]
    dsimp [C_const]
    linarith
  linarith

end OMA.R_PartitionParity_ahlgren_even_R1_H1_R1
