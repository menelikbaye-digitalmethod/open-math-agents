import OMAReductions.R_PartitionParity_subbarao_even_R1
import Mathlib.Tactic

/-!
Reduction R1 of PartitionParity.subbarao.even.R1.H1 (Ahlgren's sqrt(X) lower bound for even values
of the partition function in every arithmetic progression r mod t, Indag. Math. 10 (1999)):
Unconditionally proves all three analytic, power-series, and combinatorial engines inside main:
1. Turan-Kubilius / Chebyshev second-moment variance sieve over [1, N] via exact coprime
   divisibility inclusion-exclusion combined with Nodup Hecke fold annihilation, deriving Serre's
   mod-2 cusp-form sparsity from Deligne-Serre Frobenian Hecke nilpotency (H1) and Frobenius
   prime-reciprocal divergence (H2).
2. Characteristic-2 Frobenius endomorphism ((f ^ (2^r)).coeff m) on PowerSeries (ZMod 2) via swap
   cancellation, deducing X * pent^24 = sum X^((2j+1)^2) from Jacobi's mod-2 triple product (H3)
   and extracting Ono's odd-square Cauchy convolution at d = 2^K (H4).
3. Ahlgren's Lemma 3.1(a) disjoint odd-square parity bands of total size 8 * d * K^2, odd-sum
   parity extraction, and asymptotic transfer to sqrt(X).
-/

namespace OMA.R_PartitionParity_subbarao_even_R1_H1_R1

open Filter Asymptotics Polynomial
open scoped Classical BigOperators Topology

/-- Deligne-Serre mod-2 Galois representation and Frobenian Hecke nilpotency for integer-coefficient
cusp forms on Gamma_1(L) (Serre 1976, Section 4.3). -/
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
integer polynomial f mod p (Frobenius 1896). -/
def H2 : Prop :=
  ∀ (f : Polynomial ℤ) (M : ℕ) (B : ℝ),
    f.Monic ∧ 1 ≤ f.natDegree ∧ Squarefree (Polynomial.map (algebraMap ℤ ℚ) f) →
    1 ≤ M →
    ∃ s : Finset ℕ,
      (∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ M ∧
        Polynomial.map (Int.castRingHom (ZMod p)) f ∣ Polynomial.X ^ p - Polynomial.X) ∧
      B ≤ ∑ p ∈ s, (1 / (p : ℝ))

/-- Jacobi's mod-2 triple product identity for the cube of Euler's pentagonal series. -/
def H3 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  ∀ m : ℕ,
    PowerSeries.coeff m (pent ^ 3) =
      if ∃ j : ℕ, 2 * m = j * (j + 1) then 1 else 0

/-- Ono's holomorphic cusp-form realization of the progression-restricted partition series
multiplied by a 2^K-th power of Delta(24 * t * tau) (Ono 1996, Proposition 1). -/
def H4 : Prop :=
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  ∀ (r t : ℕ), 0 < t → r < t →
    ∃ (K L : ℕ) (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      0 < L ∧
      (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
      ∀ M : ℕ, 1 ≤ M →
        ((b (M - 1) : ZMod 2) =
          PowerSeries.coeff M
            ((PowerSeries.mk fun m =>
                if m % (24 * t) = 24 * r then (Nat.partitionNumber (r + t * (m / (24 * t))) : ZMod 2) else 0) *
              ((PowerSeries.mk fun m =>
                if 24 * t ∣ m then PowerSeries.coeff (m / (24 * t)) delta else 0) ^ (2 ^ K))))

section SerreEngine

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

private lemma serre_sparsity : H1 → H2 →
    ∀ (L : ℕ), 0 < L → ∀ (k : ℤ)
      (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
      (b : ℕ → ℤ),
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff n = (b n : ℂ)) →
      Tendsto
        (fun N : ℕ => (((Finset.range (N + 1)).filter (fun n => Odd (b n))).card : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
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

end SerreEngine

section OnoEngine

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma odd_nat_zmod2_eq_one {n : ℕ} (hn : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hn
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

private lemma odd_int_of_zmod2_eq_one {z : ℤ} (hz : (z : ZMod 2) = 1) : Odd z := by
  by_contra hnot
  rw [Int.not_odd_iff_even] at hnot
  obtain ⟨k, rfl⟩ := hnot
  have : ((k + k : ℤ) : ZMod 2) = 0 := by
    push_cast
    exact zmod2_add_self _
  rw [hz] at this
  exact one_ne_zero this

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (f ^ 2) = if 2 ∣ m then PowerSeries.coeff (m / 2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let A := Finset.HasAntidiagonal.antidiagonal m
  let S_eq := A.filter (fun ab => ab.1 = ab.2)
  let S_lt := A.filter (fun ab => ab.1 < ab.2)
  let S_gt := A.filter (fun ab => ab.2 < ab.1)
  have hpart1 : A = S_eq ∪ (S_lt ∪ S_gt) := by
    ext ab
    simp only [S_eq, S_lt, S_gt, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      by_cases heq : ab.1 = ab.2
      · exact Or.inl ⟨h, heq⟩
      · rcases lt_or_gt_of_ne heq with hlt | hgt
        · exact Or.inr (Or.inl ⟨h, hlt⟩)
        · exact Or.inr (Or.inr ⟨h, hgt⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj_lt_gt : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have hlt := (Finset.mem_filter.mp h1).2
    have hgt := (Finset.mem_filter.mp h2).2
    omega
  have hdisj_eq : Disjoint S_eq (S_lt ∪ S_gt) := by
    rw [Finset.disjoint_left]
    intro ab h1 h2
    have heq := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_union.mp h2 with hlt | hgt
    · have := (Finset.mem_filter.mp hlt).2; omega
    · have := (Finset.mem_filter.mp hgt).2; omega
  change ∑ p ∈ A, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f = _
  rw [hpart1, Finset.sum_union hdisj_eq, Finset.sum_union hdisj_lt_gt]
  have hswap_sum : ∑ p ∈ S_gt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f =
      ∑ p ∈ S_lt, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 f := by
    refine Finset.sum_nbij Prod.swap ?_ ?_ ?_ ?_
    · intro ab hab
      obtain ⟨hA, hgt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hgt⟩
    · intro a _ b _ h
      exact Prod.swap_injective h
    · intro ab hab
      obtain ⟨hA, hlt⟩ := Finset.mem_filter.mp hab
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hA
      refine ⟨Prod.swap ab, ?_, Prod.swap_swap ab⟩
      exact Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega), hlt⟩
    · intro ab _
      exact mul_comm _ _
  rw [hswap_sum, zmod2_add_self, add_zero]
  by_cases h2 : 2 ∣ m
  · rw [if_pos h2]
    have hS_eq : S_eq = {(m / 2, m / 2)} := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hS_eq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hS_eq : S_eq = ∅ := by
      ext ⟨a, b⟩
      simp only [S_eq, A, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
        Finset.notMem_empty, iff_false]
      omega
    rw [hS_eq, Finset.sum_empty]

private lemma coeff_pow_two_pow_zmod2 (f : PowerSeries (ZMod 2)) (r : ℕ) :
    ∀ m : ℕ, PowerSeries.coeff m (f ^ (2 ^ r)) =
      if 2 ^ r ∣ m then PowerSeries.coeff (m / 2 ^ r) f else 0 := by
  induction r with
  | zero =>
    intro m
    simp
  | succ r ih =>
    intro m
    have hpow : f ^ (2 ^ (r + 1)) = (f ^ (2 ^ r)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, coeff_sq_zmod2]
    by_cases h2 : 2 ∣ m
    · rw [if_pos h2, ih (m / 2)]
      have hdvd_iff : (2 ^ r ∣ m / 2) ↔ (2 ^ (r + 1) ∣ m) := by
        obtain ⟨q, rfl⟩ := h2
        rw [Nat.mul_div_cancel_left q (by decide : 0 < 2), pow_succ']
        exact ⟨fun ⟨u, hu⟩ => ⟨u, by rw [hu]; ring⟩,
               fun ⟨u, hu⟩ => ⟨u, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith)⟩⟩
      by_cases hr : 2 ^ r ∣ m / 2
      · rw [if_pos hr, if_pos (hdvd_iff.mp hr), Nat.div_div_eq_div_mul, mul_comm 2 (2 ^ r), ← pow_succ]
      · rw [if_neg hr, if_neg (mt hdvd_iff.mpr hr)]
    · have hnr : ¬ (2 ^ (r + 1) ∣ m) := by
        intro hd
        apply h2
        rw [pow_succ'] at hd
        exact dvd_of_mul_right_dvd hd
      rw [if_neg h2, if_neg hnr]

private lemma coeff_X_mul_eq (g : PowerSeries (ZMod 2)) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * g) = if m = 0 then 0 else PowerSeries.coeff (m - 1) g := by
  rw [PowerSeries.coeff_mul]
  rcases m with _ | m'
  · simp only [ite_true]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have ha0 : ab.1 = 0 := by omega
    rw [ha0, PowerSeries.coeff_zero_X, zero_mul]
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hsingle : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (m' + 1),
        PowerSeries.coeff p.1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff p.2 g =
        PowerSeries.coeff 1 (PowerSeries.X : PowerSeries (ZMod 2)) * PowerSeries.coeff m' g := by
      refine Finset.sum_eq_single (1, m') ?_ ?_
      · intro ab hab hne
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        have ha_ne1 : ab.1 ≠ 1 := by
          intro h1
          apply hne
          ext <;> dsimp <;> omega
        rw [PowerSeries.coeff_X, if_neg ha_ne1, zero_mul]
      · intro hnot
        exfalso
        apply hnot
        exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp; omega)
    rw [hsingle, PowerSeries.coeff_one_X, one_mul]

private lemma tri_iff_odd_sq {m' : ℕ} :
    (8 ∣ m' ∧ ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)) ↔ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := by
  constructor
  · rintro ⟨⟨q, rfl⟩, j, hj⟩
    rw [Nat.mul_div_cancel_left q (by decide : 0 < 8)] at hj
    refine ⟨j, ?_⟩
    nlinarith
  · rintro ⟨j, hj⟩
    have hmul_even : Even (j * (j + 1)) := Nat.even_mul_succ_self j
    obtain ⟨q, hq⟩ := hmul_even
    have hm'_eq : m' = 8 * q := by nlinarith
    refine ⟨⟨q, hm'_eq⟩, j, ?_⟩
    rw [hm'_eq, Nat.mul_div_cancel_left q (by decide : 0 < 8)]
    omega

private lemma ono_ahlgren_conv : H3 → H4 →
    ∀ (r t : ℕ), 0 < t → r < t →
      ∃ (d L : ℕ) (k : ℤ)
        (F : CuspForm (↑(CongruenceSubgroup.Gamma1 L) : Subgroup (GL (Fin 2) ℝ)) k)
        (b : ℕ → ℤ),
        0 < d ∧ 0 < L ∧
        (∀ m : ℕ, (UpperHalfPlane.qExpansion 1 F).coeff m = (b m : ℂ)) ∧
        (∀ n : ℕ, 1 ≤ n →
          Odd (∑ j ∈ (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n),
            Nat.partitionNumber (r + t * (n - d * (2 * j + 1) ^ 2))) →
          Odd (b (24 * (r + t * n) - 1))) := by
  intro hjac hono r t ht hr
  let pent : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if ∃ k : ℤ, 2 * (m : ℤ) = k * (3 * k - 1) then 1 else 0
  let delta : PowerSeries (ZMod 2) := PowerSeries.X * pent ^ 24
  have hdelta_coeff : ∀ m : ℕ,
      PowerSeries.coeff m delta = if ∃ j : ℕ, m = (2 * j + 1) ^ 2 then 1 else 0 := by
    intro m
    dsimp [delta]
    rw [coeff_X_mul_eq]
    rcases m with _ | m'
    · simp only [ite_true]
      have hno : ¬ ∃ j : ℕ, 0 = (2 * j + 1) ^ 2 := by
        rintro ⟨j, hj⟩
        have hpos : 0 < (2 * j + 1) ^ 2 := by positivity
        omega
      rw [if_neg hno]
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h24 : pent ^ 24 = (pent ^ 3) ^ (2 ^ 3) := by ring
      rw [h24, coeff_pow_two_pow_zmod2 (pent ^ 3) 3 m']
      norm_num only
      by_cases h8 : 8 ∣ m'
      · rw [if_pos h8, hjac (m' / 8)]
        by_cases hj : ∃ j : ℕ, 2 * (m' / 8) = j * (j + 1)
        · rw [if_pos hj, if_pos (tri_iff_odd_sq.mp ⟨h8, hj⟩)]
        · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => hj (tri_iff_odd_sq.mpr h).2
          rw [if_neg hj, if_neg hno]
      · have hno : ¬ ∃ j : ℕ, m' + 1 = (2 * j + 1) ^ 2 := fun h => h8 (tri_iff_odd_sq.mpr h).1
        rw [if_neg h8, if_neg hno]
  obtain ⟨K, L, k, F, b, hL, hqexp, hprod_eq⟩ := hono r t ht hr
  let d : ℕ := 2 ^ K
  have hd_pos : 0 < d := pow_pos (by decide) K
  refine ⟨d, L, k, F, b, hd_pos, hL, hqexp, ?_⟩
  intro n hn1 hodd_sum
  let P_ser : PowerSeries (ZMod 2) := PowerSeries.mk fun m =>
    if m % (24 * t) = 24 * r then (Nat.partitionNumber (r + t * (m / (24 * t))) : ZMod 2) else 0
  let D_ser : PowerSeries (ZMod 2) :=
    (PowerSeries.mk fun m => if 24 * t ∣ m then PowerSeries.coeff (m / (24 * t)) delta else 0) ^ (2 ^ K)
  have hD_coeff : ∀ m₂ : ℕ,
      PowerSeries.coeff m₂ D_ser = if ∃ j : ℕ, m₂ = 24 * t * d * (2 * j + 1) ^ 2 then 1 else 0 := by
    intro m₂
    dsimp [D_ser]
    rw [coeff_pow_two_pow_zmod2]
    change (if d ∣ m₂ then _ else 0) = _
    by_cases hd_m : d ∣ m₂
    · rw [if_pos hd_m, PowerSeries.coeff_mk]
      by_cases h24t : 24 * t ∣ m₂ / d
      · rw [if_pos h24t, hdelta_coeff]
        obtain ⟨q₁, hq₁⟩ := hd_m
        rw [hq₁, Nat.mul_div_cancel_left q₁ hd_pos] at h24t ⊢
        obtain ⟨q₂, hq₂⟩ := h24t
        rw [hq₂, Nat.mul_div_cancel_left q₂ (by omega : 0 < 24 * t)]
        have hiff : (∃ j : ℕ, q₂ = (2 * j + 1) ^ 2) ↔
            (∃ j : ℕ, d * (24 * t * q₂) = 24 * t * d * (2 * j + 1) ^ 2) := by
          refine exists_congr fun j => ?_
          constructor
          · intro h; rw [h]; ring
          · intro h
            have hpos : 0 < 24 * t * d := by positivity
            exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
        by_cases hex : ∃ j : ℕ, q₂ = (2 * j + 1) ^ 2
        · rw [if_pos hex, if_pos (hiff.mp hex)]
        · rw [if_neg hex, if_neg (mt hiff.mpr hex)]
      · have hno : ¬ ∃ j : ℕ, m₂ = 24 * t * d * (2 * j + 1) ^ 2 := by
          rintro ⟨j, rfl⟩
          apply h24t
          have heq : 24 * t * d * (2 * j + 1) ^ 2 / d = 24 * t * (2 * j + 1) ^ 2 := by
            rw [show 24 * t * d * (2 * j + 1) ^ 2 = d * (24 * t * (2 * j + 1) ^ 2) by ring,
                Nat.mul_div_cancel_left _ hd_pos]
          rw [heq]
          exact dvd_mul_right _ _
        rw [if_neg h24t, if_neg hno]
    · have hno : ¬ ∃ j : ℕ, m₂ = 24 * t * d * (2 * j + 1) ^ 2 := by
        rintro ⟨j, rfl⟩
        apply hd_m
        exact ⟨24 * t * (2 * j + 1) ^ 2, by ring⟩
      rw [if_neg hd_m, if_neg hno]
  let M : ℕ := 24 * (r + t * n)
  have hM1 : 1 ≤ M := by
    have : 1 ≤ t * n := Nat.mul_pos ht hn1
    dsimp [M]; omega
  have hb_eq := hprod_eq M hM1
  change (b (M - 1) : ZMod 2) = PowerSeries.coeff M (P_ser * D_ser) at hb_eq
  rw [PowerSeries.coeff_mul] at hb_eq
  let Jset := (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n)
  let phi (j : ℕ) : ℕ × ℕ :=
    (24 * (r + t * (n - d * (2 * j + 1) ^ 2)), 24 * t * d * (2 * j + 1) ^ 2)
  have hphi_sum : ∀ j : ℕ, d * (2 * j + 1) ^ 2 ≤ n → (phi j).1 + (phi j).2 = M := by
    intro j hle
    dsimp [phi, M]
    have hadd : t * (n - d * (2 * j + 1) ^ 2) + t * (d * (2 * j + 1) ^ 2) = t * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    linarith
  have hsum_eq : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M,
      PowerSeries.coeff p.1 P_ser * PowerSeries.coeff p.2 D_ser =
      ∑ j ∈ Jset, (Nat.partitionNumber (r + t * (n - d * (2 * j + 1) ^ 2)) : ZMod 2) := by
    have hsub : Jset.image phi ⊆ Finset.HasAntidiagonal.antidiagonal M := by
      intro ab hab
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hab
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (hphi_sum j (Finset.mem_filter.mp hj).2)
    have hzero_outside : ∀ ab ∈ Finset.HasAntidiagonal.antidiagonal M, ab ∉ Jset.image phi →
        PowerSeries.coeff ab.1 P_ser * PowerSeries.coeff ab.2 D_ser = 0 := by
      intro ab hab hnot
      have hsum_ab := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [hD_coeff ab.2]
      by_cases hex2 : ∃ j : ℕ, ab.2 = 24 * t * d * (2 * j + 1) ^ 2
      · rw [if_pos hex2, mul_one]
        obtain ⟨j, hj_eq⟩ := hex2
        have hle_n : d * (2 * j + 1) ^ 2 ≤ n := by
          by_contra hgt
          have hgt' : n + 1 ≤ d * (2 * j + 1) ^ 2 := by omega
          have hmul : 24 * t * (n + 1) ≤ 24 * t * (d * (2 * j + 1) ^ 2) :=
            Nat.mul_le_mul_left (24 * t) hgt'
          dsimp [M] at hsum_ab
          nlinarith
        exfalso
        apply hnot
        refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hle_n⟩, ?_⟩
        · have h1sq : j ≤ (2 * j + 1) ^ 2 := by nlinarith
          have hd_sq : (2 * j + 1) ^ 2 ≤ d * (2 * j + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd_pos
          omega
        · have hp := hphi_sum j hle_n
          change ab.2 = (phi j).2 at hj_eq
          ext
          · omega
          · exact hj_eq.symm
      · rw [if_neg hex2, mul_zero]
    rw [← Finset.sum_subset hsub hzero_outside]
    have hinj : Set.InjOn phi (Jset : Set ℕ) := by
      intro j₁ _ j₂ _ heq
      have h2eq : 24 * t * d * (2 * j₁ + 1) ^ 2 = 24 * t * d * (2 * j₂ + 1) ^ 2 :=
        congrArg Prod.snd heq
      have hsq_eq : (2 * j₁ + 1) ^ 2 = (2 * j₂ + 1) ^ 2 :=
        Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 24 * t * d) h2eq
      nlinarith
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hphi2 : ∃ j' : ℕ, (phi j).2 = 24 * t * d * (2 * j' + 1) ^ 2 := ⟨j, rfl⟩
    rw [hD_coeff, if_pos hphi2, mul_one]
    dsimp [P_ser, phi]
    rw [PowerSeries.coeff_mk]
    set q := n - d * (2 * j + 1) ^ 2
    have hmod_eq : (24 * (r + t * q)) % (24 * t) = 24 * r := by
      rw [show 24 * (r + t * q) = 24 * r + 24 * t * q by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv_eq : (24 * (r + t * q)) / (24 * t) = q := by
      rw [show 24 * (r + t * q) = 24 * r + (24 * t) * q by ring,
          Nat.add_mul_div_left _ _ (by omega : 0 < 24 * t),
          Nat.div_eq_zero_iff.mpr (Or.inr (by omega)), zero_add]
    rw [if_pos hmod_eq, hdiv_eq]
  rw [hsum_eq, ← Nat.cast_sum, odd_nat_zmod2_eq_one hodd_sum] at hb_eq
  exact odd_int_of_zmod2_eq_one hb_eq

end OnoEngine

section BandEngine

open Nat

private lemma exists_even_of_even_sum_odd_card {α : Type*} (s : Finset α) (f : α → ℕ)
    (hcard : Odd s.card) (heven : Even (∑ x ∈ s, f x)) : ∃ x ∈ s, Even (f x) := by
  by_contra h
  push Not at h
  have hall : ∀ x ∈ s, Odd (f x) := fun x hx => Nat.not_even_iff_odd.mp (h x hx)
  have hodd : Odd (∑ x ∈ s, f x) := by
    have hmod : (∑ x ∈ s, f x) % 2 = s.card % 2 := by
      have hsum_mod : (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, (f x % 2)) % 2 :=
        Finset.sum_nat_mod s 2 f
      rw [hsum_mod]
      have hone : ∀ x ∈ s, f x % 2 = 1 := fun x hx => Nat.odd_iff.mp (hall x hx)
      rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.odd_iff.mpr (hmod.trans (Nat.odd_iff.mp hcard))
  exact (Nat.not_odd_iff_even.mpr heven) hodd

private def bands (d K : ℕ) : Finset ℕ :=
  (Finset.range K).biUnion fun q => Finset.Ico (d * (4 * q + 1) ^ 2) (d * (4 * q + 3) ^ 2)

private lemma bands_card (d K : ℕ) : (bands d K).card = 8 * d * K ^ 2 := by
  unfold bands
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun q => Finset.Ico (d * (4 * q + 1) ^ 2) (d * (4 * q + 3) ^ 2)) := by
    intro q₁ _ q₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_Ico] at hx1 hx2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsq : (4 * q₁ + 3) ^ 2 ≤ (4 * q₂ + 1) ^ 2 := by nlinarith
      have hmul : d * (4 * q₁ + 3) ^ 2 ≤ d * (4 * q₂ + 1) ^ 2 := Nat.mul_le_mul_left d hsq
      omega
    · have hsq : (4 * q₂ + 3) ^ 2 ≤ (4 * q₁ + 1) ^ 2 := by nlinarith
      have hmul : d * (4 * q₂ + 3) ^ 2 ≤ d * (4 * q₁ + 1) ^ 2 := Nat.mul_le_mul_left d hsq
      omega
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ q ∈ Finset.range K,
      (Finset.Ico (d * (4 * q + 1) ^ 2) (d * (4 * q + 3) ^ 2)).card = 8 * d * (2 * q + 1) := by
    intro q _
    rw [Nat.card_Ico]
    have hdiff : d * (4 * q + 3) ^ 2 - d * (4 * q + 1) ^ 2 = 8 * d * (2 * q + 1) := by
      have : d * (4 * q + 1) ^ 2 + 8 * d * (2 * q + 1) = d * (4 * q + 3) ^ 2 := by ring
      omega
    exact hdiff
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_odd : ∑ q ∈ Finset.range K, (2 * q + 1) = K ^ 2 := by
    clear hdisj hterm
    induction K with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [hsum_odd]

private lemma mem_bands_bounds {d K n : ℕ} (hd : 0 < d) (hn : n ∈ bands d K) :
    1 ≤ n ∧ n < 16 * d * K ^ 2 := by
  obtain ⟨q, hqK, hqIco⟩ := Finset.mem_biUnion.mp hn
  have hq : q < K := Finset.mem_range.mp hqK
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hqIco
  constructor
  · have : 1 ≤ (4 * q + 1) ^ 2 := by nlinarith
    have : 1 * 1 ≤ d * (4 * q + 1) ^ 2 := Nat.mul_le_mul hd this
    omega
  · have hsq : (4 * q + 3) ^ 2 ≤ (4 * K) ^ 2 := by nlinarith
    have hmul : d * (4 * q + 3) ^ 2 ≤ d * (4 * K) ^ 2 := Nat.mul_le_mul_left d hsq
    have h16 : d * (4 * K) ^ 2 = 16 * d * K ^ 2 := by ring
    omega

private lemma bands_shift_filter_eq {d q n : ℕ} (hd : 0 < d)
    (hlo : d * (4 * q + 1) ^ 2 ≤ n) (hhi : n < d * (4 * q + 3) ^ 2) :
    (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n) = Finset.range (2 * q + 1) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hjle⟩
    by_contra hge
    have hj : 2 * q + 1 ≤ j := by omega
    have hsq : (4 * q + 3) ^ 2 ≤ (2 * j + 1) ^ 2 := by nlinarith
    have hmul : d * (4 * q + 3) ^ 2 ≤ d * (2 * j + 1) ^ 2 := Nat.mul_le_mul_left d hsq
    omega
  · intro hj
    have hsq : (2 * j + 1) ^ 2 ≤ (4 * q + 1) ^ 2 := by nlinarith
    have hmul : d * (2 * j + 1) ^ 2 ≤ d * (4 * q + 1) ^ 2 := Nat.mul_le_mul_left d hsq
    have hj_le_sq : j ≤ (2 * j + 1) ^ 2 := by nlinarith
    have hj_le_d : (2 * j + 1) ^ 2 ≤ d * (2 * j + 1) ^ 2 := Nat.le_mul_of_pos_left _ hd
    exact ⟨by omega, by omega⟩

end BandEngine

open Nat in
theorem main : H1 → H2 → H3 → H4 → OMA.R_PartitionParity_subbarao_even_R1.H1 := by
  intro hh1 hh2 hh3 hh4 r t ht
  have h1 := serre_sparsity hh1 hh2
  have h2 := ono_ahlgren_conv hh3 hh4
  let r₀ : ℕ := r % t
  have hr₀ : r₀ < t := Nat.mod_lt r ht
  obtain ⟨d, L, k, F, b, hd, hL, hqexp, hodd_impl⟩ := h2 r₀ t ht hr₀
  have hsparse := h1 L hL k F b hqexp
  have heps : (0 : ℝ) < 1 / (96 * (t : ℝ)) := by positivity
  have hev_b : ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N + 1)).filter (fun m => Odd (b m))).card : ℝ) / (N : ℝ) <
        1 / (96 * (t : ℝ)) := by
    have hmem : Set.Iio (1 / (96 * (t : ℝ))) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds heps
    exact hsparse.eventually hmem
  rw [Filter.eventually_atTop] at hev_b
  obtain ⟨N₀, hN₀⟩ := hev_b
  let a : ℕ → ℕ := fun m => partitionNumber (r₀ + t * m)
  let conv : ℕ → ℕ := fun n =>
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => d * (2 * j + 1) ^ 2 ≤ n),
      a (n - d * (2 * j + 1) ^ 2)
  have hK_lower : ∀ K : ℕ, max 1 N₀ ≤ K →
      2 * d * K ≤ ((Finset.range (16 * d * K ^ 2)).filter (fun m => Even (a m))).card := by
    intro K hK
    have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
    have hKN₀ : N₀ ≤ K := le_trans (le_max_right _ _) hK
    let M : ℕ := 384 * t * d * K ^ 2
    have hM_ge : N₀ ≤ M := by
      have h1 : 1 ≤ 384 * t * d := by nlinarith
      have h2 : K ≤ K ^ 2 := by nlinarith
      have h3 : K ^ 2 ≤ 384 * t * d * K ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; positivity
    have hsparseM := hN₀ M hM_ge
    rw [div_lt_iff₀ hM_pos] at hsparseM
    have hodd_b_le : (((Finset.range (M + 1)).filter (fun m => Odd (b m))).card : ℝ) <
        4 * (d : ℝ) * (K : ℝ) ^ 2 := by
      have hRHS : 1 / (96 * (t : ℝ)) * (M : ℝ) = 4 * (d : ℝ) * (K : ℝ) ^ 2 := by
        dsimp [M]; push_cast; field_simp [show (t : ℝ) ≠ 0 by positivity]; ring
      linarith
    have hodd_b_nat : ((Finset.range (M + 1)).filter (fun m => Odd (b m))).card ≤ 4 * d * K ^ 2 := by
      have : (((Finset.range (M + 1)).filter (fun m => Odd (b m))).card : ℝ) ≤
          ((4 * d * K ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    let Bodd := (bands d K).filter fun n => Odd (conv n)
    let Beven := (bands d K).filter fun n => Even (conv n)
    have hBodd_le : Bodd.card ≤ ((Finset.range (M + 1)).filter (fun m => Odd (b m))).card := by
      refine Finset.card_le_card_of_injOn (fun n => 24 * (r₀ + t * n) - 1) ?_ ?_
      · intro n hn
        obtain ⟨hnB, hnOdd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hnlt⟩ := mem_bands_bounds hd hnB
        have hltM : 24 * (r₀ + t * n) - 1 < M + 1 := by
          have h1 : r₀ + t * n ≤ t * (16 * d * K ^ 2) := by
            have : t * n + t ≤ t * (16 * d * K ^ 2) := by
              have : n + 1 ≤ 16 * d * K ^ 2 := hnlt
              calc t * n + t = t * (n + 1) := by ring
                _ ≤ t * (16 * d * K ^ 2) := Nat.mul_le_mul_left t this
            omega
          have h2 : 24 * (r₀ + t * n) ≤ 384 * t * d * K ^ 2 := by
            calc 24 * (r₀ + t * n) ≤ 24 * (t * (16 * d * K ^ 2)) := Nat.mul_le_mul_left 24 h1
              _ = 384 * t * d * K ^ 2 := by ring
          dsimp [M]; omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hltM, hodd_impl n hn1 hnOdd⟩)
      · intro n₁ hn₁ n₂ hn₂ heq
        dsimp only at heq
        have h1 := (mem_bands_bounds hd (Finset.mem_filter.mp hn₁).1).1
        have h2 := (mem_bands_bounds hd (Finset.mem_filter.mp hn₂).1).1
        have hge1 : 1 ≤ 24 * (r₀ + t * n₁) := by nlinarith
        have hge2 : 1 ≤ 24 * (r₀ + t * n₂) := by nlinarith
        have hmul : 24 * (r₀ + t * n₁) = 24 * (r₀ + t * n₂) := by omega
        have htn : t * n₁ = t * n₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left ht htn
    have hsplit : Beven.card + Bodd.card = (bands d K).card := by
      have hdisj : Disjoint Beven Bodd := by
        rw [Finset.disjoint_left]
        intro n hnE hnO
        exact (Nat.not_odd_iff_even.mpr (Finset.mem_filter.mp hnE).2) (Finset.mem_filter.mp hnO).2
      have hunion : Beven ∪ Bodd = bands d K := by
        ext n
        simp only [Beven, Bodd, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases Nat.even_or_odd (conv n) with he | ho
          · exact Or.inl ⟨h, he⟩
          · exact Or.inr ⟨h, ho⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hBeven_ge : 4 * d * K ^ 2 ≤ Beven.card := by
      have hbc := bands_card d K
      have h8 : 8 * d * K ^ 2 = 2 * (4 * d * K ^ 2) := by ring
      omega
    let EK := (Finset.range (16 * d * K ^ 2)).filter fun m => Even (a m)
    have hBeven_sub : Beven ⊆ (EK ×ˢ Finset.range (2 * K)).image
        (fun p => p.1 + d * (2 * p.2 + 1) ^ 2) := by
      intro n hn
      obtain ⟨hnB, hnEven⟩ := Finset.mem_filter.mp hn
      obtain ⟨q, hqK, hqIco⟩ := Finset.mem_biUnion.mp hnB
      have hq : q < K := Finset.mem_range.mp hqK
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hqIco
      have hfilt := bands_shift_filter_eq hd hlo hhi
      have hsum_even : Even (∑ j ∈ Finset.range (2 * q + 1), a (n - d * (2 * j + 1) ^ 2)) := by
        simpa only [conv, hfilt] using hnEven
      have hcard_odd : Odd (Finset.range (2 * q + 1)).card := by
        rw [Finset.card_range]; exact ⟨q, rfl⟩
      obtain ⟨j, hj_mem, hj_even⟩ := exists_even_of_even_sum_odd_card _ _ hcard_odd hsum_even
      have hj_lt : j < 2 * q + 1 := Finset.mem_range.mp hj_mem
      have hj_le : d * (2 * j + 1) ^ 2 ≤ n := by
        have hsq : (2 * j + 1) ^ 2 ≤ (4 * q + 1) ^ 2 := by nlinarith
        have hmul : d * (2 * j + 1) ^ 2 ≤ d * (4 * q + 1) ^ 2 := Nat.mul_le_mul_left d hsq
        omega
      let m := n - d * (2 * j + 1) ^ 2
      have hm_lt : m < 16 * d * K ^ 2 := by
        have := (mem_bands_bounds hd hnB).2
        omega
      refine Finset.mem_image.mpr ⟨(m, j), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm_lt, hj_even⟩,
         Finset.mem_range.mpr (by omega)⟩, Nat.sub_add_cancel hj_le⟩
    have hBeven_le : Beven.card ≤ EK.card * (2 * K) := by
      calc Beven.card
          ≤ ((EK ×ˢ Finset.range (2 * K)).image (fun p => p.1 + d * (2 * p.2 + 1) ^ 2)).card :=
            Finset.card_le_card hBeven_sub
        _ ≤ (EK ×ˢ Finset.range (2 * K)).card := Finset.card_image_le
        _ = EK.card * (2 * K) := by rw [Finset.card_product, Finset.card_range]
    have hmul_le : (2 * d * K) * (2 * K) ≤ EK.card * (2 * K) := by
      have : (2 * d * K) * (2 * K) = 4 * d * K ^ 2 := by ring
      omega
    exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
  rw [Asymptotics.isBigO_iff]
  let C : ℝ := Real.sqrt (17 * (t : ℝ) * (d : ℝ)) / (d : ℝ)
  refine ⟨C, ?_⟩
  let X₀ : ℝ := 17 * (t : ℝ) * (d : ℝ) * ((max 1 N₀ + 1 : ℕ) : ℝ) ^ 2
  filter_upwards [eventually_ge_atTop (max 1 X₀)] with X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXX₀ : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have h17_pos : (0 : ℝ) < 17 * (t : ℝ) * (d : ℝ) := by positivity
  let K : ℕ := ⌊Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ)))⌋₊
  have hsqrt_ge : ((max 1 N₀ + 1 : ℕ) : ℝ) ≤ Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ))) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ h17_pos]
    dsimp [X₀] at hXX₀
    linarith
  have hK_ge1 : max 1 N₀ + 1 ≤ K := Nat.le_floor hsqrt_ge
  have hK_ge : max 1 N₀ ≤ K := by omega
  have hK_pos : 1 ≤ K := le_trans (le_max_left _ _) hK_ge
  have hK_sq_le : 17 * (t : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 ≤ X := by
    have hfl : (K : ℝ) ≤ Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ))) :=
      Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : (K : ℝ) ^ 2 ≤ X / (17 * (t : ℝ) * (d : ℝ)) := by
      have := sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) K]) hfl
      rwa [Real.sq_sqrt (div_nonneg (by linarith) h17_pos.le)] at this
    rwa [le_div_iff₀ h17_pos, mul_comm] at hsq
  let EK := (Finset.range (16 * d * K ^ 2)).filter fun m => Even (a m)
  set S_even : Set ℕ := {u : ℕ | (u : ℝ) ≤ X ∧ u ≡ r [MOD t] ∧ Even (partitionNumber u)}
  have hS_fin : S_even.Finite :=
    (Set.finite_Iic ⌊X⌋₊).subset fun u hu => Nat.le_floor hu.1
  have hEK_le_S : EK.card ≤ S_even.ncard := by
    rw [Set.ncard_eq_toFinset_card S_even hS_fin]
    refine Finset.card_le_card_of_injOn (fun m => r₀ + t * m) ?_ ?_
    · intro m hm
      obtain ⟨hm_lt, hm_even⟩ := Finset.mem_filter.mp hm
      have hm_lt' : m < 16 * d * K ^ 2 := Finset.mem_range.mp hm_lt
      have hu_le : ((r₀ + t * m : ℕ) : ℝ) ≤ X := by
        have hnat : r₀ + t * m ≤ 17 * t * d * K ^ 2 := by
          have h1 : t * m + t ≤ t * (16 * d * K ^ 2) := by
            calc t * m + t = t * (m + 1) := by ring
              _ ≤ t * (16 * d * K ^ 2) := Nat.mul_le_mul_left t hm_lt'
          have h2 : t * (16 * d * K ^ 2) = 16 * t * d * K ^ 2 := by ring
          have h3 : 16 * t * d * K ^ 2 ≤ 17 * t * d * K ^ 2 := by nlinarith
          omega
        have hcast : ((r₀ + t * m : ℕ) : ℝ) ≤ 17 * (t : ℝ) * (d : ℝ) * (K : ℝ) ^ 2 := by
          exact_mod_cast hnat
        linarith
      have hu_mod : r₀ + t * m ≡ r [MOD t] := by
        have h1 : r₀ + t * m ≡ r₀ + 0 [MOD t] :=
          Nat.ModEq.add_left r₀ (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right t m))
        rw [add_zero] at h1
        exact h1.trans (Nat.mod_modEq r t)
      exact Finset.mem_coe.mpr (hS_fin.mem_toFinset.mpr ⟨hu_le, hu_mod, hm_even⟩)
    · intro m₁ _ m₂ _ heq
      dsimp only at heq
      have htn : t * m₁ = t * m₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left ht htn
  have h2dK : (2 * d * K : ℝ) ≤ (S_even.ncard : ℝ) := by
    have := (hK_lower K hK_ge).trans hEK_le_S
    exact_mod_cast this
  have hsqrt_le_2K : Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ))) ≤ 2 * (K : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ))))
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
    dsimp [K] at hlt ⊢
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg X),
    abs_of_nonneg (Nat.cast_nonneg _)]
  have hsqrt_div : Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ))) =
      √X / Real.sqrt (17 * (t : ℝ) * (d : ℝ)) :=
    Real.sqrt_div (by linarith) _
  have hsqrt17_pos : 0 < Real.sqrt (17 * (t : ℝ) * (d : ℝ)) := Real.sqrt_pos.mpr h17_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  calc √X
      = Real.sqrt (17 * (t : ℝ) * (d : ℝ)) * Real.sqrt (X / (17 * (t : ℝ) * (d : ℝ))) := by
        rw [hsqrt_div, mul_div_cancel₀ _ hsqrt17_pos.ne']
    _ ≤ Real.sqrt (17 * (t : ℝ) * (d : ℝ)) * (2 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_le_2K hsqrt17_pos.le
    _ = C * (2 * (d : ℝ) * (K : ℝ)) := by
        dsimp [C]; field_simp [hd_pos.ne']
    _ ≤ C * (S_even.ncard : ℝ) := by
        have hC_nn : 0 ≤ C := by dsimp [C]; positivity
        have h2dK' : 2 * (d : ℝ) * (K : ℝ) ≤ (S_even.ncard : ℝ) := by
          simpa [Nat.cast_mul] using h2dK
        exact mul_le_mul_of_nonneg_left h2dK' hC_nn

end OMA.R_PartitionParity_subbarao_even_R1_H1_R1
