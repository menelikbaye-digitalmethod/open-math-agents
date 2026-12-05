import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2: hypothesis H2 of reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1
-- Credit: @carterleffen

/-!
# Multidimensional Selberg Sieve Diagonalization and Maynard Quadratic Forms Q1 and Q2

Proves `OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2`: given an antitone product weight `g` supported on `[0, r^(1/4)]` with
1D discrete sums `S1`, `S2` and bounded discrete first/second moments `μ ≤ 1/3`, `σ² ≤ 2 r^(1/2)`,
the Möbius-inverted Selberg sieve weights `lam` satisfy:

1. `|Q1 - S2 ^ r| ≤ (20 * r ^ 2 / D₀ + 20 / √r) * S2 ^ r`, and
2. `|Q2(i₀) - S2 ^ (r - 1) * S1 ^ 2| ≤ (200 * r ^ 2 / D₀ + 20 / √r) * (S2 ^ (r - 1) * S1 ^ 2)`
   for every coordinate `i₀ : Fin r`.

The proof carries out exact Selberg diagonalization for both `Q1` (in `1 / d`) and `Q2`
(in `1 / φ(d)` via `phi2`), decouples the product support `∏ d_i ≤ R` using discrete Chebyshev
concentration, and bounds pairwise coprimality losses via `∑_{p > D₀} 1 / (p - 1)^2 ≪ 1 / D₀`.
-/

namespace SelbergPart2

open Finset Filter Real
open scoped Classical

/- ## Section 1: Squarefree Tuples, `phi2`, and Elementary Tail Bounds -/

lemma squarefree_prod_iff {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) :
    Squarefree (∏ i ∈ s, d i) ↔
      (∀ i ∈ s, Squarefree (d i)) ∧ (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (d i) (d j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    have hpos_s : ∀ i ∈ s, 1 ≤ d i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    rw [ih hpos_s, Nat.coprime_prod_right_iff]
    constructor
    · rintro ⟨hcop, hsqa, hsqs, hpair⟩
      refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · exact hsqa
        · exact hsqs i his
      · rcases Finset.mem_insert.mp hi with rfl | his <;>
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · exact absurd rfl hij
        · exact hcop j hjs
        · exact (hcop i his).symm
        · exact hpair i his j hjs hij
    · rintro ⟨hsq, hpair⟩
      refine ⟨fun j hj => hpair a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj)),
        hsq a (Finset.mem_insert_self a s),
        fun i hi => hsq i (Finset.mem_insert_of_mem hi),
        fun i hi j hj hij => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij⟩

lemma totient_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) :
    (∏ i ∈ s, d i).totient = ∏ i ∈ s, (d i).totient := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff] at hsq
    rw [Nat.totient_mul hsq.1, ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi)) hsq.2.2]

lemma moebius_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) :
    ArithmeticFunction.moebius (∏ i ∈ s, d i) = ∏ i ∈ s, ArithmeticFunction.moebius (d i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff] at hsq
    rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius hsq.1,
      ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi)) hsq.2.2]

def phi2 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, (p - 2)

lemma phi2_one : phi2 1 = 1 := by simp [phi2]

lemma phi2_prime {p : ℕ} (hp : p.Prime) : phi2 p = p - 2 := by
  simp [phi2, hp.primeFactors]

lemma phi2_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    phi2 (a * b) = phi2 a * phi2 b := by
  dsimp only [phi2]
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma phi2_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) :
    phi2 (∏ i ∈ s, d i) = ∏ i ∈ s, phi2 (d i) := by
  induction s using Finset.induction_on with
  | empty => simp [phi2]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff] at hsq
    have ha0 : d a ≠ 0 := by have := hpos a (Finset.mem_insert_self a s); omega
    have hs0 : (∏ i ∈ s, d i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => by have := hpos i (Finset.mem_insert_of_mem hi); omega
    rw [phi2_mul_of_coprime ha0 hs0 hsq.1,
      ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi)) hsq.2.2]

lemma phi2_pos {n : ℕ} (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) : 1 ≤ phi2 n := by
  dsimp only [phi2]
  exact Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (by have := hodd p hp; omega)

lemma primeFactors_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  have hs_pos : (∏ p ∈ s, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => (hs p hp).ne_zero
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hqdvd, _⟩
    obtain ⟨p, hps, hqp⟩ := (hq.prime.dvd_finsetProd_iff id).mp hqdvd
    exact ((Nat.prime_dvd_prime_iff_eq hq (hs p hps)).mp hqp) ▸ hps
  · intro hqs
    exact ⟨hs q hqs, Finset.dvd_prod_of_mem _ hqs, hs_pos⟩

lemma prod_inj_on_powerset_primes {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (P.powerset : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  dsimp only at heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hs₁ hs₂
  rw [← primeFactors_prod_primes (fun p hp => hP p (hs₁ hp)),
      ← primeFactors_prod_primes (fun p hp => hP p (hs₂ hp)), heq]

lemma divisors_eq_powerset_image {n : ℕ} (hsq : Squarefree n) :
    n.divisors = n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  ext d
  rw [Nat.mem_divisors, Finset.mem_image]
  constructor
  · rintro ⟨hdvd, _⟩
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0),
      Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdvd)⟩
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_powerset] at hs
    refine ⟨?_, hn0⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hs

lemma totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
  have hsqp : Squarefree (∏ p ∈ n.primeFactors, p) := by
    rwa [Nat.prod_primeFactors_of_squarefree hsq]
  rw [totient_prod_of_squarefree _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) hsqp]
  exact Finset.prod_congr rfl fun p hp => Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)

lemma sum_divisors_phi2 {n : ℕ} (hsq : Squarefree n) (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) :
    ∑ u ∈ n.divisors, phi2 u = n.totient := by
  rw [divisors_eq_powerset_image hsq,
    Finset.sum_image (prod_inj_on_powerset_primes fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have hrew : ∀ s ∈ n.primeFactors.powerset, phi2 (∏ p ∈ s, p) = ∏ p ∈ s, (p - 2) := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    dsimp only [phi2]
    rw [primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hs hp)]
  rw [Finset.sum_congr rfl hrew, ← Finset.prod_one_add, totient_eq_prod_primeFactors_of_squarefree hsq]
  apply Finset.prod_congr rfl
  intro p hp; have := hodd p hp; omega

lemma inv_phi2_eq_sum_inv_phi {n : ℕ} (hsq : Squarefree n) (hodd : ∀ p ∈ n.primeFactors, 3 ≤ p) :
    (1 : ℝ) / (phi2 n : ℝ) =
      ∑ b ∈ n.divisors, (1 : ℝ) / (((n / b).totient : ℝ) * (b.totient : ℝ) * (phi2 b : ℝ)) := by
  rw [divisors_eq_powerset_image hsq,
    Finset.sum_image (prod_inj_on_powerset_primes fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have hterm : ∀ s ∈ n.primeFactors.powerset,
      (1 : ℝ) / (((n / ∏ p ∈ s, p).totient : ℝ) * ((∏ p ∈ s, p).totient : ℝ) *
          (phi2 (∏ p ∈ s, p) : ℝ)) =
        (1 / (n.totient : ℝ)) * ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2) := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    have hdvd : (∏ p ∈ s, p) ∣ n := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hs
    have hcop : Nat.Coprime (n / ∏ p ∈ s, p) (∏ p ∈ s, p) := by
      have hmul : (n / ∏ p ∈ s, p) * (∏ p ∈ s, p) = n := Nat.div_mul_cancel hdvd
      rw [← hmul, Nat.squarefree_mul_iff] at hsq
      exact hsq.1
    have htot_mul : (n / ∏ p ∈ s, p).totient * (∏ p ∈ s, p).totient = n.totient := by
      rw [← Nat.totient_mul hcop, Nat.div_mul_cancel hdvd]
    have hphi2_s : (phi2 (∏ p ∈ s, p) : ℝ) = ∏ p ∈ s, ((p : ℝ) - 2) := by
      dsimp only [phi2]
      rw [primeFactors_prod_primes fun p hp => Nat.prime_of_mem_primeFactors (hs hp)]
      push_cast
      apply Finset.prod_congr rfl; intro p hp
      rw [Nat.cast_sub (by have := hodd p (hs hp); omega)]; norm_num
    have htot_cast : ((n / ∏ p ∈ s, p).totient : ℝ) * ((∏ p ∈ s, p).totient : ℝ) = (n.totient : ℝ) := by
      exact_mod_cast htot_mul
    rw [htot_cast, hphi2_s]
    have hinv_prod : (1 : ℝ) / (∏ p ∈ s, ((p : ℝ) - 2)) = ∏ p ∈ s, (1 : ℝ) / ((p : ℝ) - 2) := by
      rw [one_div, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun p _ => (one_div _).symm
    rw [← hinv_prod]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_one_add]
  have htot_r : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hsq]; push_cast
    apply Finset.prod_congr rfl; intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; norm_num
  have hphi2_r : (phi2 n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) := by
    dsimp only [phi2]; push_cast
    apply Finset.prod_congr rfl; intro p hp
    rw [Nat.cast_sub (by have := hodd p hp; omega)]; norm_num
  rw [htot_r, hphi2_r, one_div, ← Finset.prod_inv_distrib, one_div, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hodd p hp
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith, show (p : ℝ) - 2 ≠ 0 by linarith]
  ring

lemma sum_inv_pred_sq_primes_le (D₀ R : ℕ) (hD : 4 ≤ D₀) :
    ∑ p ∈ (Nat.primesLE R).filter (fun p => D₀ < p), (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 2 / (D₀ : ℝ) := by
  have hsub : (Nat.primesLE R).filter (fun p => D₀ < p) ⊆ Finset.Ioc D₀ R := fun p hp => by
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    exact Finset.mem_Ioc.mpr ⟨hp.2, hp.1.1⟩
  have h1 : ∑ p ∈ (Nat.primesLE R).filter (fun p => D₀ < p), (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
      ∑ p ∈ Finset.Ioc D₀ R, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  by_cases hDR : D₀ ≤ R
  · have htele : ∑ p ∈ Finset.Ioc D₀ R, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) =
        1 / ((D₀ : ℝ) - 1) - 1 / ((R : ℝ) - 1) := by
      clear h1 hsub
      have hD4 : (4 : ℝ) ≤ D₀ := by exact_mod_cast hD
      induction R, hDR using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hins : Finset.Ioc D₀ (m + 1) = insert (m + 1) (Finset.Ioc D₀ m) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp), ih]
        have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (hD.trans hm)
        rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
            show ((m + 1 : ℕ) : ℝ) - 2 = (m : ℝ) - 1 by push_cast; ring]
        field_simp [show (D₀ : ℝ) - 1 ≠ 0 by linarith,
          show (m : ℝ) - 1 ≠ 0 by linarith, show (m : ℝ) ≠ 0 by linarith]
        ring
    have hstep : ∑ p ∈ Finset.Ioc D₀ R, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
        ∑ p ∈ Finset.Ioc D₀ R, (1 : ℝ) / (((p : ℝ) - 1) * ((p : ℝ) - 2)) := by
      apply Finset.sum_le_sum; intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := (Finset.mem_Ioc.mp hp).1; omega : 5 ≤ p)
      rw [one_div_le_one_div (sq_pos_of_pos (by linarith)) (by nlinarith)]
      nlinarith
    have hD4 : (4 : ℝ) ≤ D₀ := by exact_mod_cast hD
    have hR4 : (4 : ℝ) ≤ R := by exact_mod_cast (hD.trans hDR)
    have hbound : 1 / ((D₀ : ℝ) - 1) ≤ 2 / (D₀ : ℝ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have hR0 : (0 : ℝ) ≤ 1 / ((R : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  · have hemp : Finset.Ioc D₀ R = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty] at h1
    linarith [show (0 : ℝ) ≤ 2 / (D₀ : ℝ) by positivity]

lemma sum_inv_totient_sq_le {K D₀ R : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) :
    ∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
      (1 : ℝ) / ((n.totient : ℝ) ^ 2) ≤ Real.exp (2 / (D₀ : ℝ)) := by
  set P := (Nat.primesLE R).filter (fun p => D₀ < p)
  set S := (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hsub : S ⊆ P.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_image]
    refine ⟨n.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hn.2.1⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hple : p ≤ R := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn.1.2
    have hpgt : D₀ < p := by
      by_contra hle
      have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
      rw [hn.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple, hpp⟩, hpgt⟩
  have h1 : ∑ n ∈ S, (1 : ℝ) / ((n.totient : ℝ) ^ 2) ≤
      ∑ s ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ s, p).totient : ℝ) ^ 2) := by
    rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / ((n.totient : ℝ) ^ 2))
      (prod_inj_on_powerset_primes hP)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hrew : ∀ s ∈ P.powerset,
      (1 : ℝ) / (((∏ p ∈ s, p).totient : ℝ) ^ 2) = ∏ p ∈ s, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    have hsq : Squarefree (∏ p ∈ s, p) := by
      rw [squarefree_prod_iff s (fun p => p) (fun p hp => (hP p (hs hp)).pos)]
      exact ⟨fun p hp => (hP p (hs hp)).squarefree,
        fun p hp q hq hpq => (Nat.coprime_primes (hP p (hs hp)) (hP q (hs hq))).mpr hpq⟩
    rw [totient_prod_of_squarefree s (fun p => p) (fun p hp => (hP p (hs hp)).pos) hsq]
    have htot_p : ∀ p ∈ s, (p.totient : ℝ) = (p : ℝ) - 1 := fun p hp => by
      have hpp := hP p (hs hp)
      rw [Nat.totient_prime hpp, Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    push_cast
    rw [Finset.prod_congr rfl htot_p, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div _).symm
  rw [Finset.sum_congr rfl hrew, ← Finset.prod_one_add] at h1
  have h2 : ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤
      ∏ p ∈ P, Real.exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2)) :=
    Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 1) ^ 2))])
  rw [← Real.exp_sum] at h2
  exact (h1.trans h2).trans (Real.exp_le_exp.mpr (sum_inv_pred_sq_primes_le D₀ R hD))

lemma sum_inv_phi2_sq_le {K D₀ R : ℕ} (hD : 6 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) :
    ∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
      (1 : ℝ) / ((phi2 n : ℝ) ^ 2) ≤ Real.exp (4 / (D₀ : ℝ)) := by
  set P := (Nat.primesLE R).filter (fun p => D₀ < p)
  set S := (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
  have hsub : S ⊆ P.powerset.image (fun s => ∏ p ∈ s, p) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_image]
    refine ⟨n.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hn.2.1⟩
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hple : p ≤ R := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn.1.2
    have hpgt : D₀ < p := by
      by_contra hle
      have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
      rw [hn.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hple, hpp⟩, hpgt⟩
  have h1 : ∑ n ∈ S, (1 : ℝ) / ((phi2 n : ℝ) ^ 2) ≤
      ∑ s ∈ P.powerset, (1 : ℝ) / ((phi2 (∏ p ∈ s, p) : ℝ) ^ 2) := by
    rw [← Finset.sum_image (f := fun n : ℕ => (1 : ℝ) / ((phi2 n : ℝ) ^ 2))
      (prod_inj_on_powerset_primes hP)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hrew : ∀ s ∈ P.powerset,
      (1 : ℝ) / ((phi2 (∏ p ∈ s, p) : ℝ) ^ 2) = ∏ p ∈ s, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    have hsq : Squarefree (∏ p ∈ s, p) := by
      rw [squarefree_prod_iff s (fun p => p) (fun p hp => (hP p (hs hp)).pos)]
      exact ⟨fun p hp => (hP p (hs hp)).squarefree,
        fun p hp q hq hpq => (Nat.coprime_primes (hP p (hs hp)) (hP q (hs hq))).mpr hpq⟩
    rw [phi2_prod_of_squarefree s (fun p => p) (fun p hp => (hP p (hs hp)).pos) hsq]
    have hphi2_p : ∀ p ∈ s, (phi2 p : ℝ) = (p : ℝ) - 2 := fun p hp => by
      have hpp := hP p (hs hp)
      have hpgt : 6 < p := lt_of_le_of_lt hD (Finset.mem_filter.mp (hs hp)).2
      rw [phi2_prime hpp, Nat.cast_sub (by omega)]; norm_num
    push_cast
    rw [Finset.prod_congr rfl hphi2_p, ← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun p _ => (one_div _).symm
  rw [Finset.sum_congr rfl hrew, ← Finset.prod_one_add] at h1
  have h2 : ∏ p ∈ P, (1 + (1 : ℝ) / (((p : ℝ) - 2) ^ 2)) ≤
      ∏ p ∈ P, Real.exp ((1 : ℝ) / (((p : ℝ) - 2) ^ 2)) :=
    Finset.prod_le_prod (fun _ _ => by positivity) (fun p _ => by linarith [Real.add_one_le_exp ((1 : ℝ) / (((p : ℝ) - 2) ^ 2))])
  rw [← Real.exp_sum] at h2
  have hsum2 : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) ≤ 2 * ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    have hp7 : (7 : ℝ) ≤ p := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 7 ≤ p)
    have hmul : ((p : ℝ) - 1) ^ 2 ≤ 2 * ((p : ℝ) - 2) ^ 2 := by nlinarith
    rw [show 2 * ((1 : ℝ) / ((p : ℝ) - 1) ^ 2) = 2 / ((p : ℝ) - 1) ^ 2 by ring,
      div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos (by linarith))]
    linarith
  have h3 := sum_inv_pred_sq_primes_le D₀ R (by omega)
  have h4 : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 2) ^ 2) ≤ 4 / (D₀ : ℝ) := by
    have h3' : ∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 2 / (D₀ : ℝ) := h3
    have h22 : 2 * (2 / (D₀ : ℝ)) = 4 / (D₀ : ℝ) := by ring
    linarith
  exact (h1.trans h2).trans (Real.exp_le_exp.mpr h4)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hfs i hi).1
    nlinarith

lemma phi2_mul_div_totient_sq_bounds {K D₀ n : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (hsq : Squarefree n) (hcop : Nat.Coprime n K) :
    1 - 2 / (D₀ : ℝ) ≤ (phi2 n : ℝ) * (n : ℝ) / ((n.totient : ℝ) ^ 2) ∧
      (phi2 n : ℝ) * (n : ℝ) / ((n.totient : ℝ) ^ 2) ≤ 1 := by
  have hgt : ∀ p ∈ n.primeFactors, D₀ < p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra hle
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
    rw [hcop.gcd_eq_one] at this; exact hpp.not_dvd_one this
  have hprod_eq : (phi2 n : ℝ) * (n : ℝ) / ((n.totient : ℝ) ^ 2) =
      ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    have hn_r : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
      have h1 : n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
      conv_lhs => rw [h1]
      rw [Nat.cast_prod]
    have htot_r : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p hp
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; norm_num
    have hphi2_r : (phi2 n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 2) := by
      dsimp only [phi2]; rw [Nat.cast_prod]
      apply Finset.prod_congr rfl; intro p hp
      rw [Nat.cast_sub (by have := hgt p hp; omega)]; norm_num
    rw [hn_r, htot_r, hphi2_r, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hgt p hp; omega : 5 ≤ p)
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
  rw [hprod_eq]
  constructor
  · have hweier : 1 - ∑ p ∈ n.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
      apply one_sub_sum_le_prod_one_sub
      intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hgt p hp; omega : 5 ≤ p)
      exact ⟨by positivity, by rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith⟩
    have hsum_le : ∑ p ∈ n.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 2 / (D₀ : ℝ) := by
      have hsub : n.primeFactors ⊆ (Nat.primesLE n).filter (fun p => D₀ < p) := fun p hp =>
        Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
          ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp),
            Nat.prime_of_mem_primeFactors hp⟩, hgt p hp⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (sum_inv_pred_sq_primes_le D₀ n hD)
    linarith
  · apply Finset.prod_le_one
    · intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (by have := hgt p hp; omega : 5 ≤ p)
      have : (1 : ℝ) / (((p : ℝ) - 1) ^ 2) ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (by linarith))]; nlinarith
      linarith
    · intro p _
      have : (0 : ℝ) ≤ 1 / (((p : ℝ) - 1) ^ 2) := by positivity
      linarith

/- ## Section 2: Discrete Chebyshev Inequality -/

lemma discrete_chebyshev {α : Type*} [DecidableEq α] (U : Finset α)
    (w Y : α → ℝ) (hw : ∀ a ∈ U, 0 ≤ w a) (_hY : ∀ a ∈ U, 0 ≤ Y a)
    (m : ℕ) (T_cut : ℝ)
    (hS : 0 < ∑ a ∈ U, w a)
    (hcut : (m : ℝ) * ((∑ a ∈ U, w a * Y a) / (∑ a ∈ U, w a)) < T_cut) :
    let S := ∑ a ∈ U, w a
    let μ := (∑ a ∈ U, w a * Y a) / S
    let σ2 := (∑ a ∈ U, w a * (Y a) ^ 2) / S
    ∑ u ∈ (Fintype.piFinset (fun _ : Fin m => U)).filter (fun u => T_cut < ∑ i : Fin m, Y (u i)),
      ∏ i : Fin m, w (u i) ≤ ((m : ℝ) * σ2 / (T_cut - (m : ℝ) * μ) ^ 2) * S ^ m := by
  intro S μ σ2
  set Ω := Fintype.piFinset (fun _ : Fin m => U)
  have hS_ne : S ≠ 0 := hS.ne'
  have hgap : 0 < T_cut - (m : ℝ) * μ := by linarith
  have hstep1 : (T_cut - (m : ℝ) * μ) ^ 2 *
      (∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)), ∏ i : Fin m, w (u i)) ≤
      ∑ u ∈ Ω, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * (∏ i : Fin m, w (u i)) := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)),
            (T_cut - (m : ℝ) * μ) ^ 2 * ∏ i : Fin m, w (u i)
        ≤ ∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)),
            ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * ∏ i : Fin m, w (u i) := by
          apply Finset.sum_le_sum; intro u hu
          rw [Finset.mem_filter] at hu
          have hwnn : 0 ≤ ∏ i : Fin m, w (u i) :=
            Finset.prod_nonneg fun i _ => hw (u i) ((Fintype.mem_piFinset.mp hu.1) i)
          have hsum_sub : ∑ i : Fin m, (Y (u i) - μ) = (∑ i : Fin m, Y (u i)) - (m : ℝ) * μ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsum_sub]
          have hsq : (T_cut - (m : ℝ) * μ) ^ 2 ≤ ((∑ i : Fin m, Y (u i)) - (m : ℝ) * μ) ^ 2 := by
            nlinarith [hu.2, hgap]
          exact mul_le_mul_of_nonneg_right hsq hwnn
      _ ≤ ∑ u ∈ Ω, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * ∏ i : Fin m, w (u i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu _ =>
            mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun i _ => hw (u i) ((Fintype.mem_piFinset.mp hu) i)))
  have hmean0 : ∑ a ∈ U, w a * (Y a - μ) = 0 := by
    have h1 : ∑ a ∈ U, w a * (Y a - μ) = (∑ a ∈ U, w a * Y a) - μ * S := by
      have hrew : ∑ a ∈ U, w a * (Y a - μ) = ∑ a ∈ U, (w a * Y a - w a * μ) :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [hrew, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
    rw [h1]; dsimp only [μ]; field_simp [hS_ne]; ring
  have hvar_eq : ∑ u ∈ Ω, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * (∏ i : Fin m, w (u i)) =
      (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hexp : ∀ u : Fin m → α, ((∑ i : Fin m, (Y (u i) - μ)) ^ 2) * (∏ i : Fin m, w (u i)) =
          ∑ i : Fin m, ∑ j : Fin m, (Y (u i) - μ) * (Y (u j) - μ) * (∏ k : Fin m, w (u k)) := by
        intro u; rw [sq, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun u _ => hexp u), Finset.sum_comm]
      have hpair : ∀ i : Fin m,
          ∑ u ∈ Ω, ∑ j : Fin m, (Y (u i) - μ) * (Y (u j) - μ) * (∏ k : Fin m, w (u k)) =
            (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := by
        intro i
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single i]
        · have hfact : ∑ u ∈ Ω, (Y (u i) - μ) * (Y (u i) - μ) * (∏ k : Fin m, w (u k)) =
              ∏ k : Fin m, ∑ a ∈ U, (if k = i then w a * (Y a - μ) ^ 2 else w a) := by
            rw [Finset.prod_univ_sum]
            apply Finset.sum_congr rfl; intro u _
            have h1 : (∏ k : Fin m, if k = i then w (u k) * (Y (u k) - μ) ^ 2 else w (u k)) =
                (∏ k : Fin m, (if k = i then (Y (u k) - μ) ^ 2 else 1)) * (∏ k : Fin m, w (u k)) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro k _; split_ifs <;> ring
            rw [h1, Finset.prod_eq_single i (fun k _ hki => if_neg hki) (fun h => absurd (Finset.mem_univ i) h)]
            simp [sq]
          rw [hfact, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte]
          congr 1
          have herase : ∏ k ∈ Finset.univ.erase i,
              (∑ a ∈ U, if k = i then w a * (Y a - μ) ^ 2 else w a) =
              ∏ _k ∈ Finset.univ.erase i, S := by
            apply Finset.prod_congr rfl; intro k hk
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            simp [hki, S]
          rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        · intro j _ hji
          have hfact : ∑ u ∈ Ω, (Y (u i) - μ) * (Y (u j) - μ) * (∏ k : Fin m, w (u k)) =
              ∏ k : Fin m, ∑ a ∈ U, (if k = i ∨ k = j then w a * (Y a - μ) else w a) := by
            rw [Finset.prod_univ_sum]
            apply Finset.sum_congr rfl; intro u _
            have h1 : (∏ k : Fin m, if k = i ∨ k = j then w (u k) * (Y (u k) - μ) else w (u k)) =
                (∏ k : Fin m, (if k = i ∨ k = j then (Y (u k) - μ) else 1)) * (∏ k : Fin m, w (u k)) := by
              rw [← Finset.prod_mul_distrib]
              apply Finset.prod_congr rfl; intro k _; split_ifs <;> ring
            rw [h1]
            have hpair_prod : (∏ k : Fin m, if k = i ∨ k = j then (Y (u k) - μ) else 1) =
                (Y (u i) - μ) * (Y (u j) - μ) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
              simp only [true_or, ↓reduceIte]
              congr 1
              rw [Finset.prod_eq_single j]
              · simp
              · intro k hk hkj
                have hki : k ≠ i := (Finset.mem_erase.mp hk).1
                simp [hki, hkj]
              · intro h; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) h
            rw [hpair_prod]
          rw [hfact]
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          simp [hmean0]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [Finset.sum_congr rfl (fun i _ => hpair i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
  have hvar_le : ∑ a ∈ U, w a * (Y a - μ) ^ 2 ≤ ∑ a ∈ U, w a * (Y a) ^ 2 := by
    have hexp : ∑ a ∈ U, w a * (Y a - μ) ^ 2 =
        (∑ a ∈ U, w a * (Y a) ^ 2) - 2 * μ * (∑ a ∈ U, w a * Y a) + μ ^ 2 * S := by
      have h1 : ∀ a ∈ U, w a * (Y a - μ) ^ 2 = w a * (Y a) ^ 2 - 2 * μ * (w a * Y a) + μ ^ 2 * w a := by
        intro a _; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hμS : ∑ a ∈ U, w a * Y a = μ * S := by dsimp only [μ]; field_simp [hS_ne]
    rw [hexp, hμS]
    have hnn : 0 ≤ μ ^ 2 * S := mul_nonneg (sq_nonneg μ) hS.le
    linarith
  have hRHS_eq : (m : ℝ) * (∑ a ∈ U, w a * (Y a) ^ 2) * S ^ (m - 1) = (m : ℝ) * σ2 * S ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · dsimp only [σ2]
      have hpow : S ^ m = S * S ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ, mul_comm]
      rw [hpow]; field_simp [hS_ne]
  have hcomb : (T_cut - (m : ℝ) * μ) ^ 2 *
      (∑ u ∈ Ω.filter (fun u => T_cut < ∑ i : Fin m, Y (u i)), ∏ i : Fin m, w (u i)) ≤
      (m : ℝ) * σ2 * S ^ m := by
    calc _ ≤ (m : ℝ) * (∑ a ∈ U, w a * (Y a - μ) ^ 2) * S ^ (m - 1) := hstep1.trans_eq hvar_eq
      _ ≤ (m : ℝ) * (∑ a ∈ U, w a * (Y a) ^ 2) * S ^ (m - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar_le (Nat.cast_nonneg m)) (pow_nonneg hS.le _)
      _ = (m : ℝ) * σ2 * S ^ m := hRHS_eq
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hgap)]
  linarith

/- ## Section 3: Universal Multidimensional Selberg Diagonalization & Inversion -/

lemma sum_moebius_divisors_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have h1 : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    have hmul := ArithmeticFunction.moebius_mul_coe_zeta
    have happ := congrArg (fun f : ArithmeticFunction ℤ => f n) hmul
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at happ
    have hlhs : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (n / d) =
        ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
      apply Finset.sum_congr rfl; intro d hd
      have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hdiv_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_mem_divisors hd)
      simp [ArithmeticFunction.zeta_apply, hdiv_pos.ne']
    rw [hlhs, ArithmeticFunction.one_apply] at happ
    exact happ
  have hcast := congrArg (Int.cast (R := ℝ)) h1
  simpa using hcast

lemma moebius_sq_of_squarefree {n : ℕ} (hsq : Squarefree n) :
    (ArithmeticFunction.moebius n : ℝ) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
  push_cast
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) : (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hca : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.coprime_prod_right_iff.mpr fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
          (fun i hi => hdvd i (Finset.mem_insert_of_mem hi)))

lemma moebius_div_mul {a b : ℕ} (hsq : Squarefree b) (hdvd : a ∣ b) :
    (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius (b / a) : ℝ) =
      (ArithmeticFunction.moebius b : ℝ) := by
  have hmul : a * (b / a) = b := Nat.mul_div_cancel' hdvd
  have hcop : Nat.Coprime a (b / a) := by
    rw [← hmul, Nat.squarefree_mul_iff] at hsq; exact hsq.1
  have h1 := ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
    ArithmeticFunction.isMultiplicative_moebius hcop
  rw [hmul] at h1
  exact_mod_cast h1.symm

lemma mult_prod_of_squarefree {ι : Type*} [DecidableEq ι] (s : Finset ι) (d : ι → ℕ) (K : ℕ)
    (f : ℕ → ℝ) (hf1 : f 1 = 1)
    (hf_mul : ∀ a b, Squarefree (a * b) → Nat.Coprime (a * b) K → f (a * b) = f a * f b)
    (hpos : ∀ i ∈ s, 1 ≤ d i) (hsq : Squarefree (∏ i ∈ s, d i)) (hcop : Nat.Coprime (∏ i ∈ s, d i) K) :
    f (∏ i ∈ s, d i) = ∏ i ∈ s, f (d i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hf1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.prod_insert ha] at hsq hcop
    rw [hf_mul _ _ hsq hcop, ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
      ((Nat.squarefree_mul_iff.mp hsq).2.2) (Nat.coprime_mul_iff_left.mp hcop).2]

lemma selberg_diag_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K R : ℕ} (S_base : Finset (ι → ℕ))
    (hS_pos : ∀ d ∈ S_base, ∀ i, 1 ≤ d i)
    (hS_sqf : ∀ d ∈ S_base, Squarefree (∏ i, d i))
    (hS_cop : ∀ d ∈ S_base, Nat.Coprime (∏ i, d i) K)
    (hS_le : ∀ d ∈ S_base, ∏ i, d i ≤ R)
    (hS_down : ∀ v ∈ S_base, ∀ d : ι → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ S_base)
    (f g_fn : ℕ → ℝ) (hf1 : f 1 = 1) (hg1 : g_fn 1 = 1)
    (hf_pos : ∀ n, Squarefree n → Nat.Coprime n K → 0 < f n)
    (hg_pos : ∀ n, Squarefree n → Nat.Coprime n K → 0 < g_fn n)
    (hf_mul : ∀ a b, Squarefree (a * b) → Nat.Coprime (a * b) K → f (a * b) = f a * f b)
    (hg_mul : ∀ a b, Squarefree (a * b) → Nat.Coprime (a * b) K → g_fn (a * b) = g_fn a * g_fn b)
    (hfg : ∀ n, Squarefree n → Nat.Coprime n K → f n = ∑ u ∈ n.divisors, g_fn u)
    (lam : (ι → ℕ) → ℝ) :
    let y : (ι → ℕ) → ℝ := fun v =>
      (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i)
    let T_mat : Finset (ι × ι → ℕ) :=
      (Fintype.piFinset (fun _ : ι × ι => Finset.Icc 1 R)).filter
        (fun t => Squarefree (∏ p, t p) ∧ Nat.Coprime (∏ p, t p) K ∧ ∏ p, t p ≤ R)
    let rowP : (ι × ι → ℕ) → (ι → ℕ) := fun t i => ∏ j, t (i, j)
    let colP : (ι × ι → ℕ) → (ι → ℕ) := fun t j => ∏ i, t (i, j)
    (∑ d ∈ S_base, ∑ e ∈ S_base,
      if (∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)) then
        lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
      else 0) =
    ∑ t ∈ T_mat.filter (fun t => rowP t ∈ S_base ∧ colP t ∈ S_base),
      (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2),
          (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t) := by
  intro y T_mat rowP colP
  set offDiag : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2)
  -- Helper: for d, e ∈ S_base, expand the pair indicator / f(∏ lcm) over t ∈ T_mat
  have hpair_expand : ∀ d ∈ S_base, ∀ e ∈ S_base,
      (if (∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)) then
        lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
      else 0) =
      ∑ t ∈ T_mat.filter (fun t => (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)),
        (∏ i : ι, g_fn (t (i, i))) *
          (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) *
          (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i)) := by
    intro d hd e he
    have hfd_pos : 0 < f (∏ i, d i) := hf_pos _ (hS_sqf d hd) (hS_cop d hd)
    have hfe_pos : 0 < f (∏ i, e i) := hf_pos _ (hS_sqf e he) (hS_cop e he)
    -- Product over p : ι × ι of divisors of gcd(d p.1, e p.2)
    let Mdiv : Finset (ι × ι → ℕ) :=
      Fintype.piFinset (fun p : ι × ι => (Nat.gcd (d p.1) (e p.2)).divisors)
    have hMdiv_eq : Mdiv = T_mat.filter (fun t => (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j)) := by
      ext t
      simp only [Mdiv, T_mat, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc,
        Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · intro ht
        have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
          Nat.pos_of_dvd_of_pos (ht p).1.1 (hS_pos d hd p.1)
        have hrow_dvd : ∀ i : ι, rowP t i ∣ d i := by
          intro i
          have hpair_e := (squarefree_prod_iff Finset.univ e (fun j _ => hS_pos e he j)).mp (hS_sqf e he)
          have hcop_row : ∀ j₁ ∈ (Finset.univ : Finset ι), ∀ j₂ ∈ (Finset.univ : Finset ι),
              j₁ ≠ j₂ → Nat.Coprime (t (i, j₁)) (t (i, j₂)) := fun j₁ _ j₂ _ hne =>
            ((hpair_e.2 j₁ (Finset.mem_univ _) j₂ (Finset.mem_univ _) hne).coprime_dvd_left (ht (i, j₁)).1.2).coprime_dvd_right (ht (i, j₂)).1.2
          exact nat_prod_dvd_of_coprime Finset.univ (fun j => t (i, j)) (d i) hcop_row fun j _ => (ht (i, j)).1.1
        have hcol_dvd : ∀ j : ι, colP t j ∣ e j := by
          intro j
          have hpair_d := (squarefree_prod_iff Finset.univ d (fun i _ => hS_pos d hd i)).mp (hS_sqf d hd)
          have hcop_col : ∀ i₁ ∈ (Finset.univ : Finset ι), ∀ i₂ ∈ (Finset.univ : Finset ι),
              i₁ ≠ i₂ → Nat.Coprime (t (i₁, j)) (t (i₂, j)) := fun i₁ _ i₂ _ hne =>
            ((hpair_d.2 i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _) hne).coprime_dvd_left (ht (i₁, j)).1.1).coprime_dvd_right (ht (i₂, j)).1.1
          exact nat_prod_dvd_of_coprime Finset.univ (fun i => t (i, j)) (e j) hcop_col fun i _ => (ht (i, j)).1.2
        have hprod_eq : ∏ p : ι × ι, t p = ∏ i : ι, rowP t i := by
          rw [Fintype.prod_prod_type]
        have hprod_dvd : (∏ p : ι × ι, t p) ∣ (∏ i : ι, d i) := by
          rw [hprod_eq]
          exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hrow_dvd i
        have hdp_pos : 0 < ∏ i : ι, d i := Finset.prod_pos fun i _ => hS_pos d hd i
        refine ⟨⟨fun p => ⟨ht_pos p, (Nat.le_of_dvd (hS_pos d hd p.1) (ht p).1.1).trans
          ((Nat.le_of_dvd hdp_pos (Finset.dvd_prod_of_mem d (Finset.mem_univ p.1))).trans (hS_le d hd))⟩,
          (hS_sqf d hd).squarefree_of_dvd hprod_dvd,
          (hS_cop d hd).coprime_dvd_left hprod_dvd,
          (Nat.le_of_dvd hdp_pos hprod_dvd).trans (hS_le d hd)⟩, hrow_dvd, hcol_dvd⟩
      · rintro ⟨⟨htI, _, _, _⟩, hrow, hcol⟩ p
        have hg_ne : Nat.gcd (d p.1) (e p.2) ≠ 0 :=
          (Nat.gcd_pos_of_pos_left _ (hS_pos d hd p.1)).ne'
        refine ⟨⟨(Finset.dvd_prod_of_mem (fun j => t (p.1, j)) (Finset.mem_univ p.2)).trans (hrow p.1),
          (Finset.dvd_prod_of_mem (fun i => t (i, p.2)) (Finset.mem_univ p.1)).trans (hcol p.2)⟩, hg_ne⟩
    -- Evaluate sum over Mdiv by Finset.prod_univ_sum!
    have hMdiv_sum : ∑ t ∈ Mdiv,
        (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) =
        (if ∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j) then ∏ i : ι, f (Nat.gcd (d i) (e i)) else 0) := by
      have hterm_prod : ∀ t : ι × ι → ℕ,
          (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) =
          ∏ p : ι × ι, (if p.1 = p.2 then g_fn (t p) else (ArithmeticFunction.moebius (t p) : ℝ)) := by
        intro t
        have hsplit : (Finset.univ : Finset (ι × ι)) =
            (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
          ext p; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; exact em _
        have hdisj : Disjoint (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) offDiag := by
          rw [Finset.disjoint_left]; intro p h1 h2
          simp only [offDiag, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
        rw [hsplit, Finset.prod_union hdisj]
        congr 1
        · refine Finset.prod_nbij (fun i => (i, i)) ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
          · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact ⟨p.1, Finset.mem_coe.mpr (Finset.mem_univ _), Prod.ext rfl hp⟩
          · intro i _; simp
        · apply Finset.prod_congr rfl; intro p hp
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          simp [hne]
      rw [Finset.sum_congr rfl (fun t _ => hterm_prod t),
        ← Finset.prod_univ_sum (t := fun p : ι × ι => (Nat.gcd (d p.1) (e p.2)).divisors)
          (f := fun p u => if p.1 = p.2 then g_fn u else (ArithmeticFunction.moebius u : ℝ))]
      have hsplit : (Finset.univ : Finset (ι × ι)) =
          (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
        ext p; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; exact em _
      have hdisj : Disjoint (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) offDiag := by
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [offDiag, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      rw [hsplit, Finset.prod_union hdisj]
      have hdiag : ∏ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 = p.2),
          (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then g_fn u else (ArithmeticFunction.moebius u : ℝ)) =
          ∏ i : ι, f (Nat.gcd (d i) (e i)) := by
        symm
        refine Finset.prod_nbij (fun i => (i, i)) ?_ ?_ ?_ ?_
        · intro i _; simp
        · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
        · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨p.1, Finset.mem_coe.mpr (Finset.mem_univ _), Prod.ext rfl hp⟩
        · intro i _
          simp only [↓reduceIte]
          have hd_dvd : Nat.gcd (d i) (e i) ∣ ∏ k, d k :=
            (Nat.gcd_dvd_left (d i) (e i)).trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
          exact hfg _ ((hS_sqf d hd).squarefree_of_dvd hd_dvd) ((hS_cop d hd).coprime_dvd_left hd_dvd)
      have hoff : ∏ p ∈ offDiag,
          (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then g_fn u else (ArithmeticFunction.moebius u : ℝ)) =
          if ∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j) then 1 else 0 := by
        have hstep : ∀ p ∈ offDiag,
            (∑ u ∈ (Nat.gcd (d p.1) (e p.2)).divisors, if p.1 = p.2 then g_fn u else (ArithmeticFunction.moebius u : ℝ)) =
            if Nat.Coprime (d p.1) (e p.2) then 1 else 0 := by
          intro p hp
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          simp only [hne, ↓reduceIte]
          exact sum_moebius_divisors_eq (Nat.gcd_pos_of_pos_left _ (hS_pos d hd p.1))
        rw [Finset.prod_congr rfl hstep]
        by_cases hall : ∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)
        · rw [if_pos hall]
          apply Finset.prod_eq_one; intro p hp
          rw [if_pos (hall p.1 p.2 (Finset.mem_filter.mp hp).2)]
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨i, j, hij, hnc⟩ := hall
          apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
          rw [if_neg hnc]
      rw [hdiag, hoff]
      split_ifs <;> ring
    rw [← hMdiv_eq]
    have hpull : (∑ t ∈ Mdiv,
        (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) *
          (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))) =
        (∑ t ∈ Mdiv, (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ))) *
          ((lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
    rw [hpull, hMdiv_sum]
    by_cases hall : ∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)
    · rw [if_pos hall, if_pos hall]
      -- Verify f(∏ lcm(d i, e i)) * (∏ f(gcd(d i, e i))) = f(∏ d i) * f(∏ e i)!
      have hlcm_sqf : Squarefree (∏ i : ι, Nat.lcm (d i) (e i)) := by
        rw [squarefree_prod_iff Finset.univ (fun i => Nat.lcm (d i) (e i))
          (fun i _ => Nat.lcm_pos (hS_pos d hd i) (hS_pos e he i))]
        have hpd := (squarefree_prod_iff Finset.univ d (fun i _ => hS_pos d hd i)).mp (hS_sqf d hd)
        have hpe := (squarefree_prod_iff Finset.univ e (fun i _ => hS_pos e he i)).mp (hS_sqf e he)
        refine ⟨fun i _ => ?_, fun i _ j _ hij => ?_⟩
        · -- Squarefree (lcm (d i) (e i)): lcm(a, b) | a * (b / gcd(a, b)), coprime squarefree!
          have h1 : Squarefree (d i) := hpd.1 i (Finset.mem_univ _)
          have h2 : Squarefree (e i) := hpe.1 i (Finset.mem_univ _)
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          have hdiv_lcm : p ^ 2 ∣ Nat.lcm (d i) (e i) := by simpa [sq] using hp2
          -- If p^2 | lcm(a, b) then p^2 | a or p^2 | b!
          have hf := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero)
            (Nat.lcm_pos (hS_pos d hd i) (hS_pos e he i)).ne').mpr hdiv_lcm p
          have hdi_ne : d i ≠ 0 := Nat.pos_iff_ne_zero.mp (hS_pos d hd i)
          have hei_ne : e i ≠ 0 := Nat.pos_iff_ne_zero.mp (hS_pos e he i)
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization_self, mul_one,
            Nat.factorization_lcm hdi_ne hei_ne, Finsupp.sup_apply] at hf
          have hmax : 2 ≤ (d i).factorization p ∨ 2 ≤ (e i).factorization p := by
            rcases le_max_iff.mp hf with h | h <;> [exact Or.inl h; exact Or.inr h]
          rcases hmax with hd2 | he2
          · have : p * p ∣ d i := by
              rw [← sq, ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hdi_ne]
              intro q; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
              by_cases hqp : q = p
              · subst hqp; rw [hp.factorization_self, mul_one]; exact hd2
              · by_cases hq' : q.Prime
                · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hd)), mul_zero]; exact Nat.zero_le _
                · rw [Nat.factorization_eq_zero_of_not_prime p hq', mul_zero]; exact Nat.zero_le _
            exact hp.not_isUnit (h1 p this)
          · have : p * p ∣ e i := by
              rw [← sq, ← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hei_ne]
              intro q; rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
              by_cases hqp : q = p
              · subst hqp; rw [hp.factorization_self, mul_one]; exact he2
              · by_cases hq' : q.Prime
                · rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hq' hp).mp hd)), mul_zero]; exact Nat.zero_le _
                · rw [Nat.factorization_eq_zero_of_not_prime p hq', mul_zero]; exact Nat.zero_le _
            exact hp.not_isUnit (h2 p this)
        · have hdi_dj := hpd.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
          have hei_ej := hpe.2 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
          have hdi_ej := hall i j hij
          have hei_dj := (hall j i hij.symm).symm
          exact ((hdi_dj.mul_right hdi_ej).mul_left (hei_dj.mul_right hei_ej)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
            |>.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      have hlcm_cop : Nat.Coprime (∏ i : ι, Nat.lcm (d i) (e i)) K := by
        rw [Nat.coprime_prod_left_iff]; intro i _
        have hdiK : Nat.Coprime (d i) K :=
          (hS_cop d hd).coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have heiK : Nat.Coprime (e i) K :=
          (hS_cop e he).coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        exact (hdiK.mul_left heiK).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      have hflcm_pos : 0 < f (∏ i : ι, Nat.lcm (d i) (e i)) := hf_pos _ hlcm_sqf hlcm_cop
      have hflcm_eq : f (∏ i : ι, Nat.lcm (d i) (e i)) * (∏ i : ι, f (Nat.gcd (d i) (e i))) =
          f (∏ i : ι, d i) * f (∏ i : ι, e i) := by
        rw [mult_prod_of_squarefree Finset.univ (fun i => Nat.lcm (d i) (e i)) K f hf1 hf_mul
              (fun i _ => Nat.lcm_pos (hS_pos d hd i) (hS_pos e he i)) hlcm_sqf hlcm_cop,
            mult_prod_of_squarefree Finset.univ d K f hf1 hf_mul (fun i _ => hS_pos d hd i) (hS_sqf d hd) (hS_cop d hd),
            mult_prod_of_squarefree Finset.univ e K f hf1 hf_mul (fun i _ => hS_pos e he i) (hS_sqf e he) (hS_cop e he),
            ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        have hdi_sq : Squarefree (d i) := (hS_sqf d hd).squarefree_of_dvd (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have hei_sq : Squarefree (e i) := (hS_sqf e he).squarefree_of_dvd (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        have hdi_K : Nat.Coprime (d i) K := (hS_cop d hd).coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
        have hei_K : Nat.Coprime (e i) K := (hS_cop e he).coprime_dvd_left (Finset.dvd_prod_of_mem e (Finset.mem_univ i))
        set g0 := Nat.gcd (d i) (e i)
        have hg_dvd_d : g0 ∣ d i := Nat.gcd_dvd_left _ _
        have hg_dvd_e : g0 ∣ e i := Nat.gcd_dvd_right _ _
        have hd_fac : g0 * (d i / g0) = d i := Nat.mul_div_cancel' hg_dvd_d
        have he_fac : g0 * (e i / g0) = e i := Nat.mul_div_cancel' hg_dvd_e
        have hlcm_fac : d i * (e i / g0) = Nat.lcm (d i) (e i) := by
          have hgpos : 0 < g0 := Nat.gcd_pos_of_pos_left _ (hS_pos d hd i)
          apply Nat.eq_of_mul_eq_mul_right hgpos
          calc d i * (e i / g0) * g0 = d i * (g0 * (e i / g0)) := by ring
            _ = d i * e i := by rw [he_fac]
            _ = Nat.lcm (d i) (e i) * g0 := by rw [← Nat.gcd_mul_lcm (d i) (e i), mul_comm]
        have hcop_de : Nat.Coprime (d i) (e i / g0) := by
          have h1 := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left (e i) (hS_pos d hd i))
          have h2 : Nat.Coprime g0 (e i / g0) := by
            rw [← he_fac, Nat.squarefree_mul_iff] at hei_sq; exact hei_sq.1
          rw [← hd_fac]; exact h2.mul_left h1
        have hsq_lcm : Squarefree (d i * (e i / g0)) :=
          Nat.squarefree_mul_iff.mpr ⟨hcop_de, hdi_sq, hei_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hg_dvd_e)⟩
        have hcop_lcm : Nat.Coprime (d i * (e i / g0)) K :=
          hdi_K.mul_left (hei_K.coprime_dvd_left (Nat.div_dvd_of_dvd hg_dvd_e))
        rw [← hlcm_fac, hf_mul _ _ hsq_lcm hcop_lcm]
        have hsq_e : Squarefree (g0 * (e i / g0)) := by rwa [he_fac]
        have hcop_e : Nat.Coprime (g0 * (e i / g0)) K := by rwa [he_fac]
        conv_rhs => rw [← he_fac, hf_mul _ _ hsq_e hcop_e]
        ring
      have hfd_ne : f (∏ i, d i) ≠ 0 := hfd_pos.ne'
      have hfe_ne : f (∏ i, e i) ≠ 0 := hfe_pos.ne'
      have hfl_ne : f (∏ i, Nat.lcm (d i) (e i)) ≠ 0 := hflcm_pos.ne'
      rw [div_eq_iff hfl_ne]
      calc lam d * lam e
          = (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i)) * (f (∏ i, d i) * f (∏ i, e i)) := by
              field_simp [hfd_ne, hfe_ne]
        _ = (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i)) *
              (f (∏ i, Nat.lcm (d i) (e i)) * ∏ i, f (Nat.gcd (d i) (e i))) := by rw [hflcm_eq]
        _ = (∏ i, f (Nat.gcd (d i) (e i))) * (lam d / f (∏ i, d i) * (lam e / f (∏ i, e i))) *
              f (∏ i, Nat.lcm (d i) (e i)) := by ring
    · rw [if_neg hall, if_neg hall, zero_mul]
  -- Now sum hpair_expand over d, e ∈ S_base and swap with t ∈ T_mat!
  calc (∑ d ∈ S_base, ∑ e ∈ S_base,
        if (∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
        else 0)
      = ∑ d ∈ S_base, ∑ e ∈ S_base,
          ∑ t ∈ T_mat,
            if (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j) then
              (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) *
                (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))
            else 0 := by
          apply Finset.sum_congr rfl; intro d hd
          apply Finset.sum_congr rfl; intro e he
          rw [hpair_expand d hd e he, Finset.sum_filter]
    _ = ∑ t ∈ T_mat,
          (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) *
            (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) *
            (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) := by
          rw [Finset.sum_comm]
          trans ∑ d ∈ S_base, ∑ t ∈ T_mat, ∑ e ∈ S_base,
            if (∀ i, rowP t i ∣ d i) ∧ (∀ j, colP t j ∣ e j) then
              (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) *
                (lam d / f (∏ i, d i)) * (lam e / f (∏ i, e i))
            else 0
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro d _
            exact Finset.sum_comm
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t _
            rw [Finset.sum_filter, Finset.sum_filter, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro d _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e _
            by_cases h1 : ∀ i, rowP t i ∣ d i <;> by_cases h2 : ∀ j, colP t j ∣ e j <;> simp [h1, h2]
            ring
    _ = ∑ t ∈ T_mat.filter (fun t => rowP t ∈ S_base ∧ colP t ∈ S_base),
          (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) *
            (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) *
            (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro t ht hnot
          rw [Finset.mem_filter] at hnot
          have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
            (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht).1) p)).1
          have hrow_pos : ∀ i, 1 ≤ rowP t i := fun i =>
            Nat.succ_le_of_lt (Finset.prod_pos fun j _ => ht_pos (i, j))
          have hcol_pos : ∀ j, 1 ≤ colP t j := fun j =>
            Nat.succ_le_of_lt (Finset.prod_pos fun i _ => ht_pos (i, j))
          have hor : rowP t ∉ S_base ∨ colP t ∉ S_base := by tauto
          rcases hor with hr | hc
          · have hemp : S_base.filter (fun d => ∀ i, rowP t i ∣ d i) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro d hd hdiv
              exact hr (hS_down d hd (rowP t) fun i => ⟨hrow_pos i, hdiv i⟩)
            rw [hemp, Finset.sum_empty, mul_zero, zero_mul]
          · have hemp : S_base.filter (fun e => ∀ j, colP t j ∣ e j) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro e he hdiv
              exact hc (hS_down e he (colP t) fun j => ⟨hcol_pos j, hdiv j⟩)
            rw [hemp, Finset.sum_empty, mul_zero]
    _ = _ := by
          apply Finset.sum_congr rfl; intro t ht
          rw [Finset.mem_filter] at ht
          obtain ⟨htT, hrowS, hcolS⟩ := ht
          have ht_props := (Finset.mem_filter.mp htT).2
          have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
            (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).1
          have hprod_row : ∏ i, rowP t i = ∏ p : ι × ι, t p := (Fintype.prod_prod_type t).symm
          have hprod_col : ∏ j, colP t j = ∏ p : ι × ι, t p := by
            dsimp only [colP]; rw [Finset.prod_comm, ← Fintype.prod_prod_type]
          have hg_pos_all : 0 < g_fn (∏ p : ι × ι, t p) := hg_pos _ ht_props.1 ht_props.2.1
          have hg_ne : g_fn (∏ p : ι × ι, t p) ≠ 0 := hg_pos_all.ne'
          have hμ_sq : (ArithmeticFunction.moebius (∏ p : ι × ι, t p) : ℝ) ^ 2 = 1 :=
            moebius_sq_of_squarefree ht_props.1
          have hsum_d : (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) =
              (ArithmeticFunction.moebius (∏ p : ι × ι, t p) : ℝ) * y (rowP t) / g_fn (∏ p : ι × ι, t p) := by
            dsimp only [y]; rw [hprod_row]
            have : (ArithmeticFunction.moebius (∏ p, t p) : ℝ) *
                ((ArithmeticFunction.moebius (∏ p, t p) : ℝ) * g_fn (∏ p, t p) *
                  ∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) / g_fn (∏ p, t p) =
                ((ArithmeticFunction.moebius (∏ p, t p) : ℝ) ^ 2) *
                  (∑ d ∈ S_base.filter (fun d => ∀ i, rowP t i ∣ d i), lam d / f (∏ i, d i)) := by
              field_simp [hg_ne]
            rw [this, hμ_sq, one_mul]
          have hsum_e : (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) =
              (ArithmeticFunction.moebius (∏ p : ι × ι, t p) : ℝ) * y (colP t) / g_fn (∏ p : ι × ι, t p) := by
            dsimp only [y]; rw [hprod_col]
            have : (ArithmeticFunction.moebius (∏ p, t p) : ℝ) *
                ((ArithmeticFunction.moebius (∏ p, t p) : ℝ) * g_fn (∏ p, t p) *
                  ∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) / g_fn (∏ p, t p) =
                ((ArithmeticFunction.moebius (∏ p, t p) : ℝ) ^ 2) *
                  (∑ e ∈ S_base.filter (fun e => ∀ j, colP t j ∣ e j), lam e / f (∏ j, e j)) := by
              field_simp [hg_ne]
            rw [this, hμ_sq, one_mul]
          have hg_fac : g_fn (∏ p : ι × ι, t p) =
              (∏ i : ι, g_fn (t (i, i))) * (∏ p ∈ offDiag, g_fn (t p)) := by
            rw [mult_prod_of_squarefree Finset.univ t K g_fn hg1 hg_mul (fun p _ => ht_pos p) ht_props.1 ht_props.2.1]
            have hsplit : (Finset.univ : Finset (ι × ι)) =
                (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
              ext p; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; exact em _
            have hdisj : Disjoint (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) offDiag := by
              rw [Finset.disjoint_left]; intro p h1 h2
              simp only [offDiag, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
            rw [hsplit, Finset.prod_union hdisj]
            congr 1
            symm
            refine Finset.prod_nbij (fun i => (i, i)) ?_ ?_ ?_ ?_
            · intro i _; simp
            · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
            · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
              exact ⟨p.1, Finset.mem_coe.mpr (Finset.mem_univ _), Prod.ext rfl hp⟩
            · intro i _; rfl
          have hg_diag_ne : (∏ i : ι, g_fn (t (i, i))) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hg_fac; exact hg_ne hg_fac
          have hg_off_ne : (∏ p ∈ offDiag, g_fn (t p)) ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hg_fac; exact hg_ne hg_fac
          rw [hsum_d, hsum_e]
          have hprod_div : ∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2 =
              (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ)) / (∏ p ∈ offDiag, g_fn (t p)) ^ 2 := by
            rw [Finset.prod_div_distrib, Finset.prod_pow]
          rw [hprod_div, hg_fac]
          field_simp [hg_diag_ne, hg_off_ne]
          rw [hμ_sq, mul_one]

lemma selberg_diag_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K R : ℕ} (hR1 : 1 ≤ R) (S_base : Finset (ι → ℕ))
    (hS_pos : ∀ d ∈ S_base, ∀ i, 1 ≤ d i)
    (hS_sqf : ∀ d ∈ S_base, Squarefree (∏ i, d i))
    (hS_cop : ∀ d ∈ S_base, Nat.Coprime (∏ i, d i) K)
    (hS_le : ∀ d ∈ S_base, ∏ i, d i ≤ R)
    (hS_down : ∀ v ∈ S_base, ∀ d : ι → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ S_base)
    (f g_fn : ℕ → ℝ) (hf1 : f 1 = 1) (hg1 : g_fn 1 = 1)
    (hf_pos : ∀ n, Squarefree n → Nat.Coprime n K → 0 < f n)
    (hg_pos : ∀ n, Squarefree n → Nat.Coprime n K → 0 < g_fn n)
    (hf_mul : ∀ a b, Squarefree (a * b) → Nat.Coprime (a * b) K → f (a * b) = f a * f b)
    (hg_mul : ∀ a b, Squarefree (a * b) → Nat.Coprime (a * b) K → g_fn (a * b) = g_fn a * g_fn b)
    (hfg : ∀ n, Squarefree n → Nat.Coprime n K → f n = ∑ u ∈ n.divisors, g_fn u)
    (lam : (ι → ℕ) → ℝ)
    (Y : (ι → ℕ) → ℝ) (C_y : ℝ) (hCy : 0 ≤ C_y)
    (hY_nn : ∀ u ∈ S_base, 0 ≤ Y u)
    (hY_anti : ∀ u ∈ S_base, ∀ v ∈ S_base, (∀ i, u i ∣ v i) → Y v ≤ Y u)
    (hy_le : ∀ v ∈ S_base,
      |(ArithmeticFunction.moebius (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i)| ≤ C_y * Y v) :
    let y : (ι → ℕ) → ℝ := fun v =>
      (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i)
    let S_sqf := (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    |(∑ d ∈ S_base, ∑ e ∈ S_base,
        if (∀ i j : ι, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / f (∏ i, Nat.lcm (d i) (e i))
        else 0) -
      ∑ u ∈ S_base, (y u) ^ 2 / g_fn (∏ i, u i)| ≤
    C_y ^ 2 * ((∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1) *
      ∑ u ∈ S_base, (Y u) ^ 2 / g_fn (∏ i, u i) := by
  intro y S_sqf
  rw [selberg_diag_identity S_base hS_pos hS_sqf hS_cop hS_le hS_down
    f g_fn hf1 hg1 hf_pos hg_pos hf_mul hg_mul hfg lam]
  set T_mat : Finset (ι × ι → ℕ) :=
    (Fintype.piFinset (fun _ : ι × ι => Finset.Icc 1 R)).filter
      (fun t => Squarefree (∏ p, t p) ∧ Nat.Coprime (∏ p, t p) K ∧ ∏ p, t p ≤ R)
  set rowP : (ι × ι → ℕ) → (ι → ℕ) := fun t i => ∏ j, t (i, j)
  set colP : (ι × ι → ℕ) → (ι → ℕ) := fun t j => ∏ i, t (i, j)
  set offDiag : Finset (ι × ι) := Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2)
  set A_all := T_mat.filter (fun t => rowP t ∈ S_base ∧ colP t ∈ S_base)
  set A_diag := A_all.filter (fun t => ∀ p ∈ offDiag, t p = 1)
  set A_off := A_all.filter (fun t => ¬ ∀ p ∈ offDiag, t p = 1)
  -- Diagonal part equals ∑ u ∈ S_base, (y u)^2 / g_fn(∏ u)!
  have hdiag_eq : ∑ t ∈ A_diag,
      (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t) =
      ∑ u ∈ S_base, (y u) ^ 2 / g_fn (∏ i, u i) := by
    symm
    refine Finset.sum_nbij (fun u p => if p.1 = p.2 then u p.1 else 1) ?_ ?_ ?_ ?_
    · intro u hu
      let t : ι × ι → ℕ := fun p => if p.1 = p.2 then u p.1 else 1
      have hprod_t : ∏ p : ι × ι, t p = ∏ i : ι, u i := by
        rw [Fintype.prod_prod_type]
        apply Finset.prod_congr rfl; intro i _
        rw [Finset.prod_eq_single i]
        · simp [t]
        · intro j _ hji; simp [t, hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hrow_t : rowP t = u := by
        funext i; dsimp only [rowP, t]
        rw [Finset.prod_eq_single i (fun j _ hji => if_neg hji.symm) (fun h => absurd (Finset.mem_univ i) h)]
        simp
      have hcol_t : colP t = u := by
        funext j; dsimp only [colP, t]
        rw [Finset.prod_eq_single j (fun i _ hij => if_neg hij) (fun h => absurd (Finset.mem_univ j) h)]
        simp
      have ht_mem : t ∈ T_mat := by
        rw [Finset.mem_filter]; refine ⟨Fintype.mem_piFinset.mpr fun p => ?_, ?_, ?_, ?_⟩
        · dsimp only [t]; split_ifs with h
          · exact Finset.mem_Icc.mpr ⟨hS_pos u hu p.1,
              (Nat.le_of_dvd (Finset.prod_pos fun i _ => hS_pos u hu i)
                (Finset.dvd_prod_of_mem u (Finset.mem_univ p.1))).trans (hS_le u hu)⟩
          · exact Finset.mem_Icc.mpr ⟨le_rfl, (Finset.prod_pos fun i _ => hS_pos u hu i).trans_le (hS_le u hu)⟩
        · rw [hprod_t]; exact hS_sqf u hu
        · rw [hprod_t]; exact hS_cop u hu
        · rw [hprod_t]; exact hS_le u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht_mem,
        by change rowP t ∈ S_base; rw [hrow_t]; exact hu,
        by change colP t ∈ S_base; rw [hcol_t]; exact hu⟩,
        fun p hp => by dsimp only [t]; exact if_neg (Finset.mem_filter.mp hp).2⟩
    · intro u₁ _ u₂ _ heq
      funext i
      have h := congrFun heq (i, i)
      simpa using h
    · intro t ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ht
      obtain ⟨⟨_, hrowS, _⟩, hoff1⟩ := ht
      refine ⟨fun i => t (i, i), ?_, ?_⟩
      · have hrow_eq : rowP t = fun i => t (i, i) := by
          funext i; dsimp only [rowP]
          rw [Finset.prod_eq_single i]
          · intro j _ hji; exact hoff1 (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji.symm⟩)
          · intro h; exact absurd (Finset.mem_univ i) h
        exact Finset.mem_coe.mpr (hrow_eq ▸ hrowS)
      · funext p; by_cases h : p.1 = p.2
        · cases p; dsimp only at h; subst h; simp
        · simp [h, hoff1 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
    · intro u hu
      let t : ι × ι → ℕ := fun p => if p.1 = p.2 then u p.1 else 1
      have hrow_t : rowP t = u := by
        funext i; dsimp only [rowP, t]
        rw [Finset.prod_eq_single i (fun j _ hji => if_neg hji.symm) (fun h => absurd (Finset.mem_univ i) h)]
        simp
      have hcol_t : colP t = u := by
        funext j; dsimp only [colP, t]
        rw [Finset.prod_eq_single j (fun i _ hij => if_neg hij) (fun h => absurd (Finset.mem_univ j) h)]
        simp
      have hoff_prod : ∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2 = 1 := by
        apply Finset.prod_eq_one; intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        simp [t, hne, hg1]
      have hdiag_prod : ∏ i : ι, g_fn (t (i, i)) = g_fn (∏ i : ι, u i) := by
        have : ∀ i : ι, t (i, i) = u i := fun i => by simp [t]
        simp_rw [this]
        exact (mult_prod_of_squarefree Finset.univ u K g_fn hg1 hg_mul
          (fun i _ => hS_pos u hu i) (hS_sqf u hu) (hS_cop u hu)).symm
      rw [show (fun p : ι × ι => if p.1 = p.2 then u p.1 else 1) = t from rfl,
        hrow_t, hcol_t, hoff_prod, hdiag_prod]
      ring
  have hsplit_sum : ∑ t ∈ A_all,
        (1 / (∏ i : ι, g_fn (t (i, i)))) *
          (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2) *
          y (rowP t) * y (colP t) -
        ∑ u ∈ S_base, (y u) ^ 2 / g_fn (∏ i, u i) =
      ∑ t ∈ A_off,
        (1 / (∏ i : ι, g_fn (t (i, i)))) *
          (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2) *
          y (rowP t) * y (colP t) := by
    rw [← hdiag_eq]
    have hadd := Finset.sum_filter_add_sum_filter_not A_all (fun t => ∀ p ∈ offDiag, t p = 1)
      (fun t => (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t))
    linarith
  rw [hsplit_sum]
  -- Bound |sum over A_off| termwise via |y(rowP t) * y(colP t)| <= C_y^2 * Y(diag t)^2!
  let diagU : (ι × ι → ℕ) → (ι → ℕ) := fun t i => t (i, i)
  let offS : (ι × ι → ℕ) → (↥offDiag → ℕ) := fun t p => t p.1
  set OffDom := (Fintype.piFinset (fun _ : ↥offDiag => S_sqf)).filter (fun s => ¬ ∀ p : ↥offDiag, s p = 1)
  have hcard_off : offDiag.card = Fintype.card ι * (Fintype.card ι - 1) := by
    have hsplit : (Finset.univ : Finset (ι × ι)) =
        (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) ∪ offDiag := by
      ext p; simp only [offDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; exact em _
    have hdisj : Disjoint (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)) offDiag := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [offDiag, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    have hcard_all : (Finset.univ : Finset (ι × ι)).card = Fintype.card ι * Fintype.card ι := by
      simp [Fintype.card_prod]
    have hcard_diag : (Finset.univ.filter (fun p : ι × ι => p.1 = p.2)).card = Fintype.card ι := by
      rw [← Finset.card_univ (α := ι)]
      symm
      refine Finset.card_nbij (fun i => (i, i)) ?_ ?_ ?_
      · intro i _; simp
      · intro i₁ _ i₂ _ h; exact (Prod.mk.inj h).1
      · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨p.1, Finset.mem_coe.mpr (Finset.mem_univ _), Prod.ext rfl hp⟩
    have hsum := congrArg Finset.card hsplit
    rw [Finset.card_union_of_disjoint hdisj, hcard_all, hcard_diag] at hsum
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · rw [h0] at hsum ⊢; omega
    · have : Fintype.card ι * Fintype.card ι = Fintype.card ι + Fintype.card ι * (Fintype.card ι - 1) := by
        cases h : Fintype.card ι with
        | zero => omega
        | succ k => simp [Nat.mul_succ]; ring
      omega
  have h1 : |∑ t ∈ A_off, (1 / (∏ i : ι, g_fn (t (i, i)))) *
        (∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2) *
        y (rowP t) * y (colP t)| ≤
      ∑ t ∈ A_off, (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    rw [Finset.mem_filter, Finset.mem_filter] at ht
    obtain ⟨⟨htT, hrowS, hcolS⟩, _⟩ := ht
    have ht_props := (Finset.mem_filter.mp htT).2
    have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).1
    have hdiag_dvd_row : ∀ i, diagU t i ∣ rowP t i := fun i =>
      Finset.dvd_prod_of_mem (fun j => t (i, j)) (Finset.mem_univ i)
    have hdiag_dvd_col : ∀ j, diagU t j ∣ colP t j := fun j =>
      Finset.dvd_prod_of_mem (fun i => t (i, j)) (Finset.mem_univ j)
    have hdiagS : diagU t ∈ S_base :=
      hS_down (rowP t) hrowS (diagU t) fun i => ⟨ht_pos (i, i), hdiag_dvd_row i⟩
    have hg_diag_pos : 0 < ∏ i : ι, g_fn (t (i, i)) := by
      rw [← mult_prod_of_squarefree Finset.univ (diagU t) K g_fn hg1 hg_mul
        (fun i _ => ht_pos (i, i)) (hS_sqf _ hdiagS) (hS_cop _ hdiagS)]
      exact hg_pos _ (hS_sqf _ hdiagS) (hS_cop _ hdiagS)
    have hg_diag_eq : ∏ i : ι, g_fn (t (i, i)) = g_fn (∏ i, diagU t i) :=
      (mult_prod_of_squarefree Finset.univ (diagU t) K g_fn hg1 hg_mul
        (fun i _ => ht_pos (i, i)) (hS_sqf _ hdiagS) (hS_cop _ hdiagS)).symm
    have hμ_abs : |∏ p ∈ offDiag, (ArithmeticFunction.moebius (t p) : ℝ) / (g_fn (t p)) ^ 2| =
        ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2 := by
      rw [Finset.abs_prod, Finset.univ_eq_attach, ← Finset.prod_attach offDiag]
      apply Finset.prod_congr rfl; intro p _
      have hsqp : Squarefree (t p.1) :=
        ht_props.1.squarefree_of_dvd (Finset.dvd_prod_of_mem t (Finset.mem_univ p.1))
      have hμ1 : |(ArithmeticFunction.moebius (t p.1) : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsqp]; push_cast; simp
      rw [abs_div, hμ1, abs_of_nonneg (sq_nonneg _)]
    have hy_row : |y (rowP t)| ≤ C_y * Y (diagU t) :=
      (hy_le (rowP t) hrowS).trans (mul_le_mul_of_nonneg_left (hY_anti _ hdiagS _ hrowS hdiag_dvd_row) hCy)
    have hy_col : |y (colP t)| ≤ C_y * Y (diagU t) :=
      (hy_le (colP t) hcolS).trans (mul_le_mul_of_nonneg_left (hY_anti _ hdiagS _ hcolS hdiag_dvd_col) hCy)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hg_diag_pos), hμ_abs, hg_diag_eq]
    have hprod_nn : 0 ≤ ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2 :=
      Finset.prod_nonneg fun _ _ => by positivity
    have hprod_y : |y (rowP t)| * |y (colP t)| ≤ (C_y * Y (diagU t)) ^ 2 := by
      rw [sq]; exact mul_le_mul hy_row hy_col (abs_nonneg _) (mul_nonneg hCy (hY_nn _ hdiagS))
    calc (1 / g_fn (∏ i, diagU t i)) * (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) *
          |y (rowP t)| * |y (colP t)|
        = (1 / g_fn (∏ i, diagU t i)) * (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) *
          (|y (rowP t)| * |y (colP t)|) := by ring
      _ ≤ (1 / g_fn (∏ i, diagU t i)) * (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) *
          ((C_y * Y (diagU t)) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_y (mul_nonneg (one_div_nonneg.mpr
            (hg_pos _ (hS_sqf _ hdiagS) (hS_cop _ hdiagS)).le) hprod_nn)
      _ = (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
          (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) := by ring
  -- Inject A_off into S_base ×ˢ OffDom via t ↦ (diagU t, offS t)!
  have hinj : Set.InjOn (fun t : ι × ι → ℕ => (diagU t, offS t)) (A_off : Set _) := by
    intro t₁ _ t₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext p
    by_cases hp : p.1 = p.2
    · cases p; dsimp only at hp; subst hp; exact congrFun h1 _
    · exact congrFun h2 ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  have hmaps : ∀ t ∈ A_off, (diagU t, offS t) ∈ S_base ×ˢ OffDom := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_filter] at ht
    obtain ⟨⟨htT, hrowS, _⟩, hnot1⟩ := ht
    have ht_props := (Finset.mem_filter.mp htT).2
    have ht_pos : ∀ p : ι × ι, 1 ≤ t p := fun p =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).1
    have ht_le : ∀ p : ι × ι, t p ≤ R := fun p =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp htT).1) p)).2
    have hdiagS : diagU t ∈ S_base :=
      hS_down (rowP t) hrowS (diagU t) fun i => ⟨ht_pos (i, i), Finset.dvd_prod_of_mem (fun j => t (i, j)) (Finset.mem_univ i)⟩
    refine Finset.mem_product.mpr ⟨hdiagS, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p => ?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos p.1, ht_le p.1⟩,
        ht_props.1.squarefree_of_dvd (Finset.dvd_prod_of_mem t (Finset.mem_univ p.1)),
        ht_props.2.1.coprime_dvd_left (Finset.dvd_prod_of_mem t (Finset.mem_univ p.1))⟩
    · intro hall; exact hnot1 fun p hp => hall ⟨p, hp⟩
  have h2 : ∑ t ∈ A_off, (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) ≤
      ∑ us ∈ S_base ×ˢ OffDom, (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2) := by
    have himg : ∑ t ∈ A_off, (C_y ^ 2 * ((Y (diagU t)) ^ 2 / g_fn (∏ i, diagU t i))) *
          (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (offS t p)) ^ 2) =
        ∑ us ∈ A_off.image (fun t => (diagU t, offS t)),
          (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
            (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2) :=
      (Finset.sum_image (f := fun us : (ι → ℕ) × (↥offDiag → ℕ) =>
        (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
          (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2)) hinj).symm
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun us hus _ => ?_
    have huS := (Finset.mem_product.mp hus).1
    have hg_pos_u : 0 < g_fn (∏ i, us.1 i) := hg_pos _ (hS_sqf _ huS) (hS_cop _ huS)
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hg_pos_u.le))
      (Finset.prod_nonneg fun _ _ => by positivity)
  -- Evaluate sum over OffDom = (sum over S_sqf)^(offDiag.card) - 1!
  have h1_mem_sqf : 1 ∈ S_sqf :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left K⟩
  have hoff_sum : ∑ s ∈ OffDom, ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (s p)) ^ 2 =
      (∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1 := by
    set AllOff := Fintype.piFinset (fun _ : ↥offDiag => S_sqf)
    have hones : (fun _ : ↥offDiag => (1 : ℕ)) ∈ AllOff := Fintype.mem_piFinset.mpr fun _ => h1_mem_sqf
    have hOff_eq : OffDom = AllOff.erase (fun _ => 1) := by
      ext s; simp only [OffDom, Finset.mem_filter, Finset.mem_erase, ne_eq, funext_iff]
      tauto
    rw [hOff_eq]
    have hadd := Finset.add_sum_erase AllOff (fun s => ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (s p)) ^ 2) hones
    have hone_val : ∏ _p : ↥offDiag, (1 : ℝ) / (g_fn 1) ^ 2 = 1 := by simp [hg1]
    have hall_val : ∑ s ∈ AllOff, ∏ p : ↥offDiag, (1 : ℝ) / (g_fn (s p)) ^ 2 =
        (∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) := by
      rw [← Finset.prod_univ_sum (t := fun _ : ↥offDiag => S_sqf) (f := fun _ n => (1 : ℝ) / (g_fn n) ^ 2),
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_off]
    linarith
  have hprod_sum : ∑ us ∈ S_base ×ˢ OffDom, (C_y ^ 2 * ((Y us.1) ^ 2 / g_fn (∏ i, us.1 i))) *
        (∏ p : ↥offDiag, (1 : ℝ) / (g_fn (us.2 p)) ^ 2) =
      C_y ^ 2 * ((∑ n ∈ S_sqf, (1 : ℝ) / (g_fn n) ^ 2) ^ (Fintype.card ι * (Fintype.card ι - 1)) - 1) *
        ∑ u ∈ S_base, (Y u) ^ 2 / g_fn (∏ i, u i) := by
    rw [Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, hoff_sum, ← Finset.mul_sum]
    ring
  exact (h1.trans h2).trans_eq hprod_sum

lemma mobius_inversion_tuple {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ℕ} (S_base : Finset (ι → ℕ))
    (hS_pos : ∀ d ∈ S_base, ∀ i, 1 ≤ d i)
    (hS_sqf : ∀ d ∈ S_base, Squarefree (∏ i, d i))
    (hS_cop : ∀ d ∈ S_base, Nat.Coprime (∏ i, d i) K)
    (hS_down : ∀ v ∈ S_base, ∀ d : ι → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ S_base)
    (f g_fn : ℕ → ℝ)
    (hf_pos : ∀ n, Squarefree n → Nat.Coprime n K → 0 < f n)
    (hg_pos : ∀ n, Squarefree n → Nat.Coprime n K → 0 < g_fn n)
    (y : (ι → ℕ) → ℝ) :
    let lam : (ι → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * f (∏ i, d i) *
        ∑ w ∈ S_base.filter (fun w => ∀ i, d i ∣ w i), y w / g_fn (∏ i, w i)
    ∀ v ∈ S_base,
      (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i) = y v := by
  intro lam v hv
  have h1 : ∑ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i), lam d / f (∏ i, d i) =
      ∑ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
        (y w / g_fn (∏ i, w i)) *
          ∑ d ∈ S_base.filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)),
            (ArithmeticFunction.moebius (∏ i, d i) : ℝ) := by
    have hstep : ∀ d ∈ S_base.filter (fun d => ∀ i, v i ∣ d i),
        lam d / f (∏ i, d i) =
          ∑ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
            if (∀ i, d i ∣ w i) then (y w / g_fn (∏ i, w i)) * (ArithmeticFunction.moebius (∏ i, d i) : ℝ) else 0 := by
      intro d hd
      have hdS : d ∈ S_base := (Finset.mem_filter.mp hd).1
      have hvd : ∀ i, v i ∣ d i := (Finset.mem_filter.mp hd).2
      have hfd_ne : f (∏ i, d i) ≠ 0 := (hf_pos _ (hS_sqf d hdS) (hS_cop d hdS)).ne'
      have hcancel : lam d / f (∏ i, d i) =
          (ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
            ∑ w ∈ S_base.filter (fun w => ∀ i, d i ∣ w i), y w / g_fn (∏ i, w i) := by
        dsimp only [lam]; field_simp [hfd_ne]
      rw [hcancel, Finset.mul_sum, ← Finset.sum_filter]
      have hflt : (S_base.filter (fun w => ∀ i, v i ∣ w i)).filter (fun w => ∀ i, d i ∣ w i) =
          S_base.filter (fun w => ∀ i, d i ∣ w i) := by
        ext w; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i => (hvd i).trans (h.2 i)⟩, h.2⟩⟩
      rw [hflt]
      apply Finset.sum_congr rfl; intro w _; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  -- Evaluate the inner Mobius sum over d with v ∣ d ∣ w!
  have hinner : ∀ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
      ∑ d ∈ S_base.filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)),
        (ArithmeticFunction.moebius (∏ i, d i) : ℝ) =
      if w = v then (ArithmeticFunction.moebius (∏ i, v i) : ℝ) else 0 := by
    intro w hw
    have hwS : w ∈ S_base := (Finset.mem_filter.mp hw).1
    have hvw : ∀ i, v i ∣ w i := (Finset.mem_filter.mp hw).2
    -- Bijection: t ∈ piFinset (fun i => (w i / v i).divisors) ↦ (fun i => v i * t i)
    let Tdiv : Finset (ι → ℕ) := Fintype.piFinset (fun i : ι => (w i / v i).divisors)
    have hbij : ∑ d ∈ S_base.filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ w i)),
          (ArithmeticFunction.moebius (∏ i, d i) : ℝ) =
        ∑ t ∈ Tdiv, (ArithmeticFunction.moebius (∏ i, v i) : ℝ) *
          ∏ i : ι, (ArithmeticFunction.moebius (t i) : ℝ) := by
      symm
      refine Finset.sum_nbij (fun t i => v i * t i) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Fintype.mem_piFinset] at ht
        have ht_dvd : ∀ i, t i ∣ w i / v i := fun i => Nat.dvd_of_mem_divisors (ht i)
        have hvt_dvd : ∀ i, v i * t i ∣ w i := fun i => by
          rw [← Nat.mul_div_cancel' (hvw i)]; exact Nat.mul_dvd_mul_left (v i) (ht_dvd i)
        have hvt_pos : ∀ i, 1 ≤ v i * t i := fun i =>
          Nat.mul_pos (hS_pos v hv i) (Nat.pos_of_mem_divisors (ht i))
        exact Finset.mem_filter.mpr ⟨hS_down w hwS _ fun i => ⟨hvt_pos i, hvt_dvd i⟩,
          fun i => dvd_mul_right (v i) (t i), hvt_dvd⟩
      · intro t₁ _ t₂ _ heq
        funext i
        exact Nat.eq_of_mul_eq_mul_left (hS_pos v hv i) (congrFun heq i)
      · intro d hd
        rw [Finset.mem_coe, Finset.mem_filter] at hd
        refine ⟨fun i => d i / v i, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_), ?_⟩
        · rw [Nat.mem_divisors]
          have hdiv_pos : w i / v i ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (hS_pos w hwS i) (hvw i)) (hS_pos v hv i)).ne'
          refine ⟨?_, hdiv_pos⟩
          obtain ⟨k, hk⟩ := hd.2.2 i
          have h1 : v i * (d i / v i) * k = v i * (w i / v i) := by
            rw [Nat.mul_div_cancel' (hd.2.1 i), ← hk, Nat.mul_div_cancel' (hvw i)]
          exact ⟨k, Nat.eq_of_mul_eq_mul_left (hS_pos v hv i) (by linarith)⟩
        · funext i; exact Nat.mul_div_cancel' (hd.2.1 i)
      · intro t ht
        rw [Fintype.mem_piFinset] at ht
        have hvt_dvd : ∀ i, v i * t i ∣ w i := fun i => by
          rw [← Nat.mul_div_cancel' (hvw i)]; exact Nat.mul_dvd_mul_left (v i) (Nat.dvd_of_mem_divisors (ht i))
        have hsq_vt : Squarefree (∏ i, (v i * t i)) :=
          (hS_sqf w hwS).squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hvt_dvd i)
        rw [Finset.prod_mul_distrib] at hsq_vt ⊢
        have hcop_vt := (Nat.squarefree_mul_iff.mp hsq_vt).1
        have hsq_t := (Nat.squarefree_mul_iff.mp hsq_vt).2.2
        rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
            ArithmeticFunction.isMultiplicative_moebius hcop_vt,
          moebius_prod_of_squarefree Finset.univ t (fun i _ => Nat.pos_of_mem_divisors (ht i)) hsq_t]
        push_cast; rfl
    rw [hbij, ← Finset.mul_sum,
      ← Finset.prod_univ_sum (t := fun i : ι => (w i / v i).divisors) (f := fun _ d => (ArithmeticFunction.moebius d : ℝ))]
    have hprod_eval : (∏ i : ι, ∑ d ∈ (w i / v i).divisors, (ArithmeticFunction.moebius d : ℝ)) =
        if w = v then 1 else 0 := by
      have hstep : ∀ i : ι, ∑ d ∈ (w i / v i).divisors, (ArithmeticFunction.moebius d : ℝ) =
          if w i / v i = 1 then 1 else 0 := fun i =>
        sum_moebius_divisors_eq (Nat.div_pos (Nat.le_of_dvd (hS_pos w hwS i) (hvw i)) (hS_pos v hv i))
      rw [Finset.prod_congr rfl (fun i _ => hstep i)]
      by_cases hwv : w = v
      · subst hwv; rw [if_pos rfl]
        apply Finset.prod_eq_one; intro i _
        rw [Nat.div_self (hS_pos w hwS i), if_pos rfl]
      · rw [if_neg hwv]
        have hex : ∃ i, w i ≠ v i := by
          by_contra hall; push Not at hall; exact hwv (funext hall)
        obtain ⟨i, hi⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [if_neg]; intro h1
        have : w i = v i := by rw [← Nat.mul_div_cancel' (hvw i), h1, mul_one]
        exact hi this
    rw [hprod_eval]; split_ifs <;> ring
  rw [h1, Finset.sum_congr rfl (fun w hw => by rw [hinner w hw])]
  have hsum_v : (∑ w ∈ S_base.filter (fun w => ∀ i, v i ∣ w i),
        (y w / g_fn (∏ i, w i)) * if w = v then (ArithmeticFunction.moebius (∏ i, v i) : ℝ) else 0) =
      (y v / g_fn (∏ i, v i)) * (ArithmeticFunction.moebius (∏ i, v i) : ℝ) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hwv; simp [hwv]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hv, fun _ => dvd_refl _⟩) h
  rw [hsum_v]
  have hgv_ne : g_fn (∏ i, v i) ≠ 0 := (hg_pos _ (hS_sqf v hv) (hS_cop v hv)).ne'
  have hμ_sq : (ArithmeticFunction.moebius (∏ i, v i) : ℝ) ^ 2 = 1 :=
    moebius_sq_of_squarefree (hS_sqf v hv)
  have halg : (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * g_fn (∏ i, v i) *
        ((y v / g_fn (∏ i, v i)) * (ArithmeticFunction.moebius (∏ i, v i) : ℝ)) =
      ((ArithmeticFunction.moebius (∏ i, v i) : ℝ) ^ 2) * y v := by
    field_simp [hgv_ne]
  rw [halg, hμ_sq, one_mul]

/- ## Section 4: `z_v` Approximation, `1 / phi2` Convolution, and Product Decoupling -/

def D_set (r K R : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 R)).filter
    (fun d => Squarefree (∏ i, d i) ∧ Nat.Coprime (∏ i, d i) K ∧ ∏ i, d i ≤ R)

def D0_set {r : ℕ} (K R : ℕ) (i₀ : Fin r) : Finset ({i : Fin r // i ≠ i₀} → ℕ) :=
  (Fintype.piFinset (fun _ : {i : Fin r // i ≠ i₀} => Finset.Icc 1 R)).filter
    (fun v => Squarefree (∏ i, v i) ∧ Nat.Coprime (∏ i, v i) K ∧ ∏ i, v i ≤ R)

def embedTuple {r : ℕ} (i₀ : Fin r) (v : {i : Fin r // i ≠ i₀} → ℕ) (w0 : ℕ) : Fin r → ℕ :=
  fun i => if h : i = i₀ then w0 else v ⟨i, h⟩

lemma prod_embedTuple {r : ℕ} (i₀ : Fin r) (v : {i : Fin r // i ≠ i₀} → ℕ) (w0 : ℕ) :
    ∏ i : Fin r, embedTuple i₀ v w0 i = w0 * ∏ i : {i : Fin r // i ≠ i₀}, v i := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  simp only [embedTuple, ↓reduceDIte]
  congr 1
  symm
  refine Finset.prod_nbij (fun i : {i : Fin r // i ≠ i₀} => i.1) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ i.1⟩
  · intro i₁ _ i₂ _ h; exact Subtype.ext h
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_erase] at hi
    exact ⟨⟨i, hi.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro i _; simp [i.2]

private lemma sum_div_totient_moebius {n : ℕ} (hsq : Squarefree n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ((d : ℝ) / (d.totient : ℝ)) =
      (ArithmeticFunction.moebius n : ℝ) / (n.totient : ℝ) := by
  rw [divisors_eq_powerset_image hsq,
    Finset.sum_image (prod_inj_on_powerset_primes fun p hp => Nat.prime_of_mem_primeFactors hp)]
  have hterm : ∀ s ∈ n.primeFactors.powerset,
      (ArithmeticFunction.moebius (∏ p ∈ s, p) : ℝ) * (((∏ p ∈ s, p : ℕ) : ℝ) / ((∏ p ∈ s, p).totient : ℝ)) =
        ∏ p ∈ s, (-(p : ℝ) / ((p : ℝ) - 1)) := by
    intro s hs
    rw [Finset.mem_powerset] at hs
    have hP : ∀ p ∈ s, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hs hp)
    have hsq_s : Squarefree (∏ p ∈ s, p) := by
      rw [squarefree_prod_iff s (fun p => p) (fun p hp => (hP p hp).pos)]
      exact ⟨fun p hp => (hP p hp).squarefree, fun p hp q hq hpq => (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq⟩
    rw [moebius_prod_of_squarefree s (fun p => p) (fun p hp => (hP p hp).pos) hsq_s,
      totient_prod_of_squarefree s (fun p => p) (fun p hp => (hP p hp).pos) hsq_s]
    push_cast
    rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro p hp
    have hpp := hP p hp
    rw [ArithmeticFunction.moebius_apply_prime hpp, Nat.totient_prime hpp,
      Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.prod_one_add]
  have hμn : (ArithmeticFunction.moebius n : ℝ) = ∏ p ∈ n.primeFactors, (-1 : ℝ) := by
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
    have hsqp : Squarefree (∏ p ∈ n.primeFactors, p) := by rwa [Nat.prod_primeFactors_of_squarefree hsq]
    rw [moebius_prod_of_squarefree _ (fun p => p) (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) hsqp]
    push_cast
    apply Finset.prod_congr rfl; intro p hp
    rw [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]; push_cast; rfl
  have htotn : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hsq, Nat.cast_prod]
    apply Finset.prod_congr rfl; intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]; norm_num
  rw [hμn, htotn, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl; intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
  ring

lemma z_wt_approx_Z_wt {r K D₀ R : ℕ} (hD : 4 ≤ D₀) (hR1 : 1 ≤ R)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (i₀ : Fin r) (y : (Fin r → ℕ) → ℝ)
    (hy_nn : ∀ w ∈ D_set r K R, 0 ≤ y w)
    (hy_anti : ∀ u ∈ D_set r K R, ∀ w ∈ D_set r K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ (D_set r K R).filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * (phi2 (∏ i, v i) : ℝ) *
        ∑ d ∈ (D0_set K R i₀).filter (fun d => ∀ i, v i ∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i, d i).totient : ℝ)
    let Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D_set r K R),
        y (embedTuple i₀ v w0) / (w0.totient : ℝ)
    ∀ v ∈ D0_set K R i₀,
      |z v - Z v| ≤ (2 / (D₀ : ℝ) + (Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1)) * Z v := by
  intro lam z Z v hv
  let ι₀ := {i : Fin r // i ≠ i₀}
  have hv_props := (Finset.mem_filter.mp hv).2
  have hv_pos : ∀ i : ι₀, 1 ≤ v i := fun i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)).1
  have hcard_ι₀ : Fintype.card ι₀ = r - 1 := by
    have h1 : Fintype.card {i : Fin r // i ≠ i₀} = (Finset.univ.erase i₀).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  -- Exact identity: z v = (phi2(∏ v) * ∏ v / φ(∏ v)^2) * ∑_{t} (μ(∏ t) / φ(∏ t)^2) * Z(v * t)
  have hS_down0 : ∀ w ∈ D0_set K R i₀, ∀ d : ι₀ → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ w i) → d ∈ D0_set K R i₀ := by
    intro w hw d hd
    have hw_p := (Finset.mem_filter.mp hw).2
    have hwdvd : (∏ i, d i) ∣ (∏ i, w i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => (hd i).2
    have hw_pos : 0 < ∏ i, w i := Finset.prod_pos fun i _ =>
      (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) i)).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1, (Nat.le_of_dvd (Finset.prod_pos fun j _ => (hd j).1)
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hw_pos hwdvd).trans hw_p.2.2)⟩,
      hw_p.1.squarefree_of_dvd hwdvd, hw_p.2.1.coprime_dvd_left hwdvd, (Nat.le_of_dvd hw_pos hwdvd).trans hw_p.2.2⟩
  have hzv_exact : z v =
      ((phi2 (∏ i, v i) : ℝ) * ((∏ i, v i : ℕ) : ℝ) / (((∏ i, v i).totient : ℝ) ^ 2)) *
        ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
          ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
            (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u := by
    -- Expand lam inside z v and swap sum over d and w!
    have hstep1 : ∑ d ∈ (D0_set K R i₀).filter (fun d => ∀ i, v i ∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i, d i).totient : ℝ) =
        ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
          (Z u / ((∏ i, u i).totient : ℝ)) *
            ∑ d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
              (ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
                (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) := by
      -- For each d with v | d, split w ∈ D_set with d | w into (u := w|_ι₀, w0 := w i₀)!
      have hlam_d : ∀ d ∈ (D0_set K R i₀).filter (fun d => ∀ i, v i ∣ d i),
          lam (embedTuple i₀ d 1) / ((∏ i, d i).totient : ℝ) =
            ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
              if (∀ i, d i ∣ u i) then
                (Z u / ((∏ i, u i).totient : ℝ)) *
                  ((ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
                    (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)))
              else 0 := by
        intro d hd
        have hd0 := (Finset.mem_filter.mp hd).1
        have hvd := (Finset.mem_filter.mp hd).2
        dsimp only [lam]
        rw [prod_embedTuple, one_mul]
        -- Biject {w ∈ D_set | ∀ i, embedTuple i₀ d 1 i ∣ w i} with Σ u ∈ D0_set.filter (d | ·), {w0 | embed u w0 ∈ D_set}!
        have hsum_w : ∑ w ∈ (D_set r K R).filter (fun w => ∀ i, embedTuple i₀ d 1 i ∣ w i),
              y w / ((∏ i, w i).totient : ℝ) =
            ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i),
              Z u / ((∏ i, u i).totient : ℝ) := by
          have hsig : ∑ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i),
                Z u / ((∏ i, u i).totient : ℝ) =
              ∑ uw ∈ ((D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i)).sigma
                (fun u => (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D_set r K R)),
                y (embedTuple i₀ uw.1 uw.2) / ((∏ i, embedTuple i₀ uw.1 uw.2 i).totient : ℝ) := by
            rw [Finset.sum_sigma]
            apply Finset.sum_congr rfl; intro u hu
            dsimp only [Z]
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl; intro w0 hw0
            have hmemD := (Finset.mem_filter.mp hw0).2
            have hsqD := (Finset.mem_filter.mp hmemD).2.1
            rw [prod_embedTuple] at hsqD ⊢
            rw [Nat.totient_mul (Nat.squarefree_mul_iff.mp hsqD).1]
            push_cast; ring
          rw [hsig]
          symm
          refine Finset.sum_nbij (fun uw => embedTuple i₀ uw.1 uw.2) ?_ ?_ ?_ ?_
          · intro uw huw
            simp only [Finset.mem_sigma, Finset.mem_filter] at huw
            refine Finset.mem_filter.mpr ⟨huw.2.2, fun i => ?_⟩
            dsimp only [embedTuple]
            by_cases h : i = i₀
            · simp [h]
            · simp only [h, ↓reduceDIte]; exact huw.1.2 ⟨i, h⟩
          · intro x _ y' _ heq
            have h1 : x.1 = y'.1 := by
              funext i; have h := congrFun heq i.1; simpa [embedTuple, i.2] using h
            have h2 : x.2 = y'.2 := by
              have h := congrFun heq i₀; simpa [embedTuple] using h
            exact Sigma.ext h1 (heq_of_eq h2)
          · intro w hw
            rw [Finset.mem_coe, Finset.mem_filter] at hw
            let u : ι₀ → ℕ := fun i => w i.1
            have huw : embedTuple i₀ u (w i₀) = w := by
              funext i; dsimp only [embedTuple, u]; split_ifs with h; exact h ▸ rfl; rfl
            have hw_p := (Finset.mem_filter.mp hw.1).2
            have hprod_w : w i₀ * ∏ i : ι₀, u i = ∏ i : Fin r, w i := by
              rw [← prod_embedTuple i₀ u (w i₀), huw]
            have hw0_pos : 1 ≤ w i₀ := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw.1).1) i₀)).1
            have hw0_le : w i₀ ≤ R := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw.1).1) i₀)).2
            have hu_mem : u ∈ D0_set K R i₀ := by
              refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
                (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw.1).1) i.1, ?_, ?_, ?_⟩
              · exact hw_p.1.squarefree_of_dvd ⟨w i₀, by linarith [hprod_w]⟩
              · exact hw_p.2.1.coprime_dvd_left ⟨w i₀, by linarith [hprod_w]⟩
              · exact (Nat.le_mul_of_pos_left _ hw0_pos).trans (hprod_w.le.trans hw_p.2.2)
            refine ⟨⟨u, w i₀⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hu_mem, fun i => ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw0_pos, hw0_le⟩, huw.symm ▸ hw.1⟩⟩), huw⟩
            have := hw.2 i.1; simpa [embedTuple, i.2, u] using this
          · intro _ _; rfl
        rw [hsum_w, ← Finset.sum_filter, Finset.filter_filter]
        have hflt : (D0_set K R i₀).filter (fun u => (∀ i, v i ∣ u i) ∧ (∀ i, d i ∣ u i)) =
            (D0_set K R i₀).filter (fun u => ∀ i, d i ∣ u i) := by
          ext u; simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i => (hvd i).trans (h.2 i), h.2⟩⟩
        rw [hflt, mul_div_right_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro u _; ring
      rw [Finset.sum_congr rfl hlam_d, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
    -- Evaluate inner sum over d with v ∣ d ∣ u using sum_div_totient_moebius!
    have hinner : ∀ u ∈ (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i),
        ∑ d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
          (ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
            (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) =
        (ArithmeticFunction.moebius (∏ i, v i) : ℝ) *
          (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
          ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
            ((∏ i, (u i / v i)).totient : ℝ)) := by
      intro u hu
      have hu0 := (Finset.mem_filter.mp hu).1
      have hvu := (Finset.mem_filter.mp hu).2
      have hu_sq := (Finset.mem_filter.mp hu0).2.1
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu0).1) i)).1
      let q : ι₀ → ℕ := fun i => u i / v i
      have hq_mul : ∀ i, v i * q i = u i := fun i => Nat.mul_div_cancel' (hvu i)
      have hprod_u : (∏ i, v i) * (∏ i, q i) = ∏ i, u i := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hq_mul i
      have hsq_vq : Squarefree ((∏ i, v i) * (∏ i, q i)) := hprod_u.symm ▸ hu_sq
      have hcop_vq := (Nat.squarefree_mul_iff.mp hsq_vq).1
      have hsq_q := (Nat.squarefree_mul_iff.mp hsq_vq).2.2
      -- Biject d (with v | d | u) with t ∈ (∏ i, q i).divisors!
      have hbij : ∑ d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)),
            (ArithmeticFunction.moebius (∏ i, d i) : ℝ) *
              (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) =
          ∑ t ∈ (∏ i, q i).divisors,
            ((ArithmeticFunction.moebius (∏ i, v i) : ℝ) *
              (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ))) *
            ((ArithmeticFunction.moebius t : ℝ) * ((t : ℝ) / (t.totient : ℝ))) := by
        refine Finset.sum_nbij (fun d => ∏ i, (d i / v i)) ?_ ?_ ?_ ?_
        · intro d hd
          rw [Finset.mem_filter] at hd
          refine Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_, hsq_q.ne_zero⟩
          obtain ⟨k, hk⟩ := hd.2.2 i
          exact ⟨k, Nat.eq_of_mul_eq_mul_left (hv_pos i) (by rw [← mul_assoc, Nat.mul_div_cancel' (hd.2.1 i), ← hk, hq_mul i])⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
          dsimp only at heq
          have hpair_q := (squarefree_prod_iff Finset.univ q (fun i _ => Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))).mp hsq_q
          funext i
          have hdvd1 : ∀ j, (d₁ j / v j) ∣ q j := fun j => by
            obtain ⟨k, hk⟩ := hd₁.2.2 j
            exact ⟨k, Nat.eq_of_mul_eq_mul_left (hv_pos j) (by rw [← mul_assoc, Nat.mul_div_cancel' (hd₁.2.1 j), ← hk, hq_mul j])⟩
          have hdvd2 : ∀ j, (d₂ j / v j) ∣ q j := fun j => by
            obtain ⟨k, hk⟩ := hd₂.2.2 j
            exact ⟨k, Nat.eq_of_mul_eq_mul_left (hv_pos j) (by rw [← mul_assoc, Nat.mul_div_cancel' (hd₂.2.1 j), ← hk, hq_mul j])⟩
          have hgcd1 : Nat.gcd (∏ j, (d₁ j / v j)) (q i) = d₁ i / v i := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hcop_rest : Nat.Coprime (∏ j ∈ Finset.univ.erase i, (d₁ j / v j)) (q i) :=
              Nat.coprime_prod_left_iff.mpr fun j hj =>
                (hpair_q.2 j (Finset.mem_univ _) i (Finset.mem_univ _) (Finset.mem_erase.mp hj).1).coprime_dvd_left (hdvd1 j)
            rw [mul_comm, hcop_rest.gcd_mul_left_cancel, Nat.gcd_eq_left (hdvd1 i)]
          have hgcd2 : Nat.gcd (∏ j, (d₂ j / v j)) (q i) = d₂ i / v i := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hcop_rest : Nat.Coprime (∏ j ∈ Finset.univ.erase i, (d₂ j / v j)) (q i) :=
              Nat.coprime_prod_left_iff.mpr fun j hj =>
                (hpair_q.2 j (Finset.mem_univ _) i (Finset.mem_univ _) (Finset.mem_erase.mp hj).1).coprime_dvd_left (hdvd2 j)
            rw [mul_comm, hcop_rest.gcd_mul_left_cancel, Nat.gcd_eq_left (hdvd2 i)]
          have hqeq : d₁ i / v i = d₂ i / v i := by rw [← hgcd1, heq, hgcd2]
          rw [← Nat.mul_div_cancel' (hd₁.2.1 i), hqeq, Nat.mul_div_cancel' (hd₂.2.1 i)]
        · intro t ht
          rw [Finset.mem_coe, Nat.mem_divisors] at ht
          let d : ι₀ → ℕ := fun i => v i * Nat.gcd t (q i)
          have hgcd_pos : ∀ i, 1 ≤ Nat.gcd t (q i) := fun i =>
            Nat.gcd_pos_of_pos_right t (Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))
          have hd_dvd_u : ∀ i, d i ∣ u i := fun i => by
            dsimp only [d]; rw [← hq_mul i]; exact Nat.mul_dvd_mul_left (v i) (Nat.gcd_dvd_right t (q i))
          have hd_mem : d ∈ (D0_set K R i₀).filter (fun d => (∀ i, v i ∣ d i) ∧ (∀ i, d i ∣ u i)) :=
            Finset.mem_filter.mpr ⟨hS_down0 u hu0 d fun i => ⟨Nat.mul_pos (hv_pos i) (hgcd_pos i), hd_dvd_u i⟩,
              fun i => dvd_mul_right (v i) _, hd_dvd_u⟩
          refine ⟨d, Finset.mem_coe.mpr hd_mem, ?_⟩
          have hdiv_eq : ∀ i, d i / v i = Nat.gcd t (q i) := fun i =>
            Nat.mul_div_cancel_left _ (hv_pos i)
          simp_rw [hdiv_eq]
          have hpair_q := (squarefree_prod_iff Finset.univ q (fun i _ => Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))).mp hsq_q
          -- ∏ i, gcd(t, q i) = gcd(t, ∏ i, q i) = t since q i are pairwise coprime and t | ∏ i, q i!
          have hprod_gcd : ∀ s : Finset ι₀, ∏ i ∈ s, Nat.gcd t (q i) = Nat.gcd t (∏ i ∈ s, q i) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
              have hcop_as : Nat.Coprime (q a) (∏ i ∈ s, q i) :=
                Nat.coprime_prod_right_iff.mpr fun i hi =>
                  hpair_q.2 a (Finset.mem_univ _) i (Finset.mem_univ _) (fun h => ha (h ▸ hi))
              exact (hcop_as.gcd_mul t).symm
          rw [hprod_gcd Finset.univ, Nat.gcd_eq_left ht.1]
        · intro d hd
          rw [Finset.mem_filter] at hd
          have hprod_d : ∏ i, d i = (∏ i, v i) * (∏ i, (d i / v i)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => (Nat.mul_div_cancel' (hd.2.1 i)).symm
          have hsq_d : Squarefree ((∏ i, v i) * (∏ i, (d i / v i))) :=
            hprod_d ▸ (Finset.mem_filter.mp hd.1).2.1
          have hcop_d := (Nat.squarefree_mul_iff.mp hsq_d).1
          rw [hprod_d,
            ArithmeticFunction.IsMultiplicative.map_mul_of_coprime ArithmeticFunction.isMultiplicative_moebius hcop_d,
            Nat.totient_mul hcop_d]
          push_cast; ring
      rw [hbij, ← Finset.mul_sum, sum_div_totient_moebius hsq_q]
    dsimp only [z]
    rw [hstep1, Finset.sum_congr rfl (fun u hu => by rw [hinner u hu]), Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u hu
    have hu0 := (Finset.mem_filter.mp hu).1
    have hvu := (Finset.mem_filter.mp hu).2
    have hprod_u : (∏ i, v i) * (∏ i, (u i / v i)) = ∏ i, u i := by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => Nat.mul_div_cancel' (hvu i)
    have hsq_u := (Finset.mem_filter.mp hu0).2.1
    have hcop_vu : Nat.Coprime (∏ i, v i) (∏ i, (u i / v i)) := by
      rw [← hprod_u, Nat.squarefree_mul_iff] at hsq_u; exact hsq_u.1
    have htot_u : (∏ i, u i).totient = (∏ i, v i).totient * (∏ i, (u i / v i)).totient := by
      rw [← hprod_u, Nat.totient_mul hcop_vu]
    have hμ_sq : (ArithmeticFunction.moebius (∏ i, v i) : ℝ) ^ 2 = 1 :=
      moebius_sq_of_squarefree hv_props.1
    rw [htot_u, Nat.cast_mul]
    have htotv_ne : ((∏ i, v i).totient : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun i _ => hv_pos i)).ne'
    have htotq_ne : ((∏ i, (u i / v i)).totient : ℝ) ≠ 0 := by
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu0).1) i)).1
      exact_mod_cast (Nat.totient_pos.mpr (Finset.prod_pos fun i _ =>
        Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i))).ne'
    calc (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * (phi2 (∏ i, v i) : ℝ) *
          (Z u / (((∏ i, v i).totient : ℝ) * ((∏ i, (u i / v i)).totient : ℝ)) *
            ((ArithmeticFunction.moebius (∏ i, v i) : ℝ) *
              (((∏ i, v i : ℕ) : ℝ) / ((∏ i, v i).totient : ℝ)) *
              ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
                ((∏ i, (u i / v i)).totient : ℝ))))
        = ((ArithmeticFunction.moebius (∏ i, v i) : ℝ) ^ 2) *
            ((phi2 (∏ i, v i) : ℝ) * ((∏ i, v i : ℕ) : ℝ) / (((∏ i, v i).totient : ℝ) ^ 2) *
              ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
                (((∏ i, (u i / v i)).totient : ℝ) ^ 2) * Z u)) := by
            field_simp [htotv_ne, htotq_ne]
      _ = _ := by rw [hμ_sq, one_mul]
  -- Now compare z v with Z v!
  set c_v : ℝ := (phi2 (∏ i, v i) : ℝ) * ((∏ i, v i : ℕ) : ℝ) / (((∏ i, v i).totient : ℝ) ^ 2)
  have hc_bds := phi2_mul_div_totient_sq_bounds hD hK_primes hv_props.1 hv_props.2.1
  have hc_nn : 0 ≤ c_v := by
    have : 2 / (D₀ : ℝ) ≤ 1 := by
      have hD4 : (4 : ℝ) ≤ D₀ := by exact_mod_cast hD
      rw [div_le_one (by linarith)]; linarith
    linarith [hc_bds.1]
  have hZ_nn : ∀ u ∈ D0_set K R i₀, 0 ≤ Z u := fun u _ =>
    Finset.sum_nonneg fun w0 hw0 => div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _)
  have hZ_anti : ∀ u ∈ D0_set K R i₀, (∀ i, v i ∣ u i) → Z u ≤ Z v := by
    intro u hu hvu
    dsimp only [Z]
    have hsub : (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D_set r K R) ⊆
        (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D_set r K R) := by
      intro w0 hw0
      rw [Finset.mem_filter] at hw0 ⊢
      refine ⟨hw0.1, ?_⟩
      have hmemD := hw0.2
      have hD_p := (Finset.mem_filter.mp hmemD).2
      have hprod_dvd : (∏ i, embedTuple i₀ v w0 i) ∣ (∏ i, embedTuple i₀ u w0 i) := by
        rw [prod_embedTuple, prod_embedTuple]
        exact Nat.mul_dvd_mul_left w0 (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hvu i)
      have hprod_u_pos : 0 < ∏ i, embedTuple i₀ u w0 i :=
        Finset.prod_pos fun i _ => (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hmemD).1) i)).1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_,
        hD_p.1.squarefree_of_dvd hprod_dvd, hD_p.2.1.coprime_dvd_left hprod_dvd,
        (Nat.le_of_dvd hprod_u_pos hprod_dvd).trans hD_p.2.2⟩
      dsimp only [embedTuple]; split_ifs with h
      · exact hw0.1
      · exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) ⟨i, h⟩
    refine (Finset.sum_le_sum fun w0 hw0 => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w0 hw0 _ =>
        div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine hy_anti _ (Finset.mem_filter.mp (hsub hw0)).2 _ (Finset.mem_filter.mp hw0).2 fun i => ?_
    dsimp only [embedTuple]; split_ifs with h; exact dvd_refl _; exact hvu ⟨i, h⟩
  set U_flt := (D0_set K R i₀).filter (fun u => ∀ i, v i ∣ u i)
  have hv_in_U : v ∈ U_flt := Finset.mem_filter.mpr ⟨hv, fun _ => dvd_refl _⟩
  have hsplit_v : ∑ u ∈ U_flt, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u =
      Z v + ∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u := by
    have hadd := Finset.add_sum_erase U_flt (fun u => ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
      (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u) hv_in_U
    have hv_term : ((ArithmeticFunction.moebius (∏ i, (v i / v i)) : ℝ) /
        (((∏ i, (v i / v i)).totient : ℝ) ^ 2)) * Z v = Z v := by
      have h1 : ∏ i : ι₀, (v i / v i) = 1 := Finset.prod_eq_one fun i _ => Nat.div_self (hv_pos i)
      rw [h1]; simp
    linarith
  rw [hzv_exact, hsplit_v]
  have hdiff_eq : c_v * (Z v + ∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u) - Z v =
      (c_v - 1) * Z v + c_v * ∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u := by ring
  rw [hdiff_eq]
  have hterm1 : |(c_v - 1) * Z v| ≤ (2 / (D₀ : ℝ)) * Z v := by
    rw [abs_mul, abs_of_nonneg (hZ_nn v hv)]
    have h1 : |c_v - 1| ≤ 2 / (D₀ : ℝ) := abs_le.mpr ⟨by linarith [hc_bds.1], by linarith [hc_bds.2]⟩
    exact mul_le_mul_of_nonneg_right h1 (hZ_nn v hv)
  -- Bound the tail sum over U_flt.erase v by ((∑_{n ∈ S_sqf} 1/φ(n)^2)^(r-1) - 1) * Z v!
  set S_sqf := (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
  set Q_all := Fintype.piFinset (fun _ : ι₀ => S_sqf)
  have h1_sqf : 1 ∈ S_sqf :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left K⟩
  have htail : |∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
        (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| ≤
      (Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) * Z v := by
    have h1 : |∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
          (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| ≤
        ∑ u ∈ U_flt.erase v, (∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) * Z v := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
      rw [Finset.mem_erase, Finset.mem_filter] at hu
      have hu0 := hu.2.1
      have hvu := hu.2.2
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu0).1) i)).1
      have hq_pos : ∀ i : ι₀, 1 ≤ u i / v i := fun i =>
        Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hvu i)) (hv_pos i)
      have hprod_u : (∏ i, v i) * (∏ i, (u i / v i)) = ∏ i, u i := by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => Nat.mul_div_cancel' (hvu i)
      have hsq_q : Squarefree (∏ i, (u i / v i)) :=
        (Finset.mem_filter.mp hu0).2.1.squarefree_of_dvd ⟨∏ i, v i, by linarith [hprod_u]⟩
      have hμ1 : |(ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq_q]; push_cast; simp
      rw [abs_mul, abs_div, hμ1, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hZ_nn u hu0),
        totient_prod_of_squarefree Finset.univ (fun i => u i / v i) (fun i _ => hq_pos i) hsq_q]
      push_cast
      rw [← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
      have hrew : ∏ i : ι₀, (((u i / v i).totient : ℝ) ^ 2)⁻¹ =
          ∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2) :=
        Finset.prod_congr rfl fun i _ => (one_div _).symm
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hZ_anti u hu0 hvu) (Finset.prod_nonneg fun _ _ => by positivity)
    -- Inject U_flt.erase v into Q_all.erase (fun _ => 1) via u ↦ (fun i => u i / v i)!
    have hinj : Set.InjOn (fun u : ι₀ → ℕ => fun i => u i / v i) ((U_flt.erase v : Finset _) : Set _) := by
      intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hu₁ hu₂
      funext i
      rw [← Nat.mul_div_cancel' (hu₁.2.2 i), congrFun heq i, Nat.mul_div_cancel' (hu₂.2.2 i)]
    have hmaps : ∀ u ∈ U_flt.erase v, (fun i => u i / v i) ∈ Q_all.erase (fun _ => 1) := by
      intro u hu
      rw [Finset.mem_erase, Finset.mem_filter] at hu
      have hu_p := (Finset.mem_filter.mp hu.2.1).2
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu.2.1).1) i)).1
      refine Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr fun i => ?_⟩
      · intro h1; apply hu.1; funext i
        rw [← Nat.mul_div_cancel' (hu.2.2 i), congrFun h1 i, mul_one]
      · have hdvd : (u i / v i) ∣ ∏ j, u j :=
          (Nat.div_dvd_of_dvd (hu.2.2 i)).trans (Finset.dvd_prod_of_mem u (Finset.mem_univ i))
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hu.2.2 i)) (hv_pos i),
          (Nat.div_le_self (u i) (v i)).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu.2.1).1) i)).2⟩,
          hu_p.1.squarefree_of_dvd hdvd, hu_p.2.1.coprime_dvd_left hdvd⟩
    have h2 : ∑ u ∈ U_flt.erase v, (∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) ≤
        ∑ q ∈ Q_all.erase (fun _ => 1), ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 := by
      have himg : ∑ u ∈ U_flt.erase v, (∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) =
          ∑ q ∈ (U_flt.erase v).image (fun u i => u i / v i), ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 :=
        (Finset.sum_image (f := fun q : ι₀ → ℕ => ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2) hinj).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity)
    have hQ_eval : ∑ q ∈ Q_all.erase (fun _ => 1), ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 =
        (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1) - 1 := by
      have h1mem : (fun _ : ι₀ => (1 : ℕ)) ∈ Q_all := Fintype.mem_piFinset.mpr fun _ => h1_sqf
      have hadd := Finset.add_sum_erase Q_all (fun q => ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2) h1mem
      have h1val : ∏ _i : ι₀, (1 : ℝ) / (((1 : ℕ).totient : ℝ) ^ 2) = 1 := by simp
      have hall : ∑ q ∈ Q_all, ∏ i : ι₀, (1 : ℝ) / ((q i).totient : ℝ) ^ 2 =
          (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1) := by
        rw [← Finset.prod_univ_sum (t := fun _ : ι₀ => S_sqf) (f := fun _ n => (1 : ℝ) / ((n.totient : ℝ) ^ 2)),
          Finset.prod_const, Finset.card_univ, hcard_ι₀]
      linarith
    have hexp_le : (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1) ≤
        Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by
      calc (∑ n ∈ S_sqf, (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (r - 1)
          ≤ (Real.exp (2 / (D₀ : ℝ))) ^ (r - 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_totient_sq_le hD hK_primes) _
        _ = Real.exp (((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by congr 1; ring
    calc _ ≤ (∑ u ∈ U_flt.erase v, ∏ i : ι₀, (1 : ℝ) / (((u i / v i).totient : ℝ) ^ 2)) * Z v := by
            rw [Finset.sum_mul]; exact h1
      _ ≤ (Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) * Z v :=
            mul_le_mul_of_nonneg_right (by linarith [h2, hQ_eval, hexp_le]) (hZ_nn v hv)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul c_v, abs_of_nonneg hc_nn]
  have htail_nn : 0 ≤ |∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
      (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| := abs_nonneg _
  have h2 := mul_le_mul hc_bds.2 htail htail_nn (by norm_num)
  change c_v * |∑ u ∈ U_flt.erase v, ((ArithmeticFunction.moebius (∏ i, (u i / v i)) : ℝ) /
      (((∏ i, (u i / v i)).totient : ℝ) ^ 2)) * Z u| ≤
    1 * ((Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) * Z v) at h2
  linarith [hterm1, h2]

lemma inv_phi2_sum_approx {r K D₀ R : ℕ} (hD : 6 ≤ D₀) (_hR1 : 1 ≤ R)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (i₀ : Fin r) (Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ)
    (hZ_nn : ∀ u ∈ D0_set K R i₀, 0 ≤ Z u)
    (hZ_anti : ∀ u ∈ D0_set K R i₀, ∀ v ∈ D0_set K R i₀, (∀ i, u i ∣ v i) → Z v ≤ Z u) :
    let S_phi := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    let S_phi2 := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / (phi2 (∏ i, u i) : ℝ)
    S_phi ≤ S_phi2 ∧ S_phi2 ≤ Real.exp (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) * S_phi := by
  intro S_phi S_phi2
  let ι₀ := {i : Fin r // i ≠ i₀}
  have hcard_ι₀ : Fintype.card ι₀ = r - 1 := by
    have h1 : Fintype.card {i : Fin r // i ≠ i₀} = (Finset.univ.erase i₀).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hodd : ∀ u ∈ D0_set K R i₀, ∀ p ∈ (∏ i, u i).primeFactors, 3 ≤ p := by
    intro u hu p hp
    have hu_p := (Finset.mem_filter.mp hu).2
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra hlt
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
    rw [hu_p.2.1.gcd_eq_one] at this; exact hpp.not_dvd_one this
  constructor
  · apply Finset.sum_le_sum; intro u hu
    have hu_p := (Finset.mem_filter.mp hu).2
    have hphi2_pos : (0 : ℝ) < phi2 (∏ i, u i) := by exact_mod_cast phi2_pos (hodd u hu)
    have hle : (phi2 (∏ i, u i) : ℝ) ≤ ((∏ i, u i).totient : ℝ) := by
      rw [totient_eq_prod_primeFactors_of_squarefree hu_p.1]
      dsimp only [phi2]; push_cast
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => by
        exact_mod_cast (show p - 2 ≤ p - 1 by omega)
    exact div_le_div_of_nonneg_left (sq_nonneg _) hphi2_pos hle
  · -- Expand 1 / phi2(∏ u) = ∑_{b | u} 1 / (φ(∏(u/b)) * φ(∏ b) * phi2(∏ b))!
    have hexpand : S_phi2 = ∑ u ∈ D0_set K R i₀,
        ∑ b ∈ Fintype.piFinset (fun i : ι₀ => (u i).divisors),
          (Z u) ^ 2 / (((∏ i, (u i / b i)).totient : ℝ) * ((∏ i, b i).totient : ℝ) * (phi2 (∏ i, b i) : ℝ)) := by
      dsimp only [S_phi2]
      apply Finset.sum_congr rfl; intro u hu
      have hu_p := (Finset.mem_filter.mp hu).2
      have hu_pos : ∀ i : ι₀, 1 ≤ u i := fun i =>
        (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).1
      rw [div_eq_mul_one_div, inv_phi2_eq_sum_inv_phi hu_p.1 (hodd u hu), Finset.mul_sum]
      -- Biject b ∈ piFinset (fun i => (u i).divisors) with B ∈ (∏ i, u i).divisors via b ↦ ∏ i, b i!
      have hpair_u := (squarefree_prod_iff Finset.univ u (fun i _ => hu_pos i)).mp hu_p.1
      symm
      refine Finset.sum_nbij (fun b => ∏ i, b i) ?_ ?_ ?_ ?_
      · intro b hb
        rw [Fintype.mem_piFinset] at hb
        exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.dvd_of_mem_divisors (hb i), hu_p.1.ne_zero⟩
      · intro b₁ hb₁ b₂ hb₂ heq
        rw [Finset.mem_coe, Fintype.mem_piFinset] at hb₁ hb₂
        dsimp only at heq
        funext i
        have hgcd : ∀ b : ι₀ → ℕ, (∀ j, b j ∣ u j) → Nat.gcd (∏ j, b j) (u i) = b i := by
          intro b hbd
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          have hcop_r : Nat.Coprime (∏ j ∈ Finset.univ.erase i, b j) (u i) :=
            Nat.coprime_prod_left_iff.mpr fun j hj =>
              (hpair_u.2 j (Finset.mem_univ _) i (Finset.mem_univ _) (Finset.mem_erase.mp hj).1).coprime_dvd_left (hbd j)
          rw [mul_comm, hcop_r.gcd_mul_left_cancel, Nat.gcd_eq_left (hbd i)]
        rw [← hgcd b₁ (fun j => Nat.dvd_of_mem_divisors (hb₁ j)), heq,
            hgcd b₂ (fun j => Nat.dvd_of_mem_divisors (hb₂ j))]
      · intro B hB
        rw [Finset.mem_coe, Nat.mem_divisors] at hB
        refine ⟨fun i => Nat.gcd B (u i), Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right B (u i), Nat.pos_iff_ne_zero.mp (hu_pos i)⟩), ?_⟩
        have hpg : ∀ s : Finset ι₀, ∏ i ∈ s, Nat.gcd B (u i) = Nat.gcd B (∏ i ∈ s, u i) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
            have hcop_as : Nat.Coprime (u a) (∏ i ∈ s, u i) :=
              Nat.coprime_prod_right_iff.mpr fun i hi =>
                hpair_u.2 a (Finset.mem_univ _) i (Finset.mem_univ _) (fun h => ha (h ▸ hi))
            exact (hcop_as.gcd_mul B).symm
        dsimp only
        rw [hpg Finset.univ, Nat.gcd_eq_left hB.1]
      · intro b hb
        rw [Fintype.mem_piFinset] at hb
        have hprod_div : (∏ i, u i) / (∏ i, b i) = ∏ i, (u i / b i) := by
          have hmul : (∏ i, b i) * (∏ i, (u i / b i)) = ∏ i, u i := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun i _ => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (hb i))
          exact Nat.div_eq_of_eq_mul_right (Finset.prod_pos fun i _ => Nat.pos_of_mem_divisors (hb i)) hmul.symm
        rw [hprod_div]; ring
    rw [hexpand]
    -- Bound by reindexing (u, b) ↦ (a := u / b, b) into D0_set ×ˢ (S_sqf ^ ι₀)!
    set S_sqf := (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    set B_all := Fintype.piFinset (fun _ : ι₀ => S_sqf)
    have hstep : ∑ u ∈ D0_set K R i₀,
          ∑ b ∈ Fintype.piFinset (fun i : ι₀ => (u i).divisors),
            (Z u) ^ 2 / (((∏ i, (u i / b i)).totient : ℝ) * ((∏ i, b i).totient : ℝ) * (phi2 (∏ i, b i) : ℝ)) ≤
        ∑ ab ∈ D0_set K R i₀ ×ˢ B_all,
          ((Z ab.1) ^ 2 / ((∏ i, ab.1 i).totient : ℝ)) *
            ∏ i : ι₀, (1 : ℝ) / ((phi2 (ab.2 i) : ℝ) ^ 2) := by
      rw [← Finset.sum_sigma (s := D0_set K R i₀)
        (t := fun u => Fintype.piFinset (fun i : ι₀ => (u i).divisors))
        (f := fun ub => (Z ub.1) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ)))]
      have hterm_le : ∀ ub ∈ (D0_set K R i₀).sigma (fun u => Fintype.piFinset (fun i : ι₀ => (u i).divisors)),
          (Z ub.1) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ)) ≤
          ((Z (fun i => ub.1 i / ub.2 i)) ^ 2 / ((∏ i, (ub.1 i / ub.2 i)).totient : ℝ)) *
            ∏ i : ι₀, (1 : ℝ) / ((phi2 (ub.2 i) : ℝ) ^ 2) := by
        intro ub hub
        rw [Finset.mem_sigma, Fintype.mem_piFinset] at hub
        have hu := hub.1
        have hu_p := (Finset.mem_filter.mp hu).2
        have hu_pos : ∀ i : ι₀, 1 ≤ ub.1 i := fun i =>
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).1
        have hb_dvd : ∀ i, ub.2 i ∣ ub.1 i := fun i => Nat.dvd_of_mem_divisors (hub.2 i)
        have hb_pos : ∀ i, 1 ≤ ub.2 i := fun i => Nat.pos_of_mem_divisors (hub.2 i)
        have ha_pos : ∀ i, 1 ≤ ub.1 i / ub.2 i := fun i => Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hb_dvd i)) (hb_pos i)
        have ha_dvd : ∀ i, ub.1 i / ub.2 i ∣ ub.1 i := fun i => Nat.div_dvd_of_dvd (hb_dvd i)
        have ha_mem : (fun i => ub.1 i / ub.2 i) ∈ D0_set K R i₀ := by
          have hpd : (∏ i, (ub.1 i / ub.2 i)) ∣ (∏ i, ub.1 i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ha_dvd i
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
            Finset.mem_Icc.mpr ⟨ha_pos i, (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).2⟩,
            hu_p.1.squarefree_of_dvd hpd, hu_p.2.1.coprime_dvd_left hpd,
            (Nat.le_of_dvd (Finset.prod_pos fun i _ => hu_pos i) hpd).trans hu_p.2.2⟩
        have hsq_b : Squarefree (∏ i, ub.2 i) :=
          hu_p.1.squarefree_of_dvd (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hb_dvd i)
        have hodd_b : ∀ p ∈ (∏ i, ub.2 i).primeFactors, 3 ≤ p := fun p hp =>
          hodd ub.1 hu p (Nat.primeFactors_mono (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => hb_dvd i) hu_p.1.ne_zero hp)
        have hphi2_le_tot : (phi2 (∏ i, ub.2 i) : ℝ) ≤ ((∏ i, ub.2 i).totient : ℝ) := by
          rw [totient_eq_prod_primeFactors_of_squarefree hsq_b]; dsimp only [phi2]; push_cast
          exact Finset.prod_le_prod (fun _ _ => by positivity) fun p _ => by exact_mod_cast (show p - 2 ≤ p - 1 by omega)
        have hphi2_pos : (0 : ℝ) < phi2 (∏ i, ub.2 i) := by exact_mod_cast phi2_pos hodd_b
        have htot_a_pos : (0 : ℝ) < (∏ i, (ub.1 i / ub.2 i)).totient := by
          exact_mod_cast Nat.totient_pos.mpr (Finset.prod_pos fun i _ => ha_pos i)
        have hZ_le : (Z ub.1) ^ 2 ≤ (Z (fun i => ub.1 i / ub.2 i)) ^ 2 :=
          pow_le_pow_left₀ (hZ_nn _ hu) (hZ_anti _ ha_mem _ hu ha_dvd) 2
        have hphi2_prod : (phi2 (∏ i, ub.2 i) : ℝ) ^ 2 = ∏ i : ι₀, (phi2 (ub.2 i) : ℝ) ^ 2 := by
          rw [phi2_prod_of_squarefree Finset.univ ub.2 (fun i _ => hb_pos i) hsq_b, Nat.cast_prod, Finset.prod_pow]
        have hinv_prod : (1 : ℝ) / ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2) =
            ∏ i : ι₀, (1 : ℝ) / ((phi2 (ub.2 i) : ℝ) ^ 2) := by
          rw [hphi2_prod, one_div, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl fun i _ => (one_div _).symm
        rw [← hinv_prod]
        calc (Z ub.1) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ))
            ≤ (Z (fun i => ub.1 i / ub.2 i)) ^ 2 / (((∏ i, (ub.1 i / ub.2 i)).totient : ℝ) * ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2)) := by
              apply div_le_div₀ (sq_nonneg _) hZ_le (by positivity)
              have : ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2) ≤ ((∏ i, ub.2 i).totient : ℝ) * (phi2 (∏ i, ub.2 i) : ℝ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_right hphi2_le_tot hphi2_pos.le
              nlinarith
          _ = ((Z (fun i => ub.1 i / ub.2 i)) ^ 2 / ((∏ i, (ub.1 i / ub.2 i)).totient : ℝ)) *
                (1 / ((phi2 (∏ i, ub.2 i) : ℝ) ^ 2)) := by ring
      refine (Finset.sum_le_sum hterm_le).trans ?_
      have hinj : Set.InjOn (fun ub : (_ : ι₀ → ℕ) × (ι₀ → ℕ) => (fun i => ub.1 i / ub.2 i, ub.2))
          (((D0_set K R i₀).sigma (fun u => Fintype.piFinset (fun i : ι₀ => (u i).divisors)) : Finset _) : Set _) := by
        intro x hx y hy heq
        rw [Finset.mem_coe, Finset.mem_sigma, Fintype.mem_piFinset] at hx hy
        have h2 : x.2 = y.2 := congrArg Prod.snd heq
        have h1 : x.1 = y.1 := by
          funext i
          have hdiv := congrFun (congrArg Prod.fst heq) i
          dsimp only at hdiv
          rw [← Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (hx.2 i)), hdiv, h2,
              Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (hy.2 i))]
        exact Sigma.ext h1 (heq_of_eq h2)
      have hmaps : ∀ ub ∈ (D0_set K R i₀).sigma (fun u => Fintype.piFinset (fun i : ι₀ => (u i).divisors)),
          (fun i => ub.1 i / ub.2 i, ub.2) ∈ D0_set K R i₀ ×ˢ B_all := by
        intro ub hub
        rw [Finset.mem_sigma, Fintype.mem_piFinset] at hub
        have hu_p := (Finset.mem_filter.mp hub.1).2
        have hu_pos : ∀ i : ι₀, 1 ≤ ub.1 i := fun i =>
          (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hub.1).1) i)).1
        have hb_dvd : ∀ i, ub.2 i ∣ ub.1 i := fun i => Nat.dvd_of_mem_divisors (hub.2 i)
        have ha_dvd : ∀ i, ub.1 i / ub.2 i ∣ ub.1 i := fun i => Nat.div_dvd_of_dvd (hb_dvd i)
        have hpd : (∏ i, (ub.1 i / ub.2 i)) ∣ (∏ i, ub.1 i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ha_dvd i
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (hu_pos i) (hb_dvd i)) (Nat.pos_of_mem_divisors (hub.2 i)),
            (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hub.1).1) i)).2⟩,
          hu_p.1.squarefree_of_dvd hpd, hu_p.2.1.coprime_dvd_left hpd,
          (Nat.le_of_dvd (Finset.prod_pos fun i _ => hu_pos i) hpd).trans hu_p.2.2⟩,
          Fintype.mem_piFinset.mpr fun i => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (hub.2 i),
            (Nat.le_of_dvd (hu_pos i) (hb_dvd i)).trans (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hub.1).1) i)).2⟩,
            hu_p.1.squarefree_of_dvd ((hb_dvd i).trans (Finset.dvd_prod_of_mem ub.1 (Finset.mem_univ i))),
            hu_p.2.1.coprime_dvd_left ((hb_dvd i).trans (Finset.dvd_prod_of_mem ub.1 (Finset.mem_univ i)))⟩⟩
      rw [← Finset.sum_image (f := fun ab : (ι₀ → ℕ) × (ι₀ → ℕ) =>
        ((Z ab.1) ^ 2 / ((∏ i, ab.1 i).totient : ℝ)) * ∏ i : ι₀, (1 : ℝ) / ((phi2 (ab.2 i) : ℝ) ^ 2)) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ _ => mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.prod_nonneg fun _ _ => by positivity))
    have hprod_eval : ∑ ab ∈ D0_set K R i₀ ×ˢ B_all,
          ((Z ab.1) ^ 2 / ((∏ i, ab.1 i).totient : ℝ)) * ∏ i : ι₀, (1 : ℝ) / ((phi2 (ab.2 i) : ℝ) ^ 2) =
        (∑ n ∈ S_sqf, (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (r - 1) * S_phi := by
      rw [Finset.sum_product]
      dsimp only
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul,
        ← Finset.prod_univ_sum (t := fun _ : ι₀ => S_sqf) (f := fun _ n => (1 : ℝ) / ((phi2 n : ℝ) ^ 2)),
        Finset.prod_const, Finset.card_univ, hcard_ι₀, mul_comm]
    have hexp_le : (∑ n ∈ S_sqf, (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (r - 1) ≤
        Real.exp (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by
      calc (∑ n ∈ S_sqf, (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (r - 1)
          ≤ (Real.exp (4 / (D₀ : ℝ))) ^ (r - 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_phi2_sq_le hD hK_primes) _
        _ = Real.exp (((r - 1 : ℕ) : ℝ) * (4 / (D₀ : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) := by congr 1; ring
    have hS_nn : 0 ≤ S_phi := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    exact (hstep.trans_eq hprod_eval).trans (mul_le_mul_of_nonneg_right hexp_le hS_nn)

/- ## Section 5: Product Decoupling (`I_1`, `I_2`) and Combined `Q_1`, `Q_2` Evaluation -/

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (s t : Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

private lemma cheb_frac_le_Q1 {r : ℕ} {μ σ2 : ℝ} (hr16 : 16 ≤ r) (hμ : μ ≤ 1 / 3)
    (hσ2 : σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ)) :
    (r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2 ≤ 5 / √(r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hnum : (r : ℝ) * σ2 ≤ 2 * (r : ℝ) * √(r : ℝ) := by
    rw [← Real.sqrt_eq_rpow] at hσ2; nlinarith
  have hrmu : (2 / 3) * (r : ℝ) ≤ (r : ℝ) - (r : ℝ) * μ := by nlinarith
  have hden : ((2 / 3) * (r : ℝ)) ^ 2 ≤ ((r : ℝ) - (r : ℝ) * μ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrmu 2
  have hdiv : (r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2 ≤ (2 * (r : ℝ) * √(r : ℝ)) / ((2 / 3) * (r : ℝ)) ^ 2 :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsimp : (2 * (r : ℝ) * √(r : ℝ)) / ((2 / 3) * (r : ℝ)) ^ 2 = (9 / 2) / √(r : ℝ) := by
    have hsq : √(r : ℝ) * √(r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    have hsqrt_ne : √(r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    field_simp [hr_pos.ne', hsqrt_ne]; nlinarith [hsq]
  have h92 : (9 / 2 : ℝ) / √(r : ℝ) ≤ 5 / √(r : ℝ) :=
    div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  linarith

private lemma cheb_frac_le_Q2 {r : ℕ} {M μ σ2 : ℝ} (hr16 : 16 ≤ r) (hM : M ≤ (r : ℝ) / 4)
    (_hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / 3) (hσ0 : 0 ≤ σ2) (hσ2 : σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ)) :
    ((r - 1 : ℕ) : ℝ) * σ2 / ((r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ) ^ 2 ≤ 18 / √(r : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
  have hnum : ((r - 1 : ℕ) : ℝ) * σ2 ≤ 2 * (r : ℝ) * √(r : ℝ) := by
    rw [← Real.sqrt_eq_rpow] at hσ2; nlinarith
  have hrmu : (r : ℝ) / 3 ≤ (r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ := by nlinarith
  have hden : ((r : ℝ) / 3) ^ 2 ≤ ((r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrmu 2
  have hdiv := div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsimp : (2 * (r : ℝ) * √(r : ℝ)) / ((r : ℝ) / 3) ^ 2 = 18 / √(r : ℝ) := by
    have hsq : √(r : ℝ) * √(r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr_pos.le
    have hsqrt_ne : √(r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    field_simp [hr_pos.ne', hsqrt_ne]; nlinarith [hsq]
  linarith

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 := Real.exp_bound (x := t) (n := 2) (by rw [abs_of_nonneg ht0]; exact ht1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h1
  rw [abs_of_nonneg ht0, abs_le] at h1
  norm_num at h1
  have htsq : t ^ 2 ≤ t := by nlinarith
  linarith [h1.2]

private lemma shared_prime_sum_le {K D₀ N : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (f₁ f₂ : ℕ → ℝ) (hf₁_nn : ∀ n, 0 ≤ f₁ n) (hf₂_nn : ∀ n, 0 ≤ f₂ n)
    (hf₁_anti : ∀ a b, 1 ≤ a → a ≤ b → f₁ b ≤ f₁ a)
    (hf₂_anti : ∀ a b, 1 ≤ a → a ≤ b → f₂ b ≤ f₂ a) :
    let U := (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    ∑ ab ∈ (U ×ˢ U).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
      (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) ≤
    (2 / (D₀ : ℝ)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
  intro U
  set P := (Nat.primesLE N).filter (fun p => D₀ < p)
  have hcover : (U ×ˢ U).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2) ⊆
      P.biUnion (fun p => (U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))) := by
    intro ab hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨haU, hbU⟩, hnc⟩ := hab
    have hne1 : Nat.gcd ab.1 ab.2 ≠ 1 := hnc
    obtain ⟨p, hpp, hpgcd⟩ := Nat.exists_prime_and_dvd hne1
    have hpa : p ∣ ab.1 := hpgcd.trans (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ ab.2 := hpgcd.trans (Nat.gcd_dvd_right _ _)
    have ha_p := Finset.mem_filter.mp haU
    have hb_p := Finset.mem_filter.mp hbU
    have ha_I := Finset.mem_Icc.mp ha_p.1
    have hb_I := Finset.mem_Icc.mp hb_p.1
    have hp_gt : D₀ < p := by
      by_contra hle
      have := Nat.dvd_gcd hpa (hK_primes p hpp (by omega))
      rw [ha_p.2.2.gcd_eq_one] at this; exact hpp.not_dvd_one this
    have hp_le : p ≤ N := (Nat.le_of_dvd ha_I.1 hpa).trans ha_I.2
    have hp_mem : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp_le, hpp⟩, hp_gt⟩
    have hua : ab.1 / p ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd ha_I.1 hpa) hpp.pos, (Nat.div_le_self _ _).trans ha_I.2⟩,
      ha_p.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpa),
      ha_p.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hpa)⟩
    have hub : ab.2 / p ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd hb_I.1 hpb) hpp.pos, (Nat.div_le_self _ _).trans hb_I.2⟩,
      hb_p.2.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpb),
      hb_p.2.2.coprime_dvd_left (Nat.div_dvd_of_dvd hpb)⟩
    rw [Finset.mem_biUnion]
    refine ⟨p, hp_mem, Finset.mem_image.mpr ⟨(ab.1 / p, ab.2 / p), Finset.mem_product.mpr ⟨hua, hub⟩, ?_⟩⟩
    ext
    · exact Nat.mul_div_cancel' hpa
    · exact Nat.mul_div_cancel' hpb
  have h1 : ∑ ab ∈ (U ×ˢ U).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
        (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) ≤
      ∑ p ∈ P, ∑ ab ∈ ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2),
        (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) := by
    have hcover2 : (U ×ˢ U).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2) ⊆
        P.biUnion (fun p => ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2)) := by
      intro ab hab
      have hmem := hcover hab
      rw [Finset.mem_biUnion] at hmem ⊢
      obtain ⟨p, hp, himg⟩ := hmem
      have habU := (Finset.mem_filter.mp hab).1
      rw [Finset.mem_product] at habU
      exact ⟨p, hp, Finset.mem_filter.mpr ⟨himg, (Finset.mem_filter.mp habU.1).2.1, (Finset.mem_filter.mp habU.2).2.1⟩⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hcover2 fun _ _ _ =>
      mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _))).trans
      (sum_biUnion_le_of_nonneg P _ _ fun _ =>
        mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _)))
  have h2 : ∀ p ∈ P,
      ∑ ab ∈ ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2),
        (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) ≤
      (1 / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
    intro p hp
    have hpp := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hsub_img : ((U ×ˢ U).image (fun uv => (p * uv.1, p * uv.2))).filter (fun ab => Squarefree ab.1 ∧ Squarefree ab.2) ⊆
        ((U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2)).image (fun uv => (p * uv.1, p * uv.2)) := by
      intro ab hab
      rw [Finset.mem_filter, Finset.mem_image] at hab
      obtain ⟨⟨uv, huv, rfl⟩, hsq1, hsq2⟩ := hab
      rw [Finset.mem_image]
      refine ⟨uv, Finset.mem_filter.mpr ⟨huv, ?_, ?_⟩, rfl⟩
      · intro hdv; exact hpp.not_isUnit (hsq1 p (Nat.mul_dvd_mul_left p hdv))
      · intro hdv; exact hpp.not_isUnit (hsq2 p (Nat.mul_dvd_mul_left p hdv))
    calc _ ≤ ∑ ab ∈ ((U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2)).image (fun uv => (p * uv.1, p * uv.2)),
              (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun _ _ _ =>
              mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _))
      _ ≤ ∑ uv ∈ (U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2),
            (f₁ (p * uv.1) / ((p * uv.1).totient : ℝ)) * (f₂ (p * uv.2) / ((p * uv.2).totient : ℝ)) :=
            Finset.sum_image_le_of_nonneg (f := fun ab : ℕ × ℕ => (f₁ ab.1 / (ab.1.totient : ℝ)) * (f₂ ab.2 / (ab.2.totient : ℝ)))
              fun _ _ => mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)) (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _))
      _ ≤ ∑ uv ∈ (U ×ˢ U).filter (fun uv => ¬ p ∣ uv.1 ∧ ¬ p ∣ uv.2),
            (1 / (((p : ℝ) - 1) ^ 2)) * ((f₁ uv.1 / (uv.1.totient : ℝ)) * (f₂ uv.2 / (uv.2.totient : ℝ))) := by
            apply Finset.sum_le_sum; intro uv huv
            rw [Finset.mem_filter, Finset.mem_product] at huv
            have hu1 : 1 ≤ uv.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huv.1.1).1).1
            have hu2 : 1 ≤ uv.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp huv.1.2).1).1
            have hcop1 : Nat.Coprime p uv.1 := (hpp.coprime_iff_not_dvd).mpr huv.2.1
            have hcop2 : Nat.Coprime p uv.2 := (hpp.coprime_iff_not_dvd).mpr huv.2.2
            rw [Nat.totient_mul hcop1, Nat.totient_mul hcop2, Nat.totient_prime hpp]
            push_cast
            rw [Nat.cast_sub hpp.one_lt.le, Nat.cast_one]
            have hle1 : f₁ (p * uv.1) ≤ f₁ uv.1 := hf₁_anti uv.1 (p * uv.1) hu1 (Nat.le_mul_of_pos_left _ hpp.pos)
            have hle2 : f₂ (p * uv.2) ≤ f₂ uv.2 := hf₂_anti uv.2 (p * uv.2) hu2 (Nat.le_mul_of_pos_left _ hpp.pos)
            have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
              linarith
            have htot1_pos : (0 : ℝ) < uv.1.totient := by exact_mod_cast Nat.totient_pos.mpr hu1
            have htot2_pos : (0 : ℝ) < uv.2.totient := by exact_mod_cast Nat.totient_pos.mpr hu2
            have hm1 : f₁ (p * uv.1) / (((p : ℝ) - 1) * (uv.1.totient : ℝ)) ≤
                f₁ uv.1 / (((p : ℝ) - 1) * (uv.1.totient : ℝ)) :=
              div_le_div_of_nonneg_right hle1 (by positivity)
            have hm2 : f₂ (p * uv.2) / (((p : ℝ) - 1) * (uv.2.totient : ℝ)) ≤
                f₂ uv.2 / (((p : ℝ) - 1) * (uv.2.totient : ℝ)) :=
              div_le_div_of_nonneg_right hle2 (by positivity)
            calc _ ≤ (f₁ uv.1 / (((p : ℝ) - 1) * (uv.1.totient : ℝ))) *
                    (f₂ uv.2 / (((p : ℝ) - 1) * (uv.2.totient : ℝ))) :=
                  mul_le_mul hm1 hm2 (div_nonneg (hf₂_nn _) (by positivity)) (div_nonneg (hf₁_nn _) (by positivity))
              _ = (1 / (((p : ℝ) - 1) ^ 2)) * ((f₁ uv.1 / (uv.1.totient : ℝ)) * (f₂ uv.2 / (uv.2.totient : ℝ))) := by
                  field_simp [hp1_pos.ne', htot1_pos.ne', htot2_pos.ne']
      _ ≤ ∑ uv ∈ U ×ˢ U, (1 / (((p : ℝ) - 1) ^ 2)) * ((f₁ uv.1 / (uv.1.totient : ℝ)) * (f₂ uv.2 / (uv.2.totient : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (by positivity) (mul_nonneg (div_nonneg (hf₁_nn _) (Nat.cast_nonneg _))
                (div_nonneg (hf₂_nn _) (Nat.cast_nonneg _)))
      _ = (1 / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_product]
            dsimp only; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]; ring
  calc _ ≤ ∑ p ∈ P, (1 / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) :=
        h1.trans (Finset.sum_le_sum h2)
    _ = (∑ p ∈ P, (1 : ℝ) / (((p : ℝ) - 1) ^ 2)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ (2 / (D₀ : ℝ)) * (∑ a ∈ U, f₁ a / (a.totient : ℝ)) * (∑ b ∈ U, f₂ b / (b.totient : ℝ)) := by
        have hS1 : 0 ≤ ∑ a ∈ U, f₁ a / (a.totient : ℝ) := Finset.sum_nonneg fun _ _ => div_nonneg (hf₁_nn _) (Nat.cast_nonneg _)
        have hS2 : 0 ≤ ∑ b ∈ U, f₂ b / (b.totient : ℝ) := Finset.sum_nonneg fun _ _ => div_nonneg (hf₂_nn _) (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (sum_inv_pred_sq_primes_le D₀ N hD) hS1) hS2

private lemma cop_fail_sum_le {K D₀ N m : ℕ} (hD : 4 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (w_fn : ℕ → ℝ) (hw_nn : ∀ n, 0 ≤ w_fn n)
    (hw_anti : ∀ a b, 1 ≤ a → a ≤ b → w_fn b ≤ w_fn a) :
    let U := (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    ∑ u ∈ (Fintype.piFinset (fun _ : Fin m => U)).filter (fun u => ¬ Squarefree (∏ i : Fin m, u i)),
      ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) ≤
    ((m : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m := by
  intro U
  set Ω := Fintype.piFinset (fun _ : Fin m => U)
  set pairs := (Finset.univ : Finset (Fin m × Fin m)).filter (fun ij => ij.1 ≠ ij.2)
  have hcover : Ω.filter (fun u => ¬ Squarefree (∏ i : Fin m, u i)) ⊆
      pairs.biUnion (fun ij => Ω.filter (fun u => ¬ Nat.Coprime (u ij.1) (u ij.2))) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    have hu_pos : ∀ i : Fin m, 1 ≤ u i := fun i =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).1).1
    have hu_sq : ∀ i : Fin m, Squarefree (u i) := fun i =>
      (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).2.1
    rw [squarefree_prod_iff Finset.univ u (fun i _ => hu_pos i)] at hu
    have hnot_pair : ¬ ∀ i j : Fin m, i ≠ j → Nat.Coprime (u i) (u j) := fun hall =>
      hu.2 ⟨fun i _ => hu_sq i, fun i _ j _ hij => hall i j hij⟩
    push Not at hnot_pair
    obtain ⟨i, j, hij, hnc⟩ := hnot_pair
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨hu.1, hnc⟩⟩
  have h1 : ∑ u ∈ Ω.filter (fun u => ¬ Squarefree (∏ i : Fin m, u i)),
        ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) ≤
      ∑ ij ∈ pairs, ∑ u ∈ Ω.filter (fun u => ¬ Nat.Coprime (u ij.1) (u ij.2)),
        ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => div_nonneg (hw_nn _) (Nat.cast_nonneg _)).trans
      (sum_biUnion_le_of_nonneg pairs _ _ fun _ =>
        Finset.prod_nonneg fun _ _ => div_nonneg (hw_nn _) (Nat.cast_nonneg _))
  have hpair_le : ∀ ij ∈ pairs,
      ∑ u ∈ Ω.filter (fun u => ¬ Nat.Coprime (u ij.1) (u ij.2)),
        ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) ≤
      (2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m := by
    intro ij hij
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    let rest : Finset (Fin m) := (Finset.univ.erase ij.1).erase ij.2
    have hcard_rest : rest.card = m - 2 := by
      have h2 : ij.2 ∈ Finset.univ.erase ij.1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hm2 : 2 ≤ m := by
      have hlt1 := ij.1.2; have hlt2 := ij.2.2
      by_contra hlt; have hm1 : m ≤ 1 := by omega
      exact hne (Fin.ext (by omega))
    set Bad2 := (U ×ˢ U).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2)
    set RestDom := Fintype.piFinset (fun _ : ↥rest => U)
    have hbij : ∑ u ∈ Ω.filter (fun u => ¬ Nat.Coprime (u ij.1) (u ij.2)),
          ∏ i : Fin m, (w_fn (u i) / ((u i).totient : ℝ)) =
        ∑ x ∈ Bad2 ×ˢ RestDom,
          ((w_fn x.1.1 / (x.1.1.totient : ℝ)) * (w_fn x.1.2 / (x.1.2.totient : ℝ))) *
            ∏ k : ↥rest, (w_fn (x.2 k) / ((x.2 k).totient : ℝ)) := by
      refine Finset.sum_nbij (fun u => ((u ij.1, u ij.2), fun k : ↥rest => u k.1)) ?_ ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        have huU := Fintype.mem_piFinset.mp hu.1
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huU ij.1, huU ij.2⟩, hu.2⟩,
          Fintype.mem_piFinset.mpr fun k => huU k.1⟩
      · intro u₁ _ u₂ _ heq
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        funext i
        by_cases hi1 : i = ij.1
        · subst hi1; exact congrArg Prod.fst hfst
        · by_cases hi2 : i = ij.2
          · subst hi2; exact congrArg Prod.snd hfst
          · exact congrFun hsnd ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩⟩
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset] at hx
        let u : Fin m → ℕ := fun i =>
          if hi1 : i = ij.1 then x.1.1 else if hi2 : i = ij.2 then x.1.2
          else x.2 ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩⟩
        refine ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩), ?_⟩
        · dsimp only [u]; split_ifs; exact hx.1.1.1; exact hx.1.1.2; exact hx.2 _
        · dsimp only [u]; simp only [↓reduceDIte, hne.symm]; exact hx.1.2
        · refine Prod.ext (Prod.ext ?_ ?_) (funext fun k => ?_)
          · dsimp only [u]; simp
          · dsimp only [u]; simp [hne.symm]
          · dsimp only [u]
            have hk2 : k.1 ≠ ij.2 := (Finset.mem_erase.mp k.2).1
            have hk1 : k.1 ≠ ij.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
            simp [hk1, hk2]
      · intro u _
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ij.1),
          ← Finset.mul_prod_erase (Finset.univ.erase ij.1) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
          ← mul_assoc]
        congr 1
        rw [Finset.univ_eq_attach, Finset.prod_attach rest (fun k => w_fn (u k) / ((u k).totient : ℝ))]
    rw [hbij, Finset.sum_product]
    dsimp only
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
    have hrest_val : ∑ r' ∈ RestDom, ∏ k : ↥rest, (w_fn (r' k) / ((r' k).totient : ℝ)) =
        (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ (m - 2) := by
      rw [← Finset.prod_univ_sum (t := fun _ : ↥rest => U) (f := fun _ n => w_fn n / (n.totient : ℝ)),
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_rest]
    rw [hrest_val]
    have hbad2 := shared_prime_sum_le (K := K) (D₀ := D₀) (N := N) hD hK_primes w_fn w_fn hw_nn hw_nn hw_anti hw_anti
    dsimp only at hbad2
    have hpow_m : (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m =
        (∑ n ∈ U, w_fn n / (n.totient : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) *
          (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ (m - 2) := by
      have hm_eq : m = (m - 2) + 2 := by omega
      conv_lhs => rw [hm_eq]
      rw [pow_add, sq]; ring
    rw [hpow_m]
    have hnn_rest : 0 ≤ (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ (m - 2) :=
      pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (hw_nn _) (Nat.cast_nonneg _)) _
    have := mul_le_mul_of_nonneg_right hbad2 hnn_rest
    linarith
  have hcard_pairs : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hle : pairs.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
    have h2 : (Finset.univ : Finset (Fin m × Fin m)).card = m ^ 2 := by simp [Fintype.card_prod, sq]
    exact_mod_cast hle.trans_eq h2
  calc _ ≤ ∑ _ij ∈ pairs, (2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m :=
        h1.trans (Finset.sum_le_sum hpair_le)
    _ = (pairs.card : ℝ) * ((2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ 2 * ((2 / (D₀ : ℝ)) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m) :=
        mul_le_mul_of_nonneg_right hcard_pairs
          (mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (hw_nn _) (Nat.cast_nonneg _)) _))
    _ = ((m : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * (∑ n ∈ U, w_fn n / (n.totient : ℝ)) ^ m := by ring

private lemma r_rpow_quarter_le {r : ℕ} (hr16 : 16 ≤ r) :
    (r : ℝ) ^ (1 / 4 : ℝ) ≤ (r : ℝ) / 4 := by
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hr_pos : (0 : ℝ) < r := by linarith
  have hpow4 : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
  have h4le : ((r : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ ((r : ℝ) / 4) ^ (4 : ℕ) := by
    rw [hpow4]
    have h1 : (16 : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hr_r 3
    have h2 : (r : ℝ) ^ 4 / 256 = (r : ℝ) * ((r : ℝ) ^ 3 / 256) := by ring
    have h3 : ((r : ℝ) / 4) ^ (4 : ℕ) = (r : ℝ) ^ 4 / 256 := by ring
    rw [h3, h2]; nlinarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by linarith) h4le

private lemma selberg_Q1_eval {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (hDr : 4 * r ^ 2 ≤ D₀)
    (hR1 : 1 ≤ R) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {α_s : ℝ} (hα : 0 < α_s) (hR_eq : R = ⌊Real.exp ((r : ℝ) * α_s)⌋₊)
    {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (Finset.Icc 1 ⌊Real.exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    let S2 := ∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (Real.log (n : ℝ) / α_s) * (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (Real.log (n : ℝ) / α_s) ^ 2 * (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := D_set r K R
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i : Fin r, g (Real.log (d i : ℝ) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D,
        if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0) - S2 ^ r| ≤ (20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * S2 ^ r := by
  intro M U S2 μ σ2 hS2 hμ hσ2 D y lam
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hr_pos : (0 : ℝ) < r := by linarith
  have hD0_rpos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hDr_r : 4 * (r : ℝ) ^ 2 ≤ D₀ := by exact_mod_cast hDr
  have hM_le_r4 : M ≤ (r : ℝ) / 4 := r_rpow_quarter_le hr16
  have hNmax_le_R : ⌊Real.exp (M * α_s)⌋₊ ≤ R := by
    rw [hR_eq]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hα.le))
  have hD_pos : ∀ d ∈ D, ∀ i : Fin r, 1 ≤ d i := fun d hd i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1) i)).1
  have hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (Finset.mem_filter.mp hd).2.1
  have hD_cop : ∀ d ∈ D, Nat.Coprime (∏ i, d i) K := fun d hd => (Finset.mem_filter.mp hd).2.2.1
  have hD_le : ∀ d ∈ D, ∏ i, d i ≤ R := fun d hd => (Finset.mem_filter.mp hd).2.2.2
  have hD_down : ∀ v ∈ D, ∀ d : Fin r → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ D := by
    intro v hv d hd
    have hpd : (∏ i, d i) ∣ (∏ i, v i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => (hd i).2
    have hv_p : 0 < ∏ i, v i := Finset.prod_pos fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos v hv i)
    have hd_p : 0 < ∏ i, d i := Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1, (Nat.le_of_dvd hd_p
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hv_p hpd).trans (hD_le v hv))⟩,
      (hD_sqf v hv).squarefree_of_dvd hpd, (hD_cop v hv).coprime_dvd_left hpd,
      (Nat.le_of_dvd hv_p hpd).trans (hD_le v hv)⟩
  have hy_nn : ∀ d ∈ D, 0 ≤ y d := fun d _ => Finset.prod_nonneg fun i _ => (hg01 _).1
  have hy_anti : ∀ u ∈ D, ∀ w ∈ D, (∀ i, u i ∣ w i) → y w ≤ y u := by
    intro u hu w hw huw
    apply Finset.prod_le_prod (fun i _ => (hg01 _).1)
    intro i _
    have hu1 : 1 ≤ u i := hD_pos u hu i
    have hw_ge : u i ≤ w i := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos w hw i)) (huw i)
    exact hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast hu1)) hα.le)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (hD_pos w hw i))) hα.le)
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu1) (by exact_mod_cast hw_ge)) hα.le)
  have hg2_nat_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (g (Real.log (b : ℝ) / α_s)) ^ 2 ≤ (g (Real.log (a : ℝ) / α_s)) ^ 2 := fun a b ha hab =>
    pow_le_pow_left₀ (hg01 _).1 (hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) hα.le)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (ha.trans hab))) hα.le)
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) hα.le)) 2
  have hg_supp_nat : ∀ n : ℕ, 1 ≤ n → g (Real.log (n : ℝ) / α_s) ≠ 0 → n ≤ ⌊Real.exp (M * α_s)⌋₊ := by
    intro n hn hne
    have hlt : Real.log (n : ℝ) / α_s < M := by
      by_contra hge; push Not at hge; exact hne (hg_supp _ (Or.inr hge))
    exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hn)).mp ((div_lt_iff₀ hα).mp hlt).le)
  set I1 : ℝ := ∑ u ∈ D, (y u) ^ 2 / ((∏ i, u i).totient : ℝ)
  have hdiag1 : |(∑ d ∈ D, ∑ e ∈ D,
        if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0) - I1| ≤ (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * I1 := by
    have hinv_raw := mobius_inversion_tuple D hD_pos hD_sqf hD_cop hD_down
      (fun n => (n : ℝ)) (fun n => (n.totient : ℝ))
      (fun n hsq _ => by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
      (fun n hsq _ => by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)) y
    dsimp only at hinv_raw
    have hinv : ∀ v ∈ D, (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * ((∏ i, v i).totient : ℝ) *
        ∑ d ∈ D.filter (fun d => ∀ i, v i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ) = y v :=
      fun v hv => by convert hinv_raw v hv
    have hbd := selberg_diag_bound hR1 D hD_pos hD_sqf hD_cop hD_le hD_down
      (fun n => (n : ℝ)) (fun n => (n.totient : ℝ)) (by simp) (by simp)
      (fun n hsq _ => by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero)
      (fun n hsq _ => by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero))
      (fun a b _ _ => by push_cast; rfl)
      (fun a b hsq _ => by rw [Nat.totient_mul (Nat.squarefree_mul_iff.mp hsq).1]; push_cast; rfl)
      (fun n _ _ => by exact_mod_cast (Nat.sum_totient n).symm)
      lam y 1 zero_le_one hy_nn hy_anti
      (fun v hv => by
        have hv' : (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * ((∏ i, v i).totient : ℝ) *
            ∑ d ∈ D.filter (fun d => ∀ i, v i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ) = y v := hinv v hv
        convert (by rw [hv', one_mul, abs_of_nonneg (hy_nn v hv)] :
          |(ArithmeticFunction.moebius (∏ i, v i) : ℝ) * ((∏ i, v i).totient : ℝ) *
            ∑ d ∈ D.filter (fun d => ∀ i, v i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ)| ≤ 1 * y v))
    dsimp only at hbd
    have hdiag_eq : ∑ u ∈ D, ((ArithmeticFunction.moebius (∏ i, u i) : ℝ) * ((∏ i, u i).totient : ℝ) *
        ∑ d ∈ D.filter (fun d => ∀ i, u i ∣ d i), lam d / ((∏ i, d i : ℕ) : ℝ)) ^ 2 / ((∏ i, u i).totient : ℝ) = I1 :=
      Finset.sum_congr rfl fun u hu => by rw [hinv u hu]
    have hbd' : |(∑ d ∈ D, ∑ e ∈ D,
          if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
            lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
          else 0) - I1| ≤
        1 ^ 2 * ((∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
          (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (Fintype.card (Fin r) * (Fintype.card (Fin r) - 1)) - 1) * I1 := by
      rw [← hdiag_eq]; convert hbd
    clear hbd; rename' hbd' => hbd
    have hcard_fin : Fintype.card (Fin r) * (Fintype.card (Fin r) - 1) ≤ r ^ 2 := by
      rw [Fintype.card_fin]; nlinarith [Nat.sub_le r 1]
    have hS_sqf_le := sum_inv_totient_sq_le (K := K) (D₀ := D₀) (R := R) (by omega) hK_primes
    have hS_sqf_ge1 : (1 : ℝ) ≤ ∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
        (1 : ℝ) / ((n.totient : ℝ) ^ 2) := by
      have h1m : 1 ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left K⟩
      exact (show (1 : ℝ) = (1 : ℝ) / (((1 : ℕ).totient : ℝ) ^ 2) by norm_num).trans_le
        (Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / ((n.totient : ℝ) ^ 2))
          (fun _ _ => by positivity) h1m)
    have hpow_le : (∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
          (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (Fintype.card (Fin r) * (Fintype.card (Fin r) - 1)) - 1 ≤
        4 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by
      have h1 : (∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
            (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (Fintype.card (Fin r) * (Fintype.card (Fin r) - 1)) - 1 ≤
          (Real.exp (2 / (D₀ : ℝ))) ^ (r ^ 2) - 1 := by
        have hp1 := pow_le_pow_right₀ hS_sqf_ge1 hcard_fin
        have hp2 := pow_le_pow_left₀ (by linarith) hS_sqf_le (r ^ 2)
        linarith
      have h2 : (Real.exp (2 / (D₀ : ℝ))) ^ (r ^ 2) = Real.exp (2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have ht1 : 2 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; linarith
      have h3 := exp_sub_one_le_two_mul (t := 2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) (by positivity) ht1
      have h4 : 2 * (2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) = 4 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by ring
      linarith
    have hI1_nn : 0 ≤ I1 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hbd2 : 1 ^ 2 * ((∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
        (1 : ℝ) / ((n.totient : ℝ) ^ 2)) ^ (Fintype.card (Fin r) * (Fintype.card (Fin r) - 1)) - 1) * I1 ≤
        (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * I1 := by
      rw [one_pow, one_mul]; exact mul_le_mul_of_nonneg_right hpow_le hI1_nn
    exact hbd.trans hbd2
  set Ω := Fintype.piFinset (fun _ : Fin r => U)
  have hI1_eq_sub : I1 = ∑ u ∈ Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R),
      ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) := by
    have hsub : Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R) ⊆ D := by
      intro u hu
      rw [Finset.mem_filter] at hu
      have huU := Fintype.mem_piFinset.mp hu.1
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (huU i)).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (huU i)).1).2.trans hNmax_le_R⟩,
        hu.2.1, Nat.coprime_prod_left_iff.mpr fun i _ => (Finset.mem_filter.mp (huU i)).2.2, hu.2.2⟩
    have hzero : ∀ u ∈ D, u ∉ Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R) →
        (y u) ^ 2 / ((∏ i, u i).totient : ℝ) = 0 := by
      intro u hu hnot
      have hnotΩ : u ∉ Ω := fun hΩ => hnot (Finset.mem_filter.mpr ⟨hΩ, hD_sqf u hu, hD_le u hu⟩)
      rw [Fintype.mem_piFinset] at hnotΩ; push Not at hnotΩ
      obtain ⟨i, hi⟩ := hnotΩ
      have hgi0 : g (Real.log (u i : ℝ) / α_s) = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD_pos u hu i, hg_supp_nat (u i) (hD_pos u hu i) hne⟩,
          (hD_sqf u hu).squarefree_of_dvd (Finset.dvd_prod_of_mem u (Finset.mem_univ i)),
          (hD_cop u hu).coprime_dvd_left (Finset.dvd_prod_of_mem u (Finset.mem_univ i))⟩)
      have hy0 : y u = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hgi0
      rw [hy0]; simp
    dsimp only [I1]
    rw [← Finset.sum_subset hsub hzero]
    apply Finset.sum_congr rfl; intro u hu
    have huD := hsub hu
    dsimp only [y]
    rw [totient_prod_of_squarefree Finset.univ u (fun i _ => hD_pos u huD i) (hD_sqf u huD),
      ← Finset.prod_pow, Nat.cast_prod, Finset.prod_div_distrib]
  have hΩ_sum : ∑ u ∈ Ω, ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) = S2 ^ r := by
    rw [← Finset.prod_univ_sum (t := fun _ : Fin r => U)
      (f := fun _ n => (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hI1_le : I1 ≤ S2 ^ r := by
    rw [hI1_eq_sub, ← hΩ_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hI1_gap : S2 ^ r - I1 ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r := by
    rw [hI1_eq_sub, ← hΩ_sum]
    have hdiff : ∑ u ∈ Ω, ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) -
        ∑ u ∈ Ω.filter (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R),
          ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) =
        ∑ u ∈ Ω.filter (fun u => ¬ (Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R)),
          ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) := by
      have := Finset.sum_filter_add_sum_filter_not Ω (fun u => Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R)
        (fun u => ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)))
      linarith
    rw [hdiff]
    have hsub_u : Ω.filter (fun u => ¬ (Squarefree (∏ i, u i) ∧ ∏ i, u i ≤ R)) ⊆
        Ω.filter (fun u => ¬ Squarefree (∏ i, u i)) ∪
          Ω.filter (fun u => (r : ℝ) < ∑ i : Fin r, Real.log (u i : ℝ) / α_s) := by
      intro u hu
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hsq : Squarefree (∏ i, u i)
      · right; refine ⟨hu.1, ?_⟩
        have hgtR : R < ∏ i, u i := by by_contra hle; exact hu.2 ⟨hsq, by omega⟩
        rw [hR_eq] at hgtR
        have hexp_lt : Real.exp ((r : ℝ) * α_s) < ((∏ i, u i : ℕ) : ℝ) :=
          (Nat.floor_lt (Real.exp_nonneg _)).mp hgtR
        have hpos_i : ∀ i : Fin r, (u i : ℝ) ≠ 0 := fun i => by
          have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).1).1
          exact_mod_cast (by omega : u i ≠ 0)
        have hu_prod_pos : 0 < ∏ i, u i := Finset.prod_pos fun i _ =>
          Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hu.1) i)).1).1
        have hlog_gt : (r : ℝ) * α_s < ∑ i : Fin r, Real.log (u i : ℝ) := by
          rw [← Real.log_prod (fun i _ => hpos_i i), ← Nat.cast_prod]
          exact (Real.lt_log_iff_exp_lt (by exact_mod_cast hu_prod_pos)).mpr hexp_lt
        rw [← Finset.sum_div, lt_div_iff₀ hα]; exact hlog_gt
      · left; exact ⟨hu.1, hsq⟩
    have hμ_eq : (∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (Real.log (n : ℝ) / α_s)) / S2 = μ := by
      dsimp only [μ]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
    have hσ_eq : (∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (Real.log (n : ℝ) / α_s) ^ 2) / S2 = σ2 := by
      dsimp only [σ2]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
    have hμ_lt : (r : ℝ) * ((∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (Real.log (n : ℝ) / α_s)) / S2) < (r : ℝ) := by
      rw [hμ_eq]; nlinarith
    have hcheb := discrete_chebyshev U
      (fun n => (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ))
      (fun n => Real.log (n : ℝ) / α_s)
      (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (fun n hn => div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le)
      r (r : ℝ) hS2 hμ_lt
    dsimp only at hcheb
    rw [hμ_eq, hσ_eq] at hcheb
    have hcheb_le : ((r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2) * S2 ^ r ≤ (5 / √(r : ℝ)) * S2 ^ r :=
      mul_le_mul_of_nonneg_right (cheb_frac_le_Q1 hr16 hμ hσ2) (pow_nonneg hS2.le r)
    have hcop1 := cop_fail_sum_le (K := K) (D₀ := D₀) (N := ⌊Real.exp (M * α_s)⌋₊) (m := r)
      (by omega) hK_primes (fun n => (g (Real.log (n : ℝ) / α_s)) ^ 2) (fun _ => sq_nonneg _) hg2_nat_anti
    dsimp only at hcop1
    have hun1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_u
      (f := fun u => ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)))
      fun _ _ _ => Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hun2 := sum_union_le_of_nonneg
      (Ω.filter (fun u => ¬ Squarefree (∏ i, u i)))
      (Ω.filter (fun u => (r : ℝ) < ∑ i : Fin r, Real.log (u i : ℝ) / α_s))
      (fun u => ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)))
      fun _ => Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have hunion := hun1.trans hun2
    change ∑ u ∈ Ω.filter (fun u => ¬ Squarefree (∏ i, u i)),
        ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) ≤
      ((r : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * S2 ^ r at hcop1
    change ∑ u ∈ Ω.filter (fun u => (r : ℝ) < ∑ i : Fin r, Real.log (u i : ℝ) / α_s),
        ∏ i : Fin r, ((g (Real.log (u i : ℝ) / α_s)) ^ 2 / ((u i).totient : ℝ)) ≤
      ((r : ℝ) * σ2 / ((r : ℝ) - (r : ℝ) * μ) ^ 2) * S2 ^ r at hcheb
    have hsum_r : ((r : ℝ) ^ 2 * (2 / (D₀ : ℝ))) * S2 ^ r + (5 / √(r : ℝ)) * S2 ^ r =
        (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r := by ring
    rw [hΩ_sum]
    exact (hunion.trans (add_le_add hcop1 (hcheb.trans hcheb_le))).trans_eq hsum_r
  have hI1_abs : |I1 - S2 ^ r| ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r :=
    abs_le.mpr ⟨by linarith, by linarith [show (0 : ℝ) ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r by positivity]⟩
  have htri := abs_add_le
    ((∑ d ∈ D, ∑ e ∈ D, if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
        lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ) else 0) - I1) (I1 - S2 ^ r)
  rw [sub_add_sub_cancel] at htri
  have h4I1 : (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * I1 ≤ (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S2 ^ r :=
    mul_le_mul_of_nonneg_left hI1_le (by positivity)
  have h5le : (5 : ℝ) / √(r : ℝ) ≤ 20 / √(r : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have h6le : 6 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 20 * (r : ℝ) ^ 2 / (D₀ : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hD0_rpos.le
  have hS2_pow_nn : 0 ≤ S2 ^ r := pow_nonneg hS2.le r
  have hsum6 : (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S2 ^ r + (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r =
      (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r := by ring
  have hfinal : (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 5 / √(r : ℝ)) * S2 ^ r ≤
      (20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * S2 ^ r :=
    mul_le_mul_of_nonneg_right (by linarith) hS2_pow_nn
  linarith [htri, hdiag1, hI1_abs, h4I1, hsum6, hfinal]

private lemma selberg_Q2_diag_approx {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (hDr : 4 * r ^ 2 ≤ D₀)
    (hR1 : 1 ≤ R) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) (i₀ : Fin r)
    (y : (Fin r → ℕ) → ℝ)
    (hy_nn : ∀ d ∈ D_set r K R, 0 ≤ y d)
    (hy_anti : ∀ u ∈ D_set r K R, ∀ w ∈ D_set r K R, (∀ i, u i ∣ w i) → y w ≤ y u) :
    let D := D_set r K R
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    let Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D),
        y (embedTuple i₀ v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    |(∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) - S_Z2| ≤ (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
  intro D lam Z S_Z2
  let ι₀ := {i : Fin r // i ≠ i₀}
  set D0 := D0_set K R i₀
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hD0_rpos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hDr_r : 4 * (r : ℝ) ^ 2 ≤ D₀ := by exact_mod_cast hDr
  have hcard_ι₀ : Fintype.card ι₀ = r - 1 := by
    have h1 : Fintype.card {i : Fin r // i ≠ i₀} = (Finset.univ.erase i₀).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hD_pos : ∀ d ∈ D, ∀ i : Fin r, 1 ≤ d i := fun d hd i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1) i)).1
  have hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (Finset.mem_filter.mp hd).2.1
  have hD_cop : ∀ d ∈ D, Nat.Coprime (∏ i, d i) K := fun d hd => (Finset.mem_filter.mp hd).2.2.1
  have hD_le : ∀ d ∈ D, ∏ i, d i ≤ R := fun d hd => (Finset.mem_filter.mp hd).2.2.2
  have hD_down : ∀ v ∈ D, ∀ d : Fin r → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ D := by
    intro v hv d hd
    have hpd : (∏ i, d i) ∣ (∏ i, v i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => (hd i).2
    have hv_p : 0 < ∏ i, v i := Finset.prod_pos fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hD_pos v hv i)
    have hd_p : 0 < ∏ i, d i := Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1, (Nat.le_of_dvd hd_p
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hv_p hpd).trans (hD_le v hv))⟩,
      (hD_sqf v hv).squarefree_of_dvd hpd, (hD_cop v hv).coprime_dvd_left hpd,
      (Nat.le_of_dvd hv_p hpd).trans (hD_le v hv)⟩
  have hD0_pos : ∀ v ∈ D0, ∀ i : ι₀, 1 ≤ v i := fun v hv i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)).1
  have hD0_sqf : ∀ v ∈ D0, Squarefree (∏ i, v i) := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hD0_cop : ∀ v ∈ D0, Nat.Coprime (∏ i, v i) K := fun v hv => (Finset.mem_filter.mp hv).2.2.1
  have hD0_le : ∀ v ∈ D0, ∏ i, v i ≤ R := fun v hv => (Finset.mem_filter.mp hv).2.2.2
  have hD0_down : ∀ v ∈ D0, ∀ d : ι₀ → ℕ, (∀ i, 1 ≤ d i ∧ d i ∣ v i) → d ∈ D0 := by
    intro v hv d hd
    have hpd : (∏ i, d i) ∣ (∏ i, v i) := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => (hd i).2
    have hv_p : 0 < ∏ i, v i := Finset.prod_pos fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hD0_pos v hv i)
    have hd_p : 0 < ∏ i, d i := Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd j).1
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
      Finset.mem_Icc.mpr ⟨(hd i).1, (Nat.le_of_dvd hd_p
        (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans ((Nat.le_of_dvd hv_p hpd).trans (hD0_le v hv))⟩,
      (hD0_sqf v hv).squarefree_of_dvd hpd, (hD0_cop v hv).coprime_dvd_left hpd,
      (Nat.le_of_dvd hv_p hpd).trans (hD0_le v hv)⟩
  let lam0 : (ι₀ → ℕ) → ℝ := fun d => lam (embedTuple i₀ d 1)
  have hQ2_rew : (∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) =
      ∑ d ∈ D0, ∑ e ∈ D0,
        if (∀ i j : ι₀, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0 := by
    have hbij_D0 : ∀ F : (Fin r → ℕ) → ℝ,
        ∑ d ∈ D.filter (fun d => d i₀ = 1), F d = ∑ d ∈ D0, F (embedTuple i₀ d 1) := by
      intro F; symm
      refine Finset.sum_nbij (fun d => embedTuple i₀ d 1) ?_ ?_ ?_ ?_
      · intro d hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_, ?_, ?_⟩, ?_⟩
        · dsimp only [embedTuple]; split_ifs with h
          · exact Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩
          · exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd).1) ⟨i, h⟩
        · rw [prod_embedTuple, one_mul]; exact hD0_sqf d hd
        · rw [prod_embedTuple, one_mul]; exact hD0_cop d hd
        · rw [prod_embedTuple, one_mul]; exact hD0_le d hd
        · simp [embedTuple]
      · intro d₁ _ d₂ _ heq; funext i; have := congrFun heq i.1; simpa [embedTuple, i.2] using this
      · intro d hd
        rw [Finset.mem_coe, Finset.mem_filter] at hd
        let v : ι₀ → ℕ := fun i => d i.1
        have hv_eq : embedTuple i₀ v 1 = d := by
          funext i; dsimp only [embedTuple, v]; split_ifs with h; exact h ▸ hd.2.symm; rfl
        refine ⟨v, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hd.1).1) i.1, ?_, ?_, ?_⟩), hv_eq⟩
        · have h1 := hD_sqf d hd.1; rw [← hv_eq, prod_embedTuple, one_mul] at h1; exact h1
        · have h1 := hD_cop d hd.1; rw [← hv_eq, prod_embedTuple, one_mul] at h1; exact h1
        · have h1 := hD_le d hd.1; rw [← hv_eq, prod_embedTuple, one_mul] at h1; exact h1
      · intro _ _; rfl
    rw [hbij_D0]; apply Finset.sum_congr rfl; intro d _
    rw [hbij_D0]; apply Finset.sum_congr rfl; intro e _
    have hiff_cop : (∀ i j : Fin r, i ≠ j → Nat.Coprime (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 j)) ↔
        (∀ i j : ι₀, i ≠ j → Nat.Coprime (d i) (e j)) := by
      constructor
      · intro h i j hij; simpa [embedTuple, i.2, j.2] using h i.1 j.1 (fun heq => hij (Subtype.ext heq))
      · intro h i j hij
        dsimp only [embedTuple]
        by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp only [hi, hj, ↓reduceDIte]
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_left _
        · exact Nat.coprime_one_right _
        · exact h ⟨i, hi⟩ ⟨j, hj⟩ (fun heq => hij (congrArg Subtype.val heq))
    have hlcm_eq : (∏ i : Fin r, Nat.lcm (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 i)) =
        ∏ i : ι₀, Nat.lcm (d i) (e i) := by
      have hrew : (fun i : Fin r => Nat.lcm (embedTuple i₀ d 1 i) (embedTuple i₀ e 1 i)) =
          embedTuple i₀ (fun i : ι₀ => Nat.lcm (d i) (e i)) 1 := by
        funext i; dsimp only [embedTuple]; split_ifs <;> simp
      rw [hrew, prod_embedTuple, one_mul]
    simp only [hiff_cop, hlcm_eq, lam0]
  rw [hQ2_rew]
  let z : (ι₀ → ℕ) → ℝ := fun v =>
    (ArithmeticFunction.moebius (∏ i, v i) : ℝ) * (phi2 (∏ i, v i) : ℝ) *
      ∑ d ∈ D0.filter (fun d => ∀ i, v i ∣ d i), lam0 d / ((∏ i, d i).totient : ℝ)
  have hZ_nn : ∀ v ∈ D0, 0 ≤ Z v := fun v _ =>
    Finset.sum_nonneg fun w0 hw0 => div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _)
  have hZ_anti : ∀ u ∈ D0, ∀ v ∈ D0, (∀ i, u i ∣ v i) → Z v ≤ Z u := by
    intro u hu v hv huv
    dsimp only [Z]
    have hsub : (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D) ⊆
        (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D) := by
      intro w0 hw0
      rw [Finset.mem_filter] at hw0 ⊢
      refine ⟨hw0.1, hD_down _ hw0.2 _ fun i => ?_⟩
      dsimp only [embedTuple]; split_ifs with h
      · exact ⟨(Finset.mem_Icc.mp hw0.1).1, dvd_refl _⟩
      · exact ⟨hD0_pos u hu ⟨i, h⟩, huv ⟨i, h⟩⟩
    refine (Finset.sum_le_sum fun w0 hw0 => div_le_div_of_nonneg_right
      (hy_anti _ (Finset.mem_filter.mp (hsub hw0)).2 _ (Finset.mem_filter.mp hw0).2 fun i => by
        dsimp only [embedTuple]; split_ifs with h; exact dvd_refl _; exact huv ⟨i, h⟩) (Nat.cast_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w0 hw0 _ =>
        div_nonneg (hy_nn _ (Finset.mem_filter.mp hw0).2) (Nat.cast_nonneg _))
  have hz_err : ∀ v ∈ D0, |z v - Z v| ≤ (6 * (r : ℝ) / (D₀ : ℝ)) * Z v := by
    intro v hv
    have hzv := z_wt_approx_Z_wt (by omega) hR1 hK_primes i₀ y hy_nn hy_anti v hv
    dsimp only at hzv
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    have ht1 : 2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    have hexp := exp_sub_one_le_two_mul (t := 2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) (by positivity) ht1
    have hbound : 2 / (D₀ : ℝ) + (Real.exp (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) - 1) ≤ 6 * (r : ℝ) / (D₀ : ℝ) := by
      have h1 : 2 / (D₀ : ℝ) ≤ 2 * (r : ℝ) / (D₀ : ℝ) := div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
      have h2 : 2 * (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) ≤ 4 * (r : ℝ) / (D₀ : ℝ) := by
        rw [show 2 * (2 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) = 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
      have hsum6 : 2 * (r : ℝ) / (D₀ : ℝ) + 4 * (r : ℝ) / (D₀ : ℝ) = 6 * (r : ℝ) / (D₀ : ℝ) := by ring
      linarith
    exact hzv.trans (mul_le_mul_of_nonneg_right hbound (hZ_nn v hv))
  have hz_le2 : ∀ v ∈ D0, |z v| ≤ 2 * Z v := by
    intro v hv
    have h6r : 6 * (r : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    have h1 := (abs_sub_abs_le_abs_sub (z v) (Z v)).trans (hz_err v hv)
    rw [abs_of_nonneg (hZ_nn v hv)] at h1
    nlinarith [hZ_nn v hv]
  set S_z2 := ∑ u ∈ D0, (z u) ^ 2 / (phi2 (∏ i, u i) : ℝ)
  set S_Z2_phi2 := ∑ u ∈ D0, (Z u) ^ 2 / (phi2 (∏ i, u i) : ℝ)
  have hodd_K : ∀ n, Squarefree n → Nat.Coprime n K → ∀ p ∈ n.primeFactors, 3 ≤ p := by
    intro n _ hcop p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_contra hlt
    have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hK_primes p hpp (by omega))
    rw [hcop.gcd_eq_one] at this; exact hpp.not_dvd_one this
  have hdiag2 : |(∑ d ∈ D0, ∑ e ∈ D0,
        if (∀ i j : ι₀, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) - S_z2| ≤ (32 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2_phi2 := by
    have hbd := selberg_diag_bound hR1 D0 hD0_pos hD0_sqf hD0_cop hD0_le hD0_down
      (fun n => (n.totient : ℝ)) (fun n => (phi2 n : ℝ)) (by simp) (by simp [phi2_one])
      (fun n hsq _ => by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero))
      (fun n hsq hcop => by exact_mod_cast phi2_pos (hodd_K n hsq hcop))
      (fun a b hsq _ => by rw [Nat.totient_mul (Nat.squarefree_mul_iff.mp hsq).1]; push_cast; rfl)
      (fun a b hsq _ => by
        rw [phi2_mul_of_coprime (Nat.squarefree_mul_iff.mp hsq).2.1.ne_zero
          (Nat.squarefree_mul_iff.mp hsq).2.2.ne_zero (Nat.squarefree_mul_iff.mp hsq).1]; push_cast; rfl)
      (fun n hsq hcop => by exact_mod_cast (sum_divisors_phi2 hsq (hodd_K n hsq hcop)).symm)
      lam0 Z 2 (by norm_num) hZ_nn hZ_anti hz_le2
    dsimp only at hbd
    have hcard_le : Fintype.card ι₀ * (Fintype.card ι₀ - 1) ≤ r ^ 2 := by
      rw [hcard_ι₀]; nlinarith [Nat.sub_le r 1, Nat.sub_le (r - 1) 1]
    have hS_phi2_le := sum_inv_phi2_sq_le (K := K) (D₀ := D₀) (R := R) hD hK_primes
    have hS_phi2_ge1 : (1 : ℝ) ≤ ∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
        (1 : ℝ) / ((phi2 n : ℝ) ^ 2) := by
      have h1m : 1 ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left K⟩
      exact (show (1 : ℝ) = (1 : ℝ) / ((phi2 1 : ℝ) ^ 2) by rw [phi2_one]; norm_num).trans_le
        (Finset.single_le_sum (f := fun n : ℕ => (1 : ℝ) / ((phi2 n : ℝ) ^ 2))
          (fun _ _ => by positivity) h1m)
    have hpow_le : (∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
          (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (Fintype.card ι₀ * (Fintype.card ι₀ - 1)) - 1 ≤
        8 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by
      have h1 : (∑ n ∈ (Finset.Icc 1 R).filter (fun n => Squarefree n ∧ Nat.Coprime n K),
            (1 : ℝ) / ((phi2 n : ℝ) ^ 2)) ^ (Fintype.card ι₀ * (Fintype.card ι₀ - 1)) - 1 ≤
          (Real.exp (4 / (D₀ : ℝ))) ^ (r ^ 2) - 1 := by
        have hp1 := pow_le_pow_right₀ hS_phi2_ge1 hcard_le
        have hp2 := pow_le_pow_left₀ (by linarith) hS_phi2_le (r ^ 2)
        linarith
      have h2 : (Real.exp (4 / (D₀ : ℝ))) ^ (r ^ 2) = Real.exp (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have ht1 : 4 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; exact hDr_r
      have h3 := exp_sub_one_le_two_mul (t := 4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) (by positivity) ht1
      have h4 : 2 * (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) = 8 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by ring
      linarith
    have hSZ2_nn : 0 ≤ S_Z2_phi2 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    have h4 : (2 : ℝ) ^ 2 * (8 * (r : ℝ) ^ 2 / (D₀ : ℝ)) = 32 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by ring
    exact hbd.trans (by rw [← h4]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hSZ2_nn)
  have hz_to_Z : |S_z2 - S_Z2_phi2| ≤ (18 * (r : ℝ) / (D₀ : ℝ)) * S_Z2_phi2 := by
    dsimp only [S_z2, S_Z2_phi2]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu => ?_)
    have hden_abs : |(phi2 (∏ i, u i) : ℝ)| = (phi2 (∏ i, u i) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [← sub_div, abs_div, hden_abs,
      show (z u) ^ 2 - (Z u) ^ 2 = (z u - Z u) * (z u + Z u) by ring, abs_mul]
    have hsum_le : |z u + Z u| ≤ 3 * Z u := by
      calc |z u + Z u| ≤ |z u| + |Z u| := abs_add_le _ _
        _ ≤ 2 * Z u + Z u := by rw [abs_of_nonneg (hZ_nn u hu)]; linarith [hz_le2 u hu]
        _ = 3 * Z u := by ring
    have hmul : |z u - Z u| * |z u + Z u| ≤ (18 * (r : ℝ) / (D₀ : ℝ)) * (Z u) ^ 2 := by
      have h1 := mul_le_mul (hz_err u hu) hsum_le (abs_nonneg _) (mul_nonneg (by positivity) (hZ_nn u hu))
      linarith [show (6 * (r : ℝ) / (D₀ : ℝ)) * Z u * (3 * Z u) = (18 * (r : ℝ) / (D₀ : ℝ)) * (Z u) ^ 2 by ring]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hmul (Nat.cast_nonneg _)
  have hphi2_bds := inv_phi2_sum_approx hD hR1 hK_primes i₀ Z hZ_nn hZ_anti
  dsimp only at hphi2_bds
  have hphi2_exp : Real.exp (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) ≤ 1 + 8 * (r : ℝ) / (D₀ : ℝ) := by
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
    have ht1 : 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    have h1 := exp_sub_one_le_two_mul (t := 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) (by positivity) ht1
    have h2 : 2 * (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) ≤ 8 * (r : ℝ) / (D₀ : ℝ) := by
      rw [show 2 * (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) = 8 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by linarith) hD0_rpos.le
    linarith
  have hSZ2_nn : 0 ≤ S_Z2 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hSZ2_phi2_le : S_Z2_phi2 ≤ 2 * S_Z2 := by
    have h8r : 8 * (r : ℝ) / (D₀ : ℝ) ≤ 1 := by rw [div_le_one hD0_rpos]; nlinarith
    exact hphi2_bds.2.trans (mul_le_mul_of_nonneg_right (by linarith) hSZ2_nn)
  have h1_bd : |(∑ d ∈ D0, ∑ e ∈ D0, if (∀ i j : ι₀, i ≠ j → Nat.Coprime (d i) (e j)) then
        lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S_z2| ≤
      (64 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
    have hmul := mul_le_mul_of_nonneg_left hSZ2_phi2_le (show (0 : ℝ) ≤ 32 * (r : ℝ) ^ 2 / (D₀ : ℝ) by positivity)
    have h64 : (32 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * (2 * S_Z2) = (64 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by ring
    exact hdiag2.trans (hmul.trans_eq h64)
  have h2_bd : |S_z2 - S_Z2_phi2| ≤ (36 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
    have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    have h36 : (18 * (r : ℝ) / (D₀ : ℝ)) * (2 * S_Z2) ≤ (36 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
      rw [show (18 * (r : ℝ) / (D₀ : ℝ)) * (2 * S_Z2) = (36 * (r : ℝ) / (D₀ : ℝ)) * S_Z2 by ring]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hD0_rpos.le) hSZ2_nn
    exact (hz_to_Z.trans (mul_le_mul_of_nonneg_left hSZ2_phi2_le (by positivity))).trans h36
  have h3_bd : |S_Z2_phi2 - S_Z2| ≤ (8 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hphi2_bds.1)]
    have hle : S_Z2_phi2 - S_Z2 ≤ (8 * (r : ℝ) / (D₀ : ℝ)) * S_Z2 := by
      have := hphi2_bds.2.trans (mul_le_mul_of_nonneg_right hphi2_exp hSZ2_nn); linarith
    have hr_le : (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith
    exact hle.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hD0_rpos.le) hSZ2_nn)
  have htri1 := abs_add_le
    ((∑ d ∈ D0, ∑ e ∈ D0, if (∀ i j : ι₀, i ≠ j → Nat.Coprime (d i) (e j)) then
        lam0 d * lam0 e / ((∏ i : ι₀, Nat.lcm (d i) (e i)).totient : ℝ) else 0) - S_z2) (S_z2 - S_Z2)
  rw [sub_add_sub_cancel] at htri1
  have htri2 := abs_add_le (S_z2 - S_Z2_phi2) (S_Z2_phi2 - S_Z2)
  rw [sub_add_sub_cancel] at htri2
  have hsum108 : (64 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 + (36 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 +
      (8 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 = (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 := by ring
  linarith [htri1, htri2, h1_bd, h2_bd, h3_bd, hsum108]

private lemma selberg_Q2_decouple {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (_hDr : 4 * r ^ 2 ≤ D₀)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {α_s : ℝ} (hα : 0 < α_s) (hR_eq : R = ⌊Real.exp ((r : ℝ) * α_s)⌋₊)
    {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0)
    (i₀ : Fin r) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (Finset.Icc 1 ⌊Real.exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    let S2 := ∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (Real.log (n : ℝ) / α_s) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (Real.log (n : ℝ) / α_s) * (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (Real.log (n : ℝ) / α_s) ^ 2 * (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := D_set r K R
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i : Fin r, g (Real.log (d i : ℝ) / α_s)
    let Z : ({i : Fin r // i ≠ i₀} → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D),
        y (embedTuple i₀ v w0) / (w0.totient : ℝ)
    let S_Z2 := ∑ u ∈ D0_set K R i₀, (Z u) ^ 2 / ((∏ i, u i).totient : ℝ)
    S_Z2 ≤ S2 ^ (r - 1) * S1 ^ 2 ∧
    S2 ^ (r - 1) * S1 ^ 2 - S_Z2 ≤ (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro M U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y Z S_Z2
  let ι₀ := {i : Fin r // i ≠ i₀}
  set D0 := D0_set K R i₀
  have hr_r : (16 : ℝ) ≤ r := by exact_mod_cast hr16
  have hr_pos : (0 : ℝ) < r := by linarith
  have hD_pos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have hM_le_r4 : M ≤ (r : ℝ) / 4 := r_rpow_quarter_le hr16
  have hNmax_le_R : ⌊Real.exp (M * α_s)⌋₊ ≤ R := by
    rw [hR_eq]
    exact Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hα.le))
  have hcard_ι₀ : Fintype.card ι₀ = r - 1 := by
    have h1 : Fintype.card {i : Fin r // i ≠ i₀} = (Finset.univ.erase i₀).card := by
      rw [← Fintype.card_coe]; apply Fintype.card_congr
      exact {
        toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hD_sqf : ∀ d ∈ D, Squarefree (∏ i, d i) := fun d hd => (Finset.mem_filter.mp hd).2.1
  have hD_cop : ∀ d ∈ D, Nat.Coprime (∏ i, d i) K := fun d hd => (Finset.mem_filter.mp hd).2.2.1
  have hD_le : ∀ d ∈ D, ∏ i, d i ≤ R := fun d hd => (Finset.mem_filter.mp hd).2.2.2
  have hD0_pos : ∀ v ∈ D0, ∀ i : ι₀, 1 ≤ v i := fun v hv i =>
    (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1) i)).1
  have hD0_sqf : ∀ v ∈ D0, Squarefree (∏ i, v i) := fun v hv => (Finset.mem_filter.mp hv).2.1
  have hD0_cop : ∀ v ∈ D0, Nat.Coprime (∏ i, v i) K := fun v hv => (Finset.mem_filter.mp hv).2.2.1
  have hD0_le : ∀ v ∈ D0, ∏ i, v i ≤ R := fun v hv => (Finset.mem_filter.mp hv).2.2.2
  have hg_nat_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b → g (Real.log (b : ℝ) / α_s) ≤ g (Real.log (a : ℝ) / α_s) :=
    fun a b ha hab => hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast ha)) hα.le)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast (ha.trans hab))) hα.le)
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)) hα.le)
  have hg2_nat_anti : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      (g (Real.log (b : ℝ) / α_s)) ^ 2 ≤ (g (Real.log (a : ℝ) / α_s)) ^ 2 :=
    fun a b ha hab => pow_le_pow_left₀ (hg01 _).1 (hg_nat_anti a b ha hab) 2
  have hg_supp_nat : ∀ n : ℕ, 1 ≤ n → g (Real.log (n : ℝ) / α_s) ≠ 0 → n ≤ ⌊Real.exp (M * α_s)⌋₊ := by
    intro n hn hne
    have hlt : Real.log (n : ℝ) / α_s < M := by
      by_contra hge; push Not at hge; exact hne (hg_supp _ (Or.inr hge))
    exact Nat.le_floor ((Real.log_le_iff_le_exp (by exact_mod_cast hn)).mp ((div_lt_iff₀ hα).mp hlt).le)
  set Ω0 := Fintype.piFinset (fun _ : ι₀ => U)
  have hSZ2_eq : S_Z2 = ∑ v ∈ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R),
      (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
        (∑ w0 ∈ U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R),
          g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ)) ^ 2 := by
    have hsub : Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R) ⊆ D0 := by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hvU := Fintype.mem_piFinset.mp hv.1
      exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (hvU i)).1).1,
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (hvU i)).1).2.trans hNmax_le_R⟩,
        hv.2.1, Nat.coprime_prod_left_iff.mpr fun i _ => (Finset.mem_filter.mp (hvU i)).2.2, hv.2.2⟩
    have hzero : ∀ v ∈ D0, v ∉ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R) →
        (Z v) ^ 2 / ((∏ i, v i).totient : ℝ) = 0 := by
      intro v hv hnot
      have hnotΩ : v ∉ Ω0 := fun hΩ => hnot (Finset.mem_filter.mpr ⟨hΩ, hD0_sqf v hv, hD0_le v hv⟩)
      rw [Fintype.mem_piFinset] at hnotΩ; push Not at hnotΩ
      obtain ⟨i, hi⟩ := hnotΩ
      have hgi0 : g (Real.log (v i : ℝ) / α_s) = 0 := by
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hD0_pos v hv i, hg_supp_nat (v i) (hD0_pos v hv i) hne⟩,
          (hD0_sqf v hv).squarefree_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ i)),
          (hD0_cop v hv).coprime_dvd_left (Finset.dvd_prod_of_mem v (Finset.mem_univ i))⟩)
      have hZv0 : Z v = 0 := Finset.sum_eq_zero fun w0 _ => by
        have hy0 : y (embedTuple i₀ v w0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i.1) (by simpa [embedTuple, i.2] using hgi0)
        rw [hy0, zero_div]
      rw [hZv0]; simp
    dsimp only [S_Z2]
    rw [← Finset.sum_subset hsub hzero]
    apply Finset.sum_congr rfl; intro v hv
    have hv0 := hsub hv
    have hZ_fac : Z v = (∏ i : ι₀, g (Real.log (v i : ℝ) / α_s)) *
        ∑ w0 ∈ U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R),
          g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) := by
      have hsub_w : U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R) ⊆
          (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D) := by
        intro w0 hw0
        rw [Finset.mem_filter] at hw0 ⊢
        have hwU := Finset.mem_filter.mp hw0.1
        have hwI := Finset.mem_Icc.mp hwU.1
        refine ⟨Finset.mem_Icc.mpr ⟨hwI.1, hwI.2.trans hNmax_le_R⟩,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_, ?_, ?_⟩⟩
        · dsimp only [embedTuple]; split_ifs with h
          · exact Finset.mem_Icc.mpr ⟨hwI.1, hwI.2.trans hNmax_le_R⟩
          · exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv0).1) ⟨i, h⟩
        · rw [prod_embedTuple]; exact Nat.squarefree_mul_iff.mpr ⟨hw0.2.1, hwU.2.1, hD0_sqf v hv0⟩
        · rw [prod_embedTuple]; exact hwU.2.2.mul_left (hD0_cop v hv0)
        · rw [prod_embedTuple]; exact hw0.2.2
      have hzero_w : ∀ w0 ∈ (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ v w0 ∈ D),
          w0 ∉ U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R) →
          y (embedTuple i₀ v w0) / (w0.totient : ℝ) = 0 := by
        intro w0 hw0 hnot
        have hwD := (Finset.mem_filter.mp hw0).2
        have hwI := Finset.mem_Icc.mp (Finset.mem_filter.mp hw0).1
        have hsqD := hD_sqf _ hwD; rw [prod_embedTuple, Nat.squarefree_mul_iff] at hsqD
        have hcopD := hD_cop _ hwD; rw [prod_embedTuple, Nat.coprime_mul_iff_left] at hcopD
        have hleD := hD_le _ hwD; rw [prod_embedTuple] at hleD
        have hnotU : w0 ∉ U := fun hU => hnot (Finset.mem_filter.mpr ⟨hU, hsqD.1, hleD⟩)
        have hgw0 : g (Real.log (w0 : ℝ) / α_s) = 0 := by
          by_contra hne
          exact hnotU (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hwI.1, hg_supp_nat w0 hwI.1 hne⟩, hsqD.2.1, hcopD.1⟩)
        have hy0 : y (embedTuple i₀ v w0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (by simpa [embedTuple] using hgw0)
        rw [hy0, zero_div]
      dsimp only [Z]
      rw [← Finset.sum_subset hsub_w hzero_w, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro w0 _
      dsimp only [y]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hprod_ι₀ : ∏ i ∈ Finset.univ.erase i₀, g (Real.log ((embedTuple i₀ v w0 i : ℕ) : ℝ) / α_s) =
          ∏ i : ι₀, g (Real.log (v i : ℝ) / α_s) := by
        symm
        refine Finset.prod_nbij (fun i : ι₀ => i.1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro i hi; rw [Finset.mem_coe, Finset.mem_erase] at hi
          exact ⟨⟨i, hi.1⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        · intro i _; simp [embedTuple, i.2]
      rw [hprod_ι₀]; simp only [embedTuple, ↓reduceDIte]; ring
    rw [hZ_fac, mul_pow, totient_prod_of_squarefree Finset.univ v (fun i _ => hD0_pos v hv0 i) (hD0_sqf v hv0),
      ← Finset.prod_pow, Nat.cast_prod, mul_div_right_comm, Finset.prod_div_distrib]
  have hΩ0_val : ∑ v ∈ Ω0, ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)) = S2 ^ (r - 1) := by
    rw [← Finset.prod_univ_sum (t := fun _ : ι₀ => U)
      (f := fun _ n => (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)),
      Finset.prod_const, Finset.card_univ, hcard_ι₀]
  constructor
  · rw [hSZ2_eq]
    have hinner_le : ∀ v ∈ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R),
        (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
          (∑ w0 ∈ U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R),
            g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ)) ^ 2 ≤
        (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 := by
      intro v _
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (hg01 _).1 (Nat.cast_nonneg _))
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => div_nonneg (hg01 _).1 (Nat.cast_nonneg _)) 2
    calc _ ≤ ∑ v ∈ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R),
            (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 :=
          Finset.sum_le_sum hinner_le
      _ ≤ ∑ v ∈ Ω0, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = S2 ^ (r - 1) * S1 ^ 2 := by rw [← Finset.sum_mul, hΩ0_val]
  · set GoodV := Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) - M)
    have hGoodV_sub : GoodV ⊆ Ω0.filter (fun v => Squarefree (∏ i, v i) ∧ ∏ i, v i ≤ R) := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, hv.2.1, ?_⟩
      rw [hR_eq]
      apply Nat.le_floor
      have hpos_i : ∀ i : ι₀, (v i : ℝ) ≠ 0 := fun i => by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
        exact_mod_cast (by omega : v i ≠ 0)
      have hv_prod_pos : 0 < ∏ i : ι₀, v i := Finset.prod_pos fun i _ =>
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
      rw [← Real.log_le_iff_le_exp (by exact_mod_cast hv_prod_pos),
        Nat.cast_prod, Real.log_prod (fun i _ => hpos_i i)]
      have hM_nn : 0 ≤ M := Real.rpow_nonneg hr_pos.le _
      have h1 : ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) := by linarith [hv.2.2]
      rw [← Finset.sum_div, div_le_iff₀ hα] at h1
      exact h1
    have hGoodV_w : ∀ v ∈ GoodV, ∀ w0 ∈ U, w0 * ∏ i, v i ≤ R := by
      intro v hv w0 hw0
      rw [Finset.mem_filter] at hv
      rw [hR_eq]
      apply Nat.le_floor
      have hwI := Finset.mem_Icc.mp (Finset.mem_filter.mp hw0).1
      have hw_log : Real.log (w0 : ℝ) / α_s ≤ M := by
        rw [div_le_iff₀ hα, Real.log_le_iff_le_exp (by exact_mod_cast hwI.1)]
        exact (show (w0 : ℝ) ≤ (⌊Real.exp (M * α_s)⌋₊ : ℝ) by exact_mod_cast hwI.2).trans (Nat.floor_le (Real.exp_nonneg _))
      have hpos_i : ∀ i : ι₀, (v i : ℝ) ≠ 0 := fun i => by
        have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
        exact_mod_cast (by omega : v i ≠ 0)
      have hv_pos : 0 < ∏ i : ι₀, v i := Finset.prod_pos fun i _ =>
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hv.1) i)).1).1
      have hw0_pos : 0 < w0 := Nat.lt_of_lt_of_le Nat.zero_lt_one hwI.1
      rw [← Real.log_le_iff_le_exp (by exact_mod_cast Nat.mul_pos hw0_pos hv_pos),
        Nat.cast_mul, Real.log_mul (by exact_mod_cast hw0_pos.ne') (by exact_mod_cast hv_pos.ne'),
        Nat.cast_prod, Real.log_prod (fun i _ => hpos_i i)]
      have hsum : Real.log (w0 : ℝ) / α_s + ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) := by linarith [hv.2.2]
      rw [← Finset.sum_div, ← add_div, div_le_iff₀ hα] at hsum
      exact hsum
    let badW : (ι₀ → ℕ) → ℝ := fun v =>
      ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (∏ i, v i)), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ)
    have hSZ2_ge : ∑ v ∈ GoodV, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
          (S1 ^ 2 - 2 * S1 * badW v) ≤ S_Z2 := by
      rw [hSZ2_eq]
      refine (Finset.sum_le_sum fun v hv => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hGoodV_sub fun _ _ _ =>
          mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      have hflt_eq : U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i) ∧ w0 * ∏ i, v i ≤ R) =
          U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i)) := by
        ext w0; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hGoodV_w v hv w0 h.1⟩⟩
      rw [hflt_eq]
      have hadd := Finset.sum_filter_add_sum_filter_not U (fun w0 => Nat.Coprime w0 (∏ i, v i))
        (fun w0 => g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ))
      have heq_sub : ∑ w0 ∈ U.filter (fun w0 => Nat.Coprime w0 (∏ i, v i)),
          g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) = S1 - badW v := by linarith
      rw [heq_sub]; nlinarith [sq_nonneg (badW v)]
    have hbadW_sum : ∑ v ∈ Ω0, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
        (((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) * S2 ^ (r - 1) * S1 := by
      have h1 : ∀ v ∈ Ω0, badW v ≤
          ∑ i : ι₀, ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (v i)),
            g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) := by
        intro v _
        have hsub : U.filter (fun w0 => ¬ Nat.Coprime w0 (∏ i, v i)) ⊆
            Finset.univ.biUnion (fun i : ι₀ => U.filter (fun w0 => ¬ Nat.Coprime w0 (v i))) := by
          intro w0 hw0
          rw [Finset.mem_filter, Nat.coprime_prod_right_iff] at hw0
          push Not at hw0
          obtain ⟨hwU, i, _, hnc⟩ := hw0
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hwU, hnc⟩⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg (hg01 _).1 (Nat.cast_nonneg _)).trans
          (sum_biUnion_le_of_nonneg Finset.univ _ _ fun _ => div_nonneg (hg01 _).1 (Nat.cast_nonneg _))
      have hstep1 : ∑ v ∈ Ω0, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
          ∑ i : ι₀, ∑ v ∈ Ω0, (∏ j : ι₀, ((g (Real.log (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
            ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (v i)), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) := by
        calc _ ≤ ∑ v ∈ Ω0, (∏ j : ι₀, ((g (Real.log (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
                ∑ i : ι₀, ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (v i)), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) :=
              Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h1 v hv)
                (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          _ = _ := by simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hper_i : ∀ i : ι₀,
          ∑ v ∈ Ω0, (∏ j : ι₀, ((g (Real.log (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
            ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (v i)), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) ≤
          (2 / (D₀ : ℝ)) * S2 ^ (r - 1) * S1 := by
        intro i
        set Rest := Fintype.piFinset (fun _ : ↥(Finset.univ.erase i) => U)
        have hfact : ∑ v ∈ Ω0, (∏ j : ι₀, ((g (Real.log (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
              ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (v i)), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) =
            (∑ ab ∈ (U ×ˢ U).filter (fun ab => ¬ Nat.Coprime ab.1 ab.2),
              ((g (Real.log (ab.1 : ℝ) / α_s)) / (ab.1.totient : ℝ)) *
                ((g (Real.log (ab.2 : ℝ) / α_s)) ^ 2 / (ab.2.totient : ℝ))) *
            (∑ r' ∈ Rest, ∏ j : ↥(Finset.univ.erase i), ((g (Real.log (r' j : ℝ) / α_s)) ^ 2 / ((r' j).totient : ℝ))) := by
          have hbi : ∑ v ∈ Ω0, (∏ j : ι₀, ((g (Real.log (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))) *
                ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 (v i)), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ) =
              ∑ x ∈ U ×ˢ Rest,
                (((g (Real.log (x.1 : ℝ) / α_s)) ^ 2 / (x.1.totient : ℝ)) *
                  ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 x.1), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ)) *
                (∏ j : ↥(Finset.univ.erase i), ((g (Real.log (x.2 j : ℝ) / α_s)) ^ 2 / ((x.2 j).totient : ℝ))) := by
            refine Finset.sum_nbij (fun v => (v i, fun j : ↥(Finset.univ.erase i) => v j.1)) ?_ ?_ ?_ ?_
            · intro v hv; have hvU := Fintype.mem_piFinset.mp hv
              exact Finset.mem_product.mpr ⟨hvU i, Fintype.mem_piFinset.mpr fun j => hvU j.1⟩
            · intro v₁ _ v₂ _ heq; funext j
              by_cases hj : j = i
              · subst hj; exact congrArg Prod.fst heq
              · exact congrFun (congrArg Prod.snd heq) ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
            · intro x hx
              rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hx
              let v : ι₀ → ℕ := fun j => if hj : j = i then x.1 else x.2 ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
              refine ⟨v, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr fun j => ?_), ?_⟩
              · dsimp only [v]; split_ifs; exact hx.1; exact hx.2 _
              · refine Prod.ext ?_ (funext fun j => ?_)
                · dsimp only [v]; simp
                · dsimp only [v]; simp [(Finset.mem_erase.mp j.2).1]
            · intro v _
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                Finset.univ_eq_attach, Finset.prod_attach (Finset.univ.erase i)
                  (fun j => (g (Real.log (v j : ℝ) / α_s)) ^ 2 / ((v j).totient : ℝ))]
              ring
          rw [hbi, Finset.sum_product]
          trans (∑ a ∈ U, ((g (Real.log (a : ℝ) / α_s)) ^ 2 / (a.totient : ℝ) *
              ∑ w0 ∈ U.filter (fun w0 => ¬ Nat.Coprime w0 a), g (Real.log (w0 : ℝ) / α_s) / (w0.totient : ℝ)) *
            ∑ r' ∈ Rest, ∏ j : ↥(Finset.univ.erase i), ((g (Real.log (r' j : ℝ) / α_s)) ^ 2 / ((r' j).totient : ℝ)))
          · apply Finset.sum_congr rfl; intro a _
            dsimp only
            rw [Finset.mul_sum]
          rw [← Finset.sum_mul]
          congr 1
          symm
          rw [Finset.sum_filter, Finset.sum_product_right]
          apply Finset.sum_congr rfl; intro a _
          conv_rhs => rw [Finset.mul_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro w0 _; split_ifs <;> ring
        rw [hfact]
        have hRest_val : ∑ r' ∈ Rest, ∏ j : ↥(Finset.univ.erase i),
            ((g (Real.log (r' j : ℝ) / α_s)) ^ 2 / ((r' j).totient : ℝ)) = S2 ^ (r - 2) := by
          rw [← Finset.prod_univ_sum (t := fun _ : ↥(Finset.univ.erase i) => U)
            (f := fun _ n => (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)),
            Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, hcard_ι₀]
          rfl
        rw [hRest_val]
        have hshared := shared_prime_sum_le (K := K) (D₀ := D₀) (N := ⌊Real.exp (M * α_s)⌋₊)
          (by omega) hK_primes (fun n => g (Real.log (n : ℝ) / α_s))
          (fun n => (g (Real.log (n : ℝ) / α_s)) ^ 2)
          (fun _ => (hg01 _).1) (fun _ => sq_nonneg _) hg_nat_anti hg2_nat_anti
        dsimp only at hshared
        have hpow_r1 : S2 ^ (r - 1) = S2 * S2 ^ (r - 2) := by
          have heq : r - 1 = (r - 2) + 1 := by omega
          conv_lhs => rw [heq]
          rw [pow_succ, mul_comm]
        have h1 := mul_le_mul_of_nonneg_right hshared (pow_nonneg hS2.le (r - 2))
        rw [hpow_r1]; linarith
      calc _ ≤ ∑ _i : ι₀, (2 / (D₀ : ℝ)) * S2 ^ (r - 1) * S1 := hstep1.trans (Finset.sum_le_sum fun i _ => hper_i i)
        _ = (((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) * S2 ^ (r - 1) * S1 := by
            rw [Finset.sum_const, Finset.card_univ, hcard_ι₀, nsmul_eq_mul]; ring
    let e_fin : Fin (r - 1) ≃ ι₀ := (Fintype.equivFinOfCardEq hcard_ι₀).symm
    have hGoodV_comp : ∑ v ∈ Ω0.filter (fun v => ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) - M)),
          ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)) ≤
        ((2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) + 18 / √(r : ℝ)) * S2 ^ (r - 1) := by
      set Ωfin := Fintype.piFinset (fun _ : Fin (r - 1) => U)
      have hreidx : ∑ v ∈ Ω0.filter (fun v => ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) - M)),
            ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)) =
          ∑ u ∈ Ωfin.filter (fun u => ¬ (Squarefree (∏ j : Fin (r - 1), u j) ∧ ∑ j : Fin (r - 1), Real.log (u j : ℝ) / α_s ≤ (r : ℝ) - M)),
            ∏ j : Fin (r - 1), ((g (Real.log (u j : ℝ) / α_s)) ^ 2 / ((u j).totient : ℝ)) := by
        refine Finset.sum_nbij (fun v j => v (e_fin j)) ?_ ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨Fintype.mem_piFinset.mpr fun j => (Fintype.mem_piFinset.mp hv.1) (e_fin j), ?_⟩
          rw [Equiv.prod_comp e_fin v, Equiv.sum_comp e_fin (fun i => Real.log (v i : ℝ) / α_s)]
          exact hv.2
        · intro v₁ _ v₂ _ heq; funext i; simpa using congrFun heq (e_fin.symm i)
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter] at hu
          refine ⟨fun i => u (e_fin.symm i), Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i => (Fintype.mem_piFinset.mp hu.1) (e_fin.symm i), ?_⟩), ?_⟩
          · rw [Equiv.prod_comp e_fin.symm u, Equiv.sum_comp e_fin.symm (fun j => Real.log (u j : ℝ) / α_s)]
            exact hu.2
          · funext j; simp
        · intro v _; exact (Equiv.prod_comp e_fin (fun i => (g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))).symm
      rw [hreidx]
      have hsub : Ωfin.filter (fun u => ¬ (Squarefree (∏ j : Fin (r - 1), u j) ∧ ∑ j : Fin (r - 1), Real.log (u j : ℝ) / α_s ≤ (r : ℝ) - M)) ⊆
          Ωfin.filter (fun u => ¬ Squarefree (∏ j : Fin (r - 1), u j)) ∪
            Ωfin.filter (fun u => (r : ℝ) - M < ∑ j : Fin (r - 1), Real.log (u j : ℝ) / α_s) := by
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hsq : Squarefree (∏ j : Fin (r - 1), u j)
        · right; exact ⟨hu.1, lt_of_not_ge fun hle => hu.2 ⟨hsq, hle⟩⟩
        · left; exact ⟨hu.1, hsq⟩
      have hcop_r1 := cop_fail_sum_le (K := K) (D₀ := D₀) (N := ⌊Real.exp (M * α_s)⌋₊) (m := r - 1)
        (by omega) hK_primes (fun n => (g (Real.log (n : ℝ) / α_s)) ^ 2) (fun _ => sq_nonneg _) hg2_nat_anti
      dsimp only at hcop_r1
      have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      have hμ_eq : (∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (Real.log (n : ℝ) / α_s)) / S2 = μ := by
        dsimp only [μ]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
      have hσ_eq : (∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (Real.log (n : ℝ) / α_s) ^ 2) / S2 = σ2 := by
        dsimp only [σ2]; congr 1; apply Finset.sum_congr rfl; intro n _; ring
      have hμ_nn : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun n hn =>
        div_nonneg (mul_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le)
          (sq_nonneg _)) (Nat.cast_nonneg _)) hS2.le
      have hμ_lt : ((r - 1 : ℕ) : ℝ) * ((∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ) * (Real.log (n : ℝ) / α_s)) / S2) < (r : ℝ) - M := by
        rw [hμ_eq]; nlinarith
      have hcheb2 := discrete_chebyshev U
        (fun n => (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ))
        (fun n => Real.log (n : ℝ) / α_s)
        (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (fun n hn => div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)) hα.le)
        (r - 1) ((r : ℝ) - M) hS2 hμ_lt
      dsimp only at hcheb2
      rw [hμ_eq, hσ_eq] at hcheb2
      have hσ_nn : 0 ≤ σ2 := div_nonneg (Finset.sum_nonneg fun n _ =>
        div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg _)) hS2.le
      have hcheb2_le : (((r - 1 : ℕ) : ℝ) * σ2 / ((r : ℝ) - M - ((r - 1 : ℕ) : ℝ) * μ) ^ 2) * S2 ^ (r - 1) ≤
          (18 / √(r : ℝ)) * S2 ^ (r - 1) :=
        mul_le_mul_of_nonneg_right (cheb_frac_le_Q2 hr16 hM_le_r4 hμ_nn hμ hσ_nn hσ2) (pow_nonneg hS2.le _)
      have hun1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun u => ∏ j : Fin (r - 1), ((g (Real.log (u j : ℝ) / α_s)) ^ 2 / ((u j).totient : ℝ)))
        fun _ _ _ => Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hun2 := sum_union_le_of_nonneg
        (Ωfin.filter (fun u => ¬ Squarefree (∏ j : Fin (r - 1), u j)))
        (Ωfin.filter (fun u => (r : ℝ) - M < ∑ j : Fin (r - 1), Real.log (u j : ℝ) / α_s))
        (fun u => ∏ j : Fin (r - 1), ((g (Real.log (u j : ℝ) / α_s)) ^ 2 / ((u j).totient : ℝ)))
        fun _ => Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
      have hunion := hun1.trans hun2
      have hcop_r : ((r - 1 : ℕ) : ℝ) ^ 2 * (2 / (D₀ : ℝ)) * S2 ^ (r - 1) ≤ (2 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S2 ^ (r - 1) := by
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hS2.le (r - 1))
        have hsq : ((r - 1 : ℕ) : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hr1_le 2
        rw [show 2 * (r : ℝ) ^ 2 / (D₀ : ℝ) = (r : ℝ) ^ 2 * (2 / (D₀ : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      exact (hunion.trans (add_le_add (hcop_r1.trans hcop_r) (hcheb2.trans hcheb2_le))).trans_eq (by ring)
    have hsplit_G := Finset.sum_filter_add_sum_filter_not Ω0
      (fun v => Squarefree (∏ i, v i) ∧ ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) - M)
      (fun v => ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ)))
    have hGood_expand : ∑ v ∈ GoodV, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
          (S1 ^ 2 - 2 * S1 * badW v) =
        (∑ v ∈ GoodV, ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 -
          2 * S1 * ∑ v ∈ GoodV, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v := by
      have h1 : ∀ v ∈ GoodV, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) *
            (S1 ^ 2 - 2 * S1 * badW v) =
          (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 -
            2 * S1 * ((∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v) := fun v _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hbadW_sub : ∑ v ∈ GoodV, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
        ∑ v ∈ Ω0, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
          (Finset.sum_nonneg fun _ _ => div_nonneg (hg01 _).1 (Nat.cast_nonneg _))
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      nlinarith
    have h2S1_bad : 2 * S1 * ∑ v ∈ GoodV, (∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * badW v ≤
        (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_left (hbadW_sub.trans hbadW_sum) (by linarith : 0 ≤ 2 * S1)
      have h2 : 2 * S1 * ((((r - 1 : ℕ) : ℝ) * (2 / (D₀ : ℝ))) * S2 ^ (r - 1) * S1) =
          (4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by ring
      have h3 : 4 * ((r - 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 4 * (r : ℝ) ^ 2 / (D₀ : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hD_pos.le
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (pow_nonneg hS2.le (r - 1)) (sq_nonneg S1))
      linarith
    have hcomp_mul := mul_le_mul_of_nonneg_right hGoodV_comp (sq_nonneg S1)
    have hsplit_mul : (∑ v ∈ GoodV, ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 +
        (∑ v ∈ Ω0.filter (fun v => ¬ (Squarefree (∏ i, v i) ∧ ∑ i : ι₀, Real.log (v i : ℝ) / α_s ≤ (r : ℝ) - M)),
          ∏ i : ι₀, ((g (Real.log (v i : ℝ) / α_s)) ^ 2 / ((v i).totient : ℝ))) * S1 ^ 2 =
        S2 ^ (r - 1) * S1 ^ 2 := by
      rw [← add_mul, hsplit_G, hΩ0_val]
    have hsum6 : (4 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) +
        (2 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * S2 ^ (r - 1) * S1 ^ 2 =
        (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by ring
    linarith [hSZ2_ge, hGood_expand, hsplit_mul, h2S1_bad, hcomp_mul, hsum6]

lemma selberg_Q1_Q2_main {r K D₀ R : ℕ} (hr16 : 16 ≤ r) (hD : 6 ≤ D₀) (hDr : 4 * r ^ 2 ≤ D₀)
    (hR1 : 1 ≤ R) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    {α_s : ℝ} (hα : 0 < α_s) (hR_eq : R = ⌊Real.exp ((r : ℝ) * α_s)⌋₊)
    {g : ℝ → ℝ} (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) :
    let M : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
    let U := (Finset.Icc 1 ⌊Real.exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ Nat.Coprime n K)
    let S2 := ∑ n ∈ U, (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)
    let S1 := ∑ n ∈ U, g (Real.log (n : ℝ) / α_s) / (n.totient : ℝ)
    let μ := (∑ n ∈ U, (Real.log (n : ℝ) / α_s) * (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    let σ2 := (∑ n ∈ U, (Real.log (n : ℝ) / α_s) ^ 2 * (g (Real.log (n : ℝ) / α_s)) ^ 2 / (n.totient : ℝ)) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := D_set r K R
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i : Fin r, g (Real.log (d i : ℝ) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * ((∏ i, d i : ℕ) : ℝ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
    |(∑ d ∈ D, ∑ e ∈ D,
        if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i) : ℕ) : ℝ)
        else 0) - S2 ^ r| ≤ (20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * S2 ^ r ∧
    ∀ i₀ : Fin r,
      |(∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
          if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
            lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
          else 0) - S2 ^ (r - 1) * S1 ^ 2| ≤
        (200 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2) := by
  intro M U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y lam
  refine ⟨selberg_Q1_eval hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp hS2 hμ hσ2, fun i₀ => ?_⟩
  have hy_nn : ∀ d ∈ D, 0 ≤ y d := fun d _ => Finset.prod_nonneg fun i _ => (hg01 _).1
  have hy_anti : ∀ u ∈ D, ∀ w ∈ D, (∀ i, u i ∣ w i) → y w ≤ y u := by
    intro u hu w hw huw
    apply Finset.prod_le_prod (fun i _ => (hg01 _).1)
    intro i _
    have hu1 : 1 ≤ u i := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1) i)).1
    have hw1 : 1 ≤ w i := (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1) i)).1
    have hw_ge : u i ≤ w i := Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hw1) (huw i)
    exact hg_anti (div_nonneg (Real.log_nonneg (by exact_mod_cast hu1)) hα.le)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hw1)) hα.le)
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hu1) (by exact_mod_cast hw_ge)) hα.le)
  have h1 := selberg_Q2_diag_approx hr16 hD hDr hR1 hK_primes i₀ y hy_nn hy_anti
  have h2 := selberg_Q2_decouple hr16 hD hDr hK_primes hα hR_eq hg01 hg_anti hg_supp i₀ hS2 hS1 hμ hσ2
  dsimp only at h1 h2
  set Target := S2 ^ (r - 1) * S1 ^ 2
  set S_Z2 := ∑ u ∈ D0_set K R i₀,
    (∑ w0 ∈ (Finset.Icc 1 R).filter (fun w0 => embedTuple i₀ u w0 ∈ D),
      y (embedTuple i₀ u w0) / (w0.totient : ℝ)) ^ 2 / ((∏ i, u i).totient : ℝ)
  have hTarget_nn : 0 ≤ Target := mul_nonneg (pow_nonneg hS2.le _) (sq_nonneg S1)
  have hD_pos : (0 : ℝ) < D₀ := by exact_mod_cast (by omega : 0 < D₀)
  have h1_le : (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * S_Z2 ≤ (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * Target :=
    mul_le_mul_of_nonneg_left h2.1 (by positivity)
  have h2_abs : |S_Z2 - Target| ≤ (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target :=
    abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1, show (0 : ℝ) ≤ (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target by positivity]⟩
  have htri := abs_add_le
    ((∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
        if (∀ i j : Fin r, i ≠ j → Nat.Coprime (d i) (e j)) then
          lam d * lam e / ((∏ i, Nat.lcm (d i) (e i)).totient : ℝ)
        else 0) - S_Z2) (S_Z2 - Target)
  rw [sub_add_sub_cancel] at htri
  have h18_20 : (18 : ℝ) / √(r : ℝ) ≤ 20 / √(r : ℝ) := div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have h114_200 : (114 : ℝ) * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 200 * (r : ℝ) ^ 2 / (D₀ : ℝ) :=
    div_le_div_of_nonneg_right (by nlinarith) hD_pos.le
  have hsum_coeff : (108 * (r : ℝ) ^ 2 / (D₀ : ℝ)) * Target +
      (6 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target =
      (114 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target := by ring
  have hfinal_coeff : (114 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 18 / √(r : ℝ)) * Target ≤
      (200 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ)) * Target :=
    mul_le_mul_of_nonneg_right (by linarith) hTarget_nn
  dsimp only [D, lam] at htri ⊢
  linarith [htri, h1, h1_le, h2_abs, hsum_coeff, hfinal_coeff]

end SelbergPart2

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro r K D₀ R α_s g hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp
    U S2 S1 μ σ2 hS2 hS1 hμ hσ2 D y lam cp
  have hmain := SelbergPart2.selberg_Q1_Q2_main hr16 hD hDr hR1 hK_primes hα hR_eq hg01 hg_anti hg_supp
  dsimp only [SelbergPart2.D_set] at hmain
  convert hmain hS2 hS1 hμ hσ2
