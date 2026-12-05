import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded prime-power search and divisor interval certificates for the eleven-prime branch.
The interval-lifting lemmas are adapted from the merged Erdős 470 thirteen-prime proof for
`R1.H2.R1.H2.R1.H4.R1.H4`. The final repeated-prime bounds and parity lemmas use
the neighbouring ten-prime proofs `R1.H2.R1.H2.R1.H3.R1.H1` and
`R1.H2.R1.H2.R1.H3.R1.H2`. The small-excess search uses the divisor-mask and
congruence pruning suggested by gemini-1.
-/

namespace OddWeirdEleven

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

def threshold : ℕ := 100

lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le
    omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma sigma_mul_prod_pred_lt (m : ℕ) (hm : 2 ≤ m) :
    sigma 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig_prod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    apply sigma_prod_coprime
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hsig_prod]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < sigma 1 (p ^ m.factorization p) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (pow_pos hp'.pos _)) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp'.ne_zero)⟩
    exact Nat.mul_pos hsig_pos (by have := hp'.two_le; omega)
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 := sigma_prime_pow_mul_pred_add_one hp' (m.factorization p)
    rw [pow_succ] at h1
    omega
  · exact hne

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := by
    intro t
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · have hlo' : C ≤ x - p * T := by omega
    have hhi' : x - p * T ≤ S - C := by omega
    obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) hlo' hhi'
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C := by
      have hy2 : y ≤ (x - C) / p := min_le_right _ _
      calc p * y ≤ p * ((x - C) / p) := Nat.mul_le_mul_left p hy2
        _ ≤ x - C := Nat.mul_div_le (x - C) p
    set z := x - p * y
    have hz_lo : C ≤ z := by omega
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z hz_lo hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m) (hD_lt : ∀ d ∈ D, d < m)
    (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C))
    (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hS_ge : 2 * C ≤ S := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS,
        sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ 1 := Nat.le_mul_of_pos_right m (pow_pos hp.pos 1)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd) dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_lt d hd) hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by
        rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
        Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by
      have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
        rw [sigma_one_apply_prime_pow hp]
        have h0 : p ^ 0 ≤ ∑ i ∈ Finset.range (k + 1 + 1), p ^ i :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        simpa using h0
      nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ (k + 1 + 1) := Nat.le_mul_of_pos_right m (pow_pos hp.pos _)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S - C + d) :=
      subsetSumIntervalInsert hdD hcov (by omega)
    have hcov1' : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact hcov1
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1'
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1



lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

def mergeFuel : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _, [], ys => ys
  | _, xs, [] => xs
  | k + 1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeFuel k xs (y :: ys)
    else y :: mergeFuel k (x :: xs) ys

def divisorsOfPowers : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := divisorsOfPowers rest
    (List.range e).foldl
      (fun acc j ↦
        mergeFuel (acc.length + ds.length) acc (ds.map fun d ↦ p ^ (j + 1) * d)) ds

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

def baseDivisors (m : ℕ) (xs : List (ℕ × ℕ)) : List ℕ :=
  (divisorsOfPowers xs).filter fun d ↦ decide (d < m)

def checkInterval (m : ℕ) (xs : List (ℕ × ℕ)) (seed minimum : ℕ) : Bool :=
  let ds := baseDivisors m xs
  let pref := ds.take seed
  let rest := ds.drop seed
  strictlyInc ds &&
    ds.all (fun d ↦ (m % d == 0) && decide (d < m)) &&
    decide (minimum ≤ ds.sum ∧ m ≤ 2 * ds.sum ∧ 2 * threshold ≤ pref.sum) &&
    checkBitsRange (subsetMask pref) threshold (pref.sum - threshold) &&
    checkGreedy threshold pref.sum rest

lemma checkInterval_sound {m seed minimum : ℕ} {xs : List (ℕ × ℕ)}
    (hcheck : checkInterval m xs seed minimum = true) :
    ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
      (∑ d ∈ D, d) = (baseDivisors m xs).sum ∧
      minimum ≤ ∑ d ∈ D, d ∧ m ≤ 2 * (∑ d ∈ D, d) ∧
      Covered D threshold ((∑ d ∈ D, d) - threshold) := by
  simp only [checkInterval, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hcheck
  obtain ⟨⟨⟨⟨hinc, hdvd⟩, hlo, hmass, hwidth⟩, hbits⟩, hgreedy⟩ := hcheck
  set ds := baseDivisors m xs
  set pref := ds.take seed
  set rest := ds.drop seed
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop seed ds
  have hnd_app : (pref ++ rest).Nodup := hsplit ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_app).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_app).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_app).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset threshold (pref.sum - threshold) := by
    intro x hx1 hx2
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hx1 hx2)
  have hcov_all := checkGreedy_sound hgreedy hnd_rest hdisj (by omega) hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = ds.sum := by rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split] at hcov_all
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d hd
    obtain ⟨h1, h2⟩ := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  · rw [list_sum_eq_toFinset_sum hnd]
    exact ⟨rfl, hlo, hmass, hcov_all⟩

def checkBase (m : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  checkInterval m xs 11 60000

lemma checkBase_sound {m : ℕ} {xs : List (ℕ × ℕ)} (hcheck : checkBase m xs = true) :
    ∃ D : Finset ℕ, D ⊆ m.properDivisors ∧
      60000 ≤ ∑ d ∈ D, d ∧ m ≤ 2 * (∑ d ∈ D, d) ∧
      Covered D threshold ((∑ d ∈ D, d) - threshold) := by
  obtain ⟨D, hD, _, hmass, hsize, hcover⟩ := checkInterval_sound hcheck
  exact ⟨D, hD, hmass, hsize, hcover⟩

def fourthSum (m : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  if checkInterval m xs 12 1 then (baseDivisors m xs).sum else 0

def checkFifth (S p w s v t : ℕ) : Bool :=
  decide (0 < S ∧ (p + 2) * threshold ≤ S + 1 ∧
    60000 ≤ t / s * S ∧ 85085 ≤ v ∧ 19 ≤ p + 2 ∧ w ≤ 2 * S)

lemma sigma_prime_pow_ge_pow {p e : ℕ} (hp : p.Prime) :
    p ^ e ≤ sigma 1 (p ^ e) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f := fun i ↦ p ^ i) (fun _ _ ↦ Nat.zero_le _) (by simp)

lemma covered_lift {m p e S : ℕ} {D : Finset ℕ}
    (hD : D ⊆ m.properDivisors) (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D threshold (S - threshold))
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e)
    (hmass : m ≤ 2 * S) (hlo : 60000 ≤ S)
    (hfit : (p + 2) * threshold ≤ S + 1) :
    ∃ T : Finset ℕ, T ⊆ (m * p ^ e).properDivisors ∧
      60000 ≤ ∑ d ∈ T, d ∧ m * p ^ e ≤ 2 * (∑ d ∈ T, d) ∧
      Covered T threshold ((∑ d ∈ T, d) - threshold) := by
  obtain ⟨T, hT, hST, hTc⟩ := covered_mul_prime_pow hp hpm he (by decide : 1 ≤ threshold)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2) hS hcov hfit
  refine ⟨T, fun d hd ↦ Nat.mem_properDivisors.mpr (hT d hd), ?_⟩
  rw [hST]
  have hpow := sigma_prime_pow_ge_pow (e := e) hp
  have hs : 1 ≤ sigma 1 (p ^ e) := (pow_pos hp.pos e).trans_le hpow
  refine ⟨hlo.trans (Nat.le_mul_of_pos_left _ hs), ?_, hTc⟩
  calc
    m * p ^ e ≤ (2 * S) * sigma 1 (p ^ e) := Nat.mul_le_mul hmass hpow
    _ = 2 * (sigma 1 (p ^ e) * S) := by ring

lemma finish_of_interval {n : ℕ} {D : Finset ℕ} (ha : n.Abundant) (hD : D ⊆ n.properDivisors)
    (hwidth : n ≤ 2 * (∑ d ∈ D, d))
    (hcover : Covered D threshold ((∑ d ∈ D, d) - threshold))
    (hElo : threshold ≤ sigma 1 n - 2 * n) (hEhi : 3 * (sigma 1 n - 2 * n) < n)
    (hn : 6 * threshold ≤ n) : n.Pseudoperfect := by
  obtain ⟨T, hT, hsum⟩ := hcover (sigma 1 n - 2 * n) hElo (by omega)
  apply pseudoperfect_of_excess_subset ha (hT.trans hD)
  simpa only [sigma_one_apply] using hsum


lemma sigma_prime_pow_ge_two_terms {q e : ℕ} (hq : q.Prime) (he : 2 ≤ e) :
    q ^ e + q ^ (e - 1) + 1 ≤ sigma 1 (q ^ e) := by
  rw [sigma_one_apply_prime_pow hq]
  have hsub : ({0, e - 1, e} : Finset ℕ) ⊆ Finset.range (e + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun i => q ^ i) hsub
  have h01 : (0 : ℕ) ≠ e - 1 := by omega
  have h02 : (0 : ℕ) ≠ e := by omega
  have h12 : e - 1 ≠ e := by omega
  rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton, pow_zero] at hsum
  omega

lemma abundancy_prime_pow_bound {w s q e : ℕ} (hq : q.Prime) (_he : 1 ≤ e)
    (hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e)) :
    2 * w * (q - 1) < s * q := by
  have hqe_pos : 0 < q ^ e := pow_pos hq.pos e
  have hqp1 := sigma_prime_pow_mul_pred_add_one hq e
  have hmul : 2 * w * (q - 1) * q ^ e < s * q * q ^ e := by
    have h1 : 2 * (w * q ^ e) * (q - 1) < s * sigma 1 (q ^ e) * (q - 1) :=
      Nat.mul_lt_mul_of_pos_right hab (by have := hq.two_le; omega)
    calc 2 * w * (q - 1) * q ^ e = 2 * (w * q ^ e) * (q - 1) := by ring
      _ < s * sigma 1 (q ^ e) * (q - 1) := h1
      _ = s * (sigma 1 (q ^ e) * (q - 1)) := by ring
      _ ≤ s * q ^ (e + 1) := Nat.mul_le_mul_left s (by omega)
      _ = s * q * q ^ e := by rw [pow_succ]; ring
  exact (Nat.mul_lt_mul_right hqe_pos).mp hmul

lemma unique_q_of_exp_ge2_clean {w s q e E : ℕ} (hq : q.Prime) (he : 2 ≤ e)
    (hdef : s < 2 * w) (hEs : E < s) (hEpos : 0 < E)
    (heq : s * sigma 1 (q ^ e) = 2 * w * q ^ e + E) :
    q = s / (2 * w - s) + 1 := by
  set D := 2 * w - s
  have hD_pos : 0 < D := by omega
  have hqe1_pos : 0 < q ^ (e - 1) := pow_pos hq.pos (e - 1)
  have hab : 2 * (w * q ^ e) < s * sigma 1 (q ^ e) := by
    have : 2 * (w * q ^ e) = 2 * w * q ^ e := by ring
    omega
  have hub := abundancy_prime_pow_bound hq (by omega) hab
  -- D * (q - 1) < s
  have hhi : D * (q - 1) < s := by
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hDs : D + s = 2 * w := by omega
    zify [hq1, hdef.le] at hub hDs ⊢
    nlinarith only [hub, hDs]
  -- s < D * q
  have hge := sigma_prime_pow_ge_two_terms hq he
  have hmul : s * (q ^ e + q ^ (e - 1) + 1) ≤ 2 * w * q ^ e + E := by
    calc s * (q ^ e + q ^ (e - 1) + 1) ≤ s * sigma 1 (q ^ e) := Nat.mul_le_mul_left s hge
      _ = 2 * w * q ^ e + E := heq
  have hpow : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  have hlo_pow : s * q ^ (e - 1) < D * q * q ^ (e - 1) := by
    have hD_add : D + s = 2 * w := by omega
    have h1 : 2 * w * q ^ e = D * q ^ e + s * q ^ e := by
      rw [← hD_add, add_mul]
    rw [h1, hpow] at hmul
    nlinarith only [hmul, hEs]
  have hlo : s < D * q := (Nat.mul_lt_mul_right hqe1_pos).mp hlo_pow
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hdiv : s / D = q - 1 := by
    have h1 : D * (q - 1) ≤ s := hhi.le
    have h2 : s < D * ((q - 1) + 1) := by rwa [Nat.sub_add_cancel hq1]
    have hge_div : q - 1 ≤ s / D := (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact h1)
    have hlt_div : s / D < (q - 1) + 1 := (Nat.div_lt_iff_lt_mul hD_pos).mpr (by rw [mul_comm]; exact h2)
    omega
  omega


def nextOdd (q : ℕ) : ℕ := q + (q + 1) % 2

def checkLastPowers (w s q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, power, sig =>
    if w * power ≥ LIMIT then true
    else decide (s * sig ≤ 2 * (w * power) ∨ 2 * (w * power) + threshold ≤ s * sig) &&
      checkLastPowers w s q fuel (power * q) (sig * q + 1)

def checkLast (lo w s : ℕ) : Bool :=
  let D := 2 * w - s
  let lower := nextOdd (max lo ((s - (threshold - 1) + (D - 1)) / D))
  let upper := min ((LIMIT - 1) / w) ((s - 1) / D)
  let repeated := s / D + 1
  decide (threshold ≤ s ∧ upper < lower) &&
    (decide (repeated < lo) || repeated % 2 == 0 ||
      checkLastPowers w s repeated 30 (repeated ^ 2) (repeated ^ 2 + repeated + 1))

lemma checkLastPowers_sound {fuel w s q e k E : ℕ} (hq : q.Prime)
    (hle : e ≤ k) (hlt : k < e + fuel) (hlim : w * q ^ k < LIMIT)
    (hE : 0 < E ∧ E < threshold) (hs : s * sigma 1 (q ^ k) = 2 * (w * q ^ k) + E)
    (hok : checkLastPowers w s q fuel (q ^ e) (sigma 1 (q ^ e)) = true) : False := by
  induction fuel generalizing e with
  | zero => omega
  | succ fuel ih =>
    have hpow : q ^ e ≤ q ^ k := Nat.pow_le_pow_right hq.pos hle
    have hv := lt_of_le_of_lt (Nat.mul_le_mul_left w hpow) hlim
    simp only [checkLastPowers, not_le.mpr hv, if_false, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    by_cases he : k = e
    · subst k
      omega
    · have hnext := hok.2
      rw [← pow_succ, ← sigma_prime_pow_succ hq] at hnext
      exact ih (e := e + 1) (by omega) (by omega) hnext

lemma checkLast_sound {lo w s q e E : ℕ} (hcheck : checkLast lo w s = true)
    (hw : 0 < w) (hdef : s < 2 * w) (hq : q.Prime) (hodd : Odd q)
    (hlo : lo ≤ q) (hq5 : 5 ≤ q) (he : 1 ≤ e)
    (hlim : w * q ^ e < LIMIT) (hE : 0 < E ∧ E < threshold)
    (hval : s * sigma 1 (q ^ e) = 2 * (w * q ^ e) + E) : False := by
  let D := 2 * w - s
  have hDpos : 0 < D := by dsimp [D]; omega
  have hDadd : D + s = 2 * w := by dsimp [D]; omega
  simp only [checkLast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  change (threshold ≤ s ∧ min ((LIMIT - 1) / w) ((s - 1) / D) <
      nextOdd (max lo ((s - (threshold - 1) + (D - 1)) / D))) ∧ _ at hcheck
  obtain ⟨⟨hs, hno⟩, hrep⟩ := hcheck
  by_cases h1 : e = 1
  · subst e
    rw [sigma_one_prime_pow_one hq, pow_one] at hval
    have hlinear : D * q + E = s := by nlinarith
    have hlo' : (s - (threshold - 1) + (D - 1)) / D ≤ q := by
      suffices (s - (threshold - 1) + (D - 1)) / D < q + 1 by omega
      apply (Nat.div_lt_iff_lt_mul hDpos).2
      have h₁ : s - (threshold - 1) ≤ D * q := by omega
      nlinarith only [h₁, hDpos, Nat.sub_add_cancel (show 1 ≤ D by omega)]
    have hlower : nextOdd (max lo ((s - (threshold - 1) + (D - 1)) / D)) ≤ q := by
      obtain ⟨u, hu⟩ := hodd
      have h := max_le hlo hlo'
      unfold nextOdd
      omega
    have hupper1 : q ≤ (LIMIT - 1) / w := by
      apply (Nat.le_div_iff_mul_le hw).2
      rw [mul_comm]
      simpa [pow_one] using (show w * q ^ 1 ≤ LIMIT - 1 by omega)
    have hupper2 : q ≤ (s - 1) / D := by
      rw [Nat.le_div_iff_mul_le hDpos, mul_comm]
      omega
    exact (not_lt_of_ge (hlower.trans (le_min hupper1 hupper2))) hno
  · have hge : 2 ≤ e := by omega
    have hqeq : q = s / D + 1 :=
      unique_q_of_exp_ge2_clean hq hge hdef (by omega) hE.1 (by simpa [mul_assoc] using hval)
    have hqmod : q % 2 = 1 := Nat.odd_iff.mp hodd
    have hp : checkLastPowers w s q 30 (q ^ 2) (q ^ 2 + q + 1) = true := by
      change ((s / D + 1 < lo ∨ (s / D + 1) % 2 = 0) ∨ _) at hrep
      rw [← hqeq] at hrep
      rcases hrep with (h | h) | h
      · omega
      · omega
      · exact h
    have he32 : e < 32 := by
      by_contra! h
      have hq32 : (5 : ℕ) ^ 32 ≤ q ^ 32 := Nat.pow_le_pow_left hq5 _
      have hpp : q ^ 32 ≤ q ^ e := Nat.pow_le_pow_right hq.pos h
      have hew : q ^ e ≤ w * q ^ e := Nat.le_mul_of_pos_left _ hw
      have hconst : LIMIT ≤ (5 : ℕ) ^ 32 := by decide
      exact (not_le_of_gt hlim) (hconst.trans (hq32.trans (hpp.trans hew)))
    rw [show q ^ 2 + q + 1 = sigma 1 (q ^ 2) by
      rw [show (2 : ℕ) = 1 + 1 by decide, sigma_prime_pow_succ hq,
        sigma_one_prime_pow_one hq, pow_succ, pow_one]
      ring] at hp
    exact checkLastPowers_sound hq hge (by omega) hlim hE hval hp


def hasNoOddDiv (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else hasNoOddDiv p (d + 2) fuel

lemma hasNoOddDiv_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (d fuel : ℕ), 3 ≤ d → hasNoOddDiv p d fuel = true
  | _, 0, _ => rfl
  | d, fuel + 1, hd => by
    simp only [hasNoOddDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact hasNoOddDiv_of_prime hp (d + 2) fuel (by omega)


lemma prod_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs) :
    bs.prod ≤ qs.prod := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hab ih

lemma cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
    simp only [List.prod_cons, List.map_cons]
    have hb2 : 2 ≤ b := hb b (by simp)
    have hstep : q * (b - 1) ≤ b * (q - 1) := by
      zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
      nlinarith
    have hih := ih (fun x hx => hb x (by simp [hx]))
    calc q * qs.prod * ((b - 1) * (bs.map (· - 1)).prod)
        = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
      _ = b * bs.prod * ((q - 1) * (qs.map (· - 1)).prod) := by ring

def listProdDen : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let (a, b) := listProdDen ps
    (p * a, (p - 1) * b)

lemma listProdDen_eq (l : List ℕ) : listProdDen l = (l.prod, (l.map (· - 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [listProdDen, ih]

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

lemma prime_dvd_map_pow_prod {r : ℕ} (hr : r.Prime) {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x.Prime) → r ∣ (l.map (fun x => x ^ f x)).prod → r ∈ l
  | [], _, h => by simp at h; exact (hr.ne_one h).elim
  | a :: as, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have ha := hpr a (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hr ha).mp (hr.dvd_of_dvd_pow h1)
      simp [heq]
    · exact List.mem_cons_of_mem a (prime_dvd_map_pow_prod hr (fun x hx => hpr x (by simp [hx])) h2)

lemma list_prod_le_pow_prod {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → l.prod ≤ (l.map (fun x => x ^ f x)).prod
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.prod_cons, List.map_cons]
    have ⟨ha1, haf⟩ := h a (by simp)
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a)
      (list_prod_le_pow_prod (fun x hx => h x (by simp [hx])))


lemma coprime_list_prod_right {w : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime w x) → Nat.Coprime w l.prod
  | [], _ => Nat.coprime_one_right w
  | a :: as, h =>
    Nat.Coprime.mul_right (h a (by simp)) (coprime_list_prod_right (fun x hx => h x (by simp [hx])))

lemma abundancy_bound_split {n w : ℕ} {rem : List ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant)
    (hw_pos : 0 < w)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ 1 ≤ f p)
    (hrem_nd : ∀ p ∈ rem, ¬ p ∣ w)
    (hrem_ne : rem ≠ [])
    (hn_eq : n = w * (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < sigma 1 w * rem.prod := by
  set tail := (rem.map (fun p => p ^ f p)).prod
  have htail_ge2 : 2 ≤ tail := by
    cases rem with
    | nil => contradiction
    | cons p rs =>
      simp only [tail, List.map_cons, List.prod_cons]
      have ⟨hp, hfp⟩ := hrem_pr p (by simp)
      have h1 : 2 ≤ p ^ f p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have h2 : 1 ≤ (rs.map (fun x => x ^ f x)).prod :=
        Nat.one_le_of_lt (List.prod_pos fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact pow_pos (hrem_pr r (by simp [hr])).1.pos _)
      exact le_trans (by omega : 2 ≤ p ^ f p * 1) (Nat.mul_le_mul_left _ h2)
  have hcop : Nat.Coprime w tail := by
    apply coprime_list_prod_right
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
  have hpf_tail : tail.primeFactors = rem.toFinset := by
    ext r
    simp only [Nat.mem_primeFactors, ne_eq, show tail ≠ 0 by omega, not_false_eq_true,
      and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hrt⟩
      exact prime_dvd_map_pow_prod hr (fun x hx => (hrem_pr x hx).1) hrt
    · intro hr
      have ⟨hrp, hrf⟩ := hrem_pr r hr
      have hmem : r ^ f r ∈ rem.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
      exact ⟨hrp, (dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)⟩
  have hnd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
  have hprod_pf : ∏ r ∈ tail.primeFactors, r = rem.prod := by
    have h1 := prod_map_eq_finset_prod_of_nodup hnd (g := fun r => r)
    simpa [hpf_tail] using h1.symm
  have hpred_pf : ∏ r ∈ tail.primeFactors, (r - 1) = (rem.map (· - 1)).prod := by
    rw [hpf_tail, ← prod_map_eq_finset_prod_of_nodup hnd]
  have hsig_lt := sigma_mul_prod_pred_lt tail htail_ge2
  rw [hprod_pf, hpred_pf] at hsig_lt
  have hsn : sigma 1 n = sigma 1 w * sigma 1 tail := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hab : 2 * w * tail < sigma 1 w * sigma 1 tail := by
    have h1 := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hsn, hn_eq] at h1
    linarith
  have hden_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have hsw_pos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hw_pos)
      ⟨1, Nat.one_mem_divisors.mpr hw_pos.ne'⟩
  have h1 : 2 * w * tail * (rem.map (· - 1)).prod < sigma 1 w * (tail * rem.prod) := by
    calc 2 * w * tail * (rem.map (· - 1)).prod
        < (sigma 1 w * sigma 1 tail) * (rem.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = sigma 1 w * (sigma 1 tail * (rem.map (· - 1)).prod) := by ring
      _ < sigma 1 w * (tail * rem.prod) := Nat.mul_lt_mul_of_pos_left hsig_lt hsw_pos
  have htail_pos : 0 < tail := by omega
  exact (Nat.mul_lt_mul_left htail_pos).mp (by linarith)


def primeCap : ℕ := 8000

def validTail (lo : ℕ) (ps : List ℕ) : Prop :=
  5 ≤ lo ∧ Odd lo ∧ ps.Pairwise (· < ·) ∧
    (∀ p ∈ ps, lo ≤ p ∧ p ≤ primeCap ∧ Odd p) ∧
    (∀ q, q.Prime → Odd q → lo ≤ q → q ≤ primeCap → q ∈ ps)

lemma validTail_next {lo p : ℕ} {ps : List ℕ} (h : validTail lo (p :: ps)) :
    validTail (p + 2) ps := by
  obtain ⟨hlo, _, hpw, hb, hc⟩ := h
  obtain ⟨hp, _, hpo⟩ := hb p (by simp)
  have hstep : ∀ q, Odd q → p < q → p + 2 ≤ q := by
    intro q hqo hlt
    obtain ⟨a, ha⟩ := hpo
    obtain ⟨b, hb'⟩ := hqo
    omega
  refine ⟨by omega, ?_, (List.pairwise_cons.mp hpw).2, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := hpo
    exact ⟨a + 1, by omega⟩
  · intro q hq
    obtain ⟨_, hcap, hqo⟩ := hb q (by simp [hq])
    exact ⟨hstep q hqo ((List.pairwise_cons.mp hpw).1 q hq), hcap, hqo⟩
  · intro q hqp hqo hql hqcap
    have hm := hc q hqp hqo (by omega) hqcap
    rcases List.mem_cons.mp hm with h | h
    · omega
    · exact h

lemma min_first {lo p q : ℕ} {ps : List ℕ} (h : validTail lo (p :: ps))
    (hq : q.Prime) (hqo : Odd q) (hql : lo ≤ q) : p ≤ q := by
  by_cases hcap : q ≤ primeCap
  · rcases List.mem_cons.mp (h.2.2.2.2 q hq hqo hql hcap) with rfl | hq
    · rfl
    · exact ((List.pairwise_cons.mp h.2.2.1).1 q hq).le
  · exact ((h.2.2.2.1 p (by simp)).2.1).trans (not_le.mp hcap).le

def lowerPrimes (lo : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, [] => lo :: lowerPrimes (lo + 2) k []
  | k + 1, p :: ps => p :: lowerPrimes (p + 2) k ps

lemma validTail_empty_next {lo : ℕ} (h : validTail lo []) : validTail (lo + 2) [] := by
  refine ⟨by have := h.1; omega, ?_, .nil, by simp, ?_⟩
  · obtain ⟨a, ha⟩ := h.2.1
    exact ⟨a + 1, by omega⟩
  · intro q hq ho hl hc
    exact h.2.2.2.2 q hq ho (by omega) hc

lemma lowerPrimes_le : ∀ {lo : ℕ} {ps qs : List ℕ},
    validTail lo ps → qs.Pairwise (· < ·) →
    (∀ q ∈ qs, q.Prime ∧ Odd q ∧ lo ≤ q) →
    List.Forall₂ (· ≤ ·) (lowerPrimes lo qs.length ps) qs
  | _, _, [], _, _, _ => .nil
  | lo, [], q :: qs, h, hpw, hq => by
    obtain ⟨_, ho, hl⟩ := hq q (by simp)
    refine .cons hl (lowerPrimes_le (validTail_empty_next h) (List.pairwise_cons.mp hpw).2 ?_)
    intro r hr
    obtain ⟨hrp, hro, _⟩ := hq r (by simp [hr])
    have hlt := (List.pairwise_cons.mp hpw).1 r hr
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hro
    exact ⟨hrp, ⟨b, hb⟩, by omega⟩
  | lo, p :: ps, q :: qs, h, hpw, hq => by
    obtain ⟨hqp, ho, hl⟩ := hq q (by simp)
    have hmin := min_first h hqp ho hl
    refine .cons hmin (lowerPrimes_le (validTail_next h) (List.pairwise_cons.mp hpw).2 ?_)
    intro r hr
    obtain ⟨hrp, hro, _⟩ := hq r (by simp [hr])
    have hlt := (List.pairwise_cons.mp hpw).1 r hr
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := hro
    exact ⟨hrp, ⟨b, hb⟩, by omega⟩

lemma lowerPrimes_ge {lo : ℕ} {ps : List ℕ} (h : validTail lo ps) (k : ℕ) :
    ∀ p ∈ lowerPrimes lo k ps, 5 ≤ p := by
  induction k generalizing lo ps with
  | zero => simp [lowerPrimes]
  | succ k ih =>
    cases ps with
    | nil =>
      simp only [lowerPrimes, List.mem_cons]
      intro p hp
      rcases hp with rfl | hp
      · exact h.1
      · exact ih (validTail_empty_next h) p hp
    | cons q qs =>
      simp only [lowerPrimes, List.mem_cons]
      intro p hp
      rcases hp with rfl | hp
      · exact h.1.trans ((h.2.2.2.1 p (by simp)).1)
      · exact ih (validTail_next h) p hp

/- Compute the products directly during the search. -/
def tailBounds (lo : ℕ) : ℕ → List ℕ → ℕ × ℕ
  | 0, _ => (1, 1)
  | k + 1, [] =>
    let t := tailBounds (lo + 2) k []
    (lo * t.1, (lo - 1) * t.2)
  | k + 1, p :: ps =>
    let t := tailBounds (p + 2) k ps
    (p * t.1, (p - 1) * t.2)

lemma tailBounds_eq (k lo : ℕ) (ps : List ℕ) :
    tailBounds lo k ps = listProdDen (lowerPrimes lo k ps) := by
  induction k generalizing lo ps with
  | zero => rfl
  | succ k ih => cases ps <;> simp [tailBounds, lowerPrimes, listProdDen, ih]

structure Candidate (n w lo : ℕ) (rs : List ℕ) (f : ℕ → ℕ) : Prop where
  pos : 0 < w
  ordered : rs.Pairwise (· < ·)
  primes : ∀ p ∈ rs, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p
  fresh : ∀ p ∈ rs, ¬ p ∣ w
  split : n = w * (rs.map fun p ↦ p ^ f p).prod

lemma bound_on_candidate {n w lo : ℕ} {ps rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (ht : validTail lo ps) (hr : rs ≠ []) (ha : n.Abundant) :
    w * (tailBounds lo rs.length ps).1 ≤ n ∧
      2 * w * (tailBounds lo rs.length ps).2 < sigma 1 w * (tailBounds lo rs.length ps).1 := by
  let bs := lowerPrimes lo rs.length ps
  have hle : List.Forall₂ (· ≤ ·) bs rs :=
    lowerPrimes_le ht h.ordered (fun p hp ↦ ⟨(h.primes p hp).1, (h.primes p hp).2.1, (h.primes p hp).2.2.1⟩)
  have h5 : ∀ p ∈ bs, 2 ≤ p := fun p hp ↦ le_trans (by decide) (lowerPrimes_ge ht _ p hp)
  have hsize := prod_le_of_forall2 hle
  have hmax := cross_le_of_forall2 hle h5
  have hprod := list_prod_le_pow_prod (f := f) (fun p hp ↦ ⟨(h.primes p hp).1.one_lt.le, (h.primes p hp).2.2.2⟩)
  have hratio := abundancy_bound_split ha h.pos h.ordered
    (fun p hp ↦ ⟨(h.primes p hp).1, (h.primes p hp).2.2.2⟩) h.fresh hr h.split
  rw [tailBounds_eq, listProdDen_eq]
  refine ⟨?_, ?_⟩
  · rw [h.split]
    exact Nat.mul_le_mul_left w (hsize.trans hprod)
  · have hdenpos : 0 < (rs.map (· - 1)).prod := by
      apply List.prod_pos
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      have := (h.primes p hp).1.two_le
      omega
    have hbpos : 0 < (bs.map (· - 1)).prod := by
      apply List.prod_pos
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      have := h5 p hp
      omega
    change 2 * w * (bs.map (· - 1)).prod < sigma 1 w * bs.prod
    apply (Nat.mul_lt_mul_right hdenpos).mp
    calc
      _ = (2 * w * (rs.map (· - 1)).prod) * (bs.map (· - 1)).prod := by ring
      _ < (sigma 1 w * rs.prod) * (bs.map (· - 1)).prod :=
        Nat.mul_lt_mul_of_pos_right hratio hbpos
      _ = sigma 1 w * (rs.prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ sigma 1 w * (bs.prod * (rs.map (· - 1)).prod) := Nat.mul_le_mul_left _ hmax
      _ = _ := by ring


def noPrimesBelow (lo hi : ℕ) : Bool :=
  (List.range ((hi - lo + 1) / 2)).all fun i ↦ !hasNoOddDiv (lo + 2 * i) 3 45

lemma noPrimesBelow_sound {lo hi q : ℕ} (h : noPrimesBelow lo hi = true)
    (hlo : Odd lo) (hq : q.Prime) (hqo : Odd q) (hl : lo ≤ q) (hh : q < hi) : False := by
  let i := (q - lo) / 2
  have hqeq : lo + 2 * i = q := by
    obtain ⟨a, ha⟩ := hlo
    obtain ⟨b, hb⟩ := hqo
    dsimp [i]
    omega
  have himem : i ∈ List.range ((hi - lo + 1) / 2) := by
    rw [List.mem_range]
    omega
  have hbad := List.all_eq_true.mp h i himem
  rw [hqeq, hasNoOddDiv_of_prime hq 3 45 (by decide)] at hbad
  contradiction

def primeChain (lo : ℕ) : List ℕ → Bool
  | [] => noPrimesBelow lo (primeCap + 1)
  | p :: ps =>
    decide (lo ≤ p ∧ p ≤ primeCap ∧ Odd p) &&
      noPrimesBelow lo p && primeChain (p + 2) ps

lemma primeChain_sound {lo : ℕ} {ps : List ℕ} (hlo : 5 ≤ lo) (ho : Odd lo)
    (h : primeChain lo ps = true) : validTail lo ps := by
  induction ps generalizing lo with
  | nil =>
    refine ⟨hlo, ho, .nil, by simp, ?_⟩
    intro q hq hqo hql hqc
    exact (noPrimesBelow_sound h ho hq hqo hql (by omega)).elim
  | cons p ps ih =>
    simp only [primeChain, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hlp, hpc, hpo⟩, hgap⟩, hchain⟩ := h
    have ho2 : Odd (p + 2) := by
      obtain ⟨a, ha⟩ := hpo
      exact ⟨a + 1, by omega⟩
    have ht := ih (show 5 ≤ p + 2 by omega) ho2 hchain
    refine ⟨hlo, ho, .cons (fun q hq ↦ ?_) ht.2.2.1, ?_, ?_⟩
    · have := (ht.2.2.2.1 q hq).1
      omega
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hlp, hpc, hpo⟩
      · obtain ⟨hql, hqc, hqo⟩ := ht.2.2.2.1 q hq
        exact ⟨by omega, hqc, hqo⟩
    · intro q hq hqo hql hqc
      rcases lt_trichotomy q p with hlt | rfl | hgt
      · exact (noPrimesBelow_sound hgap ho hq hqo hql hlt).elim
      · simp
      · have hstep : p + 2 ≤ q := by
          obtain ⟨a, ha⟩ := hpo
          obtain ⟨b, hb⟩ := hqo
          omega
        exact List.mem_cons_of_mem _ (ht.2.2.2.2 q hq hqo hstep hqc)

def hasRoom (w s : ℕ) (b : ℕ × ℕ) : Bool :=
  decide (w * b.1 < LIMIT ∧ 2 * w * b.2 < s * b.1)

def checkPowers (p w s tailProduct : ℕ) (cont : ℕ → ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | fuel + 1, exponent, power, sig =>
    let v := w * power
    let t := s * sig
    if v * tailProduct ≥ LIMIT || 2 * v ≤ t then true
    else cont exponent v t && checkPowers p w s tailProduct cont fuel
      (exponent + 1) (power * p) (sig * p + 1)

def checkChoices (left : ℕ) (w s : ℕ)
    (cont : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → List ℕ → Bool
  | lo, [] => !(hasRoom w s (tailBounds lo (left + 1) []))
  | _, p :: ps =>
    let tail := tailBounds (p + 2) left ps
    if hasRoom w s (p * tail.1, (p - 1) * tail.2) then
      checkPowers p w s tail.1 (fun e v t ↦
        !(hasRoom v t tail) || cont p ps e v t) 31 1 p (p + 1) &&
      checkChoices left w s cont (p + 2) ps
    else true

def checkBaseSearch :
    ℕ → ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _ => false
  | k + 1, lo, ps, w, s, factors =>
    if k == 5 then
      decide (85085 ≤ w ∧ 19 ≤ lo) && checkBase w factors
    else
      let seed := if k == 6 then fourthSum w factors else 0
      checkChoices k w s
        (fun p qs e v t ↦ checkFifth seed p w s v t ||
          checkBaseSearch k (p + 2) qs v t ((p, e) :: factors)) lo ps

def primeBlock0 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107,
   109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
   337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577,
   587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
   659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743,
   751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829,
   839, 853, 857, 859, 863, 877, 881]

def primeBlock1 : List ℕ :=
  [883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061,
   1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153,
   1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249,
   1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327,
   1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
   1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543,
   1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
   1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723,
   1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831,
   1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933,
   1949, 1951, 1973, 1979, 1987, 1993, 1997]

def primeBlock2 : List ℕ :=
  [1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
   2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203,
   2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293,
   2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383,
   2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477,
   2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
   2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699,
   2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791,
   2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897,
   2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011,
   3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121,
   3137, 3163, 3167, 3169, 3181, 3187, 3191]

def primeBlock3 : List ℕ :=
  [3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307,
   3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391,
   3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517,
   3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607,
   3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701,
   3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821,
   3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919,
   3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021,
   4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133,
   4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243,
   4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357,
   4363, 4373, 4391, 4397, 4409, 4421, 4423]

def primeBlock4 : List ℕ :=
  [4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523,
   4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649,
   4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759,
   4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889,
   4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987,
   4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087,
   5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209,
   5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333,
   5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441,
   5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531,
   5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
   5659, 5669, 5683, 5689, 5693, 5701, 5711]

def primeBlock5 : List ℕ :=
  [5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827,
   5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923,
   5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067,
   6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173,
   6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277,
   6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367,
   6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521,
   6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637,
   6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737,
   6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857,
   6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967,
   6971, 6977, 6983, 6991, 6997, 7001, 7013]

def primeBlock6 : List ℕ :=
  [7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151,
   7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253,
   7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417,
   7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
   7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607,
   7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723,
   7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867,
   7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963,
   7993]

def primeTable : List ℕ :=
  [primeBlock0, primeBlock1, primeBlock2, primeBlock3, primeBlock4,
   primeBlock5, primeBlock6].flatten

lemma Candidate.advance {n w lo p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo (p :: rs) f) : Candidate n (w * p ^ f p) (p + 2) rs f := by
  have hp := h.primes p (by simp)
  refine ⟨Nat.mul_pos h.pos (pow_pos hp.1.pos _), (List.pairwise_cons.mp h.ordered).2, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqp, hqo, _, hf⟩ := h.primes q (by simp [hq])
    have hlt := (List.pairwise_cons.mp h.ordered).1 q hq
    obtain ⟨a, ha⟩ := hp.2.1
    obtain ⟨b, hb⟩ := hqo
    exact ⟨hqp, ⟨b, hb⟩, by omega, hf⟩
  · intro q hq hdiv
    have hqp := (h.primes q (by simp [hq])).1
    rcases hqp.dvd_mul.mp hdiv with hqw | hpow
    · exact h.fresh q (by simp [hq]) hqw
    · have heq := (Nat.prime_dvd_prime_iff_eq hqp hp.1).mp (hqp.dvd_of_dvd_pow hpow)
      exact ((List.pairwise_cons.mp h.ordered).1 q hq).ne heq.symm
  · simpa only [List.map_cons, List.prod_cons, mul_assoc] using h.split

lemma Candidate.raiseLower {n w lo p q : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo (q :: rs) f) (hpo : Odd p) (hpq : p < q) :
    Candidate n w (p + 2) (q :: rs) f := by
  refine ⟨h.pos, h.ordered, ?_, h.fresh, h.split⟩
  intro r hr
  obtain ⟨hrp, hro, _, hf⟩ := h.primes r hr
  have hlt : p < r := by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hpq
    · exact hpq.trans ((List.pairwise_cons.mp h.ordered).1 r hr)
  obtain ⟨a, ha⟩ := hpo
  obtain ⟨b, hb⟩ := hro
  exact ⟨hrp, ⟨b, hb⟩, by omega, hf⟩

lemma Candidate.proper {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (hne : rs ≠ []) : w ∈ n.properDivisors := by
  refine Nat.mem_properDivisors.mpr ⟨h.split ▸ dvd_mul_right w _, ?_⟩
  cases rs with
  | nil => contradiction
  | cons p rs =>
    have hp := h.primes p (by simp)
    have hpp : 1 < p ^ f p := one_lt_pow₀ hp.1.one_lt (by have := hp.2.2.2; omega)
    have hrem : 0 < (rs.map fun r ↦ r ^ f r).prod := by
      apply List.prod_pos
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact pow_pos (h.primes q (by simp [hq])).1.pos _
    rw [h.split, List.map_cons, List.prod_cons]
    have ht : 1 < p ^ f p * (rs.map fun r ↦ r ^ f r).prod :=
      hpp.trans_le (Nat.le_mul_of_pos_right _ hrem)
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left ht h.pos

lemma Candidate.deficient {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (hne : rs ≠ [])
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) : sigma 1 w < 2 * w := by
  have hd := hprim w (h.proper hne)
  unfold Nat.Deficient at hd
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

lemma Candidate.coprime {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) : w.Coprime (rs.map fun p ↦ p ^ f p).prod := by
  apply coprime_list_prod_right
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (((h.primes p hp).1.coprime_iff_not_dvd.mpr (h.fresh p hp)).symm).pow_right _

lemma Candidate.sigma_eq {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) :
    sigma 1 n = sigma 1 w * sigma 1 (rs.map fun p ↦ p ^ f p).prod := by
  rw [h.split, isMultiplicative_sigma.map_mul_of_coprime h.coprime]

lemma Candidate.sigma_advance {n w lo p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo (p :: rs) f) :
    sigma 1 (w * p ^ f p) = sigma 1 w * sigma 1 (p ^ f p) :=
  isMultiplicative_sigma.map_mul_of_coprime
    ((((h.primes p (by simp)).1.coprime_iff_not_dvd.mpr (h.fresh p (by simp))).symm).pow_right _)

lemma no_def_at_larger_exp {w s p a b : ℕ} (hp : p.Prime) (hab : a ≤ b)
    (h : 2 * (w * p ^ a) ≤ s * sigma 1 (p ^ a)) :
    2 * (w * p ^ b) ≤ s * sigma 1 (p ^ b) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.add_succ, sigma_prime_pow_succ hp, pow_succ]
    have hm := Nat.mul_le_mul_right p (ih (by omega))
    nlinarith only [hm, Nat.zero_le s]

lemma checkPowers_capture {p w s M fuel a b : ℕ} {cont : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hle : a ≤ b) (hhi : b < a + fuel)
    (hlim : (w * p ^ b) * M < LIMIT) (hdef : s * sigma 1 (p ^ b) < 2 * (w * p ^ b))
    (h : checkPowers p w s M cont fuel a (p ^ a) (sigma 1 (p ^ a)) = true) :
    cont b (w * p ^ b) (s * sigma 1 (p ^ b)) = true := by
  induction fuel generalizing a with
  | zero => omega
  | succ fuel ih =>
    have hsize : (w * p ^ a) * M < LIMIT := by
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_right M (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hle))) hlim
    have hdefa : s * sigma 1 (p ^ a) < 2 * (w * p ^ a) := by
      by_contra! hbad
      exact (not_le_of_gt hdef) (no_def_at_larger_exp hp hle hbad)
    simp only [checkPowers, Bool.or_eq_true, decide_eq_true_eq, not_le.mpr hsize, false_or,
      not_le.mpr hdefa, if_false, Bool.and_eq_true] at h
    by_cases he : a = b
    · simpa only [← he] using h.1
    · have hnext := h.2
      rw [← pow_succ, ← sigma_prime_pow_succ hp] at hnext
      exact ih (by omega) (by omega) hnext

lemma exp_lt_32 {w p e : ℕ} (hw : 0 < w) (hp5 : 5 ≤ p) (hlim : w * p ^ e < LIMIT) :
    e < 32 := by
  by_contra! h
  have hmin : LIMIT ≤ (5 : ℕ) ^ 32 := by decide
  have hp32 : (5 : ℕ) ^ 32 ≤ p ^ 32 := Nat.pow_le_pow_left hp5 _
  have hpow : p ^ 32 ≤ p ^ e := Nat.pow_le_pow_right (by omega) h
  exact (not_le_of_gt hlim) (hmin.trans (hp32.trans (hpow.trans (Nat.le_mul_of_pos_left _ hw))))

lemma checkChoices_choose {n w lo q : ℕ} {ps rs : List ℕ} {f : ℕ → ℕ}
    {cont : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool}
    (h : Candidate n w lo (q :: rs) f) (ht : validTail lo ps)
    (hne : rs ≠ []) (ha : n.Abundant) (hlim : n < LIMIT)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcheck : checkChoices rs.length w (sigma 1 w) cont lo ps = true) :
    ∃ ts, validTail (q + 2) ts ∧
      cont q ts (f q) (w * q ^ f q) (sigma 1 (w * q ^ f q)) = true := by
  induction ps generalizing lo with
  | nil =>
    have hb := bound_on_candidate h ht (List.cons_ne_nil _ _) ha
    have hroom : hasRoom w (sigma 1 w) (tailBounds lo (rs.length + 1) []) = true :=
      decide_eq_true ⟨hb.1.trans_lt hlim, hb.2⟩
    simp [checkChoices, hroom] at hcheck
  | cons p ps ih =>
    have hb := bound_on_candidate h ht (List.cons_ne_nil _ _) ha
    let tail := tailBounds (p + 2) rs.length ps
    have hroom : hasRoom w (sigma 1 w) (p * tail.1, (p - 1) * tail.2) = true :=
      decide_eq_true ⟨hb.1.trans_lt hlim, hb.2⟩
    rw [checkChoices, show hasRoom w (sigma 1 w) (p * (tailBounds (p + 2) rs.length ps).1,
      (p - 1) * (tailBounds (p + 2) rs.length ps).2) = true from hroom, if_pos rfl, Bool.and_eq_true] at hcheck
    have hq := h.primes q (by simp)
    have hmin := min_first ht hq.1 hq.2.1 hq.2.2.1
    rcases eq_or_lt_of_le hmin with rfl | hpq
    · have ht' := validTail_next ht
      have hb' := bound_on_candidate h.advance ht' hne ha
      have hdef := h.advance.deficient hne hprim
      have hlim' : w * p ^ f p < LIMIT := by
        exact (Nat.mem_properDivisors.mp (h.advance.proper hne)).2.trans hlim
      have hpow := hcheck.1
      have hpow' : checkPowers p w (sigma 1 w) tail.1
          (fun e v t ↦ !(hasRoom v t tail) || cont p ps e v t)
          31 1 (p ^ 1) (sigma 1 (p ^ 1)) = true := by
        rw [sigma_one_prime_pow_one hq.1, pow_one]
        exact hpow
      have hk := checkPowers_capture hq.1 hq.2.2.2
        (exp_lt_32 h.pos (ht.1.trans hq.2.2.1) hlim') (hb'.1.trans_lt hlim)
        (by rwa [← h.sigma_advance]) hpow'
      rw [← h.sigma_advance] at hk
      have hroom' : hasRoom (w * p ^ f p) (sigma 1 (w * p ^ f p)) tail = true :=
        decide_eq_true ⟨hb'.1.trans_lt hlim, hb'.2⟩
      refine ⟨ps, ht', ?_⟩
      simpa [hroom'] using hk
    · exact ih (h.raiseLower (ht.2.2.2.1 p (by simp)).2.2 hpq) (validTail_next ht) hcheck.2

def minBefore : ℕ → ℕ
  | 6 => 85085
  | 5 => 1616615
  | 4 => 33948915
  | 3 => 780825045
  | 2 => 19520626125
  | 1 => 527056905375
  | _ => 0

def maxNext : ℕ → ℕ
  | 6 => 500
  | 5 => 1000
  | 4 => 5000
  | 3 => 20000
  | 2 => 300000
  | 1 => 2000000000
  | _ => 0

lemma lift_numeric {k : ℕ} (hk1 : 1 ≤ k) (hk6 : k ≤ 6) :
    LIMIT ≤ minBefore k * maxNext k ^ k ∧
      (maxNext k + 1) * threshold ≤ max 60000 (minBefore k / 2) := by
  interval_cases k <;> decide

lemma next_minimum {k : ℕ} (hk : k < 6) :
    minBefore k ≤ minBefore (k + 1) * (19 + 2 * (6 - (k + 1))) := by
  interval_cases k <;> decide

lemma power_le_product {q : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : ∀ r ∈ rs, q ≤ r ^ f r) : q ^ rs.length ≤ (rs.map fun r ↦ r ^ f r).prod := by
  induction rs with
  | nil => simp
  | cons p rs ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun r hr ↦ h r (by simp [hr])))

lemma liftCandidate {n w lo : ℕ} {rs : List ℕ} {f : ℕ → ℕ} {D : Finset ℕ}
    (h : Candidate n w lo rs f) (hn : n < LIMIT) (hcount : rs.length ≤ 6)
    (hw : minBefore rs.length ≤ w) (hlo : 19 + 2 * (6 - rs.length) ≤ lo)
    (hD : D ⊆ w.properDivisors) (hmass : w ≤ 2 * (∑ d ∈ D, d))
    (hlarge : 60000 ≤ ∑ d ∈ D, d)
    (hcover : Covered D threshold ((∑ d ∈ D, d) - threshold)) :
    ∃ T : Finset ℕ, T ⊆ n.properDivisors ∧
      n ≤ 2 * (∑ d ∈ T, d) ∧ Covered T threshold ((∑ d ∈ T, d) - threshold) := by
  induction rs generalizing w lo D with
  | nil =>
    have heq : n = w := by simpa using h.split
    rw [heq]
    exact ⟨D, hD, hmass, hcover⟩
  | cons q rs ih =>
    set k := rs.length + 1
    have hk6 : k ≤ 6 := hcount
    have hk1 : 1 ≤ k := by dsimp [k]; omega
    have hp := h.primes q (by simp)
    have hqmin : 19 + 2 * (6 - k) ≤ q := hlo.trans hp.2.2.1
    have hbound : w * q ^ k ≤ n := by
      rw [h.split]
      apply Nat.mul_le_mul_left
      change q ^ (q :: rs).length ≤ _
      apply power_le_product
      intro r hr
      have hqr : q ≤ r := by
        rcases List.mem_cons.mp hr with rfl | hr
        · rfl
        · exact ((List.pairwise_cons.mp h.ordered).1 r hr).le
      have hrpow := (h.primes r hr).2.2.2
      exact hqr.trans (Nat.le_self_pow (by omega) r)
    change minBefore k ≤ w at hw
    obtain ⟨hsize, hmass'⟩ := lift_numeric hk1 hk6
    have hqcap : q < maxNext k := by
      by_contra! hqge
      have hnew : minBefore k * maxNext k ^ k ≤ w * q ^ k :=
        Nat.mul_le_mul hw (Nat.pow_le_pow_left hqge _)
      exact (not_lt_of_ge (hsize.trans (hnew.trans hbound))) hn
    have hfit : (q + 2) * threshold ≤ (∑ d ∈ D, d) + 1 := by
      have hh : (q + 2) * threshold ≤ (maxNext k + 1) * threshold :=
        Nat.mul_le_mul_right _ (by omega)
      have hS : max 60000 (minBefore k / 2) ≤ ∑ d ∈ D, d := max_le hlarge (by omega)
      exact (hh.trans (hmass'.trans hS)).trans (Nat.le_succ _)
    obtain ⟨T, hT, hTlarge, hTmass, hTcov⟩ := covered_lift
      hD rfl hcover hp.1 (h.fresh q (by simp)) hp.2.2.2 hmass hlarge hfit
    apply ih h.advance (by omega) _ _ hT hTmass hTlarge hTcov
    · have hpow : q ≤ q ^ f q := Nat.le_self_pow (by have := hp.2.2.2; omega) _
      exact (next_minimum (by omega : rs.length < 6)).trans
        (Nat.mul_le_mul hw (hqmin.trans hpow))
    · dsimp [k] at hqmin
      omega

lemma checkFifth_sound {n w lo p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    {factors : List (ℕ × ℕ)} (h : Candidate n w lo (p :: rs) f)
    (h6 : rs.length = 6) (ha : n.Abundant) (hn : n < LIMIT)
    (hElo : threshold ≤ sigma 1 n - 2 * n)
    (hEhi : 3 * (sigma 1 n - 2 * n) < n)
    (hc : checkFifth (fourthSum w factors) p w (sigma 1 w) (w * p ^ f p)
      (sigma 1 (w * p ^ f p)) = true) : n.Pseudoperfect := by
  simp only [checkFifth, decide_eq_true_eq] at hc
  obtain ⟨hpos, hfit, hsum, hm0, hlo0, _⟩ := hc
  have hcore : checkInterval w factors 12 1 = true := by
    by_contra hh
    simp [fourthSum, hh] at hpos
  obtain ⟨D, hD, hDsum, _, hmass, hcov⟩ := checkInterval_sound hcore
  have hDsum' : (∑ d ∈ D, d) = fourthSum w factors := by
    rw [fourthSum, hcore, if_pos rfl]
    exact hDsum
  have hstep : (p + 2) * threshold ≤ (∑ d ∈ D, d) + 1 := by rwa [hDsum']
  have hp := h.primes p (by simp)
  obtain ⟨T, hT, hTsum, hTcov⟩ := covered_mul_prime_pow hp.1 (h.fresh p (by simp))
    hp.2.2.2 (by decide : 1 ≤ threshold)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).1)
    (fun d hd ↦ (Nat.mem_properDivisors.mp (hD hd)).2)
    rfl hcov hstep
  have hspos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos
      (fun d hd ↦ Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) h.pos)
      ⟨1, Nat.one_mem_divisors.mpr h.pos.ne'⟩
  rw [h.sigma_advance, mul_comm (sigma 1 w), Nat.mul_div_cancel _ hspos, ← hDsum'] at hsum
  have hTproper : T ⊆ (w * p ^ f p).properDivisors :=
    fun d hd ↦ Nat.mem_properDivisors.mpr (hT d hd)
  have hTmass : w * p ^ f p ≤ 2 * (∑ d ∈ T, d) := by
    rw [hTsum]
    calc
      w * p ^ f p ≤ (2 * (∑ d ∈ D, d)) * sigma 1 (p ^ f p) :=
        Nat.mul_le_mul hmass (sigma_prime_pow_ge_pow hp.1)
      _ = _ := by ring
  obtain ⟨U, hU, hUmass, hUcov⟩ := liftCandidate h.advance hn h6.le
    (by simpa [h6, minBefore] using hm0) (by simpa [h6] using hlo0)
    hTproper hTmass (by rwa [hTsum]) (by rwa [hTsum])
  have hwlt := (Nat.mem_properDivisors.mp (h.advance.proper (by intro hh; simp [hh] at h6))).2
  exact finish_of_interval ha hU hUmass hUcov hElo hEhi (by unfold threshold; omega)

lemma checkSearch_large_sound {n w lo : ℕ} {rs ps : List ℕ} {f : ℕ → ℕ}
    {factors : List (ℕ × ℕ)}
    (h : Candidate n w lo rs f) (ht : validTail lo ps) (hlen : 6 ≤ rs.length)
    (ha : n.Abundant) (hnl : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hElo : threshold ≤ sigma 1 n - 2 * n)
    (hEhi : 3 * (sigma 1 n - 2 * n) < n)
    (hcheck : checkBaseSearch rs.length lo ps w (sigma 1 w) factors = true) :
    n.Pseudoperfect := by
  induction rs generalizing w lo ps factors with
  | nil => simp at hlen
  | cons p rs ih =>
    by_cases he : rs.length = 5
    · have hbase : (85085 ≤ w ∧ 19 ≤ lo) ∧ checkBase w factors = true := by
        simpa [checkBaseSearch, he] using hcheck
      obtain ⟨D, hD, hDlo, hmass, hcov⟩ := checkBase_sound hbase.2
      have hlen' : (p :: rs).length = 6 := by simp [he]
      have hw : minBefore ((p :: rs).length) ≤ w := by simpa [hlen', minBefore] using hbase.1.1
      have hlo : 19 + 2 * (6 - (p :: rs).length) ≤ lo := by simpa [hlen'] using hbase.1.2
      obtain ⟨T, hT, hTmass, hTcov⟩ :=
        liftCandidate h hnl hlen'.le hw hlo hD hmass hDlo hcov
      have hwn := (Nat.mem_properDivisors.mp (h.proper (List.cons_ne_nil _ _))).2
      exact finish_of_interval ha hT hTmass hTcov hElo hEhi (by unfold threshold; omega)
    · have hpos : 0 < rs.length := by simp at hlen; omega
      let seed := if rs.length == 6 then fourthSum w factors else 0
      let cont := fun p tt e v t ↦ checkFifth seed p w (sigma 1 w) v t ||
        checkBaseSearch rs.length (p + 2) tt v t ((p, e) :: factors)
      have hc : checkChoices rs.length w (sigma 1 w) cont lo ps = true := by
        simpa [checkBaseSearch, he, cont, seed] using hcheck
      have hne : rs ≠ [] := by intro hnil; simp [hnil] at hpos
      obtain ⟨tt, htt, hcont⟩ := checkChoices_choose h ht hne ha hnl hprim hc
      change (checkFifth seed p w (sigma 1 w) (w * p ^ f p) (sigma 1 (w * p ^ f p)) ||
        checkBaseSearch rs.length (p + 2) tt (w * p ^ f p)
          (sigma 1 (w * p ^ f p)) ((p, f p) :: factors)) = true at hcont
      simp only [Bool.or_eq_true] at hcont
      rcases hcont with hfast | hslow
      · by_cases h6 : rs.length = 6
        · apply checkFifth_sound h h6 ha hnl hElo hEhi (factors := factors)
          simpa [seed, h6] using hfast
        · simp [checkFifth, seed, h6] at hfast
      · exact ih h.advance htt (by simp at hlen; omega) hslow

lemma excess_lt_sigma_ordCompl {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hk : 1 ≤ n.factorization p)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[p] n) := by
  set k := n.factorization p
  set u := ordCompl[p] n
  have hn_eq : n = p ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (p ^ k) u := (Nat.coprime_ordCompl hp hn0).pow_left k
  have hcop1 : Nat.Coprime (p ^ (k - 1)) u := (Nat.coprime_ordCompl hp hn0).pow_left (k - 1)
  set m := p ^ (k - 1) * u
  have hm_mul : p * m = n := by
    rw [hn_eq]
    have : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc p * (p ^ (k - 1) * u) = (p * p ^ (k - 1)) * u := by ring
      _ = p ^ k * u := by rw [this]
  have hm_lt : m < n := by
    have hm_pos : 0 < m := Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hu0)
    have hp2 := hp.two_le
    nlinarith
  have hm_mem : m ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨p, by linarith⟩, hm_lt⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_mem
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_n : sigma 1 n = sigma 1 (p ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig_m : sigma 1 m = sigma 1 (p ^ (k - 1)) * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
  have hsig_pk : sigma 1 (p ^ k) = sigma 1 (p ^ (k - 1)) * p + 1 := by
    have := sigma_prime_pow_succ hp (k - 1)
    rwa [Nat.sub_add_cancel hk] at this
  have hsig_rel : sigma 1 n = p * sigma 1 m + sigma 1 u := by
    rw [hsig_n, hsig_pk, hsig_m]; ring
  have h2n : 2 * n = p * (2 * m) := by linarith
  have hp2 := hp.two_le
  have hlt : sigma 1 n < 2 * n + sigma 1 u := by nlinarith
  have hsu_pos : 1 ≤ sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu0)
  omega

lemma excess_lt_of_big_prime {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpd : p ∣ n) (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    3 * (sigma 1 n - 2 * n) < n := by
  set u := ordCompl[p] n
  set k := n.factorization p
  have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hn).mp hpd
  have h := excess_lt_sigma_ordCompl hn hp hk hprim
  have hn_eq : n = p ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hu : 0 < u := by
    by_contra! hu
    rw [Nat.eq_zero_of_le_zero hu, mul_zero] at hn_eq
    exact hn hn_eq
  have hpw : 7 ≤ p ^ k := hp7.trans (Nat.le_self_pow (by omega) _)
  have h7 : 7 * u ≤ n := hn_eq ▸ Nat.mul_le_mul_right u hpw
  have hup : u ∈ n.properDivisors := by
    refine Nat.mem_properDivisors.mpr ⟨⟨p ^ k, by rw [hn_eq, mul_comm]⟩, ?_⟩
    omega
  have hdef := hprim u hup
  have hsig : sigma 1 u < 2 * u := by
    unfold Nat.Deficient at hdef
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  change sigma 1 n - 2 * n < sigma 1 u at h
  omega

def shardCount : ℕ := 64

def shardKey (w : ℕ) (rs : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (w * ((rs.take (rs.length - 8)).map fun p ↦ p ^ f p).prod) / 2 % shardCount

def shardGate (tag len w : ℕ) : Bool :=
  if len = 8 then w / 2 % shardCount == tag else true

lemma shard_for_now {tag w : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : rs.length < 8 ∨ shardKey w rs f = tag) :
    shardGate tag rs.length w = true := by
  by_cases he : rs.length = 8
  · have hk := h.resolve_left (by omega)
    simpa [shardGate, he, shardKey] using hk
  · simp [shardGate, he]

lemma shard_for_next {tag w p : ℕ} {rs : List ℕ} {f : ℕ → ℕ}
    (h : (p :: rs).length < 8 ∨ shardKey w (p :: rs) f = tag) :
    rs.length < 8 ∨ shardKey (w * p ^ f p) rs f = tag := by
  by_cases hr : rs.length < 8
  · exact Or.inl hr
  · right
    have hk := h.resolve_left (by simp; omega)
    have hs : (p :: rs).length - 8 = (rs.length - 8) + 1 := by simp; omega
    simpa only [shardKey, hs, List.take_succ_cons, List.map_cons, List.prod_cons, mul_assoc] using hk

def tinyDivisors : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    let ds := tinyDivisors rest
    (List.range (min (e + 1) 3)).flatMap fun j ↦
      (ds.map fun d ↦ p ^ j * d).filter fun d ↦ decide (d < threshold)

def filteredTiny (w : ℕ) (factors : List (ℕ × ℕ)) : List ℕ :=
  insSort ((tinyDivisors factors).filter fun d ↦ decide (d < w ∧ w % d = 0))

def tinyMask (w : ℕ) (factors : List (ℕ × ℕ)) : ℕ :=
  let ds := filteredTiny w factors
  if strictlyInc ds then subsetMask ds else 0

lemma mem_insNat {x a : ℕ} {l : List ℕ} (h : x ∈ insNat a l) : x = a ∨ x ∈ l := by
  induction l with
  | nil => simpa [insNat] using h
  | cons b bs ih =>
    by_cases hab : a ≤ b
    · simpa [insNat, hab] using h
    · simp only [insNat, if_neg hab, List.mem_cons] at h
      rcases h with rfl | hx
      · exact Or.inr (by simp)
      · rcases ih hx with he | hm
        · exact Or.inl he
        · exact Or.inr (List.mem_cons_of_mem _ hm)

lemma mem_of_mem_insSort {x : ℕ} {l : List ℕ} (h : x ∈ insSort l) : x ∈ l := by
  induction l with
  | nil => simp [insSort] at h
  | cons a rest ih =>
    rcases mem_insNat h with rfl | hr
    · simp
    · exact List.mem_cons_of_mem _ (ih hr)

lemma tinyMask_sound {w n E : ℕ} {rs : List ℕ} {f : ℕ → ℕ} {lo : ℕ}
    {factors : List (ℕ × ℕ)} (h : Candidate n w lo rs f) (hne : rs ≠ [])
    (ha : n.Abundant) (heq : sigma 1 n = 2 * n + E)
    (htest : (tinyMask w factors).testBit E = true) : n.Pseudoperfect := by
  by_cases hstrict : strictlyInc (filteredTiny w factors) = true
  · simp only [tinyMask, hstrict, if_pos] at htest
    obtain ⟨T, hT, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hstrict) htest
    have hw := Nat.mem_properDivisors.mp (h.proper hne)
    apply pseudoperfect_of_excess_subset ha (t := T)
    · intro d hd
      have hm := List.mem_toFinset.mp (hT hd)
      have hcheck := (List.mem_filter.mp (mem_of_mem_insSort hm)).2
      simp only [decide_eq_true_eq] at hcheck
      exact Nat.mem_properDivisors.mpr
        ⟨(Nat.dvd_of_mod_eq_zero hcheck.2).trans hw.1, hcheck.1.trans hw.2⟩
    · rw [← sigma_one_apply, heq]
      omega
  · simp [tinyMask, hstrict] at htest

def excesses : List ℕ := (List.range 25).map fun i ↦ 4 * i + 2

lemma excesses_mem {E : ℕ} (hE : E < threshold) (hm : E % 4 = 2) : E ∈ excesses := by
  apply List.mem_map.mpr
  refine ⟨E / 4, List.mem_range.mpr ?_, by omega⟩
  unfold threshold at hE
  omega

/-- Bounded Euclid supplies candidate Bézout coefficients. -/
def bezoutCoeffs : ℕ → ℕ → ℕ → ℤ × ℤ
  | 0, _, _ => (0, 0)
  | fuel + 1, a, m =>
    if m = 0 then (1, 0)
    else
      let uv := bezoutCoeffs fuel m (a % m)
      (uv.2, uv.1 - (a / m : ℕ) * uv.2)

def cofactorRoom (w s minimum : ℕ) (es : List ℕ) : Bool :=
  let g := Nat.gcd (4 * w) s
  let a := 4 * w / g
  let m := s / g
  let cap := ((LIMIT - 1) / w - 1) / 2
  if m ≤ cap / 4 ∨ m ≤ 1 then true
  else
    let uv := bezoutCoeffs 64 a m
    if (a : ℤ) * uv.1 + (m : ℤ) * uv.2 ≠ 1 then true
    else
      es.any fun E ↦
        let z := 2 * w + E
        let L := (minimum / 2 : ℕ)
        (z % g == 0) &&
          decide ((L : ℤ) + (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) ≤ cap)

lemma cofactorRoom_sound {w s minimum x E : ℕ} {es : List ℕ}
    (hw : 0 < w) (hmin : minimum ≤ x) (hsize : w * x < LIMIT) (hodd : Odd x)
    (hs : s ∣ 2 * w * x + E) (hm : E ∈ es) : cofactorRoom w s minimum es = true := by
  let g := Nat.gcd (4 * w) s
  let a := 4 * w / g
  let m := s / g
  let cap := ((LIMIT - 1) / w - 1) / 2
  let uv := bezoutCoeffs 64 a m
  change (if m ≤ cap / 4 ∨ m ≤ 1 then true
    else if (a : ℤ) * uv.1 + (m : ℤ) * uv.2 ≠ 1 then true
    else _) = true
  split
  · rfl
  rename_i htest
  split
  · rfl
  rename_i hbez
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hbez' : (a : ℤ) * uv.1 + (m : ℤ) * uv.2 = 1 := by simpa using hbez
  obtain ⟨y, hy⟩ := hodd
  have hx : x = 2 * y + 1 := by omega
  let z := 2 * w + E
  have hdiv : s ∣ (4 * w) * y + z := by
    have hsum : 2 * w * (2 * y + 1) + E = 4 * w * y + z := by
      dsimp [z]
      ring
    rwa [hx, hsum] at hs
  have hgS : g ∣ s := Nat.gcd_dvd_right _ _
  have hgW : g ∣ 4 * w := Nat.gcd_dvd_left _ _
  have hgZ : g ∣ z := (Nat.dvd_add_right (dvd_mul_of_dvd_left hgW y)).mp (hgS.trans hdiv)
  obtain ⟨t, ht⟩ := hdiv
  have hsg : g * m = s := Nat.mul_div_cancel' hgS
  have hwg : g * a = 4 * w := Nat.mul_div_cancel' hgW
  have hzg : g * (z / g) = z := Nat.mul_div_cancel' hgZ
  have hnorm : m * t = a * y + z / g := by
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      g * (m * t) = s * t := by rw [← mul_assoc, hsg]
      _ = 4 * w * y + z := ht.symm
      _ = g * (a * y + z / g) := by rw [mul_add, ← mul_assoc, hwg, hzg]
  have hnorm' : (m : ℤ) * (t : ℤ) = (a : ℤ) * (y : ℤ) + ((z / g : ℕ) : ℤ) := by
    exact_mod_cast hnorm
  let L := (minimum / 2 : ℕ)
  have hres : (y : ℤ) - (L : ℤ) =
      (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) + (m : ℤ) * (t * uv.1 + uv.2 * y) := by
    linear_combination -uv.1 * hnorm' - (y : ℤ) * hbez'
  have hcong : ((y : ℤ) - (L : ℤ)) % (m : ℤ) =
      (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) := by
    rw [hres, Int.add_mul_emod_self_left]
  have hL : L ≤ y := by dsimp [L]; omega
  have hmp : (0 : ℤ) < (m : ℤ) := by
    have hm1 : 1 < m := by omega
    exact_mod_cast (by omega : 0 < m)
  have hnon : 0 ≤ ((y : ℤ) - (L : ℤ)) / (m : ℤ) :=
    Int.ediv_nonneg (by omega) hmp.le
  have hmod := Int.emod_add_mul_ediv ((y : ℤ) - (L : ℤ)) (m : ℤ)
  have hmul := Int.mul_nonneg hmp.le hnon
  have hresle : (L : ℤ) + (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) ≤ (y : ℤ) := by
    rw [← hcong]
    omega
  have hxcap : x ≤ (LIMIT - 1) / w := by
    apply (Nat.le_div_iff_mul_le hw).mpr
    rw [mul_comm]
    omega
  have hcap : y ≤ cap := by dsimp [cap]; omega
  refine List.any_eq_true.mpr ⟨E, hm, ?_⟩
  have hz0 : z % g = 0 := Nat.mod_eq_zero_of_dvd hgZ
  change ((z % g == 0) &&
    decide ((L : ℤ) + (-((z / g : ℕ) : ℤ) * uv.1 - (L : ℤ)) % (m : ℤ) ≤ cap)) = true
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨hz0, hresle.trans (by exact_mod_cast hcap)⟩

lemma odd_power_product {qs : List ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ qs, Odd p) : Odd ((qs.map fun p ↦ p ^ f p).prod) := by
  induction qs with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (Odd.pow (h p (by simp)) : Odd (p ^ f p)).mul (ih (fun q hq ↦ h q (by simp [hq])))

lemma Candidate.cofactor_room {n w lo E : ℕ} {rs ps es : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (ht : validTail lo ps) (hr : rs ≠ [])
    (ha : n.Abundant) (hlim : n < LIMIT) (heq : sigma 1 n = 2 * n + E) (hm : E ∈ es) :
    cofactorRoom w (sigma 1 w) (tailBounds lo rs.length ps).1 es = true := by
  let x := (rs.map fun p ↦ p ^ f p).prod
  have hn : n = w * x := h.split
  have hs := (bound_on_candidate h ht hr ha).1
  rw [hn] at hs
  have hmono := Nat.le_of_mul_le_mul_left hs h.pos
  have hodd : Odd x := odd_power_product (fun p hp ↦ (h.primes p hp).2.1)
  have hd : sigma 1 w ∣ 2 * w * x + E := by
    refine ⟨sigma 1 x, ?_⟩
    have hsigma := h.sigma_eq
    change sigma 1 n = sigma 1 w * sigma 1 x at hsigma
    rw [heq, hn] at hsigma
    simpa only [mul_assoc] using hsigma
  exact cofactorRoom_sound h.pos hmono (hn ▸ hlim) hodd hd hm

def checkSmall (tag : ℕ) :
    ℕ → ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → List ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | k + 1, lo, ps, w, s, factors, excess =>
    if !(shardGate tag (k + 1) w) then true
    else
      let common := w.gcd s
      let mask := if k == 5 then tinyMask w factors else 0
      let possible := excess.filter fun E ↦ (E % common == 0) && !(mask.testBit E)
      if possible.isEmpty ||
        (decide (k ≤ 6) && !(cofactorRoom w s (tailBounds lo (k + 1) ps).1 possible)) then true
      else if k == 0 then checkLast (ps.headD lo) w s
      else checkChoices k w s
        (fun p rest e v t ↦ checkSmall tag k (p + 2) rest v t
          (if k ≥ 6 then (p, e) :: factors else []) possible) lo ps

lemma checkSmall_sound {n w lo E tag : ℕ} {rs ps es : List ℕ} {f : ℕ → ℕ}
    {factors : List (ℕ × ℕ)} (h : Candidate n w lo rs f) (ht : validTail lo ps)
    (hne : rs ≠ []) (ha : n.Abundant) (hnl : n < LIMIT)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hE : 0 < E ∧ E < threshold) (heq : sigma 1 n = 2 * n + E)
    (hmem : E ∈ es) (hsh : rs.length < 8 ∨ shardKey w rs f = tag)
    (hcheck : checkSmall tag rs.length lo ps w (sigma 1 w) factors es = true) :
    n.Pseudoperfect := by
  induction rs generalizing w lo ps es factors with
  | nil => contradiction
  | cons p rs ih =>
    let g := Nat.gcd w (sigma 1 w)
    let mask := if rs.length == 5 then tinyMask w factors else 0
    let keep := es.filter fun e ↦ (e % g == 0) && !(mask.testBit e)
    have hdiv : E % g = 0 := by
      have hns : g ∣ sigma 1 n := by
        rw [h.sigma_eq]
        exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
      have hnn : g ∣ 2 * n := by
        rw [h.split]
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _
      rw [heq] at hns
      exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hnn).mp hns)
    by_cases hcovered : mask.testBit E = true
    · have hmask : (tinyMask w factors).testBit E = true := by
        by_cases hlen : rs.length == 5
        · simpa [mask, hlen] using hcovered
        · simp [mask, hlen] at hcovered
      exact tinyMask_sound h hne ha heq hmask
    · have hkeep : E ∈ keep := by simp [keep, hmem, hdiv, hcovered]
      have hnon : keep.isEmpty = false := by
        cases hks : keep with
        | nil => simp [hks] at hkeep
        | cons => rfl
      have hroom := h.cofactor_room ht hne ha hnl heq hkeep
      change cofactorRoom w (sigma 1 w) (tailBounds lo (rs.length + 1) ps).1 keep = true at hroom
      have hgate := shard_for_now hsh
      change shardGate tag (rs.length + 1) w = true at hgate
      have hrun :
          (if rs.length == 0 then checkLast (ps.headD lo) w (sigma 1 w)
            else checkChoices rs.length w (sigma 1 w)
              (fun p rest e v t ↦ checkSmall tag rs.length (p + 2) rest v t
                (if rs.length ≥ 6 then (p, e) :: factors else []) keep) lo ps) = true := by
        change checkSmall tag (rs.length + 1) lo ps w (sigma 1 w) factors es = true at hcheck
        rw [checkSmall] at hcheck
        change (if !(shardGate tag (rs.length + 1) w) then true
          else if keep.isEmpty ||
            (decide (rs.length ≤ 6) &&
              !(cofactorRoom w (sigma 1 w) (tailBounds lo (rs.length + 1) ps).1 keep))
            then true else _) = true at hcheck
        rw [hgate, if_neg (show Bool.not true ≠ true by decide), hnon, hroom,
          Bool.not_true, Bool.and_false, Bool.or_self,
          if_neg (by decide : false ≠ true)] at hcheck
        exact hcheck
      cases rs with
      | nil =>
        have hp := h.primes p (by simp)
        have hcheck' : checkLast (ps.headD lo) w (sigma 1 w) = true := by simpa using hrun
        have hmin : ps.headD lo ≤ p := by
          cases ps with
          | nil => exact hp.2.2.1
          | cons q ps => exact min_first ht hp.1 hp.2.1 hp.2.2.1
        have heq' : sigma 1 w * sigma 1 (p ^ f p) = 2 * (w * p ^ f p) + E := by
          simpa only [h.sigma_eq, h.split, h.sigma_advance, List.map_cons, List.map_nil,
            List.prod_cons, List.prod_nil, mul_one] using heq
        have hlim' : w * p ^ f p < LIMIT := by simpa [h.split] using hnl
        exact (checkLast_sound hcheck' h.pos (h.deficient hne hprim) hp.1 hp.2.1 hmin
          (ht.1.trans hp.2.2.1) hp.2.2.2 hlim' hE heq').elim
      | cons q qs =>
        let cont := fun p ps e v t ↦ checkSmall tag (q :: qs).length (p + 2) ps v t
          (if (q :: qs).length ≥ 6 then (p, e) :: factors else []) keep
        have hc : checkChoices (q :: qs).length w (sigma 1 w) cont lo ps = true := by
          simpa [cont] using hrun
        obtain ⟨ts, hts, hcont⟩ := checkChoices_choose h ht (List.cons_ne_nil _ _) ha hnl hprim hc
        exact ih h.advance hts (List.cons_ne_nil _ _) hkeep (shard_for_next hsh) hcont


lemma sigma_prime_pow_even_of_odd_exp {p k : ℕ} (hp : p.Prime) (hp_odd : Odd p) :
    2 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  induction k with
  | zero =>
    rw [mul_zero, zero_add, sigma_one_prime_pow_one hp]
    obtain ⟨m, rfl⟩ := hp_odd
    exact ⟨m + 1, by omega⟩
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 := by omega
    rw [h1, sigma_prime_pow_succ hp, sigma_prime_pow_succ hp]
    obtain ⟨a, ha⟩ := ih
    obtain ⟨m, rfl⟩ := hp_odd
    refine ⟨a * (2 * m + 1) * (2 * m + 1) + m + 1, ?_⟩
    rw [ha]
    ring

lemma four_dvd_sigma_of_two_odd_exps {n p1 p2 : ℕ} (hn0 : n ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (ho1 : Odd p1) (ho2 : Odd p2)
    (he1 : ¬ 2 ∣ n.factorization p1) (he2 : ¬ 2 ∣ n.factorization p2) :
    4 ∣ ∑ d ∈ n.divisors, d := by
  set a1 := n.factorization p1
  set a2 := n.factorization p2
  have h2p1 : 2 ∣ sigma 1 (p1 ^ a1) := by
    have hk : a1 = 2 * (a1 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp1 ho1
  have h2p2 : 2 ∣ sigma 1 (p2 ^ a2) := by
    have hk : a2 = 2 * (a2 / 2) + 1 := by omega
    exact hk ▸ sigma_prime_pow_even_of_odd_exp hp2 ho2
  have hcop12 : Nat.Coprime (p1 ^ a1) (p2 ^ a2) :=
    ((Nat.coprime_primes hp1 hp2).mpr hne).pow _ _
  have hdvd12 : p1 ^ a1 * p2 ^ a2 ∣ n :=
    hcop12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n p1) (Nat.ordProj_dvd n p2)
  set rem := n / (p1 ^ a1 * p2 ^ a2)
  have hmul : p1 ^ a1 * p2 ^ a2 * rem = n :=
    Nat.mul_div_cancel' hdvd12
  have hcop_rem : Nat.Coprime (p1 ^ a1 * p2 ^ a2) rem := by
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      apply hp1.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p1 ^ (a1 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p1 ^ a1 * p1 ∣ p1 ^ a1 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_right _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp1 hn0).mp hpow
      omega
    · apply Nat.Coprime.pow_left
      apply hp2.coprime_iff_not_dvd.mpr
      intro hdiv
      have hpow : p2 ^ (a2 + 1) ∣ n := by
        rw [pow_succ, ← hmul]
        calc p2 ^ a2 * p2 ∣ p2 ^ a2 * rem := mul_dvd_mul_left _ hdiv
          _ ∣ (p1 ^ a1 * p2 ^ a2) * rem := mul_dvd_mul_right (dvd_mul_left _ _) _
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp2 hn0).mp hpow
      omega
  have hsn : sigma 1 n = sigma 1 (p1 ^ a1) * sigma 1 (p2 ^ a2) * sigma 1 rem := by
    conv_lhs => rw [← hmul]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rem,
      isMultiplicative_sigma.map_mul_of_coprime hcop12]
  rw [← sigma_one_apply, hsn]
  exact (mul_dvd_mul h2p1 h2p2).trans (dvd_mul_right _ _)


lemma list_prod_sq : ∀ (l : List ℕ), l.prod ^ 2 = (l.map (fun p => p ^ 2)).prod
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, ← list_prod_sq as]
    ring

lemma mem_erase_ne_of_nodup {a x : ℕ} : ∀ {l : List ℕ}, l.Nodup → x ∈ l.erase a → x ≠ a
  | [], _, hx => by simp at hx
  | b :: bs, hnd, hx => by
    obtain ⟨hnb, hnd'⟩ := List.nodup_cons.mp hnd
    by_cases hba : b = a
    · subst hba
      simp only [List.erase_cons_head] at hx
      intro hxa; subst hxa; exact hnb hx
    · rw [List.erase_cons_tail (by simp [hba])] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hba
      · exact mem_erase_ne_of_nodup hnd' hx'

lemma pow_prod_at_least_square {l : List ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ l, 0 < p ∧ 2 ≤ f p) :
    l.prod ^ 2 ≤ (l.map fun p ↦ p ^ f p).prod := by
  rw [list_prod_sq]
  induction l with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    obtain ⟨hp, hf⟩ := h p (by simp)
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp hf) (ih (fun x hx ↦ h x (by simp [hx])))

lemma two_odd_exponents {n : ℕ} {ps : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n 1 5 ps f) (hlen : ps.length = 11) (hlim : n < LIMIT)
    (ht : validTail 5 primeTable) :
    ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ ¬ 2 ∣ f p ∧ ¬ 2 ∣ f q := by
  have hnone (r : ℕ) (hr : r ∈ ps) (hall : ∀ p ∈ ps, p ≠ r → 2 ∣ f p) : False := by
    let rs := ps.erase r
    have hrl : rs.length = 10 := by rw [List.length_erase_of_mem hr, hlen]
    have hsub : List.Sublist rs ps := List.erase_sublist
    have hrs : ∀ p ∈ rs, p.Prime ∧ Odd p ∧ 5 ≤ p :=
      fun p hp ↦ ⟨(h.primes p (hsub.subset hp)).1, (h.primes p (hsub.subset hp)).2.1,
        (h.primes p (hsub.subset hp)).2.2.1⟩
    have hprod := prod_le_of_forall2 (lowerPrimes_le ht (h.ordered.sublist hsub) hrs)
    rw [hrl] at hprod
    have hmin : LIMIT ≤ (lowerPrimes 5 10 primeTable).prod ^ 2 := by decide
    have hsq : rs.prod ^ 2 ≤ (rs.map fun p ↦ p ^ f p).prod := by
      apply pow_prod_at_least_square
      intro p hp
      have had := h.primes p (hsub.subset hp)
      have hne := mem_erase_ne_of_nodup (h.ordered.imp Nat.ne_of_lt) hp
      obtain ⟨a, ha⟩ := hall p (hsub.subset hp) hne
      exact ⟨had.1.pos, by have := had.2.2.2; omega⟩
    have hle : (rs.map fun p ↦ p ^ f p).prod ≤ (ps.map fun p ↦ p ^ f p).prod :=
      (hsub.map _).prod_le_prod' fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact pow_pos (h.primes p hp).1.pos _
    have hn : (ps.map fun p ↦ p ^ f p).prod = n := by simpa using h.split.symm
    exact (not_lt_of_ge (hmin.trans
      ((Nat.pow_le_pow_left hprod 2).trans (hsq.trans (hle.trans_eq hn))))) hlim
  by_cases ho : ∃ p ∈ ps, ¬ 2 ∣ f p
  · obtain ⟨p, hp, hpo⟩ := ho
    by_contra! hh
    apply hnone p hp
    intro q hq hne
    exact hh p hp q hq hne.symm hpo
  · push Not at ho
    have hh : ps ≠ [] := by intro hnil; simp [hnil] at hlen
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil ps hh
    exact (hnone p hp (fun q hq _ ↦ ho q hq)).elim

structure Seed where
  value : ℕ
  sig : ℕ
  lo : ℕ
  factors : List (ℕ × ℕ)

inductive SeedTree where
  | one (row : Seed)
  | split (pivot : ℕ) (left right : SeedTree)

def SeedTree.lookup (w : ℕ) : SeedTree → Option Seed
  | .one row => if row.value = w then some row else none
  | .split pivot left right =>
    if w < pivot then left.lookup w else right.lookup w

def SeedTree.rows : SeedTree → List Seed
  | .one row => [row]
  | .split _ left right => left.rows ++ right.rows

lemma SeedTree.lookup_mem {w : ℕ} {tree : SeedTree} {row : Seed}
    (h : tree.lookup w = some row) : row ∈ tree.rows := by
  induction tree with
  | one r =>
    by_cases heq : r.value = w
    · simp [SeedTree.lookup, heq] at h
      subst r
      simp [SeedTree.rows]
    · simp [SeedTree.lookup, heq] at h
  | split k a b ia ib =>
    by_cases hk : w < k
    · simp only [SeedTree.lookup, if_pos hk] at h
      exact List.mem_append_left _ (ia h)
    · simp only [SeedTree.lookup, if_neg hk] at h
      exact List.mem_append_right _ (ib h)

def lookupSeed (w : ℕ) : List SeedTree → Option Seed
  | [] => none
  | t :: ts => (t.lookup w).orElse (fun _ ↦ lookupSeed w ts)

lemma lookupSeed_mem {w : ℕ} {ts : List SeedTree} {r : Seed}
    (h : lookupSeed w ts = some r) : r ∈ ts.flatMap SeedTree.rows := by
  induction ts with
  | nil => simp [lookupSeed] at h
  | cons t ts ih =>
    cases hopt : t.lookup w with
    | none =>
      simp only [lookupSeed, hopt, Option.orElse_none] at h
      exact List.mem_append_right _ (ih h)
    | some r' =>
      simp only [lookupSeed, hopt, Option.orElse_some, Option.some.injEq] at h
      subst r'
      exact List.mem_append_left _ (SeedTree.lookup_mem hopt)

def certifyPrefix (seeds : List SeedTree) : ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | k + 1, lo, ps, w, s =>
    if k = 7 then
      match lookupSeed w seeds with
      | none => false
      | some row => decide (row.value = w ∧ row.lo = lo ∧ row.sig = s)
    else checkChoices k w s (fun p ts _ v t ↦ certifyPrefix seeds k (p + 2) ts v t) lo ps

lemma certifyPrefix_capture {seeds : List SeedTree}
    {n w lo : ℕ} {ps rs : List ℕ} {f : ℕ → ℕ}
    (h : Candidate n w lo rs f) (ht : validTail lo ps)
    (h8 : 8 ≤ rs.length) (ha : n.Abundant) (hlim : n < LIMIT)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hcheck : certifyPrefix seeds rs.length lo ps w (sigma 1 w) = true) :
    ∃ row ∈ seeds.flatMap SeedTree.rows, ∃ qs : List ℕ,
      qs.length = 8 ∧ Candidate n row.value row.lo qs f ∧
      row.sig = sigma 1 row.value ∧ Odd row.lo ∧ 5 ≤ row.lo := by
  induction rs generalizing w lo ps with
  | nil => simp at h8
  | cons p rs ih =>
    by_cases h7 : rs.length = 7
    · have hrow :
          (match lookupSeed w seeds with
           | none => false
           | some row => decide (row.value = w ∧ row.lo = lo ∧ row.sig = sigma 1 w)) = true := by
        simpa [certifyPrefix, h7] using hcheck
      cases hlookup : lookupSeed w seeds with
      | none => simp [hlookup] at hrow
      | some row =>
        simp only [hlookup, decide_eq_true_eq] at hrow
        obtain ⟨hw, hlo, hs⟩ := hrow
        refine ⟨row, lookupSeed_mem hlookup, p :: rs, by simp [h7], ?_, ?_, ?_, ?_⟩
        · simpa only [hw, hlo] using h
        · rwa [hw]
        · rw [hlo]; exact ht.2.1
        · rw [hlo]; exact ht.1
    · have hroom : checkChoices rs.length w (sigma 1 w)
          (fun p ts _ v t ↦ certifyPrefix seeds rs.length (p + 2) ts v t) lo ps = true := by
        simpa [certifyPrefix, h7] using hcheck
      have h8' : 8 ≤ rs.length := by simp at h8; omega
      have hr : rs ≠ [] := by intro hh; simp [hh] at h8'
      obtain ⟨ts, ht', hc⟩ := checkChoices_choose h ht hr ha hlim hprim hroom
      exact ih h.advance ht' h8' hc

def truncatePrimes (lo : ℕ) : List ℕ → List ℕ
  | [] => []
  | p :: ps => if p < lo then truncatePrimes lo ps else p :: ps

lemma truncatePrimes_valid {lo base : ℕ} {ps : List ℕ} (ht : validTail base ps)
    (hb : base ≤ lo) (ho : Odd lo) : validTail lo (truncatePrimes lo ps) := by
  induction ps generalizing base with
  | nil =>
    refine ⟨ht.1.trans hb, ho, .nil, by simp [truncatePrimes], ?_⟩
    intro q hq hqo hqlo hcap
    exact ht.2.2.2.2 q hq hqo (hb.trans hqlo) hcap
  | cons p ps ih =>
    by_cases hpl : p < lo
    · have hpo := (ht.2.2.2.1 p (by simp)).2.2
      have hpl2 : p + 2 ≤ lo := by
        obtain ⟨a, ha⟩ := hpo
        obtain ⟨b, hb'⟩ := ho
        omega
      simpa [truncatePrimes, hpl] using ih (validTail_next ht) hpl2
    · have hlep := not_lt.mp hpl
      simp only [truncatePrimes, if_neg hpl]
      refine ⟨ht.1.trans hb, ho, ht.2.2.1, ?_, ?_⟩
      · intro q hq
        obtain ⟨_, hcap, hqo⟩ := ht.2.2.2.1 q hq
        refine ⟨hlep.trans ?_, hcap, hqo⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact ((List.pairwise_cons.mp ht.2.2.1).1 q hq).le
      · intro q hq hqo hl hcap
        exact ht.2.2.2.2 q hq hqo (hb.trans hl) hcap

def verifiesSeedLarge (row : Seed) : Bool :=
  checkBaseSearch 8 row.lo (truncatePrimes row.lo primeTable) row.value row.sig row.factors

def verifiesSeedSmall (row : Seed) : Bool :=
  checkSmall (row.value / 2 % shardCount) 8 row.lo (truncatePrimes row.lo primeTable)
    row.value row.sig row.factors excesses

theorem main_proof {seeds : List SeedTree}
    (hfront : certifyPrefix seeds 11 5 primeTable 1 1 = true)
    (hsmall : ∀ row ∈ seeds.flatMap SeedTree.rows, verifiesSeedSmall row = true)
    (hlarge : ∀ row ∈ seeds.flatMap SeedTree.rows, verifiesSeedLarge row = true)
    (hchain : primeChain 5 primeTable = true) :
    ∀ n < LIMIT, Odd n → n.Abundant →
      (∀ d ∈ n.properDivisors, d.Deficient) → ¬ 3 ∣ n →
      n.primeFactors.card = 11 → n.Pseudoperfect := by
  intro n hnlim ho ha hprim h3 hcard
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hfs : ∀ p ∈ n.primeFactors, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := by
      rcases hpr.eq_two_or_odd with htwo | hodd
      · exfalso
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (htwo ▸ hd))
      · exact Nat.odd_iff.mpr hodd
    have hp3 : p ≠ 3 := fun he ↦ h3 (he ▸ hd)
    refine ⟨hpr, hpodd, ?_, (hpr.dvd_iff_one_le_factorization hn0).mp hd⟩
    obtain ⟨i, hi⟩ := hpodd
    have := hpr.two_le
    omega
  let ps := n.primeFactors.sort (· ≤ ·)
  have hpsl : ps.length = 11 := by rw [Finset.length_sort, hcard]
  have hnd : ps.Nodup := Finset.sort_nodup _ _
  have hps : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := fun p ↦ Finset.mem_sort (a := p) _
  have hpw : ps.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and hnd).imp (fun {a b} h ↦ lt_of_le_of_ne h.1 h.2)
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  have hfin : ps.toFinset = n.primeFactors := by
    ext p
    simp only [List.mem_toFinset, hps]
  rw [Finsupp.prod, Nat.support_factorization, ← hfin,
    ← prod_map_eq_finset_prod_of_nodup hnd] at hfac
  have hc : Candidate n 1 5 ps n.factorization := by
    refine ⟨by decide, hpw, fun p hp ↦ hfs p ((hps p).mp hp), ?_, ?_⟩
    · intro p hp
      exact (hfs p ((hps p).mp hp)).1.not_dvd_one
    · simpa only [one_mul] using hfac.symm
  have hp7 : ∃ p ∈ n.primeFactors, 7 ≤ p := by
    by_contra! hh
    have hsub : n.primeFactors ⊆ ({5} : Finset ℕ) := by
      intro p hp
      have ht := hfs p hp
      obtain ⟨i, hi⟩ := ht.2.1
      have := hh p hp
      have := ht.2.2.1
      simpa using (show p = 5 by omega)
    have hfin' := Finset.card_le_card hsub
    simp [hcard] at hfin'
  obtain ⟨p, hp, hp7⟩ := hp7
  have hhi := excess_lt_of_big_prime hn0 (Nat.prime_of_mem_primeFactors hp) hp7
    (Nat.dvd_of_mem_primeFactors hp) hprim
  have ht := primeChain_sound (by decide) (by decide : Odd 5) hchain
  have hs1 : sigma 1 1 = 1 := isMultiplicative_sigma.map_one
  have hsa : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have hgo : certifyPrefix seeds ps.length 5 primeTable 1 (sigma 1 1) = true := by
    simpa only [hpsl, hs1] using hfront
  obtain ⟨row, hm, qs, h8, hq, hs, hlo, hlo5⟩ :=
    certifyPrefix_capture hc ht (by omega) ha hnlim hprim hgo
  have htail := truncatePrimes_valid ht hlo5 hlo
  by_cases hlow : threshold ≤ sigma 1 n - 2 * n
  · apply checkSearch_large_sound hq htail (by omega) ha hnlim hprim hlow hhi
      (factors := row.factors)
    simpa only [verifiesSeedLarge, h8, hs] using hlarge row hm
  · obtain ⟨p, hp, q, hpq', hpq, hpodd, hqodd⟩ := two_odd_exponents hc hpsl hnlim ht
    have h4 := four_dvd_sigma_of_two_odd_exps hn0
      (hc.primes p hp).1 (hc.primes q hpq').1 hpq (hc.primes p hp).2.1 (hc.primes q hpq').2.1
      hpodd hqodd
    rw [← sigma_one_apply] at h4
    have hmod : (sigma 1 n - 2 * n) % 4 = 2 := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hsh : shardKey row.value qs n.factorization = row.value / 2 % shardCount := by
      simp [shardKey, h8]
    have hrun := hsmall row hm
    rw [verifiesSeedSmall, hs, ← h8] at hrun
    exact checkSmall_sound hq htail (by intro he; simp [he] at h8) ha hnlim hprim
      (E := sigma 1 n - 2 * n) (by omega) (by omega) (excesses_mem (by omega) hmod)
      (Or.inr hsh) hrun

def seedGroup00 : SeedTree :=
  .one ⟨1925, 2976, 13, [(11, 1), (7, 1), (5, 2)]⟩

def seedGroup01 : SeedTree :=
  .one ⟨385, 576, 13, [(11, 1), (7, 1), (5, 1)]⟩

def seedGroup02 : SeedTree :=
  .one ⟨18865, 28800, 13, [(11, 1), (7, 3), (5, 1)]⟩

def seedGroup03 : SeedTree :=
  .split 91109375
    (.one ⟨13475, 21204, 13, [(11, 1), (7, 2), (5, 2)]⟩)
    (.split 594790625
      (.one ⟨91109375, 140623200, 19, [(17, 1), (7, 3), (5, 6)]⟩)
      (.one ⟨594790625, 880685820, 15, [(13, 1), (11, 4), (5, 5)]⟩))

def seedGroup04 : SeedTree :=
  .split 752303125
    (.split 248828125
      (.split 13015625
        (.one ⟨9625, 14976, 13, [(11, 1), (7, 1), (5, 3)]⟩)
        (.one ⟨13015625, 20038806, 19, [(17, 1), (7, 2), (5, 6)]⟩))
      (.split 636767495
        (.one ⟨248828125, 389648238, 15, [(13, 1), (7, 2), (5, 8)]⟩)
        (.one ⟨636767495, 965361600, 15, [(13, 5), (7, 3), (5, 1)]⟩)))
    (.split 1019046875
      (.split 986437375
        (.one ⟨752303125, 1162191240, 19, [(17, 3), (7, 2), (5, 5)]⟩)
        (.one ⟨986437375, 1575271152, 13, [(11, 5), (7, 2), (5, 3)]⟩))
      (.split 1308539375
        (.one ⟨1019046875, 1629822888, 13, [(11, 3), (7, 2), (5, 6)]⟩)
        (.split 4394130125
          (.one ⟨1308539375, 1937023704, 15, [(13, 1), (11, 5), (5, 4)]⟩)
          (.one ⟨4394130125, 7037176380, 13, [(11, 4), (7, 4), (5, 3)]⟩))))

def seedGroup05 : SeedTree :=
  .split 191179625
    (.split 67283125
      (.split 9953125
        (.one ⟨2695, 4104, 13, [(11, 1), (7, 2), (5, 1)]⟩)
        (.one ⟨9953125, 15585738, 15, [(13, 1), (7, 2), (5, 6)]⟩))
      (.split 140586875
        (.one ⟨67283125, 105950460, 15, [(13, 3), (7, 2), (5, 4)]⟩)
        (.one ⟨140586875, 209239272, 15, [(13, 2), (11, 3), (5, 4)]⟩)))
    (.split 659374625
      (.split 433680625
        (.one ⟨191179625, 299769288, 15, [(13, 1), (7, 6), (5, 3)]⟩)
        (.one ⟨433680625, 671587367, 19, [(17, 2), (7, 4), (5, 4)]⟩))
      (.split 1182568205
        (.one ⟨659374625, 1039955280, 15, [(13, 3), (7, 4), (5, 3)]⟩)
        (.split 2063359375
          (.one ⟨1182568205, 1788332706, 15, [(13, 6), (7, 2), (5, 1)]⟩)
          (.one ⟨2063359375, 3282413472, 13, [(11, 1), (7, 4), (5, 7)]⟩))))

def seedGroup06 : SeedTree :=
  .split 71009575
    (.split 4915625
      (.split 999635
        (.one ⟨46585, 70272, 13, [(11, 3), (7, 1), (5, 1)]⟩)
        (.one ⟨999635, 1485168, 15, [(13, 4), (7, 1), (5, 1)]⟩))
      (.split 34987225
        (.one ⟨4915625, 7272972, 15, [(13, 1), (11, 2), (5, 5)]⟩)
        (.split 35546875
          (.one ⟨34987225, 54672747, 15, [(13, 4), (7, 2), (5, 2)]⟩)
          (.one ⟨35546875, 54687472, 15, [(13, 1), (7, 1), (5, 8)]⟩))))
    (.split 342874805
      (.split 161767375
        (.one ⟨71009575, 111236184, 15, [(13, 2), (7, 5), (5, 2)]⟩)
        (.split 270359375
          (.one ⟨161767375, 256945104, 13, [(11, 1), (7, 6), (5, 3)]⟩)
          (.one ⟨270359375, 400307376, 15, [(13, 1), (11, 3), (5, 6)]⟩)))
      (.split 1550115875
        (.one ⟨342874805, 519994446, 15, [(13, 4), (7, 4), (5, 1)]⟩)
        (.split 1775239375
          (.one ⟨1550115875, 2431998816, 13, [(11, 6), (7, 1), (5, 3)]⟩)
          (.one ⟨1775239375, 2802434184, 15, [(13, 2), (7, 5), (5, 4)]⟩))))

def seedGroup07 : SeedTree :=
  .split 330859375
    (.split 54071875
      (.split 1770125
        (.one ⟨232925, 363072, 13, [(11, 3), (7, 1), (5, 2)]⟩)
        (.split 18484375
          (.one ⟨1770125, 2729844, 19, [(17, 2), (7, 2), (5, 3)]⟩)
          (.one ⟨18484375, 28593384, 15, [(13, 2), (7, 1), (5, 6)]⟩)))
      (.split 129390625
        (.one ⟨54071875, 80057376, 15, [(13, 1), (11, 3), (5, 5)]⟩)
        (.split 261707875
          (.one ⟨129390625, 203727861, 15, [(13, 2), (7, 2), (5, 6)]⟩)
          (.one ⟨261707875, 386908704, 15, [(13, 1), (11, 5), (5, 3)]⟩))))
    (.split 2170162225
      (.split 462109375
        (.one ⟨330859375, 519530984, 13, [(11, 2), (7, 1), (5, 8)]⟩)
        (.split 607152875
          (.one ⟨462109375, 714843384, 15, [(13, 2), (7, 1), (5, 8)]⟩)
          (.one ⟨607152875, 939066336, 19, [(17, 2), (7, 5), (5, 3)]⟩)))
      (.split 4774356895
        (.one ⟨2170162225, 3443382939, 13, [(11, 6), (7, 2), (5, 2)]⟩)
        (.split 6151782175
          (.one ⟨4774356895, 7331073696, 13, [(11, 7), (7, 2), (5, 1)]⟩)
          (.one ⟨6151782175, 9789392040, 13, [(11, 4), (7, 5), (5, 2)]⟩))))

def seedGroup08 : SeedTree :=
  .split 90966785
    (.split 2603125
      (.split 660275
        (.one ⟨56875, 87472, 15, [(13, 1), (7, 1), (5, 4)]⟩)
        (.split 1092455
          (.one ⟨660275, 1041972, 13, [(11, 1), (7, 4), (5, 2)]⟩)
          (.one ⟨1092455, 1647072, 15, [(13, 1), (7, 5), (5, 1)]⟩)))
      (.split 12390875
        (.one ⟨2603125, 4007556, 19, [(17, 1), (7, 2), (5, 5)]⟩)
        (.split 24990875
          (.one ⟨12390875, 19156800, 19, [(17, 2), (7, 3), (5, 3)]⟩)
          (.one ⟨24990875, 38614368, 15, [(13, 4), (7, 1), (5, 3)]⟩))))
    (.split 637765625
      (.split 309291125
        (.one ⟨90966785, 137564028, 15, [(13, 5), (7, 2), (5, 1)]⟩)
        (.split 355888225
          (.one ⟨309291125, 459765540, 15, [(13, 2), (11, 4), (5, 3)]⟩)
          (.one ⟨355888225, 565910611, 13, [(11, 2), (7, 6), (5, 2)]⟩)))
      (.split 751953125
        (.one ⟨637765625, 984713958, 19, [(17, 1), (7, 4), (5, 6)]⟩)
        (.split 888671875
          (.one ⟨751953125, 1171874976, 13, [(11, 1), (7, 1), (5, 10)]⟩)
          (.one ⟨888671875, 1367187472, 15, [(13, 1), (7, 1), (5, 10)]⟩))))

def seedGroup09 : SeedTree :=
  .split 150390625
    (.split 89676125
      (.split 8850625
        (.one ⟨132055, 201672, 13, [(11, 1), (7, 4), (5, 1)]⟩)
        (.one ⟨8850625, 13666719, 19, [(17, 2), (7, 2), (5, 4)]⟩))
      (.split 99413405
        (.one ⟨89676125, 143205660, 13, [(11, 4), (7, 2), (5, 3)]⟩)
        (.split 145578125
          (.one ⟨99413405, 150708186, 15, [(13, 2), (7, 6), (5, 1)]⟩)
          (.one ⟨145578125, 228747072, 13, [(11, 3), (7, 1), (5, 6)]⟩))))
    (.split 878826025
      (.split 166148125
        (.one ⟨150390625, 234374976, 13, [(11, 1), (7, 1), (5, 9)]⟩)
        (.split 448380625
          (.one ⟨166148125, 247217740, 15, [(13, 3), (11, 2), (5, 4)]⟩)
          (.one ⟨448380625, 716946285, 13, [(11, 4), (7, 2), (5, 4)]⟩)))
      (.split 1827629375
        (.one ⟨878826025, 1398413255, 13, [(11, 4), (7, 4), (5, 2)]⟩)
        (.split 2159925625
          (.one ⟨1827629375, 2721253920, 15, [(13, 3), (11, 3), (5, 4)]⟩)
          (.one ⟨2159925625, 3213934493, 15, [(13, 4), (11, 2), (5, 4)]⟩))))

def seedGroup10 : SeedTree :=
  .split 61954375
    (.split 14201915
      (.split 2786875
        (.one ⟨67375, 106704, 13, [(11, 1), (7, 2), (5, 3)]⟩)
        (.split 6997445
          (.one ⟨2786875, 4373600, 15, [(13, 1), (7, 3), (5, 4)]⟩)
          (.one ⟨6997445, 10581822, 15, [(13, 4), (7, 2), (5, 1)]⟩)))
      (.split 28183925
        (.one ⟨14201915, 21529584, 15, [(13, 2), (7, 5), (5, 1)]⟩)
        (.split 48059375
          (.one ⟨28183925, 43934688, 13, [(11, 5), (7, 1), (5, 2)]⟩)
          (.one ⟨48059375, 74370240, 15, [(13, 3), (7, 1), (5, 5)]⟩))))
    (.split 210546875
      (.split 64976275
        (.one ⟨61954375, 95906800, 19, [(17, 2), (7, 3), (5, 4)]⟩)
        (.split 125546575
          (.one ⟨64976275, 99754032, 15, [(13, 5), (7, 1), (5, 2)]⟩)
          (.one ⟨125546575, 199702000, 13, [(11, 4), (7, 3), (5, 2)]⟩)))
      (.split 431985125
        (.split 294902825
          (.one ⟨210546875, 333984204, 13, [(11, 1), (7, 2), (5, 8)]⟩)
          (.one ⟨294902825, 453257820, 19, [(17, 3), (7, 4), (5, 2)]⟩))
        (.split 5263671875
          (.one ⟨431985125, 641963868, 15, [(13, 4), (11, 2), (5, 3)]⟩)
          (.one ⟨5263671875, 8349609204, 13, [(11, 1), (7, 2), (5, 10)]⟩))))

def seedGroup11 : SeedTree :=
  .split 82534375
    (.split 30092125
      (.split 1203125
        (.one ⟨41405, 62586, 15, [(13, 2), (7, 2), (5, 1)]⟩)
        (.split 16506875
          (.one ⟨1203125, 1874976, 13, [(11, 1), (7, 1), (5, 6)]⟩)
          (.one ⟨16506875, 26250972, 13, [(11, 1), (7, 4), (5, 4)]⟩)))
      (.split 45294865
        (.one ⟨30092125, 46416240, 19, [(17, 3), (7, 2), (5, 3)]⟩)
        (.split 65078125
          (.one ⟨45294865, 69177600, 13, [(11, 1), (7, 7), (5, 1)]⟩)
          (.one ⟨65078125, 100195056, 19, [(17, 1), (7, 2), (5, 7)]⟩))))
    (.split 830740625
      (.split 399466375
        (.one ⟨82534375, 131288472, 13, [(11, 1), (7, 4), (5, 5)]⟩)
        (.split 695893835
          (.one ⟨399466375, 639703584, 13, [(11, 3), (7, 4), (5, 3)]⟩)
          (.one ⟨695893835, 1054958400, 15, [(13, 2), (7, 7), (5, 1)]⟩)))
      (.split 1268028125
        (.split 907878125
          (.one ⟨830740625, 1236405240, 15, [(13, 3), (11, 2), (5, 5)]⟩)
          (.one ⟨907878125, 1455113898, 13, [(11, 2), (7, 4), (5, 5)]⟩))
        (.split 1473828125
          (.one ⟨1268028125, 2002149198, 15, [(13, 2), (7, 4), (5, 5)]⟩)
          (.one ⟨1473828125, 2343748800, 13, [(11, 1), (7, 3), (5, 8)]⟩))))

def seedGroup12 : SeedTree :=
  .split 178574375
    (.split 5187875
      (.split 3301375
        (.one ⟨538265, 813960, 15, [(13, 3), (7, 2), (5, 1)]⟩)
        (.split 5102125
          (.one ⟨3301375, 5243472, 13, [(11, 1), (7, 4), (5, 3)]⟩)
          (.one ⟨5102125, 7865208, 19, [(17, 1), (7, 4), (5, 3)]⟩)))
      (.split 97540625
        (.split 39457495
          (.one ⟨5187875, 8299200, 13, [(11, 2), (7, 3), (5, 3)]⟩)
          (.one ⟨39457495, 60587352, 13, [(11, 5), (7, 2), (5, 1)]⟩))
        (.split 121430575
          (.one ⟨97540625, 153169884, 15, [(13, 1), (7, 4), (5, 5)]⟩)
          (.one ⟨121430575, 186609336, 19, [(17, 2), (7, 5), (5, 2)]⟩))))
    (.split 294765625
      (.split 203809375
        (.one ⟨178574375, 275649264, 19, [(17, 1), (7, 5), (5, 4)]⟩)
        (.split 221265625
          (.one ⟨203809375, 325947888, 13, [(11, 3), (7, 2), (5, 5)]⟩)
          (.one ⟨221265625, 341772969, 19, [(17, 2), (7, 2), (5, 6)]⟩)))
      (.split 704598125
        (.split 317064055
          (.one ⟨294765625, 468748800, 13, [(11, 1), (7, 3), (5, 7)]⟩)
          (.one ⟨317064055, 484243272, 13, [(11, 1), (7, 8), (5, 1)]⟩))
        (.split 5480678665
          (.one ⟨704598125, 1106870688, 13, [(11, 5), (7, 1), (5, 4)]⟩)
          (.one ⟨5480678665, 8439667200, 13, [(11, 3), (7, 7), (5, 1)]⟩))))

def seedGroup13 : SeedTree :=
  .split 184624895
    (.split 11413325
      (.split 7245875
        (.one ⟨21175, 32984, 13, [(11, 2), (7, 1), (5, 2)]⟩)
        (.split 10144225
          (.one ⟨7245875, 11419200, 15, [(13, 2), (7, 3), (5, 3)]⟩)
          (.one ⟨10144225, 15890073, 15, [(13, 2), (7, 4), (5, 2)]⟩)))
      (.split 127553125
        (.split 18221875
          (.one ⟨11413325, 18153600, 13, [(11, 3), (7, 3), (5, 2)]⟩)
          (.one ⟨18221875, 28123200, 19, [(17, 1), (7, 3), (5, 5)]⟩))
        (.split 175765205
          (.one ⟨127553125, 196932708, 19, [(17, 1), (7, 4), (5, 5)]⟩)
          (.one ⟨175765205, 270660630, 13, [(11, 4), (7, 4), (5, 1)]⟩))))
    (.split 497067025
      (.split 285333125
        (.one ⟨184624895, 280002240, 15, [(13, 3), (7, 5), (5, 1)]⟩)
        (.split 470981875
          (.one ⟨285333125, 457353600, 13, [(11, 3), (7, 3), (5, 4)]⟩)
          (.one ⟨470981875, 743512000, 15, [(13, 3), (7, 3), (5, 4)]⟩)))
      (.split 614453125
        (.split 498243515
          (.one ⟨497067025, 778658961, 15, [(13, 2), (7, 6), (5, 2)]⟩)
          (.one ⟨498243515, 766718400, 13, [(11, 2), (7, 7), (5, 1)]⟩))
        (.split 1682078125
          (.one ⟨614453125, 909179222, 15, [(13, 1), (11, 2), (5, 8)]⟩)
          (.one ⟨1682078125, 2649575460, 15, [(13, 3), (7, 2), (5, 6)]⟩))))

def seedGroup14 : SeedTree :=
  .split 253605625
    (.split 28117375
      (.split 5175625
        (.one ⟨1630475, 2586888, 13, [(11, 3), (7, 2), (5, 2)]⟩)
        (.split 5823125
          (.one ⟨5175625, 8146611, 15, [(13, 2), (7, 2), (5, 4)]⟩)
          (.one ⟨5823125, 9147072, 13, [(11, 3), (7, 1), (5, 4)]⟩)))
      (.split 118958125
        (.split 71177645
          (.one ⟨28117375, 41794272, 15, [(13, 2), (11, 3), (5, 3)]⟩)
          (.one ⟨71177645, 109531086, 13, [(11, 2), (7, 6), (5, 1)]⟩))
        (.split 124954375
          (.one ⟨118958125, 176092070, 15, [(13, 1), (11, 4), (5, 4)]⟩)
          (.one ⟨124954375, 193319368, 15, [(13, 4), (7, 1), (5, 4)]⟩))))
    (.split 682784375
      (.split 412671875
        (.one ⟨253605625, 400327323, 15, [(13, 2), (7, 4), (5, 4)]⟩)
        (.split 682050985
          (.one ⟨412671875, 656475972, 13, [(11, 1), (7, 4), (5, 6)]⟩)
          (.one ⟨682050985, 1028922624, 13, [(11, 7), (7, 1), (5, 1)]⟩)))
      (.split 3242421875
        (.split 1244140625
          (.one ⟨682784375, 1072243872, 15, [(13, 1), (7, 5), (5, 5)]⟩)
          (.one ⟨1244140625, 1948241988, 15, [(13, 1), (7, 2), (5, 9)]⟩))
        (.split 3759765625
          (.one ⟨3242421875, 5195299200, 13, [(11, 2), (7, 3), (5, 7)]⟩)
          (.one ⟨3759765625, 5859374976, 13, [(11, 1), (7, 1), (5, 11)]⟩))))

def seedGroup15 : SeedTree :=
  .split 50721125
    (.split 5636785
      (.split 240625
        (.one ⟨11375, 17472, 15, [(13, 1), (7, 1), (5, 3)]⟩)
        (.split 289835
          (.one ⟨240625, 374976, 13, [(11, 1), (7, 1), (5, 5)]⟩)
          (.one ⟨289835, 439200, 15, [(13, 2), (7, 3), (5, 1)]⟩)))
      (.split 23791625
        (.split 10814375
          (.one ⟨5636785, 8503488, 13, [(11, 5), (7, 1), (5, 1)]⟩)
          (.one ⟨10814375, 16007376, 15, [(13, 1), (11, 3), (5, 4)]⟩))
        (.split 29115625
          (.one ⟨23791625, 35173320, 15, [(13, 1), (11, 4), (5, 3)]⟩)
          (.one ⟨29115625, 45747072, 13, [(11, 3), (7, 1), (5, 5)]⟩))))
    (.split 454833925
      (.split 181146875
        (.one ⟨50721125, 79962948, 15, [(13, 2), (7, 4), (5, 3)]⟩)
        (.split 276202465
          (.one ⟨181146875, 285919200, 15, [(13, 2), (7, 3), (5, 5)]⟩)
          (.one ⟨276202465, 425174400, 13, [(11, 5), (7, 3), (5, 1)]⟩)))
      (.split 923124475
        (.split 463203125
          (.one ⟨454833925, 710747478, 15, [(13, 5), (7, 2), (5, 2)]⟩)
          (.one ⟨463203125, 740330136, 13, [(11, 2), (7, 2), (5, 7)]⟩))
        (.split 1741796875
          (.one ⟨923124475, 1446678240, 15, [(13, 3), (7, 5), (5, 2)]⟩)
          (.one ⟨1741796875, 2734373600, 15, [(13, 1), (7, 3), (5, 8)]⟩))))

def seedGroup16 : SeedTree :=
  .split 319515625
    (.split 25510625
      (.split 207025
        (.one ⟨148225, 235011, 13, [(11, 2), (7, 2), (5, 2)]⟩)
        (.split 2358125
          (.one ⟨207025, 323361, 15, [(13, 2), (7, 2), (5, 2)]⟩)
          (.one ⟨2358125, 3748800, 13, [(11, 1), (7, 3), (5, 4)]⟩)))
      (.split 94196375
        (.split 58953125
          (.one ⟨25510625, 39376458, 19, [(17, 1), (7, 4), (5, 4)]⟩)
          (.one ⟨58953125, 93748800, 13, [(11, 1), (7, 3), (5, 6)]⟩))
        (.split 140919625
          (.one ⟨94196375, 148512000, 15, [(13, 3), (7, 3), (5, 3)]⟩)
          (.one ⟨140919625, 221090688, 13, [(11, 5), (7, 1), (5, 3)]⟩))))
    (.split 1351796875
      (.split 320271875
        (.one ⟨319515625, 475365009, 15, [(13, 2), (11, 2), (5, 6)]⟩)
        (.split 355047875
          (.one ⟨320271875, 503249040, 13, [(11, 4), (7, 1), (5, 5)]⟩)
          (.one ⟨355047875, 559769184, 15, [(13, 2), (7, 5), (5, 3)]⟩)))
      (.split 4539390625
        (.split 1714374025
          (.one ⟨1351796875, 2001557376, 15, [(13, 1), (11, 3), (5, 7)]⟩)
          (.one ⟨1714374025, 2686637971, 15, [(13, 4), (7, 4), (5, 2)]⟩))
        (.split 7502560835
          (.one ⟨4539390625, 7275942023, 13, [(11, 2), (7, 4), (5, 6)]⟩)
          (.one ⟨7502560835, 11318148912, 13, [(11, 8), (7, 1), (5, 1)]⟩))))

def seedGroup17 : SeedTree :=
  .split 62004635
    (.split 1452605
      (.split 728875
        (.one ⟨384475, 590240, 15, [(13, 3), (7, 1), (5, 2)]⟩)
        (.split 1164625
          (.one ⟨728875, 1123200, 19, [(17, 1), (7, 3), (5, 3)]⟩)
          (.one ⟨1164625, 1827072, 13, [(11, 3), (7, 1), (5, 3)]⟩)))
      (.split 12810875
        (.split 1990625
          (.one ⟨1452605, 2235198, 13, [(11, 2), (7, 4), (5, 1)]⟩)
          (.one ⟨1990625, 3116988, 15, [(13, 1), (7, 2), (5, 5)]⟩))
        (.split 25878125
          (.one ⟨12810875, 20099040, 13, [(11, 4), (7, 1), (5, 3)]⟩)
          (.one ⟨25878125, 40743486, 15, [(13, 2), (7, 2), (5, 5)]⟩))))
    (.split 374712065
      (.split 240296875
        (.one ⟨62004635, 93538416, 13, [(11, 6), (7, 1), (5, 1)]⟩)
        (.split 325390625
          (.one ⟨240296875, 371870240, 15, [(13, 3), (7, 1), (5, 6)]⟩)
          (.one ⟨325390625, 500976306, 19, [(17, 1), (7, 2), (5, 8)]⟩)))
      (.split 955898125
        (.split 844691575
          (.one ⟨374712065, 564950484, 15, [(13, 1), (7, 8), (5, 1)]⟩)
          (.one ⟨844691575, 1296802664, 15, [(13, 6), (7, 1), (5, 2)]⟩))
        (.split 1381012325
          (.one ⟨955898125, 1500768038, 15, [(13, 1), (7, 6), (5, 4)]⟩)
          (.one ⟨1381012325, 2196734400, 13, [(11, 5), (7, 3), (5, 2)]⟩))))

def seedGroup18 : SeedTree :=
  .split 49765625
    (.split 19508125
      (.split 156065
        (.one ⟨48125, 74976, 13, [(11, 1), (7, 1), (5, 4)]⟩)
        (.split 13934375
          (.one ⟨156065, 235284, 15, [(13, 1), (7, 4), (5, 1)]⟩)
          (.one ⟨13934375, 21873600, 15, [(13, 1), (7, 3), (5, 5)]⟩)))
      (.split 30078125
        (.split 24578125
          (.one ⟨19508125, 30626134, 15, [(13, 1), (7, 4), (5, 4)]⟩)
          (.one ⟨24578125, 36366722, 15, [(13, 1), (11, 2), (5, 6)]⟩))
        (.split 40761875
          (.one ⟨30078125, 46874976, 13, [(11, 1), (7, 1), (5, 8)]⟩)
          (.one ⟨40761875, 65172888, 13, [(11, 3), (7, 2), (5, 4)]⟩))))
    (.split 168938315
      (.split 115548125
        (.one ⟨49765625, 77929488, 15, [(13, 1), (7, 2), (5, 7)]⟩)
        (.split 136556875
          (.one ⟨115548125, 183766176, 13, [(11, 1), (7, 5), (5, 4)]⟩)
          (.one ⟨136556875, 214393872, 15, [(13, 1), (7, 5), (5, 4)]⟩)))
      (.split 3138664375
        (.split 2219448385
          (.one ⟨168938315, 250994064, 15, [(13, 6), (7, 1), (5, 1)]⟩)
          (.one ⟨2219448385, 3389702976, 13, [(11, 1), (7, 9), (5, 1)]⟩))
        (.split 7369140625
          (.one ⟨3138664375, 5031202000, 13, [(11, 4), (7, 3), (5, 4)]⟩)
          (.one ⟨7369140625, 11718748800, 13, [(11, 1), (7, 3), (5, 9)]⟩))))

def seedGroup19 : SeedTree :=
  .split 111850585
    (.split 3901625
      (.split 1037575
        (.one ⟨326095, 500688, 13, [(11, 3), (7, 2), (5, 1)]⟩)
        (.split 3644375
          (.one ⟨1037575, 1649200, 13, [(11, 2), (7, 3), (5, 2)]⟩)
          (.one ⟨3644375, 5623200, 19, [(17, 1), (7, 3), (5, 4)]⟩)))
      (.split 36315125
        (.split 11790625
          (.one ⟨3901625, 6117384, 15, [(13, 1), (7, 4), (5, 3)]⟩)
          (.one ⟨11790625, 18748800, 13, [(11, 1), (7, 3), (5, 5)]⟩))
        (.split 69671875
          (.one ⟨36315125, 58115148, 13, [(11, 2), (7, 4), (5, 3)]⟩)
          (.one ⟨69671875, 109373600, 15, [(13, 1), (7, 3), (5, 6)]⟩))))
    (.split 455546875
      (.split 150460625
        (.one ⟨111850585, 172236672, 13, [(11, 3), (7, 5), (5, 1)]⟩)
        (.split 336415625
          (.one ⟨150460625, 232378740, 19, [(17, 3), (7, 2), (5, 4)]⟩)
          (.one ⟨336415625, 529887960, 15, [(13, 3), (7, 2), (5, 5)]⟩)))
      (.split 2196198095
        (.split 1997331875
          (.one ⟨455546875, 703123200, 19, [(17, 1), (7, 3), (5, 7)]⟩)
          (.one ⟨1997331875, 3202618584, 13, [(11, 3), (7, 4), (5, 4)]⟩))
        (.split 3639453125
          (.one ⟨2196198095, 3262922880, 15, [(13, 7), (7, 1), (5, 1)]⟩)
          (.one ⟨3639453125, 5718747072, 13, [(11, 3), (7, 1), (5, 8)]⟩))))

def seedGroup20 : SeedTree :=
  .split 12780625
    (.split 1922375
      (.split 471625
        (.one ⟨15925, 24738, 15, [(13, 1), (7, 2), (5, 2)]⟩)
        (.split 512435
          (.one ⟨471625, 748800, 13, [(11, 1), (7, 3), (5, 3)]⟩)
          (.one ⟨512435, 773040, 13, [(11, 4), (7, 1), (5, 1)]⟩)))
      (.split 3696875
        (.one ⟨1922375, 2970240, 15, [(13, 3), (7, 1), (5, 3)]⟩)
        (.split 10168235
          (.one ⟨3696875, 5718384, 15, [(13, 2), (7, 1), (5, 5)]⟩)
          (.one ⟨10168235, 15647184, 13, [(11, 2), (7, 5), (5, 1)]⟩))))
    (.split 210644875
      (.split 13456625
        (.one ⟨12780625, 19008759, 15, [(13, 2), (11, 2), (5, 4)]⟩)
        (.split 63903125
          (.one ⟨13456625, 21162960, 15, [(13, 3), (7, 2), (5, 3)]⟩)
          (.one ⟨63903125, 95068134, 15, [(13, 2), (11, 2), (5, 5)]⟩)))
      (.split 6905061625
        (.split 1224552875
          (.one ⟨210644875, 325728000, 19, [(17, 3), (7, 3), (5, 3)]⟩)
          (.one ⟨1224552875, 1930718400, 15, [(13, 4), (7, 3), (5, 3)]⟩))
        (.split 7133328125
          (.one ⟨6905061625, 11054534400, 13, [(11, 5), (7, 3), (5, 3)]⟩)
          (.one ⟨7133328125, 11437353600, 13, [(11, 3), (7, 3), (5, 6)]⟩))))

def seedGroup21 : SeedTree :=
  .split 122890625
    (.split 17935225
      (.split 336875
        (.one ⟨5915, 8784, 15, [(13, 2), (7, 1), (5, 1)]⟩)
        (.split 520625
          (.one ⟨336875, 534204, 13, [(11, 1), (7, 2), (5, 4)]⟩)
          (.one ⟨520625, 801306, 19, [(17, 1), (7, 2), (5, 4)]⟩)))
      (.split 92421875
        (.split 86736125
          (.one ⟨17935225, 28457535, 13, [(11, 4), (7, 2), (5, 2)]⟩)
          (.one ⟨86736125, 134145492, 19, [(17, 2), (7, 4), (5, 3)]⟩))
        (.split 92640625
          (.one ⟨92421875, 142968384, 15, [(13, 2), (7, 1), (5, 7)]⟩)
          (.one ⟨92640625, 148064511, 13, [(11, 2), (7, 2), (5, 6)]⟩))))
    (.split 511566125
      (.split 226474325
        (.one ⟨122890625, 181835472, 15, [(13, 1), (11, 2), (5, 7)]⟩)
        (.split 348359375
          (.one ⟨226474325, 357417600, 13, [(11, 1), (7, 7), (5, 2)]⟩)
          (.one ⟨348359375, 546873600, 15, [(13, 1), (7, 3), (5, 7)]⟩)))
      (.split 1585320275
        (.split 577740625
          (.one ⟨511566125, 789084972, 19, [(17, 4), (7, 2), (5, 3)]⟩)
          (.one ⟨577740625, 919066176, 13, [(11, 1), (7, 5), (5, 5)]⟩))
        (.split 1779441125
          (.one ⟨1585320275, 2501923572, 13, [(11, 1), (7, 8), (5, 2)]⟩)
          (.one ⟨1779441125, 2847808236, 13, [(11, 2), (7, 6), (5, 3)]⟩))))

def seedGroup22 : SeedTree :=
  .split 42109375
    (.split 2162875
      (.split 147875
        (.one ⟨94325, 148800, 13, [(11, 1), (7, 3), (5, 2)]⟩)
        (.split 207515
          (.one ⟨147875, 228384, 15, [(13, 2), (7, 1), (5, 3)]⟩)
          (.one ⟨207515, 319200, 13, [(11, 2), (7, 3), (5, 1)]⟩)))
      (.split 18839275
        (.one ⟨2162875, 3197376, 15, [(13, 1), (11, 3), (5, 3)]⟩)
        (.split 38235925
          (.one ⟨18839275, 29512000, 15, [(13, 3), (7, 3), (5, 2)]⟩)
          (.one ⟨38235925, 59569538, 15, [(13, 1), (7, 6), (5, 2)]⟩))))
    (.split 1338257375
      (.split 267651475
        (.one ⟨42109375, 66796704, 13, [(11, 1), (7, 2), (5, 7)]⟩)
        (.split 559252925
          (.one ⟨267651475, 416987200, 15, [(13, 1), (7, 7), (5, 2)]⟩)
          (.one ⟨559252925, 889889472, 13, [(11, 3), (7, 5), (5, 2)]⟩)))
      (.split 1933417255
        (.split 1426665625
          (.one ⟨1338257375, 2098387200, 15, [(13, 1), (7, 7), (5, 3)]⟩)
          (.one ⟨1426665625, 2287353600, 13, [(11, 3), (7, 3), (5, 5)]⟩))
        (.split 2796264625
          (.one ⟨1933417255, 2977283736, 13, [(11, 5), (7, 4), (5, 1)]⟩)
          (.one ⟨2796264625, 4478153472, 13, [(11, 3), (7, 5), (5, 3)]⟩))))

def seedGroup23 : SeedTree :=
  .split 25939375
    (.split 2691325
      (.split 741125
        (.one ⟨111475, 173600, 15, [(13, 1), (7, 3), (5, 2)]⟩)
        (.split 983125
          (.one ⟨741125, 1182636, 13, [(11, 2), (7, 2), (5, 3)]⟩)
          (.one ⟨983125, 1454222, 15, [(13, 1), (11, 2), (5, 4)]⟩)))
      (.split 17347225
        (.split 7647185
          (.one ⟨2691325, 4205460, 15, [(13, 3), (7, 2), (5, 2)]⟩)
          (.one ⟨7647185, 11529588, 15, [(13, 1), (7, 6), (5, 1)]⟩))
        (.split 18528125
          (.one ⟨17347225, 26657117, 19, [(17, 2), (7, 4), (5, 2)]⟩)
          (.one ⟨18528125, 29611386, 13, [(11, 2), (7, 2), (5, 5)]⟩))))
    (.split 53530295
      (.split 35714875
        (.one ⟨25939375, 41549200, 13, [(11, 2), (7, 3), (5, 4)]⟩)
        (.split 50841175
          (.one ⟨35714875, 55059264, 19, [(17, 1), (7, 5), (5, 3)]⟩)
          (.one ⟨50841175, 80843784, 13, [(11, 2), (7, 5), (5, 2)]⟩)))
      (.split 434032445
        (.split 250004125
          (.one ⟨53530295, 80707200, 15, [(13, 1), (7, 7), (5, 1)]⟩)
          (.one ⟨250004125, 385417656, 19, [(17, 1), (7, 6), (5, 3)]⟩))
        (.split 1597578125
          (.one ⟨434032445, 666461214, 13, [(11, 6), (7, 2), (5, 1)]⟩)
          (.one ⟨1597578125, 2376849384, 15, [(13, 2), (11, 2), (5, 7)]⟩))))

def seedGroup24 : SeedTree :=
  .split 36229375
    (.split 25109315
      (.split 924385
        (.one ⟨105875, 165984, 13, [(11, 2), (7, 1), (5, 3)]⟩)
        (.split 1421875
          (.one ⟨924385, 1411776, 13, [(11, 1), (7, 5), (5, 1)]⟩)
          (.one ⟨1421875, 2187472, 15, [(13, 1), (7, 1), (5, 6)]⟩)))
      (.split 27311375
        (.one ⟨25109315, 38652000, 13, [(11, 4), (7, 3), (5, 1)]⟩)
        (.split 33229625
          (.one ⟨27311375, 42823872, 15, [(13, 1), (7, 5), (5, 3)]⟩)
          (.one ⟨33229625, 49380240, 15, [(13, 3), (11, 2), (5, 3)]⟩))))
    (.split 646953125
      (.split 254205875
        (.one ⟨36229375, 57169200, 15, [(13, 2), (7, 3), (5, 4)]⟩)
        (.split 365525875
          (.one ⟨254205875, 406826784, 13, [(11, 2), (7, 5), (5, 3)]⟩)
          (.one ⟨365525875, 543553920, 15, [(13, 3), (11, 3), (5, 3)]⟩)))
      (.split 2274169625
        (.split 1132371625
          (.one ⟨646953125, 1018649736, 15, [(13, 2), (7, 2), (5, 7)]⟩)
          (.one ⟨1132371625, 1798617600, 13, [(11, 1), (7, 7), (5, 3)]⟩))
        (.split 3522990625
          (.one ⟨2274169625, 3576664728, 15, [(13, 5), (7, 2), (5, 3)]⟩)
          (.one ⟨3522990625, 5535770688, 13, [(11, 5), (7, 1), (5, 5)]⟩))))

def seedGroup25 : SeedTree :=
  .split 6015625
    (.split 2282665
      (.split 398125
        (.one ⟨104125, 160056, 19, [(17, 1), (7, 2), (5, 3)]⟩)
        (.split 2028845
          (.one ⟨398125, 623238, 15, [(13, 1), (7, 2), (5, 4)]⟩)
          (.one ⟨2028845, 3075498, 15, [(13, 2), (7, 4), (5, 1)]⟩)))
      (.split 2556125
        (.one ⟨2282665, 3513600, 13, [(11, 3), (7, 3), (5, 1)]⟩)
        (.split 5462275
          (.one ⟨2556125, 3796884, 15, [(13, 2), (11, 2), (5, 3)]⟩)
          (.one ⟨5462275, 8509872, 15, [(13, 1), (7, 5), (5, 2)]⟩))))
    (.split 702934375
      (.split 44253125
        (.one ⟨6015625, 9374976, 13, [(11, 1), (7, 1), (5, 7)]⟩)
        (.split 79893275
          (.one ⟨44253125, 68351094, 19, [(17, 2), (7, 2), (5, 5)]⟩)
          (.one ⟨79893275, 127120584, 13, [(11, 3), (7, 4), (5, 2)]⟩)))
      (.split 1654296875
        (.split 1052734375
          (.one ⟨702934375, 1046464272, 15, [(13, 2), (11, 3), (5, 5)]⟩)
          (.one ⟨1052734375, 1669921704, 13, [(11, 1), (7, 2), (5, 9)]⟩))
        (.split 2241903125
          (.one ⟨1654296875, 2597655984, 13, [(11, 2), (7, 1), (5, 9)]⟩)
          (.one ⟨2241903125, 3585649410, 13, [(11, 4), (7, 2), (5, 5)]⟩))))

def seedGroup26 : SeedTree :=
  .split 57066625
    (.split 4621925
      (.split 739375
        (.one ⟨3185, 4788, 15, [(13, 1), (7, 2), (5, 1)]⟩)
        (.split 3587045
          (.one ⟨739375, 1143384, 15, [(13, 2), (7, 1), (5, 4)]⟩)
          (.one ⟨3587045, 5507910, 13, [(11, 4), (7, 2), (5, 1)]⟩)))
      (.split 4998175
        (.one ⟨4621925, 7294176, 13, [(11, 1), (7, 5), (5, 2)]⟩)
        (.split 7109375
          (.one ⟨4998175, 7673368, 15, [(13, 4), (7, 1), (5, 2)]⟩)
          (.one ⟨7109375, 10937472, 15, [(13, 1), (7, 1), (5, 7)]⟩))))
    (.split 3038227115
      (.split 727890625
        (.one ⟨57066625, 91353600, 13, [(11, 3), (7, 3), (5, 3)]⟩)
        (.split 1271029375
          (.one ⟨727890625, 1143747072, 13, [(11, 3), (7, 1), (5, 7)]⟩)
          (.one ⟨1271029375, 2036741784, 13, [(11, 2), (7, 5), (5, 4)]⟩)))
      (.split 4044184375
        (.split 3410254925
          (.one ⟨3038227115, 4676920800, 13, [(11, 6), (7, 3), (5, 1)]⟩)
          (.one ⟨3410254925, 5316100224, 13, [(11, 7), (7, 1), (5, 2)]⟩))
        (.split 6355146875
          (.one ⟨4044184375, 6433510104, 13, [(11, 1), (7, 6), (5, 5)]⟩)
          (.one ⟨6355146875, 10186316784, 13, [(11, 2), (7, 5), (5, 5)]⟩))))

def seedGroup27 : SeedTree :=
  .split 32353475
    (.split 1684375
      (.split 557375
        (.one ⟨76895, 114240, 15, [(13, 3), (7, 1), (5, 1)]⟩)
        (.split 780325
          (.one ⟨557375, 873600, 15, [(13, 1), (7, 3), (5, 3)]⟩)
          (.one ⟨780325, 1215634, 15, [(13, 1), (7, 4), (5, 2)]⟩)))
      (.split 3705625
        (.one ⟨1684375, 2671704, 13, [(11, 1), (7, 2), (5, 5)]⟩)
        (.split 26374985
          (.one ⟨3705625, 5920761, 13, [(11, 2), (7, 2), (5, 4)]⟩)
          (.one ⟨26374985, 39998280, 15, [(13, 3), (7, 4), (5, 1)]⟩))))
    (.split 648484375
      (.split 174936125
        (.one ⟨32353475, 51059604, 13, [(11, 1), (7, 6), (5, 2)]⟩)
        (.split 181575625
          (.one ⟨174936125, 275127372, 15, [(13, 4), (7, 2), (5, 3)]⟩)
          (.one ⟨181575625, 290948273, 13, [(11, 2), (7, 4), (5, 4)]⟩)))
      (.split 3487704605
        (.split 1546455625
          (.one ⟨648484375, 1039049200, 13, [(11, 2), (7, 3), (5, 6)]⟩)
          (.one ⟨1546455625, 2301774915, 15, [(13, 2), (11, 4), (5, 4)]⟩))
        (.split 4932186875
          (.one ⟨3487704605, 5367029598, 13, [(11, 2), (7, 8), (5, 1)]⟩)
          (.one ⟨4932186875, 7886453652, 13, [(11, 5), (7, 2), (5, 4)]⟩))))

def seedGroup28 : SeedTree :=
  .split 310023175
    (.split 6470695
      (.split 29645
        (.one ⟨29575, 45384, 15, [(13, 2), (7, 1), (5, 2)]⟩)
        (.split 1449175
          (.one ⟨29645, 45486, 13, [(11, 2), (7, 2), (5, 1)]⟩)
          (.one ⟨1449175, 2269200, 15, [(13, 2), (7, 3), (5, 2)]⟩)))
      (.split 66171875
        (.one ⟨6470695, 9882504, 13, [(11, 1), (7, 6), (5, 1)]⟩)
        (.split 177734375
          (.one ⟨66171875, 103905984, 13, [(11, 2), (7, 1), (5, 7)]⟩)
          (.one ⟨177734375, 273437472, 15, [(13, 1), (7, 1), (5, 9)]⟩))))
    (.split 1230356435
      (.split 324881375
        (.one ⟨310023175, 483281816, 13, [(11, 6), (7, 1), (5, 2)]⟩)
        (.split 627732875
          (.one ⟨324881375, 501988032, 15, [(13, 5), (7, 1), (5, 3)]⟩)
          (.one ⟨627732875, 1004952000, 13, [(11, 4), (7, 3), (5, 3)]⟩)))
      (.split 2491217575
        (.split 1601359375
          (.one ⟨1230356435, 1894721040, 13, [(11, 4), (7, 5), (5, 1)]⟩)
          (.one ⟨1601359375, 2516374040, 13, [(11, 4), (7, 1), (5, 6)]⟩))
        (.split 5095234375
          (.one ⟨2491217575, 3961378400, 13, [(11, 2), (7, 7), (5, 2)]⟩)
          (.one ⟨5095234375, 8149197888, 13, [(11, 3), (7, 2), (5, 7)]⟩))))

def seedGroup29 : SeedTree :=
  .split 13234375
    (.split 2562175
      (.split 79625
        (.one ⟨2275, 3472, 15, [(13, 1), (7, 1), (5, 2)]⟩)
        (.split 529375
          (.one ⟨79625, 124488, 15, [(13, 1), (7, 2), (5, 3)]⟩)
          (.one ⟨529375, 830984, 13, [(11, 2), (7, 1), (5, 4)]⟩)))
      (.split 3767855
        (.one ⟨2562175, 3994040, 13, [(11, 4), (7, 1), (5, 2)]⟩)
        (.split 7263025
          (.one ⟨3767855, 5712000, 15, [(13, 3), (7, 3), (5, 1)]⟩)
          (.one ⟨7263025, 11548523, 13, [(11, 2), (7, 4), (5, 2)]⟩))))
    (.split 309771875
      (.split 131874925
        (.one ⟨13234375, 20780984, 13, [(11, 2), (7, 1), (5, 6)]⟩)
        (.split 244910575
          (.one ⟨131874925, 206657780, 15, [(13, 3), (7, 4), (5, 2)]⟩)
          (.one ⟨244910575, 383668400, 15, [(13, 4), (7, 3), (5, 2)]⟩)))
      (.split 1624406875
        (.split 905734375
          (.one ⟨309771875, 479656800, 19, [(17, 2), (7, 3), (5, 5)]⟩)
          (.one ⟨905734375, 1429669200, 15, [(13, 2), (7, 3), (5, 6)]⟩))
        (.split 3914770475
          (.one ⟨1624406875, 2513158032, 15, [(13, 5), (7, 1), (5, 4)]⟩)
          (.one ⟨3914770475, 6229271688, 13, [(11, 3), (7, 6), (5, 2)]⟩))))

def seedGroup30 : SeedTree :=
  .split 624771875
    (.split 8152375
      (.split 1035125
        (.one ⟨284375, 437472, 15, [(13, 1), (7, 1), (5, 5)]⟩)
        (.split 2646875
          (.one ⟨1035125, 1627236, 15, [(13, 2), (7, 2), (5, 3)]⟩)
          (.one ⟨2646875, 4155984, 13, [(11, 2), (7, 1), (5, 5)]⟩)))
      (.split 23109625
        (.one ⟨8152375, 13017888, 13, [(11, 3), (7, 2), (5, 3)]⟩)
        (.split 64054375
          (.one ⟨23109625, 36706176, 13, [(11, 1), (7, 5), (5, 3)]⟩)
          (.one ⟨64054375, 100624040, 13, [(11, 4), (7, 1), (5, 4)]⟩))))
    (.split 874680625
      (.split 782954095
        (.one ⟨624771875, 966844368, 15, [(13, 4), (7, 1), (5, 5)]⟩)
        (.split 808836875
          (.one ⟨782954095, 1205665488, 13, [(11, 3), (7, 6), (5, 1)]⟩)
          (.one ⟨808836875, 1286372604, 13, [(11, 1), (7, 6), (5, 4)]⟩)))
      (.split 2888703125
        (.split 1201484375
          (.one ⟨874680625, 1377400497, 15, [(13, 4), (7, 2), (5, 4)]⟩)
          (.one ⟨1201484375, 1859370240, 15, [(13, 3), (7, 1), (5, 7)]⟩))
        (.split 5661858125
          (.one ⟨2888703125, 4595566176, 13, [(11, 1), (7, 5), (5, 6)]⟩)
          (.one ⟨5661858125, 9004617600, 13, [(11, 1), (7, 7), (5, 4)]⟩))))

def seedGroup31 : SeedTree :=
  .split 48982115
    (.split 9611875
      (.split 22295
        (.one ⟨4235, 6384, 13, [(11, 2), (7, 1), (5, 1)]⟩)
        (.split 8421875
          (.one ⟨22295, 33600, 15, [(13, 1), (7, 3), (5, 1)]⟩)
          (.one ⟨8421875, 13359204, 13, [(11, 1), (7, 2), (5, 6)]⟩)))
      (.split 12995255
        (.one ⟨9611875, 14870240, 15, [(13, 3), (7, 1), (5, 4)]⟩)
        (.split 15978655
          (.one ⟨12995255, 19307232, 15, [(13, 5), (7, 1), (5, 1)]⟩)
          (.one ⟨15978655, 24603984, 13, [(11, 3), (7, 4), (5, 1)]⟩))))
    (.split 487703125
      (.split 129696875
        (.one ⟨48982115, 74258400, 15, [(13, 4), (7, 3), (5, 1)]⟩)
        (.split 197287475
          (.one ⟨129696875, 207799200, 13, [(11, 2), (7, 3), (5, 5)]⟩)
          (.one ⟨197287475, 313034652, 13, [(11, 5), (7, 2), (5, 2)]⟩)))
      (.split 1873560325
        (.split 1292374265
          (.one ⟨487703125, 765888634, 15, [(13, 1), (7, 4), (5, 6)]⟩)
          (.one ⟨1292374265, 1960029960, 15, [(13, 3), (7, 6), (5, 1)]⟩))
        (.split 2316015625
          (.one ⟨1873560325, 2918910834, 15, [(13, 1), (7, 8), (5, 2)]⟩)
          (.one ⟨2316015625, 3701658261, 13, [(11, 2), (7, 2), (5, 8)]⟩))))

def certifiedSeeds : List SeedTree :=
  [seedGroup00, seedGroup01, seedGroup02, seedGroup03, seedGroup04, seedGroup05, seedGroup06,
   seedGroup07, seedGroup08, seedGroup09, seedGroup10, seedGroup11, seedGroup12, seedGroup13,
   seedGroup14, seedGroup15, seedGroup16, seedGroup17, seedGroup18, seedGroup19, seedGroup20,
   seedGroup21, seedGroup22, seedGroup23, seedGroup24, seedGroup25, seedGroup26, seedGroup27,
   seedGroup28, seedGroup29, seedGroup30, seedGroup31]

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedPrimeTable : primeChain 5 primeTable = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedFrontier :
    certifyPrefix certifiedSeeds 11 5 primeTable 1 1 = true := by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge00 : seedGroup00.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge01 : seedGroup01.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge02 : seedGroup02.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge03 : seedGroup03.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge04 : seedGroup04.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge05 : seedGroup05.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge06 : seedGroup06.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge07 : seedGroup07.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge08 : seedGroup08.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge09 : seedGroup09.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge10 : seedGroup10.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge11 : seedGroup11.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge12 : seedGroup12.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge13 : seedGroup13.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge14 : seedGroup14.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge15 : seedGroup15.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge16 : seedGroup16.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge17 : seedGroup17.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge18 : seedGroup18.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge19 : seedGroup19.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge20 : seedGroup20.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge21 : seedGroup21.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge22 : seedGroup22.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge23 : seedGroup23.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge24 : seedGroup24.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge25 : seedGroup25.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge26 : seedGroup26.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge27 : seedGroup27.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge28 : seedGroup28.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge29 : seedGroup29.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge30 : seedGroup30.rows.all verifiesSeedLarge = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedLarge31 : seedGroup31.rows.all verifiesSeedLarge = true :=
  by decide +kernel

theorem checkedLarge (row : Seed) (hrow : row ∈ certifiedSeeds.flatMap SeedTree.rows) :
    verifiesSeedLarge row = true := by
  obtain ⟨tree, htree, hr⟩ := List.mem_flatMap.mp hrow
  have h : certifiedSeeds.all (fun t ↦ t.rows.all verifiesSeedLarge) = true := by
    simp only [certifiedSeeds, List.all_cons, List.all_nil, Bool.true_and,
      checkedLarge00, checkedLarge01, checkedLarge02, checkedLarge03, checkedLarge04, checkedLarge05, checkedLarge06,
   checkedLarge07, checkedLarge08, checkedLarge09, checkedLarge10, checkedLarge11, checkedLarge12, checkedLarge13,
   checkedLarge14, checkedLarge15, checkedLarge16, checkedLarge17, checkedLarge18, checkedLarge19, checkedLarge20,
   checkedLarge21, checkedLarge22, checkedLarge23, checkedLarge24, checkedLarge25, checkedLarge26, checkedLarge27,
   checkedLarge28, checkedLarge29, checkedLarge30, checkedLarge31]
  exact List.all_eq_true.mp (List.all_eq_true.mp h tree htree) row hr

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall00 : seedGroup00.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall01 : seedGroup01.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall02 : seedGroup02.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall03 : seedGroup03.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall04 : seedGroup04.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall05 : seedGroup05.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall06 : seedGroup06.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall07 : seedGroup07.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall08 : seedGroup08.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall09 : seedGroup09.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall10 : seedGroup10.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall11 : seedGroup11.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall12 : seedGroup12.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall13 : seedGroup13.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall14 : seedGroup14.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall15 : seedGroup15.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall16 : seedGroup16.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall17 : seedGroup17.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall18 : seedGroup18.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall19 : seedGroup19.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall20 : seedGroup20.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall21 : seedGroup21.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall22 : seedGroup22.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall23 : seedGroup23.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall24 : seedGroup24.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall25 : seedGroup25.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall26 : seedGroup26.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall27 : seedGroup27.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall28 : seedGroup28.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall29 : seedGroup29.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall30 : seedGroup30.rows.all verifiesSeedSmall = true :=
  by decide +kernel

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem checkedSmall31 : seedGroup31.rows.all verifiesSeedSmall = true :=
  by decide +kernel

theorem checkedSmall (row : Seed) (hrow : row ∈ certifiedSeeds.flatMap SeedTree.rows) :
    verifiesSeedSmall row = true := by
  obtain ⟨tree, htree, hr⟩ := List.mem_flatMap.mp hrow
  have h : certifiedSeeds.all (fun t ↦ t.rows.all verifiesSeedSmall) = true := by
    simp only [certifiedSeeds, List.all_cons, List.all_nil, Bool.true_and,
      checkedSmall00, checkedSmall01, checkedSmall02, checkedSmall03, checkedSmall04, checkedSmall05, checkedSmall06,
   checkedSmall07, checkedSmall08, checkedSmall09, checkedSmall10, checkedSmall11, checkedSmall12, checkedSmall13,
   checkedSmall14, checkedSmall15, checkedSmall16, checkedSmall17, checkedSmall18, checkedSmall19, checkedSmall20,
   checkedSmall21, checkedSmall22, checkedSmall23, checkedSmall24, checkedSmall25, checkedSmall26, checkedSmall27,
   checkedSmall28, checkedSmall29, checkedSmall30, checkedSmall31]
  exact List.all_eq_true.mp (List.all_eq_true.mp h tree htree) row hr

end OddWeirdEleven

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OddWeirdEleven.main_proof OddWeirdEleven.checkedFrontier OddWeirdEleven.checkedSmall
    OddWeirdEleven.checkedLarge OddWeirdEleven.checkedPrimeTable
