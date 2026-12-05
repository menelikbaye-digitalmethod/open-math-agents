import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1
import Mathlib

/-!
A lower bound for the number of prime divisors of a shifted power of two in
the residue class one modulo the square of the tower base.

The base-two Bang theorem through `zsigmondy` and the order calculation in
`prime_at_double_order` are adapted from @zzzfu411's verified proof, PR #89454.
The counting argument below follows the strategy in @bennybuoy's reduction
and extends it to every odd base at least three.
-/

open Polynomial

namespace PrimeTower

def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors (Nat.nonempty_primeFactors.2 h) id
  rwa [maxPF, hx']

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma dvd_sub_one_of_orderOf {q d : ℕ} [Fact q.Prime] (h : orderOf (2 : ZMod q) = d)
    (hd : 0 < d) : d ∣ q - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := by rw [← h]; exact pow_orderOf_eq_one 2
  rw [← h]
  apply ZMod.orderOf_dvd_card_sub_one
  intro h0
  rw [h0, zero_pow hd.ne'] at h1
  exact zero_ne_one h1

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hm'0)
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by have := hq.pos; positivity
    obtain ⟨c, hc⟩ : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2 : ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le; nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1 : ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by simpa using dvd_sub (hsq.trans hS) key
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := fun {d} hd hdN =>
    le_antisymm (hqmax _ hd (h d hd hdN).1) ((h d hd hdN).2.1 _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]; simp [hq.factorization_pow]
  rw [hNe, ← hf]
  exact (Nat.pow_le_pow_right hq.pos hqe).trans (Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e)

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne'), eval_prod,
    norm_prod, ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun μ hμ => ?_
  rw [mem_primitiveRoots hm] at hμ
  simpa [eval_sub, eval_X, eval_C, hμ.norm'_eq_one hm.ne'] using norm_sub_le Y μ

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp m hm.ne'), eval_prod,
    norm_prod, ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY) fun μ hμ => ?_
  rw [mem_primitiveRoots hm] at hμ
  simpa [eval_sub, eval_X, eval_C, hμ.norm'_eq_one hm.ne'] using norm_sub_norm_le Y μ

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, _ => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs; simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow, hy]; exact one_le_pow₀ (one_le_pow₀ hz))
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3; rw [hy] at h4; rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ (c * (u + 1)) ^ φ := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast; nlinarith
  | succ r hr ih =>
    have h1 := mul_lt_mul_of_pos_left ih (by linarith : (0 : ℝ) < u)
    push_cast; rw [pow_succ]
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0 : ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r _ ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  obtain ⟨t, ht⟩ := Nat.totient_even (by omega : 2 < m)
  have : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  omega

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2 : ℂ) (cyclotomic n ℂ)‖ = ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs := by
    simpa using sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
  have hodd : ¬ (2 : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2 : ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2; have := dvd_sub h2 h; norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    have := Fact.mk hq
    have : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2 : ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2 : ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q : ℤ) ∣ eval (2 : ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf; push Not at hf; apply h2
    exact Int.natCast_dvd.2 (by exact_mod_cast (hq.pow_dvd_iff_le_factorization (by omega)).2 hf)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (maxPF n).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ maxPF n := by
    have := le_maxPF (by omega) hq0 hq0n; have := hq0.two_le; omega
  set r := maxPF n with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hnm; omega
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso; have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2 : ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex, show ‖(2 : ℂ)‖ = 2 by norm_num] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r : ℝ) < ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    refine lt_of_mul_lt_mul_right (lt_of_lt_of_le ?_ LB) (pow_pos (by positivity) _).le
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1; simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num) (by rw [hr3']; norm_num)
        rw [hr3']
        exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (totient_ge_two m hm3))
      · refine pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity) ?_ (le_self_pow₀ (by linarith) hφ)
        have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast grow3 r hr4
        push_cast at this; linarith
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) :=
        le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num)
          (le_trans hr3 (Nat.le_self_pow (by omega) r)))
      exact pow_ineq _ _ r _ _ hφ (by positivity) (by positivity) (grow _ hu r hr3)
        (le_self_pow₀ (by linarith) hφ)
  have : ((eval (2 : ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith

/-- A prime divisor of the shifted power with prescribed exact order. -/
lemma prime_at_double_order (a : ℕ) (ha : 4 ≤ a) :
    ∃ p : ℕ, p.Prime ∧ p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1 := by
  obtain ⟨q, hq, hord⟩ := zsigmondy (2 * a) (by omega)
  have := Fact.mk hq
  have hsq : (2 : ZMod q) ^ a * (2 : ZMod q) ^ a = 1 := by
    rw [← pow_add, ← two_mul, ← hord]; exact pow_orderOf_eq_one _
  have hne : (2 : ZMod q) ^ a ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) (hord ▸ orderOf_dvd_of_pow_eq_one h); omega
  have hneg : (2 : ZMod q) ^ a = -1 := (mul_self_eq_one_iff.1 hsq).resolve_left hne
  have hdvd : q ∣ 2 ^ a + 1 := (ZMod.natCast_eq_zero_iff _ _).1 (by push_cast; rw [hneg]; exact neg_add_cancel 1)
  exact ⟨q, hq, hdvd, hord, dvd_sub_one_of_orderOf hord (by omega)⟩

/-- An odd multiplier preserves divisibility of shifted powers of two. -/
lemma shift_dvd_shift (a r : ℕ) (hr : Odd r) :
    2 ^ a + 1 ∣ 2 ^ (a * r) + 1 := by
  simpa only [pow_mul, one_pow] using hr.nat_add_dvd_pow_add_pow (2 ^ a) 1

/-- At each level after the first, a prime with its own multiplicative order
survives to the top level. In fact the base of the tower may be composite. -/
theorem count_tower_primes (b q e : ℕ) (hb : 0 < b) (hq : 3 ≤ q) (hodd : Odd q) :
    e ≤ ((2 ^ (q ^ (e + 1) * b) + 1).primeFactors.filter
      (fun p => q ^ 2 ∣ p - 1)).card := by
  classical
  let a (j : ℕ) := q ^ (j + 2) * b
  have ha (j : ℕ) : 4 ≤ a j := by
    have hpow : q ^ 2 ≤ q ^ (j + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : 9 ≤ q ^ 2 := by nlinarith
    have hmul : q ^ (j + 2) * 1 ≤ a j := Nat.mul_le_mul_left _ hb
    simp only [Nat.mul_one] at hmul
    omega
  choose p hp hdiv hord hpred using fun j => prime_at_double_order (a j) (ha j)
  have hinj : Function.Injective p := by
    intro i j h
    have he : 2 * a i = 2 * a j := by rw [← hord i, ← hord j, h]
    have he' : q ^ (i + 2) * b = q ^ (j + 2) * b := by
      change a i = a j
      omega
    have hexp := (Nat.pow_right_injective (by omega : 2 ≤ q))
      (Nat.eq_of_mul_eq_mul_right hb he')
    omega
  have maps (j : ℕ) (hj : j < e) :
      p j ∈ ((2 ^ (q ^ (e + 1) * b) + 1).primeFactors.filter
        (fun r => q ^ 2 ∣ r - 1)) := by
    obtain ⟨d, hd⟩ : ∃ d, e + 1 = (j + 2) + d := ⟨e + 1 - (j + 2), by omega⟩
    have he : q ^ (e + 1) * b = a j * q ^ d := by
      rw [hd, pow_add]
      dsimp [a]
      ring
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp j, ?_, Nat.succ_ne_zero (2 ^ (q ^ (e + 1) * b))⟩, ?_⟩
    · rw [he]
      exact (hdiv j).trans (shift_dvd_shift _ _ (show Odd (q ^ d) from hodd.pow))
    · apply Dvd.dvd.trans _ (hpred j)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow q (by omega : 2 ≤ j + 2)) b) 2
  simpa using (Finset.card_le_card_of_injOn p (fun j hj => maps j (Finset.mem_range.mp hj))
    (fun _ _ _ _ he => hinj he))

end PrimeTower

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R1_H2_R1.H1 := by
  intro b q e hq hqb
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h => hqb (h ▸ dvd_zero q))
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
  have hn : q ≠ 2 := by
    rintro rfl
    have h : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    omega
  exact PrimeTower.count_tower_primes b q e hb (by have := hp.two_le; omega) (hp.odd_of_ne_two hn)
