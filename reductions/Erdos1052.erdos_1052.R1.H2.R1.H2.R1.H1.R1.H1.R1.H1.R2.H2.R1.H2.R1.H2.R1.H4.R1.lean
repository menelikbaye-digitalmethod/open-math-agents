import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Let a be the binary exponent, r its 2-adic valuation, and u the part of its odd
part supported on primes congruent to 1 modulo 3. For every d dividing u, Bang's
theorem supplies a binary seed prime at which 2 has order 2^(r+1) d.
Different indices have disjoint primitive prime supports. At most 42 nontrivial
indices contain a repeated primitive prime: the given off-seed p and a repeated
Fermat divisor occupy two of the 44 places and cannot occur at such an index.

Reflect d to u/d on the divisors below the square root. If every divisor at or
above the square root has a repeated primitive prime, u has at most 84 divisors,
so at most 83 prime factors with multiplicity. H1 only needs a bound on the
prime factors of u in this case. Removing its primitive repeated prime must
still leave the Euler product above 5001/5000. A bounded-length product of
(v+5)/v has a uniform gap below this threshold, and equality is impossible
with odd denominators. Hence every prime essential to crossing it is bounded.
When there are only three repeated primes, a residue-two primitive repeated
prime must satisfy the base-two Wieferich congruence: otherwise it occurs
exactly once in a cyclotomic value congruent to 1 modulo 3, forcing a second
residue-two repeated prime and exhausting four places.
Finally the repeated primitive prime itself, or a larger unmarked residue-two
seed prime, must be base-two Wieferich or have an odd donor distinct from itself.
This uses the original seed descent at a maximal marked recipient. Otherwise some d at or above the square root
has only simple primitive recipients. They are 1 modulo 3 and do not divide the
odd part of a. The complete cyclotomic value at that index is squarefree and
all of its prime factors are 1 modulo 3, including any imprimitive divisor of
the index. H2 asks for a bound on d. Squaring it bounds u.

Finite rank restrictions exclude 7 and 43 at rank 4 and 13 at rank 6. The
Fermat divisor estimate reduces the upper endpoint for z to 1088715.
The estimates do not assume a bound on the sizes of the remaining repeated primes.

The base-two Bang lemmas below are adapted from Erdos1052.erdos_1052.R5.H1
by @Hankyone, whose proof credits @JamesSlash (mo-383878) and
@sebastianbachmaier (Erdos977.variants.schinzel).
-/


open Polynomial

namespace OMA.E1052R5H1




lemma maxPF_mem {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : ((n.primeFactors.sup id)).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : (n.primeFactors.sup id) ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ (n.primeFactors.sup id) :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma two_pow_dvd_of_orderOf {q d : ℕ} [Fact q.Prime] (h : orderOf (2 : ZMod q) = d) :
    q ∣ 2 ^ d - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := by rw [← h]; exact pow_orderOf_eq_one 2
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow]
  simp [h1]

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
  let _ := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  let _ : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ ((n.primeFactors.sup id)) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow2 : ∀ r : ℕ, 11 ≤ r → (r : ℝ) * (Real.sqrt 2 + 1) < Real.sqrt 2 ^ r - 1 := by
  have ht2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht' : Real.sqrt 2 < 1.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have : Real.sqrt 2 ^ 11 = 32 * Real.sqrt 2 := by
      rw [show 11 = 2 * 5 + 1 by rfl, pow_succ, pow_mul, ht2]; norm_num
    rw [this]; push_cast; nlinarith
  | succ r hr ih =>
    have h1 := mul_lt_mul_of_pos_left ih (by linarith : (0:ℝ) < Real.sqrt 2)
    push_cast
    rw [pow_succ]
    have : (11:ℝ) ≤ r := by exact_mod_cast hr
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega


lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    simpa using this
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2
    have := dvd_sub h2 h
    norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    let _ := Fact.mk hq
    let _ : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : ((n.primeFactors.sup id)).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ (n.primeFactors.sup id) := by
    have := le_maxPF (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := (n.primeFactors.sup id) with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith


/-- If `ord_q(2) = 2 d` and `k = d m` with `m` odd, then `q ∣ 2 ^ k + 1`. -/
lemma dvd_two_pow_add_one {q d k m : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hord : orderOf (2 : ZMod q) = 2 * d) (hkm : k = d * m) (hm : Odd m) :
    q ∣ 2 ^ k + 1 := by
  let _ := Fact.mk hq
  have h1 : (2 : ZMod q) ^ d * (2 : ZMod q) ^ d = 1 := by
    rw [← pow_add, ← two_mul, ← hord]
    exact pow_orderOf_eq_one _
  have h2 : (2 : ZMod q) ^ d ≠ 1 := by
    intro h
    have h3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at h3
    have h4 := Nat.le_of_dvd hd h3
    omega
  have h3 : (2 : ZMod q) ^ d = -1 := by
    rcases mul_self_eq_one_iff.1 h1 with h | h
    · exact absurd h h2
    · exact h
  have h4 : (2 : ZMod q) ^ k = -1 := by
    rw [hkm, pow_mul, h3]
    exact hm.neg_one_pow
  have h5 : ((2 ^ k + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    rw [h4]
    exact neg_add_cancel 1
  exact (ZMod.natCast_eq_zero_iff _ _).1 h5

end OMA.E1052R5H1

namespace BinaryPackets
open Finset
open OMA.E1052R5H1

theorem disjoint_index {q r d e : ℕ} (h : (orderOf (2 : ZMod q) = 2 * (2^r*d))) (k : (orderOf (2 : ZMod q) = 2 * (2^r*e))) : d=e := by
  have eq := h.symm.trans k
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^r)
    (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) eq)

theorem split_exponent {a r : ℕ} (a0 : 0<a) (rank : padicValNat 2 a=r) :
    Odd (a/2^r) ∧ 2^r*(a/2^r)=a := by
  subst r
  constructor
  · apply Nat.not_even_iff_odd.mp
    intro e
    have h := Nat.not_dvd_ordCompl Nat.prime_two a0.ne'
    rw [Nat.factorization_def a Nat.prime_two] at h
    exact h (even_iff_two_dvd.mp e)
  · exact Nat.mul_div_cancel' pow_padicValNat_dvd

theorem layer_seed {a r d q : ℕ} (a0 : 0<a) (rank : padicValNat 2 a=r)
    (hd : d ∣ a/2^r) (d0 : 0<d) (pr : q.Prime) (ord : (orderOf (2 : ZMod q) = 2 * (2^r*d))) :
    q ∣ 2^a+1 := by
  obtain ⟨odd,fac⟩ := split_exponent a0 rank
  obtain ⟨k,hk⟩ := hd
  rw [hk] at odd fac
  exact dvd_two_pow_add_one pr (by positivity) ord
    (by simpa only [Nat.mul_assoc] using fac.symm) (Nat.odd_mul.mp odd).2

theorem has_layer {a r d : ℕ} (a0 : 0<a) (rank : padicValNat 2 a=r)
    (rlo : 4≤r) (hd : d∣a/2^r) (d0 : 0<d) :
    ∃ q, q.Prime ∧ (orderOf (2 : ZMod q) = 2 * (2^r*d)) ∧ q∣2^a+1 := by
  have hpow : 16≤2^r := le_trans (by decide : 16≤2^4)
    (Nat.pow_le_pow_right (by decide : 0<2) rlo)
  obtain ⟨q,hq,h⟩ := zsigmondy (2*(2^r*d)) (by nlinarith)
  exact ⟨q,hq,h,layer_seed a0 rank hd d0 hq h⟩

theorem core_outside {g r d : ℕ} (pr : g.Prime) (gF : g∣Nat.fermatNumber r)
    (d1 : 1<d) : ¬ (orderOf (2 : ZMod g) = 2 * (2^r*d)) := by
  intro ord
  let _ := Fact.mk pr
  have cv := (ZMod.natCast_eq_zero_iff (Nat.fermatNumber r) g).mpr gF
  simp only [Nat.fermatNumber, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at cv
  have hneg : (2:ZMod g)^(2^r) = -1 := eq_neg_of_add_eq_zero_left cv
  have one : (2:ZMod g)^(2*(2^r))=1 := by rw [two_mul,pow_add,hneg]; ring
  have le := Nat.le_of_dvd (by positivity : 0<2*(2^r)) (orderOf_dvd_of_pow_eq_one one)
  rw [ord] at le
  have hpos : 0<2^r := by positivity
  nlinarith

theorem bad_budget {a r p g : ℕ} {S D : Finset ℕ} (a0 : 0<a)
    (rank : padicValNat 2 a=r) (pS : p∈S) (no : ¬p∣2^a+1)
    (gS : g∈S) (gF : g∣Nat.fermatNumber r) (gp : g.Prime)
    (primes : ∀q∈S, q.Prime) (ds : ∀d∈D, 1<d ∧ d∣a/2^r) (pg : p≠g) :
    (D.filter (fun d => ∃ q∈S, orderOf (2 : ZMod q) = 2*(2^r*d))).card + 2 ≤ S.card := by
  classical
  have ex (d : ℕ) (h : d∈D.filter (fun d => ∃ q∈S, orderOf (2 : ZMod q) = 2*(2^r*d))) := (mem_filter.mp h).2
  choose f fm fo using ex
  let pick (d : ℕ) := if h : d∈D.filter (fun d => ∃ q∈S, orderOf (2 : ZMod q) = 2*(2^r*d)) then f d h else 0
  have properties (d : ℕ) (h : d∈D.filter (fun d => ∃ q∈S, orderOf (2 : ZMod q) = 2*(2^r*d))) : pick d∈S ∧ (orderOf (2 : ZMod (pick d)) = 2 * (2^r*d)) := by
    have fix : pick d = f d h := dif_pos h
    rw [fix]
    exact ⟨fm d h,fo d h⟩
  have bound : (D.filter (fun d => ∃ q∈S, orderOf (2 : ZMod q) = 2*(2^r*d))).card ≤ ((S.erase p).erase g).card := by
    apply card_le_card_of_injOn pick
    · intro d h
      have z := properties d h
      have v := ds d (mem_filter.mp h).1
      apply mem_erase.mpr
      constructor
      · intro eq
        exact core_outside gp gF v.1 (eq ▸ z.2)
      · apply mem_erase.mpr
        refine ⟨?_,z.1⟩
        intro eq
        exact no (eq ▸ layer_seed a0 rank v.2 (by omega) (primes _ z.1) z.2)
    · intro d hd e he same
      exact disjoint_index ((same : pick d=pick e) ▸ (properties d hd).2) (properties e he).2
  have gm : g ∈ S.erase p := mem_erase.mpr ⟨Ne.symm pg,gS⟩
  have one := card_erase_add_one pS
  have two := card_erase_add_one gm
  omega

end BinaryPackets


namespace BinaryPackets
open Finset

theorem divisor_reflection (u : ℕ) (u1 : 1<u) :
    u.divisors.card ≤
      2 * (u.divisors.filter (fun d => 1<d ∧ u≤d*d)).card := by
  classical
  let H := u.divisors.filter (fun d => 1<d ∧ u≤d*d)
  let L := u.divisors.filter (fun d => d*d<u)
  have reflected (d : ℕ) (hd : d∈L) : u/d∈H := by
    obtain ⟨div,lt⟩ := mem_filter.mp hd
    obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp div
    have hpos := Nat.pos_of_mem_divisors div
    have eq := Nat.mul_div_cancel' dvd
    have small : d < u/d := by
      by_contra! le
      exact (Nat.not_le_of_gt lt) (eq ▸ Nat.mul_le_mul_left d le)
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd dvd,nz⟩,by omega,?_⟩
    calc u = d*(u/d) := eq.symm
         _ ≤ _ := Nat.mul_le_mul_right _ small.le
  have nL : L.card≤H.card := by
    apply card_le_card_of_injOn (fun d => u/d) reflected
    intro x hx y hy eq
    have dx := (Nat.mem_divisors.mp (mem_filter.mp hx).1).1
    have dy := (Nat.mem_divisors.mp (mem_filter.mp hy).1).1
    exact (Nat.div_div_self dx ((Nat.mem_divisors.mp (mem_filter.mp hx).1).2)).symm.trans
      ((congrArg (fun z => u/z) eq).trans (Nat.div_div_self dy
        ((Nat.mem_divisors.mp (mem_filter.mp hy).1).2)))
  have sub : u.divisors ⊆ L ∪ H := by
    intro d hd
    by_cases lt : d*d<u
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,lt⟩)
    · have dp := Nat.pos_of_mem_divisors hd
      have d1 : 1<d := by
        by_contra! small
        have eq : d=1 := by omega
        simp only [eq,one_mul] at lt
        omega
      exact mem_union_right _ (mem_filter.mpr ⟨hd,d1,Nat.le_of_not_gt lt⟩)
  have h1 := card_le_card sub
  have h3 := card_union_le L H
  change u.divisors.card ≤ 2*H.card
  omega

end BinaryPackets


namespace BinaryPackets
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/-- Either a high divisor has only simple primitive recipients, or the whole
integer has bounded divisor count and its top layer contains a repeated recipient. -/
theorem alternative {a r p g n u : ℕ} {S : Finset ℕ} (a0 : 0<a)
    (rank : padicValNat 2 a=r) (rlo : 4≤r) (ud : u∣a/2^r) (u1 : 1<u)
    (gp : g.Prime) (gF : g∣Nat.fermatNumber r) (gS : g∈S) (pS : p∈S)
    (no : ¬p∣2^a+1) (pg : p≠g) (seed : 2^a+1∣n) (n0 : n≠0)
    (supp : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (count : S.card≤44) :
    (u.divisors.card≤84 ∧ ∃ q∈S, orderOf (2:ZMod q)=2*(2^r*u)) ∨
    ∃ d, d∣u ∧ u≤d*d ∧ 1<d ∧ (∃ q∈n.primeFactors, orderOf (2:ZMod q)=2*(2^r*d)) ∧
      ∀ q∈n.primeFactors, orderOf (2:ZMod q)=2*(2^r*d) → n.factorization q=1 := by
  classical
  let D := u.divisors.filter (fun d => 1<d ∧ u≤d*d)
  let B := D.filter (fun d => ∃q∈S,orderOf (2:ZMod q)=2*(2^r*d))
  have ds (d : ℕ) (hd : d∈D) : 1<d ∧ d∣a/2^r := by
    obtain ⟨m,lt,_⟩ := mem_filter.mp hd
    exact ⟨lt,(Nat.dvd_of_mem_divisors m).trans ud⟩
  by_cases all : D ⊆ B
  · left
    have card := bad_budget a0 rank pS no gS gF gp (fun q hq => ((supp q).mp hq).1) ds pg
    change B.card+2≤S.card at card
    have h := card_le_card all
    have reflect := divisor_reflection u u1
    change u.divisors.card≤2*D.card at reflect
    have um : u∈D := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩,u1,by nlinarith⟩
    exact ⟨by omega,(mem_filter.mp (all um)).2⟩
  · obtain ⟨d,dm,absent⟩ := Finset.not_subset.mp all
    have info := mem_filter.mp dm
    obtain ⟨q,pr,ord,dvd⟩ := has_layer a0 rank rlo (ds d dm).2 (by have := (ds d dm).1; omega)
    refine Or.inr ⟨d,Nat.dvd_of_mem_divisors info.1,info.2.2,info.2.1,
      ⟨q,Nat.mem_primeFactors.mpr ⟨pr,dvd.trans seed,n0⟩,ord⟩,?_⟩
    intro q qm ord
    obtain ⟨pr,dn,_⟩ := Nat.mem_primeFactors.mp qm
    have hlow := pr.factorization_pos_of_dvd n0 dn
    have seedq := layer_seed a0 rank (ds d dm).2 (by have := (ds d dm).1; omega) pr ord
    have qt : q≠2 := by
      rintro rfl
      have even := dvd_pow_self 2 a0.ne'
      omega
    by_contra! he
    have htwo : 2≤n.factorization q := by omega
    exact absent (mem_filter.mpr ⟨dm,q,(supp q).mpr ⟨pr,qt,(pr.pow_dvd_iff_le_factorization n0).mpr htwo⟩,ord⟩)

end BinaryPackets


namespace BinaryPackets
open Finset OMA.E1052R5H1

theorem part_dvd {t : ℕ} (t0 : t≠0) (T : Finset ℕ) (sub : T⊆t.primeFactors) :
    (∏ q∈T, q^t.factorization q) ∣ t := by
  have dv := Finset.prod_dvd_prod_of_subset T t.primeFactors (fun q => q^t.factorization q) sub
  have val : (∏ q∈t.primeFactors,q^t.factorization q)=t := Nat.prod_factorization_pow_eq_self t0
  rwa [val] at dv

theorem simple_info {a r d q n : ℕ} {S : Finset ℕ}
    (a0 : 0<a) (rank : padicValNat 2 a=r) (rlo : 4≤r)
    (d0 : 0<d) (dd : d∣a/2^r) (qm : q∈n.primeFactors)
    (ord : orderOf (2:ZMod q)=2*(2^r*d)) (one : n.factorization q=1)
    (guardThree : ∀b∈n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b)
    (pure : ∀p:ℕ,p.Prime → p∣a/2^r → p∣2^a+1 → p∈S)
    (supp : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) :
    q%3=1 ∧ ¬q∣a/2^r ∧ 2*(2^r*d)∣q-1 := by
  obtain ⟨pr,dn,n0⟩ := Nat.mem_primeFactors.mp qm
  let _ := Fact.mk pr
  have dv := dvd_sub_one_of_orderOf ord (by positivity)
  have above := Nat.le_of_dvd (show 0<q-1 by have := pr.two_le; omega) dv
  have low : 16≤2^r := Nat.pow_le_pow_right (by decide : 0<2) rlo
  have large : 16 ≤ 2^r*d := low.trans (Nat.le_mul_of_pos_right _ d0)
  have qlo : 5<q := by omega
  have g := guardThree q qm (by omega)
  rw [one,pow_one] at g
  have not3 : ¬3∣q := fun h => by
    have e := (Nat.dvd_prime pr).mp h
    omega
  refine ⟨by omega,?_,dv⟩
  intro h
  have qs := pure q pr h (layer_seed a0 rank dd d0 pr ord)
  have sq := ((supp q).mp qs).2.2
  have := (pr.pow_dvd_iff_le_factorization n0).mp sq
  omega

end BinaryPackets


namespace RankExclusions
open Finset

/- For any divisor of the odd part of a, the stage feeds the binary component. -/
set_option maxRecDepth 6000 in
theorem rank_dvd {a r d : ℕ} (ha : a ≠ 0) (hr : padicValNat 2 a = r)
    (hd : d ∣ a/2^r) : 2^(2^r*d)+1 ∣ 2^a+1 := by
  have hodd : Odd (a/2^r) := Nat.not_even_iff_odd.mp (fun h => by
    have hh := Nat.not_dvd_ordCompl Nat.prime_two ha
    rw [Nat.factorization_def a Nat.prime_two,hr] at hh
    exact hh (even_iff_two_dvd.mp h))
  have eqn : 2^r*(a/2^r)=a := by
    apply Nat.mul_div_cancel'
    rw [←hr]
    exact pow_padicValNat_dvd
  obtain ⟨u,hu⟩ := hd
  have ou : Odd u := (Nat.odd_mul.mp (hu ▸ hodd)).2
  have dv := ou.nat_add_dvd_pow_add_pow (2^(2^r*d)) 1
  rw [one_pow, ←pow_mul, Nat.mul_assoc, ←hu, eqn] at dv
  exact dv

/- Quantitative version of the Euler product bound at a single repeated prime. -/
set_option maxRecDepth 6000 in
theorem card_budget {S : Finset ℕ} (high : ∀ q ∈ S,S.card+3 ≤ q)
    (prod : (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    {w : ℕ} (hw : w ∈ S) : 2097 * (S.card + 3) ≤ 4*(w - S.card - 2) := by
  let f (q : ℕ) : ℚ := (q+1)/((q:ℚ)-2-(S.card:ℚ))
  have ge (q : ℕ) (hq : q∈S) : 1 ≤ f q := by
    have e : (S.card:ℚ)+3 ≤ q := by exact_mod_cast high q hq
    apply (one_le_div (by linarith)).mpr
    linarith
  have inc : {w} ⊆ S := Finset.singleton_subset_iff.mpr hw
  have vv := Finset.prod_le_prod_of_subset_of_one_le (f:=f) inc
    (fun q hq => (by norm_num : (0:ℚ)≤1).trans (ge q (inc hq)))
    (fun q hq _ => ge q hq)
  have hh : f w ≤ 2101/2097 := (by simpa only [prod_singleton] using vv : f w ≤ ∏q∈S,f q).trans prod
  have ew : (S.card:ℚ)+3 ≤ w := by exact_mod_cast high w hw
  have num := (div_le_iff₀ (by linarith : 0<(w:ℚ)-2-(S.card:ℚ))).mp hh
  have rr : (2097:ℚ)*((S.card:ℚ)+3) ≤ 4*((w:ℚ)-(S.card:ℚ)-2) := by linarith
  have nn := high w hw
  exact_mod_cast (show (2097:ℚ)*((S.card:ℚ)+3) ≤ 4*((w-S.card-2:ℕ):ℚ) by
    rw [Nat.cast_sub (by omega : 2≤w-S.card), Nat.cast_sub (by omega : S.card ≤ w)]
    exact rr)

/- The named unique 3-supplier makes a 2 modulo 3 binary recipient distinct
from 5 repeated. The seed divisibility itself may be supplied separately. -/
set_option maxRecDepth 6000 in
theorem repeated {n a : ℕ} {S : Finset ℕ} (npos : n≠0)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q ≠ 2 ∧ q^2∣n)
    (seed : 2^a+1 ∣ n)
    (guardThree : ∀ b ∈ n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b)
    {q : ℕ} (pr : q.Prime) (n2 : q ≠ 2) (n5 : q ≠ 5) (cm : q%3=2)
    (hd : q ∣ 2^a+1) : q ∈ S := by
  have dn := hd.trans seed
  have pf := Nat.mem_primeFactors.mpr ⟨pr,dn,npos⟩
  have pos := pr.factorization_pos_of_dvd npos dn
  have one : n.factorization q ≠ 1 := by
    intro he
    have forbid := guardThree q pf n5
    rw [he,pow_one] at forbid
    exact forbid (by omega)
  exact (hS q).mpr ⟨pr,n2,(pr.pow_dvd_iff_le_factorization npos).mpr (by omega)⟩

end RankExclusions


namespace RankExclusions
open Finset

set_option maxRecDepth 6000 in
theorem four_exclusions {n a p : ℕ} {S : Finset ℕ}
    (ha : a≠0) (hr : padicValNat 2 a=4) (npos : n≠0)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (seed : 2^a+1∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q∈({2,3,5,7,19,31,223,607} : Finset ℕ))
    (high : ∀ q ∈ S,S.card+3 ≤ q)
    (prod : (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (hp : p∈S) (out : ¬p∣2^a+1)
    (guardThree : ∀ b ∈ n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b) :
    ¬7∣a/2^4 ∧ ¬43∣a/2^4 := by
  constructor
  · intro h7
    have hd := (show 449∣2^(2^4*7)+1 by decide +kernel).trans (rank_dvd ha hr h7)
    exact (by decide : 449∉({2,3,5,7,19,31,223,607} : Finset ℕ))
      (small 449 (by decide) (hd.trans seed) (by decide))
  · intro h43
    have dst := rank_dvd ha hr h43
    have d1 := (show 65537∣2^(2^4*43)+1 by decide +kernel).trans dst
    have d2 := (show 2753∣2^(2^4*43)+1 by decide +kernel).trans dst
    have m1 := repeated npos hS seed guardThree (q:=65537) (by norm_num)
      (by decide) (by decide) (by decide) d1
    have m2 := repeated npos hS seed guardThree (q:=2753) (by norm_num)
      (by decide) (by decide) (by decide) d2
    have set2 : ({65537,2753}:Finset ℕ) ⊆ S.erase p := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_erase.mpr ⟨fun h => out (h ▸ d1),m1⟩
      · exact mem_erase.mpr ⟨fun h => out (h ▸ d2),m2⟩
    have co := card_le_card set2
    rw [show ({65537,2753}:Finset ℕ).card=2 by decide,card_erase_of_mem hp] at co
    have b := card_budget high prod m2
    omega

end RankExclusions


namespace RankExclusions
open Finset

/- Three distinct 2 modulo 3 recipients occur at or before the rank 13
stage when v₂(a)=6. Only finite integer reductions are needed. -/
set_option maxRecDepth 6000 in
theorem six_certificate :
    ∃ g h : ℕ, g.Prime ∧ h.Prime ∧ g%3=2 ∧ h%3=2 ∧
      g≠2 ∧ g≠5 ∧ h≠2 ∧ h≠5 ∧ g≠h ∧ g≠3329 ∧ h≠3329 ∧
      g∣2^(2^6*13)+1 ∧ h∣2^(2^6*13)+1 ∧ 3329∣2^(2^6*13)+1 := by
  let F : ℕ := 2^64+1
  let H : ℕ := (2^832+1)/(F*3329)
  obtain ⟨g,gp,gd,gm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 F
    (by dsimp only [H,F]; decide +kernel : F%3=2)
  obtain ⟨h,hp,hd,hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 H
    (by dsimp only [H,F]; decide +kernel : H%3=2)
  have diff : g≠h := by
    rintro rfl
    exact Nat.not_coprime_of_dvd_of_dvd gp.one_lt gd hd (by dsimp only [H,F]; decide +kernel : F.Coprime H)
  refine ⟨g,h,gp,hp,gm,hm,?_,?_,?_,?_,diff,?_,?_,?_,?_,by decide +kernel⟩
  · rintro rfl; exact (by dsimp only [H,F]; decide +kernel : ¬2∣F) gd
  · rintro rfl; exact (by dsimp only [H,F]; decide +kernel : ¬5∣F) gd
  · rintro rfl; exact (by dsimp only [H,F]; decide +kernel : ¬2∣H) hd
  · rintro rfl; exact (by dsimp only [H,F]; decide +kernel : ¬5∣H) hd
  · rintro rfl; exact (by dsimp only [H,F]; decide +kernel : ¬3329∣F) gd
  · rintro rfl; exact (by dsimp only [H,F]; decide +kernel : ¬3329∣H) hd
  · exact gd.trans (by dsimp only [H,F]; decide +kernel : F∣2^(2^6*13)+1)
  · exact hd.trans (by dsimp only [H,F]; decide +kernel : H∣2^(2^6*13)+1)

set_option maxRecDepth 6000 in
theorem six_exclusion {n a p : ℕ} {S : Finset ℕ}
    (ha : a≠0) (hr : padicValNat 2 a=6) (npos : n≠0)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (seed : 2^a+1∣n)
    (high : ∀ q ∈ S,S.card+3 ≤ q)
    (prod : (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097)
    (hp : p∈S) (out : ¬p∣2^a+1)
    (guardThree : ∀ b ∈ n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b) :
    ¬13∣a/2^6 := by
  intro h13
  have dst := rank_dvd ha hr h13
  obtain ⟨g,h,gp,rp,gm,rm,g2,g5,r2,r5,gh,gn,rn,dg,dh,dw⟩ := six_certificate
  have dg' := dg.trans dst
  have dh' := dh.trans dst
  have dw' := dw.trans dst
  have mg := repeated npos hS seed guardThree gp g2 g5 gm dg'
  have mh := repeated npos hS seed guardThree rp r2 r5 rm dh'
  have mw := repeated npos hS seed guardThree (q:=3329) (by norm_num) (by decide)
    (by decide) (by decide) dw'
  have sub : ({g,h,3329}:Finset ℕ) ⊆ S.erase p := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact mem_erase.mpr ⟨fun e => out (e ▸ dg'),mg⟩
    · exact mem_erase.mpr ⟨fun e => out (e ▸ dh'),mh⟩
    · exact mem_erase.mpr ⟨fun e => out (e ▸ dw'),mw⟩
  have co := card_le_card sub
  have c3 : ({g,h,3329}:Finset ℕ).card=3 := by simp [gh,gn,rn]
  rw [c3,card_erase_of_mem hp] at co
  have b := card_budget high prod mw
  omega

end RankExclusions


namespace RankExclusions
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1 (small_fermat_factor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2  

/- The previously certified small Fermat factor list and a single exceptional
factor in the thick product exclude the full top window independently of t. -/
set_option maxRecDepth 6000 in
theorem z_window {S : Finset ℕ} {z r g : ℕ}
    (rank : 4 ≤ r) (gp : g.Prime) (core : g ∣ Nat.fermatNumber r) (gs : g ∈ S)
    (least : ∀ q ∈ S, z ≤ q) (cap : S.card ≤ 44)
    (thick : 5001/5000 < (∏q∈S,(1+5/(q:ℚ)))) : z < 1088716 := by
  classical
  by_contra! large
  have zg := least g gs
  have big : 2000000 < g := by
    by_contra! small
    rcases small_fermat_factor rank gp (by omega) small core with h|h
    · split_ifs at h <;> omega
    · omega
  let F (q : ℕ) : ℚ := 1 + 5/(q:ℚ)
  have ant {b q : ℕ} (hb : 0 < b) (hq : b ≤ q) : F q ≤ F b := by
    have bp : 0 < (b:ℚ) := by exact_mod_cast hb
    have bq : (b:ℚ) ≤ q := by exact_mod_cast hq
    dsimp only [F]
    apply add_le_add (le_refl 1)
    apply (div_le_div_iff₀ (by linarith) bp).mpr
    linarith
  have ec : (S.erase g).card ≤ 43 := by rw [card_erase_of_mem gs]; omega
  have rest : (∏q∈S.erase g,F q) ≤ F 1088716 ^ 43 := by
    calc
      _ ≤ ∏_q∈S.erase g,F 1088716 := by
        apply prod_le_prod (fun q _ => by dsimp [F]; positivity)
        intro q hq
        exact ant (by decide) (large.trans (least q (mem_erase.mp hq).2))
      _ = F 1088716 ^ (S.erase g).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num [F]) ec
  have v : ∏q∈S,F q ≤ F 2000000 * F 1088716 ^ 43 := by
    rw [←mul_prod_erase S F gs]
    exact mul_le_mul (ant (by decide) big.le) rest
      (prod_nonneg (fun q _ => by dsimp [F]; positivity)) (by norm_num [F])
  have cut : F 2000000 * F 1088716 ^ 43 ≤ 5001/5000 := by
    dsimp only [F]
    decide +kernel
  exact (not_lt_of_ge (v.trans cut)) thick

/- Supply the Fermat witness needed by z_window using only the three-supplier
condition and the binary seed. -/
set_option maxRecDepth 6000 in
theorem z_window_of_seed {n a z r : ℕ} {S : Finset ℕ}
    (a0 : a≠0) (vr : padicValNat 2 a=r) (hr : 4≤r) (n0 : n≠0)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (seed : 2^a+1∣n)
    (guardThree : ∀ b ∈ n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b)
    (least : ∀ q ∈ S, z ≤ q) (cap : S.card ≤ 44)
    (thick : 5001/5000 < (∏q∈S,(1+5/(q:ℚ)))) : z < 1088716 := by
  obtain ⟨g,gm⟩ := FermatCore.core_nonempty (by omega : 0<r)
  obtain ⟨pf,res⟩ := mem_filter.mp gm
  have gp := Nat.prime_of_mem_primeFactors pf
  have gd := Nat.dvd_of_mem_primeFactors pf
  have g2 : g≠2 := fun e => (Nat.odd_fermatNumber r).not_two_dvd_nat (e ▸ gd)
  have g5 : g≠5 := by
    rintro rfl
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<5)
      (by decide : 5∣Nat.fermatNumber 1) gd
      (Nat.coprime_fermatNumber_fermatNumber (by omega : 1≠r))
  have seedF := FermatCore.core_dvd_seed a0
  rw [vr] at seedF
  exact z_window hr gp gd (repeated n0 hS seed guardThree gp g2 g5 res (gd.trans seedF))
    least cap thick

end RankExclusions


namespace RankExclusions
open Finset

/- With at most 84 divisors, the prime factors counted with multiplicity
number at most 83. Bounding each prime then bounds the whole integer. -/
set_option maxRecDepth 6000 in
theorem tau_power {u Q : ℕ} (hu : 1 < u) (hQ : 2 ≤ Q)
    (tau : u.divisors.card ≤ 84) (small : ∀ q ∈ u.primeFactors, q ≤ Q) :
    u ≤ Q^83 := by
  classical
  have pos : u ≠ 0 := by omega
  have count (P : Finset ℕ) :
      (∑ q ∈ P, u.factorization q) + 1 ≤ ∏ q ∈ P, (u.factorization q+1) := by
    induction P using Finset.induction_on with
    | empty => simp
    | @insert p P hp ih =>
      rw [sum_insert hp,prod_insert hp]
      calc
        _ ≤ (u.factorization p+1)*((∑ q ∈ P,u.factorization q)+1) := by
          rw [Nat.add_mul,Nat.mul_add,one_mul,mul_one]
          omega
        _ ≤ _ := Nat.mul_le_mul_left _ ih
  have h := count u.primeFactors
  rw [← Nat.card_divisors pos] at h
  have total : (∑q∈u.primeFactors,u.factorization q) ≤ 83 := by omega
  calc
    u = ∏q∈u.primeFactors,q^u.factorization q := Nat.prod_primeFactors_pow_factorization pos
    _ ≤ ∏q∈u.primeFactors,Q^u.factorization q := Finset.prod_le_prod'
      (fun q hq => Nat.pow_le_pow_left (small q hq) _)
    _ = Q^(∑q∈u.primeFactors,u.factorization q) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ Q^83 := Nat.pow_le_pow_right (by omega) total

end RankExclusions


namespace RankExclusions
open Polynomial

/- The entire evaluated layer at index 2b divides the b-th binary plus
component. This also transfers every prime-square divisor with its multiplicity. -/
set_option maxRecDepth 6000 in
theorem cyclo_dvd_plus {b k : ℕ} (hb : 0 < b)
    (hk : k ∣ (eval (2:ℤ) (cyclotomic (2*b) ℤ)).natAbs) : k ∣ 2^b+1 := by
  have mem : b ∈ (2*b).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left b 2,by omega⟩
  have layer := eval_dvd (x := (2:ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ mem)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at layer
  have eqn : (2:ℤ)^(2*b)-1 = ((2:ℤ)^b-1)*((2:ℤ)^b+1) := by
    rw [show 2*b=b*2 by omega,pow_mul]
    ring
  rw [eqn] at layer
  have nz : (2:ℤ)^b-1 ≠ 0 := by
    have gt : (1:ℤ) < 2^b := one_lt_pow₀ (by decide) hb.ne'
    omega
  have dv : eval (2:ℤ) (cyclotomic (2*b) ℤ) ∣ (2:ℤ)^b+1 :=
    (mul_dvd_mul_iff_left nz).mp layer
  have hd := (Int.natCast_dvd.mpr hk).trans dv
  exact_mod_cast hd

set_option maxRecDepth 6000 in
theorem cyclo_square {b q : ℕ} (hb : 0 < b)
    (hsq : q^2 ∣ (eval (2:ℤ) (cyclotomic (2*b) ℤ)).natAbs) : q^2 ∣ 2^b+1 :=
  cyclo_dvd_plus hb hsq

end RankExclusions


namespace RankExclusions
open Polynomial

/- Every nontrivial odd divisor index has layer norm 1 modulo 3,
regardless of the residue classes of its prime factors. -/
set_option maxRecDepth 6000 in
theorem cyclo_mod_three {r d : ℕ} (hr : 0<r) (hd : 1<d) (odd : Odd d) :
    (eval (2:ℤ) (cyclotomic (2*(2^r*d)) ℤ)).natAbs % 3 = 1 := by
  have no {p : ℕ} (pp : p.Prime) (k : ℕ) : p^k ≠ 2*d := by
    intro he
    have t : 2∣p^k := by rw [he]; exact dvd_mul_right 2 d
    have pe : 2=p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp
      (Nat.prime_two.dvd_of_dvd_pow t)
    obtain ⟨v,vp,vd⟩ := Nat.exists_prime_and_dvd (by omega : d≠1)
    have vdiv : v∣p^k := by rw [he]; exact vd.trans (dvd_mul_left d 2)
    have ve := (Nat.prime_dvd_prime_iff_eq vp pp).mp (vp.dvd_of_dvd_pow vdiv)
    have v2 := ve.trans pe.symm
    exact odd.not_two_dvd_nat (v2 ▸ vd)
  let P := cyclotomic (2*d) ℤ
  have atOne : eval (1:ℤ) P = 1 := eval_one_cyclotomic_not_prime_pow no
  let X : ℤ := 2^(2^r)
  have base : 1 ≡ X [ZMOD 3] := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    change 1 ≡ (2:ℤ)^((2:ℕ)^(k+1)) [ZMOD 3]
    rw [pow_succ, Nat.mul_comm (2^k) 2, pow_mul]
    simpa only [one_pow] using (show (1:ℤ) ≡ 2^2 [ZMOD 3] by decide).pow (2^k)
  have dr := base.dvd.trans (Polynomial.sub_dvd_eval_sub X 1 P)
  rw [atOne] at dr
  have eq : (eval X P)%3=1 := (Int.modEq_iff_dvd.mpr dr : 1 ≡ eval X P [ZMOD 3]).symm
  have nn : 0≤eval X P := Polynomial.cyclotomic_nonneg (2*d)
    (one_le_pow₀ (by decide : (1:ℤ)≤2))
  have absEq : ((eval X P).natAbs:ℤ)=eval X P := by rw [Int.natCast_natAbs,abs_of_nonneg nn]
  have nm : (eval X P).natAbs%3=1 := by
    rw [←absEq] at eq
    exact_mod_cast eq
  rw [show 2*(2^r*d)=(2*d)*2^r by ring,
    OMA.E1052R5H1.eval_cyclotomic_mul_pow ℤ 2 Nat.prime_two (2*d) (dvd_mul_right 2 d) r 2]
  exact nm

end RankExclusions


namespace RankExclusions

/- Adapted from @Pixelstorm44's tail_loss and separation in
reductions/Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3.lean, replacing
each increment one by five. -/
set_option maxRecDepth 6000 in
theorem five_separation (k M : ℕ) : ∃ C : ℕ, ∀ (s : Finset ℕ) (f : ℕ → ℕ) (a b : ℕ),
    s.card ≤ k → a ≤ M → b ≤ M →
    let U := ∏ p ∈ s, (f p+5)
    let V := ∏ p ∈ s, f p
    a*U < b*V → U ≤ C*(b*V-a*U) := by
  have tail_loss (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ)
    (hx : ∀ p ∈ s, x ≤ f p) :
    x * (∏ p ∈ s, (f p+5)) ≤ x * (∏ p ∈ s, f p) + 5*s.card * (∏ p ∈ s, (f p+5)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert y s hy ih =>
      have hi := ih (fun z hz => hx z (Finset.mem_insert_of_mem hz))
      have hxy := hx y (Finset.mem_insert_self ..)
      simp only [Finset.prod_insert hy, Finset.card_insert_of_notMem hy]
      nlinarith only [Nat.mul_le_mul_right (f y) hi,
        Nat.mul_le_mul_right (∏ z ∈ s, (f z+5)) (show x ≤ f y+5 by omega),
        Nat.zero_le (s.card * ∏ z ∈ s, (f z+5))]
  induction k generalizing M with
  | zero =>
    refine ⟨1, fun s f a b hk _ _ => ?_⟩
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    simp only [Finset.prod_empty, mul_one, one_mul]
    omega
  | succ k ih =>
    let T := 10*(k+1)*M
    obtain ⟨C,hC⟩ := ih (M*(T+5))
    refine ⟨max 2 ((T+5)*C), fun s f a b hk ha hb => ?_⟩
    dsimp only
    intro h
    by_cases hex : ∃ p ∈ s, f p ≤ T
    · obtain ⟨p,hp,hpT⟩ := hex
      rw [← Finset.mul_prod_erase s (fun i => f i+5) hp,
          ← Finset.mul_prod_erase s f hp] at h ⊢
      have hrem := hC (s.erase p) f (a*(f p+5)) (b*f p)
        (by rw [Finset.card_erase_of_mem hp]; omega)
        (Nat.mul_le_mul ha (by omega)) (Nat.mul_le_mul hb (by omega))
        (by simpa only [mul_assoc] using h)
      have hmul := Nat.mul_le_mul (show f p+5 ≤ T+5 by omega) hrem
      simp only [mul_assoc] at *
      exact hmul.trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (le_max_right ..))
    · let U := ∏ p ∈ s, (f p+5)
      let V := ∏ p ∈ s, f p
      change a*U < b*V at h
      change U ≤ _*(b*V-a*U)
      have hVU : V ≤ U := Finset.prod_le_prod' (fun p _ => (by omega : f p≤f p+5))
      have hab : a < b := by
        by_contra! hba
        exact (not_lt_of_ge (Nat.mul_le_mul hba hVU)) h
      have hcut := Nat.mul_le_mul_left (10*(k+1)) hb
      have hg := tail_loss s f (10*b*(k+1)) (fun p hp => by
        have hn : ¬ f p ≤ T := fun h => hex ⟨p,hp,h⟩
        dsimp [T] at hn
        nlinarith only [hn,hcut])
      change 10*b*(k+1)*U ≤ 10*b*(k+1)*V+5*s.card*U at hg
      have hcancel : (k+1)*(2*b*U) ≤ (k+1)*(2*b*V+U) := by
        nlinarith only [hg,Nat.mul_le_mul_right U hk]
      have h2 := Nat.le_of_mul_le_mul_left hcancel (Nat.succ_pos k)
      have h3 := Nat.mul_le_mul_right U (show a+1 ≤ b from hab)
      have hd := Nat.sub_add_cancel (Nat.le_of_lt h)
      apply le_trans _ (Nat.mul_le_mul_right _ (le_max_left 2 ((T+5)*C)))
      nlinarith only [h2,h3,hd]

end RankExclusions


namespace RankExclusions
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

/- Every marked residue-two binary recipient above five precedes an unmarked
one. The maximal residue-two binary recipient does not divide even a itself. -/
set_option maxRecDepth 6000 in
theorem larger_unmarked {n a q t : ℕ} {S : Finset ℕ} (n0 : n≠0)
    (a0 : 0<a) (ea : Even a) (ta : t∣a)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (seed : 2^a+1∣n)
    (guardThree : ∀ b ∈ n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b)
    (qs : q∈S) (q5 : 5<q) (qm : q%3=2) (qt : q∣t) (qb : q∣2^a+1) :
    ∃ h∈S, q<h ∧ h%3=2 ∧ h∣2^a+1 ∧ ¬h∣a ∧ ¬h∣t := by
  classical
  let W := S.filter (fun h => h%3=2 ∧ h∣2^a+1)
  have qw : q∈W := mem_filter.mpr ⟨qs,qm,qb⟩
  have ne : W.Nonempty := ⟨q,qw⟩
  let h := W.max' ne
  have hw : h∈W := max'_mem W ne
  obtain ⟨hs,hm,hb⟩ := mem_filter.mp hw
  have qh : q≤h := le_max' W q qw
  have pr := ((hS h).mp hs).1
  have unmarked : ¬h∣a := by
    intro ha
    obtain ⟨v,vp,vm,vb,_,hv⟩ := ExponentDescent.seed_successor a0 ea pr
      (pr.odd_of_ne_two (by omega)) hm ha hb
    have vs := repeated n0 hS seed guardThree vp (by omega) (by omega) vm vb
    have vw : v∈W := mem_filter.mpr ⟨vs,vm,vb⟩
    exact (not_lt_of_ge (le_max' W v vw)) hv
  refine ⟨h,hs,?_,hm,hb,unmarked,fun ht => unmarked (ht.trans ta)⟩
  exact lt_of_le_of_ne qh (fun e => unmarked (e ▸ qt.trans ta))

end RankExclusions


namespace BinaryPackets
open Finset Polynomial OMA.E1052R5H1

theorem input_primes {t : ℕ} {E : Finset ℕ} (res : ∀q∈E, q.Prime ∧ q%3=1)
    {q : ℕ} (hq : q.Prime) (hd : q∣∏ x∈E, x^t.factorization x) : q%3=1 := by
  obtain ⟨x,hx,div⟩ := (hq.prime.dvd_finsetProd_iff _).mp hd
  have h := res x hx
  have eq := (Nat.dvd_prime h.1).mp (hq.dvd_of_dvd_pow div)
  rcases eq with e|e
  · exact (hq.ne_one e).elim
  · simpa only [e] using h.2

theorem cyclo_packet {a r n d : ℕ} (apos : 0<a) (rank : padicValNat 2 a=r)
    (dd : d∣a/2^r) (d1 : 1<d) (seed : 2^a+1∣n) (n0 : n≠0)
    (rd : ∀q : ℕ,q.Prime → q∣d → q%3=1)
    (clean : ∀q∈n.primeFactors,orderOf (2:ZMod q)=2*(2^r*d) → n.factorization q=1 ∧ q%3=1) :
    let m := 2*(2^r*d)
    let F := (eval (2:ℤ) (cyclotomic m ℤ)).natAbs
    Squarefree F ∧ ∀q∈F.primeFactors,q%3=1 := by
  intro m F
  have bpos : 0<2^r*d := by positivity
  have big : 1 < m := by dsimp [m]; omega
  have binary : F ∣ 2^a+1 := (RankExclusions.cyclo_dvd_plus bpos (dvd_refl F)).trans
    (RankExclusions.rank_dvd apos.ne' rank dd)
  have each (q : ℕ) (hq : q.Prime) (dvd : q∣F) : (¬q^2∣F) ∧ q%3=1 := by
    have intD : (q:ℤ)∣eval (2:ℤ) (cyclotomic m ℤ) := Int.natCast_dvd.2 dvd
    have qt : q≠2 := by
      rintro rfl
      have hx := dvd.trans binary
      have ev := dvd_pow_self 2 apos.ne'
      omega
    by_cases im : q∣m
    · have imp := P_lemma 2 (by norm_num) m q (by omega) hq qt im intD
      have nd : ¬q∣2 := fun e => qt ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp e)
      have md := (hq.dvd_mul.mp im).resolve_left nd
      have inner := (hq.dvd_mul.mp md).resolve_left (fun e => nd (hq.dvd_of_dvd_pow e))
      refine ⟨?_,rd q hq inner⟩
      intro sq
      apply imp.2
      exact Int.natCast_dvd.2 (by exact_mod_cast sq)
    · let _ := Fact.mk hq
      let _ : NeZero (m:ZMod q) := ⟨by rw [Ne,ZMod.natCast_eq_zero_iff]; exact im⟩
      have hroot : IsRoot (cyclotomic m (ZMod q)) (2 : ZMod q) := by
        rw [IsRoot.def]
        have v := cyclotomic.eval_apply (2:ℤ) m (Int.castRingHom (ZMod q))
        simp only [eq_intCast, Int.cast_ofNat] at v
        rw [v,ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact intD
      have ord := ((isRoot_cyclotomic_iff).mp hroot).eq_orderOf.symm
      have full := layer_seed apos rank dd (by omega) hq ord
      have good := clean q (Nat.mem_primeFactors.mpr ⟨hq,full.trans seed,n0⟩) ord
      refine ⟨?_,good.2⟩
      intro sq
      have grow := (hq.pow_dvd_iff_le_factorization n0).mp ((sq.trans binary).trans seed)
      omega
  constructor
  · apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q pr sq
    have d1 : q∣F := (dvd_mul_right q q).trans sq
    exact (each q pr d1).1 (by simpa only [pow_two] using sq)
  · intro q mem
    exact (each q (Nat.prime_of_mem_primeFactors mem) (Nat.dvd_of_mem_primeFactors mem)).2

end BinaryPackets


namespace BinaryPackets
open Finset Polynomial OMA.E1052R5H1

theorem second_residue {F q : ℕ} (F1 : F%3=1) (pr : q.Prime) (qm : q%3=2)
    (v : F.factorization q=1) :
    ∃h, h.Prime ∧ h∣F ∧ h%3=2 ∧ h≠q := by
  have nz : F≠0 := by omega
  have eq := Nat.ordProj_mul_ordCompl_eq_self F q
  have non := Nat.not_dvd_ordCompl pr nz
  change q^F.factorization q*(F/q^F.factorization q)=F at eq
  change ¬q∣F/q^F.factorization q at non
  rw [v,pow_one] at eq non
  have m := congrArg (fun k : ℕ => k%3) eq
  change (q*(F/q))%3=F%3 at m
  rw [Nat.mul_mod,qm,F1] at m
  have bound := Nat.mod_lt (F/q) (by decide : 0<3)
  have val : (F/q)%3=2 := by omega
  obtain ⟨h,hh,hd,h2⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 (F/q) val
  refine ⟨h,hh,hd.trans ?_,h2,fun e => non (e ▸ hd)⟩
  calc F/q ∣ q*(F/q) := dvd_mul_left _ _
       _ = F := eq

theorem phi_order {m q : ℕ} (pr : q.Prime) (im : ¬q∣m) :
    q ∣ (eval (2:ℤ) (cyclotomic m ℤ)).natAbs ↔ orderOf (2:ZMod q)=m := by
  let _ := Fact.mk pr
  let _ : NeZero (m:ZMod q) := ⟨by rw [Ne,ZMod.natCast_eq_zero_iff]; exact im⟩
  have ev := cyclotomic.eval_apply (2:ℤ) m (Int.castRingHom (ZMod q))
  simp only [eq_intCast,Int.cast_ofNat] at ev
  have root : IsRoot (cyclotomic m (ZMod q)) (2:ZMod q) ↔
          q∣(eval (2:ℤ) (cyclotomic m ℤ)).natAbs := by
    rw [IsRoot.def,ev,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
  rw [←root,isRoot_cyclotomic_iff]
  exact ⟨fun h => h.eq_orderOf.symm,fun h => h ▸ IsPrimitiveRoot.orderOf _⟩

theorem wieferich_of_square {m q : ℕ} (div : m∣q-1)
    (sq : q^2∣(eval (2:ℤ) (cyclotomic m ℤ)).natAbs) :
    (q:ℤ)^2 ∣ (2:ℤ)^(q-1)-1 := by
  have h : (q:ℤ)^2∣eval (2:ℤ) (cyclotomic m ℤ) :=
    Int.natCast_dvd.2 (by exact_mod_cast sq)
  have e := eval_dvd (x:=(2:ℤ)) (cyclotomic.dvd_X_pow_sub_one m ℤ)
  simp only [eval_sub,eval_pow,eval_X,eval_one] at e
  apply (h.trans e).trans
  obtain ⟨j,ej⟩ := div
  rw [ej,pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow ((2:ℤ)^m) 1 j

end BinaryPackets


namespace BinaryPackets
open Finset Polynomial OMA.E1052R5H1

/-- With just three repeated primes, every primitive residue-two repeated
factor at a nontrivial 1 mod 3 divisor index is a base-two Wieferich prime. -/
theorem third_wieferich {n a r p g d : ℕ} {S : Finset ℕ} (a0 : 0<a)
    (rank : padicValNat 2 a=r) (rlo : 4≤r) (d1 : 1<d) (dd : d∣a/2^r) (od : Odd d)
    (classes : ∀v:ℕ,v.Prime → v∣d → v%3=1)
    (supp : ∀v,v∈S ↔ v.Prime ∧ v≠2 ∧ v^2∣n) (seed : 2^a+1∣n) (n0 : n≠0)
    (guardThree : ∀ b ∈ n.primeFactors, b≠5 → ¬3∣1+b^n.factorization b)
    (ps : p∈S) (miss : ¬p∣2^a+1) (gp : g.Prime) (gs : g∈S) (gf : g∣Nat.fermatNumber r)
    (pg : p≠g) (few : S.card≤3) {q : ℕ} (qs : q∈S)
    (ord : orderOf (2:ZMod q)=2*(2^r*d)) (res : q%3=2) :
      (q:ℤ)^2∣(2:ℤ)^(q-1)-1 := by
  classical
  let m := 2*(2^r*d)
  let F := (eval (2:ℤ) (cyclotomic m ℤ)).natAbs
  have F1 : F%3=1 := RankExclusions.cyclo_mod_three (by omega) d1 od
  have F0 : F≠0 := by omega
  have mp : 0 < m := by dsimp [m]; positivity
  have nindex (v : ℕ) (pr : v.Prime) (nt : v≠2) (cls : v%3=2) : ¬v∣m := by
    have nd : ¬v∣2 := fun h => nt ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    intro h
    have hv := (pr.dvd_mul.mp ((pr.dvd_mul.mp h).resolve_left nd)).resolve_left
      (fun e => nd (pr.dvd_of_dvd_pow e))
    have := classes v pr hv
    omega
  have qp := ((supp q).mp qs).1
  have qt := ((supp q).mp qs).2.1
  have qF : q∣F := (phi_order qp (nindex q qp qt res)).mpr ord
  by_contra non
  have sq : ¬q^2∣F := by
    let _ := Fact.mk qp
    exact fun dv => non (wieferich_of_square (dvd_sub_one_of_orderOf ord mp) dv)
  have val := qp.factorization_pos_of_dvd F0 qF
  have high : ¬2≤F.factorization q := fun e => sq ((qp.pow_dvd_iff_le_factorization F0).mpr e)
  obtain ⟨h,hp,hF,hr,hq⟩ := second_residue F1 qp res (by omega)
  have hd : h∣2^a+1 := (RankExclusions.cyclo_dvd_plus (b:=2^r*d) (by positivity) hF).trans
    (RankExclusions.rank_dvd a0.ne' rank dd)
  have ht : h≠2 := by
    rintro rfl
    have := dvd_pow_self 2 a0.ne'
    omega
  have ho := (phi_order hp (nindex h hp ht hr)).mp hF
  have hh : h≠5 := by
    let _ := Fact.mk hp
    have div := dvd_sub_one_of_orderOf ho mp
    have le := Nat.le_of_dvd (show 0<h-1 by have := hp.two_le; omega) div
    have low : 16≤2^r := Nat.pow_le_pow_right (by decide : 0<2) rlo
    have large : 16≤2^r*d := low.trans (Nat.le_mul_of_pos_right _ (by omega))
    change 2*(2^r*d)≤h-1 at le
    omega
  have hs := RankExclusions.repeated n0 supp seed guardThree hp ht hh hr hd
  have qd := layer_seed a0 rank dd (by omega) qp ord
  have avoid (v:ℕ) (vs:v∈S) (vo:orderOf (2:ZMod v)=m) (vd:v∣2^a+1) :
      v∈(S.erase p).erase g := by
    apply mem_erase.mpr
    exact ⟨fun e => core_outside gp gf d1 (e ▸ vo),mem_erase.mpr ⟨fun e => miss (e ▸ vd),vs⟩⟩
  have inc : 1<((S.erase p).erase g).card := one_lt_card.mpr ⟨h,avoid h hs ho hd,q,avoid q qs ord qd,hq⟩
  have ca := card_erase_add_one ps
  have cb := card_erase_add_one (mem_erase.mpr ⟨pg.symm,gs⟩ : g∈S.erase p)
  omega

end BinaryPackets


namespace RankExclusions
open Finset

theorem critical_bound : ∃ L : ℕ, ∀ (S : Finset ℕ), S.card≤44 → (∀q∈S,Odd q) →
    (5001/5000:ℚ) < ∏q∈S,(1+5/(q:ℚ)) → ∀q∈S,
    (∏v∈S.erase q,(1+5/(v:ℚ))) ≤ 5001/5000 → q≤L := by
  classical
  obtain ⟨C,sep⟩ := five_separation 44 5001
  refine ⟨25000*C,?_⟩
  intro S card odd thick q qs sub
  let E := S.erase q
  let U := ∏v∈E,(v+5)
  let V := ∏v∈E,v
  have positive (v : ℕ) (vs : v∈S) : 0<v := by
    have ov := odd v vs
    obtain ⟨k,hk⟩ := ov
    omega
  have eq : (∏v∈E,(1+5/(v:ℚ)))=(U:ℚ)/V := by
    calc
      _ = ∏v∈E, ((v:ℚ)+5)/v := by
        apply prod_congr rfl
        intro v hv
        have vp : 0<(v:ℚ) := by exact_mod_cast positive v (mem_erase.mp hv).2
        field_simp
      _ = _ := by simp [U,V,Finset.prod_div_distrib]
  have Vp : 0<V := Finset.prod_pos fun v hv => positive v (mem_erase.mp hv).2
  have vq : (0:ℚ)<V := by exact_mod_cast Vp
  change (∏v∈E,(1+5/(v:ℚ)))≤5001/5000 at sub
  rw [eq] at sub
  have smallQ := (div_le_div_iff₀ vq (by norm_num : (0:ℚ)<5000)).mp sub
  have small : 5000*U≤5001*V := by exact_mod_cast (show (5000:ℚ)*U≤5001*V by linarith)
  have Vodd : Odd V := Nat.not_even_iff_odd.mp (fun ev => by
    obtain ⟨v,hv,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (even_iff_two_dvd.mp ev : 2∣V)
    exact (odd v (mem_erase.mp hv).2).not_two_dvd_nat dv)
  have diff : 5000*U≠5001*V := by
    have hb : Odd (5001*V) := (by decide : Odd (5001:ℕ)).mul Vodd
    obtain ⟨k,h⟩ := hb
    omega
  have strict := lt_of_le_of_ne small diff
  have bounded : U≤C*(5001*V-5000*U) :=
    sep E id 5000 5001 ((card_le_card (erase_subset q S)).trans card) (by decide) (by decide) strict
  rw [←mul_prod_erase S (fun v => (1+5/(v:ℚ))) qs] at thick
  change 5001/5000 < (1+5/(q:ℚ))*(∏v∈E,(1+5/(v:ℚ))) at thick
  rw [eq] at thick
  have qp : (0:ℚ)<q := by exact_mod_cast positive q qs
  have mulQ : (5001:ℚ)*q*V < 5000*(q+5)*U := by
    field_simp at thick
    linarith
  have cross : 5001*q*V < 5000*(q+5)*U := by exact_mod_cast mulQ
  have b := Nat.mul_le_mul_left 25000 bounded
  have gap := Nat.sub_add_cancel strict.le
  have gpos := Nat.sub_pos_of_lt strict
  by_contra! contrary
  have bad := Nat.mul_le_mul_right (5001*V-5000*U) contrary.le
  nlinarith only [cross,b,gap,bad,congrArg (q*·) gap]

end RankExclusions


namespace BinaryPackets
open Finset

-- The multiplicative-order argument exponent_or_wieferich below is by
-- @cbastean, in Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R1.
theorem exponent_or_wieferich {p r e : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (he : e ≠ 0)
    (h : p^2 ∣ 1+r^e) : p ∣ e ∨ r^(p-1) ≡ 1 [MOD p^2] := by
  by_cases hpe : p ∣ e
  · exact Or.inl hpe
  right
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hzero := (ZMod.natCast_eq_zero_iff (1+r^e) (p^2)).mpr h
  push_cast at hzero
  have hneg : (r : ZMod (p^2))^e = -1 := by linear_combination hzero
  have hr := (isUnit_pow_iff he).mp (show IsUnit ((r : ZMod (p^2))^e) by rw [hneg]; exact isUnit_one.neg)
  obtain ⟨u,hu⟩ := hr
  have ho : orderOf u ∣ 2*e := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    push_cast
    rw [hu, Nat.mul_comm 2 e, pow_mul, hneg]
    norm_num
  have hoc : (orderOf u).Coprime p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    rcases hp.dvd_mul.mp (hd.trans ho) with hd | hd
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
    · exact hpe hd
  have hcard := orderOf_dvd_card (x := u)
  have ht : (p^2).totient = p*(p-1) := by simpa using Nat.totient_prime_pow_succ hp 1
  rw [ZMod.card_units_eq_totient, ht] at hcard
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (hoc.dvd_of_dvd_mul_left hcard)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← hu]
  exact congrArg Units.val hpow



theorem donor_or_exponent {n a r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (a0 : 0<a) (rank : padicValNat 2 a=r)
    (pr : q.Prime) (qt : q≠2) (qs : q^2∣n)
    (nw : ¬(q:ℤ)^2∣(2:ℤ)^(q-1)-1) :
    q∣a/2^r ∨ ∃ b∈n.primeFactors,b≠2 ∧ b≠q ∧ q∣1+b^n.factorization b := by
  by_cases got : ∃ b∈n.primeFactors,b≠2 ∧ b≠q ∧ q∣1+b^n.factorization b
  · exact Or.inr got
  left
  let P := n.primeFactors.erase 2
  let f (b : ℕ) := 1+b^n.factorization b
  have no : ¬q∣ ∏b∈P,f b := by
    intro div
    obtain ⟨b,bm,bq⟩ := (pr.prime.dvd_finsetProd_iff _).mp div
    obtain ⟨bt,bn⟩ := mem_erase.mp bm
    apply got
    refine ⟨b,bn,bt,?_,bq⟩
    intro be
    subst b
    have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors bn)
    have other := dvd_pow_self q pos.ne'
    change q∣1+q^n.factorization q at bq
    exact pr.not_dvd_one ((Nat.dvd_add_iff_left other).mpr bq)
  have mem2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    dvd_of_one_le_padicValNat (ha ▸ a0),hn.2.ne'⟩
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  change (∏ b∈n.primeFactors,f b)=2*n at eq
  rw [←mul_prod_erase n.primeFactors f mem2] at eq
  have dv : q^2∣f 2 * ∏b∈P,f b := eq ▸ qs.trans (dvd_mul_left _ _)
  have src := ((pr.coprime_iff_not_dvd.mpr no).pow_left 2).dvd_of_dvd_mul_right dv
  change q^2∣1+2^n.factorization 2 at src
  rw [Nat.factorization_def n Nat.prime_two,←ha] at src
  rcases exponent_or_wieferich pr qt a0.ne' src with div|wf
  · have mult := (split_exponent a0 rank).2
    rw [←mult] at div
    exact (pr.dvd_mul.mp div).resolve_left (fun v => qt
      ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow v)))
  · exfalso
    apply nw
    have eqz : (2:ℤ)^(q-1) ≡ 1 [ZMOD (q:ℤ)^2] := by exact_mod_cast wf
    exact Int.dvd_neg.mp (by simpa only [neg_sub] using Int.modEq_iff_dvd.mp eqz) 

end BinaryPackets


namespace BinaryPackets
open Finset
theorem marked_class {a r t u q : ℕ} (t0 : t≠0) (pr : q.Prime) (div : q∣t)
    (ord : orderOf (2:ZMod q)=2*(2^r*u)) (u1 : 1<u)
    (prod : u = ∏x∈(t.primeFactors.filter (fun x => ¬(x%3=2 ∧ x∣2^a+1))).filter
      (fun x => x%3=1), x^t.factorization x) : q%3=2 := by
  let _ := Fact.mk pr
  have up := Nat.le_mul_of_pos_left u (by positivity : 0<2^r)
  have posU : 0<u := by omega
  have dv := OMA.E1052R5H1.dvd_sub_one_of_orderOf ord (by positivity)
  have le := Nat.le_of_dvd (show 0<q-1 by have := pr.two_le; omega) dv
  have qbig : u<q := by omega
  have not3 : ¬3∣q := by
    intro h
    have e := (Nat.dvd_prime pr).mp h
    omega
  by_contra! wrong
  have qr : q%3=1 := by omega
  have tq := Nat.mem_primeFactors.mpr ⟨pr,div,t0⟩
  have qe : q∈(t.primeFactors.filter (fun x => ¬(x%3=2 ∧ x∣2^a+1))).filter
      (fun x => x%3=1) := mem_filter.mpr ⟨mem_filter.mpr ⟨tq,fun h => by have := h.1; omega⟩,qr⟩
  have power := dvd_pow_self q (pr.factorization_pos_of_dvd t0 div).ne'
  have divides : q∣u := by
    rw [prod]
    exact power.trans (dvd_prod_of_mem (fun x => x^t.factorization x) qe)
  exact qbig.not_ge (Nat.le_of_dvd (by omega) divides)
end BinaryPackets


namespace BinaryPackets
theorem endpoint {n a r q u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha:a=padicValNat 2 n)
    (a0:0<a) (even:Even a) (rank:padicValNat 2 a=r) (rlo:4≤r)
    (sup:∀v,v∈S ↔ v.Prime ∧ v≠2 ∧ v^2∣n) (seed:2^a+1∣n)
    (guardThree : ∀b∈n.primeFactors,b≠5 → ¬3∣1+b^n.factorization b)
    (qs:q∈S) (u1:1<u) (ud:u∣a/2^r) (t0:a/2^r≠0)
    (prod:u=∏x∈((a/2^r).primeFactors.filter (fun x=>¬(x%3=2 ∧ x∣2^a+1))).filter
      (fun x=>x%3=1),x^(a/2^r).factorization x)
    (ord:orderOf (2:ZMod q)=2*(2^r*u)) :
    ∃w∈S, q≤w ∧ w∣2^a+1 ∧ (q<w → w%3=2 ∧ ¬w∣a/2^r) ∧
      ((w:ℤ)^2∣(2:ℤ)^(w-1)-1 ∨ ∃b∈n.primeFactors,b≠2 ∧ b≠w ∧ w∣1+b^n.factorization b) := by
  have qp := (sup q).mp qs
  have qb := layer_seed a0 rank ud (by omega) qp.1 ord
  by_cases qw : (q:ℤ)^2∣(2:ℤ)^(q-1)-1
  · exact ⟨q,qs,le_rfl,qb,fun h=>False.elim (Nat.lt_irrefl q h),Or.inl qw⟩
  rcases donor_or_exponent hn ha a0 rank qp.1 qp.2.1 qp.2.2 qw with qt|donor
  · have qm := marked_class t0 qp.1 qt ord u1 prod
    let _ := Fact.mk qp.1
    have positiveU : 0<u := by omega
    have dv := OMA.E1052R5H1.dvd_sub_one_of_orderOf ord (by positivity)
    have le := Nat.le_of_dvd (show 0<q-1 by have := qp.1.two_le; omega) dv
    have large : 16≤2^r*u := (show 16≤2^r from Nat.pow_le_pow_right (by decide : 0<2) rlo).trans
      (Nat.le_mul_of_pos_right _ positiveU)
    have ta : a/2^r∣a := ⟨2^r,by rw [Nat.mul_comm]; exact (split_exponent a0 rank).2.symm⟩
    obtain ⟨w,ws,lt,wm,wb,_,wt⟩ := RankExclusions.larger_unmarked hn.2.ne' a0 even ta sup
      seed guardThree qs (by omega) qm qt qb
    refine ⟨w,ws,lt.le,wb,fun _=>⟨wm,wt⟩,?_⟩
    by_cases wf : (w:ℤ)^2∣(2:ℤ)^(w-1)-1
    · exact Or.inl wf
    · have wp := (sup w).mp ws
      exact Or.inr ((donor_or_exponent hn ha a0 rank wp.1 wp.2.1 wp.2.2 wf).resolve_left wt)
  · exact ⟨q,qs,le_rfl,qb,fun h=>False.elim (Nat.lt_irrefl q h),Or.inr donor⟩
end BinaryPackets


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H4_R1
open Finset BinaryPackets
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2

def H1 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
    (∀ q : ℕ, q.Prime → q ∣ a/2^r → q ∣ 2^a+1 → q ∈ S) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
      let t := a/2^r
      let T := t.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      let u := ∏ q ∈ T.filter (fun q => q%3=1), q^t.factorization q
      z<1088716 → (r=4 → ¬7∣t ∧ ¬43∣t) → (r=6 → ¬13∣t) →
      u.divisors.card≤84 → (∃ q∈S,orderOf (2:ZMod q)=2*(2^r*u) ∧ (5001/5000:ℚ)<(∏v∈S.erase q,(1+5/(v:ℚ))) ∧ (S.card≤3 → q%3=2 → (q:ℤ)^2∣(2:ℤ)^(q-1)-1) ∧ (∃w∈S,q≤w ∧ w∣2^a+1 ∧ (q<w → w%3=2 ∧ ¬w∣t) ∧ ((w:ℤ)^2∣(2:ℤ)^(w-1)-1 ∨ ∃ b∈n.primeFactors,b≠2 ∧ b≠w ∧ w∣1+b^n.factorization b))) → ∀ q∈u.primeFactors,q≤U

def H2 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
    (∀ q : ℕ, q.Prime → q ∣ a/2^r → q ∣ 2^a+1 → q ∈ S) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
      let t := a/2^r
      let T := t.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      let u := ∏ q ∈ T.filter (fun q => q%3=1), q^t.factorization q
      z<1088716 → (r=4 → ¬7∣t ∧ ¬43∣t) → (r=6 → ¬13∣t) →
      ∀ d, d∣u → u≤d*d → 1<d → (∃ q∈n.primeFactors,orderOf (2:ZMod q)=2*(2^r*d)) →
      (∀ q∈n.primeFactors,orderOf (2:ZMod q)=2*(2^r*d) →
        n.factorization q=1 ∧ q%3=1 ∧ ¬q∣t ∧ 2*(2^r*d)∣q-1) →
      let F := (Polynomial.eval (2:ℤ) (Polynomial.cyclotomic (2*(2^r*d)) ℤ)).natAbs
      Squarefree F → (∀ q∈F.primeFactors,q%3=1) → d≤U


set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 z r p
  obtain ⟨U,A⟩ := h1 z r p
  obtain ⟨V,B⟩ := h2 z r p
  obtain ⟨L,critical⟩ := RankExclusions.critical_bound
  refine ⟨max L (max 1 (max ((max 2 U)^83) (V^2))),?_⟩
  intro n hn a S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card zin zm zlo zhi pin phi nf miss supply pure pr3 pr5 pr7 pr19 bal
  let t := a/2^r
  let T := t.primeFactors.filter (fun q => ¬(q%3=2 ∧ q∣2^a+1))
  let E := T.filter (fun q => q%3=1)
  let u := ∏ q∈E,q^t.factorization q
  change u ≤ max L (max 1 (max ((max 2 U)^83) (V^2)))
  by_cases tiny : u≤1
  · exact tiny.trans ((le_max_left ..).trans (le_max_right ..))
  have pos : 0<a := lt_of_lt_of_le (by decide : 0<48) age
  have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1.seed_dvd hn pos
  have rlo : 4≤r := rank ▸ (padicValNat_dvd_iff_le pos.ne').mp (show 2^4∣a from h16)
  have lim := RankExclusions.z_window_of_seed pos.ne' rank rlo hn.2.ne' hS seed pr3 zm card mass
  have four (hr : r=4) : ¬7∣t ∧ ¬43∣t := by
    have h := RankExclusions.four_exclusions (p:=p) pos.ne' (rank.trans hr) hn.2.ne' hS
      seed excl (fun q hq => (low q hq).2) rat pin miss pr3
    simpa only [t,hr] using h
  have six (hr : r=6) : ¬13∣t := by
    have h := RankExclusions.six_exclusion (p:=p) pos.ne' (rank.trans hr) hn.2.ne' hS seed
      (fun q hq => (low q hq).2) rat pin miss pr3
    simpa only [t,hr] using h
  have c := FermatCore.mandatory hn hS (fun q hq => (low q hq).1) h5 h16 pos
  change (((Nat.fermatNumber (padicValNat 2 a)).primeFactors.filter _).Nonempty ∧ _) at c
  rw [rank] at c
  obtain ⟨g,gm⟩ := c.1
  have gs := c.2 gm
  have gf := Nat.dvd_of_mem_primeFactors (mem_filter.mp gm).1
  have gp := Nat.prime_of_mem_primeFactors (mem_filter.mp gm).1
  have pg : p≠g := fun eq => nf (eq ▸ gf)
  have oddPart : Odd t := (split_exponent pos rank).1
  have tn : t≠0 := by intro e; rw [e] at oddPart; exact (by decide : ¬Odd (0:ℕ)) oddPart
  have ud : u∣t := part_dvd tn E (fun q hq => (mem_filter.mp (mem_filter.mp hq).1).1)
  have cases := alternative pos rank rlo ud (Nat.lt_of_not_ge tiny) gp gf gs pin miss pg
    seed hn.2.ne' hS card
  rcases cases with ⟨cnt,rep⟩ | ⟨d,du,large,d1,w,only⟩
  · obtain ⟨q,qs,ord⟩ := rep
    have qp := ((hS q).mp qs).1
    have coreRem : (5001/5000:ℚ)<(∏v∈S.erase q,(1+5/(v:ℚ))) ∨ q≤L :=
      if ok : (5001/5000:ℚ)<(∏v∈S.erase q,(1+5/(v:ℚ))) then Or.inl ok else Or.inr
        (critical S card (fun v vs => ((hS v).mp vs).1.odd_of_ne_two ((hS v).mp vs).2.1)
          mass q qs (le_of_not_gt ok))
    rcases coreRem with heavy|bounded
    · have odds : Odd u := by
        obtain ⟨k,hk⟩ := ud
        rw [hk] at oddPart
        exact (Nat.odd_mul.mp oddPart).1
      have classes (v : ℕ) (vp : v.Prime) (vd : v∣u) : v%3=1 :=
        input_primes (t:=t) (E:=E) (fun x xm => ⟨Nat.prime_of_mem_primeFactors
          (mem_filter.mp (mem_filter.mp xm).1).1,(mem_filter.mp xm).2⟩) vp vd
      have wf := third_wieferich pos rank rlo (Nat.lt_of_not_ge tiny) ud odds classes hS seed
        hn.2.ne' pr3 pin miss gp gs gf pg (q:=q)
      have ea : Even a := even_iff_two_dvd.mpr ((by decide : 2∣16).trans h16)
      have lift := endpoint hn rfl pos ea rank rlo hS seed pr3 qs (Nat.lt_of_not_ge tiny) ud tn
        (a:=a) rfl ord
      have small := A n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card zin zm zlo zhi pin phi nf miss supply pure pr3 pr5 pr7 pr19 bal lim four six cnt
        ⟨q,qs,ord,heavy,(fun few res => wf few qs ord res),lift⟩
      have bound := RankExclusions.tau_power (Nat.lt_of_not_ge tiny) (le_max_left 2 U) cnt
        (fun v hv => (small v hv).trans (le_max_right 2 U))
      exact bound.trans (((le_max_left _ (V^2)).trans (le_max_right ..)).trans (le_max_right ..))
    · let _ := Fact.mk qp
      have posU : 0<u := by omega
      have dv := OMA.E1052R5H1.dvd_sub_one_of_orderOf ord (by positivity)
      have le := Nat.le_of_dvd (show 0<q-1 by have := qp.two_le; omega) dv
      have up := Nat.le_mul_of_pos_left u (by positivity : 0<2^r)
      exact (show u≤L by omega).trans (le_max_left ..)
  · have clean (q : ℕ) (qm : q∈n.primeFactors) (ord : orderOf (2:ZMod q)=2*(2^r*d)) :
        n.factorization q=1 ∧ q%3=1 ∧ ¬q∣t ∧ 2*(2^r*d)∣q-1 := by
      have simple := only q qm ord
      exact ⟨simple,simple_info pos rank rlo (by omega) (du.trans ud) qm ord simple pr3 pure hS⟩
    have classD (q : ℕ) (pr : q.Prime) (qd : q∣d) : q%3=1 := by
      apply input_primes (t:=t) (E:=E) _ pr (qd.trans du)
      intro x xm
      exact ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp xm).1).1,(mem_filter.mp xm).2⟩
    have cq := cyclo_packet pos rank (du.trans ud) d1 seed hn.2.ne' classD
      (fun q qm ord => ⟨(clean q qm ord).1,(clean q qm ord).2.1⟩)
    have short := B n hn S hS ns low rat h3 h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card zin zm zlo zhi pin phi nf miss supply pure pr3 pr5 pr7 pr19 bal lim four six d du large d1 w clean cq.1 cq.2
    have square : u≤V^2 := large.trans (by simpa only [pow_two] using Nat.mul_le_mul short short)
    exact square.trans (((le_max_right ((max 2 U)^83) _).trans (le_max_right ..)).trans (le_max_right ..))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1_H4_R1

