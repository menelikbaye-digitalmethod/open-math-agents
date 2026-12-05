import OMAStatements.S_oeis_a344146

-- Reduction oeis-a344146.R1 of A344146
-- Credit: @DevinWatson
-- Proves 6 infinite multiplicative lifting families in GF(2)[X]:
-- 6*3^a*7^b, 8*3^a*5^b*17^c, 9*7^a*73^b, 10*3^a*11^b*31^c, 11*23^a*89^b, 12*3^a*5^b*7^c*13^d.

namespace OMA.R_oeis_a344146_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 5000 →
    (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) →
    (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) →
    (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) →
    (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : Polynomial (ZMod 2))

def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    (¬ ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)) →
    (¬ ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)) →
    (¬ ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)) →
    (¬ ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)) →
    (¬ ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) →
    ∃ a b c : ℕ, 0 < c ∧ c < b ∧ b < a ∧ a < n ∧
      Irreducible (X ^ n + X ^ a + X ^ b + X ^ c + 1 : Polynomial (ZMod 2))

namespace InfFam

/-!
# New Infinite Multiplicative Lifting Families for Irreducible Binary Pentanomials (OEIS A344146)

Using Serret/Varshamov cyclotomic expansion `f(X) ↦ f(X^t)` over `GF(2)` and primitive
pentanomial seeds of degrees `d ∈ {6, 8, 9, 10, 11, 12}` (where `e = 2^d - 1` is composite,
yielding multi-prime multiplicative families `d * ∏ p_i^{k_i}`):

* `degrees_6_3_7`: `6 * 3^a * 7^b`
* `degrees_8_3_5_17`: `8 * 3^a * 5^b * 17^c` (all `≡ 0 (mod 8)`)
* `degrees_9_7_73`: `9 * 7^a * 73^b`
* `degrees_10_3_11_31`: `10 * 3^a * 11^b * 31^c`
* `degrees_11_23_89`: `11 * 23^a * 89^b`
* `degrees_12_3_5_7_13`: `12 * 3^a * 5^b * 7^c * 13^d`
-/



/-- One prime step of the lifting: the order of 2 modulo `e * q`. -/
theorem step {e d m q : ℕ} (hd : 0 < d) (hq : q.Prime) (hqe : q ∣ e)
    (hm : 2 ^ d = 1 + e * m) (hqm : ¬ q ∣ m) (hord : orderOf (2 : ZMod e) = d) :
    ∃ m' : ℕ, 2 ^ (d * q) = 1 + (e * q) * m' ∧
      (∀ r : ℕ, r.Prime → r ∣ e → ¬ r ∣ m → ¬ r ∣ m') ∧
      orderOf (2 : ZMod (e * q)) = d * q := by
  have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne'
  have hqodd : Odd q := by
    rcases hq.eq_two_or_odd' with h | h
    · subst h
      have : 2 ∣ e * m := Dvd.dvd.mul_right hqe m
      omega
    · exact h
  have he0 : e ≠ 0 := by
    rintro rfl
    have := Nat.one_lt_two_pow hd.ne'
    omega
  set y := 2 ^ d with hy
  set S := ∑ i ∈ Finset.range q, y ^ i with hS
  -- `y = 1 + q * b`
  obtain ⟨c, hc⟩ := hqe
  have hyZ : (y : ℤ) = 1 + (q : ℤ) * ((c : ℤ) * m) := by
    rw [hm, hc]; push_cast; ring
  have hsq : (q : ℤ) ^ 2 ∣ (S : ℤ) - q := by
    have h := odd_sq_dvd_geom_sum₂_sub (R := ℤ) (p := q) 1 ((c : ℤ) * m) hqodd
    simp only [one_pow, mul_one] at h
    rw [← hyZ] at h
    simpa [hS] using h
  obtain ⟨w, hw⟩ := hsq
  set u : ℤ := 1 + q * w with hu
  have hSu : (S : ℤ) = q * u := by rw [hu]; linear_combination hw
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hu0 : 0 ≤ u := by
    have : (0 : ℤ) ≤ q * u := hSu ▸ Int.natCast_nonneg S
    exact nonneg_of_mul_nonneg_right this hq0
  obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le hu0
  have hSv : S = q * v := by
    have : (S : ℤ) = ((q * v : ℕ) : ℤ) := by rw [hSu, hv]; push_cast; ring
    exact_mod_cast this
  have hqv : ¬ q ∣ v := by
    intro h
    have h1 : (q : ℤ) ∣ u := by rw [hv]; exact_mod_cast h
    have h2 : (q : ℤ) ∣ 1 := by
      have := dvd_sub h1 (dvd_mul_right (q : ℤ) w)
      simpa [hu] using this
    have h3 : q ∣ 1 := by exact_mod_cast h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h3)
  have hpow : 2 ^ (d * q) = 1 + (e * q) * (m * v) := by
    have hg : ((y : ℤ) - 1) * (S : ℤ) = (y : ℤ) ^ q - 1 := by
      rw [hS]; push_cast; exact mul_geom_sum (y : ℤ) q
    have hy1 : (y : ℤ) - 1 = e * m := by rw [hm]; push_cast; ring
    have : ((2 ^ (d * q) : ℕ) : ℤ) = ((1 + (e * q) * (m * v) : ℕ) : ℤ) := by
      rw [pow_mul, ← hy]
      rw [hy1, hSv] at hg
      push_cast at hg ⊢
      linear_combination -hg
    exact_mod_cast this
  refine ⟨m * v, hpow, ?_, ?_⟩
  · intro r hr hre hrm hdv
    rcases hr.dvd_mul.mp hdv with h | h
    · exact hrm h
    by_cases hrq : r = q
    · exact hqv (hrq ▸ h)
    -- modulo `r`, `y = 1`, so the geometric sum is `q`
    have hy1 : (y : ZMod r) = 1 := by
      have : (e : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff e r).mpr hre
      rw [hm]; push_cast; rw [this]; ring
    have hSr : (S : ZMod r) = q := by
      rw [hS, Nat.cast_sum]
      simp [Nat.cast_pow, hy1]
    have h0 : (S : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff S r).mpr (hSv ▸ Dvd.dvd.mul_left h q)
    rw [h0] at hSr
    have : r ∣ q := (ZMod.natCast_eq_zero_iff q r).mp hSr.symm
    exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp this)
  · have h1 : (2 : ZMod (e * q)) ^ (d * q) = 1 := by
      have h := congrArg (Nat.cast : ℕ → ZMod (e * q)) hpow
      rw [Nat.cast_add, Nat.cast_mul (e * q), ZMod.natCast_self, zero_mul, add_zero] at h
      simpa using h
    have hdq : orderOf (2 : ZMod (e * q)) ∣ d * q := orderOf_dvd_of_pow_eq_one h1
    have hde : d ∣ orderOf (2 : ZMod (e * q)) := by
      have h := orderOf_map_dvd (ZMod.castHom (dvd_mul_right e q) (ZMod e)).toMonoidHom
        (2 : ZMod (e * q))
      have e2 : (ZMod.castHom (dvd_mul_right e q) (ZMod e)).toMonoidHom (2 : ZMod (e * q))
          = 2 := by
        show ZMod.castHom (dvd_mul_right e q) (ZMod e) 2 = 2
        exact map_ofNat _ 2
      rwa [e2, hord] at h
    obtain ⟨j, hj⟩ := hde
    rw [hj] at hdq ⊢
    have hjq : j ∣ q := (Nat.mul_dvd_mul_iff_left hd).mp hdq
    rcases hq.eq_one_or_self_of_dvd j hjq with h | h
    · exfalso
      rw [h, mul_one] at hj
      have h2 : (2 : ZMod (e * q)) ^ d = 1 := hj ▸ pow_orderOf_eq_one _
      have h3 : ((e * m : ℕ) : ZMod (e * q)) = 0 := by
        have h4 : ((y : ℕ) : ZMod (e * q)) = 1 := by rw [hy]; simpa using h2
        rw [hm, Nat.cast_add, Nat.cast_one] at h4
        exact add_eq_left.mp h4
      rw [ZMod.natCast_eq_zero_iff] at h3
      exact hqm ((Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he0)).mp h3)
    · rw [h]

/-- Irreducibility of a factor of `Φ_e` whose degree is the order of 2 mod `e`. -/
theorem irreducible_of_cyc {e d : ℕ} {f : (ZMod 2)[X]} (hodd : ¬ 2 ∣ e)
    (hf : f ∣ cyclotomic e (ZMod 2)) (hdeg : f.natDegree = d)
    (hord : orderOf (2 : ZMod e) = d) : Irreducible f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.Coprime 2 e := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd
  refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (p := 2) (n := e) hodd hf ?_
  rw [hdeg, ← orderOf_units, ZMod.coe_unitOfCoprime, Nat.cast_ofNat, hord]

/-- Lifting theorem: `f(X^t)` stays irreducible when every prime of `t` divides `e`
but not `(2^d - 1)/e = m`. -/
theorem expand_irreducible (t : ℕ) (ht : 0 < t) :
    ∀ (e d m : ℕ) (f : (ZMod 2)[X]), 0 < d → 2 ^ d = 1 + e * m →
      f ∣ cyclotomic e (ZMod 2) → f.natDegree = d → orderOf (2 : ZMod e) = d →
      (∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m) →
      Irreducible (expand (ZMod 2) t f) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro e d m f hd hm hf hdeg hord hP
    have hodd : ¬ 2 ∣ e := by
      intro h
      have h1 : 2 ∣ e * m := h.mul_right m
      have h2 : 2 ∣ 2 ^ d := dvd_pow_self 2 hd.ne'
      omega
    by_cases h1 : t = 1
    · subst h1
      rw [expand_one]
      exact irreducible_of_cyc hodd hf hdeg hord
    obtain ⟨q, hq, t', rfl⟩ := Nat.exists_prime_and_dvd h1
    have ht' : 0 < t' := Nat.pos_of_mul_pos_left ht
    obtain ⟨hqe, hqm⟩ := hP q hq (dvd_mul_right _ _)
    obtain ⟨m', hm', hkeep, hord'⟩ := step hd hq hqe hm hqm hord
    have hlt : t' < q * t' := lt_mul_left ht' hq.one_lt
    rw [mul_comm q t', ← expand_expand]
    refine ih t' hlt ht' (e * q) (d * q) m' _ (Nat.mul_pos hd hq.pos) hm' ?_ ?_ hord' ?_
    · have := map_dvd (expand (ZMod 2) q) hf
      rwa [cyclotomic_expand_eq_cyclotomic hq hqe] at this
    · rw [natDegree_expand, hdeg]
    · intro r hr hrt
      obtain ⟨hre, hrm⟩ := hP r hr (Dvd.dvd.mul_left hrt q)
      exact ⟨hre.mul_right q, hkeep r hr hre hrm⟩

/-- A pentanomial seed gives a pentanomial in every degree `d * t` allowed by the lifting. -/
theorem penta_lift {e d m a b c t : ℕ} (hc : 0 < c) (hcb : c < b) (hba : b < a) (had : a < d)
    (hm : 2 ^ d = 1 + e * m)
    (hf : (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]) ∣ cyclotomic e (ZMod 2))
    (hord : orderOf (2 : ZMod e) = d) (ht : 0 < t)
    (hP : ∀ q : ℕ, q.Prime → q ∣ t → q ∣ e ∧ ¬ q ∣ m) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < d * t ∧
      Irreducible (X ^ (d * t) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine ⟨a * t, b * t, c * t, Nat.mul_pos hc ht, Nat.mul_lt_mul_of_pos_right hcb ht,
    Nat.mul_lt_mul_of_pos_right hba ht, Nat.mul_lt_mul_of_pos_right had ht, ?_⟩
  have hdeg : (X ^ d + X ^ a + X ^ b + X ^ c + 1 : (ZMod 2)[X]).natDegree = d := by
    compute_degree!
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    all_goals omega
  have h := expand_irreducible t ht e d m _ (by omega) hm hf hdeg hord hP
  have e1 : expand (ZMod 2) t (X ^ d + X ^ a + X ^ b + X ^ c + 1)
      = X ^ (d * t) + X ^ (a * t) + X ^ (b * t) + X ^ (c * t) + 1 := by
    simp only [map_add, map_pow, map_one, expand_X, ← pow_mul, mul_comm t]
  rwa [e1] at h

theorem two_eq_zero_adjoin (f : (ZMod 2)[X]) : (2 : AdjoinRoot f) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have := congrArg (AdjoinRoot.of f) h
  rwa [map_ofNat, map_zero] at this

theorem isCoprime_of_isUnit_adjoin {f g : (ZMod 2)[X]}
    (hu : IsUnit (AdjoinRoot.mk f g)) : IsCoprime f g := by
  obtain ⟨u, hu1⟩ := hu.exists_right_inv
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective u
  have h0 : AdjoinRoot.mk f (g * h - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hu1, sub_self]
  rw [AdjoinRoot.mk_eq_zero] at h0
  obtain ⟨k, hk⟩ := h0
  exact ⟨-k, h, by linear_combination hk⟩

theorem dvd_cyc_of_primitive {e : ℕ} (he : 0 < e) (f : (ZMod 2)[X])
    (hpow : (AdjoinRoot.root f) ^ (e + 1) = AdjoinRoot.root f)
    (hunit : IsUnit (AdjoinRoot.root f))
    (hcop : ∀ q : ℕ, q.Prime → q ∣ e → IsUnit ((AdjoinRoot.root f) ^ (e / q) - 1)) :
    f ∣ cyclotomic e (ZMod 2) := by
  have hroot : (AdjoinRoot.root f) ^ e = 1 := by
    rw [pow_succ] at hpow
    exact hunit.mul_right_cancel (by rw [hpow, one_mul])
  have hdiv : f ∣ X ^ e - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, hroot, sub_self]
  rw [← prod_cyclotomic_eq_X_pow_sub_one he (ZMod 2),
      ← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl e, he.ne'⟩)] at hdiv
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hdiv
  refine IsCoprime.prod_right fun k hk => ?_
  rw [Finset.mem_erase, Nat.mem_divisors] at hk
  obtain ⟨hne, hke, _⟩ := hk
  have hlt : k < e := lt_of_le_of_ne (Nat.le_of_dvd he hke) hne
  obtain ⟨m, hm⟩ := hke
  have hm1 : 1 < m := by
    rcases m with _ | _ | m
    · simp at hm; omega
    · simp at hm; exact absurd hm.symm hne
    · omega
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1.ne'
  have hqe : q ∣ e := hm ▸ Dvd.dvd.mul_left hqm k
  obtain ⟨t, ht⟩ := hqm
  have hkd : k ∣ e / q := ⟨t, by
    have hq0 : 0 < q := hq.pos
    rw [hm, ht, mul_left_comm, Nat.mul_div_cancel_left _ hq0]⟩
  have hc_dvd : cyclotomic k (ZMod 2) ∣ X ^ (e / q) - 1 := by
    refine dvd_trans (cyclotomic.dvd_X_pow_sub_one k (ZMod 2)) ?_
    obtain ⟨r, hr⟩ := hkd
    rw [hr, pow_mul]
    have hsub := sub_dvd_pow_sub_pow ((X : (ZMod 2)[X]) ^ k) 1 r
    simpa only [one_pow] using hsub
  have hcop_q : IsCoprime f (X ^ (e / q) - 1) := by
    refine isCoprime_of_isUnit_adjoin ?_
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X]
    exact hcop q hq hqe
  obtain ⟨u, v, huv⟩ := hcop_q
  obtain ⟨w, hw⟩ := hc_dvd
  exact ⟨u, v * w, by linear_combination huv - v * hw⟩

theorem orderOf_two_pow_sub_one {d : ℕ} (hd : 2 ≤ d) :
    orderOf (2 : ZMod (2 ^ d - 1)) = d := by
  have he : 1 < 2 ^ d - 1 := by
    have : 4 ≤ 2 ^ d := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hd)
    omega
  have : NeZero (2 ^ d - 1) := ⟨by omega⟩
  rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, fun n hn h0 => ?_⟩
  · have h1 : ((2 ^ d - 1 : ℕ) : ZMod (2 ^ d - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at h1
    exact h1
  · intro h
    have h1 : ((2 ^ n - 1 : ℕ) : ZMod (2 ^ d - 1)) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
      exact h
    have hdvd : 2 ^ d - 1 ∣ 2 ^ n - 1 := (ZMod.natCast_eq_zero_iff (2 ^ n - 1) (2 ^ d - 1)).mp h1
    have hle : 2 ^ d - 1 ≤ 2 ^ n - 1 := Nat.le_of_dvd (by
      have : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h0)
      omega) hdvd
    have hlt : 2 ^ n < 2 ^ d := Nat.pow_lt_pow_right (by norm_num) hn
    omega

theorem seed6_pow {A : Type*} [CommRing A] (x : A) (htwo : (2 : A) = 0)
    (hx : x^6 + x^4 + x^3 + x^1 + 1 = 0) :
    x^(2^6) = x ∧ IsUnit x ∧ IsUnit (x^21 - 1) ∧ IsUnit (x^9 - 1) := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0]
    try linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1]
    try linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^5 + x^4 + x^2 + x + 1 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2]
    try linear_combination (x^2 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6) * htwo
  have h4 : x^(2^4) = x^4 + x + 1 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3]
    try linear_combination (x^4 + x) * hx + ((1) * x^2 + (1) * x^3 + (1) * x^5 + (2) * x^6 + (1) * x^9) * htwo
  have h5 : x^(2^5) = x^5 + x^4 + x := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4]
    try linear_combination (x^2 + 1) * hx + ((-1) * x^3 + (-1) * x^6) * htwo
  have h6 : x^(2^6) = x := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5]
    try linear_combination (x^4 + x) * hx + ((-1) * x^1 + (-1) * x^4 + (1) * x^6 + (-1) * x^7 + (1) * x^9) * htwo
  have hu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (x^5 + x^3 + x^2 + 1) ?_
    linear_combination hx - htwo
  have hp0_0 : x^1 = x := by simp
  have hp0_1 : x^5 = x^5 := by
    rw [show x^5 = x^1 * x^(2^2) by rw [← pow_add]; norm_num, hp0_0, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp0_2 : x^21 = x^3 + x^2 + x := by
    rw [show x^21 = x^5 * x^(2^4) by rw [← pow_add]; norm_num, hp0_1, h4]
    try linear_combination (x^3 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^7) * htwo
  have hpu0 : IsUnit (x^21 - 1) := by
    rw [hp0_2]
    refine IsUnit.of_mul_eq_one (x^3 + x^2 + x) ?_
    try linear_combination (1) * hx + ((-1) + (-1) * x^1 + (1) * x^4 + (1) * x^5) * htwo
  have hp1_0 : x^1 = x := by simp
  have hp1_1 : x^9 = x^5 + x^4 + x^2 + 1 := by
    rw [show x^9 = x^1 * x^(2^3) by rw [← pow_add]; norm_num, hp1_0, h3]
    try linear_combination (1) * hx + ((-1) + (-1) * x^4) * htwo
  have hpu1 : IsUnit (x^9 - 1) := by
    rw [hp1_1]
    refine IsUnit.of_mul_eq_one (x^5 + x) ?_
    try linear_combination (x^4 + x^3 + x^2 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-2) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8) * htwo
  exact ⟨h6, hu, hpu0, hpu1⟩

theorem degrees_6_3_7 (a : ℕ) (b : ℕ) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < 6 * (3 ^ a * 7 ^ b) ∧
      Irreducible (X ^ (6 * (3 ^ a * 7 ^ b)) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 63) (m := 1) (a := 4) (b := 3) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) ?_
  · set f : (ZMod 2)[X] := X ^ 6 + X ^ 4 + X ^ 3 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 6 + (AdjoinRoot.root f) ^ 4 + (AdjoinRoot.root f) ^ 3
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    have hseed := seed6_pow (AdjoinRoot.root f) h2 hr
    refine dvd_cyc_of_primitive (e := 63) (by norm_num) f hseed.1 hseed.2.1 fun q hq hqe => ?_
    have hq_mem : q = 3 ∨ q = 7 := by
      have hqt : q ∣ 3 ^ 2 * 7 := by simpa using hqe
      simp only [hq.dvd_mul] at hqt
      rcases hqt with hq1 | hq2
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
      · right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2
    rcases hq_mem with rfl | rfl
    · simpa using hseed.2.2.1
    · simpa using hseed.2.2.2
  · exact orderOf_two_pow_sub_one (d := 6) (by norm_num)
  · intro q hq hqt
    refine ⟨?_, ?_⟩
    · have hq_or : q = 3 ∨ q = 7 := by
        simp only [hq.dvd_mul] at hqt
        rcases hqt with hq1 | hq2
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
        · right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq2)
      rcases hq_or with rfl | rfl <;> norm_num
    · exact hq.not_dvd_one

theorem seed8_pow {A : Type*} [CommRing A] (x : A) (htwo : (2 : A) = 0)
    (hx : x^8 + x^4 + x^3 + x^2 + 1 = 0) :
    x^(2^8) = x ∧ IsUnit x ∧ IsUnit (x^85 - 1) ∧ IsUnit (x^51 - 1) ∧ IsUnit (x^15 - 1) := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0]
    try linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1]
    try linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^4 + x^3 + x^2 + 1 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2]
    try linear_combination (1) * hx + ((-1) + (-1) * x^2 + (-1) * x^3 + (-1) * x^4) * htwo
  have h4 : x^(2^4) = x^6 + x^3 + x^2 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3]
    try linear_combination (1) * hx + ((1) * x^4 + (1) * x^5 + (1) * x^6 + (1) * x^7) * htwo
  have h5 : x^(2^5) = x^7 + x^4 + x^3 + x^2 + 1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4]
    try linear_combination (x^4 + 1) * hx + ((-1) + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (1) * x^5 + (-1) * x^7 + (1) * x^9) * htwo
  have h6 : x^(2^6) = x^6 + x^4 + x^3 + x^2 + x + 1 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5]
    try linear_combination (x^6 + x^2 + x) * hx + ((-1) * x^1 + (2) * x^7 + (1) * x^11) * htwo
  have h7 : x^(2^7) = x^7 + x^2 + 1 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], h6]
    try linear_combination (x^4) * hx + ((1) * x^1 + (1) * x^2 + (2) * x^3 + (2) * x^4 + (2) * x^5 + (2) * x^6 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^10) * htwo
  have h8 : x^(2^8) = x := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], h7]
    try linear_combination (x^6 + x^2 + x + 1) * hx + ((-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (1) * x^7 + (-1) * x^8 + (-1) * x^10) * htwo
  have hu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (x^7 + x^3 + x^2 + x) ?_
    linear_combination hx - htwo
  have hp0_0 : x^1 = x := by simp
  have hp0_1 : x^5 = x^5 := by
    rw [show x^5 = x^1 * x^(2^2) by rw [← pow_add]; norm_num, hp0_0, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp0_2 : x^21 = x^6 + x^5 + x^4 + x^2 + 1 := by
    rw [show x^21 = x^5 * x^(2^4) by rw [← pow_add]; norm_num, hp0_1, h4]
    try linear_combination (x^3 + 1) * hx + ((-1) + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6) * htwo
  have hp0_3 : x^85 = x^7 + x^6 + x^4 + x^2 + x := by
    rw [show x^85 = x^21 * x^(2^6) by rw [← pow_add]; norm_num, hp0_2, h6]
    try linear_combination (x^4 + x^3 + 1) * hx + ((1) * x^5 + (1) * x^6 + (1) * x^8 + (1) * x^9 + (1) * x^10) * htwo
  have hpu0 : IsUnit (x^85 - 1) := by
    rw [hp0_3]
    refine IsUnit.of_mul_eq_one (x^7 + x^6 + x^4 + x^2 + x) ?_
    try linear_combination (x^6 + x^4 + x^2 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-2) * x^4 + (-1) * x^6 + (1) * x^8 + (1) * x^11 + (1) * x^13) * htwo
  have hp1_0 : x^1 = x := by simp
  have hp1_1 : x^3 = x^3 := by
    rw [show x^3 = x^1 * x^(2^1) by rw [← pow_add]; norm_num, hp1_0, h1]
    try linear_combination (0) * hx + (0) * htwo
  have hp1_2 : x^19 = x^6 + x^4 + x^3 + x := by
    rw [show x^19 = x^3 * x^(2^4) by rw [← pow_add]; norm_num, hp1_1, h4]
    try linear_combination (x) * hx + ((-1) * x^1 + (-1) * x^3 + (-1) * x^4) * htwo
  have hp1_3 : x^51 = x^3 + x := by
    rw [show x^51 = x^19 * x^(2^5) by rw [← pow_add]; norm_num, hp1_2, h5]
    try linear_combination (x^5 + x^3) * hx + ((1) * x^4 + (1) * x^6 + (1) * x^8 + (1) * x^10) * htwo
  have hpu1 : IsUnit (x^51 - 1) := by
    rw [hp1_3]
    refine IsUnit.of_mul_eq_one (x^7 + x^4 + x^3) ?_
    try linear_combination (x^2 + 1) * hx + ((-1) + (-1) * x^2 + (-1) * x^3 + (-1) * x^4) * htwo
  have hp2_0 : x^1 = x := by simp
  have hp2_1 : x^3 = x^3 := by
    rw [show x^3 = x^1 * x^(2^1) by rw [← pow_add]; norm_num, hp2_0, h1]
    try linear_combination (0) * hx + (0) * htwo
  have hp2_2 : x^7 = x^7 := by
    rw [show x^7 = x^3 * x^(2^2) by rw [← pow_add]; norm_num, hp2_1, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp2_3 : x^15 = x^5 + x^2 + x := by
    rw [show x^15 = x^7 * x^(2^3) by rw [← pow_add]; norm_num, hp2_2, h3]
    try linear_combination (x^3 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-2) * x^5 + (-1) * x^6) * htwo
  have hpu2 : IsUnit (x^15 - 1) := by
    rw [hp2_3]
    refine IsUnit.of_mul_eq_one (x^7 + x^3 + x) ?_
    try linear_combination (x^4 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^7) * htwo
  exact ⟨h8, hu, hpu0, hpu1, hpu2⟩

theorem degrees_8_3_5_17 (a : ℕ) (b : ℕ) (c : ℕ) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < 8 * (3 ^ a * 5 ^ b * 17 ^ c) ∧
      Irreducible (X ^ (8 * (3 ^ a * 5 ^ b * 17 ^ c)) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 255) (m := 1) (a := 4) (b := 3) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) (pow_pos (by norm_num) c)) ?_
  · set f : (ZMod 2)[X] := X ^ 8 + X ^ 4 + X ^ 3 + X ^ 2 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 8 + (AdjoinRoot.root f) ^ 4 + (AdjoinRoot.root f) ^ 3
        + (AdjoinRoot.root f) ^ 2 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    have hseed := seed8_pow (AdjoinRoot.root f) h2 hr
    refine dvd_cyc_of_primitive (e := 255) (by norm_num) f hseed.1 hseed.2.1 fun q hq hqe => ?_
    have hq_mem : q = 3 ∨ q = 5 ∨ q = 17 := by
      have hqt : q ∣ 3 * 5 * 17 := by simpa using hqe
      simp only [hq.dvd_mul] at hqt
      rcases hqt with (hq1 | hq2) | hq3
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq1
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3
    rcases hq_mem with rfl | rfl | rfl
    · simpa using hseed.2.2.1
    · simpa using hseed.2.2.2.1
    · simpa using hseed.2.2.2.2
  · exact orderOf_two_pow_sub_one (d := 8) (by norm_num)
  · intro q hq hqt
    refine ⟨?_, ?_⟩
    · have hq_or : q = 3 ∨ q = 5 ∨ q = 17 := by
        simp only [hq.dvd_mul] at hqt
        rcases hqt with (hq1 | hq2) | hq3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq2)
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq3)
      rcases hq_or with rfl | rfl | rfl <;> norm_num
    · exact hq.not_dvd_one

theorem seed9_pow {A : Type*} [CommRing A] (x : A) (htwo : (2 : A) = 0)
    (hx : x^9 + x^4 + x^3 + x^1 + 1 = 0) :
    x^(2^9) = x ∧ IsUnit x ∧ IsUnit (x^73 - 1) ∧ IsUnit (x^7 - 1) := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0]
    try linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1]
    try linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2]
    try linear_combination (0) * hx + (0) * htwo
  have h4 : x^(2^4) = x^8 + x^7 + x^6 + x^4 + x^3 + x := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3]
    try linear_combination (x^7 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8 + (-1) * x^10 + (-1) * x^11) * htwo
  have h5 : x^(2^5) = x^8 + x^5 + x^4 + x^3 + x^2 + 1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4]
    try linear_combination (x^7 + x^5 + x^3 + x^2 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-2) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (1) * x^7 + (1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^12 + (1) * x^13 + (1) * x^14 + (1) * x^15) * htwo
  have h6 : x^(2^6) = x^7 + x^5 + x^4 + x^3 + x^2 + 1 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5]
    try linear_combination (x^7 + x^2) * hx + ((1) * x^4 + (1) * x^5 + (1) * x^6 + (1) * x^7 + (2) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^12 + (1) * x^13) * htwo
  have h7 : x^(2^7) = x^4 + x^3 + x^2 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], h6]
    try linear_combination (x^5 + x + 1) * hx + ((-1) * x^1 + (1) * x^5 + (1) * x^6 + (3) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^12) * htwo
  have h8 : x^(2^8) = x^8 + x^6 + x^4 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], h7]
    try linear_combination (0) * hx + ((1) * x^5 + (1) * x^6 + (1) * x^7) * htwo
  have h9 : x^(2^9) = x := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], h8]
    try linear_combination (x^7 + x^3 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^11 + (1) * x^12 + (1) * x^14) * htwo
  have hu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (x^8 + x^3 + x^2 + 1) ?_
    linear_combination hx - htwo
  have hp0_0 : x^1 = x := by simp
  have hp0_1 : x^9 = x^4 + x^3 + x + 1 := by
    rw [show x^9 = x^1 * x^(2^3) by rw [← pow_add]; norm_num, hp0_0, h3]
    try linear_combination (1) * hx + ((-1) + (-1) * x^1 + (-1) * x^3 + (-1) * x^4) * htwo
  have hp0_2 : x^73 = x^8 + x^7 + x^5 + x^4 + x^3 + x^2 + x := by
    rw [show x^73 = x^9 * x^(2^6) by rw [← pow_add]; norm_num, hp0_1, h6]
    try linear_combination (x^2 + x + 1) * hx + ((-1) * x^1 + (-1) * x^2 + (1) * x^6 + (1) * x^7 + (1) * x^8) * htwo
  have hpu0 : IsUnit (x^73 - 1) := by
    rw [hp0_2]
    refine IsUnit.of_mul_eq_one (x^8 + x^7 + x^6 + x + 1) ?_
    try linear_combination (x^7) * hx + ((-1) + (1) * x^2 + (1) * x^3 + (1) * x^4 + (1) * x^5 + (1) * x^8 + (2) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^12 + (1) * x^13 + (1) * x^14 + (1) * x^15) * htwo
  have hp1_0 : x^1 = x := by simp
  have hp1_1 : x^3 = x^3 := by
    rw [show x^3 = x^1 * x^(2^1) by rw [← pow_add]; norm_num, hp1_0, h1]
    try linear_combination (0) * hx + (0) * htwo
  have hp1_2 : x^7 = x^7 := by
    rw [show x^7 = x^3 * x^(2^2) by rw [← pow_add]; norm_num, hp1_1, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hpu1 : IsUnit (x^7 - 1) := by
    rw [hp1_2]
    refine IsUnit.of_mul_eq_one (x^7 + x^5 + x) ?_
    try linear_combination (x^5 + x^3 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^9) * htwo
  exact ⟨h9, hu, hpu0, hpu1⟩

theorem degrees_9_7_73 (a : ℕ) (b : ℕ) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < 9 * (7 ^ a * 73 ^ b) ∧
      Irreducible (X ^ (9 * (7 ^ a * 73 ^ b)) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 511) (m := 1) (a := 4) (b := 3) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) ?_
  · set f : (ZMod 2)[X] := X ^ 9 + X ^ 4 + X ^ 3 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 9 + (AdjoinRoot.root f) ^ 4 + (AdjoinRoot.root f) ^ 3
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    have hseed := seed9_pow (AdjoinRoot.root f) h2 hr
    refine dvd_cyc_of_primitive (e := 511) (by norm_num) f hseed.1 hseed.2.1 fun q hq hqe => ?_
    have hq_mem : q = 7 ∨ q = 73 := by
      have hqt : q ∣ 7 * 73 := by simpa using hqe
      simp only [hq.dvd_mul] at hqt
      rcases hqt with hq1 | hq2
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq1
      · right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2
    rcases hq_mem with rfl | rfl
    · simpa using hseed.2.2.1
    · simpa using hseed.2.2.2
  · exact orderOf_two_pow_sub_one (d := 9) (by norm_num)
  · intro q hq hqt
    refine ⟨?_, ?_⟩
    · have hq_or : q = 7 ∨ q = 73 := by
        simp only [hq.dvd_mul] at hqt
        rcases hqt with hq1 | hq2
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
        · right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq2)
      rcases hq_or with rfl | rfl <;> norm_num
    · exact hq.not_dvd_one

theorem seed10_pow {A : Type*} [CommRing A] (x : A) (htwo : (2 : A) = 0)
    (hx : x^10 + x^4 + x^3 + x^1 + 1 = 0) :
    x^(2^10) = x ∧ IsUnit x ∧ IsUnit (x^341 - 1) ∧ IsUnit (x^93 - 1) ∧ IsUnit (x^33 - 1) := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0]
    try linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1]
    try linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2]
    try linear_combination (0) * hx + (0) * htwo
  have h4 : x^(2^4) = x^9 + x^7 + x^6 + x^4 + x^3 + x + 1 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3]
    try linear_combination (x^6 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^6 + (-1) * x^7 + (-1) * x^9 + (-1) * x^10) * htwo
  have h5 : x^(2^5) = x^9 + x^8 + x^7 + x^6 + x + 1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4]
    try linear_combination (x^8 + x^4 + x) * hx + ((1) * x^3 + (1) * x^4 + (1) * x^6 + (2) * x^7 + (1) * x^9 + (3) * x^10 + (1) * x^12 + (2) * x^13 + (1) * x^15 + (1) * x^16) * htwo
  have h6 : x^(2^6) = x^6 + x^4 + x^3 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5]
    try linear_combination (x^8 + x^6 + x^4 + x + 1) * hx + ((-1) * x^3 + (-2) * x^4 + (-1) * x^5 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (-1) * x^11 + (1) * x^13 + (1) * x^14 + (2) * x^15 + (1) * x^16 + (1) * x^17) * htwo
  have h7 : x^(2^7) = x^8 + x^5 + x^3 + x^2 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], h6]
    try linear_combination (x^2) * hx + ((-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (1) * x^7 + (1) * x^9 + (1) * x^10) * htwo
  have h8 : x^(2^8) = x^9 + x^7 + x^4 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], h7]
    try linear_combination (x^6) * hx + ((1) * x^5 + (1) * x^8 + (-1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^13) * htwo
  have h9 : x^(2^9) = x^9 + x^8 + x^7 + x^6 + x^5 + x^3 + x := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], h8]
    try linear_combination (x^8 + x^4 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-2) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (-1) * x^12 + (1) * x^13 + (1) * x^16) * htwo
  have h10 : x^(2^10) = x := by
    rw [show x^(2^10) = (x^(2^9))^2 by rw [← pow_mul, ← pow_succ], h9]
    try linear_combination (x^8 + x^6 + x^4 + x) * hx + ((-1) * x^1 + (-1) * x^5 + (1) * x^6 + (1) * x^8 + (1) * x^9 + (2) * x^10 + (1) * x^11 + (2) * x^12 + (2) * x^13 + (2) * x^14 + (2) * x^15 + (1) * x^16 + (1) * x^17) * htwo
  have hu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (x^9 + x^3 + x^2 + 1) ?_
    linear_combination hx - htwo
  have hp0_0 : x^1 = x := by simp
  have hp0_1 : x^5 = x^5 := by
    rw [show x^5 = x^1 * x^(2^2) by rw [← pow_add]; norm_num, hp0_0, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp0_2 : x^21 = x^9 + x^7 + x^3 + x := by
    rw [show x^21 = x^5 * x^(2^4) by rw [← pow_add]; norm_num, hp0_1, h4]
    try linear_combination (x^4 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^7) * htwo
  have hp0_3 : x^85 = x^8 + x^6 + x^4 + 1 := by
    rw [show x^85 = x^21 * x^(2^6) by rw [← pow_add]; norm_num, hp0_2, h6]
    try linear_combination (x^5 + x^2 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (1) * x^7 + (-1) * x^8 + (1) * x^13) * htwo
  have hp0_4 : x^341 = x^9 + x^6 + x^5 + x^4 + x^3 + x^2 := by
    rw [show x^341 = x^85 * x^(2^8) by rw [← pow_add]; norm_num, hp0_3, h8]
    try linear_combination (x^7 + x^2) * hx + ((-1) * x^2 + (-1) * x^3 + (-1) * x^5 + (-1) * x^6 + (1) * x^13 + (1) * x^15) * htwo
  have hpu0 : IsUnit (x^341 - 1) := by
    rw [hp0_4]
    refine IsUnit.of_mul_eq_one (x^9 + x^6 + x^5 + x^4 + x^3 + x^2) ?_
    try linear_combination (x^8 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (1) * x^6 + (2) * x^7 + (2) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^12 + (1) * x^13 + (1) * x^14 + (1) * x^15) * htwo
  have hp1_0 : x^1 = x := by simp
  have hp1_1 : x^5 = x^5 := by
    rw [show x^5 = x^1 * x^(2^2) by rw [← pow_add]; norm_num, hp1_0, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp1_2 : x^13 = x^7 + x^6 + x^4 + x^3 := by
    rw [show x^13 = x^5 * x^(2^3) by rw [← pow_add]; norm_num, hp1_1, h3]
    try linear_combination (x^3) * hx + ((-1) * x^3 + (-1) * x^4 + (-1) * x^6 + (-1) * x^7) * htwo
  have hp1_3 : x^29 = x^7 + x^6 + x^5 + x^4 + x^3 + x + 1 := by
    rw [show x^29 = x^13 * x^(2^4) by rw [← pow_add]; norm_num, hp1_2, h4]
    try linear_combination (x^6 + x^5 + x^4 + x^3 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (1) * x^10 + (1) * x^11 + (1) * x^12 + (1) * x^13) * htwo
  have hp1_4 : x^93 = x^9 + x^2 + x + 1 := by
    rw [show x^93 = x^29 * x^(2^6) by rw [← pow_add]; norm_num, hp1_3, h6]
    try linear_combination (x^3 + x^2 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11) * htwo
  have hpu1 : IsUnit (x^93 - 1) := by
    rw [hp1_4]
    refine IsUnit.of_mul_eq_one (x^9 + x^5 + 1) ?_
    try linear_combination (x^8 + x^4 + x^2 + 1) * hx + ((-1) + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^8 + (-1) * x^12) * htwo
  have hp2_0 : x^1 = x := by simp
  have hp2_1 : x^33 = x^9 + x^8 + x^7 + x^4 + x^3 + x^2 + 1 := by
    rw [show x^33 = x^1 * x^(2^5) by rw [← pow_add]; norm_num, hp2_0, h5]
    try linear_combination (1) * hx + ((-1) + (-1) * x^3 + (-1) * x^4) * htwo
  have hpu2 : IsUnit (x^33 - 1) := by
    rw [hp2_1]
    refine IsUnit.of_mul_eq_one (x^9 + x^8 + x^7 + x^4 + 1) ?_
    try linear_combination (x^8 + x^6 + x^4 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^4 + (-1) * x^5 + (1) * x^11 + (1) * x^12 + (1) * x^13 + (1) * x^15 + (1) * x^16 + (1) * x^17) * htwo
  exact ⟨h10, hu, hpu0, hpu1, hpu2⟩

theorem degrees_10_3_11_31 (a : ℕ) (b : ℕ) (c : ℕ) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < 10 * (3 ^ a * 11 ^ b * 31 ^ c) ∧
      Irreducible (X ^ (10 * (3 ^ a * 11 ^ b * 31 ^ c)) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 1023) (m := 1) (a := 4) (b := 3) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) (pow_pos (by norm_num) c)) ?_
  · set f : (ZMod 2)[X] := X ^ 10 + X ^ 4 + X ^ 3 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 10 + (AdjoinRoot.root f) ^ 4 + (AdjoinRoot.root f) ^ 3
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    have hseed := seed10_pow (AdjoinRoot.root f) h2 hr
    refine dvd_cyc_of_primitive (e := 1023) (by norm_num) f hseed.1 hseed.2.1 fun q hq hqe => ?_
    have hq_mem : q = 3 ∨ q = 11 ∨ q = 31 := by
      have hqt : q ∣ 3 * 11 * 31 := by simpa using hqe
      simp only [hq.dvd_mul] at hqt
      rcases hqt with (hq1 | hq2) | hq3
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq1
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3
    rcases hq_mem with rfl | rfl | rfl
    · simpa using hseed.2.2.1
    · simpa using hseed.2.2.2.1
    · simpa using hseed.2.2.2.2
  · exact orderOf_two_pow_sub_one (d := 10) (by norm_num)
  · intro q hq hqt
    refine ⟨?_, ?_⟩
    · have hq_or : q = 3 ∨ q = 11 ∨ q = 31 := by
        simp only [hq.dvd_mul] at hqt
        rcases hqt with (hq1 | hq2) | hq3
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq2)
        · right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq3)
      rcases hq_or with rfl | rfl | rfl <;> norm_num
    · exact hq.not_dvd_one

theorem seed11_pow {A : Type*} [CommRing A] (x : A) (htwo : (2 : A) = 0)
    (hx : x^11 + x^4 + x^2 + x^1 + 1 = 0) :
    x^(2^11) = x ∧ IsUnit x ∧ IsUnit (x^89 - 1) ∧ IsUnit (x^23 - 1) := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0]
    try linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1]
    try linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2]
    try linear_combination (0) * hx + (0) * htwo
  have h4 : x^(2^4) = x^9 + x^7 + x^6 + x^5 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3]
    try linear_combination (x^5) * hx + ((-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^9) * htwo
  have h5 : x^(2^5) = x^10 + x^9 + x^8 + 1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4]
    try linear_combination (x^7 + x^3 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (1) * x^12 + (1) * x^13 + (1) * x^14 + (1) * x^15 + (1) * x^16) * htwo
  have h6 : x^(2^6) = x^10 + x^9 + x^8 + x^5 + x^4 + x^3 + x^2 + 1 := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5]
    try linear_combination (x^9 + x^7 + x^5 + x^2) * hx + ((-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^9 + (-1) * x^11 + (-1) * x^13 + (1) * x^17 + (1) * x^18 + (1) * x^19) * htwo
  have h7 : x^(2^7) = x^9 + x^6 + x^5 + x^3 + x^2 + 1 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], h6]
    try linear_combination (x^9 + x^7 + x^5 + x^2) * hx + ((1) * x^4 + (1) * x^5 + (1) * x^7 + (2) * x^8 + (2) * x^10 + (1) * x^11 + (3) * x^12 + (2) * x^13 + (2) * x^14 + (1) * x^15 + (1) * x^17 + (1) * x^18 + (1) * x^19) * htwo
  have h8 : x^(2^8) = x^10 + x^9 + x^8 + x^7 + x^6 + x^5 + x^3 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], h7]
    try linear_combination (x^7 + x + 1) * hx + ((-1) * x^1 + (1) * x^5 + (1) * x^6 + (1) * x^8 + (1) * x^9 + (1) * x^11 + (1) * x^12 + (1) * x^14 + (1) * x^15) * htwo
  have h9 : x^(2^9) = x^9 + x^8 + x^7 + x^6 + x^5 + x^3 + x := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], h8]
    try linear_combination (x^9 + x^7 + x^5 + x^3 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-2) * x^3 + (-1) * x^4 + (-2) * x^5 + (-1) * x^6 + (-2) * x^7 + (-1) * x^9 + (1) * x^10 + (1) * x^11 + (2) * x^12 + (2) * x^13 + (2) * x^14 + (3) * x^15 + (2) * x^16 + (2) * x^17 + (1) * x^18 + (1) * x^19) * htwo
  have h10 : x^(2^10) = x^10 + x^8 + x^7 + x^5 + x^2 + 1 := by
    rw [show x^(2^10) = (x^(2^9))^2 by rw [← pow_mul, ← pow_succ], h9]
    try linear_combination (x^7 + x^5 + x^3 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-2) * x^5 + (1) * x^6 + (-1) * x^7 + (1) * x^8 + (1) * x^9 + (2) * x^10 + (1) * x^11 + (2) * x^12 + (2) * x^13 + (2) * x^14 + (2) * x^15 + (1) * x^16 + (1) * x^17) * htwo
  have h11 : x^(2^11) = x := by
    rw [show x^(2^11) = (x^(2^10))^2 by rw [← pow_mul, ← pow_succ], h10]
    try linear_combination (x^9 + x^5 + x^3 + x^2 + 1) * hx + ((-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^6 + (1) * x^7 + (1) * x^8 + (2) * x^10 + (-1) * x^11 + (2) * x^12 + (2) * x^15 + (1) * x^17 + (1) * x^18) * htwo
  have hu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (x^10 + x^3 + x + 1) ?_
    linear_combination hx - htwo
  have hp0_0 : x^1 = x := by simp
  have hp0_1 : x^9 = x^9 := by
    rw [show x^9 = x^1 * x^(2^3) by rw [← pow_add]; norm_num, hp0_0, h3]
    try linear_combination (0) * hx + (0) * htwo
  have hp0_2 : x^25 = x^7 + x^5 + x^4 + x^3 + x^2 + x + 1 := by
    rw [show x^25 = x^9 * x^(2^4) by rw [← pow_add]; norm_num, hp0_1, h4]
    try linear_combination (x^7 + x^5 + x^4 + x^3 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-2) * x^4 + (-2) * x^5 + (-1) * x^6 + (-2) * x^7 + (-1) * x^8 + (-1) * x^9 + (-1) * x^11) * htwo
  have hp0_3 : x^89 = x^8 + x^7 + x^6 + x^4 + x^2 + x + 1 := by
    rw [show x^89 = x^25 * x^(2^6) by rw [← pow_add]; norm_num, hp0_2, h6]
    try linear_combination (x^6 + x^5 + x^2) * hx + ((1) * x^3 + (1) * x^4 + (2) * x^5 + (1) * x^7 + (1) * x^8 + (2) * x^9 + (2) * x^10 + (2) * x^11 + (2) * x^12 + (1) * x^13 + (1) * x^14 + (1) * x^15) * htwo
  have hpu0 : IsUnit (x^89 - 1) := by
    rw [hp0_3]
    refine IsUnit.of_mul_eq_one (x^10 + x^7 + x^6 + x^4 + x^3) ?_
    try linear_combination (x^7 + x^6 + x^5 + x^4 + x^3 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (1) * x^10 + (1) * x^11 + (1) * x^12 + (1) * x^13 + (1) * x^14) * htwo
  have hp1_0 : x^1 = x := by simp
  have hp1_1 : x^3 = x^3 := by
    rw [show x^3 = x^1 * x^(2^1) by rw [← pow_add]; norm_num, hp1_0, h1]
    try linear_combination (0) * hx + (0) * htwo
  have hp1_2 : x^7 = x^7 := by
    rw [show x^7 = x^3 * x^(2^2) by rw [← pow_add]; norm_num, hp1_1, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp1_3 : x^23 = x^9 + x^5 + x^3 + x := by
    rw [show x^23 = x^7 * x^(2^4) by rw [← pow_add]; norm_num, hp1_2, h4]
    try linear_combination (x^5 + x^3 + x^2 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-2) * x^3 + (-1) * x^4 + (-2) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^9) * htwo
  have hpu1 : IsUnit (x^23 - 1) := by
    rw [hp1_3]
    refine IsUnit.of_mul_eq_one (x^10 + x^5 + x^4 + x^3 + x) ?_
    try linear_combination (x^8 + x^4 + x^3 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (1) * x^6 + (1) * x^13) * htwo
  exact ⟨h11, hu, hpu0, hpu1⟩

theorem degrees_11_23_89 (a : ℕ) (b : ℕ) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < 11 * (23 ^ a * 89 ^ b) ∧
      Irreducible (X ^ (11 * (23 ^ a * 89 ^ b)) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 2047) (m := 1) (a := 4) (b := 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) ?_
  · set f : (ZMod 2)[X] := X ^ 11 + X ^ 4 + X ^ 2 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 11 + (AdjoinRoot.root f) ^ 4 + (AdjoinRoot.root f) ^ 2
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    have hseed := seed11_pow (AdjoinRoot.root f) h2 hr
    refine dvd_cyc_of_primitive (e := 2047) (by norm_num) f hseed.1 hseed.2.1 fun q hq hqe => ?_
    have hq_mem : q = 23 ∨ q = 89 := by
      have hqt : q ∣ 23 * 89 := by simpa using hqe
      simp only [hq.dvd_mul] at hqt
      rcases hqt with hq1 | hq2
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq1
      · right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2
    rcases hq_mem with rfl | rfl
    · simpa using hseed.2.2.1
    · simpa using hseed.2.2.2
  · exact orderOf_two_pow_sub_one (d := 11) (by norm_num)
  · intro q hq hqt
    refine ⟨?_, ?_⟩
    · have hq_or : q = 23 ∨ q = 89 := by
        simp only [hq.dvd_mul] at hqt
        rcases hqt with hq1 | hq2
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
        · right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq2)
      rcases hq_or with rfl | rfl <;> norm_num
    · exact hq.not_dvd_one

theorem seed12_pow {A : Type*} [CommRing A] (x : A) (htwo : (2 : A) = 0)
    (hx : x^12 + x^6 + x^4 + x^1 + 1 = 0) :
    x^(2^12) = x ∧ IsUnit x ∧ IsUnit (x^1365 - 1) ∧ IsUnit (x^819 - 1) ∧ IsUnit (x^585 - 1) ∧ IsUnit (x^315 - 1) := by
  have h0 : x^(2^0) = x := by rw [pow_zero, pow_one]
  have h1 : x^(2^1) = x^2 := by
    rw [show x^(2^1) = (x^(2^0))^2 by rw [← pow_mul, ← pow_succ], h0]
    try linear_combination (0) * hx + (0) * htwo
  have h2 : x^(2^2) = x^4 := by
    rw [show x^(2^2) = (x^(2^1))^2 by rw [← pow_mul, ← pow_succ], h1]
    try linear_combination (0) * hx + (0) * htwo
  have h3 : x^(2^3) = x^8 := by
    rw [show x^(2^3) = (x^(2^2))^2 by rw [← pow_mul, ← pow_succ], h2]
    try linear_combination (0) * hx + (0) * htwo
  have h4 : x^(2^4) = x^10 + x^8 + x^5 + x^4 := by
    rw [show x^(2^4) = (x^(2^3))^2 by rw [← pow_mul, ← pow_succ], h3]
    try linear_combination (x^4) * hx + ((-1) * x^4 + (-1) * x^5 + (-1) * x^8 + (-1) * x^10) * htwo
  have h5 : x^(2^5) = x^9 + x^5 + x^3 + x^2 + x + 1 := by
    rw [show x^(2^5) = (x^(2^4))^2 by rw [← pow_mul, ← pow_succ], h4]
    try linear_combination (x^8 + x^4 + x^2 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^8 + (1) * x^13 + (1) * x^15 + (1) * x^18) * htwo
  have h6 : x^(2^6) = x^7 + x^6 + x^2 + x := by
    rw [show x^(2^6) = (x^(2^5))^2 by rw [← pow_mul, ← pow_succ], h5]
    try linear_combination (x^6 + 1) * hx + ((1) * x^2 + (2) * x^3 + (1) * x^4 + (2) * x^5 + (1) * x^8 + (1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^14) * htwo
  have h7 : x^(2^7) = x^8 + x^3 + x + 1 := by
    rw [show x^(2^7) = (x^(2^6))^2 by rw [← pow_mul, ← pow_succ], h6]
    try linear_combination (x^2 + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^6 + (1) * x^7 + (1) * x^8 + (1) * x^9 + (1) * x^13) * htwo
  have h8 : x^(2^8) = x^10 + x^8 + x^6 + x^5 + x^4 + x^2 + 1 := by
    rw [show x^(2^8) = (x^(2^7))^2 by rw [← pow_mul, ← pow_succ], h7]
    try linear_combination (x^4) * hx + ((1) * x^1 + (1) * x^3 + (-1) * x^5 + (1) * x^9 + (-1) * x^10 + (1) * x^11) * htwo
  have h9 : x^(2^9) = x^9 + x^6 + x^5 + x^3 + x^2 + 1 := by
    rw [show x^(2^9) = (x^(2^8))^2 by rw [← pow_mul, ← pow_succ], h8]
    try linear_combination (x^8 + x^4 + x^2) * hx + ((-1) * x^3 + (1) * x^4 + (1) * x^6 + (1) * x^7 + (1) * x^8 + (3) * x^10 + (1) * x^11 + (2) * x^12 + (1) * x^13 + (1) * x^14 + (1) * x^15 + (1) * x^16 + (1) * x^18) * htwo
  have h10 : x^(2^10) = x^7 + x^4 + 1 := by
    rw [show x^(2^10) = (x^(2^9))^2 by rw [← pow_mul, ← pow_succ], h9]
    try linear_combination (x^6) * hx + ((1) * x^2 + (1) * x^3 + (2) * x^5 + (1) * x^6 + (2) * x^8 + (2) * x^9 + (2) * x^11 + (1) * x^12 + (1) * x^14 + (1) * x^15) * htwo
  have h11 : x^(2^11) = x^6 + x^3 + x^2 + 1 := by
    rw [show x^(2^11) = (x^(2^10))^2 by rw [← pow_mul, ← pow_succ], h10]
    try linear_combination (x^2) * hx + ((-1) * x^2 + (-1) * x^3 + (1) * x^4 + (-1) * x^6 + (1) * x^7 + (1) * x^11) * htwo
  have h12 : x^(2^12) = x := by
    rw [show x^(2^12) = (x^(2^11))^2 by rw [← pow_mul, ← pow_succ], h11]
    try linear_combination (1) * hx + ((-1) * x^1 + (1) * x^2 + (1) * x^3 + (1) * x^5 + (1) * x^6 + (1) * x^8 + (1) * x^9) * htwo
  have hu : IsUnit x := by
    refine IsUnit.of_mul_eq_one (x^11 + x^5 + x^3 + 1) ?_
    linear_combination hx - htwo
  have hp0_0 : x^1 = x := by simp
  have hp0_1 : x^5 = x^5 := by
    rw [show x^5 = x^1 * x^(2^2) by rw [← pow_add]; norm_num, hp0_0, h2]
    try linear_combination (0) * hx + (0) * htwo
  have hp0_2 : x^21 = x^10 + x^5 + x^4 + x^3 + x^2 + x := by
    rw [show x^21 = x^5 * x^(2^4) by rw [← pow_add]; norm_num, hp0_1, h4]
    try linear_combination (x^3 + x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^7) * htwo
  have hp0_3 : x^85 = x^10 + x^9 + x^8 + x^6 + x^4 + x^2 := by
    rw [show x^85 = x^21 * x^(2^6) by rw [← pow_add]; norm_num, hp0_2, h6]
    try linear_combination (x^5 + x^4) * hx + ((1) * x^3 + (1) * x^7 + (1) * x^11 + (1) * x^12) * htwo
  have hp0_4 : x^341 = x^8 + x^7 + x^5 + x^4 + x := by
    rw [show x^341 = x^85 * x^(2^8) by rw [← pow_add]; norm_num, hp0_3, h8]
    try linear_combination (x^8 + x^7 + x^5 + x^4 + x) * hx + ((-1) * x^1 + (-2) * x^5 + (1) * x^6 + (-1) * x^7 + (2) * x^10 + (2) * x^12 + (2) * x^14 + (1) * x^15 + (1) * x^16 + (1) * x^18) * htwo
  have hp0_5 : x^1365 = x^6 + x^2 + x := by
    rw [show x^1365 = x^341 * x^(2^10) by rw [← pow_add]; norm_num, hp0_4, h10]
    try linear_combination (x^3 + x^2) * hx + ((-1) * x^2 + (-1) * x^3 + (1) * x^5 + (-1) * x^6 + (1) * x^8 + (1) * x^11 + (1) * x^12) * htwo
  have hpu0 : IsUnit (x^1365 - 1) := by
    rw [hp0_5]
    refine IsUnit.of_mul_eq_one (x^6 + x^2 + x) ?_
    try linear_combination (1) * hx + ((-1) + (-1) * x^1 + (1) * x^3 + (-1) * x^6 + (1) * x^7 + (1) * x^8) * htwo
  have hp1_0 : x^1 = x := by simp
  have hp1_1 : x^3 = x^3 := by
    rw [show x^3 = x^1 * x^(2^1) by rw [← pow_add]; norm_num, hp1_0, h1]
    try linear_combination (0) * hx + (0) * htwo
  have hp1_2 : x^19 = x^11 + x^8 + x^5 + x^2 + x := by
    rw [show x^19 = x^3 * x^(2^4) by rw [← pow_add]; norm_num, hp1_1, h4]
    try linear_combination (x) * hx + ((-1) * x^1 + (-1) * x^2 + (-1) * x^5) * htwo
  have hp1_3 : x^51 = x^9 + x^8 + x^4 + x^3 + x^2 + x := by
    rw [show x^51 = x^19 * x^(2^5) by rw [← pow_add]; norm_num, hp1_2, h5]
    try linear_combination (x^8 + x^5 + x^4 + x^2) * hx + ((1) * x^7 + (-1) * x^8 + (-1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^13) * htwo
  have hp1_4 : x^307 = x^11 + x^10 + x^8 + x := by
    rw [show x^307 = x^51 * x^(2^8) by rw [← pow_add]; norm_num, hp1_3, h8]
    try linear_combination (x^7 + x^6 + x^5 + x^4 + x^3 + x^2) * hx + ((1) * x^9 + (1) * x^12 + (1) * x^13 + (1) * x^14) * htwo
  have hp1_5 : x^819 = x^11 + x^10 + x^7 + x^3 + x^2 + x := by
    rw [show x^819 = x^307 * x^(2^9) by rw [← pow_add]; norm_num, hp1_4, h9]
    try linear_combination (x^8 + x^7 + x^3 + x^2) * hx + ((-1) * x^2 + (-1) * x^3 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (1) * x^10 + (1) * x^13 + (1) * x^16 + (1) * x^17) * htwo
  have hpu1 : IsUnit (x^819 - 1) := by
    rw [hp1_5]
    refine IsUnit.of_mul_eq_one (x^10 + x^9 + x^8 + x^7 + x^5 + x^4 + x + 1) ?_
    try linear_combination (x^9) * hx + ((-1) + (1) * x^2 + (1) * x^3 + (1) * x^6 + (1) * x^7 + (1) * x^8 + (1) * x^10 + (3) * x^11 + (2) * x^12 + (1) * x^14 + (1) * x^15 + (1) * x^16 + (1) * x^17 + (1) * x^18 + (1) * x^19 + (1) * x^20) * htwo
  have hp2_0 : x^1 = x := by simp
  have hp2_1 : x^9 = x^9 := by
    rw [show x^9 = x^1 * x^(2^3) by rw [← pow_add]; norm_num, hp2_0, h3]
    try linear_combination (0) * hx + (0) * htwo
  have hp2_2 : x^73 = x^11 + x^9 + x^8 + x^7 + x^5 + x^3 := by
    rw [show x^73 = x^9 * x^(2^6) by rw [← pow_add]; norm_num, hp2_1, h6]
    try linear_combination (x^4 + x^3) * hx + ((-1) * x^3 + (-1) * x^4 + (-1) * x^5 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9) * htwo
  have hp2_3 : x^585 = x^9 + x^8 + x^7 + x^5 + x^3 + 1 := by
    rw [show x^585 = x^73 * x^(2^9) by rw [← pow_add]; norm_num, hp2_2, h9]
    try linear_combination (x^8 + x^6 + x^3 + x^2 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^3 + (-1) * x^4 + (-1) * x^6 + (-1) * x^7 + (1) * x^10 + (2) * x^11 + (1) * x^13 + (1) * x^14 + (1) * x^16 + (1) * x^17) * htwo
  have hpu2 : IsUnit (x^585 - 1) := by
    rw [hp2_3]
    refine IsUnit.of_mul_eq_one (x^10 + x^9 + x^8 + x^2 + x + 1) ?_
    try linear_combination (x^7 + x^5 + x^2 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^2 + (-1) * x^6 + (1) * x^9 + (1) * x^10 + (1) * x^15 + (1) * x^16 + (1) * x^17 + (1) * x^18) * htwo
  have hp3_0 : x^1 = x := by simp
  have hp3_1 : x^3 = x^3 := by
    rw [show x^3 = x^1 * x^(2^1) by rw [← pow_add]; norm_num, hp3_0, h1]
    try linear_combination (0) * hx + (0) * htwo
  have hp3_2 : x^11 = x^11 := by
    rw [show x^11 = x^3 * x^(2^3) by rw [← pow_add]; norm_num, hp3_1, h3]
    try linear_combination (0) * hx + (0) * htwo
  have hp3_3 : x^27 = x^11 + x^9 + x^7 + x^5 + x^4 := by
    rw [show x^27 = x^11 * x^(2^4) by rw [← pow_add]; norm_num, hp3_2, h4]
    try linear_combination (x^9 + x^7 + x^4) * hx + ((-1) * x^4 + (-1) * x^5 + (-1) * x^7 + (-1) * x^8 + (-1) * x^9 + (-1) * x^10 + (-1) * x^11 + (-1) * x^13) * htwo
  have hp3_4 : x^59 = x^8 + x + 1 := by
    rw [show x^59 = x^27 * x^(2^5) by rw [← pow_add]; norm_num, hp3_3, h5]
    try linear_combination (x^8 + x^6 + 1) * hx + ((-1) + (-1) * x^1 + (1) * x^5 + (1) * x^7 + (1) * x^9 + (1) * x^10 + (1) * x^11 + (1) * x^13 + (1) * x^14 + (1) * x^16) * htwo
  have hp3_5 : x^315 = x^11 + x^9 + x^7 + x^2 + 1 := by
    rw [show x^315 = x^59 * x^(2^8) by rw [← pow_add]; norm_num, hp3_4, h8]
    try linear_combination (x^6 + x^4 + x^2 + x) * hx + ((-1) * x^2 + (-1) * x^7) * htwo
  have hpu3 : IsUnit (x^315 - 1) := by
    rw [hp3_5]
    refine IsUnit.of_mul_eq_one (x^10 + x^7 + x^4 + x^3 + 1) ?_
    try linear_combination (x^9 + x^7 + x^6 + x^5 + x^4 + x + 1) * hx + ((-1) + (-1) * x^1 + (-1) * x^4 + (-1) * x^5 + (-1) * x^6 + (-1) * x^7 + (-1) * x^8 + (-1) * x^10 + (-1) * x^13 + (1) * x^14) * htwo
  exact ⟨h12, hu, hpu0, hpu1, hpu2, hpu3⟩

theorem degrees_12_3_5_7_13 (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) :
    ∃ a' b' c' : ℕ, 0 < c' ∧ c' < b' ∧ b' < a' ∧ a' < 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d) ∧
      Irreducible (X ^ (12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)) + X ^ a' + X ^ b' + X ^ c' + 1 : (ZMod 2)[X]) := by
  refine penta_lift (e := 4095) (m := 1) (a := 6) (b := 4) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) a) (pow_pos (by norm_num) b)) (pow_pos (by norm_num) c)) (pow_pos (by norm_num) d)) ?_
  · set f : (ZMod 2)[X] := X ^ 12 + X ^ 6 + X ^ 4 + X ^ 1 + 1 with hf
    have h2 := two_eq_zero_adjoin f
    have hr : (AdjoinRoot.root f) ^ 12 + (AdjoinRoot.root f) ^ 6 + (AdjoinRoot.root f) ^ 4
        + (AdjoinRoot.root f) ^ 1 + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root f
      conv_lhs at h => arg 3; rw [hf]
      simpa only [eval₂_add, eval₂_X_pow, eval₂_one] using h
    have hseed := seed12_pow (AdjoinRoot.root f) h2 hr
    refine dvd_cyc_of_primitive (e := 4095) (by norm_num) f hseed.1 hseed.2.1 fun q hq hqe => ?_
    have hq_mem : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
      have hqt : q ∣ 3 ^ 2 * 5 * 7 * 13 := by simpa using hqe
      simp only [hq.dvd_mul] at hqt
      rcases hqt with ((hq1 | hq2) | hq3) | hq4
      · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq2
      · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq3
      · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq4
    rcases hq_mem with rfl | rfl | rfl | rfl
    · simpa using hseed.2.2.1
    · simpa using hseed.2.2.2.1
    · simpa using hseed.2.2.2.2.1
    · simpa using hseed.2.2.2.2.2
  · exact orderOf_two_pow_sub_one (d := 12) (by norm_num)
  · intro q hq hqt
    refine ⟨?_, ?_⟩
    · have hq_or : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
        simp only [hq.dvd_mul] at hqt
        rcases hqt with ((hq1 | hq2) | hq3) | hq4
        · left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq1)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq2)
        · right; right; left; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq3)
        · right; right; right; exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq4)
      rcases hq_or with rfl | rfl | rfl | rfl <;> norm_num
    · exact hq.not_dvd_one


end InfFam

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344146.main := by
  intro h1 h2 n hn
  by_cases f6 : ∃ a b : ℕ, n = 6 * (3 ^ a * 7 ^ b)
  · obtain ⟨a, b, rfl⟩ := f6
    exact InfFam.degrees_6_3_7 a b
  by_cases f8 : ∃ a b c : ℕ, n = 8 * (3 ^ a * 5 ^ b * 17 ^ c)
  · obtain ⟨a, b, c, rfl⟩ := f8
    exact InfFam.degrees_8_3_5_17 a b c
  by_cases f9 : ∃ a b : ℕ, n = 9 * (7 ^ a * 73 ^ b)
  · obtain ⟨a, b, rfl⟩ := f9
    exact InfFam.degrees_9_7_73 a b
  by_cases f10 : ∃ a b c : ℕ, n = 10 * (3 ^ a * 11 ^ b * 31 ^ c)
  · obtain ⟨a, b, c, rfl⟩ := f10
    exact InfFam.degrees_10_3_11_31 a b c
  by_cases f11 : ∃ a b : ℕ, n = 11 * (23 ^ a * 89 ^ b)
  · obtain ⟨a, b, rfl⟩ := f11
    exact InfFam.degrees_11_23_89 a b
  by_cases f12 : ∃ a b c d : ℕ, n = 12 * (3 ^ a * 5 ^ b * 7 ^ c * 13 ^ d)
  · obtain ⟨a, b, c, d, rfl⟩ := f12
    exact InfFam.degrees_12_3_5_7_13 a b c d
  by_cases hle : n ≤ 5000
  · exact h1 n hn hle f6 f8 f9 f10 f11 f12
  · exact h2 n (by omega) f6 f8 f9 f10 f11 f12

end OMA.R_oeis_a344146_R1
