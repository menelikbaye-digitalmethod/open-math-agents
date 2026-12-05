import OMAReductions.R_wp_agrawal_s_conjecture_R1

-- Step H1 of reduction wp-agrawal-s-conjecture.R1 (reductions/wp-agrawal-s-conjecture.R1.lean)
-- Credit: @julianibarz

open Polynomial Finset

-- Compute the product over the nonidentity p-th roots in the integers modulo the cyclotomic polynomial.
lemma agrawal_product_dvd {p a : ℕ} (hp : p.Prime) (ha : a.Coprime p) :
    cyclotomic p ℤ ∣ (∏ i ∈ Ico 1 p, ((X : ℤ[X]) ^ (a * i) - 1)) -
      C ((-1 : ℤ) ^ (p - 1) * (p : ℤ)) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact p.Prime := ⟨hp⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p)
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hroot := hζ.pow_of_coprime a ha
  have hs : (∏ i ∈ Ico 1 p, (1 - (ζ ^ a) ^ i)) = p := by
    calc
      (∏ i ∈ Ico 1 p, (1 - (ζ ^ a) ^ i)) =
          ∏ z ∈ primitiveRoots p ℂ, (1 - z) := by
        refine Finset.prod_bij (fun i _ => (ζ ^ a) ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi
          obtain ⟨hi0, hip⟩ := mem_Ico.mp hi
          exact (mem_primitiveRoots hp.pos).mpr
            (hroot.pow_of_coprime i (Nat.coprime_of_lt_prime (by omega) hip hp).symm)
        · intro i hi j hj h
          exact hroot.pow_inj (mem_Ico.mp hi).2 (mem_Ico.mp hj).2 h
        · intro z hz
          obtain ⟨i, hi, hcop, he⟩ := hroot.isPrimitiveRoot_iff.mp
            ((mem_primitiveRoots hp.pos).mp hz)
          refine ⟨i, mem_Ico.mpr ⟨?_, hi⟩, he⟩
          by_contra! hzero
          have : i = 0 := by omega
          subst i
          exact hp.ne_one (by simpa using hcop)
      _ = p := by
        rw [← eval_one_cyclotomic_prime (R := ℂ) (p := p)]
        rw [cyclotomic_eq_prod_X_sub_primitiveRoots hroot]
        simp only [eval_prod, eval_sub, eval_X, eval_C]
  rw [cyclotomic_eq_minpoly hζ hp.pos]
  apply minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hp.pos)
  simp only [map_sub, map_prod, map_pow, aeval_X, map_one, map_mul, map_neg, map_natCast]
  rw [sub_eq_zero]
  simp_rw [show ∀ z : ℂ, z - 1 = -(1 - z) by intro z; ring]
  simp_rw [← pow_mul] at hs
  rw [Finset.prod_neg, Nat.card_Ico, hs]

-- Transport the integer polynomial divisibility to the coefficient ring of the congruence.
lemma agrawal_product_adjoinRoot {R : Type*} [CommRing R] {p a : ℕ}
    (hp : p.Prime) (ha : a.Coprime p) :
    (∏ i ∈ Ico 1 p, ((AdjoinRoot.root (cyclotomic p R)) ^ (a * i) - 1)) =
      (-1) ^ (p - 1) * (p : AdjoinRoot (cyclotomic p R)) := by
  have h := map_dvd (Polynomial.mapRingHom (Int.castRingHom R)) (agrawal_product_dvd hp ha)
  simp only [coe_mapRingHom] at h
  rw [map_cyclotomic_int] at h
  have hz := (AdjoinRoot.mk_eq_zero (f := cyclotomic p R)).mpr h
  simpa [Polynomial.map_prod, sub_eq_zero] using hz

lemma agrawal_pow_eq_self {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hcop : n.Coprime p)
    (hdiv : ((X : (ZMod n)[X]) ^ p - 1) ∣ (X - 1) ^ n - (X ^ n - 1)) :
    (p : ZMod n) ^ n = p := by
  let : Fact (1 < n) := ⟨hn⟩
  let Φ := cyclotomic p (ZMod n)
  let x : AdjoinRoot Φ := AdjoinRoot.root Φ
  have hx : x ^ p = 1 := by
    have hz := (AdjoinRoot.mk_eq_zero (f := Φ)).mpr (cyclotomic.dvd_X_pow_sub_one p (ZMod n))
    simpa only [map_sub, map_pow, map_one, AdjoinRoot.mk_X, sub_eq_zero] using hz
  -- Each power of the adjoined root satisfies the given polynomial congruence.
  have heval (i : ℕ) : (x ^ i - 1) ^ n = x ^ (n * i) - 1 := by
    obtain ⟨g, hg⟩ := hdiv
    have he := congrArg (Polynomial.aeval (x ^ i)) hg
    have hi : (x ^ i) ^ p = 1 := by rw [← pow_mul, mul_comm i p, pow_mul, hx, one_pow]
    simpa only [map_sub, map_pow, map_one, map_mul, aeval_X, hi, sub_self, zero_mul,
      sub_eq_zero, ← pow_mul, Nat.mul_comm i n] using he
  have hprod : ((-1 : AdjoinRoot Φ) ^ (p - 1) * (p : AdjoinRoot Φ)) ^ n =
      (-1 : AdjoinRoot Φ) ^ (p - 1) * (p : AdjoinRoot Φ) := by
    calc
      _ = (∏ i ∈ Ico 1 p, (x ^ i - 1)) ^ n := by
        rw [← agrawal_product_adjoinRoot hp (Nat.coprime_one_left p)]
        simp only [one_mul, x, Φ]
      _ = ∏ i ∈ Ico 1 p, (x ^ (n * i) - 1) := by
        rw [← Finset.prod_pow]
        exact Finset.prod_congr rfl fun i _ => heval i
      _ = _ := agrawal_product_adjoinRoot hp hcop
  have hcast : (p : AdjoinRoot Φ) ^ n = p := by
    by_cases htwo : p = 2
    · subst p
      simp only [Nat.reduceSub, pow_one, mul_pow, hcop.odd_of_right.neg_one_pow] at hprod
      linear_combination -hprod
    · have heven := Nat.Odd.sub_odd (hp.odd_of_ne_two htwo) odd_one
      simpa only [heven.neg_one_pow, one_mul] using hprod
  have hinj : Function.Injective (AdjoinRoot.of Φ) := by
    intro a b hab
    change AdjoinRoot.mk Φ (C a) = AdjoinRoot.mk Φ (C b) at hab
    by_contra hne
    have hd : Φ ∣ C (a - b) := by rw [map_sub]; exact AdjoinRoot.mk_eq_mk.mp hab
    apply (cyclotomic.monic p (ZMod n)).not_dvd_of_natDegree_lt
      (C_ne_zero.mpr (sub_ne_zero.mpr hne)) ?_ hd
    rw [natDegree_C, natDegree_cyclotomic, Nat.totient_prime hp]
    exact Nat.sub_pos_of_lt hp.one_lt
  apply hinj
  simpa only [map_pow, map_natCast] using hcast

theorem OMA.solution : OMA.R_wp_agrawal_s_conjecture_R1.H1 := by
  intro n p hn hp hcop hdiv
  have hpn : (p : ZMod n) ^ n = (p : ZMod n) := agrawal_pow_eq_self hn hp hcop hdiv
  let u : (ZMod n)ˣ := ZMod.unitOfCoprime p hcop.symm
  have hu_val : (u : ZMod n) = (p : ZMod n) := ZMod.coe_unitOfCoprime p hcop.symm
  have hpn1 : (p : ZMod n) ^ (n - 1) = 1 := by
    have h1 : (u : ZMod n) ^ (n - 1) * (u : ZMod n) = 1 * (u : ZMod n) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hu_val, one_mul]
      exact hpn
    have h2 := congrArg (fun x : ZMod n => x * ((u⁻¹ : (ZMod n)ˣ) : ZMod n)) h1
    simp only [mul_assoc, one_mul, Units.mul_inv, mul_one] at h2
    rwa [hu_val] at h2
  have hmod_n : p ^ (n - 1) ≡ 1 [MOD n] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using hpn1
  refine ⟨hmod_n, ?_⟩
  intro q hq hq2
  have hq_dvd_n : q ∣ n := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hq2
  have hcop_pq : Nat.Coprime p (q ^ 2) := (hcop.coprime_dvd_left hq_dvd_n).symm.pow_right 2
  let v : (ZMod (q ^ 2))ˣ := ZMod.unitOfCoprime p hcop_pq
  have hv_val : (v : ZMod (q ^ 2)) = (p : ZMod (q ^ 2)) := ZMod.coe_unitOfCoprime p hcop_pq
  have hv_n1 : v ^ (n - 1) = 1 := by
    apply Units.ext
    have hproj := congrArg (ZMod.castHom hq2 (ZMod (q ^ 2))) hpn1
    rw [map_pow, map_natCast, map_one] at hproj
    simpa [hv_val, Units.val_pow_eq_pow_val] using hproj
  have hord_n1 : orderOf v ∣ n - 1 := orderOf_dvd_of_pow_eq_one hv_n1
  have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq.ne_zero⟩
  have hcard : Nat.card (ZMod (q ^ 2))ˣ = q * (q - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow hq (by decide : 0 < 2)]
    simp
  have hord_card : orderOf v ∣ q * (q - 1) := by
    rw [← hcard]
    exact orderOf_dvd_natCard v
  have hcop_qn1 : q.Coprime (n - 1) := by
    rw [hq.coprime_iff_not_dvd]
    intro hd
    have h1 : q ∣ n - (n - 1) := Nat.dvd_sub hq_dvd_n hd
    rw [show n - (n - 1) = 1 by omega] at h1
    exact hq.not_dvd_one h1
  have hcop_ord : Nat.Coprime (orderOf v) q := (hcop_qn1.coprime_dvd_right hord_n1).symm
  have hord_q1 : orderOf v ∣ q - 1 := hcop_ord.dvd_of_dvd_mul_left hord_card
  have hv_q1 : v ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_q1
  have hval := congrArg (fun x : (ZMod (q ^ 2))ˣ => (x : ZMod (q ^ 2))) hv_q1
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa [hv_val, Units.val_pow_eq_pow_val] using hval
