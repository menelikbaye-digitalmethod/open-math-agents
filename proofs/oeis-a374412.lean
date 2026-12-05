import OMAStatements.S_oeis_a374412
-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a374412.Proof

open Finset Polynomial

private lemma nat_prod_dvd_of_primes {m : ℕ} {T : Finset ℕ}
    (hprime : ∀ p ∈ T, Nat.Prime p) (hdvd : ∀ p ∈ T, p ∣ m) : (∏ p ∈ T, p) ∣ m := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap : Nat.Prime a := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hap (hprime p (Finset.mem_insert_of_mem hp))).mpr
          (fun h => ha (h ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

private lemma prod_dvd_of_subset_primeFactors {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) : (∏ p ∈ T, p) ∣ n :=
  nat_prod_dvd_of_primes
    (fun _p hp => Nat.prime_of_mem_primeFactors (hT hp))
    (fun _p hp => Nat.dvd_of_mem_primeFactors (hT hp))

private lemma prod_pos_of_subset_primeFactors {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) : 0 < ∏ p ∈ T, p :=
  Finset.prod_pos fun _p hp => (Nat.prime_of_mem_primeFactors (hT hp)).pos

private lemma radical_pos (n : ℕ) : 0 < radical n :=
  prod_pos_of_subset_primeFactors Subset.rfl

private lemma squarefree_prod_of_primes {S : Finset ℕ}
    (hprimes : ∀ p ∈ S, Nat.Prime p) : Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : Nat.Prime a := hprimes a (Finset.mem_insert_self a s)
    have hs_sq : Squarefree (∏ p ∈ s, p) := ih fun p hp => hprimes p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_prime (hprimes p (Finset.mem_insert_of_mem hp))).mpr
          (fun h => ha (h ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨ha_prime.squarefree, hs_sq⟩

private lemma radical_squarefree (n : ℕ) : Squarefree (radical n) :=
  squarefree_prod_of_primes fun _p hp => Nat.prime_of_mem_primeFactors hp

private lemma periodDen_ne_zero {n : ℕ} (hn : 0 < n) : periodDen n ≠ 0 := by
  intro h
  have h0 := congr_arg (Polynomial.eval (0 : ℂ)) h
  simp [periodDen, zero_pow hn.ne'] at h0

private lemma mem_sourcePoly_roots_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    z ∈ (sourcePoly n).roots ↔ z ^ n = 1 ∧ (periodPoly n).eval z ≠ 0 := by
  have hroots_eq : (sourcePoly n).roots = (seriesRat n).denom.roots := by
    unfold sourcePoly
    split_ifs <;> simp [Polynomial.roots_neg]
  rw [hroots_eq]
  set D := (seriesRat n).denom
  set N := (seriesRat n).num
  set P := periodPoly n
  set Q := periodDen n
  have hD : D ≠ 0 := RatFunc.denom_ne_zero (seriesRat n)
  have hQ : Q ≠ 0 := periodDen_ne_zero hn
  have hCop : IsCoprime N D := RatFunc.isCoprime_num_denom (seriesRat n)
  have hInj := IsFractionRing.injective ℂ[X] (RatFunc ℂ)
  have hD_alg : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 := by
    intro h; exact hD (hInj (by simpa using h))
  have hQ_alg : algebraMap ℂ[X] (RatFunc ℂ) Q ≠ 0 := by
    intro h; exact hQ (hInj (by simpa using h))
  have hRat : algebraMap ℂ[X] (RatFunc ℂ) N / algebraMap ℂ[X] (RatFunc ℂ) D =
      algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q := by
    simpa [N, D, P, Q, seriesRat] using RatFunc.num_div_denom (seriesRat n)
  have hEq : N * Q = P * D := by
    apply hInj
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hD_alg hQ_alg).mp hRat
  have hD_dvd_Q : D ∣ Q := by
    apply hCop.symm.dvd_of_dvd_mul_left
    exact ⟨P, by rw [hEq, mul_comm]⟩
  rcases hD_dvd_Q with ⟨R, hQ_eq⟩
  have hP_eq : N * R = P := by
    apply mul_right_cancel₀ hD
    calc (N * R) * D = N * (D * R) := by ring
      _ = N * Q := by rw [← hQ_eq]
      _ = P * D := hEq
  rw [Polynomial.mem_roots hD, Polynomial.IsRoot]
  constructor
  · intro hDz
    have hQz : Q.eval z = 0 := by rw [hQ_eq, Polynomial.eval_mul, hDz, zero_mul]
    have hzn : z ^ n = 1 := by
      have : 1 - z ^ n = 0 := by simpa [Q, periodDen] using hQz
      exact sub_eq_zero.mp this |>.symm
    refine ⟨hzn, fun hPz => ?_⟩
    have hNz : N.eval z ≠ 0 := by
      rcases hCop with ⟨a, b, hab⟩
      have h1 := congr_arg (Polynomial.eval z) hab
      simp [hDz] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hRz : R.eval z = 0 := by
      have : N.eval z * R.eval z = 0 := by
        simpa [← hP_eq, Polynomial.eval_mul] using hPz
      exact (mul_eq_zero.mp this).resolve_left hNz
    have hQderiv : (Polynomial.derivative Q).eval z = 0 := by
      rw [hQ_eq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, hDz, hRz, mul_zero, zero_mul, add_zero]
    have hQderiv2 : (Polynomial.derivative Q).eval z = -((n : ℂ) * z ^ (n - 1)) := by
      simp [Q, periodDen, Polynomial.derivative_sub, Polynomial.derivative_one,
        Polynomial.derivative_X_pow]
    rw [hQderiv2] at hQderiv
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, zero_pow hn.ne'] at hzn
      exact zero_ne_one hzn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hprod_ne : (n : ℂ) * z ^ (n - 1) ≠ 0 := mul_ne_zero hn_ne (pow_ne_zero _ hz_ne)
    exact hprod_ne (neg_eq_zero.mp hQderiv)
  · rintro ⟨hzn, hPz⟩
    have hQz : Q.eval z = 0 := by simp [Q, periodDen, hzn]
    have hRz : R.eval z ≠ 0 := by
      intro h0
      apply hPz
      rw [← hP_eq, Polynomial.eval_mul, h0, mul_zero]
    have : D.eval z * R.eval z = 0 := by simpa [hQ_eq, Polynomial.eval_mul] using hQz
    exact (mul_eq_zero.mp this).resolve_right hRz

private lemma geom_sum_of_pow_eq_one {w : ℂ} {k : ℕ} (hw : w ^ k = 1) :
    (∑ i ∈ range k, w ^ (i + 1)) = if w = 1 then (k : ℂ) else 0 := by
  by_cases h1 : w = 1
  · simp [h1]
  · rw [if_neg h1]
    have hmul : (w - 1) * (∑ i ∈ range k, w ^ (i + 1)) = w * (w ^ k - 1) := by
      clear hw
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    rw [hw, sub_self, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)

private lemma eval_periodPoly_of_pow_eq_one {n : ℕ} {z : ℂ} (hn : 0 < n) (hz : z ^ n = 1) :
    (periodPoly n).eval z =
      (n : ℂ) * ∑ T ∈ n.primeFactors.powerset with z ^ (∏ p ∈ T, p) = 1, (-1 : ℂ) ^ T.card := by
  have heval : (periodPoly n).eval z =
      ∑ j ∈ range n, (weight (n.gcd (j + 1)) : ℂ) * z ^ (j + 1) := by
    simp [periodPoly, Polynomial.eval_finsetSum]
  rw [heval]
  have hweight : ∀ j ∈ range n,
      (weight (n.gcd (j + 1)) : ℂ) =
        ∑ T ∈ n.primeFactors.powerset with (∏ p ∈ T, p) ∣ (j + 1), ∏ p ∈ T, (-(p : ℂ)) := by
    intro j _
    have hpf : (n.gcd (j + 1)).primeFactors = n.primeFactors.filter (fun p => p ∣ (j + 1)) := by
      ext p
      simp only [Nat.mem_primeFactors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨hp, ⟨hpn, hpm⟩, _⟩
        exact ⟨⟨hp, hpn, hn.ne'⟩, hpm⟩
      · rintro ⟨⟨hp, hpn, _⟩, hpm⟩
        exact ⟨hp, ⟨hpn, hpm⟩, (Nat.gcd_pos_of_pos_left _ hn).ne'⟩
    have hpow : (n.gcd (j + 1)).primeFactors.powerset =
        n.primeFactors.powerset.filter (fun T => (∏ p ∈ T, p) ∣ (j + 1)) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter, hpf]
      constructor
      · intro hT
        have hTn : T ⊆ n.primeFactors := fun p hp => (Finset.mem_filter.mp (hT hp)).1
        refine ⟨hTn, nat_prod_dvd_of_primes
          (fun _p hp => Nat.prime_of_mem_primeFactors (hTn hp))
          (fun _p hp => (Finset.mem_filter.mp (hT hp)).2)⟩
      · rintro ⟨hTn, hdvd⟩ p hp
        exact Finset.mem_filter.mpr ⟨hTn hp, dvd_trans (Finset.dvd_prod_of_mem _ hp) hdvd⟩
    calc (weight (n.gcd (j + 1)) : ℂ)
        = ∏ p ∈ (n.gcd (j + 1)).primeFactors, ((1 : ℂ) + (-(p : ℂ))) := by
          unfold weight
          push_cast
          refine Finset.prod_congr rfl fun p _ => by ring
      _ = ∑ T ∈ (n.gcd (j + 1)).primeFactors.powerset, ∏ p ∈ T, (-(p : ℂ)) := by
          rw [Finset.prod_one_add]
      _ = ∑ T ∈ n.primeFactors.powerset with (∏ p ∈ T, p) ∣ (j + 1), ∏ p ∈ T, (-(p : ℂ)) := by
          rw [hpow]
  calc ∑ j ∈ range n, (weight (n.gcd (j + 1)) : ℂ) * z ^ (j + 1)
      = ∑ j ∈ range n,
          (∑ T ∈ n.primeFactors.powerset with (∏ p ∈ T, p) ∣ (j + 1), ∏ p ∈ T, (-(p : ℂ))) *
            z ^ (j + 1) :=
        Finset.sum_congr rfl fun j hj => by rw [hweight j hj]
    _ = ∑ j ∈ range n, ∑ T ∈ n.primeFactors.powerset,
          if (∏ p ∈ T, p) ∣ (j + 1) then (∏ p ∈ T, (-(p : ℂ))) * z ^ (j + 1) else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T _ => by split_ifs <;> simp
    _ = ∑ T ∈ n.primeFactors.powerset,
          (∏ p ∈ T, (-(p : ℂ))) * (∑ j ∈ range n with (∏ p ∈ T, p) ∣ (j + 1), z ^ (j + 1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    _ = ∑ T ∈ n.primeFactors.powerset,
          if z ^ (∏ p ∈ T, p) = 1 then (n : ℂ) * (-1 : ℂ) ^ T.card else 0 := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTn : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
        set e := ∏ p ∈ T, p
        have he_pos : 0 < e := prod_pos_of_subset_primeFactors hTn
        have he_dvd : e ∣ n := prod_dvd_of_subset_primeFactors hTn
        set k := n / e
        have hek : e * k = n := Nat.mul_div_cancel' he_dvd
        have hinner : (∑ j ∈ range n with e ∣ (j + 1), z ^ (j + 1)) =
            ∑ i ∈ range k, (z ^ e) ^ (i + 1) := by
          symm
          refine Finset.sum_nbij (fun i => e * (i + 1) - 1) ?_ ?_ ?_ ?_
          · intro i hi
            rw [Finset.mem_range] at hi
            have h1 : 1 ≤ e * (i + 1) := Nat.mul_pos he_pos (Nat.succ_pos i)
            have hle : e * (i + 1) ≤ n := by
              calc e * (i + 1) ≤ e * k := Nat.mul_le_mul_left e (Nat.succ_le_of_lt hi)
                _ = n := hek
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, ?_⟩
            rw [Nat.sub_add_cancel h1]
            exact dvd_mul_right e (i + 1)
          · intro i₁ _ i₂ _ h
            dsimp only at h
            have h1 : 1 ≤ e * (i₁ + 1) := Nat.mul_pos he_pos (Nat.succ_pos i₁)
            have h2 : 1 ≤ e * (i₂ + 1) := Nat.mul_pos he_pos (Nat.succ_pos i₂)
            have heq : e * (i₁ + 1) = e * (i₂ + 1) := by omega
            have := Nat.eq_of_mul_eq_mul_left he_pos heq
            omega
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj
            rcases hj.2 with ⟨t, ht⟩
            have ht_pos : 0 < t := by
              by_contra h0
              have : t = 0 := by omega
              rw [this, mul_zero] at ht
              omega
            refine ⟨t - 1, ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_range]
              have : e * t ≤ e * k := by rw [← ht, hek]; omega
              have : t ≤ k := Nat.le_of_mul_le_mul_left this he_pos
              omega
            · dsimp only
              rw [Nat.sub_add_cancel ht_pos, ← ht]
              omega
          · intro i _
            have h1 : 1 ≤ e * (i + 1) := Nat.mul_pos he_pos (Nat.succ_pos i)
            rw [Nat.sub_add_cancel h1, pow_mul]
        rw [hinner]
        have hzk : (z ^ e) ^ k = 1 := by rw [← pow_mul, hek, hz]
        rw [geom_sum_of_pow_eq_one hzk]
        have hprod_neg : (∏ p ∈ T, (-(p : ℂ))) = (-1 : ℂ) ^ T.card * (e : ℂ) := by
          rw [Finset.prod_neg]
          congr 1
          simp [e]
        rw [hprod_neg]
        split_ifs
        · have hek_c : (e : ℂ) * (k : ℂ) = (n : ℂ) := by exact_mod_cast hek
          calc (-1 : ℂ) ^ T.card * (e : ℂ) * (k : ℂ)
              = (-1 : ℂ) ^ T.card * ((e : ℂ) * (k : ℂ)) := by ring
            _ = (n : ℂ) * (-1 : ℂ) ^ T.card := by rw [hek_c, mul_comm]
        · ring
    _ = (n : ℂ) * ∑ T ∈ n.primeFactors.powerset with z ^ (∏ p ∈ T, p) = 1, (-1 : ℂ) ^ T.card := by
        rw [Finset.mul_sum, Finset.sum_filter]

private lemma eval_periodPoly_ne_zero_iff {n : ℕ} {z : ℂ} (hn : 0 < n) (hz : z ^ n = 1) :
    (periodPoly n).eval z ≠ 0 ↔ IsPrimitiveRoot z (radical n) := by
  rw [eval_periodPoly_of_pow_eq_one hn hz]
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_ne_zero_iff, and_iff_right hn_ne]
  set d := orderOf z
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hz⟩
  have hd_pos : 0 < d := hfin.orderOf_pos
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hz
  have hprim_iff : IsPrimitiveRoot z (radical n) ↔ d = radical n := by
    constructor
    · intro h; exact h.eq_orderOf.symm
    · intro h
      rw [← h]
      exact IsPrimitiveRoot.orderOf z
  rw [hprim_iff]
  have hcond : ∀ T : Finset ℕ, z ^ (∏ p ∈ T, p) = 1 ↔ d ∣ ∏ p ∈ T, p := fun T =>
    orderOf_dvd_iff_pow_eq_one.symm
  by_cases hd_rad : d ∣ radical n
  · have hd_sq : Squarefree d := (radical_squarefree n).squarefree_of_dvd hd_rad
    have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
    have hsub : d.primeFactors ⊆ n.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_trans hp.2.1 hd_dvd_n, hn.ne'⟩
    have hfilt : n.primeFactors.powerset.filter (fun T => z ^ (∏ p ∈ T, p) = 1) =
        n.primeFactors.powerset.filter (fun T => d.primeFactors ⊆ T) := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, hcond]
      refine and_congr_right fun hTn => ?_
      constructor
      · intro hdvd p hp
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ ∏ q ∈ T, q := dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdvd
        rcases (hp_prime.prime.dvd_finsetProd_iff id).mp hp_dvd with ⟨q, hqT, hpq⟩
        have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors (hTn hqT)
        have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
        exact this ▸ hqT
      · intro hsubT
        rw [← hd_prod]
        exact Finset.prod_dvd_prod_of_subset _ _ id hsubT
    rw [hfilt]
    have hsum_eq : (∑ T ∈ n.primeFactors.powerset with d.primeFactors ⊆ T, (-1 : ℂ) ^ T.card) =
        (-1 : ℂ) ^ d.primeFactors.card *
          ∏ _p ∈ n.primeFactors \ d.primeFactors, ((1 : ℂ) + (-1 : ℂ)) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun U => d.primeFactors ∪ U) ?_ ?_ ?_ ?_
      · intro U hU
        rw [Finset.mem_powerset] at hU
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset hsub (Subset.trans hU Finset.sdiff_subset),
          Finset.subset_union_left⟩
      · intro U₁ hU₁ U₂ hU₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_powerset] at hU₁ hU₂
        have hd1 : Disjoint d.primeFactors U₁ :=
          Disjoint.mono_right hU₁ disjoint_sdiff_self_right
        have hd2 : Disjoint d.primeFactors U₂ :=
          Disjoint.mono_right hU₂ disjoint_sdiff_self_right
        ext x
        constructor
        · intro hx
          have hmem : x ∈ d.primeFactors ∪ U₂ := hEq ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact False.elim (Finset.disjoint_left.mp hd1 h hx)
          · exact h
        · intro hx
          have hmem : x ∈ d.primeFactors ∪ U₁ := hEq.symm ▸ Finset.mem_union_right _ hx
          rcases Finset.mem_union.mp hmem with h | h
          · exact False.elim (Finset.disjoint_left.mp hd2 h hx)
          · exact h
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
        refine ⟨T \ d.primeFactors, ?_, Finset.union_sdiff_of_subset hT.2⟩
        simp only [Finset.mem_coe, Finset.mem_powerset]
        exact Finset.sdiff_subset_sdiff hT.1 Subset.rfl
      · intro U hU
        rw [Finset.mem_powerset] at hU
        have hdisj : Disjoint d.primeFactors U :=
          Disjoint.mono_right hU disjoint_sdiff_self_right
        rw [Finset.card_union_of_disjoint hdisj, pow_add, Finset.prod_const]
    rw [hsum_eq]
    have hpow_ne : (-1 : ℂ) ^ d.primeFactors.card ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_ne_zero_iff, and_iff_right hpow_ne]
    by_cases hemp : n.primeFactors \ d.primeFactors = ∅
    · rw [hemp, Finset.prod_empty]
      have hpf_eq : d.primeFactors = n.primeFactors :=
        Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp hemp)
      have : d = radical n := by rw [← hd_prod, hpf_eq]; rfl
      simp [this]
    · have hne : (n.primeFactors \ d.primeFactors).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr hemp
      rcases hne with ⟨q, hq⟩
      have hprod0 : (∏ _p ∈ n.primeFactors \ d.primeFactors, ((1 : ℂ) + (-1 : ℂ))) = 0 :=
        Finset.prod_eq_zero hq (by ring)
      rw [hprod0]
      have hd_ne : d ≠ radical n := by
        intro heq
        have hq_mem : q ∈ n.primeFactors ∧ q ∉ d.primeFactors := Finset.mem_sdiff.mp hq
        have hq_d : q ∈ d.primeFactors := by
          rw [heq, Nat.mem_primeFactors]
          exact ⟨Nat.prime_of_mem_primeFactors hq_mem.1,
            Finset.dvd_prod_of_mem _ hq_mem.1, (radical_pos n).ne'⟩
        exact hq_mem.2 hq_d
      simp [hd_ne]
  · have hfilt_empty : n.primeFactors.powerset.filter (fun T => z ^ (∏ p ∈ T, p) = 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hpow
      rw [Finset.mem_powerset] at hT
      have hdvd : d ∣ ∏ p ∈ T, p := (hcond T).mp hpow
      exact hd_rad (dvd_trans hdvd (Finset.prod_dvd_prod_of_subset _ _ id hT))
    rw [hfilt_empty, Finset.sum_empty]
    have hd_ne : d ≠ radical n := fun heq => hd_rad (heq ▸ dvd_refl _)
    simp [hd_ne]

private lemma odd_prod_of_odd {S : Finset ℕ} (hodd : ∀ p ∈ S, Odd p) : Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hodd a (Finset.mem_insert_self a s)).mul
      (ih fun p hp => hodd p (Finset.mem_insert_of_mem hp))

private lemma oddRad_odd (n : ℕ) : Odd (oddRad n) := by
  unfold oddRad
  refine odd_prod_of_odd fun p hp => ?_
  rw [Finset.mem_erase] at hp
  exact (Nat.prime_of_mem_primeFactors hp.2).odd_of_ne_two hp.1

private lemma oddRad_pos (n : ℕ) : 0 < oddRad n := by
  rcases oddRad_odd n with ⟨k, hk⟩
  omega

private lemma radical_eq_of_odd {n : ℕ} (hodd : Odd n) : radical n = oddRad n := by
  unfold radical oddRad
  have h2 : 2 ∉ n.primeFactors := by
    intro h
    have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h
    rcases hodd with ⟨k, hk⟩
    omega
  rw [Finset.erase_eq_of_notMem h2]

private lemma radical_eq_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    radical n = 2 * oddRad n := by
  unfold radical oddRad
  have h2 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hn.ne'⟩
  exact (Finset.mul_prod_erase n.primeFactors id h2).symm

private lemma rat_num_den_of_coprime {j r : ℕ} (hr : 0 < r) (hcop : j.Coprime r) :
    ((j : ℚ) / r).num = j ∧ ((j : ℚ) / r).den = r := by
  set q : ℚ := (j : ℚ) / (r : ℚ)
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg j) (Nat.cast_nonneg r)
  have hnum_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
  have hmul_q : (q.num : ℚ) * (r : ℚ) = (j : ℚ) * (q.den : ℚ) := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : q * (r : ℚ) = (j : ℚ) := div_mul_cancel₀ (j : ℚ) hr_ne
    calc (q.num : ℚ) * (r : ℚ) = (q * (q.den : ℚ)) * (r : ℚ) := by rw [h1]
      _ = (q * (r : ℚ)) * (q.den : ℚ) := by ring
      _ = (j : ℚ) * (q.den : ℚ) := by rw [h2]
  have hmul_z : q.num * (r : ℤ) = (j : ℤ) * (q.den : ℤ) := by exact_mod_cast hmul_q
  set a := q.num.toNat
  have ha_eq : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum_nonneg
  have hmul_n : a * r = j * q.den := by
    have : ((a * r : ℕ) : ℤ) = ((j * q.den : ℕ) : ℤ) := by
      push_cast; rw [ha_eq]; exact hmul_z
    exact_mod_cast this
  have hcop_q : a.Coprime q.den := by
    have := q.reduced
    rwa [← ha_eq, Int.natAbs_natCast] at this
  have hd1 : r ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨a, by linarith [hmul_n]⟩
  have hd2 : q.den ∣ r := hcop_q.symm.dvd_of_dvd_mul_left ⟨j, by linarith [hmul_n]⟩
  have hden : q.den = r := Nat.dvd_antisymm hd2 hd1
  have ha : a = j := Nat.eq_of_mul_eq_mul_right hr (by rw [hmul_n, hden])
  exact ⟨by rw [← ha_eq, ha], hden⟩

private lemma modeq_eq_of_bounds {a b r : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ r) (hb1 : 1 ≤ b) (hb2 : b ≤ r) (h : a ≡ b [MOD r]) : a = b := by
  have hmod : a % r = b % r := h
  by_cases ha : a = r <;> by_cases hb : b = r
  · rw [ha, hb]
  · rw [ha, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rw [hb, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact hmod

private lemma exp_neg_one_pow (k : ℕ) : (-1 : ℂ) ^ k = Complex.exp (Real.pi * Complex.I * k) := by
  rw [← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul, mul_comm]

private lemma listed_eq_pow_odd {n j : ℕ} (hodd : Odd n) :
    listed n j = (Complex.exp (2 * Real.pi * Complex.I / (oddRad n : ℂ))) ^
      (j * ((oddRad n + 1) / 2)) := by
  have hr_ne : (oddRad n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddRad_pos n).ne'
  rcases hodd with ⟨t, ht⟩
  have hsign : -(-1 : ℂ) ^ (j + n) = (-1 : ℂ) ^ j := by
    rw [ht]
    calc -(-1 : ℂ) ^ (j + (2 * t + 1))
        = -((-1 : ℂ) ^ j * (((-1 : ℂ) ^ 2) ^ t * (-1 : ℂ))) := by
            rw [pow_add, pow_add, pow_mul, pow_one]
      _ = (-1 : ℂ) ^ j := by norm_num
  have hr2 : 2 * ((oddRad n + 1) / 2) = oddRad n + 1 := by
    rcases oddRad_odd n with ⟨u, hu⟩
    omega
  unfold listed
  rw [hsign, exp_neg_one_pow, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  have hr2_c : (2 : ℂ) * (((oddRad n + 1) / 2 : ℕ) : ℂ) = (oddRad n : ℂ) + 1 := by
    exact_mod_cast hr2
  push_cast
  field_simp [hr_ne]
  rw [show (oddRad n : ℂ) + 1 = 2 * (((oddRad n + 1) / 2 : ℕ) : ℂ) from hr2_c.symm]
  ring

private lemma listed_eq_pow_even {n j : ℕ} (heven : Even n) :
    listed n j = (Complex.exp (2 * Real.pi * Complex.I / ((2 * oddRad n : ℕ) : ℂ))) ^
      (j * (oddRad n + 1) + oddRad n) := by
  have hr_ne : (oddRad n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (oddRad_pos n).ne'
  rcases heven with ⟨t, ht⟩
  have hsign : -(-1 : ℂ) ^ (j + n) = (-1 : ℂ) ^ (j + 1) := by
    rw [ht, ← two_mul]
    calc -(-1 : ℂ) ^ (j + 2 * t)
        = -((-1 : ℂ) ^ j * ((-1 : ℂ) ^ 2) ^ t) := by rw [pow_add, pow_mul]
      _ = (-1 : ℂ) ^ (j + 1) := by rw [pow_succ]; ring
  unfold listed
  rw [hsign, exp_neg_one_pow, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp [hr_ne]
  ring

private lemma modeq_coprime_iff {a b m : ℕ} (h : a ≡ b [MOD m]) :
    a.Coprime m ↔ b.Coprime m := by
  have hgcd : Nat.gcd a m = Nat.gcd b m := by
    rw [Nat.gcd_comm a m, Nat.gcd_comm b m, Nat.gcd_rec m a, Nat.gcd_rec m b]
    rw [show a % m = b % m from h]
  simp only [Nat.coprime_iff_gcd_eq_one, hgcd]

private lemma prim_pow_eq_pow_iff_modeq {ζ : ℂ} {k a b : ℕ} (hk : 0 < k)
    (hζ : IsPrimitiveRoot ζ k) : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD k] := by
  have hmod : ∀ x : ℕ, ζ ^ x = ζ ^ (x % k) := fun x => by
    conv_lhs => rw [← Nat.div_add_mod x k]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  rw [hmod a, hmod b]
  exact ⟨fun h => hζ.pow_inj (Nat.mod_lt a hk) (Nat.mod_lt b hk) h, fun h => by rw [show a % k = b % k from h]⟩

private lemma isPrimitiveRoot_radical_iff {n : ℕ} (hn : 0 < n) (z : ℂ) :
    IsPrimitiveRoot z (radical n) ↔
      ∃! j : ℕ, 1 ≤ j ∧ j ≤ oddRad n ∧ j.Coprime (oddRad n) ∧ listed n j = z ∧
        ((j : ℚ) / oddRad n).num = j ∧ ((j : ℚ) / oddRad n).den = oddRad n := by
  set r := oddRad n
  have hr_pos : 0 < r := oddRad_pos n
  have hr_odd : Odd r := oddRad_odd n
  have h2_cop_r : Nat.Coprime 2 r := by
    rcases hr_odd with ⟨u, hu⟩
    rw [hu]
    exact Nat.coprime_two_left.mpr ⟨u, rfl⟩
  rcases Nat.even_or_odd n with heven | hodd
  · -- Case 2: n is even, radical n = 2 * r
    have hrad : radical n = 2 * r := radical_eq_of_even hn heven
    rw [hrad]
    set η := Complex.exp (2 * Real.pi * Complex.I / ((2 * r : ℕ) : ℂ))
    have h2r_pos : 0 < 2 * r := by omega
    have hη : IsPrimitiveRoot η (2 * r) := Complex.isPrimitiveRoot_exp (2 * r) h2r_pos.ne'
    have hM_cop : ∀ j : ℕ, (j * (r + 1) + r).Coprime (2 * r) ↔ j.Coprime r := by
      intro j
      rw [Nat.coprime_mul_iff_right]
      have hM_odd : Odd (j * (r + 1) + r) := by
        rcases hr_odd with ⟨u, hu⟩
        refine ⟨j * (u + 1) + u, ?_⟩
        rw [hu]; ring
      have hM_cop2 : (j * (r + 1) + r).Coprime 2 := Nat.coprime_two_right.mpr hM_odd
      have hM_mod : j * (r + 1) + r ≡ j [MOD r] := by
        have : j * (r + 1) + r = j + r * (j + 1) := by ring
        rw [this]
        exact Nat.ModEq.add_left j (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r (j + 1)))
      rw [and_iff_right hM_cop2]
      exact modeq_coprime_iff hM_mod
    constructor
    · intro hz
      have : NeZero (2 * r) := ⟨h2r_pos.ne'⟩
      obtain ⟨m, _hm_lt, hm_eq⟩ := hη.eq_pow_of_pow_eq_one hz.pow_eq_one
      have hm_cop : m.Coprime (2 * r) := by
        rw [← hη.pow_iff_coprime h2r_pos]
        rwa [hm_eq]
      have hm_cop2 : m.Coprime 2 := (Nat.coprime_mul_iff_right.mp hm_cop).1
      have hm_copr : m.Coprime r := (Nat.coprime_mul_iff_right.mp hm_cop).2
      set j := if m % r = 0 then r else m % r
      have hj1 : 1 ≤ j := by
        dsimp [j]; split_ifs with h <;> omega
      have hj2 : j ≤ r := by
        dsimp [j]; split_ifs with h
        · exact le_refl r
        · exact le_of_lt (Nat.mod_lt m hr_pos)
      have hj_mod : j ≡ m [MOD r] := by
        dsimp [j]; split_ifs with h
        · change r % r = m % r; rw [Nat.mod_self, h]
        · exact Nat.mod_modEq m r
      have hj_cop : j.Coprime r := (modeq_coprime_iff hj_mod).mpr hm_copr
      have hM_mod_r : j * (r + 1) + r ≡ m [MOD r] := by
        have h1 : j * (r + 1) + r ≡ j [MOD r] := by
          have : j * (r + 1) + r = j + r * (j + 1) := by ring
          rw [this]
          exact Nat.ModEq.add_left j (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r (j + 1)))
        exact h1.trans hj_mod
      have hM_mod_2 : j * (r + 1) + r ≡ m [MOD 2] := by
        have hM_odd : Odd (j * (r + 1) + r) := by
          rcases hr_odd with ⟨u, hu⟩; refine ⟨j * (u + 1) + u, ?_⟩; rw [hu]; ring
        have hm_odd : Odd m := Nat.coprime_two_right.mp hm_cop2
        rcases hM_odd with ⟨a, ha⟩
        rcases hm_odd with ⟨b, hb⟩
        change (j * (r + 1) + r) % 2 = m % 2
        omega
      have hM_mod_2r : j * (r + 1) + r ≡ m [MOD 2 * r] :=
        (Nat.modEq_and_modEq_iff_modEq_mul h2_cop_r).mp ⟨hM_mod_2, hM_mod_r⟩
      have hlisted_eq : listed n j = z := by
        rw [listed_eq_pow_even heven, ← hm_eq]
        exact (prim_pow_eq_pow_iff_modeq h2r_pos hη).mpr hM_mod_2r
      have hrat := rat_num_den_of_coprime hr_pos hj_cop
      refine ⟨j, ⟨hj1, hj2, hj_cop, hlisted_eq, hrat.1, hrat.2⟩, ?_⟩
      rintro j' ⟨hj'1, hj'2, _, hlisted', _, _⟩
      have hpow_eq : η ^ (j' * (r + 1) + r) = η ^ (j * (r + 1) + r) := by
        rw [← listed_eq_pow_even heven, ← listed_eq_pow_even heven, hlisted', hlisted_eq]
      have hmod2r : j' * (r + 1) + r ≡ j * (r + 1) + r [MOD 2 * r] :=
        (prim_pow_eq_pow_iff_modeq h2r_pos hη).mp hpow_eq
      have hmodr : j' * (r + 1) + r ≡ j * (r + 1) + r [MOD r] :=
        hmod2r.of_dvd (dvd_mul_left r 2)
      have hj'mod : j' ≡ j [MOD r] := by
        have h1 : j' * (r + 1) + r ≡ j' [MOD r] := by
          have : j' * (r + 1) + r = j' + r * (j' + 1) := by ring
          rw [this]; exact Nat.ModEq.add_left j' (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r (j' + 1)))
        have h2 : j * (r + 1) + r ≡ j [MOD r] := by
          have : j * (r + 1) + r = j + r * (j + 1) := by ring
          rw [this]; exact Nat.ModEq.add_left j (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r (j + 1)))
        exact h1.symm.trans (hmodr.trans h2)
      exact modeq_eq_of_bounds hj'1 hj'2 hj1 hj2 hj'mod
    · rintro ⟨j, ⟨_, _, hj_cop, hlisted, _, _⟩, _⟩
      rw [← hlisted, listed_eq_pow_even heven]
      exact (hη.pow_iff_coprime h2r_pos (j * (r + 1) + r)).mpr ((hM_cop j).mpr hj_cop)
  · -- Case 1: n is odd, radical n = r
    have hrad : radical n = r := radical_eq_of_odd hodd
    rw [hrad]
    set ζ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
    have hζ : IsPrimitiveRoot ζ r := Complex.isPrimitiveRoot_exp r hr_pos.ne'
    set c := (r + 1) / 2
    have h2c : 2 * c = r + 1 := by
      rcases hr_odd with ⟨u, hu⟩; omega
    have hc_cop : c.Coprime r := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd c r ∣ 2 * c := dvd_mul_of_dvd_right (Nat.gcd_dvd_left c r) 2
      have hd2 : Nat.gcd c r ∣ r := Nat.gcd_dvd_right c r
      have hd3 : Nat.gcd c r ∣ 1 := by
        have : 2 * c - r = 1 := by omega
        rw [← this]
        exact Nat.dvd_sub hd1 hd2
      exact Nat.eq_one_of_dvd_one hd3
    have hjc_cop : ∀ j : ℕ, (j * c).Coprime r ↔ j.Coprime r := fun j =>
      ⟨fun h => (Nat.coprime_mul_iff_left.mp h).1, fun h => h.mul_left hc_cop⟩
    constructor
    · intro hz
      have : NeZero r := ⟨hr_pos.ne'⟩
      obtain ⟨m, _hm_lt, hm_eq⟩ := hζ.eq_pow_of_pow_eq_one hz.pow_eq_one
      have hm_cop : m.Coprime r := by
        rw [← hζ.pow_iff_coprime hr_pos]
        rwa [hm_eq]
      set j := if (2 * m) % r = 0 then r else (2 * m) % r
      have hj1 : 1 ≤ j := by dsimp [j]; split_ifs with h <;> omega
      have hj2 : j ≤ r := by
        dsimp [j]; split_ifs with h
        · exact le_refl r
        · exact le_of_lt (Nat.mod_lt (2 * m) hr_pos)
      have hj_mod : j ≡ 2 * m [MOD r] := by
        dsimp [j]; split_ifs with h
        · change r % r = (2 * m) % r; rw [Nat.mod_self, h]
        · exact Nat.mod_modEq (2 * m) r
      have hj_cop : j.Coprime r :=
        (modeq_coprime_iff hj_mod).mpr (h2_cop_r.mul_left hm_cop)
      have hjc_mod : j * c ≡ m [MOD r] := by
        have h1 : j * c ≡ (2 * m) * c [MOD r] := hj_mod.mul_right c
        have h2 : (2 * m) * c = m + r * m := by
          calc (2 * m) * c = m * (2 * c) := by ring
            _ = m * (r + 1) := by rw [h2c]
            _ = m + r * m := by ring
        rw [h2] at h1
        exact h1.trans (Nat.ModEq.add_left m (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r m)))
      have hlisted_eq : listed n j = z := by
        rw [listed_eq_pow_odd hodd, ← hm_eq]
        exact (prim_pow_eq_pow_iff_modeq hr_pos hζ).mpr hjc_mod
      have hrat := rat_num_den_of_coprime hr_pos hj_cop
      refine ⟨j, ⟨hj1, hj2, hj_cop, hlisted_eq, hrat.1, hrat.2⟩, ?_⟩
      rintro j' ⟨hj'1, hj'2, _, hlisted', _, _⟩
      have hpow_eq : ζ ^ (j' * c) = ζ ^ (j * c) := by
        rw [← listed_eq_pow_odd hodd, ← listed_eq_pow_odd hodd, hlisted', hlisted_eq]
      have hmod_jc : j' * c ≡ j * c [MOD r] := (prim_pow_eq_pow_iff_modeq hr_pos hζ).mp hpow_eq
      have hmod_2jc : 2 * (j' * c) ≡ 2 * (j * c) [MOD r] := hmod_jc.mul_left 2
      have hmul2 : ∀ x : ℕ, 2 * (x * c) ≡ x [MOD r] := fun x => by
        have : 2 * (x * c) = x + r * x := by
          calc 2 * (x * c) = x * (2 * c) := by ring
            _ = x * (r + 1) := by rw [h2c]
            _ = x + r * x := by ring
        rw [this]
        exact Nat.ModEq.add_left x (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right r x))
      have hj'mod : j' ≡ j [MOD r] := (hmul2 j').symm.trans (hmod_2jc.trans (hmul2 j))
      exact modeq_eq_of_bounds hj'1 hj'2 hj1 hj2 hj'mod
    · rintro ⟨j, ⟨_, _, hj_cop, hlisted, _, _⟩, _⟩
      rw [← hlisted, listed_eq_pow_odd hodd]
      exact (hζ.pow_iff_coprime hr_pos (j * c)).mpr ((hjc_cop j).mpr hj_cop)

end OMA.S_oeis_a374412.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a374412.main := by
  intro n hn z
  rw [OMA.S_oeis_a374412.Proof.mem_sourcePoly_roots_iff hn z]
  constructor
  · rintro ⟨hzn, hP⟩
    exact (OMA.S_oeis_a374412.Proof.isPrimitiveRoot_radical_iff hn z).mp
      ((OMA.S_oeis_a374412.Proof.eval_periodPoly_ne_zero_iff hn hzn).mp hP)
  · intro h
    have hprim := (OMA.S_oeis_a374412.Proof.isPrimitiveRoot_radical_iff hn z).mpr h
    have hrad_dvd : OMA.S_oeis_a374412.radical n ∣ n :=
      OMA.S_oeis_a374412.Proof.prod_dvd_of_subset_primeFactors Finset.Subset.rfl
    have hzn : z ^ n = 1 := by
      rcases hrad_dvd with ⟨k, hk⟩
      rw [hk, pow_mul, hprim.pow_eq_one, one_pow]
    exact ⟨hzn, (OMA.S_oeis_a374412.Proof.eval_periodPoly_ne_zero_iff hn hzn).mpr hprim⟩
