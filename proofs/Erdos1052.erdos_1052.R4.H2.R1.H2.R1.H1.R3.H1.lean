import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Zsigmondy primitive prime divisor for 1 + q ^ e with odd prime q and odd e >= 3
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R3.H1 := by
  have hbase : ∀ n : ℕ, 3 ≤ n → n < 2 ^ (n - 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_or_eq_of_le hn with hlt | heq
      · have ih' := ih (by omega)
        have hpos : 1 ≤ n := by omega
        calc
          n + 1 < 2 * n := by omega
          _ < 2 * 2 ^ (n - 1) := by omega
          _ = 2 ^ ((n - 1) + 1) := by rw [pow_succ']
          _ = 2 ^ ((n + 1) - 1) := by rw [Nat.sub_add_cancel hpos]; simp
      · have : n + 1 = 3 := heq.symm
        rw [this]
        norm_num
  have hpow_lt : ∀ p a : ℕ, p.Prime → p ≠ 2 → 1 ≤ a → p ^ a < 2 ^ (p ^ a).totient := by
    intro p a hp hp2 ha
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    induction m with
    | zero =>
      rw [add_zero, pow_one, Nat.totient_prime hp]
      exact hbase p hp3
    | succ m ih =>
      have hpa : p ^ (1 + m) < 2 ^ (p ^ (1 + m)).totient := ih (by omega)
      rw [Nat.totient_prime_pow hp (by omega : 0 < 1 + m)] at hpa
      rw [Nat.totient_prime_pow hp (by omega : 0 < 1 + (m + 1))]
      have hexp_le : 1 + (m + 1) ≤ (1 + m) * p := by nlinarith
      have hpow1 : p ^ (1 + (m + 1)) ≤ p ^ ((1 + m) * p) :=
        Nat.pow_le_pow_right hp.pos hexp_le
      have hpow2 : (p ^ (1 + m)) ^ p < (2 ^ (p ^ (1 + m - 1) * (p - 1))) ^ p :=
        Nat.pow_lt_pow_left hpa hp.ne_zero
      have hidx : 1 + (m + 1) - 1 = (1 + m - 1) + 1 := by omega
      calc
        p ^ (1 + (m + 1)) ≤ (p ^ (1 + m)) ^ p := by rw [← pow_mul]; exact hpow1
        _ < (2 ^ (p ^ (1 + m - 1) * (p - 1))) ^ p := hpow2
        _ = 2 ^ (p ^ (1 + (m + 1) - 1) * (p - 1)) := by
          rw [← pow_mul, hidx, pow_succ]
          ring_nf
  have htot : ∀ n : ℕ, 3 ≤ n → Odd n → n < 2 ^ n.totient := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn hodd
      let p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp2 : p ≠ 2 := by
        intro h2
        rw [h2] at hp_dvd
        obtain ⟨t, ht⟩ := hodd
        omega
      let a : ℕ := n.factorization p
      let b : ℕ := ordCompl[p] n
      have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd
      have hn_eq : n = p ^ a * b := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
      have hcop : (p ^ a).Coprime b := (Nat.coprime_ordCompl hp (by omega)).pow_left a
      have hpa_lt : p ^ a < 2 ^ (p ^ a).totient := hpow_lt p a hp hp2 ha
      by_cases hb1 : b = 1
      · rw [hb1, mul_one] at hn_eq
        simpa only [← hn_eq] using hpa_lt
      · have hb_dvd : b ∣ n := Nat.ordCompl_dvd n p
        have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hb_dvd (by omega)
        have hb_odd : Odd b := by
          obtain ⟨t, ht⟩ := hb_dvd
          rcases Nat.even_or_odd b with ⟨k, hk⟩ | hbo
          · exfalso
            obtain ⟨s, hs⟩ := hodd
            have h2s : 2 * (k * t) = 2 * s + 1 := by
              rw [ht, hk] at hs
              linarith
            omega
          · exact hbo
        have hb3 : 3 ≤ b := by
          obtain ⟨k, hk⟩ := hb_odd
          omega
        have hpa3 : 3 ≤ p ^ a := by
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          exact le_trans hp3 (Nat.le_self_pow (by omega : a ≠ 0) p)
        have hb_lt_n : b < n := by
          rw [hn_eq]
          nlinarith
        have hb_lt : b < 2 ^ b.totient := ih b hb_lt_n hb3 hb_odd
        have htot_a : 2 ≤ (p ^ a).totient := by
          by_contra hlt
          have hle : (p ^ a).totient ≤ 1 := by omega
          have h2 : 2 ^ (p ^ a).totient ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
          omega
        have htot_b : 2 ≤ b.totient := by
          by_contra hlt
          have hle : b.totient ≤ 1 := by omega
          have h2 : 2 ^ b.totient ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hle
          omega
        have htot_mul : n.totient = (p ^ a).totient * b.totient := by
          rw [hn_eq]
          exact Nat.totient_mul hcop
        have hsum_le : (p ^ a).totient + b.totient ≤ n.totient := by
          rw [htot_mul]
          nlinarith
        calc
          n = p ^ a * b := hn_eq
          _ < 2 ^ (p ^ a).totient * 2 ^ b.totient := Nat.mul_lt_mul'' hpa_lt hb_lt
          _ = 2 ^ ((p ^ a).totient + b.totient) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ n.totient := Nat.pow_le_pow_right (by decide : 0 < 2) hsum_le
  intro q e hq hq2 he hodd
  let n : ℕ := 2 * e
  let Φval : ℤ := (Polynomial.cyclotomic n ℤ).eval (q : ℤ)
  let N : ℕ := Φval.natAbs
  have hcop2e : Nat.Coprime 2 e :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by obtain ⟨t, ht⟩ := hodd; omega
  have htot2e : n.totient = e.totient := by
    dsimp [n]
    rw [Nat.totient_mul hcop2e, Nat.totient_two, one_mul]
  have he_lt_N : e < N := by
    have hq1 : q ≠ 1 := by have := hq.two_le; omega
    have hcyc_lt : (q - 1) ^ n.totient < N :=
      Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval (by omega : 1 < n) hq1
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hpow2 : 2 ^ e.totient ≤ (q - 1) ^ n.totient := by
      rw [htot2e]
      exact Nat.pow_le_pow_left (by omega) _
    exact lt_trans (htot e he hodd) (lt_of_le_of_lt hpow2 hcyc_lt)
  have hN_ne : N ≠ 0 := by omega
  have hN_dvd : N ∣ 1 + q ^ e := by
    have hn_pos : 0 < n := by omega
    have he_pos : 0 < e := by omega
    have hsub_div : e.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (by omega) ⟨2, by omega⟩
    have hprod_n : ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ n - 1 :=
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn_pos ℤ
    have hprod_e : ∏ i ∈ e.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ e - 1 :=
      Polynomial.prod_cyclotomic_eq_X_pow_sub_one he_pos ℤ
    have hsplit_poly :
        (∏ i ∈ n.divisors \ e.divisors, Polynomial.cyclotomic i ℤ) * (Polynomial.X ^ e - 1) =
          (Polynomial.X ^ e + 1) * (Polynomial.X ^ e - 1) := by
      calc
        (∏ i ∈ n.divisors \ e.divisors, Polynomial.cyclotomic i ℤ) * (Polynomial.X ^ e - 1)
            = (∏ i ∈ n.divisors \ e.divisors, Polynomial.cyclotomic i ℤ) *
                (∏ i ∈ e.divisors, Polynomial.cyclotomic i ℤ) := by rw [hprod_e]
        _ = ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ := Finset.prod_sdiff hsub_div
        _ = Polynomial.X ^ n - 1 := hprod_n
        _ = (Polynomial.X ^ e) ^ 2 - 1 := by rw [show n = e * 2 by omega, pow_mul]
        _ = (Polynomial.X ^ e + 1) * (Polynomial.X ^ e - 1) := by ring
    have hXe_ne : (Polynomial.X ^ e - 1 : Polynomial ℤ) ≠ 0 := by
      intro h0
      have hv := congrArg (Polynomial.eval 0) h0
      simp [he_pos.ne'] at hv
    have hrest_eq :
        ∏ i ∈ n.divisors \ e.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ e + 1 :=
      mul_right_cancel₀ hXe_ne hsplit_poly
    have hn_mem : n ∈ n.divisors \ e.divisors := by
      refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, ?_⟩
      intro hmem
      have hd := Nat.le_of_dvd he_pos (Nat.dvd_of_mem_divisors hmem)
      omega
    have hpoly_dvd : Polynomial.cyclotomic n ℤ ∣ Polynomial.X ^ e + 1 := by
      rw [← hrest_eq]
      exact Finset.dvd_prod_of_mem _ hn_mem
    have hΦ_dvd : Φval ∣ (q : ℤ) ^ e + 1 := by
      obtain ⟨g, hg⟩ := hpoly_dvd
      refine ⟨g.eval (q : ℤ), ?_⟩
      have hv := congrArg (Polynomial.eval (q : ℤ)) hg
      simpa [Φval] using hv
    have hnat : ((q : ℤ) ^ e + 1).natAbs = 1 + q ^ e := by
      have h1 : (((1 + q ^ e : ℕ) : ℤ)).natAbs = 1 + q ^ e := Int.natAbs_natCast (1 + q ^ e)
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_comm] using h1
    simpa only [N, hnat] using Int.natAbs_dvd_natAbs.mpr hΦ_dvd
  have hroot_of_dvd : ∀ r : ℕ, r.Prime → r ∣ N →
      (Polynomial.cyclotomic n (ZMod r)).IsRoot (q : ZMod r) := by
    intro r hr hrN
    have : Fact r.Prime := ⟨hr⟩
    have hr_int : (r : ℤ) ∣ Φval := Int.ofNat_dvd_left.mpr hrN
    have hmod0 : (Φval : ZMod r) = 0 := by
      obtain ⟨k, hk⟩ := hr_int
      rw [hk, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    have heval : (Φval : ZMod r) = (Polynomial.cyclotomic n (ZMod r)).eval (q : ZMod r) := by
      dsimp [Φval]
      change (Int.castRingHom (ZMod r))
        ((Polynomial.cyclotomic n ℤ).eval₂ (RingHom.id ℤ) (q : ℤ)) = _
      rw [Polynomial.hom_eval₂, RingHom.comp_id]
      rw [← Polynomial.map_cyclotomic n (Int.castRingHom (ZMod r)), Polynomial.eval_map]
      simp
    rw [Polynomial.IsRoot.def, ← heval]
    exact hmod0
  have hsum_range_two : ∀ r : ℕ, 2 * ∑ i ∈ Finset.range r, i = r * (r - 1) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases r with
      | zero => simp
      | succ r =>
        have hsub1 : (r + 1) - 1 = r := by omega
        have hsub2 : (r + 1 + 1) - 1 = r + 1 := by omega
        rw [hsub1, hsub2]
        ring
  have hr_prop : ∀ r : ℕ, r.Prime → r ∣ N → r ∣ n →
      r ≠ 2 ∧ (∀ p : ℕ, p.Prime → p ∣ n → p ≠ r → p < r) ∧ ¬ r ^ 2 ∣ N := by
    intro r hr hrN hrn
    have : Fact r.Prime := ⟨hr⟩
    have hroot := hroot_of_dvd r hr hrN
    let k : ℕ := n.factorization r
    let m : ℕ := ordCompl[r] n
    have hk : 1 ≤ k := (hr.dvd_iff_one_le_factorization (by omega)).mp hrn
    have hn_fac : r ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n r
    have hrm : ¬ r ∣ m := Nat.not_dvd_ordCompl hr (by omega)
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (Nat.ordCompl_dvd n r) (by omega)
    have : NeZero (m : ZMod r) := ⟨fun h0 => hrm ((ZMod.natCast_eq_zero_iff m r).mp h0)⟩
    have hroot' : (Polynomial.cyclotomic (r ^ k * m) (ZMod r)).IsRoot (q : ZMod r) := by
      rwa [hn_fac]
    have hprim_m : IsPrimitiveRoot (q : ZMod r) m :=
      (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP).mp hroot'
    have hr2 : r ≠ 2 := by
      intro h2
      subst r
      have he_dvd : e ∣ m := by
        have h2e_cop : Nat.Coprime e (2 ^ k) := (Nat.Coprime.pow_left k hcop2e).symm
        have h2n : e ∣ 2 ^ k * m := by
          rw [hn_fac]
          exact ⟨2, by dsimp [n]; ring⟩
        exact h2e_cop.dvd_of_dvd_mul_left h2n
      have hm_eq_e : m = e := by
        have hdiv : 2 ^ k * m = 2 * e := hn_fac
        have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega : k ≠ 0) 2
        nlinarith [Nat.le_of_dvd hm_pos he_dvd]
      have hq_odd : Odd q := by
        rcases hq.eq_two_or_odd with h2 | hqo
        · exact absurd h2 hq2
        · exact Nat.odd_iff.mpr hqo
      have hq_mod : (q : ZMod 2) = 1 := by
        obtain ⟨t, ht⟩ := hq_odd
        rw [ht]
        push_cast
        have h2z : (2 : ZMod 2) = 0 := by simpa using ZMod.natCast_self 2
        rw [h2z, zero_mul, zero_add]
      have hpow1 : (q : ZMod 2) ^ 1 = 1 := by rw [pow_one, hq_mod]
      have hm_dvd1 : m ∣ 1 := hprim_m.dvd_of_pow_eq_one 1 hpow1
      have hm_le1 : m ≤ 1 := Nat.le_of_dvd (by decide) hm_dvd1
      omega
    have hlt_all : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ r → p < r := by
      intro p hp hpn hne
      have hp_dvd_m : p ∣ m := by
        have hpm : p ∣ r ^ k * m := hn_fac.symm ▸ hpn
        exact (hp.dvd_mul.mp hpm).resolve_left fun hprk =>
          hne ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hprk))
      have hq_nz : (q : ZMod r) ≠ 0 := by
        intro hq0
        have hp1 := hprim_m.pow_eq_one
        rw [hq0, zero_pow hm_pos.ne'] at hp1
        exact zero_ne_one hp1
      have hflt : (q : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq_nz
      have hm_dvd_r1 : m ∣ r - 1 := hprim_m.dvd_of_pow_eq_one (r - 1) hflt
      have hr_ge3 : 3 ≤ r := by have := hr.two_le; omega
      exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (hp_dvd_m.trans hm_dvd_r1)) (by omega)
    have hsqfree : ¬ r ^ 2 ∣ N := by
      intro hr2_dvd
      let u : ℕ := n / r
      have hu_eq : r * u = n := Nat.mul_div_cancel' hrn
      have hu_pos : 0 < u :=
        Nat.pos_of_ne_zero fun h => by
          rw [h, mul_zero] at hu_eq
          exact absurd hu_eq.symm (by dsimp [n]; omega)
      have hu_dvd_n : u ∣ n := ⟨r, by rw [← hu_eq, mul_comm]⟩
      have hdiv_sub : u.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (by omega) hu_dvd_n
      have hprod_n : ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ n - 1 :=
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℤ
      have hprod_u : ∏ i ∈ u.divisors, Polynomial.cyclotomic i ℤ = Polynomial.X ^ u - 1 :=
        Polynomial.prod_cyclotomic_eq_X_pow_sub_one hu_pos ℤ
      have hgeom :
          (∑ i ∈ Finset.range r, (Polynomial.X ^ u : Polynomial ℤ) ^ i) * (Polynomial.X ^ u - 1) =
            Polynomial.X ^ n - 1 := by
        rw [geom_sum_mul (Polynomial.X ^ u) r, ← pow_mul, mul_comm u r, hu_eq]
      have hsplit_u :
          (∏ i ∈ n.divisors \ u.divisors, Polynomial.cyclotomic i ℤ) * (Polynomial.X ^ u - 1) =
            (∑ i ∈ Finset.range r, (Polynomial.X ^ u : Polynomial ℤ) ^ i) * (Polynomial.X ^ u - 1) := by
        calc
          (∏ i ∈ n.divisors \ u.divisors, Polynomial.cyclotomic i ℤ) * (Polynomial.X ^ u - 1)
              = (∏ i ∈ n.divisors \ u.divisors, Polynomial.cyclotomic i ℤ) *
                  (∏ i ∈ u.divisors, Polynomial.cyclotomic i ℤ) := by rw [hprod_u]
          _ = ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ := Finset.prod_sdiff hdiv_sub
          _ = Polynomial.X ^ n - 1 := hprod_n
          _ = (∑ i ∈ Finset.range r, (Polynomial.X ^ u : Polynomial ℤ) ^ i) *
                (Polynomial.X ^ u - 1) := hgeom.symm
      have hXu_ne : (Polynomial.X ^ u - 1 : Polynomial ℤ) ≠ 0 := by
        intro h0
        have hv := congrArg (Polynomial.eval 0) h0
        simp [hu_pos.ne'] at hv
      have hrest_u :
          ∏ i ∈ n.divisors \ u.divisors, Polynomial.cyclotomic i ℤ =
            ∑ i ∈ Finset.range r, (Polynomial.X ^ u : Polynomial ℤ) ^ i :=
        mul_right_cancel₀ hXu_ne hsplit_u
      have hn_mem_u : n ∈ n.divisors \ u.divisors := by
        refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩, ?_⟩
        intro hmem
        have hle := Nat.le_of_dvd hu_pos (Nat.dvd_of_mem_divisors hmem)
        have h2r := hr.two_le
        nlinarith
      have hpoly_u :
          Polynomial.cyclotomic n ℤ ∣ ∑ i ∈ Finset.range r, (Polynomial.X ^ u : Polynomial ℤ) ^ i := by
        rw [← hrest_u]
        exact Finset.dvd_prod_of_mem _ hn_mem_u
      let t : ℤ := (q : ℤ) ^ u
      have hΦ_sum : Φval ∣ ∑ i ∈ Finset.range r, t ^ i := by
        obtain ⟨g, hg⟩ := hpoly_u
        refine ⟨g.eval (q : ℤ), ?_⟩
        have hv := congrArg (Polynomial.eval (q : ℤ)) hg
        rw [Polynomial.eval_mul, Polynomial.eval_finsetSum] at hv
        simpa [Φval, t] using hv
      have hm_dvd_u : m ∣ u := by
        have hk1 : r ^ k = r * r ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hmul : r * (r ^ (k - 1) * m) = r * u := by
          calc
            r * (r ^ (k - 1) * m) = (r * r ^ (k - 1)) * m := by ring
            _ = r ^ k * m := by rw [← hk1]
            _ = n := hn_fac
            _ = r * u := hu_eq.symm
        exact ⟨r ^ (k - 1), by rw [mul_comm]; exact (Nat.mul_left_cancel hr.pos hmul).symm⟩
      have ht_mod1 : (t : ZMod r) = 1 := by
        obtain ⟨s, hs⟩ := hm_dvd_u
        have hpq : (q : ZMod r) ^ u = 1 := by
          rw [hs, pow_mul, hprim_m.pow_eq_one, one_pow]
        dsimp [t]
        push_cast
        exact hpq
      have hr_dvd_t1 : (r : ℤ) ∣ t - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ht_mod1, sub_self]
      obtain ⟨c, hc⟩ := hr_dvd_t1
      have ht_eq : t = 1 + (r : ℤ) * c := by linarith
      have hpow_cong : ∀ i : ℕ, ∃ z : ℤ, t ^ i = 1 + (i : ℤ) * (r : ℤ) * c + (r : ℤ) ^ 2 * z := by
        intro i
        induction i with
        | zero => exact ⟨0, by simp⟩
        | succ i ih =>
          obtain ⟨z, hz⟩ := ih
          refine ⟨(r : ℤ) * c * z + (i : ℤ) * c ^ 2 + z, ?_⟩
          rw [pow_succ, hz, ht_eq]
          push_cast
          ring
      have hsum_cong : ∀ s : ℕ, ∃ z : ℤ,
          ∑ i ∈ Finset.range s, t ^ i =
            (s : ℤ) + ((∑ i ∈ Finset.range s, i : ℕ) : ℤ) * (r : ℤ) * c + (r : ℤ) ^ 2 * z := by
        intro s
        induction s with
        | zero => exact ⟨0, by simp⟩
        | succ s ih =>
          obtain ⟨z, hz⟩ := ih
          obtain ⟨w, hw⟩ := hpow_cong s
          refine ⟨z + w, ?_⟩
          rw [Finset.sum_range_succ, hz, Finset.sum_range_succ, hw]
          push_cast
          ring
      obtain ⟨z, hz⟩ := hsum_cong r
      have hr_odd : Odd r := by
        rcases hr.eq_two_or_odd with h2 | ho
        · exact absurd h2 hr2
        · exact Nat.odd_iff.mpr ho
      have hr_dvd_tri : r ∣ ∑ i ∈ Finset.range r, i := by
        obtain ⟨w, hw⟩ := hr_odd
        have htri := hsum_range_two r
        have hw1 : r - 1 = 2 * w := by omega
        rw [hw1] at htri
        have heq2 : 2 * ∑ i ∈ Finset.range r, i = 2 * (r * w) := by rw [htri]; ring
        exact ⟨w, Nat.mul_left_cancel (by decide : 0 < 2) heq2⟩
      obtain ⟨y, hy⟩ := hr_dvd_tri
      have hr2_dvd_int : (r : ℤ) ^ 2 ∣ Φval := by
        simpa [N, show ((r : ℤ) ^ 2).natAbs = r ^ 2 by simp] using
          Int.natAbs_dvd_natAbs.mpr (by simpa [N] using Int.ofNat_dvd_left.mpr hr2_dvd)
      have hr2_dvd_sum : (r : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range r, t ^ i := hr2_dvd_int.trans hΦ_sum
      have hr2_dvd_r : (r : ℤ) ^ 2 ∣ (r : ℤ) := by
        rw [hz, hy] at hr2_dvd_sum
        push_cast at hr2_dvd_sum
        have hdvd := dvd_sub hr2_dvd_sum (dvd_mul_right ((r : ℤ) ^ 2) ((y : ℤ) * c + z))
        have hr_eq : (r : ℤ) + ((r : ℤ) * (y : ℤ)) * (r : ℤ) * c + (r : ℤ) ^ 2 * z -
            (r : ℤ) ^ 2 * ((y : ℤ) * c + z) = (r : ℤ) := by ring
        rwa [hr_eq] at hdvd
      have hnat_dvd : r ^ 2 ∣ r := by
        have h := Int.natAbs_dvd_natAbs.mpr hr2_dvd_r
        simpa using h
      have hle_r : r ^ 2 ≤ r := Nat.le_of_dvd hr.pos hnat_dvd
      have h3 : 3 ≤ r := by have := hr.two_le; omega
      nlinarith
    exact ⟨hr2, hlt_all, hsqfree⟩
  have hex_prim : ∃ r ∈ N.primeFactors, ¬ r ∣ n := by
    by_contra hall
    push Not at hall
    have hN_gt3 : 3 < N := lt_of_le_of_lt he he_lt_N
    let r₀ : ℕ := N.minFac
    have hr₀ : r₀.Prime := Nat.minFac_prime (by omega)
    have hr₀_dvd : r₀ ∣ N := Nat.minFac_dvd N
    have hr₀_mem : r₀ ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hr₀, hr₀_dvd, hN_ne⟩
    have hr₀_n : r₀ ∣ n := hall r₀ hr₀_mem
    have hord1 : ordCompl[r₀] N = 1 := by
      by_contra hne1
      let p : ℕ := (ordCompl[r₀] N).minFac
      have hp : p.Prime := Nat.minFac_prime hne1
      have hp_dvd : p ∣ N := (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd N r₀)
      have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, hN_ne⟩
      have hp_n : p ∣ n := hall p hp_mem
      have hne_pr : p ≠ r₀ := by
        intro heq
        have hsub : p ∣ ordCompl[r₀] N := Nat.minFac_dvd (ordCompl[r₀] N)
        rw [heq] at hsub
        exact Nat.not_dvd_ordCompl hr₀ hN_ne hsub
      have hlt1 := (hr_prop r₀ hr₀ hr₀_dvd hr₀_n).2.1 p hp hp_n hne_pr
      have hlt2 := (hr_prop p hp hp_dvd hp_n).2.1 r₀ hr₀ hr₀_n hne_pr.symm
      omega
    have hN_pow : r₀ ^ N.factorization r₀ = N := by
      have h := Nat.ordProj_mul_ordCompl_eq_self N r₀
      rwa [hord1, mul_one] at h
    have hprop := hr_prop r₀ hr₀ hr₀_dvd hr₀_n
    have hfac_le : N.factorization r₀ ≤ 1 := by
      by_contra h2
      have h2le : 2 ≤ N.factorization r₀ := by omega
      exact hprop.2.2 ((hr₀.pow_dvd_iff_le_factorization hN_ne).mpr h2le)
    have hN_le_r : N ≤ r₀ := by
      rw [← hN_pow]
      calc
        r₀ ^ N.factorization r₀ ≤ r₀ ^ 1 := Nat.pow_le_pow_right hr₀.pos hfac_le
        _ = r₀ := pow_one r₀
    have hr₀_e : r₀ ∣ e := by
      have h2r : Nat.Coprime r₀ 2 :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 =>
          hprop.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr₀).mp h2).symm).symm
      exact h2r.dvd_of_dvd_mul_left (show r₀ ∣ 2 * e from hr₀_n)
    have hr₀_le_e : r₀ ≤ e := Nat.le_of_dvd (by omega) hr₀_e
    omega
  obtain ⟨r, hr_mem, hr_ndvd⟩ := hex_prim
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvdN : r ∣ N := Nat.dvd_of_mem_primeFactors hr_mem
  have hr2 : r ≠ 2 := fun h2 => hr_ndvd (h2 ▸ ⟨e, rfl⟩)
  have hr_dvd : r ∣ 1 + q ^ e := hr_dvdN.trans hN_dvd
  refine ⟨r, hr, hr2, hr_dvd, fun k hk0 hkn => ?_⟩
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero (n : ZMod r) := ⟨fun h0 => hr_ndvd ((ZMod.natCast_eq_zero_iff n r).mp h0)⟩
  have hroot := hroot_of_dvd r hr hr_dvdN
  have hprim : IsPrimitiveRoot (q : ZMod r) n := Polynomial.isRoot_cyclotomic_iff.mp hroot
  intro hdiv
  have hpow1 : (q : ZMod r) ^ k = 1 := by
    have hle : 1 ≤ q ^ k := Nat.one_le_pow k q hq.pos
    have hzero : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at hzero
    exact hzero
  have hnk : n ∣ k := hprim.dvd_of_pow_eq_one k hpow1
  have hn_le : n ≤ k := Nat.le_of_dvd hk0 hnk
  omega
