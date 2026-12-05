import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R4

namespace OMA.P_Erdos1052_erdos_1052_R8_H2_R4_H1


open scoped BigOperators Classical
open Finset

private lemma prod_unitary_eq_two_mul {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  have hn_pos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  let U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  have hU_sum : ∑ d ∈ U, d = 2 * n := by
    have hprop_eq : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, Finset.mem_filter, Finset.mem_Ico,
        Finset.mem_erase, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hdn⟩, hdvd, hcop⟩
        exact ⟨hdn.ne, ⟨hdvd, hn0⟩, hcop⟩
      · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn_pos
        have hd_le : d ≤ n := Nat.le_of_dvd hn_pos hdvd
        exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdne⟩, hdvd, hcop⟩
    have hn_mem : n ∈ U := by
      simp only [U, Finset.mem_filter, Nat.mem_divisors, dvd_refl, hn0, ne_eq, not_false_eq_true,
        and_self, Nat.div_self hn_pos, Nat.coprime_one_right_eq_true]
    have h1 := hup.1
    rw [hprop_eq] at h1
    have h2 := Finset.sum_erase_add U (fun d => d) hn_mem
    omega
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_dvd_compl : ∀ S ∈ n.primeFactors.powerset, f S * f (n.primeFactors \ S) = n := by
    intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    simp only [f]
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hf_cop : ∀ S ∈ n.primeFactors.powerset, (f S).Coprime (f (n.primeFactors \ S)) := by
    intro S hS
    have hsub : S ⊆ n.primeFactors := Finset.mem_powerset.mp hS
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub hp)
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
    have hpq : p ≠ q := fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp)
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow _ _
  have hf_mem_U : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hmul := hf_dvd_compl S hS
    have hcop := hf_cop S hS
    have hpos : 0 < f S := Nat.pos_of_ne_zero fun h0 => hn0 (by rw [← hmul, h0, zero_mul])
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      calc n / f S = (f S * f (n.primeFactors \ S)) / f S := by rw [hmul]
        _ = f (n.primeFactors \ S) := Nat.mul_div_cancel_left _ hpos
    simp only [U, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨⟨f (n.primeFactors \ S), hmul.symm⟩, hn0⟩, hdiv ▸ hcop⟩
  have hf_inj : Set.InjOn f (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro S1 hS1 S2 hS2 hfeq
    have hsub1 : S1 ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hS1)
    have hsub2 : S2 ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_coe.mp hS2)
    have hp_mem : ∀ S ⊆ n.primeFactors, ∀ p ∈ n.primeFactors, p ∣ f S ↔ p ∈ S := by
      intro S hsub p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · intro hdvd
        rw [hp_prime.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨q, hqS, hq⟩ := hdvd
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub hqS)
        have hd : p ∣ q := hp_prime.dvd_of_dvd_pow hq
        have heq : p = q := (hq_prime.eq_one_or_self_of_dvd p hd).resolve_left hp_prime.ne_one
        exact heq ▸ hqS
      · intro hpS
        have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact hp))
        exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hpS)
    ext p
    by_cases hp : p ∈ n.primeFactors
    · rw [← hp_mem S1 hsub1 p hp, ← hp_mem S2 hsub2 p hp, hfeq]
    · exact ⟨fun h => absurd (hsub1 h) hp, fun h => absurd (hsub2 h) hp⟩
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdvd, _⟩, hcop⟩ := hd
    have hd0 : d ≠ 0 := fun h0 => hn0 (by rw [h0] at hdvd; exact zero_dvd_iff.mp hdvd)
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    have hfac_eq : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
      have hnd0 : n / d ≠ 0 := fun h0 => hn0 (by rw [← hmul, h0, mul_zero])
      rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply]
      have hp_nd : ¬ p ∣ n / d := by
        intro hdiv
        have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hp1 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hp_d hdiv
        rw [hcop.gcd_eq_one] at hp1
        exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one hp1
      have h0 : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_nd
      omega
    calc f d.primeFactors
        = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
            Finset.prod_congr rfl fun p hp => by rw [hfac_eq p hp]
      _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm
  rw [Finset.prod_add]
  have hterm : ∀ S ∈ n.primeFactors.powerset,
      (∏ p ∈ S, p ^ n.factorization p) * (∏ _p ∈ n.primeFactors \ S, (1 : ℕ)) = f S := by
    intro S _; simp [f]
  rw [Finset.sum_congr rfl hterm]
  have hsum_img : ∑ d ∈ n.primeFactors.powerset.image f, d = ∑ S ∈ n.primeFactors.powerset, f S :=
    Finset.sum_image (f := id) hf_inj
  have himg : n.primeFactors.powerset.image f = U := by
    ext d; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨S, hS, rfl⟩; exact hf_mem_U S hS, hf_surj d⟩
  rw [← hsum_img, himg, hU_sum]

private lemma prod_one_add_inv_eq_two {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) = 2 := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have hprod_nat := prod_unitary_eq_two_mul hup
  have hn_prod : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hQ_prod : ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) = 2 * (n : ℚ) := by
    exact_mod_cast hprod_nat
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  have htermQ : ∀ p ∈ n.primeFactors,
      (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) * ((p ^ n.factorization p : ℕ) : ℚ) =
      ((p ^ n.factorization p : ℕ) : ℚ) + 1 := by
    intro p hp
    have hp0 : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
    field_simp [hp0]
  have hmul : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) * (n : ℚ) = 2 * (n : ℚ) := by
    calc (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) * (n : ℚ)
        = (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) *
            (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) := by rw [hn_prod]
      _ = ∏ p ∈ n.primeFactors, ((1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) *
            ((p ^ n.factorization p : ℕ) : ℚ)) := Finset.prod_mul_distrib.symm
      _ = ∏ p ∈ n.primeFactors, (((p ^ n.factorization p : ℕ) : ℚ) + 1) :=
            Finset.prod_congr rfl htermQ
      _ = 2 * (n : ℚ) := hQ_prod
  exact mul_right_cancel₀ hnQ hmul

private lemma v2_sum_odd_eq {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (p ^ n.factorization p + 1) = padicValNat 2 n + 1 := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hprod_nat := prod_unitary_eq_two_mul hup
  have h2n_val : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
    rw [padicValNat.mul (by norm_num) hn0, padicValNat.self (by norm_num)]; omega
  have hprod_val : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ n.factorization p + 1 ≠ 0) →
      padicValNat 2 (∏ p ∈ s, (p ^ n.factorization p + 1)) =
      ∑ p ∈ s, padicValNat 2 (p ^ n.factorization p + 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hne
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have ha0 := hne a (Finset.mem_insert_self a s)
      have hs0 : ∏ p ∈ s, (p ^ n.factorization p + 1) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p hp => hne p (Finset.mem_insert_of_mem hp)
      rw [padicValNat.mul ha0 hs0, ih (fun p hp => hne p (Finset.mem_insert_of_mem hp))]
  have hfull : ∑ p ∈ n.primeFactors, padicValNat 2 (p ^ n.factorization p + 1) = padicValNat 2 n + 1 := by
    rw [← hprod_val _ (fun _ _ => Nat.succ_ne_zero _), hprod_nat, h2n_val]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [← Finset.add_sum_erase n.primeFactors _ h2] at hfull
    have he2 : 1 ≤ n.factorization 2 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact h2))
    have hodd : ¬ 2 ∣ 2 ^ n.factorization 2 + 1 := by
      have hd : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro h; have := (Nat.dvd_add_right hd).mp h; norm_num at this
    have hz : padicValNat 2 (2 ^ n.factorization 2 + 1) = 0 :=
      padicValNat.eq_zero_of_not_dvd hodd
    omega
  · rw [Finset.erase_eq_of_notMem h2]; exact hfull

private lemma odd_v2_ge_one {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    1 ≤ padicValNat 2 (p ^ n.factorization p + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  have hodd : Odd (p ^ n.factorization p) := (hpr.odd_of_ne_two hne2).pow
  have h2 : 2 ∣ p ^ n.factorization p + 1 := by rcases hodd with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
  exact one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) h2

private lemma v2_pow_add_one_mod4 {p e : ℕ} (hp4 : p % 4 = 3) (he : Odd e) :
    2 ≤ padicValNat 2 (p ^ e + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : (p ^ e) % 4 = 3 := by
    rcases he with ⟨k, rfl⟩
    have hsq : (p * p) % 4 = 1 := by rw [Nat.mul_mod, hp4]
    rw [pow_add, pow_one, pow_mul, show p ^ 2 = p * p by ring, Nat.mul_mod, Nat.pow_mod, hsq, hp4]
    norm_num
  have h4 : 2 ^ 2 ∣ p ^ e + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp h4

private lemma v2_seven_pow_add_one_odd {e : ℕ} (he : Odd e) :
    3 ≤ padicValNat 2 (7 ^ e + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod : (7 ^ e) % 8 = 7 := by
    rcases he with ⟨k, rfl⟩
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h8 : 2 ^ 3 ∣ 7 ^ e + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp h8

private lemma factor_dvd_two_mul {n p : ℕ} (hup : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_unitary_eq_two_mul hup]
  exact Finset.dvd_prod_of_mem _ hp

private lemma odd_dvd_n_of_dvd_factor {n p d : ℕ} (hup : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hd_odd : Nat.Coprime d 2) (hd : d ∣ p ^ n.factorization p + 1) :
    d ∣ n :=
  hd_odd.dvd_of_dvd_mul_left (dvd_trans hd (factor_dvd_two_mul hup hp))

private lemma prime_mem_O_of_dvd_factor {n p q : ℕ} (hup : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p ^ n.factorization p + 1) :
    q ∈ n.primeFactors.erase 2 := by
  have hcop : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn : q ∣ n := odd_dvd_n_of_dvd_factor hup hp hcop hd
  exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hup.2.ne'⟩⟩

private lemma odd_prod_eq {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) =
      (2 : ℚ) ^ (padicValNat 2 n + 1) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hn0 : n ≠ 0 := hup.2.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]; omega
  have hfull := prod_one_add_inv_eq_two hup
  rw [← Finset.mul_prod_erase n.primeFactors _ h2mem, hfac2] at hfull
  have hpos : ((2 : ℚ) ^ padicValNat 2 n + 1) ≠ 0 := by positivity
  have h2pow : ((2 ^ padicValNat 2 n : ℕ) : ℚ) = (2 : ℚ) ^ padicValNat 2 n := by push_cast; rfl
  rw [h2pow] at hfull
  have hfactor : (1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹ =
      ((2 : ℚ) ^ padicValNat 2 n + 1) / (2 : ℚ) ^ padicValNat 2 n := by
    have h2ne : (2 : ℚ) ^ padicValNat 2 n ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hfactor] at hfull
  have h2ne : (2 : ℚ) ^ padicValNat 2 n ≠ 0 := by positivity
  have hmul := congrArg (fun x => x * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1))) hfull
  calc ∏ p ∈ n.primeFactors.erase 2, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)
      = ((2 : ℚ) ^ padicValNat 2 n + 1) / (2 : ℚ) ^ padicValNat 2 n *
          (∏ p ∈ n.primeFactors.erase 2, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) *
          ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) := by
            field_simp [hpos, h2ne]
    _ = 2 * ((2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1)) := hmul
    _ = (2 : ℚ) ^ (padicValNat 2 n + 1) / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
          rw [pow_succ]; ring

private lemma factor_le_of_exp_ge {p e k : ℕ} (hp : 1 ≤ p) (hk : k ≤ e) :
    (1 : ℚ) + ((p ^ e : ℕ) : ℚ)⁻¹ ≤ 1 + ((p ^ k : ℕ) : ℚ)⁻¹ := by
  have hpow : p ^ k ≤ p ^ e := Nat.pow_le_pow_right hp hk
  have hpos : (0 : ℚ) < ((p ^ k : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_pos (by omega : 0 < p)
  have hle : ((p ^ k : ℕ) : ℚ) ≤ ((p ^ e : ℕ) : ℚ) := by exact_mod_cast hpow
  linarith [inv_anti₀ hpos hle]

/-- Universal prime-avoiding Euler product ceiling via pigeonhole on `orderEmbOfFin`! -/
private lemma prod_prime_avoid_le (R F : Finset ℕ) (e : ℕ → ℕ) (L : List ℕ)
    (hR : ∀ q ∈ R, q.Prime ∧ 3 ≤ q ∧ q ∉ F)
    (he : ∀ q ∈ R, 1 ≤ e q)
    (hcard : R.card ≤ L.length)
    (hL_sorted : L.Pairwise (· < ·))
    (hL_pos : ∀ x ∈ L, 0 < x)
    (hL_complete : ∀ x < L.foldr max 0, 3 ≤ x → x.Prime → x ∉ F → x ∈ L) :
    ∏ q ∈ R, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (L.map (fun x : ℕ => (1 : ℚ) + (x : ℚ)⁻¹)).prod := by
  have hstep1 : ∏ q ∈ R, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ ∏ q ∈ R, (1 + (q : ℚ)⁻¹) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => ?_)
    have hqpos : 1 ≤ q := by have := (hR q hq).2.1; omega
    have := factor_le_of_exp_ge hqpos (he q hq)
    simpa [pow_one] using this
  let emb := R.orderEmbOfFin rfl
  have hprod_emb : ∏ q ∈ R, (1 + (q : ℚ)⁻¹) = ∏ i : Fin R.card, (1 + (emb i : ℚ)⁻¹) := by
    symm
    refine Finset.prod_bij (fun (i : Fin R.card) _ => emb i) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.orderEmbOfFin_mem R rfl i
    · intro i1 _ i2 _ h; exact emb.injective h
    · intro q hq
      have : q ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hq
      obtain ⟨i, hi⟩ := this; exact ⟨i, Finset.mem_univ _, hi⟩
    · intro _ _; rfl
  -- Helper: any element of L is ≤ L.foldr max 0
  have hmem_le_foldr : ∀ (M : List ℕ) (x : ℕ), x ∈ M → x ≤ M.foldr max 0 := by
    intro M
    induction M with
    | nil => intro x hx; simp at hx
    | cons a t ih =>
      intro x hx
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · exact le_max_left _ _
      · exact le_trans (ih x ht) (le_max_right _ _)
  -- Pigeonhole: for every i : Fin R.card, L[i] ≤ emb i
  have hdom : ∀ i : Fin R.card, L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ ≤ emb i := by
    intro i
    by_contra hlt
    push Not at hlt
    -- Every j ≤ i satisfies emb j < L[i], hence emb j ∈ (L.take i.1).toFinset
    let S : Finset (Fin R.card) := Finset.univ.filter (fun j : Fin R.card => j.1 ≤ i.1)
    have hS_sub : S.image emb ⊆ (L.take i.1).toFinset := by
      intro x hx
      obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.mp hx
      have hji : j ≤ i := (Finset.mem_filter.mp hjS).2
      have hemb_le : emb j ≤ emb i := emb.monotone hji
      have hemb_lt : emb j < L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ := lt_of_le_of_lt hemb_le hlt
      have hmax : L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ ≤ L.foldr max 0 :=
        hmem_le_foldr L _ (List.get_mem L _)
      have hjR := hR (emb j) (Finset.orderEmbOfFin_mem R rfl j)
      have hmemL : emb j ∈ L := hL_complete (emb j) (lt_of_lt_of_le hemb_lt hmax) hjR.2.1 hjR.1 hjR.2.2
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hmemL
      have hki : k.1 < i.1 := by
        by_contra hge
        push Not at hge
        have hle : L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ ≤ L.get k := by
          rcases eq_or_lt_of_le hge with heq | hlt'
          · have : (⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : Fin L.length) = k := Fin.ext heq
            rw [this]
          · exact le_of_lt (List.pairwise_iff_get.mp hL_sorted ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ k hlt')
        omega
      rw [List.mem_toFinset, List.mem_iff_get]
      refine ⟨⟨k.1, by simp; omega⟩, ?_⟩
      change (L.take i.1)[k.1]'(by simp; omega) = emb j
      rw [List.getElem_take, ← List.get_eq_getElem, hk]
    have hcard_img : (S.image emb).card = S.card :=
      Finset.card_image_of_injective S emb.injective
    have hS_card : S.card = i.1 + 1 := by
      have hbij : S.card = (Finset.range (i.1 + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro m hm
          have hm' : m ≤ i.1 := by have := Finset.mem_range.mp hm; omega
          exact ⟨⟨m, lt_of_le_of_lt hm' i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm'⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have htake_card : (L.take i.1).toFinset.card ≤ i.1 := by
      calc (L.take i.1).toFinset.card ≤ (L.take i.1).length := List.toFinset_card_le _
        _ = min i.1 L.length := List.length_take
        _ ≤ i.1 := min_le_left _ _
    have hle := Finset.card_le_card hS_sub
    omega
  have hstep2 : ∏ i : Fin R.card, (1 + (emb i : ℚ)⁻¹) ≤
      ∏ i : Fin R.card, (1 + (L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : ℚ)⁻¹) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => ?_)
    have hpos : (0 : ℚ) < (L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : ℚ) := by
      exact_mod_cast hL_pos _ (List.get_mem L _)
    have hle : (L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : ℚ) ≤ (emb i : ℚ) := by
      exact_mod_cast hdom i
    linarith [inv_anti₀ hpos hle]
  have hstep3 : ∏ i : Fin R.card, (1 + (L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : ℚ)⁻¹) ≤
      ∏ j : Fin L.length, (1 + (L.get j : ℚ)⁻¹) := by
    let T : Finset (Fin L.length) := Finset.univ.filter (fun j : Fin L.length => j.1 < R.card)
    have hT_eq : ∏ i : Fin R.card, (1 + (L.get ⟨i.1, lt_of_lt_of_le i.2 hcard⟩ : ℚ)⁻¹) =
        ∏ j ∈ T, (1 + (L.get j : ℚ)⁻¹) := by
      refine Finset.prod_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hcard⟩) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
      · intro i1 _ i2 _ h; exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        exact ⟨⟨j.1, hj'⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hT_eq]
    have hsplit : (∏ j ∈ Finset.univ \ T, (1 + (L.get j : ℚ)⁻¹)) * (∏ j ∈ T, (1 + (L.get j : ℚ)⁻¹)) =
        ∏ j : Fin L.length, (1 + (L.get j : ℚ)⁻¹) := Finset.prod_sdiff (Finset.subset_univ T)
    have hge1 : ∀ U : Finset (Fin L.length), (1 : ℚ) ≤ ∏ j ∈ U, (1 + (L.get j : ℚ)⁻¹) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : (1 : ℚ) ≤ 1 + (L.get a : ℚ)⁻¹ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℚ) (L.get a))]
        nlinarith
    have hTnn : (0 : ℚ) ≤ ∏ j ∈ T, (1 + (L.get j : ℚ)⁻¹) := Finset.prod_nonneg fun _ _ => by positivity
    have hC1 := hge1 (Finset.univ \ T)
    nlinarith
  have hstep4 : ∏ j : Fin L.length, (1 + (L.get j : ℚ)⁻¹) =
      (L.map (fun x : ℕ => (1 : ℚ) + (x : ℚ)⁻¹)).prod := by
    rw [← List.prod_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.get_eq_getElem]
  exact hstep1.trans (by rw [hprod_emb]; exact hstep2.trans (hstep3.trans hstep4.le))

/-- Helper: extract a finite subset of `O` with sum-of-v2 budget giving cardinality upper bound on `O \ S`. -/
private lemma card_sdiff_le_of_v2_sum {n : ℕ} (hup : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hSO : S ⊆ n.primeFactors.erase 2) :
    ((n.primeFactors.erase 2) \ S).card + ∑ p ∈ S, padicValNat 2 (p ^ n.factorization p + 1) ≤
      padicValNat 2 n + 1 := by
  have hsum := v2_sum_odd_eq hup
  rw [← Finset.sum_sdiff hSO] at hsum
  have hge : ((n.primeFactors.erase 2) \ S).card ≤
      ∑ p ∈ (n.primeFactors.erase 2) \ S, padicValNat 2 (p ^ n.factorization p + 1) := by
    calc ((n.primeFactors.erase 2) \ S).card
        = ∑ _p ∈ (n.primeFactors.erase 2) \ S, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ (n.primeFactors.erase 2) \ S, padicValNat 2 (p ^ n.factorization p + 1) :=
          Finset.sum_le_sum fun p hp => odd_v2_ge_one (Finset.mem_sdiff.mp hp).1
  omega

/-- Helper: every `p ∈ O` has `1 ≤ n.factorization p`, `p.Prime`, and `3 ≤ p`. -/
private lemma mem_O_props {n p : ℕ} (hp : p ∈ n.primeFactors.erase 2) :
    p.Prime ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
  have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
  have hpf : p ∈ n.primeFactors := (Finset.mem_erase.mp hp).2
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have he : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
    rw [Nat.support_factorization]; exact hpf))
  exact ⟨hpr, h3, he⟩

/-- Helper: splitting a subset `S ⊆ O` out of `∏ p ∈ O`. -/
private lemma prod_split_O {n : ℕ} (S : Finset ℕ) (hSO : S ⊆ n.primeFactors.erase 2) :
    (∏ p ∈ S, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) *
      (∏ p ∈ (n.primeFactors.erase 2) \ S, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹)) =
    ∏ p ∈ n.primeFactors.erase 2, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) := by
  rw [mul_comm, Finset.prod_sdiff hSO]

private lemma odd_pow_mod_eq {p e m : ℕ} (he : Odd e) (hmod : p % m = m - 1) (hm : 2 ≤ m) :
    (p ^ e + 1) % m = 0 := by
  rcases he with ⟨k, rfl⟩
  have hsq : (p * p) % m = 1 := by
    rw [Nat.mul_mod, hmod]
    have : (m - 1) * (m - 1) = m * (m - 2) + 1 := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega]; ring
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have h2k : (p ^ (2 * k)) % m = 1 := by
    rw [pow_mul, Nat.pow_mod, show p ^ 2 = p * p by ring, hsq, one_pow, Nat.mod_eq_of_lt (by omega)]
  rw [pow_add, pow_one, Nat.add_mod, Nat.mul_mod, h2k, hmod]
  have : (1 * (m - 1) % m + 1 % m) % m = 0 := by
    rw [one_mul, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.mod_eq_of_lt (by omega : 1 < m),
      show m - 1 + 1 = m by omega, Nat.mod_self]
  exact this

private lemma not_odd_ge_two {e : ℕ} (he1 : 1 ≤ e) (hnodd : ¬ Odd e) : 2 ≤ e := by
  have heven : Even e := Nat.not_odd_iff_even.mp hnodd
  rcases heven with ⟨k, rfl⟩; omega

/-- Helper: complete prime-avoidance check over finite range via decide. -/
private lemma complete_Ico {F : Finset ℕ} {L : List ℕ}
    (h : ∀ x ∈ Finset.range (L.foldr max 0), 3 ≤ x → x.Prime → x ∉ F → x ∈ L) :
    ∀ x < L.foldr max 0, 3 ≤ x → x.Prime → x ∉ F → x ∈ L :=
  fun x hx => h x (Finset.mem_range.mpr hx)

theorem h1_89208 :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → padicValNat 2 n ≤ 6 →
      n = 87360 := by
  intro n hup ha4 ha6
  have hn_pos : 0 < n := hup.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac2]; omega
  set O := n.primeFactors.erase 2 with hO_def
  set e := n.factorization with he_def
  have hprodO := odd_prod_eq hup (by omega)
  have ha_cases : padicValNat 2 n = 4 ∨ padicValNat 2 n = 5 ∨ padicValNat 2 n = 6 := by omega
  -- Helper shorthand for nonnegativity of factor
  have hfnn : ∀ q : ℕ, (0 : ℚ) ≤ 1 + ((q ^ e q : ℕ) : ℚ)⁻¹ := fun _ => by positivity
  have hPnn : ∀ S : Finset ℕ, (0 : ℚ) ≤ ∏ q ∈ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) :=
    fun S => Finset.prod_nonneg fun q _ => hfnn q
  rcases ha_cases with ha | ha | ha
  · -- ==================== CASE a = 4 (impossible) ====================
    rw [ha] at hprodO
    have htarget : ∏ p ∈ O, (1 + ((p ^ e p : ℕ) : ℚ)⁻¹) = 32 / 17 := by
      rw [← hO_def, ← he_def] at hprodO; exact hprodO.trans (by norm_num)
    have h17O : 17 ∈ O := by
      refine prime_mem_O_of_dvd_factor hup h2mem (by decide) (by decide) ?_
      rw [hfac2, ha]; norm_num
    have h17_e : 1 ≤ e 17 := (mem_O_props h17O).2.2
    have h17_v : 1 ≤ padicValNat 2 (17 ^ e 17 + 1) := odd_v2_ge_one h17O
    by_cases he17_odd : Odd (e 17)
    · -- e17 odd ⇒ 9 ∣ 17^e17 + 1 ⇒ 9 ∣ n ⇒ 3 ∈ O and e 3 ≥ 2
      have h9dvd : 9 ∣ 17 ^ e 17 + 1 :=
        Nat.dvd_of_mod_eq_zero (odd_pow_mod_eq he17_odd (by norm_num) (by norm_num))
      have h9n : 9 ∣ n := odd_dvd_n_of_dvd_factor hup (Finset.mem_erase.mp h17O).2 (by decide) h9dvd
      have h3O : 3 ∈ O := Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr
        ⟨by decide, dvd_trans (by decide : 3 ∣ 9) h9n, hn0⟩⟩
      have he3_ge2 : 2 ≤ e 3 := by
        have h32 : 3 ^ 2 ∣ n := by simpa using h9n
        have hle := (Nat.factorization_le_iff_dvd (by decide : 3 ^ 2 ≠ 0) hn0).mpr h32 3
        rw [Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same] at hle
        exact hle
      have h3_v : 1 ≤ padicValNat 2 (3 ^ e 3 + 1) := odd_v2_ge_one h3O
      let S : Finset ℕ := {3, 17}
      have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hbud := card_sdiff_le_of_v2_sum hup S hSO
      rw [← hO_def, ← he_def] at hbud
      rw [ha, Finset.sum_pair (by decide : (3 : ℕ) ≠ 17)] at hbud
      have hRcard : (O \ S).card ≤ 3 := by omega
      have hRle := prod_prime_avoid_le (O \ S) ({3, 17} : Finset ℕ) e [5, 7, 11]
        (fun q hq => by
          obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
          exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
        (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
        (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
      have hsplit := prod_split_O S hSO
      rw [← hO_def, ← he_def] at hsplit
      rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 17)] at hsplit
      have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
        exact (factor_le_of_exp_ge (p := 3) (by omega) he3_ge2).trans (by norm_num)
      have hb17 : (1 : ℚ) + ((17 ^ e 17 : ℕ) : ℚ)⁻¹ ≤ 18 / 17 := by
        exact (factor_le_of_exp_ge (p := 17) (by omega) h17_e).trans (by norm_num)
      have hS_le : (1 + ((3 ^ e 3 : ℕ) : ℚ)⁻¹) * (1 + ((17 ^ e 17 : ℕ) : ℚ)⁻¹) ≤ (10 / 9) * (18 / 17) :=
        mul_le_mul hb3 hb17 (hfnn 17) (by norm_num)
      have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (8 / 7) * (12 / 11) := by
        exact hRle.trans (by norm_num)
      have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
      rw [hsplit, htarget] at htot; norm_num at htot
    · -- e17 even ⇒ e17 ≥ 2
      have he17_ge2 : 2 ≤ e 17 := not_odd_ge_two h17_e he17_odd
      have hb17 : (1 : ℚ) + ((17 ^ e 17 : ℕ) : ℚ)⁻¹ ≤ 290 / 289 := by
        exact (factor_le_of_exp_ge (p := 17) (by omega) he17_ge2).trans (by norm_num)
      by_cases h3O : 3 ∈ O
      · have he3_1 : 1 ≤ e 3 := (mem_O_props h3O).2.2
        by_cases he3_eq1 : e 3 = 1
        · -- e3 = 1 ⇒ v2(3+1) = 2, budget left ≤ 2
          have hv3 : padicValNat 2 (3 ^ e 3 + 1) = 2 := by rw [he3_eq1, show (3 ^ 1 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
          let S : Finset ℕ := {3, 17}
          have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hbud := card_sdiff_le_of_v2_sum hup S hSO
          rw [← hO_def, ← he_def] at hbud
          rw [ha, Finset.sum_pair (by decide : (3 : ℕ) ≠ 17), hv3] at hbud
          have hRcard : (O \ S).card ≤ 2 := by omega
          have hRle := prod_prime_avoid_le (O \ S) ({3, 17} : Finset ℕ) e [5, 7]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit := prod_split_O S hSO
          rw [← hO_def, ← he_def] at hsplit
          rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 17)] at hsplit
          have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 4 / 3 := by rw [he3_eq1]; norm_num
          have hS_le := mul_le_mul hb3 hb17 (hfnn 17) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (8 / 7) := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
          rw [hsplit, htarget] at htot; norm_num at htot
        · -- e3 ≥ 2
          have he3_ge2 : 2 ≤ e 3 := by omega
          have h3_v : 1 ≤ padicValNat 2 (3 ^ e 3 + 1) := odd_v2_ge_one h3O
          let S : Finset ℕ := {3, 17}
          have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hbud := card_sdiff_le_of_v2_sum hup S hSO
          rw [← hO_def, ← he_def] at hbud
          rw [ha, Finset.sum_pair (by decide : (3 : ℕ) ≠ 17)] at hbud
          have hRcard : (O \ S).card ≤ 3 := by omega
          have hRle := prod_prime_avoid_le (O \ S) ({3, 17} : Finset ℕ) e [5, 7, 11]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit := prod_split_O S hSO
          rw [← hO_def, ← he_def] at hsplit
          rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 17)] at hsplit
          have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
            exact (factor_le_of_exp_ge (p := 3) (by omega) he3_ge2).trans (by norm_num)
          have hS_le := mul_le_mul hb3 hb17 (hfnn 17) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (8 / 7) * (12 / 11) := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
          rw [hsplit, htarget] at htot; norm_num at htot
      · -- 3 ∉ O
        let S : Finset ℕ := {17}
        have hSO : S ⊆ O := Finset.singleton_subset_iff.mpr h17O
        have hbud := card_sdiff_le_of_v2_sum hup S hSO
        rw [← hO_def, ← he_def] at hbud
        rw [ha, Finset.sum_singleton] at hbud
        have hRcard : (O \ S).card ≤ 4 := by omega
        have hRle := prod_prime_avoid_le (O \ S) ({3, 17} : Finset ℕ) e [5, 7, 11, 13]
          (fun q hq => by
            obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
            refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
            intro hmem; simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with rfl | rfl
            · exact h3O hqO
            · exact hqS (Finset.mem_singleton_self 17))
          (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
          (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
        have hsplit := prod_split_O S hSO
        rw [← hO_def, ← he_def] at hsplit
        rw [Finset.prod_singleton] at hsplit
        have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (8 / 7) * (12 / 11) * (14 / 13) := by
          exact hRle.trans (by norm_num)
        have htot := mul_le_mul hb17 hR_le' (hPnn (O \ S)) (by norm_num)
        rw [hsplit, htarget] at htot; norm_num at htot
  · -- ==================== CASE a = 5 (impossible) ====================
    rw [ha] at hprodO
    have htarget : ∏ p ∈ O, (1 + ((p ^ e p : ℕ) : ℚ)⁻¹) = 64 / 33 := by
      rw [← hO_def, ← he_def] at hprodO; exact hprodO.trans (by norm_num)
    have h3O : 3 ∈ O := by
      refine prime_mem_O_of_dvd_factor hup h2mem (by decide) (by decide) ?_
      rw [hfac2, ha]; norm_num
    have h11O : 11 ∈ O := by
      refine prime_mem_O_of_dvd_factor hup h2mem (by decide) (by decide) ?_
      rw [hfac2, ha]; norm_num
    have he3_1 : 1 ≤ e 3 := (mem_O_props h3O).2.2
    have he11_1 : 1 ≤ e 11 := (mem_O_props h11O).2.2
    have hv3_1 : 1 ≤ padicValNat 2 (3 ^ e 3 + 1) := odd_v2_ge_one h3O
    have hv11_1 : 1 ≤ padicValNat 2 (11 ^ e 11 + 1) := odd_v2_ge_one h11O
    by_cases he3_eq1 : e 3 = 1
    · have hv3 : padicValNat 2 (3 ^ e 3 + 1) = 2 := by rw [he3_eq1, show (3 ^ 1 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
      have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 4 / 3 := by rw [he3_eq1]; norm_num
      by_cases he11_odd : Odd (e 11)
      · have hv11 : 2 ≤ padicValNat 2 (11 ^ e 11 + 1) := v2_pow_add_one_mod4 (by norm_num) he11_odd
        have hb11 : (1 : ℚ) + ((11 ^ e 11 : ℕ) : ℚ)⁻¹ ≤ 12 / 11 := by
          exact (factor_le_of_exp_ge (p := 11) (by omega) he11_1).trans (by norm_num)
        by_cases h7O : 7 ∈ O
        · have he7_1 : 1 ≤ e 7 := (mem_O_props h7O).2.2
          have hv7_1 : 1 ≤ padicValNat 2 (7 ^ e 7 + 1) := odd_v2_ge_one h7O
          let S : Finset ℕ := {3, 7, 11}
          have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hbud := card_sdiff_le_of_v2_sum hup S hSO
          rw [← hO_def, ← he_def] at hbud
          rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({7, 11} : Finset ℕ)),
            Finset.sum_pair (by decide : (7 : ℕ) ≠ 11), hv3] at hbud
          have h7notodd : ¬ Odd (e 7) := fun h => by
            have := v2_seven_pow_add_one_odd h; omega
          have he7_ge2 : 2 ≤ e 7 := not_odd_ge_two he7_1 h7notodd
          have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 50 / 49 := by
            exact (factor_le_of_exp_ge (p := 7) (by omega) he7_ge2).trans (by norm_num)
          have hRcard : (O \ S).card ≤ 1 := by omega
          have hRle := prod_prime_avoid_le (O \ S) ({3, 7, 11} : Finset ℕ) e [5]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit := prod_split_O S hSO
          rw [← hO_def, ← he_def] at hsplit
          rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({7, 11} : Finset ℕ)),
            Finset.prod_pair (by decide : (7 : ℕ) ≠ 11)] at hsplit
          have h711 := mul_le_mul hb7 hb11 (hfnn 11) (by norm_num)
          have hS_le := mul_le_mul hb3 h711 (mul_nonneg (hfnn 7) (hfnn 11)) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ 6 / 5 := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
          rw [hsplit, htarget] at htot; norm_num at htot
        · -- 7 ∉ O
          let S : Finset ℕ := {3, 11}
          have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hbud := card_sdiff_le_of_v2_sum hup S hSO
          rw [← hO_def, ← he_def] at hbud
          rw [ha, Finset.sum_pair (by decide : (3 : ℕ) ≠ 11), hv3] at hbud
          have hRcard : (O \ S).card ≤ 2 := by omega
          have hRle := prod_prime_avoid_le (O \ S) ({3, 7, 11} : Finset ℕ) e [5, 13]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
              intro hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact hqS (by simp [S])
              · exact h7O hqO
              · exact hqS (by simp [S]))
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit := prod_split_O S hSO
          rw [← hO_def, ← he_def] at hsplit
          rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 11)] at hsplit
          have hS_le := mul_le_mul hb3 hb11 (hfnn 11) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (14 / 13) := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
          rw [hsplit, htarget] at htot; norm_num at htot
      · -- e11 even (≥ 2)
        have he11_ge2 : 2 ≤ e 11 := not_odd_ge_two he11_1 he11_odd
        have hb11 : (1 : ℚ) + ((11 ^ e 11 : ℕ) : ℚ)⁻¹ ≤ 122 / 121 := by
          exact (factor_le_of_exp_ge (p := 11) (by omega) he11_ge2).trans (by norm_num)
        by_cases h7O : 7 ∈ O
        · have he7_1 : 1 ≤ e 7 := (mem_O_props h7O).2.2
          have hv7_1 : 1 ≤ padicValNat 2 (7 ^ e 7 + 1) := odd_v2_ge_one h7O
          let S : Finset ℕ := {3, 7, 11}
          have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption
          have hbud := card_sdiff_le_of_v2_sum hup S hSO
          rw [← hO_def, ← he_def] at hbud
          rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({7, 11} : Finset ℕ)),
            Finset.sum_pair (by decide : (7 : ℕ) ≠ 11), hv3] at hbud
          have hsplit := prod_split_O S hSO
          rw [← hO_def, ← he_def] at hsplit
          rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({7, 11} : Finset ℕ)),
            Finset.prod_pair (by decide : (7 : ℕ) ≠ 11)] at hsplit
          by_cases he7_odd : Odd (e 7)
          · have hv7 : 3 ≤ padicValNat 2 (7 ^ e 7 + 1) := v2_seven_pow_add_one_odd he7_odd
            have hR0 : O \ S = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [hR0, Finset.prod_empty, mul_one] at hsplit
            have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 8 / 7 := by
              exact (factor_le_of_exp_ge (p := 7) (by omega) he7_1).trans (by norm_num)
            have h711 := mul_le_mul hb7 hb11 (hfnn 11) (by norm_num)
            have htot := mul_le_mul hb3 h711 (mul_nonneg (hfnn 7) (hfnn 11)) (by norm_num)
            rw [hsplit, htarget] at htot; norm_num at htot
          · have he7_ge2 : 2 ≤ e 7 := not_odd_ge_two he7_1 he7_odd
            have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 50 / 49 := by
              exact (factor_le_of_exp_ge (p := 7) (by omega) he7_ge2).trans (by norm_num)
            have hRcard : (O \ S).card ≤ 2 := by omega
            have hRle := prod_prime_avoid_le (O \ S) ({3, 7, 11} : Finset ℕ) e [5, 13]
              (fun q hq => by
                obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
                exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
              (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
              (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
            have h711 := mul_le_mul hb7 hb11 (hfnn 11) (by norm_num)
            have hS_le := mul_le_mul hb3 h711 (mul_nonneg (hfnn 7) (hfnn 11)) (by norm_num)
            have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (14 / 13) := by
              exact hRle.trans (by norm_num)
            have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
            rw [hsplit, htarget] at htot; norm_num at htot
        · -- 7 ∉ O, e11 even
          let S : Finset ℕ := {3, 11}
          have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
          have hbud := card_sdiff_le_of_v2_sum hup S hSO
          rw [← hO_def, ← he_def] at hbud
          rw [ha, Finset.sum_pair (by decide : (3 : ℕ) ≠ 11), hv3] at hbud
          have hRcard : (O \ S).card ≤ 3 := by omega
          have hRle := prod_prime_avoid_le (O \ S) ({3, 7, 11} : Finset ℕ) e [5, 13, 17]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
              intro hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl
              · exact hqS (by simp [S])
              · exact h7O hqO
              · exact hqS (by simp [S]))
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit := prod_split_O S hSO
          rw [← hO_def, ← he_def] at hsplit
          rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 11)] at hsplit
          have hS_le := mul_le_mul hb3 hb11 (hfnn 11) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (14 / 13) * (18 / 17) := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
          rw [hsplit, htarget] at htot; norm_num at htot
    · -- e3 ≥ 2
      have he3_ge2 : 2 ≤ e 3 := by omega
      have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
        exact (factor_le_of_exp_ge (p := 3) (by omega) he3_ge2).trans (by norm_num)
      have hb11 : (1 : ℚ) + ((11 ^ e 11 : ℕ) : ℚ)⁻¹ ≤ 12 / 11 := by
        exact (factor_le_of_exp_ge (p := 11) (by omega) he11_1).trans (by norm_num)
      let S : Finset ℕ := {3, 11}
      have hSO : S ⊆ O := by intro x hx; simp only [S, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hbud := card_sdiff_le_of_v2_sum hup S hSO
      rw [← hO_def, ← he_def] at hbud
      rw [ha, Finset.sum_pair (by decide : (3 : ℕ) ≠ 11)] at hbud
      have hRcard : (O \ S).card ≤ 4 := by omega
      have hRle := prod_prime_avoid_le (O \ S) ({3, 11} : Finset ℕ) e [5, 7, 13, 17]
        (fun q hq => by
          obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
          exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
        (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
        (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
      have hsplit := prod_split_O S hSO
      rw [← hO_def, ← he_def] at hsplit
      rw [Finset.prod_pair (by decide : (3 : ℕ) ≠ 11)] at hsplit
      have hS_le := mul_le_mul hb3 hb11 (hfnn 11) (by norm_num)
      have hR_le' : ∏ q ∈ O \ S, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (6 / 5) * (8 / 7) * (14 / 13) * (18 / 17) := by
        exact hRle.trans (by norm_num)
      have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S)) (by norm_num)
      rw [hsplit, htarget] at htot; norm_num at htot
  · -- ==================== CASE a = 6 (unique solution n = 87360) ====================
    rw [ha] at hprodO
    have htarget : ∏ p ∈ O, (1 + ((p ^ e p : ℕ) : ℚ)⁻¹) = 128 / 65 := by
      rw [← hO_def, ← he_def] at hprodO; exact hprodO.trans (by norm_num)
    have h5O : 5 ∈ O := by
      refine prime_mem_O_of_dvd_factor hup h2mem (by decide) (by decide) ?_
      rw [hfac2, ha]; norm_num
    have h13O : 13 ∈ O := by
      refine prime_mem_O_of_dvd_factor hup h2mem (by decide) (by decide) ?_
      rw [hfac2, ha]; norm_num
    have he5_1 : 1 ≤ e 5 := (mem_O_props h5O).2.2
    have he13_1 : 1 ≤ e 13 := (mem_O_props h13O).2.2
    have hv5_1 : 1 ≤ padicValNat 2 (5 ^ e 5 + 1) := odd_v2_ge_one h5O
    have hv13_1 : 1 ≤ padicValNat 2 (13 ^ e 13 + 1) := odd_v2_ge_one h13O
    have hb5 : (1 : ℚ) + ((5 ^ e 5 : ℕ) : ℚ)⁻¹ ≤ 6 / 5 := by
      exact (factor_le_of_exp_ge (p := 5) (by omega) he5_1).trans (by norm_num)
    have hb13 : (1 : ℚ) + ((13 ^ e 13 : ℕ) : ℚ)⁻¹ ≤ 14 / 13 := by
      exact (factor_le_of_exp_ge (p := 13) (by omega) he13_1).trans (by norm_num)
    by_cases h3O : 3 ∈ O
    · have he3_1 : 1 ≤ e 3 := (mem_O_props h3O).2.2
      have hv3_1 : 1 ≤ padicValNat 2 (3 ^ e 3 + 1) := odd_v2_ge_one h3O
      by_cases he3_eq1 : e 3 = 1
      · have hv3 : padicValNat 2 (3 ^ e 3 + 1) = 2 := by rw [he3_eq1, show (3 ^ 1 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
        have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 4 / 3 := by rw [he3_eq1]; norm_num
        by_cases h7O : 7 ∈ O
        · have he7_1 : 1 ≤ e 7 := (mem_O_props h7O).2.2
          have hv7_1 : 1 ≤ padicValNat 2 (7 ^ e 7 + 1) := odd_v2_ge_one h7O
          let S4 : Finset ℕ := {3, 5, 7, 13}
          have hS4O : S4 ⊆ O := by
            intro x hx; simp only [S4, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hbud4 := card_sdiff_le_of_v2_sum hup S4 hS4O
          rw [← hO_def, ← he_def] at hbud4
          rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
            Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
            Finset.sum_pair (by decide : (7 : ℕ) ≠ 13), hv3] at hbud4
          by_cases he7_odd : Odd (e 7)
          · -- SOLE SURVIVING BRANCH: O = {3, 5, 7, 13} and e3 = e5 = e7 = e13 = 1 ⇒ n = 87360!
            have hv7 : 3 ≤ padicValNat 2 (7 ^ e 7 + 1) := v2_seven_pow_add_one_odd he7_odd
            have hR0 : O \ S4 = ∅ := Finset.card_eq_zero.mp (by omega)
            have hOS4 : O = S4 := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hR0) hS4O
            have hsplit4 := prod_split_O S4 hS4O
            rw [← hO_def, ← he_def] at hsplit4
            rw [hR0, Finset.prod_empty, mul_one,
              Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
              Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
              Finset.prod_pair (by decide : (7 : ℕ) ≠ 13), htarget] at hsplit4
            have he7_eq1 : e 7 = 1 := by
              by_contra hne
              have he7_ge3 : 3 ≤ e 7 := by rcases he7_odd with ⟨k, hk⟩; omega
              have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 344 / 343 := by
                exact (factor_le_of_exp_ge (p := 7) (by omega) he7_ge3).trans (by norm_num)
              have h713 := mul_le_mul hb7 hb13 (hfnn 13) (by norm_num)
              have h5713 := mul_le_mul hb5 h713 (mul_nonneg (hfnn 7) (hfnn 13)) (by norm_num)
              have htot := mul_le_mul hb3 h5713 (mul_nonneg (hfnn 5) (mul_nonneg (hfnn 7) (hfnn 13))) (by norm_num)
              rw [hsplit4] at htot; norm_num at htot
            have hb7_eq : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ = 8 / 7 := by rw [he7_eq1]; norm_num
            have hb3_eq : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ = 4 / 3 := by rw [he3_eq1]; norm_num
            have h513_eq : (1 + ((5 ^ e 5 : ℕ) : ℚ)⁻¹) * (1 + ((13 ^ e 13 : ℕ) : ℚ)⁻¹) = 84 / 65 := by
              rw [hb3_eq, hb7_eq] at hsplit4; linarith
            have he5_eq1 : e 5 = 1 := by
              by_contra hne
              have hb5' : (1 : ℚ) + ((5 ^ e 5 : ℕ) : ℚ)⁻¹ ≤ 26 / 25 := by
                exact (factor_le_of_exp_ge (p := 5) (by omega) (show 2 ≤ e 5 by omega)).trans (by norm_num)
              have htot := mul_le_mul hb5' hb13 (hfnn 13) (by norm_num)
              rw [h513_eq] at htot; norm_num at htot
            have he13_eq1 : e 13 = 1 := by
              by_contra hne
              have hb13' : (1 : ℚ) + ((13 ^ e 13 : ℕ) : ℚ)⁻¹ ≤ 170 / 169 := by
                exact (factor_le_of_exp_ge (p := 13) (by omega) (show 2 ≤ e 13 by omega)).trans (by norm_num)
              have htot := mul_le_mul hb5 hb13' (hfnn 13) (by norm_num)
              rw [h513_eq] at htot; norm_num at htot
            have hpf_eq : n.primeFactors = {2, 3, 5, 7, 13} := by
              rw [← Finset.insert_erase h2mem, ← hO_def, hOS4]
            calc n = ∏ p ∈ n.primeFactors, p ^ e p := Nat.prod_primeFactors_pow_factorization hn0
              _ = ∏ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ), p ^ e p := by rw [hpf_eq]
              _ = 2 ^ e 2 * (3 ^ e 3 * (5 ^ e 5 * (7 ^ e 7 * 13 ^ e 13))) := by
                    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
                      Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
              _ = 87360 := by
                    rw [show e 2 = 6 by rw [he_def, hfac2, ha], he3_eq1, he5_eq1, he7_eq1, he13_eq1]
                    norm_num
          · -- 7 ∈ O, e7 even (≥ 2)
            have he7_ge2 : 2 ≤ e 7 := not_odd_ge_two he7_1 he7_odd
            have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 50 / 49 := by
              exact (factor_le_of_exp_ge (p := 7) (by omega) he7_ge2).trans (by norm_num)
            by_cases h11O : 11 ∈ O
            · have he11_1 : 1 ≤ e 11 := (mem_O_props h11O).2.2
              have hv11_1 : 1 ≤ padicValNat 2 (11 ^ e 11 + 1) := odd_v2_ge_one h11O
              let S5 : Finset ℕ := {3, 5, 7, 11, 13}
              have hS5O : S5 ⊆ O := by
                intro x hx; simp only [S5, mem_insert, mem_singleton] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
              have hbud5 := card_sdiff_le_of_v2_sum hup S5 hS5O
              rw [← hO_def, ← he_def] at hbud5
              rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
                Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
                Finset.sum_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
                Finset.sum_pair (by decide : (11 : ℕ) ≠ 13), hv3] at hbud5
              have hsplit5 := prod_split_O S5 hS5O
              rw [← hO_def, ← he_def] at hsplit5
              rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
                Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
                Finset.prod_insert (by decide : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
                Finset.prod_pair (by decide : (11 : ℕ) ≠ 13)] at hsplit5
              by_cases he11_odd : Odd (e 11)
              · have hv11 : 2 ≤ padicValNat 2 (11 ^ e 11 + 1) := v2_pow_add_one_mod4 (by norm_num) he11_odd
                have hR0 : O \ S5 = ∅ := Finset.card_eq_zero.mp (by omega)
                rw [hR0, Finset.prod_empty, mul_one] at hsplit5
                have hb11 : (1 : ℚ) + ((11 ^ e 11 : ℕ) : ℚ)⁻¹ ≤ 12 / 11 := by
                  exact (factor_le_of_exp_ge (p := 11) (by omega) he11_1).trans (by norm_num)
                have h1113 := mul_le_mul hb11 hb13 (hfnn 13) (by norm_num)
                have h71113 := mul_le_mul hb7 h1113 (mul_nonneg (hfnn 11) (hfnn 13)) (by norm_num)
                have h5p := mul_le_mul hb5 h71113 (mul_nonneg (hfnn 7) (mul_nonneg (hfnn 11) (hfnn 13))) (by norm_num)
                have htot := mul_le_mul hb3 h5p (mul_nonneg (hfnn 5) (mul_nonneg (hfnn 7) (mul_nonneg (hfnn 11) (hfnn 13)))) (by norm_num)
                rw [hsplit5, htarget] at htot; norm_num at htot
              · have he11_ge2 : 2 ≤ e 11 := not_odd_ge_two he11_1 he11_odd
                have hb11 : (1 : ℚ) + ((11 ^ e 11 : ℕ) : ℚ)⁻¹ ≤ 122 / 121 := by
                  exact (factor_le_of_exp_ge (p := 11) (by omega) he11_ge2).trans (by norm_num)
                have hRcard : (O \ S5).card ≤ 1 := by omega
                have hRle := prod_prime_avoid_le (O \ S5) ({3, 5, 7, 11, 13} : Finset ℕ) e [17]
                  (fun q hq => by
                    obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
                    exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
                  (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
                  (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
                have h1113 := mul_le_mul hb11 hb13 (hfnn 13) (by norm_num)
                have h71113 := mul_le_mul hb7 h1113 (mul_nonneg (hfnn 11) (hfnn 13)) (by norm_num)
                have h5p := mul_le_mul hb5 h71113 (mul_nonneg (hfnn 7) (mul_nonneg (hfnn 11) (hfnn 13))) (by norm_num)
                have hS_le := mul_le_mul hb3 h5p (mul_nonneg (hfnn 5) (mul_nonneg (hfnn 7) (mul_nonneg (hfnn 11) (hfnn 13)))) (by norm_num)
                have hR_le' : ∏ q ∈ O \ S5, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ 18 / 17 := by
                  exact hRle.trans (by norm_num)
                have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S5)) (by norm_num)
                rw [hsplit5, htarget] at htot; norm_num at htot
            · -- 11 ∉ O, 7 ∈ O (e7 ≥ 2)
              have hRcard : (O \ S4).card ≤ 2 := by omega
              have hRle := prod_prime_avoid_le (O \ S4) ({3, 5, 7, 11, 13} : Finset ℕ) e [17, 19]
                (fun q hq => by
                  obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
                  refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
                  intro hm; simp only [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl | rfl | rfl | rfl
                  · exact hqS (by simp [S4])
                  · exact hqS (by simp [S4])
                  · exact hqS (by simp [S4])
                  · exact h11O hqO
                  · exact hqS (by simp [S4]))
                (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
                (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
              have hsplit4 := prod_split_O S4 hS4O
              rw [← hO_def, ← he_def] at hsplit4
              rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
                Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
                Finset.prod_pair (by decide : (7 : ℕ) ≠ 13)] at hsplit4
              have h713 := mul_le_mul hb7 hb13 (hfnn 13) (by norm_num)
              have h5713 := mul_le_mul hb5 h713 (mul_nonneg (hfnn 7) (hfnn 13)) (by norm_num)
              have hS_le := mul_le_mul hb3 h5713 (mul_nonneg (hfnn 5) (mul_nonneg (hfnn 7) (hfnn 13))) (by norm_num)
              have hR_le' : ∏ q ∈ O \ S4, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (18 / 17) * (20 / 19) := by
                exact hRle.trans (by norm_num)
              have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S4)) (by norm_num)
              rw [hsplit4, htarget] at htot; norm_num at htot
        · -- 7 ∉ O, e3 = 1 ⇒ e13 MUST be even (since 13 ≡ -1 mod 7)!
          have he13_not_odd : ¬ Odd (e 13) := fun hodd => by
            have h7dvd : 7 ∣ 13 ^ e 13 + 1 :=
              Nat.dvd_of_mod_eq_zero (odd_pow_mod_eq hodd (by norm_num) (by norm_num))
            exact h7O (prime_mem_O_of_dvd_factor hup (Finset.mem_erase.mp h13O).2 (by decide) (by decide) h7dvd)
          have he13_ge2 : 2 ≤ e 13 := not_odd_ge_two he13_1 he13_not_odd
          have hb13' : (1 : ℚ) + ((13 ^ e 13 : ℕ) : ℚ)⁻¹ ≤ 170 / 169 := by
            exact (factor_le_of_exp_ge (p := 13) (by omega) he13_ge2).trans (by norm_num)
          let S3 : Finset ℕ := {3, 5, 13}
          have hS3O : S3 ⊆ O := by
            intro x hx; simp only [S3, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hbud3 := card_sdiff_le_of_v2_sum hup S3 hS3O
          rw [← hO_def, ← he_def] at hbud3
          rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 13} : Finset ℕ)),
            Finset.sum_pair (by decide : (5 : ℕ) ≠ 13), hv3] at hbud3
          have hRcard : (O \ S3).card ≤ 3 := by omega
          have hRle := prod_prime_avoid_le (O \ S3) ({3, 5, 7, 13} : Finset ℕ) e [11, 17, 19]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
              intro hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact hqS (by simp [S3])
              · exact hqS (by simp [S3])
              · exact h7O hqO
              · exact hqS (by simp [S3]))
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit3 := prod_split_O S3 hS3O
          rw [← hO_def, ← he_def] at hsplit3
          rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 13} : Finset ℕ)),
            Finset.prod_pair (by decide : (5 : ℕ) ≠ 13)] at hsplit3
          have h513 := mul_le_mul hb5 hb13' (hfnn 13) (by norm_num)
          have hS_le := mul_le_mul hb3 h513 (mul_nonneg (hfnn 5) (hfnn 13)) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S3, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (12 / 11) * (18 / 17) * (20 / 19) := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S3)) (by norm_num)
          rw [hsplit3, htarget] at htot; norm_num at htot
      · -- 3 ∈ O, e3 ≥ 2
        have he3_ge2 : 2 ≤ e 3 := by omega
        have hb3 : (1 : ℚ) + ((3 ^ e 3 : ℕ) : ℚ)⁻¹ ≤ 10 / 9 := by
          exact (factor_le_of_exp_ge (p := 3) (by omega) he3_ge2).trans (by norm_num)
        by_cases h7O : 7 ∈ O
        · have he7_1 : 1 ≤ e 7 := (mem_O_props h7O).2.2
          have hv7_1 : 1 ≤ padicValNat 2 (7 ^ e 7 + 1) := odd_v2_ge_one h7O
          let S4 : Finset ℕ := {3, 5, 7, 13}
          have hS4O : S4 ⊆ O := by
            intro x hx; simp only [S4, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hbud4 := card_sdiff_le_of_v2_sum hup S4 hS4O
          rw [← hO_def, ← he_def] at hbud4
          rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
            Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
            Finset.sum_pair (by decide : (7 : ℕ) ≠ 13)] at hbud4
          have hsplit4 := prod_split_O S4 hS4O
          rw [← hO_def, ← he_def] at hsplit4
          rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7, 13} : Finset ℕ)),
            Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7, 13} : Finset ℕ)),
            Finset.prod_pair (by decide : (7 : ℕ) ≠ 13)] at hsplit4
          by_cases he7_odd : Odd (e 7)
          · have hv7 : 3 ≤ padicValNat 2 (7 ^ e 7 + 1) := v2_seven_pow_add_one_odd he7_odd
            have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 8 / 7 := by
              exact (factor_le_of_exp_ge (p := 7) (by omega) he7_1).trans (by norm_num)
            have hRcard : (O \ S4).card ≤ 1 := by omega
            have hRle := prod_prime_avoid_le (O \ S4) ({3, 5, 7, 13} : Finset ℕ) e [11]
              (fun q hq => by
                obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
                exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
              (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
              (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
            have h713 := mul_le_mul hb7 hb13 (hfnn 13) (by norm_num)
            have h5713 := mul_le_mul hb5 h713 (mul_nonneg (hfnn 7) (hfnn 13)) (by norm_num)
            have hS_le := mul_le_mul hb3 h5713 (mul_nonneg (hfnn 5) (mul_nonneg (hfnn 7) (hfnn 13))) (by norm_num)
            have hR_le' : ∏ q ∈ O \ S4, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ 12 / 11 := by
              exact hRle.trans (by norm_num)
            have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S4)) (by norm_num)
            rw [hsplit4, htarget] at htot; norm_num at htot
          · have he7_ge2 : 2 ≤ e 7 := not_odd_ge_two he7_1 he7_odd
            have hb7 : (1 : ℚ) + ((7 ^ e 7 : ℕ) : ℚ)⁻¹ ≤ 50 / 49 := by
              exact (factor_le_of_exp_ge (p := 7) (by omega) he7_ge2).trans (by norm_num)
            have hRcard : (O \ S4).card ≤ 3 := by omega
            have hRle := prod_prime_avoid_le (O \ S4) ({3, 5, 7, 13} : Finset ℕ) e [11, 17, 19]
              (fun q hq => by
                obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
                exact ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, hqS⟩)
              (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
              (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
            have h713 := mul_le_mul hb7 hb13 (hfnn 13) (by norm_num)
            have h5713 := mul_le_mul hb5 h713 (mul_nonneg (hfnn 7) (hfnn 13)) (by norm_num)
            have hS_le := mul_le_mul hb3 h5713 (mul_nonneg (hfnn 5) (mul_nonneg (hfnn 7) (hfnn 13))) (by norm_num)
            have hR_le' : ∏ q ∈ O \ S4, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (12 / 11) * (18 / 17) * (20 / 19) := by
              exact hRle.trans (by norm_num)
            have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S4)) (by norm_num)
            rw [hsplit4, htarget] at htot; norm_num at htot
        · -- 7 ∉ O, e3 ≥ 2
          let S3 : Finset ℕ := {3, 5, 13}
          have hS3O : S3 ⊆ O := by
            intro x hx; simp only [S3, mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hbud3 := card_sdiff_le_of_v2_sum hup S3 hS3O
          rw [← hO_def, ← he_def] at hbud3
          rw [ha, Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 13} : Finset ℕ)),
            Finset.sum_pair (by decide : (5 : ℕ) ≠ 13)] at hbud3
          have hRcard : (O \ S3).card ≤ 4 := by omega
          have hRle := prod_prime_avoid_le (O \ S3) ({3, 5, 7, 13} : Finset ℕ) e [11, 17, 19, 23]
            (fun q hq => by
              obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
              refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
              intro hm; simp only [mem_insert, mem_singleton] at hm
              rcases hm with rfl | rfl | rfl | rfl
              · exact hqS (by simp [S3])
              · exact hqS (by simp [S3])
              · exact h7O hqO
              · exact hqS (by simp [S3]))
            (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
            (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
          have hsplit3 := prod_split_O S3 hS3O
          rw [← hO_def, ← he_def] at hsplit3
          rw [Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 13} : Finset ℕ)),
            Finset.prod_pair (by decide : (5 : ℕ) ≠ 13)] at hsplit3
          have h513 := mul_le_mul hb5 hb13 (hfnn 13) (by norm_num)
          have hS_le := mul_le_mul hb3 h513 (mul_nonneg (hfnn 5) (hfnn 13)) (by norm_num)
          have hR_le' : ∏ q ∈ O \ S3, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤ (12 / 11) * (18 / 17) * (20 / 19) * (24 / 23) := by
            exact hRle.trans (by norm_num)
          have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S3)) (by norm_num)
          rw [hsplit3, htarget] at htot; norm_num at htot
    · -- 3 ∉ O
      let S2 : Finset ℕ := {5, 13}
      have hS2O : S2 ⊆ O := by
        intro x hx; simp only [S2, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hbud2 := card_sdiff_le_of_v2_sum hup S2 hS2O
      rw [← hO_def, ← he_def] at hbud2
      rw [ha, Finset.sum_pair (by decide : (5 : ℕ) ≠ 13)] at hbud2
      have hRcard : (O \ S2).card ≤ 5 := by omega
      have hRle := prod_prime_avoid_le (O \ S2) ({3, 5, 13} : Finset ℕ) e [7, 11, 17, 19, 23]
        (fun q hq => by
          obtain ⟨hqO, hqS⟩ := Finset.mem_sdiff.mp hq
          refine ⟨(mem_O_props hqO).1, (mem_O_props hqO).2.1, ?_⟩
          intro hm; simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact h3O hqO
          · exact hqS (by simp [S2])
          · exact hqS (by simp [S2]))
        (fun q hq => (mem_O_props (Finset.mem_sdiff.mp hq).1).2.2)
        (by simpa using hRcard) (by decide) (by decide) (complete_Ico (by decide))
      have hsplit2 := prod_split_O S2 hS2O
      rw [← hO_def, ← he_def] at hsplit2
      rw [Finset.prod_pair (by decide : (5 : ℕ) ≠ 13)] at hsplit2
      have hS_le := mul_le_mul hb5 hb13 (hfnn 13) (by norm_num)
      have hR_le' : ∏ q ∈ O \ S2, (1 + ((q ^ e q : ℕ) : ℚ)⁻¹) ≤
          (8 / 7) * (12 / 11) * (18 / 17) * (20 / 19) * (24 / 23) := by
        exact hRle.trans (by norm_num)
      have htot := mul_le_mul hS_le hR_le' (hPnn (O \ S2)) (by norm_num)
      rw [hsplit2, htarget] at htot; norm_num at htot


end OMA.P_Erdos1052_erdos_1052_R8_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R4.H1 :=
  OMA.P_Erdos1052_erdos_1052_R8_H2_R4_H1.h1_89208
