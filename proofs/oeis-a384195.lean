import OMAStatements.S_oeis_a384195

/-!
# Proof of OEIS A384195

We prove that `τ(n + 1) = τ(n - 1)` holds for infinitely many `n ≥ 2` by an elementary
Heath-Brown-style linear-form construction combined with a dyadic Mertens bound, squarefree
counting, and a Turán–Kubilius variance bound.
-/

namespace OMA_A384195_Proof

open scoped BigOperators

section Helpers

lemma card_divisors_eq_two_pow_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  have hm0 : m ≠ 0 := hm.ne_zero
  rw [Nat.card_divisors hm0]
  calc
    ∏ p ∈ m.primeFactors, (m.factorization p + 1)
      = ∏ _p ∈ m.primeFactors, 2 := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
        have h1 : 1 ≤ m.factorization p := (hp_prime.pow_dvd_iff_le_factorization hm0).mp (by simpa using hdvd)
        have hnot2 : ¬ p ^ 2 ∣ m := fun h => by
          have hunit : IsUnit p := hm p (by simpa [sq] using h)
          exact hp_prime.not_isUnit hunit
        have hlt2 : m.factorization p < 2 := by
          by_contra hge
          push Not at hge
          exact hnot2 ((hp_prime.pow_dvd_iff_le_factorization hm0).mpr hge)
        omega
    _ = 2 ^ m.primeFactors.card := by simp

lemma factorization_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ e q).factorization p = if p ∈ S then e p else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have h_ne1 : a ^ e a ≠ 0 := (pow_pos ha_prime.pos _).ne'
    have h_ne2 : (∏ q ∈ S, q ^ e q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (pow_pos (hS' q hq).pos _).ne'
    rw [Finset.prod_insert ha, Nat.factorization_mul h_ne1 h_ne2, Finsupp.coe_add, Pi.add_apply,
      ha_prime.factorization_pow, Finsupp.single_apply, ih hS']
    by_cases hpa : p = a
    · subst hpa
      simp [ha]
    · simp [hpa, Ne.symm hpa]

lemma prod_prime_pow_ne_zero (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    (∏ q ∈ S, q ^ e q) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => (pow_pos (hS q hq).pos _).ne'

lemma card_divisors_prod_prime_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    (∏ q ∈ S, q ^ e q).divisors.card = ∏ q ∈ S, (e q + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ e a) (∏ q ∈ S, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ?_
      exact (ha_prime.coprime_iff_not_dvd).mpr fun hd => by
        have hqa : a = q := (Nat.prime_dvd_prime_iff_eq ha_prime (hS' q hq)).mp hd
        exact ha (hqa ▸ hq)
    rw [Finset.prod_insert ha, hcop.card_divisors_mul, ih hS', Finset.prod_insert ha]
    congr 1
    rw [Nat.divisors_prime_pow ha_prime, Finset.card_map, Finset.card_range]

lemma prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (N : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hdvd : ∀ p ∈ S, p ∣ N) : (∏ p ∈ S, p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime a (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (ha_prime.coprime_iff_not_dvd).mpr fun hd => by
        have hqa : a = q := (Nat.prime_dvd_prime_iff_eq ha_prime (hS' q hq)).mp hd
        exact ha (hqa ▸ hq)
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih hS' fun q hq => hdvd q (Finset.mem_insert_of_mem hq))

lemma prod_prime_pow_dvd_of_forall_dvd (S : Finset ℕ) (N : ℕ) (hS : ∀ p ∈ S, p.Prime)
    (e : ℕ → ℕ) (hdvd : ∀ p ∈ S, p ^ e p ∣ N) : (∏ p ∈ S, p ^ e p) ∣ N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ e a) (∏ q ∈ S, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ?_
      exact (ha_prime.coprime_iff_not_dvd).mpr fun hd => by
        have hqa : a = q := (Nat.prime_dvd_prime_iff_eq ha_prime (hS' q hq)).mp hd
        exact ha (hqa ▸ hq)
    rw [Finset.prod_insert ha]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih hS' fun q hq => hdvd q (Finset.mem_insert_of_mem hq))

lemma factorization_eq_of_modEq_prime_pow {p e k u n : ℕ} (hp : p.Prime) (he : e < k)
    (hn : n ≠ 0) (hmod : n ≡ u * p ^ e [MOD p ^ k]) (hu : ¬ p ∣ u) :
    n.factorization p = e := by
  have hdvd_ek : p ^ e ∣ p ^ k := Nat.pow_dvd_pow p he.le
  have hdvd_e : p ^ e ∣ n := (hmod.symm.dvd_iff hdvd_ek).mp (dvd_mul_left _ _)
  have hle : e ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp hdvd_e
  have hnot : ¬ p ^ (e + 1) ∣ n := by
    intro h
    have hdvd_e1k : p ^ (e + 1) ∣ p ^ k := Nat.pow_dvd_pow p he
    have hdvd_rhs : p ^ (e + 1) ∣ u * p ^ e := (hmod.dvd_iff hdvd_e1k).mp h
    rw [pow_succ'] at hdvd_rhs
    have hdvd_mul : p * p ^ e ∣ u * p ^ e := by simpa [mul_comm] using hdvd_rhs
    have hpu : p ∣ u := (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos e)).mp hdvd_mul
    exact hu hpu
  have hlt : n.factorization p < e + 1 := by
    by_contra hge
    push Not at hge
    exact hnot ((hp.pow_dvd_iff_le_factorization hn).mpr hge)
  omega

lemma two_pow_ge_sq {r : ℕ} (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.lt_trichotomy r 3 with hlt | heq | hgt
    · omega
    · subst heq; norm_num
    · have ihr := ih (by omega)
      have hsq : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
      calc
        (r + 1) ^ 2 ≤ 2 * r ^ 2 := hsq
        _ ≤ 2 * 2 ^ r := by gcongr
        _ = 2 ^ (r + 1) := by ring

end Helpers

section Mertens

lemma sum_inv_primes_dyadic (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 / k := by
  let B : Finset ℕ := (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hfac_pos : 0 < (2 ^ k : ℝ) * (k : ℝ) * Real.log 2 := by positivity
  have hterm : ∀ p ∈ B,
      ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * ((1 : ℝ) / p) ≤ Real.log p := by
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hp
    have hp_ge : (2 ^ k : ℝ) ≤ p := by exact_mod_cast hp.1.1
    have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le (by positivity) hp_ge
    have h1 : (2 ^ k : ℝ) / p ≤ 1 := (div_le_one hp_pos).mpr hp_ge
    have h2 : (k : ℝ) * Real.log 2 ≤ Real.log p := by
      have hlog_eq : (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
      rw [hlog_eq]
      exact Real.log_le_log (by positivity) (by exact_mod_cast hp.1.1)
    have hnonneg : 0 ≤ (k : ℝ) * Real.log 2 := by positivity
    calc
      ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * ((1 : ℝ) / p)
        = ((2 ^ k : ℝ) / p) * ((k : ℝ) * Real.log 2) := by ring
      _ ≤ 1 * ((k : ℝ) * Real.log 2) := mul_le_mul_of_nonneg_right h1 hnonneg
      _ = (k : ℝ) * Real.log 2 := one_mul _
      _ ≤ Real.log p := h2
  have hsum1 : ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * (∑ p ∈ B, (1 : ℝ) / p) ≤
      ∑ p ∈ B, Real.log p := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have hsub : B ⊆ Nat.primesLE (2 ^ (k + 1)) := by
    intro p hp
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2.le, hp.2⟩
  have hsum2 : ∑ p ∈ B, Real.log p ≤ ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    exact Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
  have htheta : ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log p =
      Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) :=
    (Chebyshev.theta_eq_sum_primesLE_log (2 ^ (k + 1))).symm
  have hcheb : Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) ≤
      Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hrhs : Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) =
      (4 / (k : ℝ)) * ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) := by
    push_cast
    rw [hlog4, pow_succ]
    field_simp [hk_pos.ne']
    ring
  have hcomb : ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * (∑ p ∈ B, (1 : ℝ) / p) ≤
      ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * (4 / (k : ℝ)) := by
    calc
      ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * (∑ p ∈ B, (1 : ℝ) / p)
        ≤ ∑ p ∈ B, Real.log p := hsum1
      _ ≤ ∑ p ∈ Nat.primesLE (2 ^ (k + 1)), Real.log p := hsum2
      _ = Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := htheta
      _ ≤ Real.log 4 * ((2 ^ (k + 1) : ℕ) : ℝ) := hcheb
      _ = (4 / (k : ℝ)) * ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) := hrhs
      _ = ((2 ^ k : ℝ) * (k : ℝ) * Real.log 2) * (4 / (k : ℝ)) := mul_comm _ _
  exact le_of_mul_le_mul_left hcomb hfac_pos

lemma sum_inv_Ico_two_pow (L : ℕ) :
    ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ L), (1 : ℝ) / (k : ℝ) ≤ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    have h2 : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L)
    rw [← Finset.sum_Ico_consecutive (fun k : ℕ => (1 : ℝ) / (k : ℝ)) h1 h2]
    have hblock : ∑ k ∈ Finset.Ico (2 ^ L : ℕ) (2 ^ (L + 1)), (1 : ℝ) / (k : ℝ) ≤ 1 := by
      have hterm : ∀ k ∈ Finset.Ico (2 ^ L : ℕ) (2 ^ (L + 1)),
          (1 : ℝ) / (k : ℝ) ≤ (1 : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
        intro k hk
        simp only [Finset.mem_Ico] at hk
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hk.1)
      calc
        ∑ k ∈ Finset.Ico (2 ^ L : ℕ) (2 ^ (L + 1)), (1 : ℝ) / (k : ℝ)
          ≤ ∑ _k ∈ Finset.Ico (2 ^ L : ℕ) (2 ^ (L + 1)), (1 : ℝ) / ((2 ^ L : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Ico (2 ^ L : ℕ) (2 ^ (L + 1))).card : ℝ) * ((1 : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Nat.card_Ico]
            have hsub : 2 ^ (L + 1) - 2 ^ L = 2 ^ L := by rw [pow_succ]; omega
            rw [hsub]
            have hpos : ((2 ^ L : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
    push_cast
    linarith

lemma sum_inv_primes_le (L Y : ℕ) (hY : Y < 2 ^ (2 ^ L)) :
    ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 * L := by
  let S : Finset ℕ := (Finset.Icc 1 Y).filter Nat.Prime
  let B : ℕ → Finset ℕ := fun k => (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime
  let U : Finset ℕ := (Finset.Ico (1 : ℕ) (2 ^ L)).biUnion B
  have hsub : S ⊆ U := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_prime : p.Prime := hp.2
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hp_lt : p < 2 ^ (2 ^ L) := lt_of_le_of_lt hp.1.2 hY
    let k := Nat.log 2 p
    have hk1 : 1 ≤ k := by
      have hlog := Nat.log_mono_right (b := 2) hp_ge2
      have hlog2 : Nat.log 2 2 = 1 := by decide
      exact hlog2 ▸ hlog
    have hk2 : 2 ^ k ≤ p := Nat.pow_log_le_self 2 hp_prime.ne_zero
    have hk3 : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
    have hk_lt : k < 2 ^ L := by
      by_contra hge
      push Not at hge
      have hpow : 2 ^ (2 ^ L) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hge
      omega
    simp only [U, B, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_filter]
    exact ⟨k, ⟨hk1, hk_lt⟩, ⟨hk2, hk3⟩, hp_prime⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ico (1 : ℕ) (2 ^ L) : Set ℕ) B := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [B, Finset.mem_filter, Finset.mem_Ico] at hpa hpb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  calc
    ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ U, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    _ = ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ L), ∑ p ∈ B k, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_biUnion hdisj
    _ ≤ ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ L), (4 : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact sum_inv_primes_dyadic k (Finset.mem_Ico.mp hk).1
    _ = 4 * ∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ L), (1 : ℝ) / (k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 4 * (L : ℝ) := by
        gcongr
        exact sum_inv_Ico_two_pow L

end Mertens

section LinearSieve

lemma card_multiples_linear_block (A B m a : ℕ) (hm : 0 < m) (hcop : Nat.Coprime A m) :
    ((Finset.Ico a (a + m)).filter (fun t => m ∣ A * t + B)).card = 1 := by
  have : NeZero m := ⟨hm.ne'⟩
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime A hcop
  let z : ZMod m := -((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (B : ZMod m)
  have hiff : ∀ t : ℕ, m ∣ A * t + B ↔ (t : ZMod m) = z := by
    intro t
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hu : (A : ZMod m) = (u : ZMod m) := (ZMod.coe_unitOfCoprime A hcop).symm
    rw [hu]
    constructor
    · intro h
      have h1 : (u : ZMod m) * (t : ZMod m) = -(B : ZMod m) := eq_neg_of_add_eq_zero_left h
      have h2 := congrArg (fun x => ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * x) h1
      simpa [z, ← mul_assoc] using h2
    · intro h
      rw [h]
      simp [z, ← mul_assoc]
  have hinj : Set.InjOn (fun t : ℕ => (t : ZMod m)) (Finset.Ico a (a + m) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.coe_Ico, Set.mem_Ico] at ht₁ ht₂
    have hmod : t₁ ≡ t₂ [MOD m] := (ZMod.natCast_eq_natCast_iff t₁ t₂ m).mp heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · have hdvd : m ∣ t₂ - t₁ := (Nat.modEq_iff_dvd' hlt.le).mp hmod
      have hpos : 0 < t₂ - t₁ := by omega
      have hle : m ≤ t₂ - t₁ := Nat.le_of_dvd hpos hdvd
      omega
    · rfl
    · have hdvd : m ∣ t₁ - t₂ := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
      have hpos : 0 < t₁ - t₂ := by omega
      have hle : m ≤ t₁ - t₂ := Nat.le_of_dvd hpos hdvd
      omega
  have himg : (Finset.Ico a (a + m)).image (fun t : ℕ => (t : ZMod m)) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, Nat.card_Ico, ZMod.card]
    omega
  have hex : ∃ t₀ ∈ Finset.Ico a (a + m), (t₀ : ZMod m) = z := by
    have hz : z ∈ (Finset.Ico a (a + m)).image (fun t : ℕ => (t : ZMod m)) := by
      rw [himg]; exact Finset.mem_univ z
    simpa [Finset.mem_image] using hz
  rcases hex with ⟨t₀, ht₀, htz⟩
  have hfilt : (Finset.Ico a (a + m)).filter (fun t => m ∣ A * t + B) = {t₀} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_singleton, hiff]
    constructor
    · rintro ⟨ht, htz'⟩
      exact hinj ht ht₀ (htz'.trans htz.symm)
    · rintro rfl
      exact ⟨ht₀, htz⟩
  rw [hfilt, Finset.card_singleton]

lemma card_multiples_linear_bounds (A B m X : ℕ) (hm : 0 < m) (hcop : Nat.Coprime A m) :
    X / m ≤ ((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card ∧
    ((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card ≤ X / m + 1 := by
  let P : ℕ → Prop := fun t => m ∣ A * t + B
  let q := X / m
  let Bblk : ℕ → Finset ℕ := fun k => Finset.Ico (1 + k * m) (1 + (k + 1) * m)
  let R : Finset ℕ := Finset.Ico (1 + q * m) (X + 1)
  have hqm : q * m ≤ X := Nat.div_mul_le_self X m
  have hXlt : X < (q + 1) * m := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hm
  have hIcc : Finset.Icc 1 X = (Finset.range q).biUnion Bblk ∪ R := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_Ico, Bblk, R]
    constructor
    · rintro ⟨ht1, htX⟩
      by_cases hlt : t < 1 + q * m
      · left
        let k := (t - 1) / m
        have hk_lt : k < q := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
        refine ⟨k, hk_lt, ?_, ?_⟩
        · have h1 := Nat.div_mul_le_self (t - 1) m
          change k * m ≤ t - 1 at h1
          omega
        · have h2 := Nat.lt_div_mul_add hm (a := t - 1)
          change t - 1 < k * m + m at h2
          rw [Nat.add_mul, Nat.one_mul]
          omega
      · right
        omega
    · rintro (⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩)
      · have hk1 : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
        omega
      · omega
  have hdisj_B : Set.PairwiseDisjoint (Finset.range q : Set ℕ) Bblk := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro t hta htb
    simp only [Bblk, Finset.mem_Ico] at hta htb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : (a + 1) * m ≤ b * m := Nat.mul_le_mul_right m hlt
      omega
    · have : (b + 1) * m ≤ a * m := Nat.mul_le_mul_right m hlt
      omega
  have hdisj_BR : Disjoint ((Finset.range q).biUnion Bblk) R := by
    rw [Finset.disjoint_left]
    intro t htB htR
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, Bblk, R] at htB htR
    rcases htB with ⟨k, hk, _, hk2⟩
    have : (k + 1) * m ≤ q * m := Nat.mul_le_mul_right m hk
    omega
  have hB_eq : (((Finset.range q).biUnion Bblk).filter P).card = q := by
    rw [Finset.filter_biUnion, Finset.card_biUnion]
    · calc
        ∑ k ∈ Finset.range q, ((Bblk k).filter P).card
          = ∑ _k ∈ Finset.range q, 1 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have hadd : 1 + (k + 1) * m = (1 + k * m) + m := by ring
            rw [show Bblk k = Finset.Ico (1 + k * m) ((1 + k * m) + m) by simp [Bblk, hadd]]
            exact card_multiples_linear_block A B m (1 + k * m) hm hcop
        _ = q := by simp
    · intro a ha b hb hab
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_B ha hb hab)
  have hR_le : (R.filter P).card ≤ 1 := by
    have hR_sub : R ⊆ Bblk q := by
      intro t ht
      simp only [R, Bblk, Finset.mem_Ico] at ht ⊢
      omega
    have h1 : ((Bblk q).filter P).card = 1 := by
      have hadd : 1 + (q + 1) * m = (1 + q * m) + m := by ring
      rw [show Bblk q = Finset.Ico (1 + q * m) ((1 + q * m) + m) by simp [Bblk, hadd]]
      exact card_multiples_linear_block A B m (1 + q * m) hm hcop
    calc
      (R.filter P).card ≤ ((Bblk q).filter P).card :=
        Finset.card_le_card (Finset.filter_subset_filter P hR_sub)
      _ = 1 := h1
  rw [hIcc, Finset.filter_union, Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_BR), hB_eq]
  dsimp only [P] at hR_le
  omega

lemma card_multiples_linear_real (A B m X : ℕ) (hm : 0 < m) (hcop : Nat.Coprime A m) :
    (X : ℝ) / m - 1 ≤ (((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card : ℝ) ∧
    (((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card : ℝ) ≤ (X : ℝ) / m + 1 := by
  have hnat := card_multiples_linear_bounds A B m X hm hcop
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hdiv_le : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / m := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self X m
  have hlt_div : (X : ℝ) / m < ((X / m + 1 : ℕ) : ℝ) := by
    rw [div_lt_iff₀ hm_pos]
    have hlt : X < (X / m + 1) * m := by
      rw [add_mul, one_mul]
      exact Nat.lt_div_mul_add hm
    exact_mod_cast hlt
  have hcard1 : ((X / m : ℕ) : ℝ) ≤ (((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card : ℝ) := by
    exact_mod_cast hnat.1
  have hcard2 : (((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card : ℝ) ≤ ((X / m + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat.2
  push_cast at hlt_div hcard2
  constructor <;> linarith

lemma sum_inv_sq_Icc_five (Z : ℕ) :
    ∑ k ∈ Finset.Icc 5 Z, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 4 := by
  have hterm : ∀ k ∈ Finset.Icc 5 Z,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) := by
    intro k hk
    have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
      have : 1 ≤ k - 1 := by omega
      exact_mod_cast this
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hk1' : (0 : ℝ) < (k : ℝ) - 1 := hcast ▸ hk1_pos
    rw [div_sub_div _ _ hk1'.ne' hk_pos.ne']
    have hnum : 1 * (k : ℝ) - ((k : ℝ) - 1) * 1 = 1 := by ring
    rw [hnum, one_div, one_div]
    rw [← one_div, ← one_div]
    gcongr
    nlinarith
  have htele_n : ∀ n : ℕ, ∑ k ∈ Finset.Icc 5 (5 + n),
      ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
      1 / 4 - 1 / ((5 + n : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => norm_num [Finset.Icc_self]
    | succ n ih =>
      have hIcc : Finset.Icc 5 (5 + (n + 1)) = insert (5 + (n + 1)) (Finset.Icc 5 (5 + n)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      have hsub : (5 + (n + 1) - 1 : ℕ) = 5 + n := by omega
      rw [hsub]
      push_cast
      ring
  have htele : ∑ k ∈ Finset.Icc 5 Z,
      ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) ≤ 1 / 4 := by
    rcases lt_or_ge Z 5 with hlt | hge
    · have : Finset.Icc 5 Z = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this]
      norm_num
    · have hZ : Z = 5 + (Z - 5) := by omega
      rw [hZ, htele_n (Z - 5)]
      have : (0 : ℝ) ≤ 1 / ((5 + (Z - 5) : ℕ) : ℝ) := by positivity
      linarith
  calc
    ∑ k ∈ Finset.Icc 5 Z, (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.Icc 5 Z, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ ≤ 1 / 4 := htele

lemma card_not_squarefree_linear_le (A B X M : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hcop : Nat.Coprime A B) (h6 : 6 ∣ A) (hAM : A ≤ M) (hBM : B ≤ M)
    (hM : 16 ≤ M) (hX : X = M ^ 6) :
    (((Finset.Icc 1 X).filter (fun t => ¬ Squarefree (A * t + B))).card : ℝ) ≤ (X : ℝ) / 3 := by
  let Z := Nat.sqrt (A * X + B)
  let Pset := (Finset.Icc 5 Z).filter (fun p => p.Prime ∧ ¬ p ∣ A)
  let Bad := (Finset.Icc 1 X).filter (fun t => ¬ Squarefree (A * t + B))
  have hsub : Bad ⊆ Pset.biUnion (fun p => (Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B)) := by
    intro t ht
    simp only [Bad, Finset.mem_filter, Finset.mem_Icc] at ht
    have hnsq : ¬ Squarefree (A * t + B) := ht.2
    have hm_pos : 0 < A * t + B := by nlinarith
    have hex_p : ∃ p, p.Prime ∧ p ^ 2 ∣ A * t + B := by
      by_contra hnone
      push Not at hnone
      have hsq : Squarefree (A * t + B) := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hdvd
        exact hnone p hp (by simpa [sq] using hdvd)
      exact hnsq hsq
    rcases hex_p with ⟨p, hp_prime, hp_dvd⟩
    have hp_not_A : ¬ p ∣ A := by
      intro hpA
      have hp_dvd1 : p ∣ A * t + B := dvd_trans (dvd_pow_self p (by norm_num)) hp_dvd
      have hpB : p ∣ B := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA t)).mp hp_dvd1
      exact hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpA hpB)
    have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := fun h => hp_not_A (h ▸ dvd_trans (by norm_num : 2 ∣ 6) h6)
      have hp3 : p ≠ 3 := fun h => hp_not_A (h ▸ dvd_trans (by norm_num : 3 ∣ 6) h6)
      have hp_ge2 : 2 ≤ p := hp_prime.two_le
      have hp4 : p ≠ 4 := fun h => by subst h; norm_num at hp_prime
      omega
    have hp_sq_le : p ^ 2 ≤ A * X + B := by
      have hle1 : p ^ 2 ≤ A * t + B := Nat.le_of_dvd hm_pos hp_dvd
      have hle2 : A * t + B ≤ A * X + B := by gcongr; exact ht.1.2
      exact le_trans hle1 hle2
    have hpZ : p ≤ Z := Nat.le_sqrt.mpr (by simpa [sq] using hp_sq_le)
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, Pset]
    exact ⟨p, ⟨⟨hp5, hpZ⟩, hp_prime, hp_not_A⟩, ht.1, hp_dvd⟩
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ p ∈ Pset, (((Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B)).card : ℝ) := by
    have h1 : Bad.card ≤
        (Pset.biUnion (fun p => (Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B))).card :=
      Finset.card_le_card hsub
    have h2 : (Pset.biUnion (fun p => (Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B))).card ≤
        ∑ p ∈ Pset, ((Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B)).card :=
      Finset.card_biUnion_le
    exact_mod_cast le_trans h1 h2
  have hterm : ∀ p ∈ Pset,
      (((Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B)).card : ℝ) ≤
        (X : ℝ) / ((p : ℝ) ^ 2) + 1 := by
    intro p hp
    simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp
    have hp_prime : p.Prime := hp.2.1
    have hp_not_A : ¬ p ∣ A := hp.2.2
    have hcop_p : Nat.Coprime A (p ^ 2) :=
      (hp_prime.coprime_iff_not_dvd.mpr hp_not_A).symm.pow_right 2
    have hm_pos : 0 < p ^ 2 := pow_pos hp_prime.pos 2
    have hbd := (card_multiples_linear_real A B (p ^ 2) X hm_pos hcop_p).2
    simpa [Nat.cast_pow] using hbd
  have hsum_inv : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 4 := by
    calc
      ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Icc 5 Z, (1 : ℝ) / (k : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ 1 / 4 := sum_inv_sq_Icc_five Z
  have hP_card : (Pset.card : ℝ) ≤ (Z : ℝ) := by
    have hsubZ : Pset ⊆ Finset.Icc 1 Z := by
      intro p hp
      simp only [Pset, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨by omega, hp.1.2⟩
    have hc : Pset.card ≤ (Finset.Icc 1 Z).card := Finset.card_le_card hsubZ
    rw [Nat.card_Icc] at hc
    exact_mod_cast le_trans hc (by omega)
  have hZ_le : Z ≤ M ^ 4 := by
    have hAX : A * X + B ≤ M * M ^ 6 + M := by rw [← hX]; gcongr
    have hM2 : M * M ^ 6 + M ≤ M ^ 8 := by
      have h6_1 : 1 ≤ M ^ 6 := Nat.one_le_pow _ _ (by omega)
      calc
        M * M ^ 6 + M ≤ M * M ^ 6 + M * M ^ 6 := by nlinarith
        _ = 2 * M * M ^ 6 := by ring
        _ ≤ M * M * M ^ 6 := by gcongr; omega
        _ = M ^ 8 := by ring
    have hsq : A * X + B ≤ M ^ 4 * M ^ 4 := by
      calc
        A * X + B ≤ M * M ^ 6 + M := hAX
        _ ≤ M ^ 8 := hM2
        _ = M ^ 4 * M ^ 4 := by ring
    have hsqrt : Nat.sqrt (A * X + B) ≤ Nat.sqrt (M ^ 4 * M ^ 4) := Nat.sqrt_le_sqrt hsq
    rwa [Nat.sqrt_eq] at hsqrt
  have h12Z : (12 : ℝ) * (Z : ℝ) ≤ (X : ℝ) := by
    have hnat : 12 * Z ≤ X := by
      have h4_1 : 1 ≤ M ^ 4 := Nat.one_le_pow _ _ (by omega)
      calc
        12 * Z ≤ 12 * M ^ 4 := by gcongr
        _ ≤ M * M ^ 4 := by gcongr; omega
        _ ≤ M ^ 2 * M ^ 4 := by nlinarith [show 1 ≤ M by omega]
        _ = M ^ 6 := by ring
        _ = X := hX.symm
    exact_mod_cast hnat
  calc
    (Bad.card : ℝ)
      ≤ ∑ p ∈ Pset, (((Finset.Icc 1 X).filter (fun t => p ^ 2 ∣ A * t + B)).card : ℝ) := hcard_le
    _ ≤ ∑ p ∈ Pset, ((X : ℝ) / ((p : ℝ) ^ 2) + 1) := Finset.sum_le_sum hterm
    _ = (X : ℝ) * (∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) ^ 2) + (Pset.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ (X : ℝ) * (1 / 4) + (Z : ℝ) := by gcongr
    _ ≤ (X : ℝ) / 4 + (X : ℝ) / 12 := by linarith
    _ = (X : ℝ) / 3 := by ring

lemma turan_kubilius_linear (A B X Y : ℕ) (_hcop : Nat.Coprime A B) (hY : 1 ≤ Y) :
    let P := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ A)
    let S := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 ≤
      (X : ℝ) * S + 4 * (Y : ℝ) ^ 2 := by
  intro P S
  let c : ℕ → ℕ := fun m => ((Finset.Icc 1 X).filter (fun t => m ∣ A * t + B)).card
  have hP_card : (P.card : ℝ) ≤ (Y : ℝ) := by
    have hc : P.card ≤ (Finset.Icc 1 Y).card := Finset.card_le_card (Finset.filter_subset _ _)
    rw [Nat.card_Icc] at hc
    exact_mod_cast le_trans hc (by omega)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hS_le_card : S ≤ (P.card : ℝ) := by
    calc
      S = ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := rfl
      _ ≤ ∑ _p ∈ P, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        exact div_le_one_of_le₀ (by exact_mod_cast hp1) (by positivity)
      _ = (P.card : ℝ) := by simp
  have hS_le_Y : S ≤ (Y : ℝ) := le_trans hS_le_card hP_card
  have hsum1 : ∑ t ∈ Finset.Icc 1 X, ((P.filter (fun p => p ∣ A * t + B)).card : ℝ) =
      ∑ p ∈ P, (c p : ℝ) := by
    simp_rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, Finset.card_filter, Nat.cast_sum]
  have hsum1_ge : (X : ℝ) * S - (Y : ℝ) ≤ ∑ p ∈ P, (c p : ℝ) := by
    have hterm : ∀ p ∈ P, (X : ℝ) / (p : ℝ) - 1 ≤ (c p : ℝ) := by
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      have hp_prime : p.Prime := hp.2.1
      have hcop_p : Nat.Coprime A p := (hp_prime.coprime_iff_not_dvd.mpr hp.2.2).symm
      exact (card_multiples_linear_real A B p X hp_prime.pos hcop_p).1
    calc
      (X : ℝ) * S - (Y : ℝ)
        ≤ (X : ℝ) * S - (P.card : ℝ) := by linarith
      _ = ∑ p ∈ P, ((X : ℝ) / (p : ℝ) - 1) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ ∑ p ∈ P, (c p : ℝ) := Finset.sum_le_sum hterm
  have hsum2 : ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) ^ 2) =
      ∑ p ∈ P, ∑ q ∈ P, (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B)).card : ℝ) := by
    have hsq : ∀ t : ℕ, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) ^ 2) =
        ∑ p ∈ P, ∑ q ∈ P, (if p ∣ A * t + B ∧ q ∣ A * t + B then (1 : ℝ) else 0) := by
      intro t
      rw [Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp_all
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hsum2_le : ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) ^ 2) ≤
      (X : ℝ) * S ^ 2 + (X : ℝ) * S + (Y : ℝ) ^ 2 + (Y : ℝ) := by
    rw [hsum2]
    have hdiag : ∀ p ∈ P, (c p : ℝ) ≤ (X : ℝ) / (p : ℝ) + 1 := by
      intro p hp
      simp only [P, Finset.mem_filter] at hp
      have hp_prime : p.Prime := hp.2.1
      have hcop_p : Nat.Coprime A p := (hp_prime.coprime_iff_not_dvd.mpr hp.2.2).symm
      exact (card_multiples_linear_real A B p X hp_prime.pos hcop_p).2
    have hoff : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B)).card : ℝ) ≤
          (X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1 := by
      intro p hp q hq hpq
      simp only [P, Finset.mem_filter] at hp hq
      have hp_prime : p.Prime := hp.2.1
      have hq_prime : q.Prime := hq.2.1
      have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
      have heq_filt : (Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B) =
          (Finset.Icc 1 X).filter (fun t => p * q ∣ A * t + B) := by
        ext t
        simp only [Finset.mem_filter]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hp_t, hq_t⟩
          exact hcop_pq.mul_dvd_of_dvd_of_dvd hp_t hq_t
        · intro hpq_t
          exact ⟨dvd_trans (dvd_mul_right p q) hpq_t, dvd_trans (dvd_mul_left q p) hpq_t⟩
      rw [heq_filt]
      have hcop_A : Nat.Coprime A (p * q) :=
        Nat.Coprime.mul_right (hp_prime.coprime_iff_not_dvd.mpr hp.2.2).symm
          (hq_prime.coprime_iff_not_dvd.mpr hq.2.2).symm
      have hbd := (card_multiples_linear_real A B (p * q) X
        (mul_pos hp_prime.pos hq_prime.pos) hcop_A).2
      simpa [Nat.cast_mul] using hbd
    have hinner : ∀ p ∈ P,
        ∑ q ∈ P, (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B)).card : ℝ) ≤
          (c p : ℝ) + ∑ q ∈ P, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
      intro p hp
      have hsplit := Finset.add_sum_erase P
        (fun q => (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B)).card : ℝ)) hp
      rw [← hsplit]
      have hdiag_eq : (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ p ∣ A * t + B)).card : ℝ) =
          (c p : ℝ) := by
        simp [c, and_self]
      rw [hdiag_eq]
      gcongr
      calc
        ∑ q ∈ P.erase p,
            (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B)).card : ℝ)
          ≤ ∑ q ∈ P.erase p, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) := by
            refine Finset.sum_le_sum fun q hq => ?_
            exact hoff p hp q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm
        _ ≤ ∑ q ∈ P, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
    calc
      ∑ p ∈ P, ∑ q ∈ P,
          (((Finset.Icc 1 X).filter (fun t => p ∣ A * t + B ∧ q ∣ A * t + B)).card : ℝ)
        ≤ ∑ p ∈ P, ((c p : ℝ) + ∑ q ∈ P, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1)) :=
          Finset.sum_le_sum hinner
      _ = ∑ p ∈ P, (c p : ℝ) + ∑ p ∈ P, ∑ q ∈ P, ((X : ℝ) / ((p : ℝ) * (q : ℝ)) + 1) :=
          Finset.sum_add_distrib
      _ ≤ ∑ p ∈ P, ((X : ℝ) / (p : ℝ) + 1) +
            ∑ p ∈ P, ((X : ℝ) / (p : ℝ) * S + (P.card : ℝ)) := by
          gcongr
          · exact hdiag _ ‹_›
          · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
            gcongr
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun q _ => le_of_eq (by ring)
      _ = ((X : ℝ) * S + (P.card : ℝ)) + ((X : ℝ) * S ^ 2 + (P.card : ℝ) ^ 2) := by
          congr 1
          · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p _ => by ring
          · rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← sq, ← Finset.sum_mul]
            congr 1
            rw [sq, ← mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ (X : ℝ) * S ^ 2 + (X : ℝ) * S + (Y : ℝ) ^ 2 + (Y : ℝ) := by
          nlinarith [hP_card]
  have hexpand : ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 =
      ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) ^ 2) -
        2 * S * ∑ t ∈ Finset.Icc 1 X, ((P.filter (fun p => p ∣ A * t + B)).card : ℝ) +
        (X : ℝ) * S ^ 2 := by
    have hsq : ∀ t ∈ Finset.Icc 1 X,
        (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 =
          ((P.filter (fun p => p ∣ A * t + B)).card : ℝ) ^ 2 -
            2 * S * ((P.filter (fun p => p ∣ A * t + B)).card : ℝ) + S ^ 2 := by
      intro t _
      ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hexpand, hsum1]
  have hY1 : (Y : ℝ) ≤ (Y : ℝ) ^ 2 := by nlinarith [show (1 : ℝ) ≤ Y by exact_mod_cast hY]
  nlinarith

lemma card_bad_omega_linear_le (A B X Y M : ℕ) (hcop : Nat.Coprime A B)
    (hM : 2 ≤ M) (hX : X = M ^ 6) (hY : Y = M ^ 2) :
    let P := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ A)
    let S := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
    (((Finset.Icc 1 X).filter (fun t =>
      2 * Real.sqrt (S + 1) < |((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S|)).card : ℝ) ≤
      (X : ℝ) / 4 := by
  intro P S
  have hY1 : 1 ≤ Y := by rw [hY]; exact Nat.one_le_pow _ _ (by omega)
  have htk := turan_kubilius_linear A B X Y hcop hY1
  dsimp only at htk
  have h4Y2 : 4 * (Y : ℝ) ^ 2 ≤ (X : ℝ) := by
    have hnat : 4 * Y ^ 2 ≤ X := by
      rw [hY, hX]
      have hM4 : 4 ≤ M ^ 2 := by nlinarith
      calc
        4 * (M ^ 2) ^ 2 ≤ M ^ 2 * (M ^ 2) ^ 2 := by gcongr
        _ = M ^ 6 := by ring
    exact_mod_cast hnat
  have hvar : ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 ≤
      (X : ℝ) * (S + 1) := by
    linarith
  let Bad := (Finset.Icc 1 X).filter (fun t =>
    2 * Real.sqrt (S + 1) < |((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S|)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hS1_pos : 0 < S + 1 := by linarith
  have hmarkov : (Bad.card : ℝ) * (4 * (S + 1)) ≤
      ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 := by
    calc
      (Bad.card : ℝ) * (4 * (S + 1))
        = ∑ _t ∈ Bad, (4 * (S + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Bad, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hgt : 2 * Real.sqrt (S + 1) <
              |((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S| :=
            (Finset.mem_filter.mp ht).2
          have hsq : (2 * Real.sqrt (S + 1)) ^ 2 <
              (|((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S|) ^ 2 := by
            nlinarith [Real.sqrt_nonneg (S + 1)]
          rw [sq_abs] at hsq
          have h4s : (2 * Real.sqrt (S + 1)) ^ 2 = 4 * (S + 1) := by
            rw [mul_pow, Real.sq_sqrt hS1_pos.le]; norm_num
          linarith
      _ ≤ ∑ t ∈ Finset.Icc 1 X, (((P.filter (fun p => p ∣ A * t + B)).card : ℝ) - S) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hle : (Bad.card : ℝ) * (4 * (S + 1)) ≤ (X : ℝ) * (S + 1) := le_trans hmarkov hvar
  have hpos4 : 0 < 4 * (S + 1) := by linarith
  have hdiv : (Bad.card : ℝ) ≤ (X : ℝ) * (S + 1) / (4 * (S + 1)) := (le_div_iff₀ hpos4).mpr hle
  have heq : (X : ℝ) * (S + 1) / (4 * (S + 1)) = (X : ℝ) / 4 := by
    field_simp [hS1_pos.ne']
  exact heq ▸ hdiv

lemma omega_le_omega_P_add_three (A B t Y : ℕ) (hB : 1 ≤ B) (hcop : Nat.Coprime A B)
    (hY : 2 ≤ Y) (hLt : A * t + B < Y ^ 4) :
    let P := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ A)
    (P.filter (fun p => p ∣ A * t + B)).card ≤ (A * t + B).primeFactors.card ∧
    (A * t + B).primeFactors.card ≤ (P.filter (fun p => p ∣ A * t + B)).card + 3 := by
  intro P
  let m := A * t + B
  have hm_pos : 0 < m := by omega
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hP_eq : P.filter (fun p => p ∣ m) = m.primeFactors.filter (fun p => p ≤ Y) := by
    ext p
    simp only [P, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, ne_eq, hm_ne,
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨⟨_, hpY⟩, hp_prime, _⟩, hp_dvd⟩
      exact ⟨⟨hp_prime, hp_dvd⟩, hpY⟩
    · rintro ⟨⟨hp_prime, hp_dvd⟩, hpY⟩
      have hp_not_A : ¬ p ∣ A := by
        intro hpA
        have hpB : p ∣ B := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpA t)).mp hp_dvd
        exact hp_prime.not_dvd_one (hcop ▸ Nat.dvd_gcd hpA hpB)
      exact ⟨⟨⟨hp_prime.one_le, hpY⟩, hp_prime, hp_not_A⟩, hp_dvd⟩
  let G := m.primeFactors.filter (fun p => Y < p)
  have hsplit : m.primeFactors.card =
      (m.primeFactors.filter (fun p => p ≤ Y)).card + G.card := by
    have h := Finset.card_filter_add_card_filter_not
      (s := m.primeFactors) (p := fun p => p ≤ Y)
    simpa [G, not_le] using h.symm
  have hG_dvd : (∏ p ∈ G, p) ∣ m := by
    refine prod_primes_dvd_of_forall_dvd G m ?_ ?_
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    · intro p hp
      exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hG_prod_le : ∏ p ∈ G, p ≤ m := Nat.le_of_dvd hm_pos hG_dvd
  have hY_pow_le : Y ^ G.card ≤ ∏ p ∈ G, p := by
    calc
      Y ^ G.card = ∏ _p ∈ G, Y := by simp
      _ ≤ ∏ p ∈ G, p := by
          refine Finset.prod_le_prod' fun p hp => ?_
          exact le_of_lt (Finset.mem_filter.mp hp).2
  have hG_lt4 : G.card < 4 := by
    by_contra hge
    push Not at hge
    have hY4 : Y ^ 4 ≤ Y ^ G.card := Nat.pow_le_pow_right (by omega) hge
    omega
  rw [hP_eq, hsplit]
  omega

end LinearSieve

section HeathBrown

lemma exists_strictly_increasing_primes (B n : ℕ) (hB : 1 ≤ B) :
    ∃ l : List ℕ, l.length = n ∧
      (∀ p ∈ l, p.Prime ∧ B < p ∧ p ≤ 2 ^ n * B) ∧
      l.Pairwise (· < ·) := by
  induction n with
  | zero =>
    exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
  | succ n ih =>
    rcases ih with ⟨l, hlen, hmem, hpair⟩
    let M : ℕ := if h : l = [] then B else l.getLast h
    have hM_ge : B ≤ M := by
      by_cases h : l = []
      · simp [M, h]
      · simp only [M, h, ↓reduceDIte]
        exact le_of_lt (hmem _ (List.getLast_mem h)).2.1
    have hM_le : M ≤ 2 ^ n * B := by
      by_cases h : l = []
      · simp only [M, h, ↓reduceDIte]
        exact Nat.le_mul_of_pos_left B (Nat.one_le_two_pow)
      · simp only [M, h, ↓reduceDIte]
        exact (hmem _ (List.getLast_mem h)).2.2
    have hM_ne : M ≠ 0 := by omega
    rcases Nat.exists_prime_lt_and_le_two_mul M hM_ne with ⟨q, hq_prime, hMq, hq2M⟩
    refine ⟨l ++ [q], by simp [hlen], ?_, ?_⟩
    · intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · rcases hmem p hp with ⟨hp1, hp2, hp3⟩
        refine ⟨hp1, hp2, le_trans hp3 ?_⟩
        rw [pow_succ']
        have hpos : 1 ≤ 2 ^ n * B := Nat.mul_pos Nat.one_le_two_pow hB
        nlinarith
      · refine ⟨hq_prime, lt_of_le_of_lt hM_ge hMq, le_trans hq2M ?_⟩
        rw [pow_succ', mul_assoc]
        exact Nat.mul_le_mul_left 2 hM_le
    · rw [List.pairwise_append]
      refine ⟨hpair, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have hl_ne : l ≠ [] := fun h => by simp [h] at ha
      have ha_le : a ≤ M := by
        simp only [M, hl_ne, ↓reduceDIte]
        have hdrop := List.dropLast_append_getLast hl_ne
        have ha' : a ∈ l.dropLast ++ [l.getLast hl_ne] := hdrop.symm ▸ ha
        simp only [List.mem_append, List.mem_singleton] at ha'
        rcases ha' with ha' | rfl
        · have hpair' : (l.dropLast ++ [l.getLast hl_ne]).Pairwise (· < ·) := hdrop.symm ▸ hpair
          rw [List.pairwise_append] at hpair'
          exact le_of_lt (hpair'.2.2 a ha' (l.getLast hl_ne) (by simp))
        · exact le_rfl
      exact lt_of_le_of_lt ha_le hMq

structure PairedData (K : ℕ) where
  smallOdd : Finset ℕ
  qs : Finset ℕ
  hcard : qs.card = smallOdd.card
  hsmall : ∀ p ∈ smallOdd, p.Prime ∧ 5 ≤ p ∧ p ≤ K
  hqs : ∀ q ∈ qs, q.Prime ∧ K < q ∧ q ≤ 2 ^ K * K
  hsmall_mem : ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ K → p ∈ smallOdd

noncomputable def buildPairedData (K : ℕ) (hK : 4 ≤ K) : PairedData K :=
  let smallOdd := (Finset.Icc 5 K).filter Nat.Prime
  let hqs_ex := exists_strictly_increasing_primes K smallOdd.card (by omega)
  let l := Classical.choose hqs_ex
  let hl := Classical.choose_spec hqs_ex
  have hnodup : l.Nodup := hl.2.2.imp ne_of_lt
  have hsmall_le : smallOdd.card ≤ K := by
    have hsub : smallOdd ⊆ Finset.Icc 1 K := by
      intro p hp
      simp only [smallOdd, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨by omega, hp.1.2⟩
    calc
      smallOdd.card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = K := by rw [Nat.card_Icc]; omega
  { smallOdd := smallOdd
    qs := l.toFinset
    hcard := by rw [List.toFinset_card_of_nodup hnodup, hl.1]
    hsmall := fun p hp => by
      simp only [smallOdd, Finset.mem_filter, Finset.mem_Icc] at hp
      exact ⟨hp.2, hp.1.1, hp.1.2⟩
    hqs := fun q hq => by
      have hql : q ∈ l := List.mem_toFinset.mp hq
      rcases hl.2.1 q hql with ⟨hq1, hq2, hq3⟩
      refine ⟨hq1, hq2, le_trans hq3 ?_⟩
      gcongr
      norm_num
    hsmall_mem := fun p hp hp5 hpK => by
      simp only [smallOdd, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp5, hpK⟩, hp⟩ }

def PairedData.pairedSet {K : ℕ} (pd : PairedData K) : Finset ℕ :=
  {2, 3} ∪ pd.smallOdd ∪ pd.qs

lemma PairedData.prime_of_mem {K : ℕ} (pd : PairedData K) {p : ℕ} (hp : p ∈ pd.pairedSet) :
    p.Prime := by
  simp only [PairedData.pairedSet, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hp
  rcases hp with ((rfl | rfl) | hp) | hp
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact (pd.hsmall p hp).1
  · exact (pd.hqs p hp).1

lemma PairedData.gt_K_of_not_mem {K : ℕ} (pd : PairedData K) {r : ℕ}
    (hr : r.Prime) (hr_not : r ∉ pd.pairedSet) : K < r := by
  by_contra hle
  push Not at hle
  apply hr_not
  simp only [PairedData.pairedSet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  have hr2 : 2 ≤ r := hr.two_le
  rcases lt_or_ge r 5 with hr5 | hr5
  · have hr_cases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · norm_num at hr
  · exact Or.inl (Or.inr (pd.hsmall_mem r hr hr5 hle))

lemma PairedData.disj_23_smallOdd {K : ℕ} (pd : PairedData K) :
    Disjoint ({2, 3} : Finset ℕ) pd.smallOdd := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hp5 := (pd.hsmall p hp2).2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
  omega

lemma PairedData.disj_23_qs {K : ℕ} (pd : PairedData K) (hK : 4 ≤ K) :
    Disjoint ({2, 3} : Finset ℕ) pd.qs := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hpK := (pd.hqs p hp2).2.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
  omega

lemma PairedData.disj_smallOdd_qs {K : ℕ} (pd : PairedData K) :
    Disjoint pd.smallOdd pd.qs := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (pd.hsmall p hp1).2.2
  have h2 := (pd.hqs p hp2).2.1
  omega

def PairedData.pairedExp (K p : ℕ) : ℕ :=
  if p = 2 then 2 * K + 1 else K

def PairedData.P0 {K : ℕ} (pd : PairedData K) : ℕ :=
  ∏ p ∈ pd.pairedSet, p ^ PairedData.pairedExp K p

lemma PairedData.P0_pos {K : ℕ} (pd : PairedData K) : 0 < pd.P0 :=
  Finset.prod_pos fun _ hp => pow_pos (pd.prime_of_mem hp).pos _

lemma PairedData.P0_le {K : ℕ} (pd : PairedData K) (hK : 4 ≤ K) :
    pd.P0 ≤ 2 ^ (4 * K ^ 3) := by
  have h2_not_3 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  have hdisj1 : Disjoint ({2, 3} ∪ pd.smallOdd) pd.qs :=
    Finset.disjoint_union_left.mpr ⟨pd.disj_23_qs hK, pd.disj_smallOdd_qs⟩
  have hP0_eq : pd.P0 =
      2 ^ (2 * K + 1) * 3 ^ K * (∏ p ∈ pd.smallOdd, p ^ K) * (∏ q ∈ pd.qs, q ^ K) := by
    rw [PairedData.P0, PairedData.pairedSet, Finset.prod_union hdisj1,
      Finset.prod_union pd.disj_23_smallOdd]
    have h23 : ∏ p ∈ ({2, 3} : Finset ℕ), p ^ PairedData.pairedExp K p =
        2 ^ (2 * K + 1) * 3 ^ K := by
      rw [Finset.prod_insert h2_not_3, Finset.prod_singleton]
      simp [PairedData.pairedExp]
    have hsm : ∏ p ∈ pd.smallOdd, p ^ PairedData.pairedExp K p = ∏ p ∈ pd.smallOdd, p ^ K := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp5 := (pd.hsmall p hp).2.1
      simp [PairedData.pairedExp, show p ≠ 2 by omega]
    have hq : ∏ q ∈ pd.qs, q ^ PairedData.pairedExp K q = ∏ q ∈ pd.qs, q ^ K := by
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqK := (pd.hqs q hq).2.1
      simp [PairedData.pairedExp, show q ≠ 2 by omega]
    rw [h23, hsm, hq]
  have h3_le : 3 ^ K ≤ 2 ^ (2 * K) := by
    calc
      3 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
      _ = (2 ^ 2) ^ K := by norm_num
      _ = 2 ^ (2 * K) := by rw [← pow_mul]
  have hsmall_card : pd.smallOdd.card ≤ K := by
    have hsub : pd.smallOdd ⊆ Finset.Icc 1 K := fun p hp =>
      Finset.mem_Icc.mpr ⟨by have := (pd.hsmall p hp).2.1; omega, (pd.hsmall p hp).2.2⟩
    calc
      pd.smallOdd.card ≤ (Finset.Icc 1 K).card := Finset.card_le_card hsub
      _ = K := by rw [Nat.card_Icc]; omega
  have hK_le_pow : K ≤ 2 ^ K := by
    have := Nat.lt_pow_self (a := 2) (n := K) (by norm_num)
    exact le_of_lt this
  have hsm_le : ∏ p ∈ pd.smallOdd, p ^ K ≤ 2 ^ (K ^ 3) := by
    calc
      ∏ p ∈ pd.smallOdd, p ^ K ≤ ∏ _p ∈ pd.smallOdd, (2 ^ K) ^ K := by
        refine Finset.prod_le_prod' fun p hp => ?_
        exact Nat.pow_le_pow_left (le_trans (pd.hsmall p hp).2.2 hK_le_pow) K
      _ = ((2 ^ K) ^ K) ^ pd.smallOdd.card := by simp
      _ = 2 ^ (K * K * pd.smallOdd.card) := by rw [← pow_mul, ← pow_mul, mul_assoc]
      _ ≤ 2 ^ (K * K * K) := by gcongr; norm_num
      _ = 2 ^ (K ^ 3) := by ring_nf
  have hqs_le : ∏ q ∈ pd.qs, q ^ K ≤ 2 ^ (2 * K ^ 3) := by
    calc
      ∏ q ∈ pd.qs, q ^ K ≤ ∏ _q ∈ pd.qs, (2 ^ (2 * K)) ^ K := by
        refine Finset.prod_le_prod' fun q hq => ?_
        have hq1 : q ≤ 2 ^ K * K := (pd.hqs q hq).2.2
        have hq2 : 2 ^ K * K ≤ 2 ^ (2 * K) := by
          calc
            2 ^ K * K ≤ 2 ^ K * 2 ^ K := by gcongr
            _ = 2 ^ (K + K) := (pow_add 2 K K).symm
            _ = 2 ^ (2 * K) := by ring_nf
        exact Nat.pow_le_pow_left (le_trans hq1 hq2) K
      _ = ((2 ^ (2 * K)) ^ K) ^ pd.qs.card := by simp
      _ = 2 ^ (2 * K * K * pd.qs.card) := by rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ 2 ^ (2 * K * K * K) := by
        gcongr
        · norm_num
        · rw [pd.hcard]; exact hsmall_card
      _ = 2 ^ (2 * K ^ 3) := by ring_nf
  have hexp : 2 * K + 1 + 2 * K + K ^ 3 + 2 * K ^ 3 ≤ 4 * K ^ 3 := by
    have hK2 : 16 ≤ K ^ 2 := by nlinarith
    have hK3 : 16 * K ≤ K ^ 3 := by rw [pow_succ']; nlinarith
    omega
  calc
    pd.P0 = 2 ^ (2 * K + 1) * 3 ^ K * (∏ p ∈ pd.smallOdd, p ^ K) * (∏ q ∈ pd.qs, q ^ K) := hP0_eq
    _ ≤ 2 ^ (2 * K + 1) * 2 ^ (2 * K) * 2 ^ (K ^ 3) * 2 ^ (2 * K ^ 3) := by gcongr
    _ = 2 ^ (2 * K + 1 + 2 * K + K ^ 3 + 2 * K ^ 3) := by simp only [← pow_add]
    _ ≤ 2 ^ (4 * K ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp

def PairedData.targetRes {K : ℕ} (pd : PairedData K) (i p : ℕ) : ℕ :=
  if p = 2 then (if i = K - 1 then 0 else 2 ^ (2 * (i + 1)))
  else if p = 3 ∨ p ∈ pd.qs then (if i = 0 then 0 else p ^ (K - 1 - i))
  else (if i = K - 1 then 0 else p ^ i)

lemma exists_D_prefix {K : ℕ} (pd : PairedData K) (hK : 4 ≤ K) :
    ∀ m ≤ K, ∃ D : Fin m → ℕ,
      (∀ i : Fin m, 1 ≤ D i) ∧
      (∀ i j : Fin m, i < j → D i < D j) ∧
      (∀ (i : Fin m) (p : ℕ), p ∈ pd.pairedSet →
        D i ≡ pd.targetRes i.val p [MOD p ^ PairedData.pairedExp K p]) ∧
      (∀ i j : Fin m, i < j → ∀ r : ℕ, r.Prime → r ∉ pd.pairedSet →
        r ∣ D j - D i → ∀ k : Fin m, j < k → ∀ x : Fin m, x < k → ¬ r ∣ D k - D x) ∧
      (∀ i : Fin m, D i ≤ 2 ^ ((2 * K ^ 2) ^ (i.val + 1) * (4 * K ^ 3))) := by
  intro m hm
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    rcases ih (Nat.le_of_succ_le hm) with ⟨D, hD_pos, hD_mono, hD_mod, hD_uniq, hD_le⟩
    let pairFinset : Finset (Fin m × Fin m) :=
      Finset.univ.filter (fun ab => ab.1 < ab.2)
    let prodDiffs : ℕ := ∏ ab ∈ pairFinset, (D ab.2 - D ab.1)
    have hprodDiffs_pos : 0 < prodDiffs := by
      refine Finset.prod_pos fun ab hab => ?_
      have hlt : D ab.1 < D ab.2 := hD_mono ab.1 ab.2 (Finset.mem_filter.mp hab).2
      omega
    let Rm : Finset ℕ := prodDiffs.primeFactors.filter (fun r => r ∉ pd.pairedSet)
    let S_crt : Finset ℕ := pd.pairedSet ∪ Rm
    have hS_prime : ∀ p ∈ S_crt, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact pd.prime_of_mem hp
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hRm_gt_m : ∀ r ∈ Rm, m < r := by
      intro r hr
      simp only [Rm, Finset.mem_filter] at hr
      have hr_prime := Nat.prime_of_mem_primeFactors hr.1
      have hr_gt_K := pd.gt_K_of_not_mem hr_prime hr.2
      omega
    let avoid : ℕ → ℕ := fun r =>
      if h : r ∈ Rm then
        let used := (Finset.univ : Finset (Fin m)).image (fun a => D a % r)
        Classical.choose (show ∃ c ∈ Finset.range r, c ∉ used by
          by_contra hnone
          push Not at hnone
          have hsub : Finset.range r ⊆ used := fun c hc => hnone c hc
          have hle := Finset.card_le_card hsub
          rw [Finset.card_range] at hle
          have hlt : used.card < r := calc
            used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
            _ = m := Finset.card_fin m
            _ < r := hRm_gt_m r h
          omega)
      else 0
    have havoid_spec : ∀ r ∈ Rm, avoid r < r ∧ ∀ a : Fin m, avoid r ≠ D a % r := by
      intro r hr
      simp only [avoid, hr, ↓reduceDIte]
      have hspec := Classical.choose_spec (show ∃ c ∈ Finset.range r,
        c ∉ (Finset.univ : Finset (Fin m)).image (fun a => D a % r) by
        by_contra hnone
        push Not at hnone
        have hsub : Finset.range r ⊆ (Finset.univ : Finset (Fin m)).image (fun a => D a % r) :=
          fun c hc => hnone c hc
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range] at hle
        have hlt : ((Finset.univ : Finset (Fin m)).image (fun a => D a % r)).card < r := calc
          ((Finset.univ : Finset (Fin m)).image (fun a => D a % r)).card ≤
              (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := Finset.card_fin m
          _ < r := hRm_gt_m r hr
        omega)
      refine ⟨Finset.mem_range.mp hspec.1, fun a heq => hspec.2 ?_⟩
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, heq.symm⟩
    let modFn : ℕ → ℕ := fun p =>
      if p ∈ pd.pairedSet then p ^ PairedData.pairedExp K p else p
    let resFn : ℕ → ℕ := fun p =>
      if p ∈ pd.pairedSet then pd.targetRes m p else avoid p
    have hmod_ne : ∀ p ∈ S_crt, modFn p ≠ 0 := by
      intro p hp
      have hp_prime := hS_prime p hp
      by_cases hp_in : p ∈ pd.pairedSet
      · simp [modFn, hp_in, hp_prime.ne_zero]
      · simp [modFn, hp_in, hp_prime.ne_zero]
    have hmod_pair : Set.Pairwise (S_crt : Set ℕ) (Function.onFun Nat.Coprime modFn) := by
      intro p hp q hq hpq
      dsimp only [Function.onFun]
      have hp_prime := hS_prime p (Finset.mem_coe.mp hp)
      have hq_prime := hS_prime q (Finset.mem_coe.mp hq)
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
      dsimp only [modFn]
      split_ifs
      · exact Nat.Coprime.pow _ _ hcop
      · exact Nat.Coprime.pow_left _ hcop
      · exact Nat.Coprime.pow_right _ hcop
      · exact hcop
    let crtRes := Nat.chineseRemainderOfFinset resFn modFn S_crt hmod_ne hmod_pair
    let y0 : ℕ := crtRes.1
    let M_m : ℕ := ∏ p ∈ S_crt, modFn p
    have hM_m_pos : 0 < M_m := Finset.prod_pos fun p hp => Nat.pos_of_ne_zero (hmod_ne p hp)
    have hy0_lt : y0 < M_m := Nat.chineseRemainderOfFinset_lt_prod (a := resFn) (s := modFn) hmod_ne hmod_pair
    have hM_m_eq : M_m = pd.P0 * ∏ r ∈ Rm, r := by
      have hdisj : Disjoint pd.pairedSet Rm := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact (Finset.mem_filter.mp hr2).2 hr1
      rw [show M_m = ∏ p ∈ pd.pairedSet ∪ Rm, modFn p from rfl, Finset.prod_union hdisj]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        simp [modFn, hp]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hnot : r ∉ pd.pairedSet := (Finset.mem_filter.mp hr).2
        simp [modFn, hnot]
    let D_new : ℕ := match m with
      | 0 => y0 + M_m
      | m' + 1 => y0 + (D ⟨m', Nat.lt_succ_self m'⟩ / M_m + 1) * M_m
    have hD_new_pos : 1 ≤ D_new := by
      cases m with
      | zero => dsimp only [D_new]; omega
      | succ m' =>
        dsimp only [D_new]
        exact le_trans hM_m_pos (le_trans (Nat.le_mul_of_pos_left M_m (Nat.succ_pos _))
          (Nat.le_add_left _ _))
    have hD_new_crt : ∀ q ∈ S_crt, D_new ≡ resFn q [MOD modFn q] := by
      intro q hq
      have hcrt := crtRes.2 q hq
      have hdvd_M : modFn q ∣ M_m := Finset.dvd_prod_of_mem modFn hq
      have hmod_y0 : D_new ≡ y0 [MOD modFn q] := by
        cases m with
        | zero =>
          dsimp only [D_new]
          have h0 : M_m ≡ 0 [MOD modFn q] := Nat.modEq_zero_iff_dvd.mpr hdvd_M
          simpa using Nat.ModEq.add_left y0 h0
        | succ m' =>
          dsimp only [D_new]
          have hdvd' : modFn q ∣ (D ⟨m', Nat.lt_succ_self m'⟩ / M_m + 1) * M_m :=
            dvd_mul_of_dvd_right hdvd_M _
          have h0 : (D ⟨m', Nat.lt_succ_self m'⟩ / M_m + 1) * M_m ≡ 0 [MOD modFn q] :=
            Nat.modEq_zero_iff_dvd.mpr hdvd'
          simpa using Nat.ModEq.add_left y0 h0
      exact hmod_y0.trans hcrt
    let D' : Fin (m + 1) → ℕ := fun i =>
      if hi : i.val < m then D ⟨i.val, hi⟩ else D_new
    refine ⟨D', ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i.val < m
      · simp only [D', dif_pos hi]
        exact hD_pos _
      · simp only [D', dif_neg hi]
        exact hD_new_pos
    · intro i j hij
      by_cases hj : j.val < m
      · have hi : i.val < m := lt_trans hij hj
        simp only [D', dif_pos hi, dif_pos hj]
        exact hD_mono ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
      · have hj_eq : j.val = m := by omega
        have hi : i.val < m := by omega
        simp only [D', dif_pos hi, dif_neg hj]
        cases m with
        | zero => omega
        | succ m' =>
          have hi_le : i.val ≤ m' := by omega
          have hD_ile : D ⟨i.val, hi⟩ ≤ D ⟨m', Nat.lt_succ_self m'⟩ := by
            rcases eq_or_lt_of_le hi_le with heq | hlt
            · have : (⟨i.val, hi⟩ : Fin (m' + 1)) = ⟨m', Nat.lt_succ_self m'⟩ := Fin.ext heq
              rw [this]
            · exact le_of_lt (hD_mono ⟨i.val, hi⟩ ⟨m', Nat.lt_succ_self m'⟩ hlt)
          have hlt_new : D ⟨m', Nat.lt_succ_self m'⟩ <
              y0 + (D ⟨m', Nat.lt_succ_self m'⟩ / M_m + 1) * M_m := by
            have h1 := Nat.lt_div_mul_add hM_m_pos (a := D ⟨m', Nat.lt_succ_self m'⟩)
            rw [Nat.add_mul, Nat.one_mul]
            omega
          exact lt_of_le_of_lt hD_ile hlt_new
    · intro i p hp
      by_cases hi : i.val < m
      · simp only [D', dif_pos hi]
        exact hD_mod ⟨i.val, hi⟩ p hp
      · have hi_eq : i.val = m := by omega
        simp only [D', dif_neg hi, hi_eq]
        have hcrt := hD_new_crt p (Finset.mem_union_left Rm hp)
        simpa [modFn, resFn, hp] using hcrt
    · intro i j hij r hr_prime hr_not hdvd k hjk x hxk
      by_cases hk : k.val < m
      · have hj : j.val < m := lt_trans hjk hk
        have hi : i.val < m := lt_trans hij hj
        have hx : x.val < m := lt_trans hxk hk
        simp only [D', dif_pos hk, dif_pos hx]
        exact hD_uniq ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij r hr_prime hr_not
          (by simpa [D', dif_pos hi, dif_pos hj] using hdvd) ⟨k.val, hk⟩ hjk ⟨x.val, hx⟩ hxk
      · have hk_eq : k.val = m := by omega
        have hj : j.val < m := by omega
        have hi : i.val < m := lt_trans hij hj
        have hx : x.val < m := by omega
        simp only [D', dif_neg hk, dif_pos hx]
        have hdvd_ij : r ∣ D ⟨j.val, hj⟩ - D ⟨i.val, hi⟩ := by
          simpa [D', dif_pos hi, dif_pos hj] using hdvd
        have hmem_pair : (⟨i.val, hi⟩, ⟨j.val, hj⟩) ∈ pairFinset := by
          simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hij
        have hdvd_prod : r ∣ prodDiffs :=
          dvd_trans hdvd_ij (Finset.dvd_prod_of_mem _ hmem_pair)
        have hr_Rm : r ∈ Rm := by
          simp only [Rm, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
            hprodDiffs_pos.ne', not_false_eq_true, and_true]
          exact ⟨⟨hr_prime, hdvd_prod⟩, hr_not⟩
        have hmod_new : D_new ≡ avoid r [MOD r] := by
          have hcrt := hD_new_crt r (Finset.mem_union_right pd.pairedSet hr_Rm)
          simpa [modFn, resFn, hr_not] using hcrt
        intro hr_sub
        have hD_lt_new : D ⟨x.val, hx⟩ ≤ D_new := by
          cases m with
          | zero => omega
          | succ m' =>
            have hx_le : x.val ≤ m' := by omega
            have hD_xle : D ⟨x.val, hx⟩ ≤ D ⟨m', Nat.lt_succ_self m'⟩ := by
              rcases eq_or_lt_of_le hx_le with heq | hlt
              · rw [show (⟨x.val, hx⟩ : Fin (m' + 1)) = ⟨m', Nat.lt_succ_self m'⟩ from Fin.ext heq]
              · exact le_of_lt (hD_mono ⟨x.val, hx⟩ ⟨m', Nat.lt_succ_self m'⟩ hlt)
            have hlt_new : D ⟨m', Nat.lt_succ_self m'⟩ <
                y0 + (D ⟨m', Nat.lt_succ_self m'⟩ / M_m + 1) * M_m := by
              have h1 := Nat.lt_div_mul_add hM_m_pos (a := D ⟨m', Nat.lt_succ_self m'⟩)
              rw [Nat.add_mul, Nat.one_mul]
              omega
            exact le_of_lt (lt_of_le_of_lt hD_xle hlt_new)
        have hmod_eq : D_new ≡ D ⟨x.val, hx⟩ [MOD r] :=
          (Nat.modEq_iff_dvd' hD_lt_new).mpr hr_sub |>.symm
        have hmod_av : avoid r ≡ D ⟨x.val, hx⟩ [MOD r] := hmod_new.symm.trans hmod_eq
        have hav := havoid_spec r hr_Rm
        have hmod_lt : avoid r % r = avoid r := Nat.mod_eq_of_lt hav.1
        exact hav.2 ⟨x.val, hx⟩ (hmod_lt ▸ hmod_av)
    · intro i
      by_cases hi : i.val < m
      · simp only [D', dif_pos hi]
        exact hD_le ⟨i.val, hi⟩
      · have hi_eq : i.val = m := by omega
        simp only [D', dif_neg hi, hi_eq]
        cases m with
        | zero =>
          have hpair0 : pairFinset = ∅ := by ext ab; exact Fin.elim0 ab.1
          have hprod0 : prodDiffs = 1 := by simp [prodDiffs, hpair0]
          have hRm0 : Rm = ∅ := by simp [Rm, hprod0]
          have hM0 : M_m = pd.P0 := by rw [hM_m_eq, hRm0]; simp
          have hD0_le : D_new ≤ 2 * pd.P0 := by dsimp only [D_new]; omega
          have hP0_le := pd.P0_le hK
          have h2_le : 2 * pd.P0 ≤ 2 ^ (4 * K ^ 3 + 1) := by
            calc
              2 * pd.P0 ≤ 2 * 2 ^ (4 * K ^ 3) := by gcongr
              _ = 2 ^ (4 * K ^ 3 + 1) := (pow_succ' 2 (4 * K ^ 3)).symm
          have hexp : 4 * K ^ 3 + 1 ≤ (2 * K ^ 2) ^ (0 + 1) * (4 * K ^ 3) := by
            rw [zero_add, pow_one]
            have hK2 : 16 ≤ K ^ 2 := by nlinarith
            have hK3 : 64 ≤ K ^ 3 := by rw [pow_succ']; nlinarith
            nlinarith
          exact le_trans hD0_le (le_trans h2_le (Nat.pow_le_pow_right (by norm_num) hexp))
        | succ m' =>
          have hprodRm : (∏ r ∈ Rm, r) ∣ prodDiffs := by
            refine prod_primes_dvd_of_forall_dvd Rm prodDiffs ?_ ?_
            · intro r hr
              exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
            · intro r hr
              exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hr).1
          have hRm_le_prod : ∏ r ∈ Rm, r ≤ prodDiffs := Nat.le_of_dvd hprodDiffs_pos hprodRm
          have hDm' : D ⟨m', Nat.lt_succ_self m'⟩ ≤ 2 ^ ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3)) :=
            hD_le ⟨m', Nat.lt_succ_self m'⟩
          have hpair_card : pairFinset.card ≤ K ^ 2 := by
            calc
              pairFinset.card ≤ (Finset.univ : Finset (Fin (m' + 1) × Fin (m' + 1))).card :=
                Finset.card_filter_le _ _
              _ = (m' + 1) * (m' + 1) := by simp [Fintype.card_prod]
              _ ≤ K * K := by gcongr <;> omega
              _ = K ^ 2 := by ring
          have hprod_le : prodDiffs ≤ (D ⟨m', Nat.lt_succ_self m'⟩) ^ (K ^ 2) := by
            calc
              prodDiffs ≤ ∏ _ab ∈ pairFinset, D ⟨m', Nat.lt_succ_self m'⟩ := by
                refine Finset.prod_le_prod' fun ab _ => ?_
                have hb_le : D ab.2 ≤ D ⟨m', Nat.lt_succ_self m'⟩ := by
                  rcases eq_or_lt_of_le (show ab.2.val ≤ m' by omega) with heq | hlt
                  · rw [show ab.2 = ⟨m', Nat.lt_succ_self m'⟩ from Fin.ext heq]
                  · exact le_of_lt (hD_mono ab.2 ⟨m', Nat.lt_succ_self m'⟩ hlt)
                omega
              _ = (D ⟨m', Nat.lt_succ_self m'⟩) ^ pairFinset.card := by simp
              _ ≤ (D ⟨m', Nat.lt_succ_self m'⟩) ^ (K ^ 2) :=
                Nat.pow_le_pow_right (hD_pos _) hpair_card
          have hpow_prod : (D ⟨m', Nat.lt_succ_self m'⟩) ^ (K ^ 2) ≤
              2 ^ (K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
            calc
              (D ⟨m', Nat.lt_succ_self m'⟩) ^ (K ^ 2)
                ≤ (2 ^ ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) ^ (K ^ 2) :=
                  Nat.pow_le_pow_left hDm' _
              _ = 2 ^ ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3) * K ^ 2) := (pow_mul _ _ _).symm
              _ = 2 ^ (K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by ring_nf
          have hM_le : M_m ≤ 2 ^ (4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
            rw [hM_m_eq]
            calc
              pd.P0 * ∏ r ∈ Rm, r
                ≤ 2 ^ (4 * K ^ 3) * 2 ^ (K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) :=
                  Nat.mul_le_mul (pd.P0_le hK) (le_trans hRm_le_prod hprod_le |>.trans hpow_prod)
              _ = 2 ^ (4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) :=
                  (pow_add _ _ _).symm
          have hDnew_le : D_new ≤ D ⟨m', Nat.lt_succ_self m'⟩ + 2 * M_m := by
            dsimp only [D_new]
            have h1 : D ⟨m', Nat.lt_succ_self m'⟩ / M_m * M_m ≤ D ⟨m', Nat.lt_succ_self m'⟩ :=
              Nat.div_mul_le_self _ _
            rw [Nat.add_mul, Nat.one_mul]
            omega
          have hDm'_le_M : D ⟨m', Nat.lt_succ_self m'⟩ ≤
              2 ^ (4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
            refine le_trans hDm' (Nat.pow_le_pow_right (by norm_num) ?_)
            have hK2 : 1 ≤ K ^ 2 := by nlinarith
            calc
              (2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3)
                = 0 + 1 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3)) := by ring
              _ ≤ 4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3)) := by
                  gcongr
                  exact Nat.zero_le _
          have h3M : D ⟨m', Nat.lt_succ_self m'⟩ + 2 * M_m ≤
              2 ^ (2 + 4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
            calc
              D ⟨m', Nat.lt_succ_self m'⟩ + 2 * M_m
                ≤ 3 * 2 ^ (4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
                  linarith
              _ ≤ 4 * 2 ^ (4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
                  gcongr; norm_num
              _ = 2 ^ 2 * 2 ^ (4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
                  norm_num
              _ = 2 ^ (2 + 4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by
                  rw [← pow_add]; ring_nf
          have hexp : 2 + 4 * K ^ 3 + K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3)) ≤
              (2 * K ^ 2) ^ (m' + 1 + 1) * (4 * K ^ 3) := by
            rw [show (2 * K ^ 2) ^ (m' + 1 + 1) = 2 * K ^ 2 * (2 * K ^ 2) ^ (m' + 1) from
              pow_succ' _ _]
            have hrhs : (2 * K ^ 2 * (2 * K ^ 2) ^ (m' + 1)) * (4 * K ^ 3) =
                2 * (K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3))) := by ring
            rw [hrhs]
            have hpow_ge1 : 1 ≤ (2 * K ^ 2) ^ (m' + 1) := Nat.one_le_pow _ _ (by positivity)
            have hK2 : 16 ≤ K ^ 2 := by nlinarith
            have hK3 : 64 ≤ K ^ 3 := by
              rw [show K ^ 3 = K * K ^ 2 by ring]
              nlinarith
            have hleft : 2 + 4 * K ^ 3 ≤ K ^ 2 * (4 * K ^ 3) := by nlinarith
            have hright : K ^ 2 * (4 * K ^ 3) ≤ K ^ 2 * ((2 * K ^ 2) ^ (m' + 1) * (4 * K ^ 3)) :=
              Nat.mul_le_mul_left (K ^ 2) (Nat.le_mul_of_pos_left (4 * K ^ 3) hpow_ge1)
            linarith
          exact le_trans hDnew_le (le_trans h3M (Nat.pow_le_pow_right (by norm_num) hexp))

lemma factorization_sub_of_modEq_prime_pow {p e k a b : ℕ} (hp : p.Prime) (hab : a < b)
    (he : e < k) (ha : a ≡ p ^ e [MOD p ^ k]) (hb : p ^ (e + 1) ∣ b) :
    (b - a).factorization p = e := by
  have hne : b - a ≠ 0 := by omega
  have hdvd_ek : p ^ e ∣ p ^ k := Nat.pow_dvd_pow p he.le
  have hdvd_a : p ^ e ∣ a := (ha.symm.dvd_iff hdvd_ek).mp (dvd_refl _)
  have hdvd_b : p ^ e ∣ b := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) hb
  have hdvd_sub : p ^ e ∣ b - a := Nat.dvd_sub hdvd_b hdvd_a
  have hle : e ≤ (b - a).factorization p := (hp.pow_dvd_iff_le_factorization hne).mp hdvd_sub
  have hnot : ¬ p ^ (e + 1) ∣ b - a := by
    intro hd
    have hsum : b = (b - a) + a := (Nat.sub_add_cancel hab.le).symm
    have hdvd_a1 : p ^ (e + 1) ∣ a := (Nat.dvd_add_right hd).mp (hsum ▸ hb)
    have hdvd_pe : p ^ (e + 1) ∣ p ^ e := (ha.dvd_iff (Nat.pow_dvd_pow p he)).mp hdvd_a1
    have hle_pe : p ^ (e + 1) ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) hdvd_pe
    have hlt_pe : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
    omega
  have hlt : (b - a).factorization p < e + 1 := by
    by_contra hge
    push Not at hge
    exact hnot ((hp.pow_dvd_iff_le_factorization hne).mpr hge)
  omega

lemma factorization_sub_of_modEq_prime_pow' {p e k a b : ℕ} (hp : p.Prime) (hab : a < b)
    (he : e < k) (ha : p ^ (e + 1) ∣ a) (hb : b ≡ p ^ e [MOD p ^ k]) :
    (b - a).factorization p = e := by
  have hne : b - a ≠ 0 := by omega
  have hdvd_ek : p ^ e ∣ p ^ k := Nat.pow_dvd_pow p he.le
  have hdvd_b : p ^ e ∣ b := (hb.symm.dvd_iff hdvd_ek).mp (dvd_refl _)
  have hdvd_a : p ^ e ∣ a := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) ha
  have hdvd_sub : p ^ e ∣ b - a := Nat.dvd_sub hdvd_b hdvd_a
  have hle : e ≤ (b - a).factorization p := (hp.pow_dvd_iff_le_factorization hne).mp hdvd_sub
  have hnot : ¬ p ^ (e + 1) ∣ b - a := by
    intro hd
    have hsum : b = (b - a) + a := (Nat.sub_add_cancel hab.le).symm
    have hdvd_b1 : p ^ (e + 1) ∣ b := hsum ▸ dvd_add hd ha
    have hdvd_pe : p ^ (e + 1) ∣ p ^ e := (hb.dvd_iff (Nat.pow_dvd_pow p he)).mp hdvd_b1
    have hle_pe : p ^ (e + 1) ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) hdvd_pe
    have hlt_pe : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
    omega
  have hlt : (b - a).factorization p < e + 1 := by
    by_contra hge
    push Not at hge
    exact hnot ((hp.pow_dvd_iff_le_factorization hne).mpr hge)
  omega

lemma factorization_add_of_modEq_prime_pow {p e k a b : ℕ} (hp : p.Prime) (he : e < k)
    (hpos : 0 < a + b) (ha : p ^ (e + 1) ∣ a) (hb : b ≡ p ^ e [MOD p ^ k]) :
    (a + b).factorization p = e := by
  have hdvd_ek : p ^ e ∣ p ^ k := Nat.pow_dvd_pow p he.le
  have hdvd_b : p ^ e ∣ b := (hb.symm.dvd_iff hdvd_ek).mp (dvd_refl _)
  have hdvd_a : p ^ e ∣ a := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) ha
  have hdvd_sum : p ^ e ∣ a + b := dvd_add hdvd_a hdvd_b
  have hle : e ≤ (a + b).factorization p := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hdvd_sum
  have hnot : ¬ p ^ (e + 1) ∣ a + b := by
    intro hd
    have hdvd_b1 : p ^ (e + 1) ∣ b := (Nat.dvd_add_right ha).mp hd
    have hdvd_pe : p ^ (e + 1) ∣ p ^ e := (hb.dvd_iff (Nat.pow_dvd_pow p he)).mp hdvd_b1
    have hle_pe : p ^ (e + 1) ≤ p ^ e := Nat.le_of_dvd (pow_pos hp.pos e) hdvd_pe
    have hlt_pe : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
    omega
  have hlt : (a + b).factorization p < e + 1 := by
    by_contra hge
    push Not at hge
    exact hnot ((hp.pow_dvd_iff_le_factorization hpos.ne').mpr hge)
  omega

lemma prod_filter_list_eq {K : ℕ} (L : List (Fin K × ℕ)) (i : Fin K) :
    ∏ s ∈ Finset.univ.filter (fun s : Fin L.length => (L.get s).1 = i), (L.get s).2 =
      ((L.filter (fun p => decide (p.1 = i))).map Prod.snd).prod := by
  rw [Finset.prod_filter]
  induction L with
  | nil => simp
  | cons x L ih =>
    change (∏ s : Fin (L.length + 1), if ((x :: L).get s).1 = i then ((x :: L).get s).2 else 1) =
      ((List.filter (fun p => decide (p.1 = i)) (x :: L)).map Prod.snd).prod
    rw [Fin.prod_univ_succ]
    simp only [List.get_eq_getElem] at ih ⊢
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [ih, List.filter_cons]
    by_cases hxi : x.1 = i
    · simp [hxi]
    · simp [hxi]

lemma prod_filter_slots_aux {K : ℕ} (fl : Fin K → List ℕ) (l : List (Fin K)) (hl : l.Nodup)
    (i : Fin K) (hi : i ∈ l) :
    let slots := l.flatMap (fun j => (fl j).map (fun ell => (j, ell)))
    ∏ s ∈ Finset.univ.filter (fun s : Fin slots.length => (slots.get s).1 = i), (slots.get s).2 =
      (fl i).prod := by
  intro slots
  rw [prod_filter_list_eq]
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    simp only [List.nodup_cons, List.mem_cons] at hl hi
    change ((((fl a).map (fun ell => (a, ell)) ++
      l.flatMap (fun j => (fl j).map (fun ell => (j, ell)))).filter
      (fun p => decide (p.1 = i))).map Prod.snd).prod = (fl i).prod
    rw [List.filter_append, List.map_append, List.prod_append]
    have h1 : (((fl a).map (fun ell => (a, ell))).filter (fun p => decide (p.1 = i))).map Prod.snd =
        if a = i then fl i else [] := by
      by_cases hai : a = i
      · subst hai
        simp [List.filter_map, Function.comp_def, List.map_map]
      · have hfilt : ((fl a).map (fun ell => (a, ell))).filter (fun p => decide (p.1 = i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          simp only [List.mem_map] at hp
          rcases hp with ⟨ell, _, rfl⟩
          simp [hai]
        simp [hai, hfilt]
    rcases hi with rfl | hi_l
    · have h2 : ((l.flatMap (fun j => (fl j).map (fun ell => (j, ell)))).filter
          (fun p => decide (p.1 = i))).map Prod.snd = [] := by
        have hfilt : (l.flatMap (fun j => (fl j).map (fun ell => (j, ell)))).filter
            (fun p => decide (p.1 = i)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          simp only [List.mem_flatMap, List.mem_map] at hp
          rcases hp with ⟨j, hj, ell, _, rfl⟩
          have hne : j ≠ i := fun h => hl.1 (h ▸ hj)
          simp [hne]
        simp [hfilt]
      simp [h1, h2]
    · have hne : a ≠ i := fun h => hl.1 (h ▸ hi_l)
      have h2 := ih hl.2 hi_l
      simp [h1, hne, h2]

lemma prod_filter_slots {K : ℕ} (fl : Fin K → List ℕ) (i : Fin K) :
    let slots := (List.finRange K).flatMap (fun j => (fl j).map (fun ell => (j, ell)))
    ∏ s ∈ Finset.univ.filter (fun s : Fin slots.length => (slots.get s).1 = i), (slots.get s).2 =
      (fl i).prod :=
  prod_filter_slots_aux fl (List.finRange K) (List.nodup_finRange K) i (List.mem_finRange i)

structure HBPreData (K : ℕ) (hK : 4 ≤ K) where
  pd : PairedData K
  D : Fin K → ℕ
  hD_pos : ∀ i : Fin K, 1 ≤ D i
  hD_mono : ∀ i j : Fin K, i < j → D i < D j
  hD_mod : ∀ (i : Fin K) (p : ℕ), p ∈ pd.pairedSet →
    D i ≡ pd.targetRes i.val p [MOD p ^ PairedData.pairedExp K p]
  hD_uniq : ∀ i j : Fin K, i < j → ∀ r : ℕ, r.Prime → r ∉ pd.pairedSet →
    r ∣ D j - D i → ∀ k : Fin K, j < k → ∀ x : Fin K, x < k → ¬ r ∣ D k - D x
  hD_le : ∀ i : Fin K, D i ≤ 2 ^ ((2 * K ^ 2) ^ (i.val + 1) * (4 * K ^ 3))
  R_K : Finset ℕ
  a_r : ℕ → Fin K
  b_r : ℕ → Fin K
  e_r : ℕ → ℕ
  hR_prime : ∀ r ∈ R_K, r.Prime
  hR_not_pd : ∀ r ∈ R_K, r ∉ pd.pairedSet
  ha_lt_b : ∀ r ∈ R_K, a_r r < b_r r
  hr_dvd : ∀ r ∈ R_K, r ∣ D (b_r r) - D (a_r r)
  hr_uniq : ∀ r ∈ R_K, ∀ a b : Fin K, a < b → r ∣ D b - D a → a = a_r r ∧ b = b_r r
  he_r : ∀ r ∈ R_K, e_r r = (D (b_r r) - D (a_r r)).factorization r
  he_r_pos : ∀ r ∈ R_K, 1 ≤ e_r r
  hR_dvd_iff : ∀ r : ℕ, r.Prime → r ∉ pd.pairedSet →
    (r ∈ R_K ↔ ∃ a b : Fin K, a < b ∧ r ∣ D b - D a)
  R_of : Fin K → Finset ℕ
  hR_of_def : ∀ i, R_of i = R_K.filter (fun r => i = a_r r ∨ i = b_r r)
  f : Fin K → ℕ
  hf_def : ∀ i, f i = ∏ r ∈ R_of i, (e_r r + 1)
  M_bal : Fin K → ℕ
  hM_bal_def : ∀ i, M_bal i = ∏ j ∈ Finset.univ.erase i, f j
  F_val : ℕ
  hF_def : F_val = ∏ j : Fin K, f j
  T : ℕ
  u : Fin T → ℕ
  owner : Fin T → Fin K
  ellOf : Fin T → ℕ
  hu_inj : Function.Injective u
  hu_prime : ∀ s : Fin T, (u s).Prime
  hu_gt : ∀ s : Fin T, D ⟨K - 1, by omega⟩ + pd.P0 < u s
  hu_le : ∀ s : Fin T, u s ≤ 2 ^ T * (D ⟨K - 1, by omega⟩ + pd.P0)
  hell_prime : ∀ s : Fin T, (ellOf s).Prime
  hprod_ell : ∀ i : Fin K, ∏ s ∈ Finset.univ.filter (fun s => owner s = i), ellOf s = M_bal i
  hell_dvd : ∀ s : Fin T, ellOf s ∣ M_bal (owner s)

noncomputable def buildHBPreData (K : ℕ) (hK : 4 ≤ K) : HBPreData K hK :=
  let pd := buildPairedData K hK
  let hDex := exists_D_prefix pd hK K le_rfl
  let D : Fin K → ℕ := Classical.choose hDex
  have hD := Classical.choose_spec hDex
  have hD_pos : ∀ i : Fin K, 1 ≤ D i := hD.1
  have hD_mono : ∀ i j : Fin K, i < j → D i < D j := hD.2.1
  have hD_mod : ∀ (i : Fin K) (p : ℕ), p ∈ pd.pairedSet →
      D i ≡ pd.targetRes i.val p [MOD p ^ PairedData.pairedExp K p] := hD.2.2.1
  have hD_uniq : ∀ i j : Fin K, i < j → ∀ r : ℕ, r.Prime → r ∉ pd.pairedSet →
      r ∣ D j - D i → ∀ k : Fin K, j < k → ∀ x : Fin K, x < k → ¬ r ∣ D k - D x := hD.2.2.2.1
  have hD_le : ∀ i : Fin K, D i ≤ 2 ^ ((2 * K ^ 2) ^ (i.val + 1) * (4 * K ^ 3)) := hD.2.2.2.2
  let pairFinset : Finset (Fin K × Fin K) := Finset.univ.filter (fun ab => ab.1 < ab.2)
  let prodDiffs : ℕ := ∏ ab ∈ pairFinset, (D ab.2 - D ab.1)
  have hprod_pos : 0 < prodDiffs := Finset.prod_pos fun ab hab => by
    have := hD_mono ab.1 ab.2 (Finset.mem_filter.mp hab).2
    omega
  let R_K : Finset ℕ := prodDiffs.primeFactors.filter (fun r => r ∉ pd.pairedSet)
  have hR_dvd_iff : ∀ r : ℕ, r.Prime → r ∉ pd.pairedSet →
      (r ∈ R_K ↔ ∃ a b : Fin K, a < b ∧ r ∣ D b - D a) := by
    intro r hr_prime hr_not
    simp only [R_K, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hprod_pos.ne',
      not_false_eq_true, and_true]
    constructor
    · rintro ⟨⟨_, hdvd⟩, _⟩
      have hex := (hr_prime.prime.dvd_finsetProd_iff _).mp hdvd
      rcases hex with ⟨ab, hab, hab_dvd⟩
      exact ⟨ab.1, ab.2, (Finset.mem_filter.mp hab).2, hab_dvd⟩
    · rintro ⟨a, b, hab, hdvd⟩
      have hmem : (a, b) ∈ pairFinset := by
        simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and]; exact hab
      exact ⟨⟨hr_prime, dvd_trans hdvd (Finset.dvd_prod_of_mem _ hmem)⟩, hr_not⟩
  have hex_pair : ∀ r ∈ R_K, ∃ ab : Fin K × Fin K, ab.1 < ab.2 ∧ r ∣ D ab.2 - D ab.1 := by
    intro r hr
    have hrm := Finset.mem_filter.mp hr
    rcases (hR_dvd_iff r (Nat.prime_of_mem_primeFactors hrm.1) hrm.2).mp hr with ⟨a, b, hab, hdvd⟩
    exact ⟨(a, b), hab, hdvd⟩
  let ab_r : ℕ → Fin K × Fin K := fun r =>
    if h : r ∈ R_K then Classical.choose (hex_pair r h) else (⟨0, by omega⟩, ⟨0, by omega⟩)
  let a_r : ℕ → Fin K := fun r => (ab_r r).1
  let b_r : ℕ → Fin K := fun r => (ab_r r).2
  have ha_lt_b : ∀ r ∈ R_K, a_r r < b_r r := fun r h => by
    simp only [a_r, b_r, ab_r, dif_pos h]
    exact (Classical.choose_spec (hex_pair r h)).1
  have hr_dvd : ∀ r ∈ R_K, r ∣ D (b_r r) - D (a_r r) := fun r h => by
    simp only [a_r, b_r, ab_r, dif_pos h]
    exact (Classical.choose_spec (hex_pair r h)).2
  have hr_uniq : ∀ r ∈ R_K, ∀ a b : Fin K, a < b → r ∣ D b - D a → a = a_r r ∧ b = b_r r := by
    intro r hr a b hab hdvd
    have hr_mem := Finset.mem_filter.mp hr
    have hr_prime := Nat.prime_of_mem_primeFactors hr_mem.1
    have hr_not := hr_mem.2
    have hab0 := ha_lt_b r hr
    have hdvd0 := hr_dvd r hr
    have hbe : b = b_r r := by
      rcases lt_trichotomy b (b_r r) with hlt | heq | hgt
      · exact False.elim (hD_uniq a b hab r hr_prime hr_not hdvd (b_r r) hlt (a_r r) hab0 hdvd0)
      · exact heq
      · exact False.elim (hD_uniq (a_r r) (b_r r) hab0 r hr_prime hr_not hdvd0 b hgt a hab hdvd)
    rw [hbe] at hdvd hab
    have hae : a = a_r r := by
      rcases lt_trichotomy a (a_r r) with hlt | heq | hgt
      · have hlt1 : D a < D (a_r r) := hD_mono a (a_r r) hlt
        have hlt2 : D (a_r r) < D (b_r r) := hD_mono (a_r r) (b_r r) hab0
        have hsum : D (b_r r) - D a = (D (b_r r) - D (a_r r)) + (D (a_r r) - D a) := by omega
        have hdvd_diff : r ∣ D (a_r r) - D a := (Nat.dvd_add_right hdvd0).mp (hsum ▸ hdvd)
        exact False.elim (hD_uniq a (a_r r) hlt r hr_prime hr_not hdvd_diff
          (b_r r) hab0 (a_r r) hab0 hdvd0)
      · exact heq
      · have hlt1 : D (a_r r) < D a := hD_mono (a_r r) a hgt
        have hlt2 : D a < D (b_r r) := hD_mono a (b_r r) hab
        have hsum : D (b_r r) - D (a_r r) = (D (b_r r) - D a) + (D a - D (a_r r)) := by omega
        have hdvd_diff : r ∣ D a - D (a_r r) := (Nat.dvd_add_right hdvd).mp (hsum ▸ hdvd0)
        exact False.elim (hD_uniq (a_r r) a hgt r hr_prime hr_not hdvd_diff
          (b_r r) hab a hab hdvd)
    exact ⟨hae, hbe⟩
  let e_r : ℕ → ℕ := fun r => (D (b_r r) - D (a_r r)).factorization r
  let R_of : Fin K → Finset ℕ := fun i => R_K.filter (fun r => i = a_r r ∨ i = b_r r)
  let f : Fin K → ℕ := fun i => ∏ r ∈ R_of i, (e_r r + 1)
  let M_bal : Fin K → ℕ := fun i => ∏ j ∈ Finset.univ.erase i, f j
  let F_val : ℕ := ∏ j : Fin K, f j
  let fl : Fin K → List ℕ := fun i => (M_bal i).primeFactorsList
  let slots : List (Fin K × ℕ) :=
    (List.finRange K).flatMap (fun j => (fl j).map (fun ell => (j, ell)))
  let B_fresh := D ⟨K - 1, by omega⟩ + pd.P0
  have hB_fresh : 1 ≤ B_fresh := by
    have := hD_pos ⟨K - 1, by omega⟩
    omega
  let hfresh_ex := exists_strictly_increasing_primes B_fresh slots.length hB_fresh
  let freshList := Classical.choose hfresh_ex
  let hfresh := Classical.choose_spec hfresh_ex
  have hlen : freshList.length = slots.length := hfresh.1
  let u : Fin slots.length → ℕ := fun s => freshList.get (Fin.cast hlen.symm s)
  have hu_inj : Function.Injective u := by
    intro s₁ s₂ heq
    have hnodup : freshList.Nodup := hfresh.2.2.imp ne_of_lt
    have hcast := (List.nodup_iff_injective_get.mp hnodup) heq
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  { pd := pd
    D := D
    hD_pos := hD_pos
    hD_mono := hD_mono
    hD_mod := hD_mod
    hD_uniq := hD_uniq
    hD_le := hD_le
    R_K := R_K
    a_r := a_r
    b_r := b_r
    e_r := e_r
    hR_prime := fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
    hR_not_pd := fun r hr => (Finset.mem_filter.mp hr).2
    ha_lt_b := ha_lt_b
    hr_dvd := hr_dvd
    hr_uniq := hr_uniq
    he_r := fun r _ => rfl
    he_r_pos := fun r hr => by
      have hr_prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
      have hpos : D (b_r r) - D (a_r r) ≠ 0 := by
        have := hD_mono (a_r r) (b_r r) (ha_lt_b r hr)
        omega
      exact (hr_prime.pow_dvd_iff_le_factorization hpos).mp (by simpa using hr_dvd r hr)
    hR_dvd_iff := hR_dvd_iff
    R_of := R_of
    hR_of_def := fun _ => rfl
    f := f
    hf_def := fun _ => rfl
    M_bal := M_bal
    hM_bal_def := fun _ => rfl
    F_val := F_val
    hF_def := rfl
    T := slots.length
    u := u
    owner := fun s => (slots.get s).1
    ellOf := fun s => (slots.get s).2
    hu_inj := hu_inj
    hu_prime := fun s => (hfresh.2.1 _ (List.get_mem _ _)).1
    hu_gt := fun s => (hfresh.2.1 _ (List.get_mem _ _)).2.1
    hu_le := fun s => (hfresh.2.1 _ (List.get_mem _ _)).2.2
    hell_prime := fun s => by
      have hmem : slots.get s ∈ slots := List.get_mem _ _
      simp only [slots, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨j, _, ell, hell, hpair⟩
      have h2 : (slots.get s).2 = ell := congrArg Prod.snd hpair.symm
      rw [h2]
      exact Nat.prime_of_mem_primeFactorsList hell
    hprod_ell := fun i => by
      have hM_ne : M_bal i ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        exact Finset.prod_ne_zero_iff.mpr fun r _ => Nat.succ_ne_zero _
      rw [prod_filter_slots fl i]
      exact Nat.prod_primeFactorsList hM_ne
    hell_dvd := fun s => by
      have hmem : slots.get s ∈ slots := List.get_mem _ _
      simp only [slots, List.mem_flatMap, List.mem_map] at hmem
      rcases hmem with ⟨j, _, ell, hell, hpair⟩
      have h1 : (slots.get s).1 = j := congrArg Prod.fst hpair.symm
      have h2 : (slots.get s).2 = ell := congrArg Prod.snd hpair.symm
      rw [h1, h2]
      exact Nat.dvd_of_mem_primeFactorsList hell }

section HBProperties

variable {K : ℕ} {hK : 4 ≤ K}

noncomputable def HBPreData.freshSet (hb : HBPreData K hK) : Finset ℕ :=
  Finset.univ.image hb.u

noncomputable def HBPreData.ownerOf (hb : HBPreData K hK) (v : ℕ) : Fin K :=
  if h : v ∈ hb.freshSet then hb.owner (Classical.choose (Finset.mem_image.mp h))
  else ⟨0, by omega⟩

noncomputable def HBPreData.ellOfNat (hb : HBPreData K hK) (v : ℕ) : ℕ :=
  if h : v ∈ hb.freshSet then hb.ellOf (Classical.choose (Finset.mem_image.mp h))
  else 1

lemma HBPreData.ownerOf_u (hb : HBPreData K hK) (s : Fin hb.T) :
    hb.ownerOf (hb.u s) = hb.owner s := by
  have hmem : hb.u s ∈ hb.freshSet := Finset.mem_image_of_mem _ (Finset.mem_univ s)
  simp only [HBPreData.ownerOf, dif_pos hmem]
  have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
  rw [hb.hu_inj hspec.2]

lemma HBPreData.ellOfNat_u (hb : HBPreData K hK) (s : Fin hb.T) :
    hb.ellOfNat (hb.u s) = hb.ellOf s := by
  have hmem : hb.u s ∈ hb.freshSet := Finset.mem_image_of_mem _ (Finset.mem_univ s)
  simp only [HBPreData.ellOfNat, dif_pos hmem]
  have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
  rw [hb.hu_inj hspec.2]

lemma HBPreData.fresh_prime (hb : HBPreData K hK) {v : ℕ} (hv : v ∈ hb.freshSet) : v.Prime := by
  rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
  exact hb.hu_prime s

lemma HBPreData.fresh_gt (hb : HBPreData K hK) {v : ℕ} (hv : v ∈ hb.freshSet) :
    hb.D ⟨K - 1, by omega⟩ + hb.pd.P0 < v := by
  rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
  exact hb.hu_gt s

lemma HBPreData.ellOfNat_prime (hb : HBPreData K hK) {v : ℕ} (hv : v ∈ hb.freshSet) :
    (hb.ellOfNat v).Prime := by
  rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
  rw [hb.ellOfNat_u]
  exact hb.hell_prime s

noncomputable def HBPreData.S_all (hb : HBPreData K hK) : Finset ℕ :=
  hb.pd.pairedSet ∪ hb.R_K ∪ hb.freshSet

lemma HBPreData.disj_pd_R (hb : HBPreData K hK) : Disjoint hb.pd.pairedSet hb.R_K := by
  rw [Finset.disjoint_left]
  intro r hr1 hr2
  exact hb.hR_not_pd r hr2 hr1

lemma HBPreData.disj_pdR_fresh (hb : HBPreData K hK) :
    Disjoint (hb.pd.pairedSet ∪ hb.R_K) hb.freshSet := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  have hv_gt := hb.fresh_gt hv2
  rcases Finset.mem_union.mp hv1 with hv | hv
  · have hdvd : v ∣ hb.pd.P0 := by
      have h1 : v ^ PairedData.pairedExp K v ∣ hb.pd.P0 :=
        Finset.dvd_prod_of_mem _ hv
      have hexp : 1 ≤ PairedData.pairedExp K v := by
        dsimp only [PairedData.pairedExp]
        split_ifs <;> omega
      exact dvd_trans (dvd_pow_self v (by omega)) h1
    have hle : v ≤ hb.pd.P0 := Nat.le_of_dvd hb.pd.P0_pos hdvd
    omega
  · have hpos : 0 < hb.D (hb.b_r v) - hb.D (hb.a_r v) := by
      have := hb.hD_mono (hb.a_r v) (hb.b_r v) (hb.ha_lt_b v hv)
      omega
    have hle1 : v ≤ hb.D (hb.b_r v) - hb.D (hb.a_r v) := Nat.le_of_dvd hpos (hb.hr_dvd v hv)
    have hle2 : hb.D (hb.b_r v) ≤ hb.D ⟨K - 1, by omega⟩ := by
      rcases eq_or_lt_of_le (show (hb.b_r v).val ≤ K - 1 by omega) with heq | hlt
      · rw [show hb.b_r v = ⟨K - 1, by omega⟩ from Fin.ext heq]
      · exact le_of_lt (hb.hD_mono (hb.b_r v) ⟨K - 1, by omega⟩ hlt)
    omega

lemma HBPreData.S_all_prime (hb : HBPreData K hK) {p : ℕ} (hp : p ∈ hb.S_all) : p.Prime := by
  simp only [HBPreData.S_all, Finset.mem_union] at hp
  rcases hp with (hp | hp) | hp
  · exact hb.pd.prime_of_mem hp
  · exact hb.hR_prime p hp
  · exact hb.fresh_prime hp

noncomputable def HBPreData.e_c (hb : HBPreData K hK) (i : Fin K) (p : ℕ) : ℕ :=
  if p = 2 then 2 * (i.val + 1)
  else if p = 3 ∨ p ∈ hb.pd.qs then K - 1 - i.val
  else if p ∈ hb.pd.smallOdd then i.val
  else if p ∈ hb.R_K then (if i = hb.a_r p ∨ i = hb.b_r p then hb.e_r p else 0)
  else if p ∈ hb.freshSet then (if i = hb.ownerOf p then hb.ellOfNat p - 1 else 0)
  else 0

noncomputable def HBPreData.e_Q (hb : HBPreData K hK) (p : ℕ) : ℕ :=
  if p ∈ hb.pd.pairedSet then PairedData.pairedExp K p
  else if p ∈ hb.R_K then hb.e_r p + 1
  else if p ∈ hb.freshSet then hb.ellOfNat p
  else 0

lemma HBPreData.e_c_lt_e_Q (hb : HBPreData K hK) (i : Fin K) {p : ℕ} (hp : p ∈ hb.S_all) :
    hb.e_c i p < hb.e_Q p := by
  simp only [HBPreData.S_all, Finset.mem_union] at hp
  rcases hp with (hp | hp) | hp
  · have h2mem : p ∈ hb.pd.pairedSet := hp
    simp only [HBPreData.e_c, HBPreData.e_Q, if_pos h2mem, PairedData.pairedExp]
    by_cases hp2 : p = 2
    · subst hp2; simp
    · simp only [if_neg hp2]
      by_cases hp3q : p = 3 ∨ p ∈ hb.pd.qs
      · simp only [if_pos hp3q]; omega
      · simp only [if_neg hp3q]
        by_cases hsm : p ∈ hb.pd.smallOdd
        · simp only [if_pos hsm]; omega
        · simp only [if_neg hsm]
          exfalso
          simp only [PairedData.pairedSet, Finset.mem_union, Finset.mem_insert,
            Finset.mem_singleton] at h2mem
          rcases h2mem with ((rfl | rfl) | h) | h <;> simp_all
  · have hnot1 : p ≠ 2 := fun h => hb.hR_not_pd p hp (by simp [PairedData.pairedSet, h])
    have hnot2 : p ≠ 3 := fun h => hb.hR_not_pd p hp (by simp [PairedData.pairedSet, h])
    have hnot3 : p ∉ hb.pd.qs := fun h => hb.hR_not_pd p hp (by simp [PairedData.pairedSet, h])
    have hnot4 : p ∉ hb.pd.smallOdd := fun h => hb.hR_not_pd p hp (by simp [PairedData.pairedSet, h])
    have hnot_pd : p ∉ hb.pd.pairedSet := hb.hR_not_pd p hp
    simp only [HBPreData.e_c, HBPreData.e_Q, if_neg hnot1, if_neg (not_or.mpr ⟨hnot2, hnot3⟩),
      if_neg hnot4, if_pos hp, if_neg hnot_pd]
    split_ifs <;> omega
  · have hnot_pdR : p ∉ hb.pd.pairedSet ∪ hb.R_K :=
      Finset.disjoint_right.mp hb.disj_pdR_fresh hp
    have hnot_pd : p ∉ hb.pd.pairedSet := fun h => hnot_pdR (Finset.mem_union_left _ h)
    have hnot_R : p ∉ hb.R_K := fun h => hnot_pdR (Finset.mem_union_right _ h)
    have hnot1 : p ≠ 2 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
    have hnot2 : p ≠ 3 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
    have hnot3 : p ∉ hb.pd.qs := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
    have hnot4 : p ∉ hb.pd.smallOdd := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
    have hell2 : 2 ≤ hb.ellOfNat p := (hb.ellOfNat_prime hp).two_le
    simp only [HBPreData.e_c, HBPreData.e_Q, if_neg hnot1, if_neg (not_or.mpr ⟨hnot2, hnot3⟩),
      if_neg hnot4, if_neg hnot_R, if_pos hp, if_neg hnot_pd]
    split_ifs <;> omega

noncomputable def HBPreData.c (hb : HBPreData K hK) (i : Fin K) : ℕ :=
  ∏ p ∈ hb.S_all, p ^ hb.e_c i p

noncomputable def HBPreData.Q (hb : HBPreData K hK) : ℕ :=
  ∏ p ∈ hb.S_all, p ^ hb.e_Q p

noncomputable def HBPreData.A (hb : HBPreData K hK) (i : Fin K) : ℕ :=
  ∏ p ∈ hb.S_all, p ^ (hb.e_Q p - hb.e_c i p)

lemma HBPreData.c_pos (hb : HBPreData K hK) (i : Fin K) : 0 < hb.c i :=
  Finset.prod_pos fun _ hp => pow_pos (hb.S_all_prime hp).pos _

lemma HBPreData.Q_pos (hb : HBPreData K hK) : 0 < hb.Q :=
  Finset.prod_pos fun _ hp => pow_pos (hb.S_all_prime hp).pos _

lemma HBPreData.c_mul_A (hb : HBPreData K hK) (i : Fin K) :
    hb.c i * hb.A i = hb.Q := by
  rw [HBPreData.c, HBPreData.A, HBPreData.Q, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_add, Nat.add_sub_of_le (hb.e_c_lt_e_Q i hp).le]

lemma HBPreData.six_dvd_A (hb : HBPreData K hK) (i : Fin K) : 6 ∣ hb.A i := by
  have h2_mem : 2 ∈ hb.S_all := by simp [HBPreData.S_all, PairedData.pairedSet]
  have h3_mem : 3 ∈ hb.S_all := by simp [HBPreData.S_all, PairedData.pairedSet]
  have h2_pd : 2 ∈ hb.pd.pairedSet := by simp [PairedData.pairedSet]
  have h3_pd : 3 ∈ hb.pd.pairedSet := by simp [PairedData.pairedSet]
  have h2_le : 1 ≤ hb.e_Q 2 - hb.e_c i 2 := by
    have := hb.e_c_lt_e_Q i h2_mem; omega
  have h3_le : 1 ≤ hb.e_Q 3 - hb.e_c i 3 := by
    have := hb.e_c_lt_e_Q i h3_mem; omega
  have h2_dvd : 2 ∣ hb.A i :=
    dvd_trans (dvd_pow_self 2 (by omega)) (Finset.dvd_prod_of_mem _ h2_mem)
  have h3_dvd : 3 ∣ hb.A i :=
    dvd_trans (dvd_pow_self 3 (by omega)) (Finset.dvd_prod_of_mem _ h3_mem)
  have hcop : Nat.Coprime 2 3 := by decide
  simpa using hcop.mul_dvd_of_dvd_of_dvd h2_dvd h3_dvd

lemma HBPreData.prime_dvd_A_iff (hb : HBPreData K hK) (i : Fin K) {p : ℕ} (hp : p.Prime) :
    p ∣ hb.A i ↔ p ∈ hb.S_all := by
  constructor
  · intro hdvd
    have hmem := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rcases hmem with ⟨q, hq, hqdvd⟩
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hqdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hb.S_all_prime hq)).mp hpq
    exact heq ▸ hq
  · intro hp_mem
    have hpos : 1 ≤ hb.e_Q p - hb.e_c i p := by
      have := hb.e_c_lt_e_Q i hp_mem; omega
    exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp_mem)

lemma HBPreData.prime_dvd_Q_iff (hb : HBPreData K hK) {p : ℕ} (hp : p.Prime) :
    p ∣ hb.Q ↔ p ∈ hb.S_all := by
  have h0 : Fin K := ⟨0, by omega⟩
  constructor
  · intro hdvd
    have hmem := (hp.prime.dvd_finsetProd_iff _).mp hdvd
    rcases hmem with ⟨q, hq, hqdvd⟩
    have hpq : p ∣ q := hp.dvd_of_dvd_pow hqdvd
    have heq := (Nat.prime_dvd_prime_iff_eq hp (hb.S_all_prime hq)).mp hpq
    exact heq ▸ hq
  · intro hp_mem
    have hdvd_A := (hb.prime_dvd_A_iff h0 hp).mpr hp_mem
    rw [← hb.c_mul_A h0]
    exact dvd_mul_of_dvd_right hdvd_A _

lemma HBPreData.two_dvd_diff (hb : HBPreData K hK) {i j : Fin K} (hij : i < j) :
    2 ∣ hb.D j - hb.D i := by
  have h2_mem : 2 ∈ hb.pd.pairedSet := by simp [PairedData.pairedSet]
  have hi_mod := hb.hD_mod i 2 h2_mem
  have hj_mod := hb.hD_mod j 2 h2_mem
  have hi_ne : i.val ≠ K - 1 := by omega
  have h2_i : 2 ∣ hb.D i := by
    have htr : hb.pd.targetRes i.val 2 = 2 ^ (2 * (i.val + 1)) := by
      simp [PairedData.targetRes, hi_ne]
    rw [htr] at hi_mod
    have h2_pow : 2 ∣ 2 ^ (2 * K + 1) := dvd_pow_self 2 (by omega)
    have h2_rhs : 2 ∣ 2 ^ (2 * (i.val + 1)) := dvd_pow_self 2 (by omega)
    exact (hi_mod.symm.dvd_iff h2_pow).mp h2_rhs
  have h2_j : 2 ∣ hb.D j := by
    have h2_pow : 2 ∣ 2 ^ (2 * K + 1) := dvd_pow_self 2 (by omega)
    have h2_rhs : 2 ∣ hb.pd.targetRes j.val 2 := by
      simp only [PairedData.targetRes, ↓reduceIte]
      split_ifs
      · exact dvd_zero 2
      · exact dvd_pow_self 2 (by omega)
    exact (hj_mod.symm.dvd_iff h2_pow).mp h2_rhs
  exact Nat.dvd_sub h2_j h2_i

noncomputable def HBPreData.d_ij (hb : HBPreData K hK) (i j : Fin K) : ℕ :=
  (hb.D j - hb.D i) / 2

lemma HBPreData.two_mul_d_ij (hb : HBPreData K hK) {i j : Fin K} (hij : i < j) :
    2 * hb.d_ij i j = hb.D j - hb.D i :=
  Nat.mul_div_cancel' (hb.two_dvd_diff hij)

lemma HBPreData.d_ij_pos (hb : HBPreData K hK) {i j : Fin K} (hij : i < j) :
    0 < hb.d_ij i j := by
  have h2 : 2 * hb.d_ij i j = hb.D j - hb.D i := hb.two_mul_d_ij hij
  have hlt : hb.D i < hb.D j := hb.hD_mono i j hij
  omega

noncomputable def HBPreData.e_d (hb : HBPreData K hK) (i j : Fin K) (p : ℕ) : ℕ :=
  if p = 2 then 2 * i.val + 1
  else if p = 3 ∨ p ∈ hb.pd.qs then K - 1 - j.val
  else if p ∈ hb.pd.smallOdd then i.val
  else if p ∈ hb.R_K then (if hb.a_r p = i ∧ hb.b_r p = j then hb.e_r p else 0)
  else 0

lemma HBPreData.d_ij_factorization (hb : HBPreData K hK) {i j : Fin K} (hij : i < j)
    {p : ℕ} (hp : p.Prime) :
    (hb.d_ij i j).factorization p = if p ∈ hb.S_all then hb.e_d i j p else 0 := by
  have hdiff_lt : hb.D i < hb.D j := hb.hD_mono i j hij
  have hdiff_ne : hb.D j - hb.D i ≠ 0 := by omega
  have hd_ne : hb.d_ij i j ≠ 0 := (hb.d_ij_pos hij).ne'
  have hmul : hb.D j - hb.D i = 2 * hb.d_ij i j := (hb.two_mul_d_ij hij).symm
  have hfac_mul : (hb.D j - hb.D i).factorization p =
      (2 : ℕ).factorization p + (hb.d_ij i j).factorization p := by
    rw [hmul, Nat.factorization_mul (by norm_num) hd_ne, Finsupp.coe_add, Pi.add_apply]
  by_cases hp_in : p ∈ hb.S_all
  · rw [if_pos hp_in]
    simp only [HBPreData.S_all, Finset.mem_union] at hp_in
    rcases hp_in with (hp_pd | hp_R) | hp_fr
    · by_cases hp2 : p = 2
      · subst hp2
        have h2_mem : 2 ∈ hb.pd.pairedSet := hp_pd
        have hi_ne : i.val ≠ K - 1 := by omega
        have hi_mod : hb.D i ≡ 2 ^ (2 * (i.val + 1)) [MOD 2 ^ (2 * K + 1)] := by
          simpa [PairedData.targetRes, hi_ne, PairedData.pairedExp] using hb.hD_mod i 2 h2_mem
        have hj_dvd : 2 ^ (2 * (i.val + 1) + 1) ∣ hb.D j := by
          have hj_mod := hb.hD_mod j 2 h2_mem
          simp only [PairedData.targetRes, PairedData.pairedExp, ↓reduceIte] at hj_mod
          split_ifs at hj_mod with hj_ne
          · have h2k : 2 ^ (2 * (i.val + 1) + 1) ∣ 2 ^ (2 * K + 1) :=
              Nat.pow_dvd_pow 2 (by omega)
            exact (hj_mod.symm.dvd_iff h2k).mp (dvd_zero _)
          · have h2j : 2 ^ (2 * (i.val + 1) + 1) ∣ 2 ^ (2 * (j.val + 1)) :=
              Nat.pow_dvd_pow 2 (by omega)
            have h2k : 2 ^ (2 * (i.val + 1) + 1) ∣ 2 ^ (2 * K + 1) :=
              Nat.pow_dvd_pow 2 (by omega)
            exact (hj_mod.symm.dvd_iff h2k).mp h2j
        have hfac2 := factorization_sub_of_modEq_prime_pow Nat.prime_two hdiff_lt
          (by omega : 2 * (i.val + 1) < 2 * K + 1) hi_mod hj_dvd
        have h22 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
        simp only [HBPreData.e_d, ↓reduceIte]
        omega
      · have h2p : (2 : ℕ).factorization p = 0 := by
          rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hp2)]
        have hpd_exp : PairedData.pairedExp K p = K := by simp [PairedData.pairedExp, hp2]
        by_cases hp3q : p = 3 ∨ p ∈ hb.pd.qs
        · have hj_ne0 : j.val ≠ 0 := by omega
          have hj_mod : hb.D j ≡ p ^ (K - 1 - j.val) [MOD p ^ K] := by
            have := hb.hD_mod j p hp_pd
            simpa [PairedData.targetRes, hp2, hp3q, hj_ne0, hpd_exp] using this
          have hi_dvd : p ^ (K - 1 - j.val + 1) ∣ hb.D i := by
            have hi_mod := hb.hD_mod i p hp_pd
            simp only [PairedData.targetRes, if_neg hp2, if_pos hp3q, hpd_exp] at hi_mod
            split_ifs at hi_mod with hi0
            · have hpk : p ^ (K - 1 - j.val + 1) ∣ p ^ K := Nat.pow_dvd_pow p (by omega)
              exact (hi_mod.symm.dvd_iff hpk).mp (dvd_zero _)
            · have hpi : p ^ (K - 1 - j.val + 1) ∣ p ^ (K - 1 - i.val) :=
                Nat.pow_dvd_pow p (by omega)
              have hpk : p ^ (K - 1 - j.val + 1) ∣ p ^ K := Nat.pow_dvd_pow p (by omega)
              exact (hi_mod.symm.dvd_iff hpk).mp hpi
          have hfac := factorization_sub_of_modEq_prime_pow' hp hdiff_lt
            (by omega : K - 1 - j.val < K) hi_dvd hj_mod
          simp only [HBPreData.e_d, if_neg hp2, if_pos hp3q]
          omega
        · have hsm : p ∈ hb.pd.smallOdd := by
            have hmem_pd := hp_pd
            simp only [PairedData.pairedSet, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hmem_pd
            rcases hmem_pd with ((rfl | rfl) | h) | h
            · exact False.elim (hp2 rfl)
            · exact False.elim (hp3q (Or.inl rfl))
            · exact h
            · exact False.elim (hp3q (Or.inr h))
          have hi_ne : i.val ≠ K - 1 := by omega
          have hi_mod : hb.D i ≡ p ^ i.val [MOD p ^ K] := by
            have := hb.hD_mod i p hp_pd
            simpa [PairedData.targetRes, hp2, hp3q, hi_ne, hpd_exp] using this
          have hj_dvd : p ^ (i.val + 1) ∣ hb.D j := by
            have hj_mod := hb.hD_mod j p hp_pd
            simp only [PairedData.targetRes, if_neg hp2, if_neg hp3q, hpd_exp] at hj_mod
            split_ifs at hj_mod with hj_ne
            · have hpk : p ^ (i.val + 1) ∣ p ^ K := Nat.pow_dvd_pow p (by omega)
              exact (hj_mod.symm.dvd_iff hpk).mp (dvd_zero _)
            · have hpj : p ^ (i.val + 1) ∣ p ^ j.val := Nat.pow_dvd_pow p (by omega)
              have hpk : p ^ (i.val + 1) ∣ p ^ K := Nat.pow_dvd_pow p (by omega)
              exact (hj_mod.symm.dvd_iff hpk).mp hpj
          have hfac := factorization_sub_of_modEq_prime_pow hp hdiff_lt
            (by omega : i.val < K) hi_mod hj_dvd
          simp only [HBPreData.e_d, if_neg hp2, if_neg hp3q, if_pos hsm]
          omega
    · have hnot2 : p ≠ 2 := fun h => hb.hR_not_pd p hp_R (by simp [PairedData.pairedSet, h])
      have hnot3 : p ≠ 3 := fun h => hb.hR_not_pd p hp_R (by simp [PairedData.pairedSet, h])
      have hnot_q : p ∉ hb.pd.qs := fun h => hb.hR_not_pd p hp_R (by simp [PairedData.pairedSet, h])
      have hnot_sm : p ∉ hb.pd.smallOdd := fun h => hb.hR_not_pd p hp_R (by simp [PairedData.pairedSet, h])
      have h2p : (2 : ℕ).factorization p = 0 := by
        rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hnot2)]
      simp only [HBPreData.e_d, if_neg hnot2, if_neg (not_or.mpr ⟨hnot3, hnot_q⟩),
        if_neg hnot_sm, if_pos hp_R]
      by_cases hab : hb.a_r p = i ∧ hb.b_r p = j
      · rw [if_pos hab, hb.he_r p hp_R, hab.1, hab.2]
        omega
      · rw [if_neg hab]
        have hnot_dvd : ¬ p ∣ hb.D j - hb.D i := by
          intro hdvd
          exact hab ((hb.hr_uniq p hp_R i j hij hdvd).imp Eq.symm Eq.symm)
        have hnot_dvd' : ¬ p ∣ hb.d_ij i j := fun hd => hnot_dvd (dvd_mul_of_dvd_right hd 2 |>.trans (by rw [hb.two_mul_d_ij hij]))
        exact Nat.factorization_eq_zero_of_not_dvd hnot_dvd'
    · have hnot_pdR : p ∉ hb.pd.pairedSet ∪ hb.R_K :=
        Finset.disjoint_right.mp hb.disj_pdR_fresh hp_fr
      have hnot_pd : p ∉ hb.pd.pairedSet := fun h => hnot_pdR (Finset.mem_union_left _ h)
      have hnot_R : p ∉ hb.R_K := fun h => hnot_pdR (Finset.mem_union_right _ h)
      have hnot2 : p ≠ 2 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hnot3 : p ≠ 3 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hnot_q : p ∉ hb.pd.qs := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hnot_sm : p ∉ hb.pd.smallOdd := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      simp only [HBPreData.e_d, if_neg hnot2, if_neg (not_or.mpr ⟨hnot3, hnot_q⟩),
        if_neg hnot_sm, if_neg hnot_R]
      have hgt : hb.D ⟨K - 1, by omega⟩ + hb.pd.P0 < p := hb.fresh_gt hp_fr
      have hj_le : hb.D j ≤ hb.D ⟨K - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (show j.val ≤ K - 1 by omega) with heq | hlt
        · rw [show j = ⟨K - 1, by omega⟩ from Fin.ext heq]
        · exact le_of_lt (hb.hD_mono j ⟨K - 1, by omega⟩ hlt)
      have hnot_dvd : ¬ p ∣ hb.d_ij i j := by
        intro hd
        have hle := Nat.le_of_dvd (hb.d_ij_pos hij) hd
        have h2d := hb.two_mul_d_ij hij
        omega
      exact Nat.factorization_eq_zero_of_not_dvd hnot_dvd
  · rw [if_neg hp_in]
    have hnot_pd : p ∉ hb.pd.pairedSet := fun h => hp_in (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnot_R : p ∉ hb.R_K := fun h => hp_in (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hnot_dvd_diff : ¬ p ∣ hb.D j - hb.D i := by
      intro hdvd
      exact hnot_R ((hb.hR_dvd_iff p hp hnot_pd).mpr ⟨i, j, hij, hdvd⟩)
    have hnot_dvd : ¬ p ∣ hb.d_ij i j := fun hd =>
      hnot_dvd_diff (dvd_mul_of_dvd_right hd 2 |>.trans (by rw [hb.two_mul_d_ij hij]))
    exact Nat.factorization_eq_zero_of_not_dvd hnot_dvd

lemma HBPreData.e_d_le_e_c (hb : HBPreData K hK) {i j : Fin K} (hij : i < j)
    {p : ℕ} (_hp : p ∈ hb.S_all) :
    hb.e_d i j p ≤ hb.e_c i p ∧ hb.e_d i j p ≤ hb.e_c j p := by
  simp only [HBPreData.e_d, HBPreData.e_c]
  by_cases hp2 : p = 2
  · simp only [if_pos hp2]; omega
  · simp only [if_neg hp2]
    by_cases hp3q : p = 3 ∨ p ∈ hb.pd.qs
    · simp only [if_pos hp3q]; omega
    · simp only [if_neg hp3q]
      by_cases hsm : p ∈ hb.pd.smallOdd
      · simp only [if_pos hsm]; omega
      · simp only [if_neg hsm]
        by_cases hpR : p ∈ hb.R_K
        · simp only [if_pos hpR]
          by_cases hab : hb.a_r p = i ∧ hb.b_r p = j
          · simp only [if_pos hab, if_pos (Or.inl hab.1.symm), if_pos (Or.inr hab.2.symm)]
            exact ⟨le_rfl, le_rfl⟩
          · simp only [if_neg hab]; constructor <;> exact Nat.zero_le _
        · simp only [if_neg hpR]
          split_ifs <;> exact ⟨Nat.zero_le _, Nat.zero_le _⟩

lemma HBPreData.d_ij_eq_prod (hb : HBPreData K hK) {i j : Fin K} (hij : i < j) :
    hb.d_ij i j = ∏ p ∈ hb.S_all, p ^ hb.e_d i j p := by
  have hd_ne : hb.d_ij i j ≠ 0 := (hb.d_ij_pos hij).ne'
  have hprod_ne : (∏ p ∈ hb.S_all, p ^ hb.e_d i j p) ≠ 0 :=
    prod_prime_pow_ne_zero hb.S_all (fun _ hp => hb.S_all_prime hp) _
  refine Nat.eq_of_factorization_eq hd_ne hprod_ne fun p => ?_
  rw [factorization_prod_prime_pow hb.S_all (fun _ hp => hb.S_all_prime hp)]
  by_cases hp_prime : p.Prime
  · exact hb.d_ij_factorization hij hp_prime
  · have h1 : (hb.d_ij i j).factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hp_prime
    by_cases hp_in : p ∈ hb.S_all
    · exact False.elim (hp_prime (hb.S_all_prime hp_in))
    · simp [h1, hp_in]

lemma HBPreData.c_div_d_ij_eq (hb : HBPreData K hK) {i j : Fin K} (hij : i < j) :
    hb.d_ij i j ∣ hb.c i ∧ hb.d_ij i j ∣ hb.c j ∧
    hb.c i / hb.d_ij i j = ∏ p ∈ hb.S_all, p ^ (hb.e_c i p - hb.e_d i j p) ∧
    hb.c j / hb.d_ij i j = ∏ p ∈ hb.S_all, p ^ (hb.e_c j p - hb.e_d i j p) := by
  have hi_eq : hb.d_ij i j * (∏ p ∈ hb.S_all, p ^ (hb.e_c i p - hb.e_d i j p)) = hb.c i := by
    rw [hb.d_ij_eq_prod hij, HBPreData.c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.add_sub_of_le (hb.e_d_le_e_c hij hp).1]
  have hj_eq : hb.d_ij i j * (∏ p ∈ hb.S_all, p ^ (hb.e_c j p - hb.e_d i j p)) = hb.c j := by
    rw [hb.d_ij_eq_prod hij, HBPreData.c, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.add_sub_of_le (hb.e_d_le_e_c hij hp).2]
  have hd_pos := hb.d_ij_pos hij
  refine ⟨⟨_, hi_eq.symm⟩, ⟨_, hj_eq.symm⟩, ?_, ?_⟩
  · rw [← hi_eq, Nat.mul_div_cancel_left _ hd_pos]
  · rw [← hj_eq, Nat.mul_div_cancel_left _ hd_pos]

lemma HBPreData.card_divisors_c_div_d_ij (hb : HBPreData K hK) {i j : Fin K} (hij : i < j) :
    (hb.c i / hb.d_ij i j).divisors.card = (hb.c j / hb.d_ij i j).divisors.card := by
  rcases hb.c_div_d_ij_eq hij with ⟨_, _, hci, hcj⟩
  rw [hci, hcj, card_divisors_prod_prime_pow hb.S_all (fun _ hp => hb.S_all_prime hp),
    card_divisors_prod_prime_pow hb.S_all (fun _ hp => hb.S_all_prime hp)]
  have h2_not_3 : (2 : ℕ) ∉ ({3} : Finset ℕ) := by decide
  have hdisj1 : Disjoint (hb.pd.pairedSet ∪ hb.R_K) hb.freshSet := hb.disj_pdR_fresh
  have hdisj2 : Disjoint hb.pd.pairedSet hb.R_K := hb.disj_pd_R
  have hdisj3 : Disjoint ({2, 3} ∪ hb.pd.smallOdd) hb.pd.qs :=
    Finset.disjoint_union_left.mpr ⟨hb.pd.disj_23_qs hK, hb.pd.disj_smallOdd_qs⟩
  have hdisj4 : Disjoint ({2, 3} : Finset ℕ) hb.pd.smallOdd := hb.pd.disj_23_smallOdd
  have hsplit : ∀ g : ℕ → ℕ, ∏ p ∈ hb.S_all, g p =
      (g 2 * g 3) * (∏ p ∈ hb.pd.smallOdd, g p) * (∏ q ∈ hb.pd.qs, g q) *
        ((∏ r ∈ hb.R_K, g r) * (∏ v ∈ hb.freshSet, g v)) := by
    intro g
    rw [HBPreData.S_all, Finset.prod_union hdisj1, Finset.prod_union hdisj2,
      PairedData.pairedSet, Finset.prod_union hdisj3, Finset.prod_union hdisj4,
      Finset.prod_insert h2_not_3, Finset.prod_singleton]
    ring
  rw [hsplit, hsplit]
  -- 1. Factor {2, 3}
  have h23 : (hb.e_c i 2 - hb.e_d i j 2 + 1) * (hb.e_c i 3 - hb.e_d i j 3 + 1) =
      (hb.e_c j 2 - hb.e_d i j 2 + 1) * (hb.e_c j 3 - hb.e_d i j 3 + 1) := by
    simp only [HBPreData.e_c, HBPreData.e_d]
    have h23_ne : (3 : ℕ) ≠ 2 := by decide
    simp only [↓reduceIte, h23_ne, true_or]
    have hsub1 : j.val - i.val = (K - 1 - i.val) - (K - 1 - j.val) := by omega
    have hsub2 : 2 * (j.val - i.val) + 1 = 2 * (j.val + 1) - (2 * i.val + 1) := by omega
    have h1 : 2 * (i.val + 1) - (2 * i.val + 1) = 1 := by omega
    have h2 : (K - 1 - j.val) - (K - 1 - j.val) = 0 := Nat.sub_self _
    rw [h1, h2, ← hsub1, ← hsub2]
    ring
  -- 2. Factor smallOdd and qs
  have hsm_qs : (∏ p ∈ hb.pd.smallOdd, (hb.e_c i p - hb.e_d i j p + 1)) *
      (∏ q ∈ hb.pd.qs, (hb.e_c i q - hb.e_d i j q + 1)) =
      (∏ p ∈ hb.pd.smallOdd, (hb.e_c j p - hb.e_d i j p + 1)) *
      (∏ q ∈ hb.pd.qs, (hb.e_c j q - hb.e_d i j q + 1)) := by
    have hsm_i : ∏ p ∈ hb.pd.smallOdd, (hb.e_c i p - hb.e_d i j p + 1) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hp5 := (hb.pd.hsmall p hp).2.1
      have hp2 : p ≠ 2 := by omega
      have hp3 : p ≠ 3 := by omega
      have hpq : p ∉ hb.pd.qs := Finset.disjoint_left.mp hb.pd.disj_smallOdd_qs hp
      simp [HBPreData.e_c, HBPreData.e_d, hp2, hp3, hpq, hp]
    have hsm_j : ∏ p ∈ hb.pd.smallOdd, (hb.e_c j p - hb.e_d i j p + 1) =
        (j.val - i.val + 1) ^ hb.pd.smallOdd.card := by
      calc
        ∏ p ∈ hb.pd.smallOdd, (hb.e_c j p - hb.e_d i j p + 1)
          = ∏ _p ∈ hb.pd.smallOdd, (j.val - i.val + 1) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            have hp5 := (hb.pd.hsmall p hp).2.1
            have hp2 : p ≠ 2 := by omega
            have hp3 : p ≠ 3 := by omega
            have hpq : p ∉ hb.pd.qs := Finset.disjoint_left.mp hb.pd.disj_smallOdd_qs hp
            simp [HBPreData.e_c, HBPreData.e_d, hp2, hp3, hpq, hp]
        _ = (j.val - i.val + 1) ^ hb.pd.smallOdd.card := by simp
    have hqs_i : ∏ q ∈ hb.pd.qs, (hb.e_c i q - hb.e_d i j q + 1) =
        (j.val - i.val + 1) ^ hb.pd.qs.card := by
      calc
        ∏ q ∈ hb.pd.qs, (hb.e_c i q - hb.e_d i j q + 1)
          = ∏ _q ∈ hb.pd.qs, (j.val - i.val + 1) := by
            refine Finset.prod_congr rfl fun q hq => ?_
            have hqK := (hb.pd.hqs q hq).2.1
            have hq2 : q ≠ 2 := by omega
            have hq3 : q ≠ 3 := by omega
            simp only [HBPreData.e_c, HBPreData.e_d, if_neg hq2, if_pos (Or.inr hq)]
            omega
        _ = (j.val - i.val + 1) ^ hb.pd.qs.card := by simp
    have hqs_j : ∏ q ∈ hb.pd.qs, (hb.e_c j q - hb.e_d i j q + 1) = 1 := by
      refine Finset.prod_eq_one fun q hq => ?_
      have hqK := (hb.pd.hqs q hq).2.1
      have hq2 : q ≠ 2 := by omega
      simp [HBPreData.e_c, HBPreData.e_d, hq2, hq]
    rw [hsm_i, one_mul, hqs_i, hsm_j, hqs_j, mul_one, hb.pd.hcard]
  -- 3. Factor R_K and freshSet
  have hfresh_prod : ∀ k : Fin K,
      ∏ v ∈ hb.freshSet, (hb.e_c k v - hb.e_d i j v + 1) = hb.M_bal k := by
    intro k
    rw [HBPreData.freshSet, Finset.prod_image (fun s₁ _ s₂ _ h => hb.hu_inj h)]
    have hterm : ∀ s : Fin hb.T,
        (hb.e_c k (hb.u s) - hb.e_d i j (hb.u s) + 1) =
          if k = hb.owner s then hb.ellOf s else 1 := by
      intro s
      have hmem_fr : hb.u s ∈ hb.freshSet := Finset.mem_image_of_mem _ (Finset.mem_univ s)
      have hnot_pdR : hb.u s ∉ hb.pd.pairedSet ∪ hb.R_K :=
        Finset.disjoint_right.mp hb.disj_pdR_fresh hmem_fr
      have hnot_pd : hb.u s ∉ hb.pd.pairedSet := fun h => hnot_pdR (Finset.mem_union_left _ h)
      have hnot_R : hb.u s ∉ hb.R_K := fun h => hnot_pdR (Finset.mem_union_right _ h)
      have hnot2 : hb.u s ≠ 2 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hnot3 : hb.u s ≠ 3 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hnot_q : hb.u s ∉ hb.pd.qs := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hnot_sm : hb.u s ∉ hb.pd.smallOdd := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
      have hell2 : 2 ≤ hb.ellOf s := (hb.hell_prime s).two_le
      simp only [HBPreData.e_c, HBPreData.e_d, if_neg hnot2, if_neg (not_or.mpr ⟨hnot3, hnot_q⟩),
        if_neg hnot_sm, if_neg hnot_R, if_pos hmem_fr, hb.ownerOf_u, hb.ellOfNat_u]
      split_ifs <;> omega
    calc
      ∏ s : Fin hb.T, (hb.e_c k (hb.u s) - hb.e_d i j (hb.u s) + 1)
        = ∏ s : Fin hb.T, (if hb.owner s = k then hb.ellOf s else 1) := by
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [hterm s]; simp only [eq_comm]
      _ = ∏ s ∈ Finset.univ.filter (fun s : Fin hb.T => hb.owner s = k), hb.ellOf s :=
          (Finset.prod_filter _ _).symm
      _ = hb.M_bal k := hb.hprod_ell k
  let R_ij := hb.R_K.filter (fun r => hb.a_r r = i ∧ hb.b_r r = j)
  let P_ij := ∏ r ∈ R_ij, (hb.e_r r + 1)
  have hP_pos : 0 < P_ij := Finset.prod_pos fun r _ => Nat.succ_pos _
  have hR_mul : ∀ k : Fin K, k = i ∨ k = j →
      P_ij * ∏ r ∈ hb.R_K, (hb.e_c k r - hb.e_d i j r + 1) = hb.f k := by
    intro k hk
    have hR_prod_eq : ∏ r ∈ hb.R_K, (hb.e_c k r - hb.e_d i j r + 1) =
        ∏ r ∈ hb.R_of k \ R_ij, (hb.e_r r + 1) := by
      have hterm : ∀ r ∈ hb.R_K,
          (hb.e_c k r - hb.e_d i j r + 1) =
            if r ∈ hb.R_of k \ R_ij then hb.e_r r + 1 else 1 := by
        intro r hr
        have hnot2 : r ≠ 2 := fun h => hb.hR_not_pd r hr (by simp [PairedData.pairedSet, h])
        have hnot3 : r ≠ 3 := fun h => hb.hR_not_pd r hr (by simp [PairedData.pairedSet, h])
        have hnot_q : r ∉ hb.pd.qs := fun h => hb.hR_not_pd r hr (by simp [PairedData.pairedSet, h])
        have hnot_sm : r ∉ hb.pd.smallOdd := fun h => hb.hR_not_pd r hr (by simp [PairedData.pairedSet, h])
        simp only [HBPreData.e_c, HBPreData.e_d, if_neg hnot2, if_neg (not_or.mpr ⟨hnot3, hnot_q⟩),
          if_neg hnot_sm, if_pos hr, Finset.mem_sdiff, hb.hR_of_def, R_ij, Finset.mem_filter]
        by_cases h1 : k = hb.a_r r ∨ k = hb.b_r r
        · by_cases h2 : hb.a_r r = i ∧ hb.b_r r = j
          · rw [if_pos h1, if_pos h2, if_neg (fun h => h.2 ⟨hr, h2⟩), Nat.sub_self, zero_add]
          · simp [hr, h1, h2]
        · have h2 : ¬ (hb.a_r r = i ∧ hb.b_r r = j) := by
            rintro ⟨ha, hb_eq⟩
            rcases hk with rfl | rfl
            · exact h1 (Or.inl ha.symm)
            · exact h1 (Or.inr hb_eq.symm)
          simp [hr, h1, h2]
      calc
        ∏ r ∈ hb.R_K, (hb.e_c k r - hb.e_d i j r + 1)
          = ∏ r ∈ hb.R_K, (if r ∈ hb.R_of k \ R_ij then hb.e_r r + 1 else 1) :=
            Finset.prod_congr rfl hterm
        _ = ∏ r ∈ hb.R_K.filter (fun r => r ∈ hb.R_of k \ R_ij), (hb.e_r r + 1) :=
            (Finset.prod_filter _ _).symm
        _ = ∏ r ∈ hb.R_of k \ R_ij, (hb.e_r r + 1) := by
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_sdiff, hb.hR_of_def]
            tauto
    have hsub : R_ij ⊆ hb.R_of k := by
      intro r hr
      simp only [R_ij, Finset.mem_filter] at hr
      rw [hb.hR_of_def]
      refine Finset.mem_filter.mpr ⟨hr.1, ?_⟩
      rcases hk with rfl | rfl
      · exact Or.inl hr.2.1.symm
      · exact Or.inr hr.2.2.symm
    rw [hR_prod_eq, hb.hf_def k, mul_comm]
    exact Finset.prod_sdiff hsub
  have hf_M : ∀ k : Fin K, hb.f k * hb.M_bal k = hb.F_val := by
    intro k
    rw [hb.hM_bal_def k, hb.hF_def]
    exact Finset.mul_prod_erase Finset.univ hb.f (Finset.mem_univ k)
  have hRF_eq : (∏ r ∈ hb.R_K, (hb.e_c i r - hb.e_d i j r + 1)) *
      (∏ v ∈ hb.freshSet, (hb.e_c i v - hb.e_d i j v + 1)) =
      (∏ r ∈ hb.R_K, (hb.e_c j r - hb.e_d i j r + 1)) *
      (∏ v ∈ hb.freshSet, (hb.e_c j v - hb.e_d i j v + 1)) := by
    rw [hfresh_prod i, hfresh_prod j]
    refine Nat.eq_of_mul_eq_mul_left hP_pos ?_
    calc
      P_ij * ((∏ r ∈ hb.R_K, (hb.e_c i r - hb.e_d i j r + 1)) * hb.M_bal i)
        = (P_ij * ∏ r ∈ hb.R_K, (hb.e_c i r - hb.e_d i j r + 1)) * hb.M_bal i := by ring
      _ = hb.f i * hb.M_bal i := by rw [hR_mul i (Or.inl rfl)]
      _ = hb.F_val := hf_M i
      _ = hb.f j * hb.M_bal j := (hf_M j).symm
      _ = (P_ij * ∏ r ∈ hb.R_K, (hb.e_c j r - hb.e_d i j r + 1)) * hb.M_bal j := by
          rw [hR_mul j (Or.inr rfl)]
      _ = P_ij * ((∏ r ∈ hb.R_K, (hb.e_c j r - hb.e_d i j r + 1)) * hb.M_bal j) := by ring
  rw [h23, mul_assoc _ (∏ p ∈ hb.pd.smallOdd, _) (∏ q ∈ hb.pd.qs, _), hsm_qs, hRF_eq]
  ring

lemma HBPreData.exists_n0 (hb : HBPreData K hK) :
    ∃ n0 : ℕ, 1 ≤ n0 ∧ n0 < 2 * hb.Q ∧
      (∀ i : Fin K, hb.c i ∣ n0 + hb.D i) ∧
      (∀ i : Fin K, Nat.Coprime hb.Q ((n0 + hb.D i) / hb.c i)) := by
  let res_R : ℕ → ℕ := fun r =>
    let e := hb.e_r r
    let M := r ^ (e + 1)
    let w := (hb.D (hb.b_r r) - hb.D (hb.a_r r)) / r ^ e
    let u := if r ∣ 1 + w then 2 else 1
    (M - hb.D (hb.a_r r) % M + u * r ^ e) % M
  let res_fr : ℕ → ℕ := fun v =>
    let ell := hb.ellOfNat v
    let M := v ^ ell
    (M - hb.D (hb.ownerOf v) % M + v ^ (ell - 1)) % M
  let resFn : ℕ → ℕ := fun p =>
    if p = 2 then 2 ^ (2 * K)
    else if p ∈ hb.pd.pairedSet then p ^ (K - 1)
    else if p ∈ hb.R_K then res_R p
    else if p ∈ hb.freshSet then res_fr p
    else 0
  let modFn : ℕ → ℕ := fun p => p ^ hb.e_Q p
  have hmod_ne : ∀ p ∈ hb.S_all, modFn p ≠ 0 := fun p hp =>
    (pow_pos (hb.S_all_prime hp).pos _).ne'
  have hmod_pair : Set.Pairwise (hb.S_all : Set ℕ) (Function.onFun Nat.Coprime modFn) := by
    intro p hp q hq hpq
    dsimp only [Function.onFun, modFn]
    have hcop := (Nat.coprime_primes (hb.S_all_prime hp) (hb.S_all_prime hq)).mpr hpq
    exact Nat.Coprime.pow _ _ hcop
  let crt := Nat.chineseRemainderOfFinset resFn modFn hb.S_all hmod_ne hmod_pair
  have hcrt_lt : crt.1 < hb.Q :=
    Nat.chineseRemainderOfFinset_lt_prod (a := resFn) (s := modFn) hmod_ne hmod_pair
  let n0 := crt.1 + hb.Q
  have hQ_dvd : ∀ p ∈ hb.S_all, modFn p ∣ hb.Q := fun p hp =>
    Finset.dvd_prod_of_mem modFn hp
  have hn0_mod : ∀ p ∈ hb.S_all, n0 ≡ resFn p [MOD modFn p] := by
    intro p hp
    have h0 : hb.Q ≡ 0 [MOD modFn p] := Nat.modEq_zero_iff_dvd.mpr (hQ_dvd p hp)
    have h1 : n0 ≡ crt.1 [MOD modFn p] := by
      simpa [n0] using Nat.ModEq.add_left crt.1 h0
    exact h1.trans (crt.2 p hp)
  have hfac_n0D : ∀ (i : Fin K) (p : ℕ), p ∈ hb.S_all →
      (n0 + hb.D i).factorization p = hb.e_c i p := by
      intro i p hp
      have hp_prime := hb.S_all_prime hp
      have hpos : 0 < n0 + hb.D i := by have := hb.Q_pos; omega
      have hS := hp
      simp only [HBPreData.S_all, Finset.mem_union] at hS
      rcases hS with (hp_pd | hp_R) | hp_fr
      · have heQ : modFn p = p ^ PairedData.pairedExp K p := by
          simp [modFn, HBPreData.e_Q, hp_pd]
        by_cases hp2 : p = 2
        · subst hp2
          have hres : resFn 2 = 2 ^ (2 * K) := by simp [resFn]
          have hn0_2 : n0 ≡ 2 ^ (2 * K) [MOD 2 ^ (2 * K + 1)] := by
            have := hn0_mod 2 hp
            simpa [modFn, HBPreData.e_Q, hp_pd, PairedData.pairedExp, hres] using this
          have hD_mod2 := hb.hD_mod i 2 hp_pd
          simp only [PairedData.pairedExp, PairedData.targetRes, ↓reduceIte] at hD_mod2
          by_cases hi : i.val = K - 1
          · have h2_dvd : 2 ^ (2 * K + 1) ∣ hb.D i := by
              rw [if_pos hi] at hD_mod2
              exact (hD_mod2.symm.dvd_iff (dvd_refl _)).mp (dvd_zero _)
            have hfac := factorization_add_of_modEq_prime_pow Nat.prime_two
              (by omega : 2 * K < 2 * K + 1) (by omega) h2_dvd hn0_2
            have hec : hb.e_c i 2 = 2 * K := by simp [HBPreData.e_c]; omega
            rw [add_comm] at hfac
            rw [hfac, hec]
          · have h2_dvd : 2 ^ (2 * (i.val + 1) + 1) ∣ n0 := by
              have hk : 2 ^ (2 * (i.val + 1) + 1) ∣ 2 ^ (2 * K + 1) :=
                Nat.pow_dvd_pow 2 (by omega)
              have h2r : 2 ^ (2 * (i.val + 1) + 1) ∣ 2 ^ (2 * K) :=
                Nat.pow_dvd_pow 2 (by omega)
              exact (hn0_2.symm.dvd_iff hk).mp h2r
            have hDi_mod : hb.D i ≡ 2 ^ (2 * (i.val + 1)) [MOD 2 ^ (2 * K + 1)] := by
              simpa [hi] using hD_mod2
            have hfac := factorization_add_of_modEq_prime_pow Nat.prime_two
              (by omega : 2 * (i.val + 1) < 2 * K + 1) hpos h2_dvd hDi_mod
            have hec : hb.e_c i 2 = 2 * (i.val + 1) := by simp [HBPreData.e_c]
            rw [hfac, hec]
        · have hres : resFn p = p ^ (K - 1) := by simp [resFn, hp2, hp_pd]
          have hn0_p : n0 ≡ p ^ (K - 1) [MOD p ^ K] := by
            have := hn0_mod p hp
            simpa [modFn, HBPreData.e_Q, hp_pd, PairedData.pairedExp, hp2, hres] using this
          have hD_modp := hb.hD_mod i p hp_pd
          simp only [PairedData.pairedExp, hp2, ↓reduceIte] at hD_modp
          by_cases hp3q : p = 3 ∨ p ∈ hb.pd.qs
          · simp only [PairedData.targetRes, if_neg hp2, if_pos hp3q] at hD_modp
            by_cases hi0 : i.val = 0
            · have hp_dvd : p ^ (K - 1 + 1) ∣ hb.D i := by
                rw [if_pos hi0] at hD_modp
                have hk_eq : K - 1 + 1 = K := by omega
                rw [hk_eq]
                exact (hD_modp.symm.dvd_iff (dvd_refl _)).mp (dvd_zero _)
              have hfac := factorization_add_of_modEq_prime_pow hp_prime
                (by omega : K - 1 < K) (by omega) hp_dvd hn0_p
              have hec : hb.e_c i p = K - 1 := by
                simp [HBPreData.e_c, hp2, hp3q, hi0]
              rw [add_comm] at hfac
              rw [hfac, hec]
            · have hp_dvd : p ^ (K - 1 - i.val + 1) ∣ n0 := by
                have hk1 : p ^ (K - 1 - i.val + 1) ∣ p ^ K := Nat.pow_dvd_pow p (by omega)
                have hk2 : p ^ (K - 1 - i.val + 1) ∣ p ^ (K - 1) := Nat.pow_dvd_pow p (by omega)
                exact (hn0_p.symm.dvd_iff hk1).mp hk2
              have hDi_mod : hb.D i ≡ p ^ (K - 1 - i.val) [MOD p ^ K] := by
                simpa [hi0] using hD_modp
              have hfac := factorization_add_of_modEq_prime_pow hp_prime
                (by omega : K - 1 - i.val < K) hpos hp_dvd hDi_mod
              have hec : hb.e_c i p = K - 1 - i.val := by
                simp [HBPreData.e_c, hp2, hp3q]
              rw [hfac, hec]
          · have hsm : p ∈ hb.pd.smallOdd := by
              have hm := hp_pd
              simp only [PairedData.pairedSet, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton] at hm
              rcases hm with ((rfl | rfl) | h) | h
              · exact False.elim (hp2 rfl)
              · exact False.elim (hp3q (Or.inl rfl))
              · exact h
              · exact False.elim (hp3q (Or.inr h))
            simp only [PairedData.targetRes, if_neg hp2, if_neg hp3q] at hD_modp
            by_cases hi : i.val = K - 1
            · have hp_dvd : p ^ (K - 1 + 1) ∣ hb.D i := by
                rw [if_pos hi] at hD_modp
                have hk_eq : K - 1 + 1 = K := by omega
                rw [hk_eq]
                exact (hD_modp.symm.dvd_iff (dvd_refl _)).mp (dvd_zero _)
              have hfac := factorization_add_of_modEq_prime_pow hp_prime
                (by omega : K - 1 < K) (by omega) hp_dvd hn0_p
              have hec : hb.e_c i p = K - 1 := by
                simp [HBPreData.e_c, hp2, hp3q, hsm, hi]
              rw [add_comm] at hfac
              rw [hfac, hec]
            · have hp_dvd : p ^ (i.val + 1) ∣ n0 := by
                have hk1 : p ^ (i.val + 1) ∣ p ^ K := Nat.pow_dvd_pow p (by omega)
                have hk2 : p ^ (i.val + 1) ∣ p ^ (K - 1) := Nat.pow_dvd_pow p (by omega)
                exact (hn0_p.symm.dvd_iff hk1).mp hk2
              have hDi_mod : hb.D i ≡ p ^ i.val [MOD p ^ K] := by
                simpa [hi] using hD_modp
              have hfac := factorization_add_of_modEq_prime_pow hp_prime
                (by omega : i.val < K) hpos hp_dvd hDi_mod
              have hec : hb.e_c i p = i.val := by
                simp [HBPreData.e_c, hp2, hp3q, hsm]
              rw [hfac, hec]
      · have hnot_pd : p ∉ hb.pd.pairedSet := hb.hR_not_pd p hp_R
        have hnot2 : p ≠ 2 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hnot3 : p ≠ 3 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hnot_q : p ∉ hb.pd.qs := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hnot_sm : p ∉ hb.pd.smallOdd := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hp_gt_K : K < p := hb.pd.gt_K_of_not_mem hp_prime hnot_pd
        let e := hb.e_r p
        let M := p ^ (e + 1)
        let a := hb.a_r p
        let b := hb.b_r p
        let w := (hb.D b - hb.D a) / p ^ e
        let u := if p ∣ 1 + w then 2 else 1
        have hM_pos : 0 < M := pow_pos hp_prime.pos _
        have hpe_dvd : p ^ e ∣ hb.D b - hb.D a := by
          have hdiff_ne : hb.D b - hb.D a ≠ 0 := by
            have := hb.hD_mono a b (hb.ha_lt_b p hp_R); omega
          have he_eq : e = (hb.D b - hb.D a).factorization p := hb.he_r p hp_R
          exact (hp_prime.pow_dvd_iff_le_factorization hdiff_ne).mpr he_eq.le
        have hdiff_eq : hb.D b - hb.D a = w * p ^ e := (Nat.div_mul_cancel hpe_dvd).symm
        have hw_not_dvd : ¬ p ∣ w := by
          intro hpw
          have hdvd1 : p ^ (e + 1) ∣ hb.D b - hb.D a := by
            rw [hdiff_eq, pow_succ']
            rcases hpw with ⟨t, ht⟩
            exact ⟨t, by rw [ht]; ring⟩
          have hdiff_ne : hb.D b - hb.D a ≠ 0 := by
            have := hb.hD_mono a b (hb.ha_lt_b p hp_R); omega
          have hle := (hp_prime.pow_dvd_iff_le_factorization hdiff_ne).mp hdvd1
          have he_eq : e = (hb.D b - hb.D a).factorization p := hb.he_r p hp_R
          omega
        have hu_not_dvd : ¬ p ∣ u := by
          dsimp only [u]
          split_ifs
          · intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega
          · exact hp_prime.not_dvd_one
        have huw_not_dvd : ¬ p ∣ u + w := by
          dsimp only [u]
          split_ifs with h1w
          · intro hd
            have h1 : p ∣ (2 + w) - (1 + w) := Nat.dvd_sub hd h1w
            have h2 : (2 + w) - (1 + w) = 1 := by omega
            exact hp_prime.not_dvd_one (h2 ▸ h1)
          · simpa using h1w
        have hn0_R : n0 ≡ res_R p [MOD M] := by
          have := hn0_mod p hp
          simpa [modFn, HBPreData.e_Q, hnot_pd, hp_R, resFn, hnot2] using this
        have hn0_Da : n0 + hb.D a ≡ u * p ^ e [MOD M] := by
          have h1 : n0 + hb.D a ≡ res_R p + hb.D a [MOD M] := hn0_R.add_right (hb.D a)
          have hmod_res : res_R p ≡ (M - hb.D a % M + u * p ^ e) [MOD M] :=
            Nat.mod_modEq _ M
          have hsum_dvd : M ∣ (M - hb.D a % M) + hb.D a := by
            have hlt : hb.D a % M < M := Nat.mod_lt _ hM_pos
            have hdm : hb.D a = hb.D a / M * M + hb.D a % M := by
              have := Nat.div_add_mod (hb.D a) M
              rw [mul_comm] at this
              exact this.symm
            have hm1 : (hb.D a / M + 1) * M = hb.D a / M * M + M := by ring
            have heq : (M - hb.D a % M) + hb.D a = (hb.D a / M + 1) * M := by omega
            rw [heq]
            exact dvd_mul_left M _
          have h0 : (M - hb.D a % M) + hb.D a ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hsum_dvd
          have h2 : (M - hb.D a % M + u * p ^ e) + hb.D a ≡ u * p ^ e [MOD M] := by
            have heq : (M - hb.D a % M + u * p ^ e) + hb.D a =
                ((M - hb.D a % M) + hb.D a) + u * p ^ e := by ring
            rw [heq]
            simpa using h0.add_right (u * p ^ e)
          exact h1.trans ((hmod_res.add_right (hb.D a)).trans h2)
        by_cases hia : i = a
        · subst hia
          have hfac := factorization_eq_of_modEq_prime_pow hp_prime (Nat.lt_succ_self e)
            hpos.ne' hn0_Da hu_not_dvd
          have hec : hb.e_c a p = e := by
            simp [HBPreData.e_c, hnot2, hnot3, hnot_q, hnot_sm, hp_R, e, a]
          rw [hfac, hec]
        · by_cases hib : i = b
          · subst hib
            have hDb : n0 + hb.D b = (n0 + hb.D a) + (hb.D b - hb.D a) := by
              have := hb.hD_mono a b (hb.ha_lt_b p hp_R); omega
            have hn0_Db : n0 + hb.D b ≡ (u + w) * p ^ e [MOD M] := by
              rw [hDb, hdiff_eq, add_mul]
              exact hn0_Da.add_right (w * p ^ e)
            have hfac := factorization_eq_of_modEq_prime_pow hp_prime (Nat.lt_succ_self e)
              hpos.ne' hn0_Db huw_not_dvd
            have hec : hb.e_c b p = e := by
              simp [HBPreData.e_c, hnot2, hnot3, hnot_q, hnot_sm, hp_R, e, b]
            rw [hfac, hec]
          · have hec : hb.e_c i p = 0 := by
              simp [HBPreData.e_c, hnot2, hnot3, hnot_q, hnot_sm, hp_R, hia, hib, a, b]
            rw [hec]
            refine Nat.factorization_eq_zero_of_not_dvd ?_
            intro hp_div
            have hp_Da : p ∣ n0 + hb.D a := by
              have he_pos : 1 ≤ e := hb.he_r_pos p hp_R
              have hp_pe : p ∣ p ^ e := dvd_pow_self p (by omega)
              have hp_M : p ∣ M := dvd_pow_self p (by omega)
              exact (hn0_Da.symm.dvd_iff hp_M).mp (dvd_mul_of_dvd_right hp_pe u)
            rcases lt_trichotomy i a with hlt | rfl | hgt
            · have hDa_lt : hb.D i < hb.D a := hb.hD_mono i a hlt
              have heq : (n0 + hb.D i) + (hb.D a - hb.D i) = n0 + hb.D a := by omega
              have hdvd_diff : p ∣ hb.D a - hb.D i := (Nat.dvd_add_right hp_div).mp (heq ▸ hp_Da)
              have huq := hb.hr_uniq p hp_R i a hlt hdvd_diff
              exact absurd huq.2 (ne_of_lt (hb.ha_lt_b p hp_R))
            · exact hia rfl
            · have hDa_lt : hb.D a < hb.D i := hb.hD_mono a i hgt
              have heq : (n0 + hb.D a) + (hb.D i - hb.D a) = n0 + hb.D i := by omega
              have hdvd_diff : p ∣ hb.D i - hb.D a := (Nat.dvd_add_right hp_Da).mp (heq ▸ hp_div)
              have huq := hb.hr_uniq p hp_R a i hgt hdvd_diff
              exact hib huq.2
      · have hnot_pdR : p ∉ hb.pd.pairedSet ∪ hb.R_K :=
          Finset.disjoint_right.mp hb.disj_pdR_fresh hp_fr
        have hnot_pd : p ∉ hb.pd.pairedSet := fun h => hnot_pdR (Finset.mem_union_left _ h)
        have hnot_R : p ∉ hb.R_K := fun h => hnot_pdR (Finset.mem_union_right _ h)
        have hnot2 : p ≠ 2 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hnot3 : p ≠ 3 := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hnot_q : p ∉ hb.pd.qs := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        have hnot_sm : p ∉ hb.pd.smallOdd := fun h => hnot_pd (by simp [PairedData.pairedSet, h])
        let ell := hb.ellOfNat p
        let M := p ^ ell
        let i0 := hb.ownerOf p
        have hell2 : 2 ≤ ell := (hb.ellOfNat_prime hp_fr).two_le
        have hM_pos : 0 < M := pow_pos hp_prime.pos _
        have hn0_fr : n0 ≡ res_fr p [MOD M] := by
          have := hn0_mod p hp
          simpa [modFn, HBPreData.e_Q, hnot_pd, hnot_R, hp_fr, resFn, hnot2] using this
        have hn0_Di0 : n0 + hb.D i0 ≡ 1 * p ^ (ell - 1) [MOD M] := by
          have h1 : n0 + hb.D i0 ≡ res_fr p + hb.D i0 [MOD M] := hn0_fr.add_right (hb.D i0)
          have hmod_res : res_fr p ≡ (M - hb.D i0 % M + p ^ (ell - 1)) [MOD M] :=
            Nat.mod_modEq _ M
          have hsum_dvd : M ∣ (M - hb.D i0 % M) + hb.D i0 := by
            have hlt : hb.D i0 % M < M := Nat.mod_lt _ hM_pos
            have hdm : hb.D i0 = hb.D i0 / M * M + hb.D i0 % M := by
              have := Nat.div_add_mod (hb.D i0) M
              rw [mul_comm] at this
              exact this.symm
            have hm1 : (hb.D i0 / M + 1) * M = hb.D i0 / M * M + M := by ring
            have heq : (M - hb.D i0 % M) + hb.D i0 = (hb.D i0 / M + 1) * M := by omega
            rw [heq]
            exact dvd_mul_left M _
          have h0 : (M - hb.D i0 % M) + hb.D i0 ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr hsum_dvd
          have h2 : (M - hb.D i0 % M + p ^ (ell - 1)) + hb.D i0 ≡ 1 * p ^ (ell - 1) [MOD M] := by
            have heq : (M - hb.D i0 % M + p ^ (ell - 1)) + hb.D i0 =
                ((M - hb.D i0 % M) + hb.D i0) + p ^ (ell - 1) := by ring
            rw [heq, one_mul]
            simpa using h0.add_right (p ^ (ell - 1))
          exact h1.trans ((hmod_res.add_right (hb.D i0)).trans h2)
        by_cases hi0 : i = i0
        · subst hi0
          have hfac := factorization_eq_of_modEq_prime_pow hp_prime (by omega : ell - 1 < ell)
            hpos.ne' hn0_Di0 hp_prime.not_dvd_one
          have hec : hb.e_c i0 p = ell - 1 := by
            simp [HBPreData.e_c, hnot2, hnot3, hnot_q, hnot_sm, hnot_R, hp_fr, i0, ell]
          rw [hfac, hec]
        · have hec : hb.e_c i p = 0 := by
            simp [HBPreData.e_c, hnot2, hnot3, hnot_q, hnot_sm, hnot_R, hp_fr, hi0, i0]
          rw [hec]
          refine Nat.factorization_eq_zero_of_not_dvd ?_
          intro hp_div
          have hp_Di0 : p ∣ n0 + hb.D i0 := by
            have hp_pe : p ∣ p ^ (ell - 1) := dvd_pow_self p (by omega)
            have hp_M : p ∣ M := dvd_pow_self p (by omega)
            exact (hn0_Di0.symm.dvd_iff hp_M).mp (by simpa using hp_pe)
          have hp_gt : hb.D ⟨K - 1, by omega⟩ + hb.pd.P0 < p := hb.fresh_gt hp_fr
          have hDi_le : hb.D i ≤ hb.D ⟨K - 1, by omega⟩ := by
            rcases eq_or_lt_of_le (show i.val ≤ K - 1 by omega) with heq | hlt
            · rw [show i = ⟨K - 1, by omega⟩ from Fin.ext heq]
            · exact le_of_lt (hb.hD_mono i ⟨K - 1, by omega⟩ hlt)
          have hDi0_le : hb.D i0 ≤ hb.D ⟨K - 1, by omega⟩ := by
            rcases eq_or_lt_of_le (show i0.val ≤ K - 1 by omega) with heq | hlt
            · rw [show i0 = ⟨K - 1, by omega⟩ from Fin.ext heq]
            · exact le_of_lt (hb.hD_mono i0 ⟨K - 1, by omega⟩ hlt)
          rcases lt_trichotomy i i0 with hlt | rfl | hgt
          · have hDlt : hb.D i < hb.D i0 := hb.hD_mono i i0 hlt
            have heq : (n0 + hb.D i) + (hb.D i0 - hb.D i) = n0 + hb.D i0 := by omega
            have hdvd_diff : p ∣ hb.D i0 - hb.D i := (Nat.dvd_add_right hp_div).mp (heq ▸ hp_Di0)
            have hle := Nat.le_of_dvd (by omega) hdvd_diff
            omega
          · exact hi0 rfl
          · have hDlt : hb.D i0 < hb.D i := hb.hD_mono i0 i hgt
            have heq : (n0 + hb.D i0) + (hb.D i - hb.D i0) = n0 + hb.D i := by omega
            have hdvd_diff : p ∣ hb.D i - hb.D i0 := (Nat.dvd_add_right hp_Di0).mp (heq ▸ hp_div)
            have hle := Nat.le_of_dvd (by omega) hdvd_diff
            omega
  have hc_dvd : ∀ i : Fin K, hb.c i ∣ n0 + hb.D i := by
    intro i
    refine prod_prime_pow_dvd_of_forall_dvd hb.S_all (n0 + hb.D i)
      (fun _ hp => hb.S_all_prime hp) (hb.e_c i) fun p hp => ?_
    have hpos : n0 + hb.D i ≠ 0 := by have := hb.Q_pos; omega
    exact ((hb.S_all_prime hp).pow_dvd_iff_le_factorization hpos).mpr (by rw [hfac_n0D i p hp])
  refine ⟨n0, ?_, ?_, hc_dvd, ?_⟩
  · have := hb.Q_pos; omega
  · omega
  · intro i
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hgcd_pos : 0 < Nat.gcd hb.Q ((n0 + hb.D i) / hb.c i) :=
      Nat.gcd_pos_of_pos_left _ hb.Q_pos
    have hgt1 : 1 < Nat.gcd hb.Q ((n0 + hb.D i) / hb.c i) := by omega
    rcases Nat.exists_prime_and_dvd hgt1.ne' with ⟨p, hp_prime, hp_gcd⟩
    have hp_Q : p ∣ hb.Q := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
    have hp_B : p ∣ (n0 + hb.D i) / hb.c i := dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
    have hp_S : p ∈ hb.S_all := (hb.prime_dvd_Q_iff hp_prime).mp hp_Q
    have hmul_B : hb.c i * ((n0 + hb.D i) / hb.c i) = n0 + hb.D i :=
      Nat.mul_div_cancel' (hc_dvd i)
    have hpe1 : p ^ (hb.e_c i p + 1) ∣ n0 + hb.D i := by
      rw [← hmul_B, pow_succ]
      have hpe : p ^ hb.e_c i p ∣ hb.c i := Finset.dvd_prod_of_mem _ hp_S
      exact mul_dvd_mul hpe hp_B
    have hpos : n0 + hb.D i ≠ 0 := by have := hb.Q_pos; omega
    have hle := (hp_prime.pow_dvd_iff_le_factorization hpos).mp hpe1
    have hfac := hfac_n0D i p hp_S
    omega

lemma HBPreData.reduction_lemma (hb : HBPreData K hK) (n0 : ℕ)
    (hc_dvd : ∀ i : Fin K, hb.c i ∣ n0 + hb.D i)
    (hcop_Q : ∀ i : Fin K, Nat.Coprime hb.Q ((n0 + hb.D i) / hb.c i))
    {i j : Fin K} (hij : i < j) {t : ℕ} (ht : 1 ≤ t)
    (heq_tau : (hb.A i * t + (n0 + hb.D i) / hb.c i).divisors.card =
      (hb.A j * t + (n0 + hb.D j) / hb.c j).divisors.card) :
    ∃ n : ℕ, t < n ∧ 2 ≤ n ∧ (n + 1).divisors.card = (n - 1).divisors.card := by
  let Bi := (n0 + hb.D i) / hb.c i
  let Bj := (n0 + hb.D j) / hb.c j
  let Li := hb.A i * t + Bi
  let Lj := hb.A j * t + Bj
  have hdvd_ij := hb.c_div_d_ij_eq hij
  let m := (hb.c i / hb.d_ij i j) * Li
  have hm_pos : 1 ≤ m := by
    have h1 : 1 ≤ hb.c i / hb.d_ij i j := by
      have hd_pos := hb.d_ij_pos hij
      have hle : hb.d_ij i j ≤ hb.c i := Nat.le_of_dvd (hb.c_pos i) hdvd_ij.1
      exact Nat.div_pos hle hd_pos
    have hAi_pos : 1 ≤ hb.A i := Nat.one_le_of_lt (Nat.pos_of_ne_zero fun h => by
      have := hb.c_mul_A i; rw [h, mul_zero] at this; exact hb.Q_pos.ne' this.symm)
    have hLi_pos : 1 ≤ Li := by dsimp only [Li]; nlinarith
    exact Nat.mul_pos h1 hLi_pos
  have hm2_eq : m + 2 = (hb.c j / hb.d_ij i j) * Lj := by
    have hd_pos := hb.d_ij_pos hij
    refine Nat.eq_of_mul_eq_mul_left hd_pos ?_
    have hci_mul : hb.d_ij i j * (hb.c i / hb.d_ij i j) = hb.c i := Nat.mul_div_cancel' hdvd_ij.1
    have hcj_mul : hb.d_ij i j * (hb.c j / hb.d_ij i j) = hb.c j := Nat.mul_div_cancel' hdvd_ij.2.1
    have hLi_mul : hb.c i * Li = hb.Q * t + n0 + hb.D i := by
      dsimp only [Li, Bi]
      rw [mul_add, ← mul_assoc, hb.c_mul_A i, Nat.mul_div_cancel' (hc_dvd i)]
      ring
    have hLj_mul : hb.c j * Lj = hb.Q * t + n0 + hb.D j := by
      dsimp only [Lj, Bj]
      rw [mul_add, ← mul_assoc, hb.c_mul_A j, Nat.mul_div_cancel' (hc_dvd j)]
      ring
    have h2d : hb.d_ij i j * 2 = hb.D j - hb.D i := by rw [mul_comm, hb.two_mul_d_ij hij]
    have hDlt : hb.D i ≤ hb.D j := le_of_lt (hb.hD_mono i j hij)
    calc
      hb.d_ij i j * (m + 2)
        = (hb.d_ij i j * (hb.c i / hb.d_ij i j)) * Li + hb.d_ij i j * 2 := by
          dsimp only [m]; ring
      _ = hb.c i * Li + (hb.D j - hb.D i) := by rw [hci_mul, h2d]
      _ = (hb.Q * t + n0 + hb.D i) + (hb.D j - hb.D i) := by rw [hLi_mul]
      _ = hb.Q * t + n0 + hb.D j := by omega
      _ = hb.c j * Lj := hLj_mul.symm
      _ = (hb.d_ij i j * (hb.c j / hb.d_ij i j)) * Lj := by rw [hcj_mul]
      _ = hb.d_ij i j * ((hb.c j / hb.d_ij i j) * Lj) := by ring
  have hcop_div : ∀ (k : Fin K) (d : ℕ), d ∣ hb.Q →
      Nat.Coprime d (hb.A k * t + (n0 + hb.D k) / hb.c k) := by
    intro k d hd
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hA_pos : 1 ≤ hb.A k := Nat.one_le_of_lt (Nat.pos_of_ne_zero fun h => by
      have := hb.c_mul_A k; rw [h, mul_zero] at this; exact hb.Q_pos.ne' this.symm)
    have hAt : t ≤ hb.A k * t := Nat.le_mul_of_pos_left t hA_pos
    have hLk_pos : 1 ≤ hb.A k * t + (n0 + hb.D k) / hb.c k :=
      le_trans ht (le_trans hAt (Nat.le_add_right _ _))
    have hgcd_pos : 0 < Nat.gcd d (hb.A k * t + (n0 + hb.D k) / hb.c k) :=
      Nat.gcd_pos_of_pos_right _ hLk_pos
    have hgt1 : 1 < Nat.gcd d (hb.A k * t + (n0 + hb.D k) / hb.c k) := by omega
    rcases Nat.exists_prime_and_dvd hgt1.ne' with ⟨p, hp_prime, hp_gcd⟩
    have hp_d : p ∣ d := dvd_trans hp_gcd (Nat.gcd_dvd_left _ _)
    have hp_Q : p ∣ hb.Q := dvd_trans hp_d hd
    have hp_S : p ∈ hb.S_all := (hb.prime_dvd_Q_iff hp_prime).mp hp_Q
    have hp_A : p ∣ hb.A k := (hb.prime_dvd_A_iff k hp_prime).mpr hp_S
    have hp_L : p ∣ hb.A k * t + (n0 + hb.D k) / hb.c k :=
      dvd_trans hp_gcd (Nat.gcd_dvd_right _ _)
    have hp_B : p ∣ (n0 + hb.D k) / hb.c k :=
      (Nat.dvd_add_right (dvd_mul_of_dvd_left hp_A t)).mp hp_L
    exact hp_prime.not_dvd_one ((hcop_Q k) ▸ Nat.dvd_gcd hp_Q hp_B)
  have hcop_i : Nat.Coprime (hb.c i / hb.d_ij i j) Li :=
    hcop_div i _ (dvd_trans (Nat.div_dvd_of_dvd hdvd_ij.1) ⟨hb.A i, (hb.c_mul_A i).symm⟩)
  have hcop_j : Nat.Coprime (hb.c j / hb.d_ij i j) Lj :=
    hcop_div j _ (dvd_trans (Nat.div_dvd_of_dvd hdvd_ij.2.1) ⟨hb.A j, (hb.c_mul_A j).symm⟩)
  have hm_tau : m.divisors.card = (m + 2).divisors.card := by
    calc
      m.divisors.card
        = (hb.c i / hb.d_ij i j).divisors.card * Li.divisors.card := hcop_i.card_divisors_mul
      _ = (hb.c j / hb.d_ij i j).divisors.card * Lj.divisors.card := by
          rw [hb.card_divisors_c_div_d_ij hij, heq_tau]
      _ = ((hb.c j / hb.d_ij i j) * Lj).divisors.card := hcop_j.card_divisors_mul.symm
      _ = (m + 2).divisors.card := by rw [hm2_eq]
  have ht_lt : t < m + 1 := by
    have h1 : 1 ≤ hb.c i / hb.d_ij i j :=
      Nat.div_pos (Nat.le_of_dvd (hb.c_pos i) hdvd_ij.1) (hb.d_ij_pos hij)
    have hAi_pos : 1 ≤ hb.A i := Nat.one_le_of_lt (Nat.pos_of_ne_zero fun h => by
      have := hb.c_mul_A i; rw [h, mul_zero] at this; exact hb.Q_pos.ne' this.symm)
    have hLi_le : Li ≤ m := Nat.le_mul_of_pos_left Li h1
    have hBi_pos : 1 ≤ Bi := Nat.div_pos (Nat.le_of_dvd (by have := hb.hD_pos i; omega) (hc_dvd i))
      (hb.c_pos i)
    have ht_le : t ≤ hb.A i * t := Nat.le_mul_of_pos_left t hAi_pos
    have ht_lt_Li : t < Li := by dsimp only [Li]; omega
    have hm_eq : m = (hb.c i / hb.d_ij i j) * Li := rfl
    have hLi_le : Li ≤ m := Nat.le_mul_of_pos_left Li h1
    omega
  refine ⟨m + 1, ht_lt, by omega, ?_⟩
  simpa [Nat.add_sub_cancel] using hm_tau.symm

lemma HBPreData.Q_le (hb : HBPreData K hK) :
    let E_D := (2 * K ^ 2) ^ K * (4 * K ^ 3)
    hb.Q ≤ 2 ^ (5 * K ^ 8 * E_D ^ 3) := by
  intro E_D
  have hED_pos : 1 ≤ E_D := by
    have h1 : 1 ≤ (2 * K ^ 2) ^ K := Nat.one_le_pow _ _ (by positivity)
    have h2 : 1 ≤ 4 * K ^ 3 := by nlinarith
    exact Nat.mul_pos h1 h2
  have hD_max : hb.D ⟨K - 1, by omega⟩ ≤ 2 ^ E_D := by
    have h := hb.hD_le ⟨K - 1, by omega⟩
    have hk : K - 1 + 1 = K := by omega
    simpa [hk] using h
  have hD_all : ∀ i : Fin K, hb.D i ≤ 2 ^ E_D := by
    intro i
    rcases eq_or_lt_of_le (show i.val ≤ K - 1 by omega) with heq | hlt
    · rw [show i = ⟨K - 1, by omega⟩ from Fin.ext heq]; exact hD_max
    · exact le_trans (le_of_lt (hb.hD_mono i ⟨K - 1, by omega⟩ hlt)) hD_max
  let pairFinset : Finset (Fin K × Fin K) := Finset.univ.filter (fun ab => ab.1 < ab.2)
  let prodDiffs : ℕ := ∏ ab ∈ pairFinset, (hb.D ab.2 - hb.D ab.1)
  have hprod_pos : 0 < prodDiffs := Finset.prod_pos fun ab hab => by
    have := hb.hD_mono ab.1 ab.2 (Finset.mem_filter.mp hab).2; omega
  have hpair_card : pairFinset.card ≤ K ^ 2 := by
    calc
      pairFinset.card ≤ (Finset.univ : Finset (Fin K × Fin K)).card := Finset.card_filter_le _ _
      _ = K * K := by simp [Fintype.card_prod]
      _ = K ^ 2 := by ring
  have hprod_le : prodDiffs ≤ 2 ^ (K ^ 2 * E_D) := by
    calc
      prodDiffs ≤ ∏ _ab ∈ pairFinset, 2 ^ E_D := by
        refine Finset.prod_le_prod' fun ab _ => ?_
        exact le_trans (Nat.sub_le _ _) (hD_all ab.2)
      _ = (2 ^ E_D) ^ pairFinset.card := by simp
      _ ≤ (2 ^ E_D) ^ (K ^ 2) := Nat.pow_le_pow_right (by norm_num) hpair_card
      _ = 2 ^ (E_D * K ^ 2) := (pow_mul _ _ _).symm
      _ = 2 ^ (K ^ 2 * E_D) := by ring_nf
  have hR_prod_e_dvd : (∏ r ∈ hb.R_K, r ^ hb.e_r r) ∣ prodDiffs := by
    refine prod_prime_pow_dvd_of_forall_dvd hb.R_K prodDiffs (fun _ hr => hb.hR_prime _ hr)
      hb.e_r fun r hr => ?_
    have hdiff_ne : hb.D (hb.b_r r) - hb.D (hb.a_r r) ≠ 0 := by
      have := hb.hD_mono (hb.a_r r) (hb.b_r r) (hb.ha_lt_b r hr); omega
    have h1 : r ^ hb.e_r r ∣ hb.D (hb.b_r r) - hb.D (hb.a_r r) :=
      ((hb.hR_prime r hr).pow_dvd_iff_le_factorization hdiff_ne).mpr (by rw [hb.he_r r hr])
    have hmem : (hb.a_r r, hb.b_r r) ∈ pairFinset := by
      simp only [pairFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hb.ha_lt_b r hr
    exact dvd_trans h1 (Finset.dvd_prod_of_mem _ hmem)
  have hR_prod_e_le : ∏ r ∈ hb.R_K, r ^ hb.e_r r ≤ 2 ^ (K ^ 2 * E_D) :=
    le_trans (Nat.le_of_dvd hprod_pos hR_prod_e_dvd) hprod_le
  have hR_prod_e1_le : ∏ r ∈ hb.R_K, r ^ (hb.e_r r + 1) ≤ 2 ^ (2 * K ^ 2 * E_D) := by
    calc
      ∏ r ∈ hb.R_K, r ^ (hb.e_r r + 1)
        ≤ ∏ r ∈ hb.R_K, (r ^ hb.e_r r) ^ 2 := by
          refine Finset.prod_le_prod' fun r hr => ?_
          rw [← pow_mul]
          refine Nat.pow_le_pow_right (hb.hR_prime r hr).pos ?_
          have := hb.he_r_pos r hr; omega
      _ = (∏ r ∈ hb.R_K, r ^ hb.e_r r) ^ 2 := by rw [Finset.prod_pow]
      _ ≤ (2 ^ (K ^ 2 * E_D)) ^ 2 := Nat.pow_le_pow_left hR_prod_e_le 2
      _ = 2 ^ (2 * K ^ 2 * E_D) := by rw [← pow_mul]; ring_nf
  have hf_le : ∀ i : Fin K, hb.f i ≤ 2 ^ (K ^ 2 * E_D) := by
    intro i
    have hle1 : hb.f i ≤ ∏ r ∈ hb.R_of i, r ^ hb.e_r r := by
      rw [hb.hf_def i]
      refine Finset.prod_le_prod' fun r hr => ?_
      have hr_R : r ∈ hb.R_K := (Finset.mem_filter.mp (hb.hR_of_def i ▸ hr)).1
      have hr2 : 2 ≤ r := (hb.hR_prime r hr_R).two_le
      have he_le : hb.e_r r + 1 ≤ 2 ^ hb.e_r r := by
        clear * -
        induction hb.e_r r with
        | zero => norm_num
        | succ e ih => rw [pow_succ']; have := Nat.one_le_two_pow (n := e); omega
      exact le_trans he_le (Nat.pow_le_pow_left hr2 _)
    have hsub : hb.R_of i ⊆ hb.R_K := by
      rw [hb.hR_of_def i]; exact Finset.filter_subset _ _
    have hle2 : ∏ r ∈ hb.R_of i, r ^ hb.e_r r ≤ ∏ r ∈ hb.R_K, r ^ hb.e_r r :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub fun r hr _ =>
        Nat.one_le_pow _ _ (hb.hR_prime r hr).pos
    exact le_trans hle1 (le_trans hle2 hR_prod_e_le)
  have hM_le : ∀ i : Fin K, hb.M_bal i ≤ 2 ^ (K ^ 3 * E_D) := by
    intro i
    rw [hb.hM_bal_def i]
    have hc : (Finset.univ.erase i : Finset (Fin K)).card ≤ K := by
      calc
        (Finset.univ.erase i : Finset (Fin K)).card ≤ (Finset.univ : Finset (Fin K)).card :=
          Finset.card_le_card (Finset.erase_subset _ _)
        _ = K := Finset.card_fin K
    calc
      ∏ j ∈ Finset.univ.erase i, hb.f j ≤ ∏ _j ∈ Finset.univ.erase i, 2 ^ (K ^ 2 * E_D) :=
        Finset.prod_le_prod' fun j _ => hf_le j
      _ = (2 ^ (K ^ 2 * E_D)) ^ (Finset.univ.erase i : Finset (Fin K)).card := by simp
      _ ≤ (2 ^ (K ^ 2 * E_D)) ^ K := Nat.pow_le_pow_right (by norm_num) hc
      _ = 2 ^ (K ^ 3 * E_D) := by rw [← pow_mul]; ring_nf
  have hfl_len : ∀ j : Fin K, (hb.M_bal j).primeFactorsList.length ≤ K ^ 3 * E_D := by
    intro j
    have hM_ne : hb.M_bal j ≠ 0 := by
      rw [hb.hM_bal_def j]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => by
        rw [hb.hf_def k]; exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
    have h2_le : 2 ^ (hb.M_bal j).primeFactorsList.length ≤ (hb.M_bal j).primeFactorsList.prod := by
      have htwo_pow_list : ∀ l : List ℕ, (∀ p ∈ l, 2 ≤ p) → 2 ^ l.length ≤ l.prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a l ih =>
          rw [List.length_cons, pow_succ', List.prod_cons]
          have ha2 : 2 ≤ a := hl a (by simp)
          have ihl := ih (fun p hp => hl p (by simp [hp]))
          exact Nat.mul_le_mul ha2 ihl
      exact htwo_pow_list _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
    have hprod_eq : (hb.M_bal j).primeFactorsList.prod = hb.M_bal j :=
      Nat.prod_primeFactorsList hM_ne
    have hpow_le : 2 ^ (hb.M_bal j).primeFactorsList.length ≤ 2 ^ (K ^ 3 * E_D) := by
      calc
        2 ^ (hb.M_bal j).primeFactorsList.length ≤ (hb.M_bal j).primeFactorsList.prod := h2_le
        _ = hb.M_bal j := hprod_eq
        _ ≤ 2 ^ (K ^ 3 * E_D) := hM_le j
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow_le
  have hT_le : hb.T ≤ K ^ 4 * E_D := by
    have hfiber_le : ∀ j : Fin K,
        (Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j)).card ≤ K ^ 3 * E_D := by
      intro j
      have h2_le : 2 ^ (Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j)).card ≤
          ∏ s ∈ Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j), hb.ellOf s := by
        calc
          2 ^ (Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j)).card
            = ∏ _s ∈ Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j), 2 := by
                rw [Finset.prod_const]
          _ ≤ ∏ s ∈ Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j), hb.ellOf s :=
                Finset.prod_le_prod' fun s _ => (hb.hell_prime s).two_le
      rw [hb.hprod_ell j] at h2_le
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (le_trans h2_le (hM_le j))
    have hsum : ∑ j : Fin K, (Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j)).card = hb.T := by
      rw [← Finset.card_biUnion]
      · have : (Finset.univ : Finset (Fin K)).biUnion
            (fun j => Finset.univ.filter (fun s : Fin hb.T => hb.owner s = j)) = Finset.univ := by
          ext s; simp
        rw [this, Finset.card_univ, Fintype.card_fin]
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun s ha hb' =>
          hab ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp hb').2)
    have hle : hb.T ≤ ∑ _j : Fin K, (K ^ 3 * E_D) := by
      rw [← hsum]
      exact Finset.sum_le_sum fun j _ => hfiber_le j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
    calc
      hb.T ≤ K * (K ^ 3 * E_D) := hle
      _ = K ^ 4 * E_D := by ring
  have hell_le : ∀ s : Fin hb.T, hb.ellOf s ≤ 2 * E_D := by
    intro s
    have hell_pr : (hb.ellOf s).Prime := hb.hell_prime s
    have hell_dvd : hb.ellOf s ∣ hb.M_bal (hb.owner s) := hb.hell_dvd s
    rw [hb.hM_bal_def] at hell_dvd
    rcases (hell_pr.prime.dvd_finsetProd_iff _).mp hell_dvd with ⟨j, _, hj_dvd⟩
    rw [hb.hf_def j] at hj_dvd
    rcases (hell_pr.prime.dvd_finsetProd_iff _).mp hj_dvd with ⟨r, hr_of, hr_dvd⟩
    have hr_R : r ∈ hb.R_K := (Finset.mem_filter.mp (hb.hR_of_def j ▸ hr_of)).1
    have hdiff_pos : 0 < hb.D (hb.b_r r) - hb.D (hb.a_r r) := by
      have := hb.hD_mono (hb.a_r r) (hb.b_r r) (hb.ha_lt_b r hr_R); omega
    have hr_dvd_diff : r ^ hb.e_r r ∣ hb.D (hb.b_r r) - hb.D (hb.a_r r) :=
      ((hb.hR_prime r hr_R).pow_dvd_iff_le_factorization hdiff_pos.ne').mpr (by rw [hb.he_r r hr_R])
    have hr_le : r ^ hb.e_r r ≤ 2 ^ E_D := by
      have hle_diff : r ^ hb.e_r r ≤ hb.D (hb.b_r r) - hb.D (hb.a_r r) :=
        Nat.le_of_dvd hdiff_pos hr_dvd_diff
      exact le_trans hle_diff (le_trans (Nat.sub_le _ _) (hD_all (hb.b_r r)))
    have he_le : hb.e_r r ≤ E_D := by
      have h2_le : 2 ^ hb.e_r r ≤ r ^ hb.e_r r :=
        Nat.pow_le_pow_left (hb.hR_prime r hr_R).two_le _
      exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (le_trans h2_le hr_le)
    have hell_le1 : hb.ellOf s ≤ hb.e_r r + 1 := Nat.le_of_dvd (Nat.succ_pos _) hr_dvd
    omega
  have hP0_le_ED : hb.pd.P0 ≤ 2 ^ E_D := by
    refine le_trans (hb.pd.P0_le hK) (Nat.pow_le_pow_right (by norm_num) ?_)
    have h1 : 1 ≤ (2 * K ^ 2) ^ K := Nat.one_le_pow _ _ (by positivity)
    exact Nat.le_mul_of_pos_left (4 * K ^ 3) h1
  have hu_le : ∀ s : Fin hb.T, hb.u s ≤ 2 ^ (2 * K ^ 4 * E_D) := by
    intro s
    have hu1 := hb.hu_le s
    have hsum_le : hb.D ⟨K - 1, by omega⟩ + hb.pd.P0 ≤ 2 ^ (E_D + 1) := by
      calc
        hb.D ⟨K - 1, by omega⟩ + hb.pd.P0 ≤ 2 ^ E_D + 2 ^ E_D := Nat.add_le_add hD_max hP0_le_ED
        _ = 2 * 2 ^ E_D := by ring
        _ = 2 ^ (E_D + 1) := (pow_succ' 2 E_D).symm
    have hexp : hb.T + (E_D + 1) ≤ 2 * K ^ 4 * E_D := by
      have hK4 : 2 ≤ K ^ 4 := by
        have : 16 ≤ K ^ 2 := by nlinarith
        nlinarith
      have h1 : E_D + 1 ≤ K ^ 4 * E_D := by
        calc
          E_D + 1 ≤ E_D + E_D := by omega
          _ = 2 * E_D := by ring
          _ ≤ K ^ 4 * E_D := by gcongr
      have hadd : K ^ 4 * E_D + K ^ 4 * E_D = 2 * K ^ 4 * E_D := by ring
      omega
    calc
      hb.u s ≤ 2 ^ hb.T * 2 ^ (E_D + 1) := Nat.mul_le_mul_left _ hsum_le |>.trans' hu1
      _ = 2 ^ (hb.T + (E_D + 1)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (2 * K ^ 4 * E_D) := Nat.pow_le_pow_right (by norm_num) hexp
  have hfr_prod_le : ∏ v ∈ hb.freshSet, v ^ hb.e_Q v ≤ 2 ^ (4 * K ^ 8 * E_D ^ 3) := by
    rw [HBPreData.freshSet, Finset.prod_image (fun s₁ _ s₂ _ h => hb.hu_inj h)]
    have hterm : ∀ s : Fin hb.T, (hb.u s) ^ hb.e_Q (hb.u s) ≤ 2 ^ (4 * K ^ 4 * E_D ^ 2) := by
      intro s
      have hmem : hb.u s ∈ hb.freshSet := Finset.mem_image_of_mem _ (Finset.mem_univ s)
      have hnot_pdR : hb.u s ∉ hb.pd.pairedSet ∪ hb.R_K :=
        Finset.disjoint_right.mp hb.disj_pdR_fresh hmem
      have hnot_pd : hb.u s ∉ hb.pd.pairedSet := fun h => hnot_pdR (Finset.mem_union_left _ h)
      have hnot_R : hb.u s ∉ hb.R_K := fun h => hnot_pdR (Finset.mem_union_right _ h)
      have heq_Q : hb.e_Q (hb.u s) = hb.ellOf s := by
        simp only [HBPreData.e_Q, if_neg hnot_pd, if_neg hnot_R, if_pos hmem, hb.ellOfNat_u]
      rw [heq_Q]
      calc
        (hb.u s) ^ hb.ellOf s
          ≤ (2 ^ (2 * K ^ 4 * E_D)) ^ (2 * E_D) := by
            refine le_trans (Nat.pow_le_pow_left (hu_le s) _) ?_
            exact Nat.pow_le_pow_right (by positivity) (hell_le s)
        _ = 2 ^ (4 * K ^ 4 * E_D ^ 2) := by rw [← pow_mul]; ring_nf
    calc
      ∏ s : Fin hb.T, (hb.u s) ^ hb.e_Q (hb.u s)
        ≤ ∏ _s : Fin hb.T, 2 ^ (4 * K ^ 4 * E_D ^ 2) := Finset.prod_le_prod' fun s _ => hterm s
      _ = (2 ^ (4 * K ^ 4 * E_D ^ 2)) ^ hb.T := by simp
      _ ≤ (2 ^ (4 * K ^ 4 * E_D ^ 2)) ^ (K ^ 4 * E_D) := Nat.pow_le_pow_right (by norm_num) hT_le
      _ = 2 ^ (4 * K ^ 8 * E_D ^ 3) := by rw [← pow_mul]; ring_nf
  have hQ_split : hb.Q =
      hb.pd.P0 * (∏ r ∈ hb.R_K, r ^ (hb.e_r r + 1)) * (∏ v ∈ hb.freshSet, v ^ hb.e_Q v) := by
    rw [HBPreData.Q, HBPreData.S_all, Finset.prod_union hb.disj_pdR_fresh,
      Finset.prod_union hb.disj_pd_R]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun p hp => by simp [HBPreData.e_Q, hp]
    · refine Finset.prod_congr rfl fun r hr => by
        simp [HBPreData.e_Q, hb.hR_not_pd r hr, hr]
  have hexp_Q : 4 * K ^ 3 + 2 * K ^ 2 * E_D + 4 * K ^ 8 * E_D ^ 3 ≤ 5 * K ^ 8 * E_D ^ 3 := by
    have hK2 : 16 ≤ K ^ 2 := by nlinarith
    have hK4 : 256 ≤ K ^ 4 := by nlinarith
    have hK8 : 65536 ≤ K ^ 8 := by nlinarith
    have h1 : 4 * K ^ 3 ≤ K ^ 4 := by nlinarith
    have h2 : K ^ 4 ≤ K ^ 8 := by nlinarith
    have h3 : 2 * K ^ 2 ≤ K ^ 4 := by nlinarith
    have hED2 : E_D ≤ E_D ^ 3 := by
      rw [show E_D ^ 3 = E_D * E_D ^ 2 by ring]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have h4 : 2 * K ^ 2 * E_D ≤ K ^ 4 * E_D ^ 3 := Nat.mul_le_mul h3 hED2
    have h5 : 4 * K ^ 3 + 2 * K ^ 2 * E_D ≤ K ^ 8 * E_D ^ 3 := by
      have hED3 : 1 ≤ E_D ^ 3 := Nat.one_le_pow _ _ hED_pos
      have h1' : 4 * K ^ 3 ≤ K ^ 4 * E_D ^ 3 :=
        le_trans h1 (Nat.le_mul_of_pos_right _ hED3)
      have hB : 2 * K ^ 4 * E_D ^ 3 ≤ K ^ 8 * E_D ^ 3 := by
        have h2K4 : 2 * K ^ 4 ≤ K ^ 8 := by nlinarith
        exact Nat.mul_le_mul_right (E_D ^ 3) h2K4
      have hadd : K ^ 4 * E_D ^ 3 + K ^ 4 * E_D ^ 3 = 2 * K ^ 4 * E_D ^ 3 := by ring
      calc
        4 * K ^ 3 + 2 * K ^ 2 * E_D
          ≤ K ^ 4 * E_D ^ 3 + K ^ 4 * E_D ^ 3 := Nat.add_le_add h1' h4
        _ = 2 * K ^ 4 * E_D ^ 3 := hadd
        _ ≤ K ^ 8 * E_D ^ 3 := hB
    have hadd_Q : K ^ 8 * E_D ^ 3 + 4 * K ^ 8 * E_D ^ 3 = 5 * K ^ 8 * E_D ^ 3 := by ring
    omega
  calc
    hb.Q = hb.pd.P0 * (∏ r ∈ hb.R_K, r ^ (hb.e_r r + 1)) * (∏ v ∈ hb.freshSet, v ^ hb.e_Q v) :=
        hQ_split
    _ ≤ 2 ^ (4 * K ^ 3) * 2 ^ (2 * K ^ 2 * E_D) * 2 ^ (4 * K ^ 8 * E_D ^ 3) := by
        gcongr
        exact hb.pd.P0_le hK
    _ = 2 ^ (4 * K ^ 3 + 2 * K ^ 2 * E_D + 4 * K ^ 8 * E_D ^ 3) := by simp only [← pow_add]
    _ ≤ 2 ^ (5 * K ^ 8 * E_D ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp_Q

lemma exists_HB_forms (r : ℕ) (hr : 4 ≤ r) :
    let K := 2 ^ r
    ∃ (Q M : ℕ) (A B : Fin K → ℕ),
      16 ≤ M ∧ 4 * K ≤ M ∧
      (∀ i : Fin K, 1 ≤ A i ∧ A i ≤ M ∧ 1 ≤ B i ∧ B i ≤ M) ∧
      (∀ i : Fin K, 6 ∣ A i ∧ Nat.Coprime (A i) (B i)) ∧
      (∀ (i : Fin K) (p : ℕ), p.Prime → (p ∣ A i ↔ p ∣ Q)) ∧
      (∀ (i j : Fin K), i < j → ∀ t : ℕ, 1 ≤ t →
        (A i * t + B i).divisors.card = (A j * t + B j).divisors.card →
        ∃ n : ℕ, t < n ∧ 2 ≤ n ∧ (n + 1).divisors.card = (n - 1).divisors.card) ∧
      M ^ 2 < 2 ^ (2 ^ (10 * r * K)) := by
  intro K
  have hK : 4 ≤ K := by
    have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    exact le_trans (by norm_num) this
  let hb := buildHBPreData K hK
  rcases hb.exists_n0 with ⟨n0, hn0_pos, hn0_lt, hc_dvd, hcop_Q⟩
  let M := 4 * (hb.Q + hb.D ⟨K - 1, by omega⟩)
  let A : Fin K → ℕ := hb.A
  let B : Fin K → ℕ := fun i => (n0 + hb.D i) / hb.c i
  have hQ_ge : K ≤ hb.Q := by
    have h2_mem : 2 ∈ hb.S_all := by simp [HBPreData.S_all, PairedData.pairedSet]
    have hdvd : 2 ^ (2 * K + 1) ∣ hb.Q := by
      have h1 : 2 ^ hb.e_Q 2 ∣ hb.Q := Finset.dvd_prod_of_mem _ h2_mem
      simpa [HBPreData.e_Q, PairedData.pairedExp, show 2 ∈ hb.pd.pairedSet by simp [PairedData.pairedSet]] using h1
    have hK_le_pow : K ≤ 2 ^ (2 * K + 1) := by
      have := Nat.lt_pow_self (a := 2) (n := K) (by norm_num)
      exact le_of_lt (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))
    exact le_trans hK_le_pow (Nat.le_of_dvd hb.Q_pos hdvd)
  refine ⟨hb.Q, M, A, B, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hb.hD_pos ⟨K - 1, by omega⟩; dsimp only [M]; omega
  · dsimp only [M]; omega
  · intro i
    have hA_pos : 1 ≤ A i := Nat.one_le_of_lt (Nat.pos_of_ne_zero fun h => by
      have hmul := hb.c_mul_A i; change hb.c i * A i = hb.Q at hmul
      rw [h, mul_zero] at hmul; exact hb.Q_pos.ne' hmul.symm)
    have hA_le : A i ≤ M := by
      have h1 : A i ≤ hb.Q := by
        have hmul := hb.c_mul_A i; change hb.c i * A i = hb.Q at hmul
        have := hb.c_pos i
        nlinarith
      dsimp only [M]; omega
    have hB_pos : 1 ≤ B i := by
      have hc := hb.c_pos i
      have hd := hc_dvd i
      have hle : hb.c i ≤ n0 + hb.D i := Nat.le_of_dvd (by omega) hd
      exact Nat.div_pos hle hc
    have hB_le : B i ≤ M := by
      have h1 : B i ≤ n0 + hb.D i := Nat.div_le_self _ _
      have hDi : hb.D i ≤ hb.D ⟨K - 1, by omega⟩ := by
        rcases eq_or_lt_of_le (show i.val ≤ K - 1 by omega) with heq | hlt
        · rw [show i = ⟨K - 1, by omega⟩ from Fin.ext heq]
        · exact le_of_lt (hb.hD_mono i ⟨K - 1, by omega⟩ hlt)
      dsimp only [M]; omega
    exact ⟨hA_pos, hA_le, hB_pos, hB_le⟩
  · intro i
    refine ⟨hb.six_dvd_A i, ?_⟩
    exact (hcop_Q i).coprime_dvd_left ⟨hb.c i, by rw [mul_comm, hb.c_mul_A i]⟩
  · intro i p hp
    exact (hb.prime_dvd_A_iff i hp).trans (hb.prime_dvd_Q_iff hp).symm
  · intro i j hij t ht heq
    exact hb.reduction_lemma n0 hc_dvd hcop_Q hij ht heq
  · let E_D := (2 * K ^ 2) ^ K * (4 * K ^ 3)
    have hQ_le := hb.Q_le
    dsimp only at hQ_le
    have hED_pos : 1 ≤ E_D :=
      Nat.mul_pos (Nat.one_le_pow _ _ (by positivity)) (Nat.mul_pos (by norm_num) (Nat.one_le_pow _ _ (by positivity)))
    have hD_le : hb.D ⟨K - 1, by omega⟩ ≤ 2 ^ E_D := by
      have h := hb.hD_le ⟨K - 1, by omega⟩
      have hk : K - 1 + 1 = K := by omega
      simpa [hk] using h
    have hED_le_big : E_D ≤ 5 * K ^ 8 * E_D ^ 3 := by
      have h1 : 1 ≤ E_D ^ 2 := Nat.one_le_pow _ _ hED_pos
      have h2 : 1 ≤ 5 * K ^ 8 := by
        have : 1 ≤ K ^ 8 := Nat.one_le_pow _ _ (by positivity)
        omega
      calc
        E_D = 1 * (E_D * 1) := by ring
        _ ≤ (5 * K ^ 8) * (E_D * E_D ^ 2) := by gcongr
        _ = 5 * K ^ 8 * E_D ^ 3 := by ring
    have hM_le : M ≤ 2 ^ (5 * K ^ 8 * E_D ^ 3 + 3) := by
      change hb.Q ≤ 2 ^ (5 * K ^ 8 * E_D ^ 3) at hQ_le
      have h1 : hb.Q + hb.D ⟨K - 1, by omega⟩ ≤ 2 * 2 ^ (5 * K ^ 8 * E_D ^ 3) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hED_le_big
        omega
      calc
        M = 4 * (hb.Q + hb.D ⟨K - 1, by omega⟩) := rfl
        _ ≤ 4 * (2 * 2 ^ (5 * K ^ 8 * E_D ^ 3)) := by gcongr
        _ = 2 ^ 3 * 2 ^ (5 * K ^ 8 * E_D ^ 3) := by ring
        _ = 2 ^ (5 * K ^ 8 * E_D ^ 3 + 3) := by rw [← pow_add]; ring_nf
    have hM2_le : M ^ 2 < 2 ^ (11 * K ^ 8 * E_D ^ 3) := by
      have hexp : 2 * (5 * K ^ 8 * E_D ^ 3 + 3) < 11 * K ^ 8 * E_D ^ 3 := by
        have hK8 : 16 ≤ K ^ 8 := by
          have : 16 ≤ K ^ 2 := by nlinarith
          have : 1 ≤ K ^ 6 := Nat.one_le_pow _ _ (by positivity)
          nlinarith
        have hED3 : 1 ≤ E_D ^ 3 := Nat.one_le_pow _ _ hED_pos
        nlinarith
      calc
        M ^ 2 ≤ (2 ^ (5 * K ^ 8 * E_D ^ 3 + 3)) ^ 2 := Nat.pow_le_pow_left hM_le 2
        _ = 2 ^ (2 * (5 * K ^ 8 * E_D ^ 3 + 3)) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (11 * K ^ 8 * E_D ^ 3) := Nat.pow_lt_pow_right (by norm_num) hexp
    have hK_ge16 : 16 ≤ K := by
      have : 2 ^ 4 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
      exact le_trans (by norm_num) this
    have hED_2pow : E_D ≤ 2 ^ (3 * r * K) := by
      have h2K2 : 2 * K ^ 2 ≤ 2 ^ (2 * r + 1) := by
        have heq : K = 2 ^ r := rfl
        rw [heq, ← pow_mul, mul_comm r 2, ← pow_succ']
      have h4K3 : 4 * K ^ 3 ≤ 2 ^ (3 * r + 2) := by
        have heq : K = 2 ^ r := rfl
        rw [heq, ← pow_mul, show r * 3 = 3 * r by ring]
        have heq2 : 4 * 2 ^ (3 * r) = 2 ^ (3 * r + 2) := by
          calc
            4 * 2 ^ (3 * r) = 2 ^ (3 * r) * 2 ^ 2 := by ring
            _ = 2 ^ (3 * r + 2) := (pow_add 2 (3 * r) 2).symm
        exact heq2.le
      have h4r_le_K : 4 * r ≤ K := by
        have hsq := two_pow_ge_sq hr
        have h4r : 4 * r ≤ r ^ 2 := by nlinarith
        exact le_trans h4r hsq
      have hexp : (2 * r + 1) * K + (3 * r + 2) ≤ 3 * r * K := by
        nlinarith
      calc
        E_D = (2 * K ^ 2) ^ K * (4 * K ^ 3) := rfl
        _ ≤ (2 ^ (2 * r + 1)) ^ K * 2 ^ (3 * r + 2) := by gcongr
        _ = 2 ^ ((2 * r + 1) * K + (3 * r + 2)) := by rw [← pow_mul, ← pow_add]
        _ ≤ 2 ^ (3 * r * K) := Nat.pow_le_pow_right (by norm_num) hexp
    have hexp_big : 11 * K ^ 8 * E_D ^ 3 ≤ 2 ^ (10 * r * K) := by
      have h11 : 11 ≤ K := by omega
      have hK9 : K ^ 8 * 11 ≤ 2 ^ (9 * r) := by
        calc
          K ^ 8 * 11 ≤ K ^ 8 * K := by gcongr
          _ = K ^ 9 := by ring
          _ = (2 ^ r) ^ 9 := rfl
          _ = 2 ^ (9 * r) := by rw [← pow_mul]; ring_nf
      have hED3 : E_D ^ 3 ≤ 2 ^ (9 * r * K) := by
        calc
          E_D ^ 3 ≤ (2 ^ (3 * r * K)) ^ 3 := Nat.pow_le_pow_left hED_2pow 3
          _ = 2 ^ (9 * r * K) := by rw [← pow_mul]; ring_nf
      have hexp : 9 * r + 9 * r * K ≤ 10 * r * K := by
        have h9r : 9 * r ≤ r * K := by nlinarith
        have h10 : r * K + 9 * r * K = 10 * r * K := by ring
        omega
      calc
        11 * K ^ 8 * E_D ^ 3 = (K ^ 8 * 11) * E_D ^ 3 := by ring
        _ ≤ 2 ^ (9 * r) * 2 ^ (9 * r * K) := Nat.mul_le_mul hK9 hED3
        _ = 2 ^ (9 * r + 9 * r * K) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (10 * r * K) := Nat.pow_le_pow_right (by norm_num) hexp
    exact lt_of_lt_of_le hM2_le (Nat.pow_le_pow_right (by norm_num) hexp_big)

end HBProperties

end HeathBrown

end OMA_A384195_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a384195.main := by
  rw [Set.infinite_iff_exists_gt]
  intro N0
  let r := max 23617 (N0 + 1)
  have hr : 4 ≤ r := by omega
  let K := 2 ^ r
  have hr_ge : 23617 ≤ r := le_max_left _ _
  have hr_N0 : N0 + 1 ≤ r := le_max_right _ _
  have hK_sq : r ^ 2 ≤ K := OMA_A384195_Proof.two_pow_ge_sq hr
  have hK_gt_23616r : 23616 * r < K := by nlinarith
  have hK_gt_N0 : N0 < K := by nlinarith
  have hK_pos : 0 < K := Nat.one_le_two_pow
  rcases OMA_A384195_Proof.exists_HB_forms r hr with
    ⟨Q, M, A, B, hM16, h4KM, hAB_bounds, hAB_cop, hA_primes, hRed, hM2_lt⟩
  let X := M ^ 6
  let Y := M ^ 2
  have hY_lt : Y < 2 ^ (2 ^ (10 * r * K)) := hM2_lt
  let P : Finset ℕ := (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ Q)
  let S : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hS_le : S ≤ 40 * (r : ℝ) * (K : ℝ) := by
    have h1 := OMA_A384195_Proof.sum_inv_primes_le (10 * r * K) Y hY_lt
    have h2 : S ≤ ∑ p ∈ (Finset.Icc 1 Y).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
        simp only [P, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩) fun _ _ _ => by positivity
    push_cast at h1
    linarith
  have hP_eq : ∀ i : Fin K, P = (Finset.Icc 1 Y).filter (fun p => p.Prime ∧ ¬ p ∣ A i) := by
    intro i; ext p; simp only [P, Finset.mem_filter]
    exact and_congr_right fun _ => and_congr_right fun hp => not_congr (hA_primes i p hp).symm
  let good : Fin K → ℕ → Prop := fun i t =>
    Squarefree (A i * t + B i) ∧
      |((P.filter (fun p => p ∣ A i * t + B i)).card : ℝ) - S| ≤ 2 * Real.sqrt (S + 1)
  have hgood_card : ∀ i : Fin K,
      (5 / 12 : ℝ) * (X : ℝ) ≤ (((Finset.Icc 1 X).filter (fun t => good i t)).card : ℝ) := by
    intro i
    have hbd := hAB_bounds i
    have hcop := hAB_cop i
    let Bad1 := (Finset.Icc 1 X).filter (fun t => ¬ Squarefree (A i * t + B i))
    let Bad2 := (Finset.Icc 1 X).filter (fun t =>
      2 * Real.sqrt (S + 1) < |((P.filter (fun p => p ∣ A i * t + B i)).card : ℝ) - S|)
    have hBad1 : (Bad1.card : ℝ) ≤ (X : ℝ) / 3 :=
      OMA_A384195_Proof.card_not_squarefree_linear_le (A i) (B i) X M
        hbd.1 hbd.2.2.1 hcop.2 hcop.1 hbd.2.1 hbd.2.2.2 hM16 rfl
    have hBad2 : (Bad2.card : ℝ) ≤ (X : ℝ) / 4 := by
      have htk := OMA_A384195_Proof.card_bad_omega_linear_le (A i) (B i) X Y M
        hcop.2 (by omega) rfl rfl
      rw [← hP_eq i] at htk
      exact htk
    let GoodT := (Finset.Icc 1 X).filter (fun t => good i t)
    have hcov : Finset.Icc 1 X ⊆ GoodT ∪ Bad1 ∪ Bad2 := by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_filter, GoodT, Bad1, Bad2, good]
      by_cases hsq : Squarefree (A i * t + B i)
      · by_cases hdev : |((P.filter (fun p => p ∣ A i * t + B i)).card : ℝ) - S| ≤
            2 * Real.sqrt (S + 1)
        · exact Or.inl (Or.inl ⟨ht, hsq, hdev⟩)
        · exact Or.inr ⟨ht, lt_of_not_ge hdev⟩
      · exact Or.inl (Or.inr ⟨ht, hsq⟩)
    have hcard_nat : (Finset.Icc 1 X).card ≤ GoodT.card + Bad1.card + Bad2.card := by
      calc
        (Finset.Icc 1 X).card ≤ (GoodT ∪ Bad1 ∪ Bad2).card := Finset.card_le_card hcov
        _ ≤ (GoodT ∪ Bad1).card + Bad2.card := Finset.card_union_le _ _
        _ ≤ GoodT.card + Bad1.card + Bad2.card := by
          gcongr; exact Finset.card_union_le _ _
    have hIcc_card : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
    rw [hIcc_card] at hcard_nat
    have hcard_real : (X : ℝ) ≤ (GoodT.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) := by
      exact_mod_cast hcard_nat
    linarith
  let I_of : ℕ → Finset (Fin K) := fun t => Finset.univ.filter (fun i : Fin K => good i t)
  have hdouble : (5 / 12 : ℝ) * (K : ℝ) * (X : ℝ) ≤
      ∑ t ∈ Finset.Icc 1 X, ((I_of t).card : ℝ) := by
    have hsum_eq : ∑ t ∈ Finset.Icc 1 X, ((I_of t).card : ℝ) =
        ∑ i : Fin K, (((Finset.Icc 1 X).filter (fun t => good i t)).card : ℝ) := by
      simp_rw [I_of, Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hsum_eq]
    calc
      (5 / 12 : ℝ) * (K : ℝ) * (X : ℝ)
        = ∑ _i : Fin K, (5 / 12 : ℝ) * (X : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin K, (((Finset.Icc 1 X).filter (fun t => good i t)).card : ℝ) :=
          Finset.sum_le_sum fun i _ => hgood_card i
  let G_X := (Finset.Icc 1 X).filter (fun t => K ≤ 3 * (I_of t).card)
  have hGX_card : (X : ℝ) / 12 ≤ (G_X.card : ℝ) := by
    have hsplit : ∑ t ∈ Finset.Icc 1 X, ((I_of t).card : ℝ) =
        ∑ t ∈ G_X, ((I_of t).card : ℝ) + ∑ t ∈ Finset.Icc 1 X \ G_X, ((I_of t).card : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun t => K ≤ 3 * (I_of t).card)
        (Finset.Icc 1 X)), add_comm]
    have h1 : ∑ t ∈ G_X, ((I_of t).card : ℝ) ≤ (G_X.card : ℝ) * (K : ℝ) := by
      calc
        ∑ t ∈ G_X, ((I_of t).card : ℝ) ≤ ∑ _t ∈ G_X, (K : ℝ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
        _ = (G_X.card : ℝ) * (K : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ t ∈ Finset.Icc 1 X \ G_X, ((I_of t).card : ℝ) ≤ (X : ℝ) * ((K : ℝ) / 3) := by
      calc
        ∑ t ∈ Finset.Icc 1 X \ G_X, ((I_of t).card : ℝ)
          ≤ ∑ _t ∈ Finset.Icc 1 X \ G_X, (K : ℝ) / 3 := by
            refine Finset.sum_le_sum fun t ht => ?_
            have hnot : ¬ K ≤ 3 * (I_of t).card := fun hle =>
              (Finset.mem_sdiff.mp ht).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, hle⟩)
            have hlt : 3 * (I_of t).card < K := lt_of_not_ge hnot
            have hreal : (3 : ℝ) * ((I_of t).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hlt.le
            linarith
        _ = ((Finset.Icc 1 X \ G_X).card : ℝ) * ((K : ℝ) / 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (X : ℝ) * ((K : ℝ) / 3) := by
            gcongr
            have hle : (Finset.Icc 1 X \ G_X).card ≤ (Finset.Icc 1 X).card :=
              Finset.card_le_card Finset.sdiff_subset
            rw [Nat.card_Icc] at hle
            exact_mod_cast le_trans hle (by omega)
    have hK_real : (0 : ℝ) < K := by exact_mod_cast hK_pos
    have hmul_le : (1 / 12 : ℝ) * (K : ℝ) * (X : ℝ) ≤ (G_X.card : ℝ) * (K : ℝ) := by linarith
    have hdiv := (le_div_iff₀ hK_real).mpr (by linarith : (X : ℝ) / 12 * (K : ℝ) ≤ (G_X.card : ℝ) * (K : ℝ))
    simpa [mul_div_cancel_right₀ _ hK_real.ne'] using hdiv
  have hN0_lt_GX : N0 < G_X.card := by
    have hX_ge : 12 * K ≤ X := by
      have hM_sq : 16 * (4 * K) ≤ M * M := Nat.mul_le_mul hM16 h4KM
      have hM6 : M * M ≤ M ^ 6 := by
        rw [show M ^ 6 = (M * M) * M ^ 4 by ring]
        exact Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
      change 12 * K ≤ M ^ 6
      omega
    have h12GX : X ≤ 12 * G_X.card := by
      have h1 : (X : ℝ) ≤ 12 * (G_X.card : ℝ) := by linarith
      exact_mod_cast h1
    omega
  have hex_t : ∃ t ∈ G_X, N0 < t := by
    by_contra hnone
    push Not at hnone
    have hsub : G_X ⊆ Finset.Icc 1 N0 := by
      intro t ht
      have ht_Icc := (Finset.mem_filter.mp ht).1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht_Icc).1, hnone t ht⟩
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  rcases hex_t with ⟨t, ht_GX, ht_gt_N0⟩
  have ht_Icc : t ∈ Finset.Icc 1 X := (Finset.mem_filter.mp ht_GX).1
  have ht_ge1 : 1 ≤ t := (Finset.mem_Icc.mp ht_Icc).1
  have ht_leX : t ≤ X := (Finset.mem_Icc.mp ht_Icc).2
  have hIt_ge : K ≤ 3 * (I_of t).card := (Finset.mem_filter.mp ht_GX).2
  let s0 := Nat.floor S
  let Rad := Nat.ceil (2 * Real.sqrt (S + 1))
  let target := Finset.Icc (s0 - Rad) (s0 + Rad + 4)
  have hmaps : ∀ i ∈ I_of t, (A i * t + B i).primeFactors.card ∈ target := by
    intro i hi
    have hgood := (Finset.mem_filter.mp hi).2
    rcases hAB_bounds i with ⟨_, hAi_le, hBi_pos, hBi_le⟩
    have hLt : A i * t + B i < Y ^ 4 := by
      have h1 : A i * t + B i ≤ M * M ^ 6 + M := by gcongr
      have h2 : M * M ^ 6 + M < M ^ 8 := by
        have h6_1 : 1 ≤ M ^ 6 := Nat.one_le_pow _ _ (by omega)
        calc
          M * M ^ 6 + M ≤ M * M ^ 6 + M * M ^ 6 := by nlinarith
          _ = 2 * M * M ^ 6 := by ring
          _ < M * M * M ^ 6 := Nat.mul_lt_mul_of_pos_right (by nlinarith) h6_1
          _ = M ^ 8 := by ring
      have h3 : Y ^ 4 = M ^ 8 := by dsimp only [Y]; ring
      omega
    have hY2 : 2 ≤ Y := by dsimp only [Y]; nlinarith
    have hom := OMA_A384195_Proof.omega_le_omega_P_add_three (A i) (B i) t Y
      hBi_pos (hAB_cop i).2 hY2 hLt
    dsimp only at hom
    rw [← hP_eq i] at hom
    have hdev : |((P.filter (fun p => p ∣ A i * t + B i)).card : ℝ) - S| ≤
        2 * Real.sqrt (S + 1) := hgood.2
    rw [abs_le] at hdev
    have hs0_le : (s0 : ℝ) ≤ S := Nat.floor_le hS_nonneg
    have hS_lt : S < (s0 : ℝ) + 1 := Nat.lt_floor_add_one S
    have hRad_ge : 2 * Real.sqrt (S + 1) ≤ (Rad : ℝ) := Nat.le_ceil _
    have hlower : (s0 : ℝ) - (Rad : ℝ) ≤
        ((P.filter (fun p => p ∣ A i * t + B i)).card : ℝ) := by linarith
    have hupper : ((P.filter (fun p => p ∣ A i * t + B i)).card : ℝ) <
        (s0 : ℝ) + (Rad : ℝ) + 1 := by linarith
    have hlow_nat : s0 - Rad ≤ (P.filter (fun p => p ∣ A i * t + B i)).card := by
      by_cases hsr : s0 ≤ Rad
      · simp [Nat.sub_eq_zero_of_le hsr]
      · have hsub_cast : ((s0 - Rad : ℕ) : ℝ) = (s0 : ℝ) - (Rad : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        exact_mod_cast hsub_cast ▸ hlower
    have hup_nat : (P.filter (fun p => p ∣ A i * t + B i)).card ≤ s0 + Rad := by
      have hlt_cast : ((P.filter (fun p => p ∣ A i * t + B i)).card : ℕ) < s0 + Rad + 1 := by
        exact_mod_cast hupper
      omega
    simp only [target, Finset.mem_Icc]
    omega
  have htarget_card : target.card ≤ 2 * Rad + 5 := by
    simp only [target, Nat.card_Icc]
    omega
  have hlt_card : target.card < (I_of t).card := by
    have hRad_lt : (Rad : ℝ) < 2 * Real.sqrt (S + 1) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h12sqrt : 12 * Real.sqrt (S + 1) < (K : ℝ) / 2 := by
      have hS1 : S + 1 ≤ 41 * (r : ℝ) * (K : ℝ) := by
        have h1 : (1 : ℝ) ≤ (r : ℝ) * (K : ℝ) := by
          have : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
          have : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
          nlinarith
        linarith
      have hsq_lt : (12 * Real.sqrt (S + 1)) ^ 2 < ((K : ℝ) / 2) ^ 2 := by
        have h576 : (576 : ℝ) * (S + 1) ≤ 23616 * (r : ℝ) * (K : ℝ) := by linarith
        have h23616 : (23616 : ℝ) * (r : ℝ) < (K : ℝ) := by exact_mod_cast hK_gt_23616r
        have hK_real_pos : (0 : ℝ) < K := by exact_mod_cast hK_pos
        have hmul : (23616 : ℝ) * (r : ℝ) * (K : ℝ) < (K : ℝ) * (K : ℝ) := by
          exact mul_lt_mul_of_pos_right h23616 hK_real_pos
        have hS1_nonneg : 0 ≤ S + 1 := by linarith
        rw [mul_pow, Real.sq_sqrt hS1_nonneg]
        nlinarith
      have hK_half_pos : 0 ≤ (K : ℝ) / 2 := by positivity
      nlinarith [Real.sqrt_nonneg (S + 1)]
    have h3_lt_K : (3 * (2 * Rad + 5) : ℝ) < (K : ℝ) := by
      have hK42 : (42 : ℝ) ≤ K := by exact_mod_cast (by omega : 42 ≤ K)
      linarith
    have h3_nat : 3 * (2 * Rad + 5) < K := by exact_mod_cast h3_lt_K
    omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card hmaps with
    ⟨i, hi, j, hj, hij_ne, heq_omega⟩
  have hsq_i : Squarefree (A i * t + B i) := (Finset.mem_filter.mp hi).2.1
  have hsq_j : Squarefree (A j * t + B j) := (Finset.mem_filter.mp hj).2.1
  have htau_eq : (A i * t + B i).divisors.card = (A j * t + B j).divisors.card := by
    rw [OMA_A384195_Proof.card_divisors_eq_two_pow_of_squarefree hsq_i,
      OMA_A384195_Proof.card_divisors_eq_two_pow_of_squarefree hsq_j, heq_omega]
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  · rcases hRed i j hij t ht_ge1 htau_eq with ⟨n, htn, hn2, hmain⟩
    exact ⟨n, ⟨hn2, hmain⟩, lt_trans ht_gt_N0 htn⟩
  · rcases hRed j i hji t ht_ge1 htau_eq.symm with ⟨n, htn, hn2, hmain⟩
    exact ⟨n, ⟨hn2, hmain⟩, lt_trans ht_gt_N0 htn⟩
