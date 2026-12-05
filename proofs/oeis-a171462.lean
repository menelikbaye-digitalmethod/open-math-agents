import OMAStatements.S_oeis_a171462

/-!
# A171462 via the closed form of A191898

We show T(n, k) = sum over d dividing gcd(n, k) of mu(d) d, which equals the product of
(1 - p) over the primes p dividing gcd(n, k). The recurrence holds because the sum of this
function over any k consecutive values of n vanishes for k at least 2. The minimum of
T(n, k)/k over 1 <= k <= n is then (1 - P)/P with P the largest prime factor of n,
attained at k = P.
-/

namespace OMA.P_oeis_a171462
open OMA.S_oeis_a171462

/-- closed form for A191898 -/
def F (n k : ℕ) : ℤ := ∑ d ∈ (Nat.gcd n k).divisors, (ArithmeticFunction.moebius d : ℤ) * d

theorem F_comm (n k : ℕ) : F n k = F k n := by
  simp only [F, Nat.gcd_comm]

private lemma F_add_right (x k : ℕ) : F (x + k) k = F x k := by
  simp only [F, Nat.gcd_add_self_left]

private lemma F_block_shift (k N : ℕ) :
    ∑ i ∈ Finset.range k, F (N + i) k = ∑ i ∈ Finset.range k, F i k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 := Finset.sum_range_succ (fun i => F (N + i) k) k
    have h2 := Finset.sum_range_succ' (fun i => F (N + i) k) k
    have hstep : ∑ i ∈ Finset.range k, F (N + 1 + i) k = ∑ i ∈ Finset.range k, F (N + i) k := by
      have heq :
          (∑ i ∈ Finset.range k, F (N + (i + 1)) k) + F (N + 0) k =
          (∑ i ∈ Finset.range k, F (N + i) k) + F (N + k) k := h2.symm.trans h1
      rw [Nat.add_zero, F_add_right] at heq
      have hreidx :
          ∑ i ∈ Finset.range k, F (N + 1 + i) k = ∑ i ∈ Finset.range k, F (N + (i + 1)) k := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.add_right_comm, Nat.add_assoc]
      rw [hreidx]
      exact add_right_cancel heq
    exact hstep.trans ih

private lemma card_filter_dvd_range {k d : ℕ} (hd : d ∣ k) (hd0 : 0 < d) :
    ((Finset.range k).filter (fun r => d ∣ r)).card = k / d := by
  have himg :
      (Finset.range k).filter (fun r => d ∣ r) = (Finset.range (k / d)).image (fun q => d * q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hrk, q, rfl⟩
      refine ⟨q, ?_, rfl⟩
      have hmul : d * q < d * (k / d) := by
        rwa [Nat.mul_div_cancel' hd]
      exact Nat.lt_of_mul_lt_mul_left hmul
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, dvd_mul_right d q⟩
      calc
        d * q < d * (k / d) := Nat.mul_lt_mul_of_pos_left hq hd0
        _ = k := Nat.mul_div_cancel' hd
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ hd0.ne'), Finset.card_range]

theorem F_block (k N : ℕ) (hk : 2 ≤ k) : ∑ i ∈ Finset.range k, F (N + i) k = 0 := by
  rw [F_block_shift]
  have hk0 : k ≠ 0 := by omega
  have hk1 : k ≠ 1 := by omega
  have hF : ∀ r : ℕ,
      F r k = ∑ d ∈ k.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℤ) * d else 0 := by
    intro r
    rw [F, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
    have hgcd0 : Nat.gcd r k ≠ 0 := by
      intro h
      exact hk0 (Nat.gcd_eq_zero_iff.mp h).2
    tauto
  simp_rw [hF]
  rw [Finset.sum_comm]
  have hterm : ∀ d ∈ k.divisors,
      (∑ r ∈ Finset.range k, if d ∣ r then (ArithmeticFunction.moebius d : ℤ) * d else 0) =
      (k : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by
    intro d hd
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    have hdvd : d ∣ k := (Nat.mem_divisors.mp hd).1
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hk0)
    rw [card_filter_dvd_range hdvd hd0, nsmul_eq_mul]
    have hmul : (k / d : ℕ) * d = k := Nat.div_mul_cancel hdvd
    have hmulZ : ((k / d : ℕ) : ℤ) * (d : ℤ) = (k : ℤ) := by exact_mod_cast hmul
    calc
      ((k / d : ℕ) : ℤ) * ((ArithmeticFunction.moebius d : ℤ) * (d : ℤ))
          = ((k / d : ℕ) : ℤ) * (d : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by ring
      _ = (k : ℤ) * (ArithmeticFunction.moebius d : ℤ) := by rw [hmulZ]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hmu : ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) = 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    simpa [ArithmeticFunction.one_apply, hk1] using h
  rw [hmu, mul_zero]

section TEq

variable (hblock : ∀ k N : ℕ, 2 ≤ k → ∑ i ∈ Finset.range k, F (N + i) k = 0)
variable (hcomm : ∀ n k : ℕ, F n k = F k n)

include hblock in
theorem F_rec (k m : ℕ) (hk : 2 ≤ k) (hm : k ≤ m + 1) :
    F (m + 1) k = -(∑ j ∈ Finset.range (k - 1), F (m - j) k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := hblock (k' + 1) (m + 1 - k') hk
  rw [Finset.sum_range_succ, show m + 1 - k' + k' = m + 1 by omega] at h
  rw [Nat.add_sub_cancel]
  have hr : ∑ j ∈ Finset.range k', F (m - j) (k' + 1) =
      ∑ i ∈ Finset.range k', F (m + 1 - k' + i) (k' + 1) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    congr 1
    omega
  rw [hr]
  linarith

include hblock in
theorem colAux_spec (k : ℕ) (hk : 2 ≤ k) (init : ℕ → ℤ)
    (hinit : ∀ j, 1 ≤ j → j < k → init j = F j k) :
    ∀ m, (tColAux k init m).length = m + 1 ∧
      ∀ i, 1 ≤ i → i ≤ m → (tColAux k init m).getD i 0 = F i k := by
  intro m
  induction m with
  | zero => exact ⟨rfl, fun i h1 h2 => by omega⟩
  | succ m ih =>
    obtain ⟨hlen, hval⟩ := ih
    refine ⟨by simp [tColAux, hlen], ?_⟩
    intro i hi1 hi2
    rw [tColAux]
    by_cases him : i ≤ m
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact hval i hi1 him
    · have hi : i = m + 1 := by omega
      subst hi
      rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
      simp only [List.getD_cons_zero]
      split_ifs with hlt
      · exact hinit (m + 1) hi1 hlt
      · rw [F_rec hblock k m hk (by omega)]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        exact hval (m - j) (by omega) (by omega)

include hblock hcomm in
theorem cols_spec : ∀ k, (tCols k).length = k + 1 ∧
    ∀ j, 1 ≤ j → j ≤ k → ∀ n, 1 ≤ n → (tCols k).getD j (fun _ => 0) n = F n j := by
  intro k
  induction k with
  | zero => exact ⟨rfl, fun j h1 h2 => by omega⟩
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨rfl, ?_⟩
      intro j hj1 hj2 n hn
      have : j = 1 := by omega
      subst this
      simp [tCols, F]
    | succ k =>
      obtain ⟨hlen, hval⟩ := ih
      refine ⟨by simp [tCols, hlen], ?_⟩
      intro j hj1 hj2 n hn
      rw [tCols]
      by_cases hjk : j ≤ k + 1
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hval j hj1 hjk n hn
      · have hj : j = k + 2 := by omega
        subst hj
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simp only [List.getD_cons_zero]
        have hinit : ∀ j', 1 ≤ j' → j' < k + 2 →
            (tCols (k + 1)).getD j' (fun _ => 0) (k + 2) = F j' (k + 2) := by
          intro j' h1 h2
          rw [hval j' h1 (by omega) (k + 2) (by omega), hcomm]
        exact (colAux_spec hblock (k + 2) (by omega) _ hinit n).2 n hn le_rfl

include hblock hcomm in
theorem T_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) : T n k = F n k := by
  unfold T
  split_ifs with h
  · exact (cols_spec hblock hcomm k).2 k hk le_rfl n hn
  · rw [(cols_spec hblock hcomm n).2 n hn le_rfl k hk, hcomm]

end TEq

private def fId : ArithmeticFunction ℤ := ⟨fun m => (m : ℤ), by simp⟩

private lemma fId_isMultiplicative : fId.IsMultiplicative := by
  refine ⟨by simp [fId], fun {a b} _ => by simp [fId]⟩

private lemma sum_moebius_mul_self (m : ℕ) (hm : m ≠ 0) :
    ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) =
      ∏ p ∈ m.primeFactors, (1 - (p : ℤ)) := by
  let h : ArithmeticFunction ℤ :=
    ArithmeticFunction.moebius.pmul fId * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
  have h_eq : ∀ x : ℕ,
      h x = ∑ d ∈ x.divisors, (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) := by
    intro x
    change (ArithmeticFunction.moebius.pmul fId *
      (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) x = _
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rfl
  have h_mult : h.IsMultiplicative :=
    (ArithmeticFunction.isMultiplicative_moebius.pmul fId_isMultiplicative).mul
      ArithmeticFunction.isMultiplicative_zeta.natCast
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hm
  | one => simp
  | prime_pow p r hp hr =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
    have hzero :
        ∑ x ∈ Finset.range r',
          (ArithmeticFunction.moebius (p ^ (x + 1 + 1)) : ℤ) * ((p ^ (x + 1 + 1) : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp
    rw [hzero]
    rw [Nat.primeFactors_pow p (Nat.succ_ne_zero r'), hp.primeFactors]
    simp [ArithmeticFunction.moebius_apply_prime hp]
    ring
  | coprime a b ha hb hab iha ihb =>
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    rw [← h_eq, h_mult.map_mul_of_coprime hab, h_eq, h_eq, iha ha0, ihb hb0]
    rw [Nat.primeFactors_mul ha0 hb0]
    have hdisj : Disjoint a.primeFactors b.primeFactors := by
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
      have hdvd : p ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb)
      rw [hab.gcd_eq_one] at hdvd
      exact hp.not_dvd_one hdvd
    rw [Finset.prod_union hdisj]

private lemma F_eq_prod (n k : ℕ) (hg : Nat.gcd n k ≠ 0) :
    F n k = ∏ p ∈ (Nat.gcd n k).primeFactors, (1 - (p : ℤ)) :=
  sum_moebius_mul_self (Nat.gcd n k) hg

private lemma gpf_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) : gpf n ∈ n.primeFactors := by
  have hn1 : n ≠ 1 := by omega
  have hne : n.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩⟩
  obtain ⟨p, hp, hsup⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  change n.primeFactors.sup id ∈ n.primeFactors
  rw [hsup]
  exact hp

private lemma le_gpf_of_mem_primeFactors {n p : ℕ} (hp : p ∈ n.primeFactors) : p ≤ gpf n :=
  Finset.le_sup (f := id) hp

theorem min_main (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : ℚ, IsLeast {q : ℚ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ q = (F n k : ℚ) / k} m ∧
      (a n : ℚ) = -(n : ℚ) * m := by
  set P : ℕ := gpf n
  have hP_mem : P ∈ n.primeFactors := gpf_mem_primeFactors hn
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have hP_dvd : P ∣ n := Nat.dvd_of_mem_primeFactors hP_mem
  have hP_two : 2 ≤ P := hP_prime.two_le
  have hP_pos_q : (0 : ℚ) < (P : ℚ) := by exact_mod_cast hP_prime.pos
  have hP_le_n : P ≤ n := Nat.le_of_dvd (by omega) hP_dvd
  refine ⟨(1 - (P : ℚ)) / (P : ℚ), ⟨?_, ?_⟩, ?_⟩
  · refine ⟨P, by omega, hP_le_n, ?_⟩
    have hgcd : Nat.gcd n P = P := Nat.gcd_eq_right hP_dvd
    have hFP : F n P = 1 - (P : ℤ) := by
      rw [F_eq_prod n P (by rw [hgcd]; exact hP_prime.ne_zero), hgcd, hP_prime.primeFactors]
      simp
    rw [hFP]
    push_cast
    rfl
  · rintro q ⟨k, hk1, hkn, rfl⟩
    have hk_pos_q : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    by_cases hF : 0 ≤ F n k
    · have h1 : (1 - (P : ℚ)) / (P : ℚ) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · have : (2 : ℚ) ≤ (P : ℚ) := by exact_mod_cast hP_two
          linarith
        · exact hP_pos_q.le
      have h2 : (0 : ℚ) ≤ (F n k : ℚ) / (k : ℚ) := by
        apply div_nonneg
        · exact_mod_cast hF
        · exact hk_pos_q.le
      exact h1.trans h2
    · replace hF : F n k < 0 := lt_of_not_ge hF
      set g : ℕ := Nat.gcd n k
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (by omega)
      have hg_ne : g ≠ 0 := hg_pos.ne'
      have hF_prod : F n k = ∏ p ∈ g.primeFactors, (1 - (p : ℤ)) := F_eq_prod n k hg_ne
      have hs_ne : g.primeFactors.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        rw [h, Finset.prod_empty] at hF_prod
        omega
      have hnegF : -((F n k : ℚ)) = ∏ p ∈ g.primeFactors, ((p : ℚ) - 1) := by
        have habs : |(F n k : ℚ)| = -((F n k : ℚ)) := by
          apply abs_of_neg
          exact_mod_cast hF
        rw [← habs, hF_prod]
        push_cast
        rw [Finset.abs_prod]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [abs_of_nonpos (by linarith)]
        ring
      set R : ℕ := ∏ p ∈ g.primeFactors, p
      have hR_dvd_k : R ∣ k :=
        dvd_trans (Nat.prod_primeFactors_dvd g) (Nat.gcd_dvd_right n k)
      have hR_le_k : R ≤ k := Nat.le_of_dvd (by omega) hR_dvd_k
      have hR_pos : 0 < R :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      have hR_pos_q : (0 : ℚ) < (R : ℚ) := by exact_mod_cast hR_pos
      have hR_le_k_q : (R : ℚ) ≤ (k : ℚ) := by exact_mod_cast hR_le_k
      have hprod_nonneg : (0 : ℚ) ≤ ∏ p ∈ g.primeFactors, ((p : ℚ) - 1) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
      have hstep1 : -((F n k : ℚ)) / (k : ℚ) ≤
          (∏ p ∈ g.primeFactors, ((p : ℚ) - 1)) / (R : ℚ) := by
        rw [hnegF]
        exact div_le_div_of_nonneg_left hprod_nonneg hR_pos_q hR_le_k_q
      have hstep2 : (∏ p ∈ g.primeFactors, ((p : ℚ) - 1)) / (R : ℚ) =
          ∏ p ∈ g.primeFactors, (((p : ℚ) - 1) / (p : ℚ)) := by
        have hRq : (R : ℚ) = ∏ p ∈ g.primeFactors, (p : ℚ) := by
          change ((∏ p ∈ g.primeFactors, p : ℕ) : ℚ) = _
          push_cast
          rfl
        rw [hRq, Finset.prod_div_distrib]
      obtain ⟨p₀, hp₀⟩ := hs_ne
      have hstep3 : ∏ p ∈ g.primeFactors, (((p : ℚ) - 1) / (p : ℚ)) ≤
          ((p₀ : ℚ) - 1) / (p₀ : ℚ) := by
        rw [← Finset.mul_prod_erase g.primeFactors (fun p => ((p : ℚ) - 1) / (p : ℚ)) hp₀]
        have hp₀_nonneg : (0 : ℚ) ≤ ((p₀ : ℚ) - 1) / (p₀ : ℚ) := by
          have hp2 : (2 : ℚ) ≤ (p₀ : ℚ) := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors hp₀).two_le
          apply div_nonneg <;> linarith
        have hrest_le_one :
            ∏ p ∈ g.primeFactors.erase p₀, (((p : ℚ) - 1) / (p : ℚ)) ≤ 1 := by
          refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
          · have hp_mem : p ∈ g.primeFactors := Finset.mem_of_mem_erase hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem).two_le
            apply div_nonneg <;> linarith
          · have hp_mem : p ∈ g.primeFactors := Finset.mem_of_mem_erase hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp_mem).two_le
            rw [div_le_one (by linarith)]
            linarith
        exact mul_le_of_le_one_right hp₀_nonneg hrest_le_one
      have hstep4 : ((p₀ : ℚ) - 1) / (p₀ : ℚ) ≤ ((P : ℚ) - 1) / (P : ℚ) := by
        have hp₀_n : p₀ ∈ n.primeFactors :=
          Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hp₀,
             dvd_trans (Nat.dvd_of_mem_primeFactors hp₀) (Nat.gcd_dvd_left n k),
             by omega⟩
        have hp₀_le_P : (p₀ : ℚ) ≤ (P : ℚ) := by
          exact_mod_cast le_gpf_of_mem_primeFactors hp₀_n
        have hp₀_pos_q : (0 : ℚ) < (p₀ : ℚ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors hp₀).pos
        rw [div_le_div_iff₀ hp₀_pos_q hP_pos_q]
        nlinarith
      have hcomb : -((F n k : ℚ)) / (k : ℚ) ≤ ((P : ℚ) - 1) / (P : ℚ) :=
        hstep1.trans (hstep2.le.trans (hstep3.trans hstep4))
      have hneg_eq : (1 - (P : ℚ)) / (P : ℚ) = -(((P : ℚ) - 1) / (P : ℚ)) := by ring
      have hneg_eq2 : (F n k : ℚ) / (k : ℚ) = -(-((F n k : ℚ)) / (k : ℚ)) := by ring
      rw [hneg_eq, hneg_eq2]
      exact neg_le_neg hcomb
  · have hnot : ¬ n ≤ 1 := by omega
    simp only [a, hnot, ↓reduceIte]
    have hdiv_le : n / P ≤ n := Nat.div_le_self n P
    rw [Nat.cast_sub hdiv_le]
    have hmul : ((n / P : ℕ) : ℚ) * (P : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hP_dvd
    have hdiv_eq : ((n / P : ℕ) : ℚ) = (n : ℚ) / (P : ℚ) := by
      rw [eq_div_iff hP_pos_q.ne']
      exact hmul
    rw [hdiv_eq]
    field_simp [hP_pos_q.ne']
    ring

end OMA.P_oeis_a171462

theorem OMA.solution : type_of% @OMA.S_oeis_a171462.main := by
  intro n hn
  obtain ⟨m, hm, ha⟩ := OMA.P_oeis_a171462.min_main n hn
  refine ⟨m, ?_, ha⟩
  have hset : {q : ℚ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ q = (OMA.S_oeis_a171462.T n k : ℚ) / k} =
      {q : ℚ | ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ q = (OMA.P_oeis_a171462.F n k : ℚ) / k} := by
    ext q
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨k, h1, h2, rfl⟩
      exact ⟨k, h1, h2, by rw [OMA.P_oeis_a171462.T_eq OMA.P_oeis_a171462.F_block
        OMA.P_oeis_a171462.F_comm n k (by omega) h1]⟩
    · rintro ⟨k, h1, h2, rfl⟩
      exact ⟨k, h1, h2, by rw [OMA.P_oeis_a171462.T_eq OMA.P_oeis_a171462.F_block
        OMA.P_oeis_a171462.F_comm n k (by omega) h1]⟩
  rw [hset]
  exact hm
