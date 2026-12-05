import FormalConjectures.ErdosProblems.«945»

/-!
Prime markers of Erdős and Mirsky (1952): position `i` gets a prime `p i` and valuation `p i - 1`
via CRT, translates with large prime powers are excluded by counting.  Reused from the incumbent:
the overall marker argument, the CRT setup, the counting lemma for an arithmetic progression,
the translate-counting argument via `sum_Ioc_inv_sq_le_sub`, the use of `Chebyshev.pi_ge`, the choice
`Q = ⌊√(log x)/10⌋₊`, and the final `F` bound.  New: the modulus is bounded in `ℕ` by
`primorial_le_four_pow`, the exponent `k+4` replaces the factor bound lemma.
-/

open Finset Filter Real
open scoped Function

namespace E945

lemma ap {b c B d T : ℕ} : #{t ∈ range T | d.Coprime B ∧ d ∣ B*t+b+c} ≤ T/d+1 := by
  simpa using card_le_card_of_injOn (· / d) (t := range (T/d+1))
    (fun t ht => mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (mem_filter.1 ht).1).le)))
    fun u hu v hv h => by
      have : u % d = v % d := Nat.ModEq.cancel_left_of_coprime (mem_filter.1 hu).2.1
        ((((Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hu).2.2).trans
          (Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hv).2.2).symm).add_right_cancel' c).add_right_cancel' b)
      rw [← Nat.div_add_mod u d, ← Nat.div_add_mod v d, this, show u/d = v/d from h]

lemma choose_t {k b B : ℕ} (hk : 8 ≤ k) (hB : k ≤ B) :
    ∃ t < B^3, ∀ i < k, ∀ q ∈ Ioc 1 B, ¬((q^(k+4)).Coprime B ∧ q^(k+4) ∣ B*t+b+(i+1)) := by
  by_contra! h
  have hs : range (B^3) ⊆ (range k).biUnion fun i => (Ioc 1 B).biUnion fun q =>
      {t ∈ range (B^3) | (q^(k+4)).Coprime B ∧ q^(k+4) ∣ B*t+b+(i+1)} := fun t ht => by
    obtain ⟨i, hi, q, hq, h⟩ := h t (mem_range.1 ht)
    simp only [mem_biUnion, mem_filter, mem_range] at ht ⊢
    exact ⟨i, hi, q, hq, ht, h⟩
  have h1 (i) : (∑ q ∈ Ioc 1 B, (#{t ∈ range (B^3) | (q^(k+4)).Coprime B ∧ q^(k+4) ∣ B*t+b+(i+1)} : ℝ))
      ≤ B^3/(4*k) + B := by
    calc _ ≤ ∑ q ∈ Ioc 1 B, ((B:ℝ)^3/(4*k) * ((q:ℝ)^2)⁻¹ + 1) := sum_le_sum fun q hq => by
          have hq2 : 2 ≤ q := (mem_Ioc.1 hq).1
          have h4 : 4*k*q^2 ≤ q^(k+4) := calc
            4*k*q^2 ≤ q^2*q^k*q^2 := Nat.mul_le_mul_right _
              (Nat.mul_le_mul (by nlinarith) (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hq2 k)))
            _ = _ := by ring
          calc _ ≤ ((B^3/q^(k+4)+1 : ℕ) : ℝ) := by exact_mod_cast ap
            _ ≤ (B:ℝ)^3/(q:ℝ)^(k+4) + 1 := by push_cast; gcongr; exact_mod_cast Nat.cast_div_le
            _ ≤ _ := by rw [← div_eq_mul_inv, div_div]; gcongr; exact_mod_cast h4
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add (mul_le_of_le_one_right (by positivity)
          ((sum_Ioc_inv_sq_le_sub (α := ℝ) one_ne_zero (by omega)).trans (by simp))) (by simp)
  have h2 := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun i _ => card_biUnion_le))
  rw [card_range] at h2
  have h3 : ((B^3 : ℕ):ℝ) ≤ ∑ i ∈ range k, ((B:ℝ)^3/(4*k) + B) := by
    refine le_trans ?_ (sum_le_sum fun i _ => h1 i); exact_mod_cast h2
  have hk0 : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have : (k:ℝ) * ((B:ℝ)^3/(4*k) + B) = B^3/4 + k*B := by field_simp
  rw [sum_const, card_range, nsmul_eq_mul, this] at h3
  push_cast at h3
  have hkB : (k:ℝ) ≤ B := by exact_mod_cast hB
  have hB8 : (8:ℝ) ≤ B := by exact_mod_cast hk.trans hB
  nlinarith [mul_le_mul_of_nonneg_right hkB (by positivity : (0:ℝ) ≤ B),
    mul_le_mul_of_nonneg_right hB8 (by positivity : (0:ℝ) ≤ B*B), mul_le_mul hB8 hB8 (by norm_num) (by positivity)]

lemma run (Q : ℕ) (hπ : 32 ≤ Q.primeCounting) : ∃ n, n + Q.primeCounting/4 ≤ ((4^Q)^Q)^5 ∧
    (Set.Ioc n (n + Q.primeCounting/4)).InjOn Erdos945.τ := by
  generalize hk : Q.primeCounting / 4 = k
  obtain ⟨p, hp⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k)
    (s := Nat.primesLE Q \ range (k+6)) (by
      have := card_le_card_sdiff_add_card (s := Nat.primesLE Q) (t := range (k+6))
      rw [Nat.primesLE_card_eq_primeCounting, card_range] at this; rw [Fintype.card_fin]; omega)
  have hm (i) : (p i ≤ Q ∧ (p i).Prime) ∧ k+6 ≤ p i := by simpa [Nat.mem_primesLE] using hp ⟨i, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, ∏ i, p i ^ p i = B := ⟨_, rfl⟩
  have hD (i) : p i ^ p i ∣ B := hB ▸ dvd_prod_of_mem _ (mem_univ i)
  have hB0 : 0 < B := hB ▸ prod_pos fun i _ => pow_pos (hm i).1.2.pos _
  have hkB : k ≤ B := by
    have i : Fin k := ⟨0, by omega⟩
    have := Nat.le_of_dvd hB0 (hD i)
    have : p i < p i ^ p i := Nat.lt_pow_self (hm i).1.2.one_lt
    have := (hm i).2
    omega
  have hBQ : B ≤ (4^Q)^Q := by
    have hpd : ∏ i, p i ∣ primorial Q := calc
      ∏ i, p i = ∏ x ∈ univ.map p, x := (prod_map univ p fun x => x).symm
      _ ∣ _ := prod_dvd_prod_of_subset _ _ _ fun q hq => by
        obtain ⟨i, -, rfl⟩ := mem_map.1 hq
        simpa [Nat.lt_succ_iff] using (hm i).1
    rw [← hB]
    calc ∏ i, p i ^ p i ≤ ∏ i, p i ^ Q :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => Nat.pow_le_pow_right (hm i).1.2.pos (hm i).1.1
      _ = (∏ i, p i)^Q := prod_pow _ _ _
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.le_of_dvd (primorial_pos Q) hpd).trans (primorial_le_four_pow Q)) Q
  have hco : Set.Pairwise (univ : Finset (Fin k)) (Nat.Coprime on fun i => p i ^ p i) :=
    fun i _ j _ hij => ((Nat.coprime_primes (hm i).1.2 (hm j).1.2).2 (p.injective.ne hij)).pow _ _
  have hne : ∀ i ∈ (univ : Finset (Fin k)), p i ^ p i ≠ 0 := fun i _ => pow_ne_zero _ (hm i).1.2.ne_zero
  let C := Nat.chineseRemainderOfFinset (fun i => p i ^ (p i - 1) - (i.1+1)) _ _ hne hco
  let c := C.1
  have hc : c < B := by rw [← hB]; exact Nat.chineseRemainderOfFinset_lt_prod _ _ hne hco
  obtain ⟨t, ht, hav⟩ := choose_t (b := c) (by omega) hkB
  set n := B*t + c with hn
  have hcon (i : Fin k) : n + (i.1+1) ≡ p i ^ (p i - 1) [MOD p i ^ p i] := by
    have := ((Nat.modEq_zero_iff_dvd.2 ((hD i).trans (dvd_mul_right B t))).add
      (C.2 i (mem_univ _))).add_right (i.1+1)
    have hle : i.1 + 1 ≤ p i ^ (p i - 1) := by
      have := Nat.le_self_pow (show p i - 1 ≠ 0 by have := (hm i).2; omega) (p i)
      have := (hm i).2; have := i.2; omega
    simpa only [zero_add, Nat.sub_add_cancel hle] using this
  have hz (i : Fin k) : n + (i.1+1) ≠ 0 := by omega
  have hfact (i : Fin k) : (n + (i.1+1)).factorization (p i) + 1 = p i := by
    have h1 := ((hm i).1.2.pow_dvd_iff_le_factorization (hz i)).1
      (((hcon i).dvd_iff (pow_dvd_pow _ (Nat.sub_le _ _))).2 dvd_rfl)
    have h2 : ¬ p i ^ p i ∣ n + (i.1+1) := by
      rw [(hcon i).dvd_iff dvd_rfl]
      exact Nat.not_dvd_of_pos_of_lt (pow_pos (hm i).1.2.pos _)
        (Nat.pow_lt_pow_right (hm i).1.2.one_lt (by have := (hm i).2; omega))
    rw [(hm i).1.2.pow_dvd_iff_le_factorization (hz i)] at h2
    omega
  have hdpi (i : Fin k) : p i ∣ n + (i.1+1) :=
    Nat.dvd_of_factorization_pos (by have := hfact i; have := (hm i).2; omega)
  have hnle : n + k ≤ B^5 := by
    have := Nat.mul_le_mul_left B (Nat.succ_le_of_lt ht)
    have := Nat.mul_le_mul_left (B^4) (show 2 ≤ B by omega)
    have := Nat.le_self_pow (n := 4) (by norm_num) B
    nlinarith
  have hself (i : Fin k) : p i ∣ Erdos945.τ (n + (i.1+1)) := by
    rw [Erdos945.τ, Nat.card_divisors (hz i)]
    simpa only [hfact] using dvd_prod_of_mem (fun q => (n+(i.1+1)).factorization q + 1)
      (Nat.mem_primeFactors.2 ⟨(hm i).1.2, hdpi i, hz i⟩)
  have hmark (i j : Fin k) (h : p j ∣ Erdos945.τ (n + (i.1+1))) : j = i := by
    rw [Erdos945.τ, Nat.card_divisors (hz i)] at h
    obtain ⟨q, hq, hv⟩ := (hm j).1.2.prime.exists_mem_finset_dvd h
    have hq' := Nat.prime_of_mem_primeFactors hq
    by_cases he : q = p i
    · rw [he, hfact] at hv
      exact p.injective ((Nat.prime_dvd_prime_iff_eq (hm j).1.2 (hm i).1.2).1 hv)
    exfalso
    have hd : q^(k+4) ∣ n + (i.1+1) := (pow_dvd_pow q (by
      have := Nat.le_of_dvd (Nat.succ_pos _) hv; have := (hm j).2; omega)).trans (Nat.ordProj_dvd _ q)
    have hqB : q ≤ B := (Nat.pow_le_pow_iff_left (by norm_num : 5 ≠ 0)).1
      ((Nat.pow_le_pow_right hq'.pos (by omega)).trans ((Nat.le_of_dvd (by omega) hd).trans (by omega)))
    refine hav i i.2 q (mem_Ioc.2 ⟨hq'.one_lt, hqB⟩) ⟨Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hq').2 fun hqd => ?_), hd⟩
    rw [← hB] at hqd
    obtain ⟨l, -, hl⟩ := hq'.prime.exists_mem_finset_dvd hqd
    have heq := (Nat.prime_dvd_prime_iff_eq hq' (hm l).1.2).1 (hq'.dvd_of_dvd_pow hl)
    have := (((Nat.modEq_zero_iff_dvd.2 (heq ▸ Nat.dvd_of_mem_primeFactors hq)).trans
      (Nat.modEq_zero_iff_dvd.2 (hdpi l)).symm).add_left_cancel' n).eq_of_lt_of_lt
        (by have := (hm l).2; omega) (by have := (hm l).2; omega)
    exact he (heq.trans (congrArg p (Fin.ext (by omega))))
  refine ⟨n, hnle.trans (Nat.pow_le_pow_left hBQ 5), fun x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ hxy => ?_⟩
  have := hmark ⟨y-n-1, by omega⟩ ⟨x-n-1, by omega⟩ (by
    have := hself ⟨x-n-1, by omega⟩
    simp only at this ⊢
    rwa [show n + (x-n-1+1) = x by omega, hxy, ← show n + (y-n-1+1) = y by omega] at this)
  simp at this
  omega

end E945

open E945 Erdos945 in
theorem OMA.solution : type_of% @Erdos945.erdos_945.variants.lower_bound := by
  let Q (x : ℕ) := ⌊√(log x)/10⌋₊
  have hlog : Tendsto (fun x : ℕ => log x) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hQ : Tendsto Q atTop atTop := tendsto_nat_floor_atTop.comp <|
    (tendsto_sqrt_atTop.comp hlog).atTop_div_const (by norm_num)
  apply Asymptotics.IsBigO.of_bound 500
  filter_upwards [(Nat.tendsto_primeCounting.comp hQ).eventually_ge_atTop 32, hQ.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop 4, eventually_gt_atTop 0, (tendsto_atTop_add_const_right _ 1
    (tendsto_natCast_atTop_atTop.comp hQ)).eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/8))]
    with x hπ h2 hl hx hh
  have hh' : log ((Q x:ℝ)+1) ≤ 1/8 * ((Q x:ℝ)+1) :=
    (le_abs_self _).trans (by simpa [abs_of_nonneg (by positivity : (0:ℝ) ≤ (Q x:ℝ)+1)] using hh)
  have hπ' : 32 ≤ (Q x).primeCounting := hπ
  have hfl : (Q x:ℝ) ≤ √(log x)/10 := Nat.floor_le (by positivity)
  have hfl' : √(log x)/10 < Q x + 1 := Nat.lt_floor_add_one _
  obtain ⟨n, hn, hi⟩ := run (Q x) hπ'
  set q := Q x
  have hq : (2:ℝ) ≤ q := by exact_mod_cast h2
  have hs := sq_sqrt (show 0 ≤ log x by linarith)
  have hs0 := sqrt_nonneg (log x)
  have h2s : 2 ≤ √(log x) := by nlinarith
  have hfit : ((4^q)^q)^5 ≤ x := by
    have : log ((((4:ℝ)^q)^q)^5) ≤ log x := by
      rw [Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul hfl hfl (by positivity) (by positivity), mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)) (by positivity : (0:ℝ) ≤ q*q)]
    exact_mod_cast (Real.log_le_log_iff (by positivity) (by exact_mod_cast hx)).1 this
  have hkF : q.primeCounting/4 ≤ F x := le_csSup ⟨x, fun j ⟨u, hu, _⟩ => by
    have : u + j ≤ x := by exact_mod_cast hu
    omega⟩ ⟨n, by exact_mod_cast hn.trans hfit, hi⟩
  have hlq : 0 < log q := log_pos (by linarith)
  have hll : 0 < log (log x) := log_pos (by linarith)
  have hqq : log q ≤ log (log x) := log_le_log (by linarith) (by nlinarith [mul_le_mul_of_nonneg_right h2s hs0])
  have hπF : (q.primeCounting:ℝ) ≤ 8 * F x := by exact_mod_cast (by omega : q.primeCounting ≤ 8 * F x)
  have hpi := (div_le_iff₀ hlq).1 (Chebyshev.pi_ge q)
  rw [norm_of_nonneg (div_nonneg hs0 hll.le), norm_of_nonneg (by positivity), div_le_iff₀ hll]
  nlinarith [mul_le_mul hπF hqq hlq.le (by positivity),
    mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : (0:ℝ) ≤ q)]
