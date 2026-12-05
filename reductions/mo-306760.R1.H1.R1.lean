import OMAReductions.R_mo_306760_R1

/- Divisor-product bijection adapted from upstream
Erdos1052.erdos_1052.R3.H2.R1.H2.R4.H2.R2 at 95a11934fd. -/
namespace NonunitaryFormula

open Finset Nat
open scoped ArithmeticFunction.sigma

private lemma prod_primePow_dvd_self {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ (n.factorization p)) * (∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)) = n := by
  have hpart : T ∪ (n.primeFactors \ T) = n.primeFactors := Finset.union_sdiff_of_subset hT
  have hdisj : Disjoint T (n.primeFactors \ T) := Finset.disjoint_sdiff
  rw [← Finset.prod_union hdisj, hpart]
  have hfac := Nat.prod_factorization_pow_eq_self hn
  simpa [Finsupp.prod, Nat.support_factorization] using hfac

private lemma prime_dvd_prod_primePow_iff {n : ℕ} {T : Finset ℕ}
    (hT : T ⊆ n.primeFactors) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ p ∈ T, p ^ (n.factorization p) ↔ q ∈ T := by
  constructor
  · intro hdvd
    obtain ⟨p, hpT, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hdvd
    have hq_dvd_p : q ∣ p := hq.dvd_of_dvd_pow hqp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hT hpT)
    have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp hq_dvd_p
    exact hEq ▸ hpT
  · intro hqT
    have hq_pos : 0 < n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hq
        (Nat.mem_primeFactors.mp (hT hqT)).2.2
        (Nat.dvd_of_mem_primeFactors (hT hqT))
    exact dvd_trans (dvd_pow_self q hq_pos.ne') (Finset.dvd_prod_of_mem _ hqT)

private lemma unitary_divisors_sum_eq_prod {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ (n.factorization p)) := by
  classical
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p ^ (n.factorization p)) ?_ ?_ ?_ ?_
  · intro T hT
    have hTsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp hT
    have hmul := prod_primePow_dvd_self hn.ne' hTsub
    set d := ∏ p ∈ T, p ^ (n.factorization p)
    set e := ∏ p ∈ n.primeFactors \ T, p ^ (n.factorization p)
    have hd_pos : 0 < d := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hTsub hp)).pos _
    have hd_dvd : d ∣ n := ⟨e, hmul.symm⟩
    have hd_le : d ≤ n := Nat.le_of_dvd hn hd_dvd
    have hdiv : n / d = e := by
      rw [← hmul, Nat.mul_div_cancel_left _ hd_pos]
    have hcop : d.Coprime (n / d) := by
      rw [hdiv]
      refine Nat.coprime_of_dvd fun q hq hqd hqe => ?_
      have hqT : q ∈ T := (prime_dvd_prod_primePow_iff hTsub hq).mp hqd
      have hqS : q ∈ n.primeFactors \ T :=
        (prime_dvd_prod_primePow_iff Finset.sdiff_subset hq).mp hqe
      exact (Finset.mem_sdiff.mp hqS).2 hqT
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_dvd, hcop⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have hsub1 : T₁ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₁
    have hsub2 : T₂ ⊆ n.primeFactors := Finset.mem_powerset.mp hT₂
    ext q
    constructor
    · intro hq1
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub1 hq1)
      have hdvd1 : q ∣ ∏ p ∈ T₁, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub1 hq_prime).mpr hq1
      rw [hEq] at hdvd1
      exact (prime_dvd_prod_primePow_iff hsub2 hq_prime).mp hdvd1
    · intro hq2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hsub2 hq2)
      have hdvd2 : q ∣ ∏ p ∈ T₂, p ^ (n.factorization p) :=
        (prime_dvd_prod_primePow_iff hsub2 hq_prime).mpr hq2
      rw [← hEq] at hdvd2
      exact (prime_dvd_prod_primePow_iff hsub1 hq_prime).mp hdvd2
  · intro d hd
    obtain ⟨hdIcc, hd_dvd, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
    let T := n.primeFactors.filter (fun p => p ∣ d)
    refine ⟨T, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hd_fac := Nat.prod_factorization_pow_eq_self hd_pos.ne'
    have hpf_eq : d.primeFactors = T := by
      ext p
      simp only [T, Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hpd, _⟩
        exact ⟨⟨hp, dvd_trans hpd hd_dvd, hn.ne'⟩, hpd⟩
      · rintro ⟨⟨hp, _, _⟩, hpd⟩
        exact ⟨hp, hpd, hd_pos.ne'⟩
    have hval_eq : ∀ p ∈ T, n.factorization p = d.factorization p := by
      intro p hpT
      obtain ⟨hpn, hpd⟩ := Finset.mem_filter.mp hpT
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hnot : ¬ p ∣ n / d := fun hpq =>
        hp_prime.not_dvd_one (hd_cop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpq)
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hq_ne : n / d ≠ 0 := fun h0 => by rw [h0, mul_zero] at hmul; exact hn.ne' hmul.symm
      rw [← hmul, Nat.factorization_mul hd_pos.ne' hq_ne, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    rw [← hd_fac]
    simpa [Finsupp.prod, Nat.support_factorization, hpf_eq] using
      Finset.prod_congr rfl fun p hp => by rw [hval_eq p hp]
  · intro _ _; rfl

/-- Nonunitary perfection in terms of ordinary and unitary divisor products. -/
theorem product_identity {n : ℕ} (hn : 0 < n)
    (h : ∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d = n) :
    ∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i =
      n + ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d)) =
      (Finset.Icc 1 n).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdn, hcop⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.pos_of_mem_divisors hdn, Nat.divisor_le hdn⟩, Nat.dvd_of_mem_divisors hdn, hcop⟩
    · intro hd
      obtain ⟨_, hdiv, hcop⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn.ne'⟩, hcop⟩
  have he := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d.Coprime (n / d)) id
  simp only [id_eq] at he
  rw [hset, unitary_divisors_sum_eq_prod hn, h] at he
  have hex := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k:=1) hn.ne'
  rw [ArithmeticFunction.sigma_one_apply] at hex
  simp only [mul_one] at hex
  rw [← hex, ← he]
  exact Nat.add_comm _ _

end NonunitaryFormula



namespace NonunitaryThree

theorem ratio_antitone {p q r x y z x' y' z' : ℚ}
    (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hx' : x' ≤ 1) (hy' : y' ≤ 1) (hz' : z' ≤ 1)
    (he₁ : x ≤ x') (he₂ : y ≤ y') (he₃ : z ≤ z') :
    (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) p q r x' y' z' ≤ (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) p q r x y z := by
  have ha (v t : ℚ) (hv : 1 < v) (ht : t ≤ 1) : 0 ≤ (v-t)/(v-1) :=
    div_nonneg (by linarith) (by linarith)
  have hcomp (v t u : ℚ) (hv : 1 < v) (htu : t ≤ u) :
      (v-u)/(v-1) ≤ (v-t)/(v-1) :=
    (div_le_div_iff_of_pos_right (by linarith)).mpr (by linarith)
  apply sub_le_sub
  · exact mul_le_mul
      (mul_le_mul (hcomp p x x' hp he₁) (hcomp q y y' hq he₂)
        (ha q y' hq hy') (ha p x hp (he₁.trans hx')))
      (hcomp r z z' hr he₃) (ha r z' hr hz')
      (mul_nonneg (ha p x hp (he₁.trans hx')) (ha q y hq (he₂.trans hy')))
  · exact mul_le_mul
      (mul_le_mul (show 1+x ≤ 1+x' by linarith) (show 1+y ≤ 1+y' by linarith)
        (by linarith) (by linarith))
      (show 1+z ≤ 1+z' by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))


private theorem enclosure {p : ℚ} (hp : 1 < p) {e : ℕ}
    (he : Even e) (h2 : 2 ≤ e) : ∃ i : Fin 3, (fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) p i ≤ 1 / p^e ∧ 1 / p^e ≤ (fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) p i := by
  have hr : e=2 ∨ e=4 ∨ 6≤e := by
    obtain ⟨k,hk⟩ := he
    omega
  rcases hr with rfl | rfl | h6
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · refine ⟨2, by norm_num; positivity, ?_⟩
    change (1:ℚ) / p^e ≤ 1 / p^6
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hp.le h6)

private theorem low_nonneg {p : ℚ} (hp : 1 < p) (i : Fin 3) : 0 ≤ (fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) p i := by
  dsimp only
  split <;> positivity

private theorem high_le_one {p : ℚ} (hp : 1 < p) (i : Fin 3) : (fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) p i ≤ 1 := by
  have hn : (1:ℚ) ≤ p ^ (2 * (i.val + 1)) := one_le_pow₀ hp.le
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hn)

set_option maxRecDepth 10000 in
private theorem certificate : ∀ a i j k : Fin 3,
    (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) 3 5 ((![7, 11, 13] : Fin 3 → ℚ) a) ((fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) 3 i) ((fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) 5 j) ((fun (p : ℚ) (i : Fin 3) => if i.val < 2 then 1 / p ^ (2 * (i.val + 1)) else 0) ((![7, 11, 13] : Fin 3 → ℚ) a) k) < 1 ∨
    1 < (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) 3 5 ((![7, 11, 13] : Fin 3 → ℚ) a) ((fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) 3 i) ((fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) 5 j) ((fun (p : ℚ) (i : Fin 3) => 1 / p ^ (2 * (i.val + 1))) ((![7, 11, 13] : Fin 3 → ℚ) a) k) := by decide +kernel

theorem excludes_three_prime_boxes (a : Fin 3) {e f g : ℕ}
    (he : Even e) (hf : Even f) (hg : Even g)
    (he2 : 2 ≤ e) (hf2 : 2 ≤ f) (hg2 : 2 ≤ g) :
    (fun (p q r x y z : ℚ) =>
      (p - x) / (p - 1) * ((q - y) / (q - 1)) * ((r - z) / (r - 1)) -
        (1 + x) * (1 + y) * (1 + z)) 3 5 ((![7, 11, 13] : Fin 3 → ℚ) a) (1/3^e) (1/5^f) (1/((![7, 11, 13] : Fin 3 → ℚ) a)^g) ≠ 1 := by
  have h3 : (1:ℚ) < 3 := by decide
  have h5 : (1:ℚ) < 5 := by decide
  have ht : (1:ℚ) < (![7, 11, 13] : Fin 3 → ℚ) a := (by decide : ∀ a : Fin 3, 1 < (![7, 11, 13] : Fin 3 → ℚ) a) a
  obtain ⟨i, hei, hie⟩ := enclosure h3 he he2
  obtain ⟨j, hfj, hjf⟩ := enclosure h5 hf hf2
  obtain ⟨k, hgk, hkg⟩ := enclosure ht hg hg2
  have hle := ratio_antitone h3 h5 ht (low_nonneg h3 i) (low_nonneg h5 j) (low_nonneg ht k)
    (hie.trans (high_le_one h3 i)) (hjf.trans (high_le_one h5 j)) (hkg.trans (high_le_one ht k))
    hei hfj hgk
  have hge := ratio_antitone h3 h5 ht ((low_nonneg h3 i).trans hei) ((low_nonneg h5 j).trans hfj)
    ((low_nonneg ht k).trans hgk) (high_le_one h3 i) (high_le_one h5 j) (high_le_one ht k)
    hie hjf hkg
  intro heq
  rcases certificate a i j k with h | h
  · rw [heq] at hle
    exact (not_lt_of_ge hle) h
  · rw [heq] at hge
    exact (not_lt_of_ge hge) h




open Finset
open NonunitaryFormula
open scoped ArithmeticFunction.sigma

private theorem geom_ratio (p : ℚ) (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range (e+1), p^i)/p^e = (p-1/p^e)/(p-1) := by
  have hh := geom_sum_mul p (e+1)
  rw [pow_succ] at hh
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p-1 ≠ 0 := by linarith
  field_simp [hp0,hp1]
  linarith only [hh]

theorem no_perfect_three_named_primes {n r : ℕ} (a : Fin 3) (hr : (r : ℚ) = (![7, 11, 13] : Fin 3 → ℚ) a)
    (hn : 0 < n) (hset : n.primeFactors = {3, 5, r})
    (he : Even (n.factorization 3)) (hf : Even (n.factorization 5))
    (hg : Even (n.factorization r)) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro h
  have hr3 : r ≠ 3 := by
    intro heq
    subst r
    fin_cases a <;> norm_num at hr
  have hr5 : r ≠ 5 := by
    intro heq
    subst r
    fin_cases a <;> norm_num at hr
  have hpR : 1 < (r:ℚ) := hr ▸ (by decide : ∀ a : Fin 3, 1 < (![7, 11, 13] : Fin 3 → ℚ) a) a
  let e := n.factorization 3
  let f := n.factorization 5
  let g := n.factorization r
  have he2 : 2 ≤ e := by
    have hm : 3 ∈ n.primeFactors := by rw [hset]; simp
    have he' : 0 < e := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hm) hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    obtain ⟨v,hv⟩ := he
    change e=v+v at hv
    omega
  have hf2 : 2 ≤ f := by
    have hm : 5 ∈ n.primeFactors := by rw [hset]; simp
    have hf' : 0 < f := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hm) hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    obtain ⟨v,hv⟩ := hf
    change f=v+v at hv
    omega
  have hg2 : 2 ≤ g := by
    have hm : r ∈ n.primeFactors := by rw [hset]; simp
    have hg' : 0 < g := Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hm) hn.ne' (Nat.dvd_of_mem_primeFactors hm)
    obtain ⟨v,hv⟩ := hg
    change g=v+v at hv
    omega
  have expand (F : ℕ → ℕ) : ∏ p ∈ n.primeFactors, F p = F 3 * (F 5 * F r) := by
    rw [hset, Finset.prod_insert (by simp [hr3.symm]), Finset.prod_insert (by simp [hr5.symm]),
      Finset.prod_singleton]
  have hn' : n = 3^e * (5^f * r^g) := by
    rw [Nat.prod_primeFactors_pow_factorization hn.ne', expand]
  have hnq : (n:ℚ) = 3^e * (5^f * (r:ℚ)^g) := by exact_mod_cast hn'
  have heq := product_identity hn h
  simp only [expand] at heq
  change (∑ i ∈ range (e+1), 3^i) * ((∑ i ∈ range (f+1), 5^i) *
    ∑ i ∈ range (g+1), r^i) = n + (1+3^e)*((1+5^f)*(1+r^g)) at heq
  have hq : (∑ i ∈ range (e+1), (3:ℚ)^i) * ((∑ i ∈ range (f+1), (5:ℚ)^i) *
    ∑ i ∈ range (g+1), (r:ℚ)^i) = (n:ℚ) + (1+3^e)*((1+5^f)*(1+(r:ℚ)^g)) := by
    exact_mod_cast heq
  have hnormalize (p : ℚ) (hp : 1 < p) (t : ℕ) : (1+p^t)/p^t = 1+1/p^t := by
    rw [add_div, div_self (pow_ne_zero _ (by linarith))]
    ring
  have hdiv := congrArg (fun u : ℚ => u / (3^e * (5^f * (r:ℚ)^g))) hq
  rw [add_div, ← hnq, div_self (by positivity : (n:ℚ) ≠ 0), hnq] at hdiv
  simp only [mul_div_mul_comm] at hdiv
  rw [geom_ratio 3 (by norm_num), geom_ratio 5 (by norm_num), geom_ratio _ hpR] at hdiv
  rw [hnormalize 3 (by norm_num), hnormalize 5 (by norm_num), hnormalize _ hpR] at hdiv
  have hcert := excludes_three_prime_boxes a he hf hg he2 hf2 hg2
  apply hcert
  rw [← hr]
  linarith only [hdiv]

private theorem sum_powers_bound {b p : ℕ} (hb : 1 ≤ b) (hp : b ≤ p) (e : ℕ) :
    (b - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤ b * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hm := Nat.mul_le_mul_left (p ^ e) hp
    calc
      _ ≤ b * p ^ e + (b - 1) * (p ^ e * p) := Nat.add_le_add_right ih _
      _ ≤ (p ^ e * p) + (b - 1) * (p ^ e * p) := Nat.add_le_add_right (by simpa [Nat.mul_comm] using hm) _
      _ = b * (p ^ e * p) := by rw [← one_add_mul, show 1 + (b - 1) = b by omega]

private theorem pri_ge_five {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) (h3 : p ≠ 3) :
    5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hpo := (Nat.odd_iff.mp (hpp.odd_of_ne_two hp2))
  have ht := hpp.two_le
  omega


private theorem sigma_bound_three {n q r B C : ℕ} (hn : 0 < n)
    (hset : n.primeFactors = {3,q,r}) (hq3 : q ≠ 3) (hr3 : r ≠ 3) (hqr : q ≠ r)
    (hb : 1 ≤ B) (hc : 1 ≤ C) (hqB : B ≤ q) (hrC : C ≤ r) :
    (2*(B-1)*(C-1)) * σ 1 n ≤ (3*B*C) * n := by
  let a := fun p : ℕ => σ 1 (p ^ n.factorization p)
  let b := fun p : ℕ => p ^ n.factorization p
  have expand (F : ℕ → ℕ) : ∏ p ∈ n.primeFactors, F p = F 3 * (F q * F r) := by
    rw [hset, Finset.prod_insert (by simp [hq3.symm,hr3.symm]),
      Finset.prod_insert (by simp [hqr]), Finset.prod_singleton]
  have hσ : σ 1 n = a 3 * (a q * a r) := by
    calc
      _ = ∏ p ∈ n.primeFactors, a p :=
        ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn.ne'
      _ = _ := expand a
  have hn' : n = b 3 * (b q * b r) := by
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').trans (expand b)
  have h3 : 2*a 3 ≤ 3*b 3 := by
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
    exact sum_powers_bound (b:=3) (p:=3) (by decide) (by decide) _
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hq : (B-1)*a q ≤ B*b q := by
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hqp]
    exact sum_powers_bound hb hqB _
  have hr : (C-1)*a r ≤ C*b r := by
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hrp]
    exact sum_powers_bound hc hrC _
  calc
    _ = (2*a 3)*(((B-1)*a q)*((C-1)*a r)) := by rw [hσ]; ring
    _ ≤ (3*b 3)*((B*b q)*(C*b r)) := Nat.mul_le_mul h3 (Nat.mul_le_mul hq hr)
    _ = _ := by rw [hn']; ring

private theorem contradiction_sigma {n : ℕ} (hn : 0 < n)
    (h : ∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d = n)
    (hσ : σ 1 n < 2*n) : False := by
  have hsub : n.divisors.filter (fun d => ¬ d.Coprime (n / d)) ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdv, hdnc⟩ := Finset.mem_filter.mp hd
    have hne : d ≠ n := by
      rintro rfl
      rw [Nat.div_self hn] at hdnc
      exact hdnc (by simp)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hdv,
      lt_of_le_of_ne (Nat.divisor_le hdv) hne⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hσ
  omega

theorem no_odd_three_primes {n : ℕ} (hn : 0 < n) (ho : Odd n) (hsq : IsSquare n)
    (hthree : 3 ∈ n.primeFactors) (hcard : n.primeFactors.card = 3) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro hnPerfect
  have hcard2 : (n.primeFactors.erase 3).card = 2 := by
    rw [Finset.card_erase_of_mem hthree, hcard]
  obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp hcard2
  have hsorted : ∃ q r : ℕ, q < r ∧ n.primeFactors.erase 3 = {q,r} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,y,h,hpair⟩
    · exact ⟨y,x,h,by simpa only [Finset.pair_comm] using hpair⟩
  obtain ⟨q,r,hqr,hpair⟩ := hsorted
  have hqmem : q ∈ n.primeFactors.erase 3 := by rw [hpair]; simp
  have hrmem : r ∈ n.primeFactors.erase 3 := by rw [hpair]; simp
  have hq3 : q ≠ 3 := (Finset.mem_erase.mp hqmem).1
  have hr3 : r ≠ 3 := (Finset.mem_erase.mp hrmem).1
  have hqS := (Finset.mem_erase.mp hqmem).2
  have hrS := (Finset.mem_erase.mp hrmem).2
  have hq5 := pri_ge_five ho hqS hq3
  have hr5 := pri_ge_five ho hrS hr3
  have hset : n.primeFactors = {3,q,r} := by
    rw [← hpair, Finset.insert_erase hthree]
  have hrprime := Nat.prime_of_mem_primeFactors hrS
  have hqprime := Nat.prime_of_mem_primeFactors hqS
  by_cases hq' : q = 5
  · subst q
    by_cases hr17 : 17 ≤ r
    · apply contradiction_sigma hn hnPerfect
      have hb := sigma_bound_three hn hset hq3 hr3 hqr.ne
        (B:=5) (C:=17) (by decide) (by decide) le_rfl hr17
      norm_num at hb
      omega
    · have hrk : r=7 ∨ r=11 ∨ r=13 := by
        interval_cases r <;> norm_num at hrprime <;> norm_num
      have heven (p : ℕ) : Even (n.factorization p) := by
        obtain ⟨m,hm⟩ := hsq
        have hm0 : m ≠ 0 := by
          intro hz
          simp [hz] at hm
          omega
        have hfac : n.factorization p = m.factorization p + m.factorization p := by
          rw [hm,Nat.factorization_mul hm0 hm0,Finsupp.add_apply]
        exact ⟨m.factorization p,hfac⟩
      rcases hrk with rfl | rfl | rfl
      · exact no_perfect_three_named_primes 0 (by decide) hn hset (heven 3) (heven 5) (heven 7) hnPerfect
      · exact no_perfect_three_named_primes 1 (by decide) hn hset (heven 3) (heven 5) (heven 11) hnPerfect
      · exact no_perfect_three_named_primes 2 (by decide) hn hset (heven 3) (heven 5) (heven 13) hnPerfect
  · have hq7 : 7 ≤ q := by
      by_contra! ht
      have hq6 : q = 6 := by omega
      subst q
      exact (by decide : ¬ Nat.Prime 6) hqprime
    have hr11 : 11 ≤ r := by
      by_contra! ht
      interval_cases r <;> (norm_num at hrprime <;> omega)
    apply contradiction_sigma hn hnPerfect
    have hb := sigma_bound_three hn hset hq3 hr3 hqr.ne
      (B:=7) (C:=11) (by decide) (by decide) hq7 hr11
    norm_num at hb
    omega

end NonunitaryThree



open scoped BigOperators ArithmeticFunction.sigma

namespace NonunitaryFour

/-- Adjoining factors whose ordinary local sum dominates their unitary local sum
cannot bring a normalized difference above one back down to one. -/
theorem pruneAbove {sLo uHi s u S U : ℚ}
    (hs : sLo ≤ s) (hu : u ≤ uHi) (hn : 0 ≤ u)
    (hU : 1 ≤ U) (hSU : U ≤ S) (hcut : 1 < sLo - uHi) :
    1 < s * S - u * U := by
  have hdiff : 1 < s - u := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ U := by linarith
  calc
    1 < s - u := hdiff
    _ ≤ (s - u) * U := le_mul_of_one_le_right (by linarith) hU
    _ = s * U - u * U := by ring
    _ ≤ s * S - u * U := sub_le_sub_right (mul_le_mul_of_nonneg_left hSU hs0) _

/-- For a fixed number of remaining factors, a uniform ordinary ratio bound
gives an upper bound on the normalized difference. -/
theorem pruneBelow {sHi uLo s u S U K : ℚ}
    (hs : s ≤ sHi) (hs0 : 0 ≤ s) (hu : uLo ≤ u) (hu0 : 0 ≤ u)
    (hS : S ≤ K) (hK : 0 ≤ K) (hU : 1 ≤ U)
    (hcut : sHi * K - uLo < 1) : s * S - u * U < 1 := by
  have hs' : s * S ≤ sHi * K := (mul_le_mul_of_nonneg_left hS hs0).trans
    (mul_le_mul_of_nonneg_right hs hK)
  have hu' : uLo ≤ u * U := hu.trans (le_mul_of_one_le_right hu0 hU)
  linarith

theorem tailRatio {p q : ℚ} (hp : 1 < p) (hpq : p ≤ q) :
    q / (q - 1) ≤ p / (p - 1) := by
  have hq : 1 < q := hp.trans_le hpq
  apply (div_le_div_iff₀ (by linarith : 0 < q - 1)
    (by linarith : 0 < p - 1)).mpr
  linarith only [hpq, show q * (p - 1) - p * (q - 1) = p - q by ring]

theorem localRatios {p x : ℚ} (hp : 1 < p) (hx0 : 0 ≤ x) (hx : x ≤ 1/p^2) :
    1 ≤ 1 + x ∧ 1 + x ≤ (p - x)/(p - 1) ∧ (p - x)/(p - 1) ≤ p/(p - 1) := by
  refine ⟨by linarith, ?_, ?_⟩
  · apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
    have hpp : 0 < p := by linarith
    have hpp' : 0 < p^2 := by positivity
    have hx' := (le_div_iff₀ hpp').mp hx
    nlinarith [mul_nonneg (show 0 ≤ p - 1 by linarith) (mul_nonneg hpp.le hx0)]
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem remainingBounds {ι : Type} (t : Finset ι) {s u : ι → ℚ} {K : ℚ}
    (hu : ∀ i ∈ t, 1 ≤ u i) (hs : ∀ i ∈ t, u i ≤ s i)
    (hK : ∀ i ∈ t, s i ≤ K) :
    1 ≤ ∏ i ∈ t, u i ∧ (∏ i ∈ t, u i) ≤ ∏ i ∈ t, s i ∧
      (∏ i ∈ t, s i) ≤ K^t.card := by
  have hu0 (i : ι) (hi : i ∈ t) : 0 ≤ u i := zero_le_one.trans (hu i hi)
  have hu' : (∏ _i ∈ t, (1 : ℚ)) ≤ ∏ i ∈ t, u i :=
    Finset.prod_le_prod (fun _ _ => zero_le_one) hu
  refine ⟨by simpa using hu', Finset.prod_le_prod hu0 hs, ?_⟩
  simpa using Finset.prod_le_prod (fun i hi => (hu0 i hi).trans (hs i hi)) hK


/-- In a sorted list, the discarded suffix satisfies the stopping predicate. -/
theorem memPrefixOrStop {l : List ℕ} {x : ℕ} (f : ℕ → Bool)
    (hmono : ∀ a b : ℕ, 3 ≤ a → a ≤ b → f a = true → f b = true)
    (hs : l.Pairwise (· ≤ ·)) (hlo : ∀ a ∈ l, 3 ≤ a) (hx : x ∈ l) :
    x ∈ l.takeWhile (fun a => !f a) ∨ f x = true := by
  induction l with
  | nil => simp at hx
  | cons head tail ih =>
    have ⟨hh, ht⟩ := List.pairwise_cons.mp hs
    cases he : f head with
    | false =>
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact Or.inl (by simp [List.takeWhile, he])
      · rcases ih ht (fun a ha => hlo a (List.mem_cons_of_mem _ ha)) hxt with hm | hf
        · exact Or.inl (by simp [List.takeWhile, he, hm])
        · exact Or.inr hf
    | true =>
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact Or.inr he
      · exact Or.inr (hmono head x (hlo head (List.mem_cons_self)) (hh x hxt) he)


theorem tooSmallMonotone {sHi uLo : ℚ} {r a b : ℕ}
    (hS : 0 ≤ sHi) (ha : 3 ≤ a) (hab : a ≤ b)
    (h : sHi*((a:ℚ)/((a:ℚ)-1))^r-uLo < 1) :
    sHi*((b:ℚ)/((b:ℚ)-1))^r-uLo < 1 := by
  have haq : (1:ℚ) < a := by exact_mod_cast (show 1 < a by omega)
  have habq : (a:ℚ) ≤ b := by exact_mod_cast hab
  have hbq := haq.trans_le habq
  have hb0 : (0:ℚ) ≤ b := Nat.cast_nonneg b
  have hdiv := tailRatio haq habq
  exact (sub_le_sub_right
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hb0 (sub_nonneg.mpr hbq.le)) hdiv _) hS)
    _).trans_lt h

end NonunitaryFour


open Finset
open scoped ArithmeticFunction.sigma

namespace NonunitaryFourFixed

theorem lowerRound {scale a m d : ℕ} (hs : 0 < scale) (hd : 0 < d)
    {x y : ℚ} (hx : (a:ℚ)/scale ≤ x) (hy : (m:ℚ)/d ≤ y)
    (hx0 : 0 ≤ x) : (↑(a*m/d) : ℚ)/scale ≤ x*y := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hquot : (↑(a*m/d) : ℚ) ≤ (a:ℚ)*m/d := by
    apply (le_div_iff₀ hd').mpr
    exact_mod_cast Nat.div_mul_le_self (a*m) d
  calc
    _ ≤ ((a:ℚ)*m/d)/scale := div_le_div_of_nonneg_right hquot hs'.le
    _ = ((a:ℚ)/scale)*((m:ℚ)/d) := by field_simp
    _ ≤ x*y := mul_le_mul hx hy (by positivity) hx0

theorem upperRound {scale a m d : ℕ} (hs : 0 < scale) (hd : 0 < d)
    {x y : ℚ} (hx : x ≤ (a:ℚ)/scale) (hy : y ≤ (m:ℚ)/d)
    (hy0 : 0 ≤ y) : x*y ≤ (↑(a*m/d+1) : ℚ)/scale := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hd' : (0:ℚ) < d := by exact_mod_cast hd
  have hquot : (a:ℚ)*m/d ≤ (↑(a*m/d+1) : ℚ) := by
    apply (div_le_iff₀ hd').mpr
    exact_mod_cast (Nat.lt_mul_div_succ (a*m) hd).le.trans_eq (Nat.mul_comm _ _)
  calc
    _ ≤ ((a:ℚ)/scale)*((m:ℚ)/d) := mul_le_mul hx hy hy0 (by positivity)
    _ = ((a:ℚ)*m/d)/scale := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hquot hs'.le

theorem belowIff {scale a u r p : ℕ} (hs : 0 < scale) (hp : 3 ≤ p) :
    a*p^r < (scale+u)*(p-1)^r ↔
      (a:ℚ)/scale*((p:ℚ)/((p:ℚ)-1))^r-(u:ℚ)/scale < 1 := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hp' : (1:ℚ) < p := by exact_mod_cast (show 1<p by omega)
  have hpc : (↑(p-1) : ℚ) = (p:ℚ)-1 := by
    simpa using (Nat.cast_sub (by omega : 1≤p) : (↑(p-1):ℚ) = (p:ℚ)-(1:ℕ))
  have hden : (0:ℚ) < ((p:ℚ)-1)^r := pow_pos (sub_pos.mpr hp') _
  rw [div_pow, sub_lt_iff_lt_add]
  have hl : (a:ℚ)/scale*((p:ℚ)^r/((p:ℚ)-1)^r) =
      ((a:ℚ)*(p:ℚ)^r/((p:ℚ)-1)^r)/scale := by field_simp
  have hr : 1 + (u:ℚ)/scale = ((scale:ℚ)+u)/scale := by field_simp
  rw [hl, hr, div_lt_div_iff_of_pos_right hs', div_lt_iff₀ hden, ← hpc]
  norm_cast

theorem aboveCorrect {scale a u : ℕ} (hs : 0 < scale) (hc : scale+u<a) :
    1 < (a:ℚ)/scale-(u:ℚ)/scale := by
  have hs' : (0:ℚ) < scale := by exact_mod_cast hs
  have hc' : (scale:ℚ)+(u:ℚ)<a := by exact_mod_cast hc
  apply (lt_sub_iff_add_lt).mpr
  have he : 1 + (u:ℚ)/scale = ((scale:ℚ)+u)/scale := by field_simp
  rw [he]
  exact div_lt_div_of_pos_right hc' hs'


theorem ordinaryCoefficient {p P k : ℕ} (hp : 1 < p) (hP : 0 < P) (hk : k ≤ 1) :
    (↑(p*P-k) : ℚ) / ↑((p-1)*P) = ((p:ℚ)-(k:ℚ)/P)/((p:ℚ)-1) := by
  have h1p : 1≤p := hp.le
  have hle : k ≤ p*P := hk.trans (by
    have := Nat.mul_le_mul (show 1≤p by omega) (show 1≤P by omega)
    simpa using this)
  simp only [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub h1p, Nat.cast_one]
  have hp' : (1:ℚ) < p := by exact_mod_cast hp
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  field_simp

theorem unitaryCoefficient {P k : ℕ} (hP : 0 < P) :
    (↑(P+k) : ℚ)/(P:ℚ) = 1+(k:ℚ)/P := by
  push_cast
  have hP' : (0:ℚ) < P := by exact_mod_cast hP
  field_simp

end NonunitaryFourFixed

namespace NonunitaryFourCertificates

private theorem geomRatio (p : ℚ) (hp : 1 < p) (e : ℕ) :
    (∑ i ∈ range (e+1), p^i)/p^e = (p-1/p^e)/(p-1) := by
  have hh := geom_sum_mul p (e+1)
  rw [pow_succ] at hh
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp
  nlinarith only [hh]

theorem normalizedIdentity {n : ℕ} (hn : 0 < n)
    (h : ∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d = n) :
    (∏ p ∈ n.primeFactors, (((p : ℕ) : ℚ) - 1/((p : ℕ) : ℚ)^(n.factorization p))/(((p : ℕ) : ℚ)-1)) -
    (∏ p ∈ n.primeFactors, (1 + 1/((p : ℕ) : ℚ)^(n.factorization p))) = 1 := by
  have hprod (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hprod' : (n : ℚ) = ∏ p ∈ n.primeFactors, (((p : ℕ) : ℚ)^(n.factorization p)) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hopen := NonunitaryFormula.product_identity hn h
  have hσ := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (k := 1) hn.ne'
  simp only [mul_one] at hσ
  have hnormalizedS :
      (↑(σ 1 n) : ℚ) / ↑n =
        ∏ p ∈ n.primeFactors, (((p : ℕ) : ℚ)-1/((p : ℕ) : ℚ)^(n.factorization p))/(((p : ℕ) : ℚ)-1) := by
    rw [hprod', hσ, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    simp only [Nat.cast_sum, Nat.cast_pow]
    exact geomRatio _ (hprod p hp) _
  have hnormalizedU :
      (↑(∏ p ∈ n.primeFactors, (1 + p^(n.factorization p))) : ℚ) / ↑n =
        ∏ p ∈ n.primeFactors, (1 + 1/((p : ℕ) : ℚ)^(n.factorization p)) := by
    rw [hprod']
    simp only [Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (0 : ℚ) < (p : ℚ) := (by norm_num : (0:ℚ) < 1).trans (hprod p hp)
    rw [add_div, div_self (pow_ne_zero _ hp0.ne'), add_comm]
  rw [← hnormalizedS, ← hnormalizedU, ← sub_div]
  have hcast :
      (↑(σ 1 n) : ℚ) = ↑n + ↑(∏ p ∈ n.primeFactors, (1+p^(n.factorization p))) := by
    rw [hσ]
    exact_mod_cast hopen
  rw [hcast, add_sub_cancel_right, div_self hn0]

private theorem enclose {q : ℚ} (hq : 1 < q) {e cap : ℕ} (hc : 0 < cap)
    (he : Even e) (he2 : 2 ≤ e) :
    ∃ i < cap, (if i + 1 < cap then 1/q^(2*(i+1)) else 0) ≤ 1/q^e ∧
      1/q^e ≤ 1/q^(2*(i+1)) := by
  obtain ⟨k, hk⟩ := he
  by_cases h : k < cap
  · have hi : k-1+1 < cap := by omega
    have hh : 2*(k-1+1) = e := by omega
    exact ⟨k-1, by omega, by rw [if_pos hi, hh], by rw [hh]⟩
  · have hi : ¬ cap-1+1 < cap := by omega
    refine ⟨cap-1, by omega, ?_, ?_⟩
    · rw [if_neg hi]
      positivity
    · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hq.le (by omega))

private theorem ratBox {q x lo hi : ℚ} (hq : 1 < q) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    (q-hi)/(q-1) ≤ (q-x)/(q-1) ∧ (q-x)/(q-1) ≤ (q-lo)/(q-1) ∧
      1+lo ≤ 1+x ∧ 1+x ≤ 1+hi := by
  exact ⟨div_le_div_of_nonneg_right (by linarith) (by linarith),
    div_le_div_of_nonneg_right (by linarith) (by linarith), by linarith, by linarith⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem excludes_exactly_four
    {n : ℕ} (hn : 0 < n) (ho : Odd n) (hsq : IsSquare n)
    (hcard : n.primeFactors.card = 4) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro h
  have hs (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p ∧ p.Prime := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
    exact ⟨by have := hp'.two_le; omega, hp'⟩
  have he (p : ℕ) (hp : p ∈ n.primeFactors) :
      Even (n.factorization p) ∧ 2 ≤ n.factorization p := by
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
        hn.ne' (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨m,hm⟩ := hsq
    have hm0 : m ≠ 0 := by
      intro hz
      simp [hz] at hm
      omega
    have hfac : n.factorization p = m.factorization p + m.factorization p := by
      rw [hm, Nat.factorization_mul hm0 hm0, Finsupp.add_apply]
    exact ⟨⟨_, hfac⟩, by omega⟩
  let bucketCount (p : ℕ) : ℕ :=
    if p = 3 then 7 else if p = 5 then 4 else if p = 7 ∨ p = 17 then 3
    else if p ∈ ([11,13,19,23,29,31,43,47,59,79,83,199,397] : List ℕ) then 2 else 1

  let scale : ℕ := 100000000
  have scalePos : 0 < scale := by decide
  let extendBox (b : ℕ × ℕ × ℕ × ℕ) (p i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
    let power := p^(2*(i+1))
    let low := if i+1 < bucketCount p then 1 else 0
    let denom := (p-1)*power
    (b.1 * (p*power-1) / denom, b.2.1 * (p*power-low) / denom + 1,
     b.2.2.1 * (power+low) / power, b.2.2.2 * (power+1) / power + 1)
  let below (b : ℕ × ℕ × ℕ × ℕ) (r p : ℕ) : Bool :=
    decide (b.2.1 * p^r < (scale+b.2.2.1) * (p-1)^r)
  let primes : List ℕ := [
    3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
    43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157,
    163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227,
    229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283,
    293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
    373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
    443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
  have primes_correct : primes = (List.range' 3 498).filter (fun q =>
      ([2,3,5,7,11,13,17,19] : List ℕ).all (fun d => decide (q ≤ d ∨ q % d ≠ 0))) := by
    decide +kernel
  have primesSorted : primes.Pairwise (· ≤ ·) := by
    decide +kernel
  have primesLower (p : ℕ) (hp : p ∈ primes) : 3 ≤ p := by
    rw [primes_correct, List.mem_filter, List.mem_range'] at hp
    obtain ⟨⟨k, _, hk⟩, _⟩ := hp
    omega
  let certificate (r : ℕ) : ℕ → (ℕ × ℕ × ℕ × ℕ) → Bool :=
    Nat.rec (motive := fun _ => ℕ → (ℕ × ℕ × ℕ × ℕ) → Bool)
      (fun _ b => decide (scale + b.2.2.2 < b.1) || below b 0 501)
      (fun k prev limit b => decide (scale + b.2.2.2 < b.1) ||
        (below b (k+1) 501 &&
          (primes.takeWhile (fun q => !(below b (k+1) q))).all (fun q => decide (q < limit) ||
            (List.range (bucketCount q)).all (fun i => prev (q+1) (extendBox b q i)))))
      r


  have extendBounds (b : ℕ × ℕ × ℕ × ℕ) {p : ℕ} (hp : 3 ≤ p) {e i : ℕ} (he : 2 ≤ e)
      (hlo : (if i + 1 < bucketCount p then 1/(p:ℚ)^(2*(i+1)) else 0) ≤ 1/(p:ℚ)^e)
      (hhi : 1/(p:ℚ)^e ≤ 1/(p:ℚ)^(2*(i+1)))
      {s u : ℚ} (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
      (hsLo : (b.1:ℚ)/scale ≤ s) (hsHi : s ≤ (b.2.1:ℚ)/scale)
      (huLo : (b.2.2.1:ℚ)/scale ≤ u) (huHi : u ≤ (b.2.2.2:ℚ)/scale) :
      let x := 1/(p:ℚ)^e
      let so := ((p:ℚ)-x)/((p:ℚ)-1)
      let un := 1+x
      let c := extendBox b p i
      (c.1:ℚ)/scale ≤ s*so ∧ s*so ≤ (c.2.1:ℚ)/scale ∧
        (c.2.2.1:ℚ)/scale ≤ u*un ∧ u*un ≤ (c.2.2.2:ℚ)/scale := by
    let power : ℕ := p^(2*(i+1))
    let low : ℕ := if i + 1 < bucketCount p then 1 else 0
    have hp1 : 1 < p := by omega
    have hpR : (1:ℚ) < p := by exact_mod_cast hp1
    have hP : 0 < power := pow_pos (by omega) _
    have hD : 0 < (p-1)*power := Nat.mul_pos (by omega) hP
    have hlow : low ≤ 1 := by dsimp [low]; split_ifs <;> decide
    have heq1 : (power:ℚ) = (p:ℚ)^(2*(i+1)) := by simp [power]
    have heqL : (low:ℚ)/power = (if i + 1 < bucketCount p then 1/(p:ℚ)^(2*(i+1)) else 0) := by
      dsimp [low]
      rw [heq1]
      split_ifs <;> simp
    have hloc := NonunitaryFour.localRatios hpR (by positivity : (0:ℚ) ≤ 1/(p:ℚ)^e)
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hpR.le he))
    have hs0' : 0 ≤ ((p:ℚ)-1/(p:ℚ)^e)/((p:ℚ)-1) := by
      linarith only [hloc.1, hloc.2.1]
    have hu0' : 0 ≤ 1 + 1/(p:ℚ)^e := by linarith only [hloc.1]
    have hbox := ratBox hpR hlo hhi
    have hsL := NonunitaryFourFixed.ordinaryCoefficient (P:=power) (k:=1) hp1 hP le_rfl
    have hsH := NonunitaryFourFixed.ordinaryCoefficient (P:=power) hp1 hP hlow
    have huL := NonunitaryFourFixed.unitaryCoefficient (k:=low) hP
    have huH := NonunitaryFourFixed.unitaryCoefficient (k:=1) hP
    have huH' : (↑(power+1):ℚ)/(power:ℚ) = 1 + 1/(p:ℚ)^(2*(i+1)) := by
      calc
        _ = 1 + (1:ℚ)/(power:ℚ) := by simpa only [Nat.cast_one] using huH
        _ = _ := by rw [heq1]
    rw [Nat.cast_one, heq1] at hsL
    rw [heqL] at hsH huL
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact NonunitaryFourFixed.lowerRound scalePos hD hsLo (hsL.trans_le hbox.1) hs0
    · exact NonunitaryFourFixed.upperRound scalePos hD hsHi (hbox.2.1.trans_eq hsH.symm) hs0'
    · exact NonunitaryFourFixed.lowerRound scalePos hP huLo (huL.trans_le hbox.2.2.1) hu0
    · exact NonunitaryFourFixed.upperRound scalePos hP huHi (hbox.2.2.2.trans_eq huH'.symm) hu0'

  have appendSound : ∀ (r p : ℕ) (b : ℕ × ℕ × ℕ × ℕ) (hc : certificate r p b = true)
      (t : Finset ℕ) (ht : t.card = r)
      (hp : 3 ≤ p) (htp : ∀ q ∈ t, p ≤ q ∧ q.Prime)
      (e : ℕ → ℕ) (he : ∀ q ∈ t, Even (e q) ∧ 2 ≤ e q)
      (s u : ℚ) (hs0 : 0 ≤ s) (hu0 : 0 ≤ u)
      (hsLo : (b.1:ℚ)/scale ≤ s) (hsHi : s ≤ (b.2.1:ℚ)/scale)
      (huLo : (b.2.2.1:ℚ)/scale ≤ u) (huHi : u ≤ (b.2.2.2:ℚ)/scale),
      let S := fun q : ℕ => ((q:ℚ)-1/(q:ℚ)^(e q))/((q:ℚ)-1)
      let U := fun q : ℕ => 1+1/(q:ℚ)^(e q)
      s * (∏ q ∈ t, S q) - u * (∏ q ∈ t, U q) ≠ 1 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro p b hc t ht hp htp e he s u hs0 hu0 hsLo hsHi huLo huHi
      let S := fun q : ℕ => ((q:ℚ)-1/(q:ℚ)^(e q))/((q:ℚ)-1)
      let U := fun q : ℕ => 1+1/(q:ℚ)^(e q)
      change s * (∏ q ∈ t, S q) - u * (∏ q ∈ t, U q) ≠ 1
      have hloc (q : ℕ) (hq : q ∈ t) :
          1 ≤ U q ∧ U q ≤ S q ∧ S q ≤ (q:ℚ)/((q:ℚ)-1) := by
        have hprime : (1:ℚ) < q := by exact_mod_cast (htp q hq).2.one_lt
        exact NonunitaryFour.localRatios hprime (by positivity)
          (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hprime.le (he q hq).2))
      have above (hcut : scale+b.2.2.2 < b.1) :
          1 < s * (∏ q ∈ t, S q) - u * (∏ q ∈ t, U q) := by
        have hUq := NonunitaryFour.remainingBounds t (fun q hq => (hloc q hq).1)
          (fun q hq => (hloc q hq).2.1) (fun q hq => (hloc q hq).2.2.trans
            (NonunitaryFour.tailRatio (by norm_num : (1:ℚ) < 3)
              (by exact_mod_cast hp.trans (htp q hq).1)))
        exact NonunitaryFour.pruneAbove hsLo huHi hu0 hUq.1 hUq.2.1
          (NonunitaryFourFixed.aboveCorrect scalePos hcut)
      have tooSmall (q : ℕ) (h3q : 3 ≤ q) (hq : ∀ v ∈ t, q ≤ v) (hlt : below b r q = true) :
          s * (∏ v ∈ t, S v) - u * (∏ v ∈ t, U v) < 1 := by
        have hq1 : (1:ℚ) < q := by exact_mod_cast (show 1 < q by omega)
        have hUq := NonunitaryFour.remainingBounds t (fun v hv => (hloc v hv).1)
          (fun v hv => (hloc v hv).2.1) (fun v hv => (hloc v hv).2.2.trans
            (NonunitaryFour.tailRatio hq1 (by exact_mod_cast hq v hv)))
        rw [ht] at hUq
        exact NonunitaryFour.pruneBelow hsHi hs0 huLo hu0 hUq.2.2
          (pow_nonneg (div_nonneg (Nat.cast_nonneg q) (sub_nonneg.mpr hq1.le)) _) hUq.1
          ((NonunitaryFourFixed.belowIff scalePos h3q).mp (of_decide_eq_true hlt))
      cases r with
      | zero =>
        change (decide (scale + b.2.2.2 < b.1) || below b 0 501) = true at hc
        rw [Bool.or_eq_true] at hc
        rcases hc with habove | hbelow
        · exact (ne_of_gt (above (of_decide_eq_true habove)))
        · have hempty := Finset.card_eq_zero.mp ht
          exact ne_of_lt (tooSmall 501 (by decide) (by simp [hempty]) hbelow)
      | succ r =>
        change (decide (scale + b.2.2.2 < b.1) ||
          (below b (r+1) 501 && (primes.takeWhile (fun q => !(below b (r+1) q))).all (fun q => decide (q < p) ||
            (List.range (bucketCount q)).all (fun i => certificate r (q+1) (extendBox b q i))))) = true at hc
        rw [Bool.or_eq_true] at hc
        rcases hc with habove | hc
        · exact (ne_of_gt (above (of_decide_eq_true habove)))
        · rw [Bool.and_eq_true] at hc
          obtain ⟨hlarge, hall⟩ := hc
          have hnon : t.Nonempty := Finset.card_pos.mp (by omega)
          let q := t.min' hnon
          have hqT : q ∈ t := Finset.min'_mem _ _
          have hq (v : ℕ) (hv : v ∈ t) : q ≤ v := Finset.min'_le _ _ hv
          by_cases hqLarge : 501 ≤ q
          · exact ne_of_lt (tooSmall 501 (by decide) (fun v hv => hqLarge.trans (hq v hv)) hlarge)
          · have hq3 := hp.trans (htp q hqT).1
            have hqP : q ∈ primes := by
              simp only [primes_correct, List.mem_filter, List.mem_range']
              refine ⟨⟨q-3, by omega, by omega⟩, List.all_eq_true.mpr ?_⟩
              intro d hd
              apply decide_eq_true
              by_cases hdq : q ≤ d
              · exact Or.inl hdq
              · right
                intro hz
                have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hz
                rcases (Nat.dvd_prime (htp q hqT).2).mp hdvd with hd1 | hde
                · subst d
                  simp at hd
                · exact hdq hde.ge
            have kept := NonunitaryFour.memPrefixOrStop (below b (r+1))
              (fun a v ha hav hLT => decide_eq_true <|
                (NonunitaryFourFixed.belowIff scalePos (ha.trans hav)).mpr <|
                  NonunitaryFour.tooSmallMonotone (hs0.trans hsHi) ha hav
                    ((NonunitaryFourFixed.belowIff scalePos ha).mp (of_decide_eq_true hLT)))
              primesSorted primesLower hqP
            rcases kept with hkeep | hcut
            · have hstep := List.all_eq_true.mp hall q hkeep
              simp only [Bool.or_eq_true, decide_eq_true_eq] at hstep
              rcases hstep with hqp | hnext
              · exact False.elim ((Nat.not_lt_of_ge (htp q hqT).1) hqp)
              · have hq' : (1:ℚ) < q := by exact_mod_cast (htp q hqT).2.one_lt
                have hcap : 0 < bucketCount q := by dsimp [bucketCount]; split_ifs <;> decide
                obtain ⟨i, hi, hlo, hhi⟩ := enclose hq' hcap (he q hqT).1 (he q hqT).2
                have hchild := List.all_eq_true.mp hnext i (List.mem_range.mpr hi)
                have hp' : 3 ≤ q+1 := by omega
                have hcard : (t.erase q).card = r := by rw [Finset.card_erase_of_mem hqT, ht]; omega
                have ht' (v : ℕ) (hv : v ∈ t.erase q) : q+1 ≤ v ∧ v.Prime := by
                  obtain ⟨hne,hvT⟩ := Finset.mem_erase.mp hv
                  exact ⟨by have := hq v hvT; omega, (htp v hvT).2⟩
                have he' (v : ℕ) (hv : v ∈ t.erase q) : Even (e v) ∧ 2 ≤ e v :=
                  he v (Finset.mem_of_mem_erase hv)
                have hs' : 0 ≤ s * S q := mul_nonneg hs0 (by linarith only [(hloc q hqT).1, (hloc q hqT).2.1])
                have hu' : 0 ≤ u * U q := mul_nonneg hu0 (by linarith only [(hloc q hqT).1])
                have hb := extendBounds b hq3 (he q hqT).2 hlo hhi hs0 hu0 hsLo hsHi huLo huHi
                have hne := ih r (Nat.lt_succ_self r) (q+1) (extendBox b q i) hchild (t.erase q)
                  hcard hp' ht' e he' (s*S q) (u*U q) hs' hu' hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
                change (s*S q) * (∏ v ∈ t.erase q, S v) -
                  (u*U q) * (∏ v ∈ t.erase q, U v) ≠ 1 at hne
                rw [← Finset.mul_prod_erase t S hqT, ← Finset.mul_prod_erase t U hqT]
                simpa only [mul_assoc] using hne
            · exact ne_of_lt (tooSmall q hq3 hq hcut)
  have hc : certificate 4 3 (scale,scale,scale,scale) = true := by
    decide +kernel
  have hOne : (scale:ℚ)/scale = 1 := div_self (Nat.cast_ne_zero.mpr scalePos.ne')
  have hne := appendSound 4 3 (scale,scale,scale,scale) hc n.primeFactors hcard (by decide) hs
    n.factorization he 1 1 zero_le_one zero_le_one hOne.le hOne.ge hOne.le hOne.ge
  exact hne (by simpa only [one_mul] using normalizedIdentity hn h)

end NonunitaryFourCertificates

/-!
An odd nonunitary-perfect number must be a square, by pairing each
nonunitary divisor with its complementary divisor modulo 2. An upper
bound on the divisor sum excludes small prime supports. For the three
remaining prime triples and all four-prime supports, an interval
certificate with exact rational comparisons rules out equality.
-/

namespace OMA.R_mo_306760_R1_H1_R1

open Finset OMA.S_mo_306760
open scoped ArithmeticFunction.sigma


theorem square_of_odd_perfect {n : ℕ} (ho : Odd n)
    (h : nonunitaryDivisorSum n = n) : IsSquare n := by
  classical
  have hn : 0 < n := by obtain ⟨a, ha⟩ := ho; omega
  by_contra hsq
  let D := n.divisors.filter (fun d => ¬ d.Coprime (n / d))
  have hpair (d : ℕ) (hd : d ∈ D) :
      d * (n / d) = n ∧ n / (n / d) = d ∧ n / d ∈ D := by
    obtain ⟨hdm, hdc⟩ := Finset.mem_filter.mp hd
    have hdv := Nat.dvd_of_mem_divisors hdm
    have he := Nat.mul_div_cancel' hdv
    have hnd : 0 < n / d := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
      omega
    have hrev : n / (n / d) = d := by
      have hx : n / d * d = n := by simpa only [Nat.mul_comm] using he
      calc
        n / (n / d) = ((n / d) * d) / (n / d) := congrArg (· / (n / d)) hx.symm
        _ = d := Nat.mul_div_cancel_left _ hnd
    refine ⟨he, hrev, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩, ?_⟩⟩
    · exact ⟨d, by simpa only [Nat.mul_comm] using he.symm⟩
    · rw [hrev, Nat.coprime_comm]
      exact hdc
  have hodd (d : ℕ) (hd : d ∈ D) : (d : ZMod 2) = 1 := by
    have hd' := (Nat.odd_mul.mp (show Odd (d * (n / d)) by
      rw [(hpair d hd).1]; exact ho)).1
    obtain ⟨a, ha⟩ := hd'
    rw [ha]
    simp [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]
  have hzero : ∑ d ∈ D, (d : ZMod 2) = 0 := by
    apply Finset.sum_involution (fun d _ => n / d)
    · intro d hd
      rw [hodd d hd, hodd _ (hpair d hd).2.2]
      decide
    · intro d hd _
      intro he
      apply hsq
      exact ⟨d, by simpa [he] using (hpair d hd).1.symm⟩
    · exact fun d hd => (hpair d hd).2.2
    · exact fun d hd => (hpair d hd).2.1
  change ∑ d ∈ D, d = n at h
  have hcast := congrArg (fun a : ℕ => (a : ZMod 2)) h
  rw [Nat.cast_sum, hzero] at hcast
  obtain ⟨a, ha⟩ := ho
  rw [ha] at hcast
  simpa [Nat.cast_add, Nat.cast_mul, show (2 : ZMod 2) = 0 by decide] using hcast



private theorem sum_powers_bound {b p : ℕ} (hb : 1 ≤ b) (hp : b ≤ p) (e : ℕ) :
    (b - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤ b * p ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hm := Nat.mul_le_mul_left (p ^ e) hp
    calc
      _ ≤ b * p ^ e + (b - 1) * (p ^ e * p) := Nat.add_le_add_right ih _
      _ ≤ (p ^ e * p) + (b - 1) * (p ^ e * p) := Nat.add_le_add_right (by simpa [Nat.mul_comm] using hm) _
      _ = b * (p ^ e * p) := by rw [← one_add_mul, show 1 + (b - 1) = b by omega]

private theorem pri_ge_five {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) (h3 : p ≠ 3) :
    5 ≤ p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hpo := (Nat.odd_iff.mp (hpp.odd_of_ne_two hp2))
  have ht := hpp.two_le
  omega

theorem sigma_lt_double {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (hc : if 3 ∈ n.primeFactors then n.primeFactors.card ≤ 2 else n.primeFactors.card ≤ 3) :
    σ 1 n < 2 * n := by
  let S := n.primeFactors
  let a := fun p : ℕ => σ 1 (p ^ n.factorization p)
  let b := fun p : ℕ => p ^ n.factorization p
  have hσ : σ 1 n = ∏ p ∈ S, a p := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn.ne']
    rfl
  have hnprod : n = ∏ p ∈ S, b p := Nat.prod_primeFactors_pow_factorization hn.ne'
  have hprod (T : Finset ℕ) (hT : T ⊆ S) (h3 : 3 ∉ T) :
      4 ^ T.card * (∏ p ∈ T, a p) ≤ 5 ^ T.card * ∏ p ∈ T, b p := by
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have hpS : p ∈ S := hT hp
    have hpprime := Nat.prime_of_mem_primeFactors hpS
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ hp)
    dsimp [a,b]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hpprime]
    exact sum_powers_bound (by decide) (pri_ge_five ho hpS hp3) _
  by_cases h3 : 3 ∈ S
  · have hc' : S.card ≤ 2 := by simpa [S, h3] using hc
    let T := S.erase 3
    have hT : T.card ≤ 1 := by
      change (S.erase 3).card ≤ 1
      rw [Finset.card_erase_of_mem h3]
      omega
    have hrest := hprod T (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
    have hunif : 4 * (∏ p ∈ T, a p) ≤ 5 * ∏ p ∈ T, b p := by
      rcases (show T.card = 0 ∨ T.card = 1 by omega) with hz | hw
      · simp only [hz, pow_zero, one_mul] at hrest
        calc
          _ ≤ 4 * (∏ p ∈ T, b p) := Nat.mul_le_mul_left _ hrest
          _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
      · simpa [hw] using hrest
    have h3bound : 2 * a 3 ≤ 3 * b 3 := by
      dsimp [a,b]
      rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
      exact sum_powers_bound (b:=3) (p:=3) (by decide) (by decide) _
    have hh := Nat.mul_le_mul h3bound hunif
    have hs : 8 * σ 1 n ≤ 15 * n := by
      rw [hσ, hnprod, ← Finset.mul_prod_erase S a h3, ← Finset.mul_prod_erase S b h3]
      simpa only [T, Nat.mul_mul_mul_comm, show 2 * 4 = 8 by decide, show 3 * 5 = 15 by decide] using hh
    omega
  · have hc' : S.card ≤ 3 := by simpa [S,h3] using hc
    have hh := hprod S Subset.rfl h3
    rw [← hσ, ← hnprod] at hh
    generalize he : S.card = m at hh hc'
    interval_cases m <;> norm_num at hh <;> omega

theorem not_nonunitary_perfect_of_small_support {n : ℕ} (hn : 0 < n) (ho : Odd n)
    (hc : if 3 ∈ n.primeFactors then n.primeFactors.card ≤ 2 else n.primeFactors.card ≤ 3) :
    (∑ d ∈ n.divisors.filter (fun d => ¬ d.Coprime (n / d)), d) ≠ n := by
  intro h
  have hsub : n.divisors.filter (fun d => ¬ d.Coprime (n / d)) ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hdv, hdnc⟩ := Finset.mem_filter.mp hd
    have hne : d ≠ n := by
      rintro rfl
      rw [Nat.div_self hn] at hdnc
      exact hdnc (by simp)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mem_divisors hdv,
      lt_of_le_of_ne (Nat.divisor_le hdv) hne⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => Nat.zero_le i)
  have hh := sigma_lt_double hn ho hc
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hh
  omega


/-- Odd squares divisible by three with at least five distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → IsSquare n → 3 ∈ n.primeFactors →
    5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

/-- Odd squares coprime to three with at least five distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → IsSquare n → 3 ∉ n.primeFactors →
    5 ≤ n.primeFactors.card → nonunitaryDivisorSum n ≠ n

theorem main : H1 → H2 → OMA.R_mo_306760_R1.H1 := by
  intro withThree withoutThree n hn ho _ hnPerfect
  have hs := square_of_odd_perfect ho hnPerfect
  have hlarge : ¬ (if 3 ∈ n.primeFactors then n.primeFactors.card ≤ 2
      else n.primeFactors.card ≤ 3) := by
    intro hsmall
    exact not_nonunitary_perfect_of_small_support hn ho hsmall hnPerfect
  by_cases hfour : n.primeFactors.card = 4
  · exact NonunitaryFourCertificates.excludes_exactly_four hn ho hs hfour hnPerfect
  by_cases h3 : 3 ∈ n.primeFactors
  · simp only [if_pos h3] at hlarge
    by_cases hexact : n.primeFactors.card = 3
    · exact NonunitaryThree.no_odd_three_primes hn ho hs h3 hexact hnPerfect
    · exact withThree n hn ho hs h3 (by omega) hnPerfect
  · simp only [if_neg h3] at hlarge
    exact withoutThree n hn ho hs h3 (by omega) hnPerfect

end OMA.R_mo_306760_R1_H1_R1
