import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1

/-!
# Core-sum elimination and unique-parent unary vs branching cascade for non-seed forks

We reduce the newly unlocked leaf `Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2` (bounding
`min p r` when `p, r ∈ S` are distinct primes dividing `1 + q` for a non-seed prime
`q ∈ S`, `¬ q ∣ 2^a + 1`) by tracing `q` one step upward in the shift graph.

Unconditionally proved below:
1. Core-divisor-sum elimination (`B ≥ 1 + σ*(c)`): whenever `q` divides the fixed core
   unitary divisor sum `σ*(c) = ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)`,
   we immediately have `min p r ≤ p * r ≤ 1 + q ≤ 1 + σ*(c)`.
2. Unique-parent and four-prime cascade theorem (`nonseed_fork_parent_cascade`):
   whenever `¬ q ∣ 2^a + 1` and `¬ q ∣ σ*(c)`, `q` has a unique shift-parent `t ∈ S`
   with `q ∣ 1 + t`, `q < t`, `∀ s ∈ S.erase t, ¬ q ∣ 1 + s`, and `q ∣ ordCompl[2] (1 + t)`
   with `Nat.Coprime q (ordCompl[2] (1 + t) / q)`. Moreover, `p < q < t`, `r < q < t`
   (so `t, q, p, r` are four pairwise distinct primes in `S`), neither `p` nor `r` divides
   `2^a + 1`, and `q` is the unique parent of both `p` and `r` in `S`.

Splitting by the multiplicative arity of the parent shift `ordCompl[2] (1 + t)` yields:
- `H1` (unary parent into fork): `1 + t = 2 ^ (1 + t).factorization 2 * q`, so `q` is
  the sole odd prime factor of `1 + t` feeding directly into the fork `p * r ∣ 1 + q`.
- `H2` (double-branching cascade): `q < ordCompl[2] (1 + t)`, forcing a distinct odd
  prime sibling `w ≠ q` with `q * w ∣ 1 + t` and `w ∣ c ∨ w ∈ S`, so a branching parent
  `t → (q, w)` feeds directly into the fork `q → (p, r)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1

/-- Unary parent into fork: a non-seed fork q ∈ S (p * r ∣ 1 + q) whose unique parent
t ∈ S satisfies 1 + t = 2^v * q exactly. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      p ≠ r → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      1 + t = 2 ^ (1 + t).factorization 2 * q → p * r ∣ 1 + q →
      min p r ≤ B

/-- Double-branching cascade: a non-seed fork q ∈ S (p * r ∣ 1 + q) whose unique parent
t ∈ S itself branches via a distinct odd prime sibling w ≠ q (w ∣ c or w ∈ S) with
q * w ∣ 1 + t. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ t q p r w : ℕ, t ∈ S → q ∈ S → p ∈ S → r ∈ S →
      w.Prime → w ≠ 2 → p ≠ r → w ≠ q → p < q → r < q → q < t →
      ¬ q ∣ 2 ^ a + 1 → ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase t, ¬ q ∣ 1 + s) →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → q * w ∣ 1 + t → p * r ∣ 1 + q →
      min p r ≤ B

/-- Factorization of σ*(2^a * c) for a > 0 and odd c. -/
lemma sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
      (2 ^ a + 1) * (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

/-- A product of distinct primes in a Finset is squarefree. -/
lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ s ∈ T, s.Prime) :
    Squarefree (∏ s ∈ T, s) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ t ∈ s, t.Prime := fun t ht => hT t (Finset.mem_insert_of_mem ht)
    have hcop : Nat.Coprime x (∏ t ∈ s, t) :=
      Nat.coprime_prod_right_iff.mpr fun t ht =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs t ht).dvd_iff_eq hx.ne_one).mp hd ▸ ht)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

/-- A prime not dividing c that divides c * ∏ s ∈ S, s lies in S. -/
lemma mem_S_of_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hpnc : ¬ p ∣ c)
    (hdvd : p ∣ c * ∏ s ∈ S, s) : p ∈ S := by
  have hcop : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpnc
  have hprod : p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨s, hsS, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hprod
  have hEq : p = s := ((hS s hsS).dvd_iff_eq hp.ne_one).mp hps |>.symm
  exact hEq ▸ hsS

/-- A prime whose square divides c * ∏ s ∈ S, s must divide c. -/
lemma dvd_c_of_sq_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hsq : p * p ∣ c * ∏ s ∈ S, s) : p ∣ c := by
  by_contra hpnc
  have hcop : Nat.Coprime (p * p) c :=
    (hp.coprime_iff_not_dvd.mpr hpnc).mul_left (hp.coprime_iff_not_dvd.mpr hpnc)
  have hprod : p * p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hsq
  exact hp.not_isUnit (squarefree_prod_primes hS p hprod)

/-- An odd prime in S dividing 1 + s₀ for s₀ ∈ S cannot divide 1 + s for any other s ∈ S.erase s₀,
nor can it divide 2^a + 1. -/
lemma unique_parent_and_nonseed {a c s₀ x : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hs₀S : s₀ ∈ S) (hxS : x ∈ S) (hxdvd : x ∣ 1 + s₀) :
    ¬ x ∣ 2 ^ a + 1 ∧ ∀ s ∈ S.erase s₀, ¬ x ∣ 1 + s := by
  have hxP : x.Prime := (hS x hxS).1
  have hxnb : ¬ x ∣ 2 ^ a * c := (hS x hxS).2
  have hx2 : x ≠ 2 := by
    intro h
    rw [h] at hxnb
    exact hxnb (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _)
  have hxnc : ¬ x ∣ c := fun h => hxnb (dvd_mul_of_dvd_right h _)
  have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hcop2 : ∀ m : ℕ, Nat.Coprime x (2 ^ m) := fun m =>
    (hxP.coprime_iff_not_dvd.mpr fun h => hx2 ((Nat.prime_two.dvd_iff_eq hxP.ne_one).mp h).symm).pow_right m
  have hx_ord0 : x ∣ ordCompl[2] (1 + s₀) := by
    have h1 : x ∣ 2 ^ (1 + s₀).factorization 2 * ordCompl[2] (1 + s₀) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxdvd
    exact (hcop2 _).dvd_of_dvd_mul_left h1
  constructor
  · intro hxs
    have hsq : x * x ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) :=
      Nat.mul_dvd_mul hxs (hx_ord0.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hs₀S))
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hxP (hsq.trans hseed))
  · intro s hs hxs
    have hx_ords : x ∣ ordCompl[2] (1 + s) := by
      have h1 : x ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxs
      exact (hcop2 _).dvd_of_dvd_mul_left h1
    have hpair : ordCompl[2] (1 + s₀) * ordCompl[2] (1 + s) ∣ ∏ u ∈ S, ordCompl[2] (1 + u) := by
      rw [← Finset.mul_prod_erase S _ hs₀S, ← Finset.mul_prod_erase (S.erase s₀) _ hs, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsq : x * x ∣ c * ∏ u ∈ S, u :=
      ((Nat.mul_dvd_mul hx_ord0 hx_ords).trans (dvd_mul_of_dvd_right hpair _)).trans hseed
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun u hu => (hS u hu).1) hxP hsq)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  let σc : ℕ := ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
  have hσc_pos : 0 < σc := Finset.prod_pos fun _ _ => by positivity
  refine ⟨max (max B₁ B₂) (1 + σc), ?_⟩
  intro a S b u ha hcard hsub hS heq q hqS hq_nseed p r hp hr hpS hrS hpr_ne hpr
  have hqP : q.Prime := (hS q hqS).1
  have hqnb : ¬ q ∣ 2 ^ a * c := (hS q hqS).2
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hqnb
    exact hqnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hqnc : ¬ q ∣ c := fun h => hqnb (dvd_mul_of_dvd_right h _)
  have hp2 : p ≠ 2 := by
    intro h
    have hnb := (hS p hpS).2
    rw [h] at hnb
    exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have hr2 : r ≠ 2 := by
    intro h
    have hnb := (hS r hrS).2
    rw [h] at hnb
    exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  -- Step 1: Eliminate q ∣ σ*(c) unconditionally via min p r ≤ 1 + q ≤ 1 + σ*(c).
  by_cases hq_sc : q ∣ σc
  · have hq_le : q ≤ σc := Nat.le_of_dvd hσc_pos hq_sc
    have hp_le : p ≤ 1 + q := Nat.le_of_dvd (by omega) ((dvd_mul_right p r).trans hpr)
    exact (min_le_left p r).trans ((by omega : p ≤ 1 + σc).trans (le_max_right _ _))
  -- Step 2: Trace q to its unique shift-parent t ∈ S with q ∣ 1 + t.
  have hu_eq : u = (2 ^ a + 1) * σc := sigma_power_two_times (by omega) hc
  have hq_lhs : q ∣ (2 ^ a + 1) * σc * ∏ s ∈ S, (1 + s) := by
    rw [← hu_eq, heq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hqS) _
  have hq_prod1 : q ∣ ∏ s ∈ S, (1 + s) := by
    rcases hqP.dvd_mul.mp hq_lhs with hqu | hqp
    · rcases hqP.dvd_mul.mp hqu with hqs | hqsc
      · exact False.elim (hq_nseed hqs)
      · exact False.elim (hq_sc hqsc)
    · exact hqp
  obtain ⟨t, htS, hqt⟩ := (hqP.prime.dvd_finsetProd_iff (fun s => 1 + s)).mp hq_prod1
  -- Strict descent p < q < t and r < q < t.
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hq3 : 3 ≤ q := by have := hqP.two_le; omega
  have hpr_le : p * r ≤ 1 + q := Nat.le_of_dvd (by omega) hpr
  have hp_lt_q : p < q := by nlinarith
  have hr_lt_q : r < q := by nlinarith
  have hq_lt_t : q < t := by
    have htP : t.Prime := (hS t htS).1
    have ht2 : t ≠ 2 := by
      intro h
      have hnb := (hS t htS).2
      rw [h] at hnb
      exact hnb (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    have h2t : 2 ∣ 1 + t := by obtain ⟨k, hk⟩ := htP.odd_of_ne_two ht2; exact ⟨k + 1, by omega⟩
    have hcop2q : Nat.Coprime 2 q := Nat.coprime_two_left.mpr (hqP.odd_of_ne_two hq2)
    have h2q_dvd : 2 * q ∣ 1 + t := hcop2q.mul_dvd_of_dvd_of_dvd h2t hqt
    have h2q_le : 2 * q ≤ 1 + t := Nat.le_of_dvd (by omega) h2q_dvd
    omega
  -- Unique-parent and non-seed invariants for q, p, r.
  have hq_uniq : ∀ s ∈ S.erase t, ¬ q ∣ 1 + s :=
    (unique_parent_and_nonseed (by omega) hc hS heq htS hqS hqt).2
  have hp_inv := unique_parent_and_nonseed (by omega) hc hS heq hqS hpS ((dvd_mul_right p r).trans hpr)
  have hr_inv := unique_parent_and_nonseed (by omega) hc hS heq hqS hrS ((dvd_mul_left r p).trans hpr)
  have hpr_uniq : ∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s :=
    fun s hs => ⟨hp_inv.2 s hs, hr_inv.2 s hs⟩
  -- Divide ordCompl[2] (1 + t) by q and split into unary parent vs branching parent.
  have hq_ordt : q ∣ ordCompl[2] (1 + t) := by
    have h1 : q ∣ 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hqt
    have hcop : Nat.Coprime q (2 ^ (1 + t).factorization 2) :=
      (hqP.coprime_iff_not_dvd.mpr fun h => hq2 ((Nat.prime_two.dvd_iff_eq hqP.ne_one).mp h).symm).pow_right _
    exact hcop.dvd_of_dvd_mul_left h1
  set m := ordCompl[2] (1 + t) / q
  have hm_mul : q * m = ordCompl[2] (1 + t) := Nat.mul_div_cancel' hq_ordt
  by_cases hm1 : m = 1
  · have h1t_eq : 1 + t = 2 ^ (1 + t).factorization 2 * q := by
      have hord_eq : ordCompl[2] (1 + t) = q := by rw [← hm_mul, hm1, mul_one]
      rw [← hord_eq]
      exact (Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2).symm
    exact (hB₁ a S ha hcard hsub hS heq t q p r htS hqS hpS hrS hpr_ne hp_lt_q hr_lt_q hq_lt_t
      hq_nseed hp_inv.1 hr_inv.1 hq_uniq hpr_uniq h1t_eq hpr).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ _))
  · obtain ⟨w, hwP, hwm⟩ := Nat.exists_prime_and_dvd hm1
    have hw_ordt : w ∣ ordCompl[2] (1 + t) := hwm.trans ⟨q, by rw [mul_comm, hm_mul]⟩
    have hw2 : w ≠ 2 := fun h =>
      Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + t ≠ 0) (h ▸ hw_ordt)
    have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq
    have hdem_t : ordCompl[2] (1 + t) ∣ c * ∏ s ∈ S, s :=
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) htS) _).trans hseed
    have hwq : w ≠ q := by
      intro h; subst h
      have hq2_ord : w * w ∣ ordCompl[2] (1 + t) := by
        rw [← hm_mul]
        exact Nat.mul_dvd_mul_left w hwm
      exact hqnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hwP (hq2_ord.trans hdem_t))
    have hqw_dvd : q * w ∣ 1 + t := by
      have h1 : q * w ∣ ordCompl[2] (1 + t) := by
        rw [← hm_mul]
        exact Nat.mul_dvd_mul_left q hwm
      exact h1.trans (Nat.ordCompl_dvd (1 + t) 2)
    have hw_loc : w ∣ c ∨ w ∈ S := by
      by_cases hwc : w ∣ c
      · exact Or.inl hwc
      · exact Or.inr (mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hwP hwc (hw_ordt.trans hdem_t))
    exact (hB₂ a S ha hcard hsub hS heq t q p r w htS hqS hpS hrS hwP hw2 hpr_ne hwq
      hp_lt_q hr_lt_q hq_lt_t hq_nseed hp_inv.1 hr_inv.1 hq_uniq hpr_uniq hw_loc hqw_dvd hpr).trans
      ((le_max_right B₁ B₂).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1
