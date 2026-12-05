import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2

/-!
# Shift-branching arity dichotomy and unique-parent structure for Erdos1052.R2.H2.R2.H2

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H2` (bounding `min p r` for two prime factors
`p * r ∣ 1 + q` of a shifted support prime `q ∈ S`) via the exact multiplicative arity
of the odd part `ordCompl[2] (1 + q)` and the unique-parent/seed-disjointness invariants,
completely independent of `.R1` (seed-root vs non-root `q`) and `.R2` (largest-child path
first-fork decomposition).

Unconditionally proved below:
1. Degenerate-pair elimination (`B ≥ max c 2`): whenever `p = 2`, `r = 2`, `p ∣ c`,
   `r ∣ c`, or `p = r`, we directly prove `min p r ≤ max c 2` (for `p = r` odd,
   `p^2 ∣ 1 + q` forces `p ∣ c` because `∏ s ∈ S, s` is squarefree).
2. Unique-parent, seed-disjointness, and strict-descent invariants (`shift_pair_invariants`):
   for every remaining pair (`p ≠ r`, both odd, neither dividing `c`), both `p` and `r`
   lie in `S`, satisfy `p < q` and `r < q`, neither divides the seed `2^a + 1`, neither
   divides `1 + s` for any `s ∈ S.erase q`, and `p * r ∣ ordCompl[2] (1 + q)` with
   `Nat.Coprime (p * r) (ordCompl[2] (1 + q) / (p * r))`.
3. Arity split on `ordCompl[2] (1 + q)`:
   - `H1` (exact semiprime shift): `ordCompl[2] (1 + q) = p * r`, so
     `1 + q = 2 ^ (1 + q).factorization 2 * (p * r)` with unique parent `q` and both
     children disjoint from `2^a + 1`.
   - `H2` (triple-odd-factor shift): `p * r < ordCompl[2] (1 + q)`, which unconditionally
     forces a third odd prime `w` (`w ≠ p`, `w ≠ r`) with `p * r * w ∣ 1 + q` and
     `w ∣ c ∨ w ∈ S`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4

/-- Exact semiprime shift: 1 + q = 2^v * (p * r) where p, r ∈ S are distinct odd primes
with unique parent q in S, neither dividing 2^a + 1. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p r : ℕ, p ∈ S → r ∈ S → p ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      1 + q = 2 ^ (1 + q).factorization 2 * (p * r) →
      min p r ≤ B

/-- Triple-odd-factor shift: 1 + q is divisible by p * r * w for three pairwise distinct
odd primes p, r, w with p, r ∈ S (unique parent q, disjoint from 2^a + 1) and w ∣ c or w ∈ S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p r w : ℕ, p ∈ S → r ∈ S → w.Prime → w ≠ 2 →
      p ≠ r → w ≠ p → w ≠ r → p < q → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      (w ∣ c ∨ w ∈ S) → p * r * w ∣ 1 + q →
      min p r ≤ B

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

/-- An odd prime not dividing c that divides c * ∏ s ∈ S, s must belong to S. -/
lemma mem_S_of_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hpnc : ¬ p ∣ c)
    (hdvd : p ∣ c * ∏ s ∈ S, s) : p ∈ S := by
  have hcop : Nat.Coprime p c := hp.coprime_iff_not_dvd.mpr hpnc
  have hprod : p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hdvd
  obtain ⟨s, hsS, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun t : ℕ => t)).mp hprod
  have hEq : p = s := ((hS s hsS).dvd_iff_eq hp.ne_one).mp hps |>.symm
  exact hEq ▸ hsS

/-- An odd prime whose square divides c * ∏ s ∈ S, s must divide c. -/
lemma dvd_c_of_sq_dvd_c_mul_prod {c p : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p.Prime) (hsq : p * p ∣ c * ∏ s ∈ S, s) : p ∣ c := by
  by_contra hpnc
  have hcop : Nat.Coprime (p * p) c :=
    (hp.coprime_iff_not_dvd.mpr hpnc).mul_left (hp.coprime_iff_not_dvd.mpr hpnc)
  have hprod : p * p ∣ ∏ s ∈ S, s := hcop.dvd_of_dvd_mul_left hsq
  exact hp.not_isUnit (squarefree_prod_primes hS p hprod)

/-- Structural invariants for a nondegenerate shift pair p * r ∣ 1 + q with q ∈ S. -/
lemma shift_pair_invariants {a c q p r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hp : p.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hr2 : r ≠ 2) (hpnc : ¬ p ∣ c) (hrnc : ¬ r ∣ c)
    (hpr_ne : p ≠ r) (hpr_dvd : p * r ∣ 1 + q) :
    p ∈ S ∧ r ∈ S ∧ p < q ∧ r < q ∧
    ¬ p ∣ 2 ^ a + 1 ∧ ¬ r ∣ 2 ^ a + 1 ∧
    (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) ∧
    p * r ∣ ordCompl[2] (1 + q) ∧
    Nat.Coprime (p * r) (ordCompl[2] (1 + q) / (p * r)) := by
  have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hp_ord : p ∣ ordCompl[2] (1 + q) := by
    have h1 : p ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact (dvd_mul_right p r).trans hpr_dvd
    have hcop : Nat.Coprime p (2 ^ (1 + q).factorization 2) :=
      (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm).pow_right _
    exact hcop.dvd_of_dvd_mul_left h1
  have hr_ord : r ∣ ordCompl[2] (1 + q) := by
    have h1 : r ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]
      exact (dvd_mul_left r p).trans hpr_dvd
    have hcop : Nat.Coprime r (2 ^ (1 + q).factorization 2) :=
      (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
    exact hcop.dvd_of_dvd_mul_left h1
  have hpr_cop : Nat.Coprime p r :=
    hp.coprime_iff_not_dvd.mpr fun h => hpr_ne ((hr.dvd_iff_eq hp.ne_one).mp h).symm
  have hpr_ord : p * r ∣ ordCompl[2] (1 + q) := hpr_cop.mul_dvd_of_dvd_of_dvd hp_ord hr_ord
  have hdem_q : ordCompl[2] (1 + q) ∣ c * ∏ s ∈ S, s :=
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS) _).trans hseed
  have hpS : p ∈ S := mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hp hpnc (hp_ord.trans hdem_q)
  have hrS : r ∈ S := mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hr hrnc (hr_ord.trans hdem_q)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hpr_le : p * r ≤ 1 + q := Nat.le_of_dvd (by omega) hpr_dvd
  have hplt : p < q := by nlinarith
  have hrlt : r < q := by nlinarith
  have hp_nseed : ¬ p ∣ 2 ^ a + 1 := by
    intro hps
    have hsq : p * p ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) :=
      Nat.mul_dvd_mul hps (hp_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS))
    exact hpnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hp (hsq.trans hseed))
  have hr_nseed : ¬ r ∣ 2 ^ a + 1 := by
    intro hrs
    have hsq : r * r ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) :=
      Nat.mul_dvd_mul hrs (hr_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS))
    exact hrnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hr (hsq.trans hseed))
  have huniq : ∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s := by
    intro s hs
    obtain ⟨hsq_ne, hsS⟩ := Finset.mem_erase.mp hs
    have hpair_prod : ordCompl[2] (1 + q) * ordCompl[2] (1 + s) ∣ ∏ t ∈ S, ordCompl[2] (1 + t) := by
      rw [← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase (S.erase q) _ hs, ← mul_assoc]
      exact dvd_mul_right _ _
    have hpair_dvd : ordCompl[2] (1 + q) * ordCompl[2] (1 + s) ∣ c * ∏ t ∈ S, t :=
      (dvd_mul_of_dvd_right hpair_prod _).trans hseed
    constructor
    · intro hps
      have hps_ord : p ∣ ordCompl[2] (1 + s) := by
        have h1 : p ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
          rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hps
        have hcop : Nat.Coprime p (2 ^ (1 + s).factorization 2) :=
          (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm).pow_right _
        exact hcop.dvd_of_dvd_mul_left h1
      exact hpnc (dvd_c_of_sq_dvd_c_mul_prod (fun t ht => (hS t ht).1) hp
        ((Nat.mul_dvd_mul hp_ord hps_ord).trans hpair_dvd))
    · intro hrs
      have hrs_ord : r ∣ ordCompl[2] (1 + s) := by
        have h1 : r ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
          rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hrs
        have hcop : Nat.Coprime r (2 ^ (1 + s).factorization 2) :=
          (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
        exact hcop.dvd_of_dvd_mul_left h1
      exact hrnc (dvd_c_of_sq_dvd_c_mul_prod (fun t ht => (hS t ht).1) hr
        ((Nat.mul_dvd_mul hr_ord hrs_ord).trans hpair_dvd))
  have hcop_quot : Nat.Coprime (p * r) (ordCompl[2] (1 + q) / (p * r)) := by
    refine Nat.coprime_of_dvd fun t ht htpr htq => ?_
    have ht_eq : t = p ∨ t = r := by
      rcases ht.dvd_mul.mp htpr with htp | htr
      · exact Or.inl ((hp.dvd_iff_eq ht.ne_one).mp htp).symm
      · exact Or.inr ((hr.dvd_iff_eq ht.ne_one).mp htr).symm
    have htsq : t * t ∣ ordCompl[2] (1 + q) := by
      have hm := Nat.mul_dvd_mul htpr htq
      rw [Nat.mul_div_cancel' hpr_ord] at hm
      exact hm
    have htnc : ¬ t ∣ c := ht_eq.elim (fun h => h ▸ hpnc) (fun h => h ▸ hrnc)
    exact htnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) ht (htsq.trans hdem_q))
  exact ⟨hpS, hrS, hplt, hrlt, hp_nseed, hr_nseed, huniq, hpr_ord, hcop_quot⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  refine ⟨max (max B₁ B₂) (max c 2), ?_⟩
  intro a S b u ha hcard hsub hS heq q hqS p r hp hr hpr
  by_cases hdeg : p = 2 ∨ r = 2 ∨ p ∣ c ∨ r ∣ c ∨ p = r
  · rcases hdeg with rfl | rfl | hpc | hrc | rfl
    · exact (min_le_left 2 r).trans ((le_max_right c 2).trans (le_max_right _ _))
    · exact (min_le_right p 2).trans ((le_max_right c 2).trans (le_max_right _ _))
    · exact (min_le_left p r).trans
        ((Nat.le_of_dvd hc.pos hpc).trans ((le_max_left c 2).trans (le_max_right _ _)))
    · exact (min_le_right p r).trans
        ((Nat.le_of_dvd hc.pos hrc).trans ((le_max_left c 2).trans (le_max_right _ _)))
    · by_cases hp2 : p = 2
      · subst hp2
        exact (min_le_left 2 2).trans ((le_max_right c 2).trans (le_max_right _ _))
      · have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
          OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq
        have hpp_ord : p * p ∣ ordCompl[2] (1 + q) := by
          have h1 : p * p ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
            rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hpr
          have hcop : Nat.Coprime (p * p) (2 ^ (1 + q).factorization 2) :=
            ((hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm).mul_left
              (hp.coprime_iff_not_dvd.mpr fun h => hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm)).pow_right _
          exact hcop.dvd_of_dvd_mul_left h1
        have hdem : ordCompl[2] (1 + q) ∣ c * ∏ s ∈ S, s :=
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS) _).trans hseed
        have hpc : p ∣ c := dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hp (hpp_ord.trans hdem)
        exact (min_le_left p p).trans
          ((Nat.le_of_dvd hc.pos hpc).trans ((le_max_left c 2).trans (le_max_right _ _)))
  · push Not at hdeg
    obtain ⟨hp2, hr2, hpnc, hrnc, hpr_ne⟩ := hdeg
    obtain ⟨hpS, hrS, hplt, hrlt, hp_nseed, hr_nseed, huniq, hpr_ord, hcop_quot⟩ :=
      shift_pair_invariants (by omega) hc hS heq hqS hp hr hp2 hr2 hpnc hrnc hpr_ne hpr
    set m := ordCompl[2] (1 + q) / (p * r)
    have hm_mul : p * r * m = ordCompl[2] (1 + q) := Nat.mul_div_cancel' hpr_ord
    by_cases hm1 : m = 1
    · have hord_eq : ordCompl[2] (1 + q) = p * r := by rw [← hm_mul, hm1, mul_one]
      have h1q_eq : 1 + q = 2 ^ (1 + q).factorization 2 * (p * r) := by
        rw [← hord_eq]
        exact (Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2).symm
      exact (hB₁ a S ha hcard hsub hS heq q hqS p r hpS hrS hpr_ne hplt hrlt
        hp_nseed hr_nseed huniq h1q_eq).trans ((le_max_left B₁ B₂).trans (le_max_left _ _))
    · obtain ⟨w, hw, hwm⟩ := Nat.exists_prime_and_dvd hm1
      have hw_ord : w ∣ ordCompl[2] (1 + q) := hwm.trans ⟨p * r, by rw [mul_comm, hm_mul]⟩
      have hw2 : w ≠ 2 := fun h =>
        Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0) (h ▸ hw_ord)
      have hwp : w ≠ p := by
        intro h; subst h
        exact hw.not_dvd_one (hcop_quot.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_right w r) hwm)
      have hwr : w ≠ r := by
        intro h; subst h
        exact hw.not_dvd_one (hcop_quot.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_left w p) hwm)
      have hprw_dvd : p * r * w ∣ 1 + q := by
        have h1 : p * r * w ∣ ordCompl[2] (1 + q) := by
          rw [← hm_mul]
          exact Nat.mul_dvd_mul_left (p * r) hwm
        exact h1.trans (Nat.ordCompl_dvd (1 + q) 2)
      have hw_loc : w ∣ c ∨ w ∈ S := by
        by_cases hwc : w ∣ c
        · exact Or.inl hwc
        · right
          have hseed : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
            OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq
          have hdem : ordCompl[2] (1 + q) ∣ c * ∏ s ∈ S, s :=
            (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS) _).trans hseed
          exact mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hw hwc (hw_ord.trans hdem)
      exact (hB₂ a S ha hcard hsub hS heq q hqS p r w hpS hrS hw hw2 hpr_ne hwp hwr
        hplt hrlt hp_nseed hr_nseed huniq hw_loc hprw_dvd).trans
        ((le_max_right B₁ B₂).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4
