import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H1
-- Credit: @tsik2011-dev

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1

open scoped BigOperators Classical

/-- Any prime dividing c * ∏ S that does not divide c lies in S. -/
theorem mem_S_of_dvd_c_mul_prod {S : Finset ℕ} {c x : ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hx : x.Prime) (hxnc : ¬ x ∣ c) (h : x ∣ c * ∏ s ∈ S, s) :
    x ∈ S := by
  have hprod : x ∣ ∏ s ∈ S, s := (hx.dvd_mul.mp h).resolve_left hxnc
  obtain ⟨s, hsS, hxs⟩ := (hx.prime.dvd_finsetProd_iff _).mp hprod
  have hxeqs : x = s := ((hS s hsS).dvd_iff_eq hx.ne_one).mp hxs |>.symm
  exact hxeqs ▸ hsS

/-- If x^2 divides c * ∏ S with S distinct primes, then x divides c. -/
theorem dvd_c_of_sq_dvd_c_mul_prod {S : Finset ℕ} {c x : ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hx : x.Prime) (hsq : x * x ∣ c * ∏ s ∈ S, s) : x ∣ c := by
  by_contra hxnc
  have hcop : Nat.Coprime (x * x) c := (hx.coprime_iff_not_dvd.mpr hxnc).mul_left
    (hx.coprime_iff_not_dvd.mpr hxnc)
  have hprod : x ^ 2 ∣ ∏ s ∈ S, s := by
    rw [sq]
    exact hcop.dvd_of_dvd_mul_left hsq
  exact OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1.not_sq_dvd_prod_primes hS hx hprod

/-- Unique-parent and non-seed invariants for a shift child x ∈ S dividing 1 + q. -/
theorem unique_parent_and_nonseed {a c q x : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hxS : x ∈ S) (hxdvd : x ∣ 1 + q) :
    ¬ x ∣ 2 ^ a + 1 ∧ ∀ s ∈ S.erase q, ¬ x ∣ 1 + s := by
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
  have hx_ordq : x ∣ ordCompl[2] (1 + q) := by
    have h1 : x ∣ 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxdvd
    exact (hcop2 _).dvd_of_dvd_mul_left h1
  constructor
  · intro hxs
    have hsq : x * x ∣ (2 ^ a + 1) * ∏ s ∈ S, ordCompl[2] (1 + s) :=
      Nat.mul_dvd_mul hxs (hx_ordq.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hqS))
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun s hs => (hS s hs).1) hxP (hsq.trans hseed))
  · intro s hs hxs
    have hx_ords : x ∣ ordCompl[2] (1 + s) := by
      have h1 : x ∣ 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hxs
      exact (hcop2 _).dvd_of_dvd_mul_left h1
    have hpair : ordCompl[2] (1 + q) * ordCompl[2] (1 + s) ∣ ∏ u ∈ S, ordCompl[2] (1 + u) := by
      rw [← Finset.mul_prod_erase S _ hqS, ← Finset.mul_prod_erase (S.erase q) _ hs, ← mul_assoc]
      exact dvd_mul_right _ _
    have hsq : x * x ∣ c * ∏ u ∈ S, u :=
      ((Nat.mul_dvd_mul hx_ordq hx_ords).trans (dvd_mul_of_dvd_right hpair _)).trans hseed
    exact hxnc (dvd_c_of_sq_dvd_c_mul_prod (fun u hu => (hS u hu).1) hxP hsq)

/-- Valuation of a product of distinct primes. -/
theorem support_val {S : Finset ℕ} (hp : ∀ r ∈ S, r.Prime) (g : ℕ) :
    (∏ r ∈ S, r).factorization g = if g ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun r hr => (hp r hr).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun r hr => by rw [(hp r hr).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S g _

/-- Total g-adic valuation on the right-hand side of the unitary balance. -/
theorem rhs_odd_val {c a g : ℕ} {S : Finset ℕ} (hc : 0 < c) (hp : ∀ r ∈ S, r.Prime)
    (h2 : g ≠ 2) :
    ((2 * (2 ^ a * c)) * ∏ r ∈ S, r).factorization g =
      c.factorization g + (if g ∈ S then 1 else 0) := by
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  rw [Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2, support_val hp]
  simp only [zero_add]

/-- Every odd prime divisor g > c of 1 + p lies in S, is non-seed, has unique parent p, and avoids q, p, r, z. -/
theorem grandchild_companion {a c q p r z g : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hq_seed : q ∣ 2 ^ a + 1)
    (hpS : p ∈ S) (hrS : r ∈ S) (hz_seed : z ∣ 2 ^ a + 1)
    (hpr_dvd : p * r ∣ 1 + q)
    (hg : g.Prime) (hg2 : g ≠ 2) (hcg : c < g) (hgp : g ∣ 1 + p) :
    g ∈ S ∧ ¬ g ∣ 2 ^ a + 1 ∧ g ≠ q ∧ g ≠ p ∧ g ≠ r ∧ g ≠ z ∧ ∀ s ∈ S.erase p, ¬ g ∣ 1 + s := by
  have hc_pos : 0 < c := hc.pos
  have hnot_c : ¬ g ∣ c := fun h => (Nat.le_of_dvd hc_pos h).not_gt hcg
  have hfull : (2 ^ a + 1) * (∏ s ∈ S, ordCompl[2] (1 + s)) ∣ c * ∏ s ∈ S, s :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hg_ord : g ∣ ordCompl[2] (1 + p) :=
    Nat.dvd_ordCompl_of_dvd_not_dvd hgp (fun h => hg2 ((hg.dvd_iff_eq (by decide)).mp h))
  have hg_rhs : g ∣ c * ∏ s ∈ S, s :=
    (hg_ord.trans (Finset.dvd_prod_of_mem (fun s => ordCompl[2] (1 + s)) hpS)).trans
      ((dvd_mul_left _ _).trans hfull)
  have hgS : g ∈ S :=
    mem_S_of_dvd_c_mul_prod (fun s hs => (hS s hs).1) hg hnot_c hg_rhs
  obtain ⟨hg_nonseed, hg_uniq⟩ :=
    unique_parent_and_nonseed ha hc hS hbal hpS hgS hgp
  obtain ⟨hp_nonseed, _⟩ :=
    unique_parent_and_nonseed ha hc hS hbal hqS hpS ((dvd_mul_right p r).trans hpr_dvd)
  obtain ⟨_, hr_uniq⟩ :=
    unique_parent_and_nonseed ha hc hS hbal hqS hrS ((dvd_mul_left r p).trans hpr_dvd)
  have hgq : g ≠ q := fun heq => hg_nonseed (heq ▸ hq_seed)
  have hgz : g ≠ z := fun heq => hg_nonseed (heq ▸ hz_seed)
  have hgp_ne : g ≠ p := by
    intro heq
    rw [heq] at hgp
    have hd1 : p ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hgp
    exact (hS p hpS).1.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hpq_ne : p ≠ q := fun heq => hp_nonseed (heq ▸ hq_seed)
  have hgr_ne : g ≠ r := by
    intro heq
    rw [heq] at hgp
    exact hr_uniq p (Finset.mem_erase.mpr ⟨hpq_ne, hpS⟩) hgp
  exact ⟨hgS, hg_nonseed, hgq, hgp_ne, hgr_ne, hgz, hg_uniq⟩

/-- When every odd prime divisor of 1 + p is at most M, ordCompl[2] (1 + p) is bounded explicitly in terms of c and M. -/
theorem ordCompl_le_of_prime_cutoff {c a p M : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hp : ∀ s ∈ S, s.Prime)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hpS : p ∈ S) (hbound : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + p → g ≤ M) :
    ordCompl[2] (1 + p) ≤
      ∏ g ∈ (Finset.Icc 3 M).filter Nat.Prime, g ^ (c.factorization g + 1) := by
  let m := ordCompl[2] (1 + p)
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 (by omega)
  have hm_eq : ∏ g ∈ m.primeFactors, g ^ m.factorization g = m := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm_pos.ne'
  have hsub : m.primeFactors ⊆ (Finset.Icc 3 M).filter Nat.Prime := by
    intro g hg
    have hgP : g.Prime := Nat.prime_of_mem_primeFactors hg
    have hgm : g ∣ m := Nat.dvd_of_mem_primeFactors hg
    have hnot2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl (by norm_num) (by omega)
    have hg2 : g ≠ 2 := fun heq => hnot2 (heq ▸ hgm)
    have hgp : g ∣ 1 + p := hgm.trans (Nat.ordCompl_dvd (1 + p) 2)
    have hgM : g ≤ M := hbound g hgP hg2 hgp
    have hg3 : 3 ≤ g := by
      have := hgP.two_le
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hg3, hgM⟩, hgP⟩
  have hdiv_rhs : 1 + p ∣ (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
    have h1 : 1 + p ∣ ∏ s ∈ S, (1 + s) := Finset.dvd_prod_of_mem (fun s : ℕ => 1 + s) hpS
    have h2' := dvd_mul_of_dvd_right h1
      (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s))
    rwa [hbal] at h2'
  change m ≤ _
  rw [← hm_eq]
  calc
    (∏ g ∈ m.primeFactors, g ^ m.factorization g)
      ≤ ∏ g ∈ m.primeFactors, g ^ (c.factorization g + 1) := by
        apply Finset.prod_le_prod'
        intro g hg_mem
        have hgP : g.Prime := Nat.prime_of_mem_primeFactors hg_mem
        have hgm : g ∣ m := Nat.dvd_of_mem_primeFactors hg_mem
        have hnot2 : ¬ 2 ∣ m := Nat.not_dvd_ordCompl (by norm_num) (by omega)
        have hg2 : g ≠ 2 := fun heq => hnot2 (heq ▸ hgm)
        have hm_dvd : m ∣ 1 + p := Nat.ordCompl_dvd (1 + p) 2
        have hfac_m : m.factorization g ≤ (1 + p).factorization g :=
          (Nat.factorization_le_iff_dvd hm_pos.ne' (by omega)).2 hm_dvd g
        have hpos_rhs : 0 < (2 * (2 ^ a * c)) * ∏ s ∈ S, s := by
          have := Finset.prod_pos (fun s hs => (hp s hs).pos)
          positivity
        have hfac_rhs := (Nat.factorization_le_iff_dvd (by omega) hpos_rhs.ne').2 hdiv_rhs g
        rw [rhs_odd_val hc hp hg2] at hfac_rhs
        have hite : (if g ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
        exact Nat.pow_le_pow_right hgP.pos (by omega)
    _ ≤ ∏ g ∈ (Finset.Icc 3 M).filter Nat.Prime, g ^ (c.factorization g + 1) := by
        apply Finset.prod_le_prod_of_subset_of_one_le' hsub
        intro g hgP _
        exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hgP).2.pos

/-- Bound min(min(p, z), g) when the smaller fork child p < r has an odd prime divisor g > c of 1 + p. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p < r → p * r ∣ 1 + q →
      let d := orderOf (2 : ZMod q) / 2
      ∀ ell z : ℕ, ell.Prime → max c 2 < ell → ell ∣ a / d →
        z ∈ S → z ≠ q → z ∣ 2 ^ a + 1 → ¬ z ∣ 1 + q → orderOf (-(2 ^ d : ZMod z)) = ell →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → g ≠ z → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      min (min p z) g ≤ B

/-- Bound min(p, z) when the smaller fork child p < r has odd part of 1 + p at most K. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ q ∈ S, q ∣ 2 ^ a + 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p ∈ S → r ∈ S → p < r → p * r ∣ 1 + q →
      let d := orderOf (2 : ZMod q) / 2
      ∀ ell z : ℕ, ell.Prime → max c 2 < ell → ell ∣ a / d →
        z ∈ S → z ≠ q → z ∣ 2 ^ a + 1 → ¬ z ∣ 1 + q → orderOf (-(2 ^ d : ZMod z)) = ell →
      ordCompl[2] (1 + p) ≤ K →
      min p z ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  let M := max (max c 2) B₁
  let K := ∏ g ∈ (Finset.Icc 3 M).filter Nat.Prime, g ^ (c.factorization g + 1)
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow K
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha hcard hsub hS hbal q hqS hq_seed p r hp hr hpS hrS hne hpr
    d ell z hell hl hdiv hzS hzq hz_seed hz_nshift hord
  by_cases hsmall : min (min p r) z ≤ B₁
  · exact hsmall.trans (le_max_left _ _)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le] at hsmall ⊢
      have hpz_big : B₁ < min p z := by omega
      have hcut : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + p → g ≤ M := by
        intro g hg hg2 hgp
        by_contra! hMg
        have hcg : c < g := (le_max_left c 2).trans_lt ((le_max_left (max c 2) B₁).trans_lt hMg)
        have hBg : B₁ < g := (le_max_right (max c 2) B₁).trans_lt hMg
        obtain ⟨hgS, hg_ns, hgq, hgp_ne, hgr_ne, hgz_ne, hg_uniq⟩ :=
          grandchild_companion (by omega) hc hS hbal hqS hq_seed hpS hrS hz_seed hpr hg hg2 hcg hgp
        have hle := hB₁ a S ha hcard hsub hS hbal q hqS hq_seed p r hp hr hpS hrS hlt hpr
          ell z hell hl hdiv hzS hzq hz_seed hz_nshift hord g hgS hg hcg hgp hg_ns hgq hgp_ne hgr_ne hgz_ne hg_uniq
        exact (not_lt_of_ge hle) (lt_min hpz_big hBg)
      have hord_le : ordCompl[2] (1 + p) ≤ K :=
        ordCompl_le_of_prime_cutoff hc.pos (fun s hs => (hS s hs).1) hbal hpS hcut
      have hle2 := hB₂ a S ha hcard hsub hS hbal q hqS hq_seed p r hp hr hpS hrS hlt hpr
        ell z hell hl hdiv hzS hzq hz_seed hz_nshift hord hord_le
      exact hle2.trans (le_max_right _ _)
    · rw [min_eq_right hgt.le] at hsmall ⊢
      have hrz_big : B₁ < min r z := by omega
      have hrp : r * p ∣ 1 + q := by rwa [mul_comm]
      have hcut : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → g ≤ M := by
        intro g hg hg2 hgr
        by_contra! hMg
        have hcg : c < g := (le_max_left c 2).trans_lt ((le_max_left (max c 2) B₁).trans_lt hMg)
        have hBg : B₁ < g := (le_max_right (max c 2) B₁).trans_lt hMg
        obtain ⟨hgS, hg_ns, hgq, hgr_ne, hgp_ne, hgz_ne, hg_uniq⟩ :=
          grandchild_companion (by omega) hc hS hbal hqS hq_seed hrS hpS hz_seed hrp hg hg2 hcg hgr
        have hle := hB₁ a S ha hcard hsub hS hbal q hqS hq_seed r p hr hp hrS hpS hgt hrp
          ell z hell hl hdiv hzS hzq hz_seed hz_nshift hord g hgS hg hcg hgr hg_ns hgq hgr_ne hgp_ne hgz_ne hg_uniq
        exact (not_lt_of_ge hle) (lt_min hrz_big hBg)
      have hord_le : ordCompl[2] (1 + r) ≤ K :=
        ordCompl_le_of_prime_cutoff hc.pos (fun s hs => (hS s hs).1) hbal hrS hcut
      have hle2 := hB₂ a S ha hcard hsub hS hbal q hqS hq_seed r p hr hp hrS hpS hgt hrp
        ell z hell hl hdiv hzS hzq hz_seed hz_nshift hord hord_le
      exact hle2.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H1_R1
