import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R2.H1
-- Credit: @tsik2011-dev

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1

open scoped BigOperators Classical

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

/-- Any prime dividing c * ∏ S that does not divide c lies in S. -/
theorem mem_S_of_dvd_c_mul_prod {S : Finset ℕ} {c x : ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hx : x.Prime) (hxnc : ¬ x ∣ c) (h : x ∣ c * ∏ s ∈ S, s) :
    x ∈ S := by
  have hprod : x ∣ ∏ s ∈ S, s := (hx.dvd_mul.mp h).resolve_left hxnc
  obtain ⟨s, hsS, hxs⟩ := (hx.prime.dvd_finsetProd_iff _).mp hprod
  have hxeqs : x = s := ((hS s hsS).dvd_iff_eq hx.ne_one).mp hxs |>.symm
  exact hxeqs ▸ hsS

/-- Every odd prime divisor g > c of 1 + p lies in S, is non-seed, has unique parent p, and avoids q, p, r. -/
theorem grandchild_companion {a c q p r g : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * ∏ s ∈ S, s)
    (hqS : q ∈ S) (hq_seed : q ∣ 2 ^ a + 1)
    (hpS : p ∈ S) (hp_nonseed : ¬ p ∣ 2 ^ a + 1)
    (huniq : ∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s)
    (hg : g.Prime) (hg2 : g ≠ 2) (hcg : c < g) (hgp : g ∣ 1 + p) :
    g ∈ S ∧ ¬ g ∣ 2 ^ a + 1 ∧ g ≠ q ∧ g ≠ p ∧ g ≠ r ∧ ∀ s ∈ S.erase p, ¬ g ∣ 1 + s := by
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
    mem_S_of_dvd_c_mul_prod
      (fun s hs => (hS s hs).1) hg hnot_c hg_rhs
  obtain ⟨hg_nonseed, hg_uniq⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.unique_parent_and_nonseed
      ha hc hS hbal hpS hgS hgp
  have hgq : g ≠ q := fun heq => hg_nonseed (heq ▸ hq_seed)
  have hgp_ne : g ≠ p := by
    intro heq
    rw [heq] at hgp
    have hd1 : p ∣ 1 := (Nat.dvd_add_left dvd_rfl).mp hgp
    exact (hS p hpS).1.ne_one (Nat.eq_one_of_dvd_one hd1)
  have hpq_ne : p ≠ q := fun heq => hp_nonseed (heq ▸ hq_seed)
  have hgr_ne : g ≠ r := by
    intro heq
    rw [heq] at hgp
    exact (huniq p (Finset.mem_erase.mpr ⟨hpq_ne, hpS⟩)).2 hgp
  exact ⟨hgS, hg_nonseed, hgq, hgp_ne, hgr_ne, hg_uniq⟩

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

/-- Bound min(p, g) when the smaller fork child p < r has an odd prime divisor g > c of 1 + p. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q →
      ∀ g ∈ S, g.Prime → c < g → g ∣ 1 + p → ¬ g ∣ 2 ^ a + 1 →
      g ≠ q → g ≠ p → g ≠ r → (∀ s ∈ S.erase p, ¬ g ∣ 1 + s) →
      min p g ≤ B

/-- Bound the smaller fork child p < r when the odd part of 1 + p is at most K. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ K : ℕ, ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → Even a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, 3 < q → q ∣ 2 ^ a + 1 → q % 4 = 1 → (1 + q).factorization 2 = 1 →
      ∀ p r : ℕ, p ∈ S → r ∈ S → p < r → r < q →
      ¬ p ∣ 2 ^ a + 1 → ¬ r ∣ 2 ^ a + 1 →
      (∀ s ∈ S.erase q, ¬ p ∣ 1 + s ∧ ¬ r ∣ 1 + s) →
      p * r ∣ 1 + q →
      ordCompl[2] (1 + p) ≤ K → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  let M := max (max c 2) B₁
  let K := ∏ g ∈ (Finset.Icc 3 M).filter Nat.Prime, g ^ (c.factorization g + 1)
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow K
  refine ⟨max B₁ B₂, ?_⟩
  intro a S b u ha heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
    p r hpS hrS hne hpq hrq hp_ns hr_ns huniq hpr
  by_cases hsmall : min p r ≤ B₁
  · exact hsmall.trans (le_max_left _ _)
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp_big : B₁ < p := by
        rw [min_eq_left hlt.le] at hsmall
        omega
      have hcut : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + p → g ≤ M := by
        intro g hg hg2 hgp
        by_contra! hMg
        have hcg : c < g := (le_max_left c 2).trans_lt ((le_max_left (max c 2) B₁).trans_lt hMg)
        have hBg : B₁ < g := (le_max_right (max c 2) B₁).trans_lt hMg
        obtain ⟨hgS, hg_ns, hgq, hgp_ne, hgr_ne, hg_uniq⟩ :=
          grandchild_companion (by omega) hc hS hbal hqS hq_seed hpS hp_ns huniq hg hg2 hcg hgp
        have hle := hB₁ a S ha heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
          p r hpS hrS hlt hrq hp_ns hr_ns huniq hpr g hgS hg hcg hgp hg_ns hgq hgp_ne hgr_ne hg_uniq
        exact (not_lt_of_ge hle) (lt_min hp_big hBg)
      have hord : ordCompl[2] (1 + p) ≤ K :=
        ordCompl_le_of_prime_cutoff hc.pos (fun s hs => (hS s hs).1) hbal hpS hcut
      have hle2 := hB₂ a S ha heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
        p r hpS hrS hlt hrq hp_ns hr_ns huniq hpr hord
      rw [min_eq_left hlt.le]
      exact hle2.trans (le_max_right _ _)
    · have hr_big : B₁ < r := by
        rw [min_eq_right hgt.le] at hsmall
        omega
      have huniq_swap : ∀ s ∈ S.erase q, ¬ r ∣ 1 + s ∧ ¬ p ∣ 1 + s :=
        fun s hs => ⟨(huniq s hs).2, (huniq s hs).1⟩
      have hrp : r * p ∣ 1 + q := by rwa [mul_comm]
      have hcut : ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1 + r → g ≤ M := by
        intro g hg hg2 hgr
        by_contra! hMg
        have hcg : c < g := (le_max_left c 2).trans_lt ((le_max_left (max c 2) B₁).trans_lt hMg)
        have hBg : B₁ < g := (le_max_right (max c 2) B₁).trans_lt hMg
        obtain ⟨hgS, hg_ns, hgq, hgr_ne, hgp_ne, hg_uniq⟩ :=
          grandchild_companion (by omega) hc hS hbal hqS hq_seed hrS hr_ns huniq_swap hg hg2 hcg hgr
        have hle := hB₁ a S ha heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
          r p hrS hpS hgt hpq hr_ns hp_ns huniq_swap hrp g hgS hg hcg hgr hg_ns hgq hgr_ne hgp_ne hg_uniq
        exact (not_lt_of_ge hle) (lt_min hr_big hBg)
      have hord : ordCompl[2] (1 + r) ≤ K :=
        ordCompl_le_of_prime_cutoff hc.pos (fun s hs => (hS s hs).1) hbal hrS hcut
      have hle2 := hB₂ a S ha heven hcard hsub hS hbal q hqS hq3 hq_seed hq4 hqv
        r p hrS hpS hgt hpq hr_ns hp_ns huniq_swap hrp hord
      rw [min_eq_right hgt.le]
      exact hle2.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1
