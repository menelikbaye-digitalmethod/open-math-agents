import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1

/-!
# Elimination of core-supported odd cofactors in mixed-multiplier forks

For `Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2`, suppose `q ∈ T` admits a mixed-multiplier
source `s ∈ S` with `1 + s = m * q` and odd cofactor `m₀ = ordCompl[2] m > 1`.

We unconditionally prove:
1. `ordCompl[2] (1 + s) = m₀ * q` and `¬ q ∣ m₀` (otherwise `q^2 ∣ c * ∏ t ∈ S, t`, forcing `q ∣ c`).
2. **Core-supported cofactors are uniformly bounded:** whenever `∀ p' ∈ S, ¬ p' ∣ m₀`,
   `p₀ = m₀.minFac` belongs to `c.primeFactors` and divides `ordCompl[2] (1 + s)`, while `q ↦ s`
   is injective across this entire branch (since `q₁ ∈ S` cannot divide `m₀(q₂)`). Thus `demand_budget`
   bounds this branch by `∑ p₀ ∈ c.primeFactors, (c.factorization p₀ + 1)`.
3. Every remaining mixed-multiplier witness has a distinct second simple prime `p' ∈ S` (`p' ≠ q`)
   dividing `m₀`, splitting into prime odd cofactor `H1` (`m₀ = p'`) and composite odd cofactor `H2`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 (demand_budget)
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1 (odd_demands_divide)

lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ t ∈ T, t.Prime) :
    Squarefree (∏ t ∈ T, t) := by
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

lemma ordCompl_shift_eq {s m q : ℕ} (hq_odd : q ≠ 2) (hq_prime : q.Prime) (hm : 0 < m)
    (heq : 1 + s = m * q) :
    ordCompl[2] (1 + s) = ordCompl[2] m * q := by
  have hm_split : 2 ^ m.factorization 2 * ordCompl[2] m = m :=
    Nat.ordProj_mul_ordCompl_eq_self m 2
  have hs_split : 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) = 1 + s :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + s) 2
  have h1 : 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s) =
      2 ^ m.factorization 2 * (ordCompl[2] m * q) := by
    calc 2 ^ (1 + s).factorization 2 * ordCompl[2] (1 + s)
        = 1 + s := hs_split
      _ = m * q := heq
      _ = (2 ^ m.factorization 2 * ordCompl[2] m) * q := by rw [hm_split]
      _ = 2 ^ m.factorization 2 * (ordCompl[2] m * q) := mul_assoc _ _ _
  have hodd_m0 : ¬ 2 ∣ ordCompl[2] m := Nat.not_dvd_ordCompl Nat.prime_two hm.ne'
  have hodd_q : ¬ 2 ∣ q := fun hd =>
    hq_odd ((hq_prime.dvd_iff_eq Nat.prime_two.ne_one).mp hd)
  have hodd_mq : ¬ 2 ∣ ordCompl[2] m * q := fun hd =>
    (Nat.prime_two.dvd_mul.mp hd).elim hodd_m0 hodd_q
  have hodd_s : ¬ 2 ∣ ordCompl[2] (1 + s) :=
    Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + s ≠ 0)
  have hcop1 : (ordCompl[2] (1 + s)).Coprime (2 ^ m.factorization 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_s).symm.pow_right _
  have hcop2 : (ordCompl[2] m * q).Coprime (2 ^ (1 + s).factorization 2) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hodd_mq).symm.pow_right _
  have d1 : ordCompl[2] (1 + s) ∣ ordCompl[2] m * q :=
    hcop1.dvd_of_dvd_mul_left (h1 ▸ dvd_mul_left _ _)
  have d2 : ordCompl[2] m * q ∣ ordCompl[2] (1 + s) :=
    hcop2.dvd_of_dvd_mul_left (h1.symm ▸ dvd_mul_left _ _)
  exact Nat.dvd_antisymm d1 d2

lemma not_dvd_cofactor_self {c q s m : ℕ} {S : Finset ℕ}
    (hp : ∀ t ∈ S, t.Prime) (hqS : q ∈ S) (hsS : s ∈ S)
    (hq_nc : ¬ q ∣ c) (hq_odd : q ≠ 2) (hm : 0 < m)
    (hdiv : (∏ x ∈ S, ordCompl[2] (1 + x)) ∣ c * ∏ t ∈ S, t)
    (heq : 1 + s = m * q) : ¬ q ∣ ordCompl[2] m := by
  intro hd
  have hord := ordCompl_shift_eq hq_odd (hp q hqS) hm heq
  have hsq : q * q ∣ ordCompl[2] (1 + s) := by
    rw [hord]
    exact mul_dvd_mul hd dvd_rfl
  have hbal := hsq.trans ((Finset.dvd_prod_of_mem _ hsS).trans hdiv)
  have hcop : Nat.Coprime (q * q) c :=
    ((hp q hqS).coprime_iff_not_dvd.mpr hq_nc).mul_left
      ((hp q hqS).coprime_iff_not_dvd.mpr hq_nc)
  have hprod : q * q ∣ ∏ t ∈ S, t := hcop.dvd_of_dvd_mul_left hbal
  exact (hp q hqS).not_isUnit (squarefree_prod_primes hp q hprod)

lemma core_supported_mixed_le {c : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ t ∈ S, t.Prime) (_hout : ∀ t ∈ S, ¬ t ∣ c) (hodd : ∀ t ∈ S, t ≠ 2)
    (hdiv : (∏ x ∈ S, ordCompl[2] (1 + x)) ∣ c * ∏ t ∈ S, t) :
    (S.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
      ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧ ∀ p' ∈ S, ¬ p' ∣ ordCompl[2] m)).card ≤
      ∑ p₀ ∈ c.primeFactors, (c.factorization p₀ + 1) := by
  let C_exc := S.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
    ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧ ∀ p' ∈ S, ¬ p' ∣ ordCompl[2] m)
  let B := c.primeFactors.biUnion (fun p₀ => S.filter (fun s => p₀ ∣ ordCompl[2] (1 + s)))
  have hex : ∀ q : ℕ, q ∈ C_exc → ∃ s ∈ S, ∃ m : ℕ,
      ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧ ∀ p' ∈ S, ¬ p' ∣ ordCompl[2] m :=
    fun _ hq => (Finset.mem_filter.mp hq).2
  let wit (q : ℕ) : ℕ :=
    if hq : q ∈ C_exc then (hex q hq).choose else 0
  have hwit {q : ℕ} (hq : q ∈ C_exc) :
      wit q ∈ S ∧ ∃ m : ℕ, ordCompl[2] m ≠ 1 ∧ 1 + wit q = m * q ∧
        ∀ p' ∈ S, ¬ p' ∣ ordCompl[2] m := by
    simp only [wit, dif_pos hq]
    exact (hex q hq).choose_spec
  have hmaps : Set.MapsTo wit (C_exc : Set ℕ) (B : Set ℕ) := by
    intro q hq
    have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
    obtain ⟨hsS, m, hm0, heq, hno⟩ := hwit hq
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at heq)
    have hord := ordCompl_shift_eq (hodd q hqS) (hp q hqS) hm_pos heq
    let p₀ := (ordCompl[2] m).minFac
    have hp₀_prime : p₀.Prime := Nat.minFac_prime hm0
    have hp₀_m0 : p₀ ∣ ordCompl[2] m := Nat.minFac_dvd _
    have hp₀_s : p₀ ∣ ordCompl[2] (1 + wit q) := by
      rw [hord]
      exact dvd_mul_of_dvd_left hp₀_m0 q
    have hp₀_bal : p₀ ∣ c * ∏ t ∈ S, t :=
      hp₀_s.trans ((Finset.dvd_prod_of_mem _ hsS).trans hdiv)
    have hp₀_nS : p₀ ∉ S := fun hmem => hno p₀ hmem hp₀_m0
    have hp₀_nprod : ¬ p₀ ∣ ∏ t ∈ S, t := by
      intro hd
      obtain ⟨t, htS, hpt⟩ := (hp₀_prime.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
      have heqt : p₀ = t := ((hp t htS).dvd_iff_eq hp₀_prime.ne_one).mp hpt |>.symm
      exact hp₀_nS (heqt ▸ htS)
    have hp₀_c : p₀ ∣ c := (hp₀_prime.coprime_iff_not_dvd.mpr hp₀_nprod).dvd_of_dvd_mul_right hp₀_bal
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_c, hc⟩, Finset.mem_filter.mpr ⟨hsS, hp₀_s⟩⟩)
  have hinj : Set.InjOn wit (C_exc : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq_s
    have hq₁S : q₁ ∈ S := (Finset.mem_filter.mp hq₁).1
    have hq₂S : q₂ ∈ S := (Finset.mem_filter.mp hq₂).1
    obtain ⟨_, m₁, _, heq₁, _⟩ := hwit hq₁
    obtain ⟨_, m₂, _, heq₂, hno₂⟩ := hwit hq₂
    have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at heq₁)
    have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at heq₂)
    have hord₁ := ordCompl_shift_eq (hodd q₁ hq₁S) (hp q₁ hq₁S) hm₁_pos heq₁
    have hord₂ := ordCompl_shift_eq (hodd q₂ hq₂S) (hp q₂ hq₂S) hm₂_pos heq₂
    have hq₁_div : q₁ ∣ ordCompl[2] m₂ * q₂ := by
      rw [← hord₂, ← heq_s, hord₁]
      exact dvd_mul_left _ _
    have hq₁_q₂ : q₁ ∣ q₂ :=
      ((hp q₁ hq₁S).dvd_mul.mp hq₁_div).resolve_left (hno₂ q₁ hq₁S)
    exact ((hp q₂ hq₂S).dvd_iff_eq (hp q₁ hq₁S).ne_one).mp hq₁_q₂ |>.symm
  have hC_le : C_exc.card ≤ B.card := Finset.card_le_card_of_injOn wit hmaps hinj
  have hB_le : B.card ≤ ∑ p₀ ∈ c.primeFactors, (S.filter (fun s => p₀ ∣ ordCompl[2] (1 + s))).card :=
    Finset.card_biUnion_le
  have hd_ne : ∀ s ∈ S, ordCompl[2] (1 + s) ≠ 0 :=
    fun s _ => (Nat.ordCompl_pos 2 (by omega : 1 + s ≠ 0)).ne'
  have hterm : ∑ p₀ ∈ c.primeFactors, (S.filter (fun s => p₀ ∣ ordCompl[2] (1 + s))).card ≤
      ∑ p₀ ∈ c.primeFactors, (c.factorization p₀ + 1) := by
    apply Finset.sum_le_sum
    intro p₀ hp₀
    have hbud := demand_budget hc hp hd_ne hdiv (Nat.prime_of_mem_primeFactors hp₀)
    change (S.filter (fun s => p₀ ∣ ordCompl[2] (1 + s))).card ≤ _ at hbud
    split_ifs at hbud <;> omega
  exact hC_le.trans (hB_le.trans hterm)

/-- Mixed-multiplier sources whose odd cofactor `ordCompl[2] m` is a distinct simple prime `p' ∈ S`. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
        p' ≠ q ∧ L < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)).card ≤ K

/-- Mixed-multiplier sources whose odd cofactor `ordCompl[2] m` is composite and divisible by some simple prime `p' ∈ S`. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
        p' ≠ q ∧ L < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧
        1 + s = m * q)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨L1, K1, hK1⟩ := h1 c hc hpow
  obtain ⟨L2, K2, hK2⟩ := h2 c hc hpow
  refine ⟨max L1 L2, (∑ p₀ ∈ c.primeFactors, (c.factorization p₀ + 1)) + K1 + K2, ?_⟩
  intro a S b u T ha hS hsub hprimes hbal
  have hp : ∀ t ∈ S, t.Prime := fun t ht => (hprimes t ht).1
  have hout : ∀ t ∈ S, ¬ t ∣ c := fun t ht hd => (hprimes t ht).2 (dvd_mul_of_dvd_right hd _)
  have hodd : ∀ t ∈ S, t ≠ 2 := fun t ht => by
    have ht3 : t ∈ Finset.Icc 3 u := hsub ht
    rw [Finset.mem_Icc] at ht3
    omega
  have hdiv := odd_demands_divide hbal
  let A := T.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
    max L1 L2 < m ∧ ordCompl[2] m ≠ 1 ∧ 1 + s = m * q)
  let C_exc := S.filter (fun q => ∃ s ∈ S, ∃ m : ℕ,
    ordCompl[2] m ≠ 1 ∧ 1 + s = m * q ∧ ∀ p' ∈ S, ¬ p' ∣ ordCompl[2] m)
  let B1 := T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ j : ℕ,
    p' ≠ q ∧ L1 < 2 ^ j * p' ∧ 1 + s = 2 ^ j * p' * q)
  let B2 := T.filter (fun q => ∃ s ∈ S, ∃ p' ∈ S, ∃ m : ℕ,
    p' ≠ q ∧ L2 < m ∧ p' ∣ ordCompl[2] m ∧ ¬ (ordCompl[2] m).Prime ∧ 1 + s = m * q)
  have hcover : A ⊆ C_exc ∪ B1 ∪ B2 := by
    intro q hqA
    obtain ⟨hqT, s, hsS, m, hm_gt, hm0, heq⟩ := Finset.mem_filter.mp hqA
    have hqS : q ∈ S := (Finset.mem_filter.mp hqT).1
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at heq)
    by_cases hno : ∀ p' ∈ S, ¬ p' ∣ ordCompl[2] m
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hqS, s, hsS, m, hm0, heq, hno⟩))
    · push Not at hno
      obtain ⟨p', hp'S, hp'm⟩ := hno
      have hne_pq : p' ≠ q := by
        intro hpeq
        rw [hpeq] at hp'm
        exact not_dvd_cofactor_self hp hqS hsS (hout q hqS) (hodd q hqS) hm_pos hdiv heq hp'm
      by_cases hm_prime : (ordCompl[2] m).Prime
      · have hm_eq_p' : ordCompl[2] m = p' :=
          (hm_prime.dvd_iff_eq (hp p' hp'S).ne_one).mp hp'm
        have hm_proj : 2 ^ m.factorization 2 * p' = m := by
          have hs := Nat.ordProj_mul_ordCompl_eq_self m 2
          rwa [hm_eq_p'] at hs
        have hlt1 : L1 < 2 ^ m.factorization 2 * p' := by
          rw [hm_proj]
          exact lt_of_le_of_lt (le_max_left _ _) hm_gt
        have heq1 : 1 + s = 2 ^ m.factorization 2 * p' * q := by
          rw [hm_proj]
          exact heq
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hqT, s, hsS, p', hp'S, m.factorization 2, hne_pq, hlt1, heq1⟩))
      · have hlt2 : L2 < m := lt_of_le_of_lt (le_max_right _ _) hm_gt
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hqT, s, hsS, p', hp'S, m, hne_pq, hlt2, hp'm, hm_prime, heq⟩)
  have hC : C_exc.card ≤ ∑ p₀ ∈ c.primeFactors, (c.factorization p₀ + 1) :=
    core_supported_mixed_le hc.pos.ne' hp hout hodd hdiv
  have hB1 : B1.card ≤ K1 := hK1 a S ha hS hsub hprimes hbal
  have hB2 : B2.card ≤ K2 := hK2 a S ha hS hsub hprimes hbal
  have hle : A.card ≤ C_exc.card + B1.card + B2.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  change A.card ≤ _
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R2
