import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1

/-!
Unconditional contradiction for step
`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H3.R1.H1`
via the Graham chain bound on simple odd prime factors and a rational
geometric-series bound over smooth leaf shifted values.
-/

namespace OMA.Proof_H1_S3

open scoped BigOperators
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_of_dvd_two_mul
  dvd_two_mul_of_src fact2_eq fact_pos two_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (factor_le_two weight_eq)

private theorem weierstrass_prod_one_sub {ι : Type*} (A : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ A, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ A, f i ≤ ∏ i ∈ A, (1 - f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha01 := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
    have ih' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private noncomputable def activeSet (P L : Finset ℕ) (parent : ℕ → ℕ) : Finset ℕ := by
  classical
  exact P.filter (fun x => ∀ p ∈ P \ L, parent p ≠ x)

private theorem chain_potential_le :
    ∀ k : ℕ, ∀ P L : Finset ℕ, P.card ≤ k → L ⊆ P →
      (∀ p ∈ P, 2 ≤ p) →
      ∀ parent : ℕ → ℕ,
        (∀ p ∈ P \ L, parent p ∈ P ∧ 2 * parent p ≤ p + 1) →
        (∀ p₁ ∈ P \ L, ∀ p₂ ∈ P \ L, parent p₁ = parent p₂ → p₁ = p₂) →
        (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) *
          (∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1))) ≤
          ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro P L hcard hLP _ parent _ _
    have hP0 : P = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hL0 : L = ∅ := Finset.subset_empty.mp (hP0 ▸ hLP)
    simp [hP0, hL0, activeSet]
  | succ k ih =>
    intro P L hcard hLP hge2 parent hpar hinj
    by_cases hPne : P.Nonempty
    · let m := P.max' hPne
      have hmP : m ∈ P := Finset.max'_mem P hPne
      have hm2 : 2 ≤ m := hge2 m hmP
      have hm_not_par : ∀ p ∈ P \ L, parent p ≠ m := by
        intro p hp heq
        have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
        have hpm : p ≤ m := Finset.le_max' P p hpP
        have hstep := (hpar p hp).2
        rw [heq] at hstep
        omega
      have hm_act : m ∈ activeSet P L parent := by
        simp only [activeSet, Finset.mem_filter]
        exact ⟨hmP, hm_not_par⟩
      let P' := P.erase m
      let L' := L.erase m
      have hcard' : P'.card ≤ k := by
        have h1 : P'.card = P.card - 1 := Finset.card_erase_of_mem hmP
        omega
      have hLP' : L' ⊆ P' := Finset.erase_subset_erase m hLP
      have hge2' : ∀ p ∈ P', 2 ≤ p := fun p hp => hge2 p (Finset.mem_of_mem_erase hp)
      have hsdiff_sub : P' \ L' ⊆ P \ L := by
        intro p hp
        obtain ⟨hpP', hpL'⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨hpm, hpP⟩ := Finset.mem_erase.mp hpP'
        refine Finset.mem_sdiff.mpr ⟨hpP, ?_⟩
        intro hpL
        exact hpL' (Finset.mem_erase.mpr ⟨hpm, hpL⟩)
      have hpar' : ∀ p ∈ P' \ L', parent p ∈ P' ∧ 2 * parent p ≤ p + 1 := by
        intro p hp
        have hp' := hsdiff_sub hp
        have h1 := hpar p hp'
        exact ⟨Finset.mem_erase.mpr ⟨hm_not_par p hp', h1.1⟩, h1.2⟩
      have hinj' : ∀ p₁ ∈ P' \ L', ∀ p₂ ∈ P' \ L', parent p₁ = parent p₂ → p₁ = p₂ :=
        fun p₁ hp₁ p₂ hp₂ heq => hinj p₁ (hsdiff_sub hp₁) p₂ (hsdiff_sub hp₂) heq
      have hIH := ih P' L' hcard' hLP' hge2' parent hpar' hinj'
      have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hm1Q : (0 : ℚ) < (m : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
        linarith
      by_cases hmL : m ∈ L
      · have hsdiff_eq : P' \ L' = P \ L := by
          ext p
          simp only [P', L', Finset.mem_sdiff, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hpm, hpP⟩, hpL'⟩
            exact ⟨hpP, fun hpL => hpL' ⟨hpm, hpL⟩⟩
          · rintro ⟨hpP, hpL⟩
            have hpm : p ≠ m := fun h => hpL (h ▸ hmL)
            exact ⟨⟨hpm, hpP⟩, fun h => hpL h.2⟩
        have hact_eq : activeSet P' L' parent = (activeSet P L parent).erase m := by
          ext x
          simp only [activeSet, Finset.mem_filter, Finset.mem_erase, P', hsdiff_eq]
          tauto
        have hPmul : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
            (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p => ((p : ℚ) + 1) / (p : ℚ)) hmP).symm
        have hAmul : ∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1)) =
            ((m : ℚ) / ((m : ℚ) - 1)) * ∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)) := by
          rw [hact_eq]
          exact (Finset.mul_prod_erase (activeSet P L parent)
            (fun x => (x : ℚ) / ((x : ℚ) - 1)) hm_act).symm
        have hLmul : ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) =
            (((m : ℚ) + 1) / ((m : ℚ) - 1)) * ∏ w ∈ L', (((w : ℚ) + 1) / ((w : ℚ) - 1)) :=
          (Finset.mul_prod_erase L (fun w => ((w : ℚ) + 1) / ((w : ℚ) - 1)) hmL).symm
        have hcancel : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) =
            ((m : ℚ) + 1) / ((m : ℚ) - 1) := by
          field_simp [hmQ.ne', hm1Q.ne']
        have hfnn : (0 : ℚ) ≤ ((m : ℚ) + 1) / ((m : ℚ) - 1) := by positivity
        rw [hPmul, hAmul, hLmul]
        calc ((((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
              (((m : ℚ) / ((m : ℚ) - 1)) * ∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)))
            = (((m : ℚ) + 1) / ((m : ℚ) - 1)) *
                ((∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                  (∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)))) := by
              rw [← hcancel]; ring
          _ ≤ (((m : ℚ) + 1) / ((m : ℚ) - 1)) * ∏ w ∈ L', (((w : ℚ) + 1) / ((w : ℚ) - 1)) :=
              mul_le_mul_of_nonneg_left hIH hfnn
      · have hL'eq : L' = L := Finset.erase_eq_of_notMem hmL
        have hmSL : m ∈ P \ L := Finset.mem_sdiff.mpr ⟨hmP, hmL⟩
        let u := parent m
        have huP : u ∈ P := (hpar m hmSL).1
        have huStep : 2 * u ≤ m + 1 := (hpar m hmSL).2
        have hum : u ≠ m := hm_not_par m hmSL
        have huP' : u ∈ P' := Finset.mem_erase.mpr ⟨hum, huP⟩
        have hu2 : 2 ≤ u := hge2 u huP
        have hu_not_act : u ∉ (activeSet P L parent).erase m := by
          intro huA
          have huA' := (Finset.mem_erase.mp huA).2
          simp only [activeSet, Finset.mem_filter] at huA'
          exact huA'.2 m hmSL rfl
        have hact_eq : activeSet P' L' parent = insert u ((activeSet P L parent).erase m) := by
          ext x
          simp only [activeSet, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter, P', hL'eq]
          constructor
          · rintro ⟨⟨hxm, hxP⟩, hxfor⟩
            by_cases hxu : x = u
            · exact Or.inl hxu
            · refine Or.inr ⟨hxm, hxP, ?_⟩
              intro p hp
              by_cases hpm : p = m
              · subst hpm
                exact fun h => hxu h.symm
              · exact hxfor p (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hpm, (Finset.mem_sdiff.mp hp).1⟩,
                    (Finset.mem_sdiff.mp hp).2⟩)
          · rintro (rfl | ⟨hxm, hxP, hxfor⟩)
            · refine ⟨⟨hum, huP⟩, ?_⟩
              intro p hp hpu
              have hp' := Finset.mem_sdiff.mp hp
              have hpm : p ≠ m := (Finset.mem_erase.mp hp'.1).1
              have hpSL : p ∈ P \ L :=
                Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hp'.1).2, hp'.2⟩
              exact hpm (hinj p hpSL m hmSL hpu)
            · refine ⟨⟨hxm, hxP⟩, ?_⟩
              intro p hp
              have hp' := Finset.mem_sdiff.mp hp
              exact hxfor p (Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hp'.1).2, hp'.2⟩)
        have hPmul : ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) =
            (((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p => ((p : ℚ) + 1) / (p : ℚ)) hmP).symm
        have hAmul : ∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1)) =
            ((m : ℚ) / ((m : ℚ) - 1)) *
              ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)) :=
          (Finset.mul_prod_erase (activeSet P L parent)
            (fun x => (x : ℚ) / ((x : ℚ) - 1)) hm_act).symm
        have hA'mul : ∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1)) =
            ((u : ℚ) / ((u : ℚ) - 1)) *
              ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)) := by
          rw [hact_eq, Finset.prod_insert hu_not_act]
        have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
        have hu1Q : (0 : ℚ) < (u : ℚ) - 1 := by
          have : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu2
          linarith
        have hratio : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) ≤
            (u : ℚ) / ((u : ℚ) - 1) := by
          have h1 : (((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1)) =
              ((m : ℚ) + 1) / ((m : ℚ) - 1) := by field_simp [hmQ.ne', hm1Q.ne']
          rw [h1, div_le_div_iff₀ hm1Q hu1Q]
          have hstepQ : 2 * (u : ℚ) ≤ (m : ℚ) + 1 := by exact_mod_cast huStep
          nlinarith
        have hP'nn : 0 ≤ ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ)) :=
          Finset.prod_nonneg fun p hp => by
            have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hge2' p hp; omega : 0 < p)
            positivity
        have hAnn : 0 ≤ ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)) :=
          Finset.prod_nonneg fun x hx => by
            have hxP : x ∈ P := by
              have h1 := (Finset.mem_erase.mp hx).2
              simp only [activeSet, Finset.mem_filter] at h1
              exact h1.1
            have hx2 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge2 x hxP
            have : (0 : ℚ) < (x : ℚ) - 1 := by linarith
            positivity
        rw [hPmul, hAmul]
        calc ((((m : ℚ) + 1) / (m : ℚ)) * ∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
              (((m : ℚ) / ((m : ℚ) - 1)) *
                ∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)))
            = ((((m : ℚ) + 1) / (m : ℚ)) * ((m : ℚ) / ((m : ℚ) - 1))) *
                ((∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                  (∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)))) := by ring
          _ ≤ ((u : ℚ) / ((u : ℚ) - 1)) *
                ((∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                  (∏ x ∈ (activeSet P L parent).erase m, ((x : ℚ) / ((x : ℚ) - 1)))) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg hP'nn hAnn)
          _ = (∏ p ∈ P', (((p : ℚ) + 1) / (p : ℚ))) *
                (∏ x ∈ activeSet P' L' parent, ((x : ℚ) / ((x : ℚ) - 1))) := by
              rw [hA'mul]; ring
          _ ≤ ∏ w ∈ L', (((w : ℚ) + 1) / ((w : ℚ) - 1)) := hIH
          _ = ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by rw [hL'eq]
    · have hP0 : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPne
      have hL0 : L = ∅ := Finset.subset_empty.mp (hP0 ▸ hLP)
      simp [hP0, hL0, activeSet]

private theorem chain_prod_bound (P L : Finset ℕ) (hLP : L ⊆ P)
    (hge2 : ∀ p ∈ P, 2 ≤ p) (parent : ℕ → ℕ)
    (hpar : ∀ p ∈ P \ L, parent p ∈ P ∧ 2 * parent p ≤ p + 1)
    (hinj : ∀ p₁ ∈ P \ L, ∀ p₂ ∈ P \ L, parent p₁ = parent p₂ → p₁ = p₂) :
    ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) ≤ ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by
  have hpot := chain_potential_le P.card P L le_rfl hLP hge2 parent hpar hinj
  have hPnn : 0 ≤ ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) :=
    Finset.prod_nonneg fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hge2 p hp; omega : 0 < p)
      positivity
  have hA1 : 1 ≤ ∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1)) :=
    Finset.one_le_prod fun x hx => by
      have hxP : x ∈ P := by
        simp only [activeSet, Finset.mem_filter] at hx
        exact hx.1
      have hx2 : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge2 x hxP
      have hx1 : (0 : ℚ) < (x : ℚ) - 1 := by linarith
      rw [one_le_div hx1]
      linarith
  calc ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))
      = (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) * 1 := (mul_one _).symm
    _ ≤ (∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ))) *
          (∏ x ∈ activeSet P L parent, ((x : ℚ) / ((x : ℚ) - 1))) :=
        mul_le_mul_of_nonneg_left hA1 hPnn
    _ ≤ ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := hpot

private theorem geom_sum_pos_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ 1 / (1 - r) := by
  rw [geom_sum_eq hr1.ne]
  have h1r : 0 < 1 - r := by linarith
  have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
  have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have hne : r - 1 ≠ 0 := by linarith
    have hne' : 1 - r ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hrew, div_le_div_iff_of_pos_right h1r]
  linarith

private theorem geom_sum_icc_one_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, r ^ k ≤ r / (1 - r) := by
  have hbij : ∑ k ∈ Finset.Icc 1 N, r ^ k = ∑ i ∈ Finset.range N, r ^ (i + 1) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      congr 1
      omega
  rw [hbij]
  have hmul : ∑ i ∈ Finset.range N, r ^ (i + 1) = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
  rw [hmul]
  calc r * ∑ i ∈ Finset.range N, r ^ i
      ≤ r * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (geom_sum_pos_le hr0 hr1 N) hr0
    _ = r / (1 - r) := by ring

private theorem alt_sum_half_even (M : ℕ) :
    |∑ k ∈ Finset.Icc 1 (2 * M), ((-1 / 2 : ℚ)) ^ k| ≤ 1 / 3 := by
  have hbij : ∑ k ∈ Finset.Icc 1 (2 * M), ((-1 / 2 : ℚ)) ^ k =
      (-1 / 2 : ℚ) * ∑ i ∈ Finset.range (2 * M), ((-1 / 2 : ℚ)) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [← pow_succ']
      congr 1
      omega
  rw [hbij, geom_sum_eq (by norm_num : (-1 / 2 : ℚ) ≠ 1)]
  have hpow : ((-1 / 2 : ℚ)) ^ (2 * M) = (1 / 4 : ℚ) ^ M := by
    rw [pow_mul]
    norm_num
  rw [hpow]
  have hval : (-1 / 2 : ℚ) * (((1 / 4 : ℚ) ^ M - 1) / (-1 / 2 - 1)) =
      ((1 / 4 : ℚ) ^ M - 1) / 3 := by ring
  rw [hval]
  have h0 : (0 : ℚ) ≤ (1 / 4 : ℚ) ^ M := by positivity
  have h1 : (1 / 4 : ℚ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem alt_sum_fifth_odd (M : ℕ) :
    |∑ b ∈ Finset.range (2 * M + 2), ((-1 / 5 : ℚ)) ^ b| ≤ 5 / 6 := by
  rw [geom_sum_eq (by norm_num : (-1 / 5 : ℚ) ≠ 1)]
  have hpow : ((-1 / 5 : ℚ)) ^ (2 * M + 2) = (1 / 25 : ℚ) ^ (M + 1) := by
    rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul]
    norm_num
  rw [hpow]
  have hval : ((1 / 25 : ℚ) ^ (M + 1) - 1) / (-1 / 5 - 1) =
      (5 / 6 : ℚ) * (1 - (1 / 25 : ℚ) ^ (M + 1)) := by ring
  rw [hval]
  have h0 : (0 : ℚ) ≤ (1 / 25 : ℚ) ^ (M + 1) := by positivity
  have h1 : (1 / 25 : ℚ) ^ (M + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem abs_sum_signed_inv_le {u : ℕ} {B : ℚ} (hu : 2 ≤ u) (hB : (u : ℚ) / ((u : ℚ) - 1) ≤ B)
    (ε : ℚ) (hε : |ε| = 1) (N : ℕ) :
    |∑ c ∈ Finset.range N, (ε / (u : ℚ)) ^ c| ≤ B := by
  have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
  have hu2Q : (2 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have hle : |∑ c ∈ Finset.range N, (ε / (u : ℚ)) ^ c| ≤
      ∑ c ∈ Finset.range N, (1 / (u : ℚ)) ^ c := by
    calc |∑ c ∈ Finset.range N, (ε / (u : ℚ)) ^ c|
        ≤ ∑ c ∈ Finset.range N, |(ε / (u : ℚ)) ^ c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c ∈ Finset.range N, (1 / (u : ℚ)) ^ c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [abs_pow, abs_div, hε, abs_of_pos huQ]
  have hgeom : ∑ c ∈ Finset.range N, (1 / (u : ℚ)) ^ c ≤ (u : ℚ) / ((u : ℚ) - 1) := by
    have hr0 : (0 : ℚ) ≤ 1 / (u : ℚ) := by positivity
    have hr1 : 1 / (u : ℚ) < 1 := by
      rw [div_lt_one huQ]
      linarith
    calc ∑ c ∈ Finset.range N, (1 / (u : ℚ)) ^ c
        ≤ 1 / (1 - 1 / (u : ℚ)) := geom_sum_pos_le hr0 hr1 N
      _ = (u : ℚ) / ((u : ℚ) - 1) := by
          have hne : (u : ℚ) - 1 ≠ 0 := by linarith
          field_simp [huQ.ne', hne]
  exact (hle.trans hgeom).trans hB

private def mod3Sign (x : ℕ) : ℚ := if x % 3 = 2 then -1 else 1

private theorem abs_mod3Sign (x : ℕ) : |mod3Sign x| = 1 := by
  unfold mod3Sign
  split_ifs <;> norm_num

private theorem mod3Sign_mul {x y : ℕ} (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0) :
    mod3Sign (x * y) = mod3Sign x * mod3Sign y := by
  unfold mod3Sign
  have hx' : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy' : y % 3 = 1 ∨ y % 3 = 2 := by omega
  rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2]

private theorem mod3Sign_pow {x : ℕ} (hx : x % 3 ≠ 0) (e : ℕ) :
    mod3Sign (x ^ e) = (mod3Sign x) ^ e := by
  induction e with
  | zero => simp [mod3Sign]
  | succ e ih =>
    have hpow : x ^ e % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ x ^ e := Nat.dvd_of_mod_eq_zero h0
      have h3x : 3 ∣ x := Nat.prime_three.dvd_of_dvd_pow h3
      exact hx (Nat.mod_eq_zero_of_dvd h3x)
    rw [pow_succ, mod3Sign_mul hpow hx, ih, pow_succ]

private theorem smooth_sum_bound {u v : ℕ} (hu : 11 ≤ u) (hv : 257 ≤ v)
    (hu3 : u % 3 ≠ 0) (hv3 : v % 3 ≠ 0)
    (huP : u.Prime) (hvP : v.Prime) (h5u : 5 ≠ u) (h5v : 5 ≠ v) (huv : u ≠ v)
    (L : Finset ℕ)
    (hL : ∀ w ∈ L, 13 ≤ w ∧ w % 3 = 1 ∧ 2 ∣ w + 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ w + 1 → p = 2 ∨ p = 5 ∨ p = u ∨ p = v) :
    ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) ≤ 40285 / 92160 := by
  classical
  let M : ℕ := max 2 (L.sup (fun w => w + 1))
  let Kset : Finset ℕ := Finset.Icc 1 (2 * M)
  let Nset : Finset ℕ := Finset.range (2 * M + 2)
  let Box : Finset (ℕ × ℕ × ℕ × ℕ) := Kset ×ˢ (Nset ×ˢ (Nset ×ˢ Nset))
  let eu : ℚ := mod3Sign u
  let ev : ℚ := mod3Sign v
  let term : (ℕ × ℕ × ℕ × ℕ) → ℚ := fun t =>
    (1 - ((-1 : ℚ) ^ t.1) * ((-1 : ℚ) ^ t.2.1) * (eu ^ t.2.2.1) * (ev ^ t.2.2.2)) /
      ((2 : ℚ) ^ t.1 * (5 : ℚ) ^ t.2.1 * (u : ℚ) ^ t.2.2.1 * (v : ℚ) ^ t.2.2.2)
  let phi : ℕ → ℕ × ℕ × ℕ × ℕ := fun w =>
    ((w + 1).factorization 2, (w + 1).factorization 5,
      (w + 1).factorization u, (w + 1).factorization v)
  have hfact_eq : ∀ w ∈ L,
      w + 1 = 2 ^ (phi w).1 * 5 ^ (phi w).2.1 * u ^ (phi w).2.2.1 * v ^ (phi w).2.2.2 := by
    intro w hw
    have hw1 : w + 1 ≠ 0 := by omega
    have hsub : (w + 1).primeFactors ⊆ ({2, 5, u, v} : Finset ℕ) := by
      intro p hp
      have hpP := Nat.prime_of_mem_primeFactors hp
      have hpD := Nat.dvd_of_mem_primeFactors hp
      have hcases := (hL w hw).2.2.2 p hpP hpD
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hcases
    have hprod := Nat.prod_factorization_pow_eq_self hw1
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hsub_prod :
        ∏ p ∈ (w + 1).primeFactors, p ^ (w + 1).factorization p =
          ∏ p ∈ ({2, 5, u, v} : Finset ℕ), p ^ (w + 1).factorization p := by
      refine Finset.prod_subset hsub ?_
      intro p _ hpnot
      have hz : (w + 1).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hpnot
      simp [hz]
    have h25 : (2 : ℕ) ≠ 5 := by decide
    have h2u : (2 : ℕ) ≠ u := by omega
    have h2v : (2 : ℕ) ≠ v := by omega
    rw [hsub_prod] at hprod
    rw [Finset.prod_insert (by simp [h25, h2u, h2v]),
      Finset.prod_insert (by simp [h5u, h5v]),
      Finset.prod_insert (by simp [huv]),
      Finset.prod_singleton] at hprod
    dsimp [phi]
    linarith [hprod]
  have hphi_mem : ∀ w ∈ L, phi w ∈ Box := by
    intro w hw
    have hleM : w + 1 ≤ M := le_trans (Finset.le_sup (f := fun w => w + 1) hw) (le_max_right _ _)
    have h2dvd := (hL w hw).2.2.1
    have hk1 : 1 ≤ (w + 1).factorization 2 :=
      Nat.prime_two.factorization_pos_of_dvd (by omega) h2dvd
    have hfact_le : ∀ p : ℕ, (w + 1).factorization p ≤ w + 1 := by
      intro p
      by_cases hp : p.Prime
      · exact le_trans (Nat.le_of_lt (Nat.lt_pow_self hp.one_lt))
          (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (w + 1) p))
      · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
        omega
    simp only [Box, Kset, Nset, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, phi]
    refine ⟨⟨hk1, by have := hfact_le 2; omega⟩,
      by have := hfact_le 5; omega,
      by have := hfact_le u; omega,
      by have := hfact_le v; omega⟩
  have hphi_inj : Set.InjOn phi L := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := hfact_eq w₁ hw₁
    have h2 := hfact_eq w₂ hw₂
    rw [heq] at h1
    omega
  have hterm_nn : ∀ t ∈ Box, 0 ≤ term t := by
    intro t _
    dsimp [term]
    have hsign_abs : |((-1 : ℚ) ^ t.1) * ((-1 : ℚ) ^ t.2.1) * (eu ^ t.2.2.1) * (ev ^ t.2.2.2)| = 1 := by
      simp [abs_mul, abs_pow, eu, ev, abs_mod3Sign]
    have hnum : 0 ≤ 1 - ((-1 : ℚ) ^ t.1) * ((-1 : ℚ) ^ t.2.1) * (eu ^ t.2.2.1) * (ev ^ t.2.2.2) := by
      have := (abs_le.mp (le_of_eq hsign_abs)).2
      linarith
    have hden : (0 : ℚ) < (2 : ℚ) ^ t.1 * (5 : ℚ) ^ t.2.1 * (u : ℚ) ^ t.2.2.1 * (v : ℚ) ^ t.2.2.2 := by
      have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast (by omega : 0 < u)
      have hvQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
      positivity
    exact div_nonneg hnum hden.le
  have hterm_phi : ∀ w ∈ L, term (phi w) = (2 : ℚ) / ((w : ℚ) + 1) := by
    intro w hw
    have hfe := hfact_eq w hw
    have hm3 : (w + 1) % 3 = 2 := by have := (hL w hw).2.1; omega
    have hsign : ((-1 : ℚ) ^ (phi w).1) * ((-1 : ℚ) ^ (phi w).2.1) *
        (eu ^ (phi w).2.2.1) * (ev ^ (phi w).2.2.2) = -1 := by
      have h2m : mod3Sign 2 = -1 := by simp [mod3Sign]
      have h5m : mod3Sign 5 = -1 := by simp [mod3Sign]
      have hpow_ne : ∀ x e : ℕ, x % 3 ≠ 0 → x ^ e % 3 ≠ 0 := by
        intro x e hx h0
        exact hx (Nat.mod_eq_zero_of_dvd (Nat.prime_three.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0)))
      have h1 : mod3Sign (w + 1) = -1 := by simp [mod3Sign, hm3]
      rw [hfe] at h1
      have h2p : (2 ^ (phi w).1) % 3 ≠ 0 := hpow_ne 2 _ (by decide)
      have h5p : (5 ^ (phi w).2.1) % 3 ≠ 0 := hpow_ne 5 _ (by decide)
      have hup : (u ^ (phi w).2.2.1) % 3 ≠ 0 := hpow_ne u _ hu3
      have hvp : (v ^ (phi w).2.2.2) % 3 ≠ 0 := hpow_ne v _ hv3
      have h25p : (2 ^ (phi w).1 * 5 ^ (phi w).2.1) % 3 ≠ 0 := by
        intro h0
        rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h | h
        · exact h2p (Nat.mod_eq_zero_of_dvd h)
        · exact h5p (Nat.mod_eq_zero_of_dvd h)
      have h25up : (2 ^ (phi w).1 * 5 ^ (phi w).2.1 * u ^ (phi w).2.2.1) % 3 ≠ 0 := by
        intro h0
        rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero h0) with h | h
        · exact h25p (Nat.mod_eq_zero_of_dvd h)
        · exact hup (Nat.mod_eq_zero_of_dvd h)
      rw [mod3Sign_mul h25up hvp, mod3Sign_mul h25p hup, mod3Sign_mul h2p h5p,
        mod3Sign_pow (by decide) _, mod3Sign_pow (by decide) _,
        mod3Sign_pow hu3 _, mod3Sign_pow hv3 _, h2m, h5m] at h1
      exact h1
    have hden : ((2 : ℚ) ^ (phi w).1 * (5 : ℚ) ^ (phi w).2.1 *
        (u : ℚ) ^ (phi w).2.2.1 * (v : ℚ) ^ (phi w).2.2.2) = (w : ℚ) + 1 := by
      exact_mod_cast hfe.symm
    dsimp [term]
    rw [hsign, hden]
    ring
  let t1 : ℕ × ℕ × ℕ × ℕ := (1, 0, 0, 0)
  let t3 : ℕ × ℕ × ℕ × ℕ := (3, 0, 0, 0)
  have hM2 : 2 ≤ M := le_max_left _ _
  have ht1_mem : t1 ∈ Box := by
    simp only [Box, Kset, Nset, t1, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  have ht3_mem : t3 ∈ Box := by
    simp only [Box, Kset, Nset, t3, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
    omega
  have ht1_not : t1 ∉ L.image phi := by
    intro h
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h
    have hfe := hfact_eq w hw
    rw [hweq] at hfe
    have := (hL w hw).1
    norm_num [t1] at hfe
    omega
  have ht3_not : t3 ∉ L.image phi := by
    intro h
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h
    have hfe := hfact_eq w hw
    rw [hweq] at hfe
    have := (hL w hw).1
    norm_num [t3] at hfe
    omega
  have ht13 : t1 ≠ t3 := by decide
  have hsub_box : insert t1 (insert t3 (L.image phi)) ⊆ Box := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨w, hw, rfl⟩
    · exact ht1_mem
    · exact ht3_mem
    · exact hphi_mem w hw
  have hsum_le_box : 1 + (1 / 4 : ℚ) + ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) ≤ ∑ t ∈ Box, term t := by
    have h1 : ∑ t ∈ insert t1 (insert t3 (L.image phi)), term t ≤ ∑ t ∈ Box, term t :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun t ht _ => hterm_nn t ht
    rw [Finset.sum_insert (by simp [ht13, ht1_not]),
      Finset.sum_insert ht3_not,
      Finset.sum_image (fun x hx y hy h => hphi_inj hx hy h)] at h1
    have himg : ∑ w ∈ L, term (phi w) = ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) :=
      Finset.sum_congr rfl fun w hw => hterm_phi w hw
    have ht1v : term t1 = 1 := by norm_num [term, t1]
    have ht3v : term t3 = 1 / 4 := by norm_num [term, t3]
    rw [himg, ht1v, ht3v] at h1
    linarith
  have hbox_split : ∑ t ∈ Box, term t =
      (∑ k ∈ Kset, (1 / 2 : ℚ) ^ k) * (∑ b ∈ Nset, (1 / 5 : ℚ) ^ b) *
        (∑ c ∈ Nset, (1 / (u : ℚ)) ^ c) * (∑ d ∈ Nset, (1 / (v : ℚ)) ^ d) -
      (∑ k ∈ Kset, (-1 / 2 : ℚ) ^ k) * (∑ b ∈ Nset, (-1 / 5 : ℚ) ^ b) *
        (∑ c ∈ Nset, (eu / (u : ℚ)) ^ c) * (∑ d ∈ Nset, (ev / (v : ℚ)) ^ d) := by
    have hterm_eq : ∀ t : ℕ × ℕ × ℕ × ℕ, term t =
        ((1 / 2 : ℚ) ^ t.1 * (1 / 5 : ℚ) ^ t.2.1 * (1 / (u : ℚ)) ^ t.2.2.1 * (1 / (v : ℚ)) ^ t.2.2.2) -
        ((-1 / 2 : ℚ) ^ t.1 * (-1 / 5 : ℚ) ^ t.2.1 * (eu / (u : ℚ)) ^ t.2.2.1 * (ev / (v : ℚ)) ^ t.2.2.2) := by
      intro t
      dsimp [term]
      rw [sub_div]
      congr 1
      · simp only [one_div, mul_inv, inv_pow]
      · simp only [div_pow]
        ring
    have hprod4 : ∀ (f₁ f₂ f₃ f₄ : ℕ → ℚ),
        ∑ t ∈ Box, f₁ t.1 * f₂ t.2.1 * f₃ t.2.2.1 * f₄ t.2.2.2 =
          (∑ k ∈ Kset, f₁ k) * (∑ b ∈ Nset, f₂ b) * (∑ c ∈ Nset, f₃ c) * (∑ d ∈ Nset, f₄ d) := by
      intro f₁ f₂ f₃ f₄
      simp only [Box, Finset.sum_product, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hterm_eq, Finset.sum_sub_distrib, hprod4]
  have hK1 : ∑ k ∈ Kset, (1 / 2 : ℚ) ^ k ≤ 1 := by
    calc ∑ k ∈ Kset, (1 / 2 : ℚ) ^ k
        ≤ (1 / 2 : ℚ) / (1 - 1 / 2) := geom_sum_icc_one_le (by norm_num) (by norm_num) (2 * M)
      _ = 1 := by norm_num
  have hB1 : ∑ b ∈ Nset, (1 / 5 : ℚ) ^ b ≤ 5 / 4 := by
    calc ∑ b ∈ Nset, (1 / 5 : ℚ) ^ b
        ≤ 1 / (1 - 1 / 5 : ℚ) := geom_sum_pos_le (by norm_num) (by norm_num) (2 * M + 2)
      _ = 5 / 4 := by norm_num
  have hU1 : ∑ c ∈ Nset, (1 / (u : ℚ)) ^ c ≤ 11 / 10 := by
    have huQ : (11 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    have h1 := abs_sum_signed_inv_le (u := u) (B := 11 / 10) (by omega)
      (by
        have hden : (0 : ℚ) < (u : ℚ) - 1 := by linarith
        rw [div_le_div_iff₀ hden (by norm_num)]
        linarith)
      1 (by norm_num) (2 * M + 2)
    exact (le_abs_self _).trans h1
  have hV1 : ∑ d ∈ Nset, (1 / (v : ℚ)) ^ d ≤ 257 / 256 := by
    have hvQ : (257 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
    have h1 := abs_sum_signed_inv_le (u := v) (B := 257 / 256) (by omega)
      (by
        have hden : (0 : ℚ) < (v : ℚ) - 1 := by linarith
        rw [div_le_div_iff₀ hden (by norm_num)]
        linarith)
      1 (by norm_num) (2 * M + 2)
    exact (le_abs_self _).trans h1
  have hK2 : |∑ k ∈ Kset, (-1 / 2 : ℚ) ^ k| ≤ 1 / 3 := alt_sum_half_even M
  have hB2 : |∑ b ∈ Nset, (-1 / 5 : ℚ) ^ b| ≤ 5 / 6 := alt_sum_fifth_odd M
  have hU2 : |∑ c ∈ Nset, (eu / (u : ℚ)) ^ c| ≤ 11 / 10 := by
    have huQ : (11 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
    exact abs_sum_signed_inv_le (u := u) (B := 11 / 10) (by omega)
      (by
        have hden : (0 : ℚ) < (u : ℚ) - 1 := by linarith
        rw [div_le_div_iff₀ hden (by norm_num)]
        linarith)
      eu (abs_mod3Sign u) (2 * M + 2)
  have hV2 : |∑ d ∈ Nset, (ev / (v : ℚ)) ^ d| ≤ 257 / 256 := by
    have hvQ : (257 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
    exact abs_sum_signed_inv_le (u := v) (B := 257 / 256) (by omega)
      (by
        have hden : (0 : ℚ) < (v : ℚ) - 1 := by linarith
        rw [div_le_div_iff₀ hden (by norm_num)]
        linarith)
      ev (abs_mod3Sign v) (2 * M + 2)
  have hpos_nn : 0 ≤ ∑ k ∈ Kset, (1 / 2 : ℚ) ^ k := Finset.sum_nonneg fun _ _ => by positivity
  have hB1_nn : 0 ≤ ∑ b ∈ Nset, (1 / 5 : ℚ) ^ b := Finset.sum_nonneg fun _ _ => by positivity
  have hU1_nn : 0 ≤ ∑ c ∈ Nset, (1 / (u : ℚ)) ^ c := Finset.sum_nonneg fun _ _ => by positivity
  have hV1_nn : 0 ≤ ∑ d ∈ Nset, (1 / (v : ℚ)) ^ d := Finset.sum_nonneg fun _ _ => by positivity
  have hterm1 : (∑ k ∈ Kset, (1 / 2 : ℚ) ^ k) * (∑ b ∈ Nset, (1 / 5 : ℚ) ^ b) *
      (∑ c ∈ Nset, (1 / (u : ℚ)) ^ c) * (∑ d ∈ Nset, (1 / (v : ℚ)) ^ d) ≤
      1 * (5 / 4) * (11 / 10) * (257 / 256) := by
    gcongr
  have hterm2 : -((∑ k ∈ Kset, (-1 / 2 : ℚ) ^ k) * (∑ b ∈ Nset, (-1 / 5 : ℚ) ^ b) *
      (∑ c ∈ Nset, (eu / (u : ℚ)) ^ c) * (∑ d ∈ Nset, (ev / (v : ℚ)) ^ d)) ≤
      (1 / 3) * (5 / 6) * (11 / 10) * (257 / 256) := by
    have habs : |(∑ k ∈ Kset, (-1 / 2 : ℚ) ^ k) * (∑ b ∈ Nset, (-1 / 5 : ℚ) ^ b) *
        (∑ c ∈ Nset, (eu / (u : ℚ)) ^ c) * (∑ d ∈ Nset, (ev / (v : ℚ)) ^ d)| ≤
        (1 / 3) * (5 / 6) * (11 / 10) * (257 / 256) := by
      simp only [abs_mul]
      gcongr
    linarith [(abs_le.mp habs).1]
  rw [hbox_split] at hsum_le_box
  linarith

private theorem not_seven_of_witness {e : ℕ} (h5 : 5 ∣ 1 + 7 ^ e)
    (hnot : ¬ ((7 % 25 = 24 ∧ e % 2 = 1) ∨ ((7 % 25 = 7 ∨ 7 % 25 = 18) ∧ e % 4 = 2))) :
    False := by
  have he4 : e % 4 = 2 := by
    have hmod : (1 + 7 ^ e) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    have hpow : (7 ^ e) % 5 = (2 ^ (e % 4)) % 5 := by
      conv_lhs => rw [← Nat.div_add_mod e 4]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (7 ^ 4),
        show (7 ^ 4) % 5 = 1 by decide, one_pow, show 1 % 5 = 1 by decide, one_mul,
        Nat.mod_mod, Nat.pow_mod 7, show 7 % 5 = 2 by decide]
    rw [Nat.add_mod, hpow] at hmod
    have htab : ∀ c : Fin 4, (1 + 2 ^ c.val % 5) % 5 = 0 → c.val = 2 := by decide
    exact htab ⟨e % 4, Nat.mod_lt _ (by decide)⟩ (by simpa using hmod)
  exact hnot (Or.inr ⟨Or.inl rfl, he4⟩)

end OMA.Proof_H1_S3

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1.H1 := by
  classical
  refine ⟨0, ?_⟩
  intro n hn S hS hScard hno3 _ haMin hsimps _ _ _ _ hoddSeed
    _ _ _ _ _ _ _ h5S h7ne hwitness
  exfalso
  obtain ⟨q, hqS, _, hq5shift, hqNotSmall, hq5, r, hrS, hr30, hr5, hrq, _⟩ := hwitness
  have hS_eq : S = ({5, q, r} : Finset ℕ) := by
    have hsub : ({5, q, r} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({5, q, r} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hq5.symm, hr5.symm]),
        Finset.card_insert_of_notMem (by simp [hrq.symm]),
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨hqp, hq2, hq2dvd⟩ := (hS q).mp hqS
  obtain ⟨hrp, hr2, hr2dvd⟩ := (hS r).mp hrS
  obtain ⟨h5p, _, h52dvd⟩ := (hS 5).mp h5S
  have hq3 : q % 3 ≠ 0 := fun h0 =>
    hno3 ((Nat.dvd_of_mod_eq_zero h0).trans ((dvd_pow_self q (by decide)).trans hq2dvd))
  have hr3 : r % 3 ≠ 0 := by omega
  have hq_ne7 : q ≠ 7 := by
    intro hq7
    subst hq7
    exact OMA.Proof_H1_S3.not_seven_of_witness hq5shift hqNotSmall
  have hq11 : 11 ≤ q := by
    have := hqp.two_le
    have hq_ne3 : q ≠ 3 := fun h => hq3 (by simp [h])
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two hq2)
    have hq_ne9 : q ≠ 9 := fun h => hq3 (by simp [h])
    omega
  have hr11 : 11 ≤ r := by omega
  obtain ⟨z, hzS, _, hz257, _, _⟩ := hoddSeed
  rw [hS_eq] at hzS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
  have hz_qr : z = q ∨ z = r := by
    rcases hzS with rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨u, v, hS_uv, hu11, hv257, hu3, hv3, hup, hvp, h5u, h5v, huv⟩ :
      ∃ u v : ℕ, S = ({5, u, v} : Finset ℕ) ∧ 11 ≤ u ∧ 257 ≤ v ∧
        u % 3 ≠ 0 ∧ v % 3 ≠ 0 ∧ u.Prime ∧ v.Prime ∧ 5 ≠ u ∧ 5 ≠ v ∧ u ≠ v := by
    rcases hz_qr with rfl | rfl
    · refine ⟨r, z, ?_, hr11, hz257, hr3, hq3, hrp, hqp, hr5.symm, hq5.symm, hrq⟩
      rw [hS_eq]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    · exact ⟨q, z, hS_eq, hq11, hz257, hq3, hr3, hqp, hrp, hq5.symm, hr5.symm, hrq.symm⟩
  let P : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1)
  have hP_prop : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ n.factorization p = 1 ∧ p % 3 = 1 ∧ 13 ≤ p := by
    intro p hp
    obtain ⟨hp_er, hpf1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp_er
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hppf
    have hp3 : p % 3 = 1 := hsimps p hppf hp2 hpf1
    have hp7 : p ≠ 7 := fun h => h7ne (h ▸ hpf1)
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
    have hp13 : 13 ≤ p := by
      have := hpp.two_le
      omega
    exact ⟨hpp, hp2, hpdvd, hpf1, hp3, hp13⟩
  have hS_sub : S ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hp2, hp2d⟩ := (hS p).mp hp
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hpp, (dvd_pow_self p (by decide)).trans hp2d, hn.2.ne'⟩⟩
  have hP_sub : P ⊆ n.primeFactors.erase 2 := Finset.filter_subset _ _
  have hSP_disj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    obtain ⟨hpp, _, hp2d⟩ := (hS p).mp hpS
    have hge2 : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mp hp2d
    have h1 : n.factorization p = 1 := (Finset.mem_filter.mp hpP).2
    omega
  have hSP_union : S ∪ P = n.primeFactors.erase 2 := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · rintro (hp | hp)
      · exact hS_sub hp
      · exact hP_sub hp
    · intro hp
      obtain ⟨hp2, hppf⟩ := Finset.mem_erase.mp hp
      obtain ⟨hpp, hpdvd, hn0⟩ := Nat.mem_primeFactors.mp hppf
      have hpos : 1 ≤ n.factorization p :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hppf
      by_cases h1 : n.factorization p = 1
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, h1⟩)
      · left
        exact (hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)⟩
  let L : Finset ℕ := P.filter (fun p => ∀ w ∈ P, ¬ w ∣ p + 1)
  let parent : ℕ → ℕ := fun p =>
    if h : ∃ w ∈ P, w ∣ p + 1 then Classical.choose h else 0
  have hpar_spec : ∀ p ∈ P \ L, parent p ∈ P ∧ parent p ∣ p + 1 := by
    intro p hp
    obtain ⟨hpP, hpL⟩ := Finset.mem_sdiff.mp hp
    have hex : ∃ w ∈ P, w ∣ p + 1 := by
      by_contra hno
      push Not at hno
      exact hpL (Finset.mem_filter.mpr ⟨hpP, hno⟩)
    dsimp [parent]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hpar_bound : ∀ p ∈ P \ L, parent p ∈ P ∧ 2 * parent p ≤ p + 1 := by
    intro p hp
    obtain ⟨hwP, hwdvd⟩ := hpar_spec p hp
    have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
    have hpp := hP_prop p hpP
    have hwp := hP_prop (parent p) hwP
    have h2dvd : 2 ∣ p + 1 := by
      have := Nat.odd_iff.mp (hpp.1.odd_of_ne_two hpp.2.1)
      omega
    have hcop : Nat.Coprime 2 (parent p) :=
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hwp.1 hwp.2.1).symm
    have h2wdvd : 2 * parent p ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2dvd hwdvd
    exact ⟨hwP, Nat.le_of_dvd (by omega) h2wdvd⟩
  have hpar_inj : ∀ p₁ ∈ P \ L, ∀ p₂ ∈ P \ L, parent p₁ = parent p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    by_contra hne
    obtain ⟨hwP, hwd1⟩ := hpar_spec p₁ hp₁
    obtain ⟨_, hwd2⟩ := hpar_spec p₂ hp₂
    rw [← heq] at hwd2
    have hp₁P := (Finset.mem_sdiff.mp hp₁).1
    have hp₂P := (Finset.mem_sdiff.mp hp₂).1
    have hp₁pf : p₁ ∈ n.primeFactors := (Finset.mem_erase.mp (hP_sub hp₁P)).2
    have hp₂pf : p₂ ∈ n.primeFactors := (Finset.mem_erase.mp (hP_sub hp₂P)).2
    have hf1 : n.factorization p₁ = 1 := (hP_prop p₁ hp₁P).2.2.2.1
    have hf2 : n.factorization p₂ = 1 := (hP_prop p₂ hp₂P).2.2.2.1
    have h1 : parent p₁ ∣ 1 + p₁ ^ n.factorization p₁ := by
      simpa only [hf1, pow_one, Nat.add_comm] using hwd1
    have h2 : parent p₁ ∣ 1 + p₂ ^ n.factorization p₂ := by
      simpa only [hf2, pow_one, Nat.add_comm] using hwd2
    have hsq : parent p₁ * parent p₁ ∣ 2 * n :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.two_src hn hp₁pf hp₂pf hne h1 h2
    have hwp := hP_prop (parent p₁) hwP
    have hcop2 : Nat.Coprime (parent p₁ * parent p₁) 2 :=
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hwp.1 hwp.2.1).mul_left
        (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hwp.1 hwp.2.1)
    have hsqn : (parent p₁) ^ 2 ∣ n := by
      rw [sq]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul hcop2 hsq
    have hge2 : 2 ≤ n.factorization (parent p₁) :=
      (hwp.1.pow_dvd_iff_le_factorization hn.2.ne').mp hsqn
    have heq1 : n.factorization (parent p₁) = 1 := hwp.2.2.2.1
    omega
  have hP_prod_le : ∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
      ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) := by
    have hrew : ∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p) =
        ∏ p ∈ P, (((p : ℚ) + 1) / (p : ℚ)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := hP_prop p hp
      have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpp.1.ne_zero
      rw [hpp.2.2.2.1, pow_one]
      field_simp [hpQ]
    rw [hrew]
    exact OMA.Proof_H1_S3.chain_prod_bound P L (Finset.filter_subset _ _)
      (fun p hp => by have := (hP_prop p hp).2.2.2.2.2; omega)
      parent hpar_bound hpar_inj
  have hL_smooth : ∀ w ∈ L, 13 ≤ w ∧ w % 3 = 1 ∧ 2 ∣ w + 1 ∧
      ∀ p : ℕ, p.Prime → p ∣ w + 1 → p = 2 ∨ p = 5 ∨ p = u ∨ p = v := by
    intro w hw
    obtain ⟨hwP, hwL⟩ := Finset.mem_filter.mp hw
    have hwp := hP_prop w hwP
    have h2dvd : 2 ∣ w + 1 := by
      have := Nat.odd_iff.mp (hwp.1.odd_of_ne_two hwp.2.1)
      omega
    refine ⟨hwp.2.2.2.2.2, hwp.2.2.2.2.1, h2dvd, ?_⟩
    intro p hpP hpdvd
    by_cases hp2 : p = 2
    · exact Or.inl hp2
    · right
      have hwpf : w ∈ n.primeFactors := (Finset.mem_erase.mp (hP_sub hwP)).2
      have hsrc : p ∣ 1 + w ^ n.factorization w := by
        simpa only [hwp.2.2.2.1, pow_one, Nat.add_comm] using hpdvd
      have hp2n : p ∣ 2 * n :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn hwpf hsrc
      have hpn : p ∣ n :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
          (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2 hpP hp2) hp2n
      have hpmem : p ∈ n.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpP, hpn, hn.2.ne'⟩⟩
      rw [← hSP_union, Finset.mem_union] at hpmem
      rcases hpmem with hpS | hpInP
      · rw [hS_uv] at hpS
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hpS
      · exact False.elim (hwL p hpInP hpdvd)
  have hsum_L : ∑ w ∈ L, (2 : ℚ) / ((w : ℚ) + 1) ≤ 40285 / 92160 :=
    OMA.Proof_H1_S3.smooth_sum_bound hu11 hv257 hu3 hv3 hup hvp h5u h5v huv L hL_smooth
  have hweier : (51875 / 92160 : ℚ) ≤ ∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1)) := by
    have h1 := OMA.Proof_H1_S3.weierstrass_prod_one_sub L (fun w => (2 : ℚ) / ((w : ℚ) + 1))
      (fun w hw => by
        have hw13 : (13 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hL_smooth w hw).1
        constructor
        · positivity
        · rw [div_le_one (by linarith)]
          linarith)
    linarith
  have hL_prod_le : ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) ≤ 92160 / 51875 := by
    have hinv : ∏ w ∈ L, (((w : ℚ) + 1) / ((w : ℚ) - 1)) =
        (∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1)))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun w hw => ?_
      have hw13 : (13 : ℚ) ≤ (w : ℚ) := by exact_mod_cast (hL_smooth w hw).1
      have hw1 : (w : ℚ) + 1 ≠ 0 := by linarith
      have h1 : 1 - (2 : ℚ) / ((w : ℚ) + 1) = ((w : ℚ) - 1) / ((w : ℚ) + 1) := by
        field_simp [hw1]
        ring
      rw [h1, inv_div]
    rw [hinv]
    have hpos : (0 : ℚ) < 51875 / 92160 := by norm_num
    calc (∏ w ∈ L, (1 - (2 : ℚ) / ((w : ℚ) + 1)))⁻¹
        ≤ (51875 / 92160 : ℚ)⁻¹ := inv_anti₀ hpos hweier
      _ = 92160 / 51875 := by norm_num
  have hS_prod_le : ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤
      (26 / 25 : ℚ) * (122 / 121) * (66050 / 66049) := by
    have h5e : 2 ≤ n.factorization 5 :=
      (h5p.pow_dvd_iff_le_factorization hn.2.ne').mp h52dvd
    have hue : 2 ≤ n.factorization u := by
      have huS : u ∈ S := by rw [hS_uv]; simp
      exact (hup.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS u).mp huS).2.2
    have hve : 2 ≤ n.factorization v := by
      have hvS : v ∈ S := by rw [hS_uv]; simp
      exact (hvp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS v).mp hvS).2.2
    rw [hS_uv, Finset.prod_insert (by simp [h5u, h5v]),
      Finset.prod_insert (by simp [huv]), Finset.prod_singleton]
    have hf5 : 1 + 1 / (5 : ℚ) ^ n.factorization 5 ≤ 26 / 25 := by
      calc 1 + 1 / (5 : ℚ) ^ n.factorization 5
          ≤ 1 + 1 / (5 : ℚ) ^ 2 :=
            OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.factor_le_two (by decide) h5e
        _ = 26 / 25 := by norm_num
    have hfu : 1 + 1 / (u : ℚ) ^ n.factorization u ≤ 122 / 121 := by
      have h1 : 1 + 1 / (u : ℚ) ^ n.factorization u ≤ 1 + 1 / (u : ℚ) ^ 2 :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.factor_le_two (by omega) hue
      have huQ : (11 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu11
      have hsq : (121 : ℚ) ≤ (u : ℚ) ^ 2 := by nlinarith
      have h2 : 1 / (u : ℚ) ^ 2 ≤ 1 / 121 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    have hfv : 1 + 1 / (v : ℚ) ^ n.factorization v ≤ 66050 / 66049 := by
      have h1 : 1 + 1 / (v : ℚ) ^ n.factorization v ≤ 1 + 1 / (v : ℚ) ^ 2 :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.factor_le_two (by omega) hve
      have hvQ : (257 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv257
      have hsq : (66049 : ℚ) ≤ (v : ℚ) ^ 2 := by nlinarith
      have h2 : 1 / (v : ℚ) ^ 2 ≤ 1 / 66049 := one_div_le_one_div_of_le (by norm_num) hsq
      linarith
    have hnn5 : 0 ≤ 1 + 1 / (5 : ℚ) ^ n.factorization 5 := by positivity
    have hnnu : 0 ≤ 1 + 1 / (u : ℚ) ^ n.factorization u := by positivity
    have hnnv : 0 ≤ 1 + 1 / (v : ℚ) ^ n.factorization v := by positivity
    calc (1 + 1 / (5 : ℚ) ^ n.factorization 5) *
          ((1 + 1 / (u : ℚ) ^ n.factorization u) * (1 + 1 / (v : ℚ) ^ n.factorization v))
        ≤ (26 / 25) * ((122 / 121) * (66050 / 66049)) := by gcongr
      _ = (26 / 25 : ℚ) * (122 / 121) * (66050 / 66049) := by ring
  have h2_le : 1 + 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1025 / 1024 := by
    have ha10 : 10 ≤ n.factorization 2 := by
      rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
      omega
    have hpow : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ n.factorization 2 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) ha10
    have hdiv : 1 / (2 : ℚ) ^ n.factorization 2 ≤ 1 / (2 : ℚ) ^ 10 :=
      one_div_le_one_div_of_le (by positivity) hpow
    linarith [show (1 : ℚ) + 1 / (2 : ℚ) ^ 10 = 1025 / 1024 by norm_num]
  have hW := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1.weight_eq hn
  rw [← hSP_union, Finset.prod_union hSP_disj] at hW
  have hSnn : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hPnn : 0 ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have h2nn : 0 ≤ 1 + 1 / (2 : ℚ) ^ n.factorization 2 := by positivity
  have hP_le : ∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p) ≤ 92160 / 51875 :=
    hP_prod_le.trans hL_prod_le
  have htot : (2 : ℚ) ≤ (1025 / 1024) * ((26 / 25) * (122 / 121) * (66050 / 66049)) * (92160 / 51875) := by
    calc (2 : ℚ)
        = (1 + 1 / (2 : ℚ) ^ n.factorization 2) *
            ((∏ p ∈ S, (1 + 1 / (p : ℚ) ^ n.factorization p)) *
              (∏ p ∈ P, (1 + 1 / (p : ℚ) ^ n.factorization p))) := hW.symm
      _ ≤ (1025 / 1024) * (((26 / 25) * (122 / 121) * (66050 / 66049)) * (92160 / 51875)) := by
          gcongr
      _ = (1025 / 1024) * ((26 / 25) * (122 / 121) * (66050 / 66049)) * (92160 / 51875) := by ring
  norm_num at htot
