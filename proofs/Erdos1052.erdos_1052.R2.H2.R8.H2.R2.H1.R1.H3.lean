import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1
import Mathlib

/-!
For any fixed cardinality bound `B`, products `∏ p ∈ P, (p + 1) / p` of positive integers
with `P.card ≤ B` cannot approach a rational limit `r` strictly from below.
Consequently, the ratios `(D / C) * 2^a / (2^a + 1)` can match such a product for only
finitely many exponents `a`.
-/

namespace R8H3Proof

private lemma one_add_pow_le {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : (1 : ℚ) ≤ (2 : ℚ) ^ k := one_le_pow₀ (by norm_num)
    have hcoeff : 0 ≤ (2 : ℚ) ^ k - 1 := by linarith
    have hxsq : x * x ≤ x := by nlinarith
    calc
      (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := by rw [pow_succ]
      _ ≤ (1 + ((2 : ℚ) ^ k - 1) * x) * (1 + x) := by
            exact mul_le_mul_of_nonneg_right ih (by linarith)
      _ = 1 + (2 : ℚ) ^ k * x + ((2 : ℚ) ^ k - 1) * (x * x) := by ring
      _ ≤ 1 + (2 : ℚ) ^ k * x + ((2 : ℚ) ^ k - 1) * x := by
            gcongr
      _ = 1 + ((2 : ℚ) ^ (k + 1) - 1) * x := by rw [pow_succ]; ring

private lemma prod_ge_one (P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p) :
    (1 : ℚ) ≤ ∏ p ∈ P, ((p : ℚ) + 1) / p := by
  apply Finset.one_le_prod
  intro p hp
  have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr (hP p hp)
  rw [one_le_div hp0]
  linarith

private lemma prod_gap : ∀ B : ℕ, ∀ r : ℚ, ∃ ε : ℚ, 0 < ε ∧
    ∀ P : Finset ℕ, (∀ p ∈ P, 0 < p) → P.card ≤ B →
      (∏ p ∈ P, ((p : ℚ) + 1) / p) < r →
      (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ r - ε
  | 0, r => by
    by_cases hr : 1 < r
    · refine ⟨r - 1, by linarith, ?_⟩
      intro P _ hcard _
      have hPe : P = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      subst hPe
      simp
    · refine ⟨1, by norm_num, ?_⟩
      intro P hP _ hlt
      have hge := prod_ge_one P hP
      linarith
  | B + 1, r => by
    by_cases hr : r ≤ 1
    · refine ⟨1, by norm_num, ?_⟩
      intro P hP _ hlt
      have hge := prod_ge_one P hP
      linarith
    · push Not at hr
      set δ : ℚ := (r - 1) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      obtain ⟨M0, hM0⟩ := exists_nat_gt ((2 : ℚ) ^ (B + 1) / δ)
      set M : ℕ := max 1 M0
      have hM_pos : 1 ≤ M := le_max_left 1 M0
      have hM_gt : (2 : ℚ) ^ (B + 1) / δ < M :=
        lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_right 1 M0))
      have hsmall : ∀ k ∈ Finset.Ico 1 M, ∃ ε : ℚ, 0 < ε ∧
          ∀ P' : Finset ℕ, (∀ p ∈ P', 0 < p) → P'.card ≤ B →
            (∏ p ∈ P', ((p : ℚ) + 1) / p) < r * k / (k + 1) →
            (∏ p ∈ P', ((p : ℚ) + 1) / p) ≤ r * k / (k + 1) - ε :=
        fun k _ => prod_gap B (r * k / (k + 1))
      choose εf hεf_pos hεf_bound using hsmall
      have hmin_exists : ∃ ε0 : ℚ, 0 < ε0 ∧ ε0 ≤ δ ∧
          ∀ k (hk : k ∈ Finset.Ico 1 M), ε0 ≤ εf k hk := by
        let S : Finset ℚ := (Finset.Ico 1 M).attach.image (fun x => εf x.1 x.2)
        refine ⟨min δ (if hS : S.Nonempty then S.min' hS else δ), ?_, min_le_left _ _, ?_⟩
        · apply lt_min hδ
          split_ifs with hS
          · rw [Finset.lt_min'_iff]
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
            exact hεf_pos x.1 x.2
          · exact hδ
        · intro k hk
          apply le_trans (min_le_right _ _)
          have hmem : εf k hk ∈ S :=
            Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩
          have hS : S.Nonempty := ⟨_, hmem⟩
          rw [dif_pos hS]
          exact Finset.min'_le S _ hmem
      obtain ⟨ε0, hε0_pos, hε0_le_δ, hε0_le_f⟩ := hmin_exists
      refine ⟨ε0, hε0_pos, ?_⟩
      intro P hP hcard hlt
      by_cases hPe : P.Nonempty
      · set m : ℕ := P.min' hPe
        have hm_mem : m ∈ P := Finset.min'_mem P hPe
        have hm_pos : 0 < m := hP m hm_mem
        have hm_qpos : (0 : ℚ) < m := Nat.cast_pos.mpr hm_pos
        by_cases hmM : M ≤ m
        · have hle_each : ∀ p ∈ P, ((p : ℚ) + 1) / p ≤ ((m : ℚ) + 1) / m := by
            intro p hp
            have hmp : m ≤ p := Finset.min'_le P p hp
            have hp_qpos : (0 : ℚ) < p := Nat.cast_pos.mpr (hP p hp)
            have hmp_q : (m : ℚ) ≤ p := Nat.cast_le.mpr hmp
            rw [div_le_div_iff₀ hp_qpos hm_qpos]
            nlinarith
          have hprod_le_pow : (∏ p ∈ P, ((p : ℚ) + 1) / p) ≤ (((m : ℚ) + 1) / m) ^ (B + 1) := by
            calc
              (∏ p ∈ P, ((p : ℚ) + 1) / p)
                  ≤ ∏ _p ∈ P, (((m : ℚ) + 1) / m) := Finset.prod_le_prod
                    (fun p hp => by
                      have hp0 : (0 : ℚ) < p := Nat.cast_pos.mpr (hP p hp)
                      positivity)
                    hle_each
              _ = (((m : ℚ) + 1) / m) ^ P.card := by
                    rw [Finset.prod_const]
              _ ≤ (((m : ℚ) + 1) / m) ^ (B + 1) := by
                    apply pow_le_pow_right₀ _ hcard
                    rw [one_le_div hm_qpos]
                    linarith
          have hrew : ((m : ℚ) + 1) / m = 1 + 1 / (m : ℚ) := by
            field_simp [hm_qpos.ne']
          have hinv_le1 : (1 : ℚ) / (m : ℚ) ≤ 1 := by
            rw [div_le_one hm_qpos]
            exact_mod_cast hm_pos
          have hbern := one_add_pow_le (by positivity : (0 : ℚ) ≤ 1 / (m : ℚ)) hinv_le1 (B + 1)
          have hM_le_m : (M : ℚ) ≤ m := Nat.cast_le.mpr hmM
          have hbound_tail : ((2 : ℚ) ^ (B + 1) - 1) * (1 / (m : ℚ)) ≤ δ := by
            have h1 : (2 : ℚ) ^ (B + 1) < (M : ℚ) * δ := (div_lt_iff₀ hδ).mp hM_gt
            have h2 : (2 : ℚ) ^ (B + 1) - 1 ≤ δ * m := by nlinarith
            calc
              ((2 : ℚ) ^ (B + 1) - 1) * (1 / (m : ℚ)) = ((2 : ℚ) ^ (B + 1) - 1) / m := by ring
              _ ≤ δ := (div_le_iff₀ hm_qpos).mpr (by linarith)
          calc
            (∏ p ∈ P, ((p : ℚ) + 1) / p)
                ≤ (1 + 1 / (m : ℚ)) ^ (B + 1) := by rwa [← hrew]
            _ ≤ 1 + ((2 : ℚ) ^ (B + 1) - 1) * (1 / (m : ℚ)) := hbern
            _ ≤ 1 + δ := by linarith
            _ = r - δ := by dsimp [δ]; ring
            _ ≤ r - ε0 := by linarith
        · push Not at hmM
          have hm_ico : m ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨hm_pos, hmM⟩
          set P' : Finset ℕ := P.erase m
          have hP'_pos : ∀ p ∈ P', 0 < p := fun p hp => hP p (Finset.mem_of_mem_erase hp)
          have hP'_card : P'.card ≤ B := by
            have hc : P'.card = P.card - 1 := Finset.card_erase_of_mem hm_mem
            omega
          have hsplit : (∏ p ∈ P, ((p : ℚ) + 1) / p) =
              (((m : ℚ) + 1) / m) * (∏ p ∈ P', ((p : ℚ) + 1) / p) := by
            rw [← Finset.mul_prod_erase P (fun p => ((p : ℚ) + 1) / p) hm_mem]
          have hm1_pos : (0 : ℚ) < (m : ℚ) + 1 := by linarith
          have hP'_lt : (∏ p ∈ P', ((p : ℚ) + 1) / p) < r * m / (m + 1) := by
            rw [lt_div_iff₀ hm1_pos]
            have h1 : (((m : ℚ) + 1) / m) * (∏ p ∈ P', ((p : ℚ) + 1) / p) < r := by
              rwa [← hsplit]
            have h2 := mul_lt_mul_of_pos_right h1 hm_qpos
            have h3 : (((m : ℚ) + 1) / m) * (∏ p ∈ P', ((p : ℚ) + 1) / p) * m =
                (∏ p ∈ P', ((p : ℚ) + 1) / p) * ((m : ℚ) + 1) := by
              field_simp [hm_qpos.ne']
            linarith
          have hP'_bound := hεf_bound m hm_ico P' hP'_pos hP'_card hP'_lt
          have hfac_ge1 : (1 : ℚ) ≤ ((m : ℚ) + 1) / m := by
            rw [one_le_div hm_qpos]; linarith
          have hεm_pos : 0 < εf m hm_ico := hεf_pos m hm_ico
          calc
            (∏ p ∈ P, ((p : ℚ) + 1) / p)
                = (((m : ℚ) + 1) / m) * (∏ p ∈ P', ((p : ℚ) + 1) / p) := hsplit
            _ ≤ (((m : ℚ) + 1) / m) * (r * m / (m + 1) - εf m hm_ico) := by
                  exact mul_le_mul_of_nonneg_left hP'_bound (by positivity)
            _ = r - (((m : ℚ) + 1) / m) * εf m hm_ico := by
                  field_simp [hm_qpos.ne', hm1_pos.ne']
            _ ≤ r - εf m hm_ico := by nlinarith
            _ ≤ r - ε0 := by linarith [hε0_le_f m hm_ico]
      · rw [Finset.not_nonempty_iff_eq_empty] at hPe
        subst hPe
        simp only [Finset.prod_empty]
        dsimp [δ] at hε0_le_δ
        linarith

end R8H3Proof

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1.H3 := by
  intro C D B hC hD
  have hCq : (0 : ℚ) < C := Nat.cast_pos.mpr hC
  have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  obtain ⟨ε, hε, hgap⟩ := R8H3Proof.prod_gap B ((D : ℚ) / C)
  obtain ⟨N, hN⟩ := exists_nat_gt ((D : ℚ) / C / ε)
  apply (Set.finite_Iio N).subset
  intro a ha
  rcases ha with ⟨P, hP, hcard, heq⟩
  have hprod_pos : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (hP p hp))
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h2a1_pos : (0 : ℚ) < (2 : ℚ) ^ a + 1 := by positivity
  have heq_q : (C : ℚ) * ((2 : ℚ) ^ a + 1) * (∏ p ∈ P, ((p : ℚ) + 1)) =
      (2 : ℚ) ^ a * (D : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) heq
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_prod] using h
  have hprod_eq : (∏ p ∈ P, ((p : ℚ) + 1) / p) =
      ((D : ℚ) / C) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
    rw [Finset.prod_div_distrib]
    field_simp [hCq.ne', h2a1_pos.ne', hprod_pos.ne']
    linarith
  have hprod_lt : (∏ p ∈ P, ((p : ℚ) + 1) / p) < (D : ℚ) / C := by
    rw [hprod_eq]
    have hfrac : (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 1 := by
      rw [div_lt_one h2a1_pos]; linarith
    have hDC : (0 : ℚ) < (D : ℚ) / C := div_pos hDq hCq
    nlinarith
  have hle := hgap P hP hcard hprod_lt
  rw [hprod_eq] at hle
  have hrem : ((D : ℚ) / C) / ((2 : ℚ) ^ a + 1) ≥ ε := by
    have hdiff : ((D : ℚ) / C) - ((D : ℚ) / C) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) =
        ((D : ℚ) / C) / ((2 : ℚ) ^ a + 1) := by
      field_simp [h2a1_pos.ne']
      ring
    linarith
  have h2a1_le : (2 : ℚ) ^ a + 1 ≤ (D : ℚ) / C / ε := by
    rw [le_div_iff₀ hε]
    have := (le_div_iff₀ h2a1_pos).mp hrem
    linarith
  have ha_lt_2a : (a : ℚ) < (2 : ℚ) ^ a := by
    exact_mod_cast Nat.lt_two_pow_self (n := a)
  have ha_lt_N : (a : ℚ) < N := by linarith
  exact Set.mem_Iio.mpr (Nat.cast_lt.mp ha_lt_N)
