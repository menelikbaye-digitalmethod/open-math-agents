import OMAStatements.S_mo_432968
import Mathlib

theorem OMA.W258.key {n : ℕ} (d : Fin n → ℕ) (hd : ∀ i, 0 < d i) (f : Finset (Fin n) → ℝ)
    (c T : ℝ) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (hf : ∀ t, f t ≤ c + ∑ i ∈ t, g i) :
    ∀ q s, (∑ j ∈ s, (d j : ℝ)) ≤ T →
      OMA.S_mo_432968.expected d f q s ≤ c + ∑ i ∈ s, g i * (1 - d i / T) ^ q := by
  intro q
  induction q with
  | zero =>
    intro s _
    simp only [OMA.S_mo_432968.expected, pow_zero, mul_one]
    exact hf s
  | succ q ih =>
    intro s hs
    by_cases hs0 : s = ∅
    · subst hs0
      simp only [OMA.S_mo_432968.expected, if_true, Finset.sum_empty]
      simpa using hf ∅
    rw [OMA.S_mo_432968.expected, if_neg hs0]
    set D : ℝ := ∑ j ∈ s, (d j : ℝ) with hDdef
    have hD : 0 < D := Finset.sum_pos (fun i _ => by exact_mod_cast hd i)
      (Finset.nonempty_iff_ne_empty.2 hs0)
    set h : Fin n → ℝ := fun i => g i * (1 - d i / T) ^ q with hh
    have hdi : ∀ i ∈ s, (d i : ℝ) ≤ T := fun i hi =>
      le_trans (Finset.single_le_sum (f := fun j => (d j : ℝ)) (fun j _ => by positivity) hi) hs
    have step1 : ∑ k ∈ s, ((d k : ℝ) / D) * OMA.S_mo_432968.expected d f q (s.erase k) ≤
        ∑ k ∈ s, ((d k : ℝ) / D) * (c + ∑ i ∈ s.erase k, h i) := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ih
      refine le_trans ?_ hs
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => by positivity)
    have step2 : ∑ k ∈ s, ((d k : ℝ) / D) * (c + ∑ i ∈ s.erase k, h i) =
        c + ∑ i ∈ s, h i * (1 - d i / D) := by
      have e1 : ∀ k ∈ s, ((d k : ℝ) / D) * (c + ∑ i ∈ s.erase k, h i) =
          (c + ∑ i ∈ s, h i) * ((d k : ℝ) / D) - h k * ((d k : ℝ) / D) := by
        intro k hk
        rw [Finset.sum_erase_eq_sub hk]
        ring
      rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        div_self hD.ne', mul_one]
      have e2 : ∀ i ∈ s, h i * (1 - d i / D) = h i - h i * ((d i : ℝ) / D) := by
        intro i _
        ring
      rw [Finset.sum_congr rfl e2, Finset.sum_sub_distrib]
      ring
    have step3 : ∑ i ∈ s, h i * (1 - d i / D) ≤ ∑ i ∈ s, g i * (1 - d i / T) ^ (q + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hT : D ≤ T := hs
      have hTpos : 0 < T := lt_of_lt_of_le hD hT
      have hr : 0 ≤ 1 - (d i : ℝ) / T := by
        rw [sub_nonneg, div_le_one hTpos]
        exact hdi i hi
      have hle : 1 - (d i : ℝ) / D ≤ 1 - (d i : ℝ) / T := by
        have : (d i : ℝ) / T ≤ (d i : ℝ) / D :=
          div_le_div_of_nonneg_left (by positivity) hD hT
        linarith
      rw [pow_succ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hle (mul_nonneg (hg i) (pow_nonneg hr q))
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_432968.main := by
  intro n q m d hn hm hqm hd hsum
  have hS : (∑ i, (d i : ℝ)) = 2 * ((n : ℝ) - 1) := by
    have : ((∑ i, d i : ℕ) : ℝ) = ((2 * (n - 1) : ℕ) : ℝ) := by rw [hsum]
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
    exact this
  have hSpos : 0 < 2 * ((n : ℝ) - 1) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have part1 : ∀ L : ℝ, 0 ≤ L →
      OMA.S_mo_432968.expected d (fun s => (OMA.S_mo_432968.topDegrees d m s : ℝ)) q
        Finset.univ ≤ m * L + 2 * ((n : ℝ) - 1) * Real.exp (-(q : ℝ) * L / (2 * ((n : ℝ) - 1))) := by
    intro L hL
    set S : ℝ := 2 * ((n : ℝ) - 1) with hSdef
    let g : Fin n → ℝ := fun i => if L < (d i : ℝ) then (d i : ℝ) else 0
    have hg : ∀ i, 0 ≤ g i := fun i => by
      simp only [g]
      split_ifs <;> positivity
    have hgd : ∀ i, (d i : ℝ) ≤ L + g i := fun i => by
      simp only [g]
      split_ifs with h
      · linarith
      · linarith [not_lt.mp h]
    have hf : ∀ t, (OMA.S_mo_432968.topDegrees d m t : ℝ) ≤ m * L + ∑ i ∈ t, g i := by
      intro t
      have hnn : 0 ≤ m * L + ∑ i ∈ t, g i :=
        add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg i)
      unfold OMA.S_mo_432968.topDegrees
      by_cases hne : (t.powersetCard m).Nonempty
      · obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup _ hne (fun u => ∑ i ∈ u, d i)
        rw [heq]
        rw [Finset.mem_powersetCard] at hu
        push_cast
        calc (∑ i ∈ u, (d i : ℝ)) ≤ ∑ i ∈ u, (L + g i) := Finset.sum_le_sum fun i _ => hgd i
          _ = m * L + ∑ i ∈ u, g i := by
            rw [Finset.sum_add_distrib, Finset.sum_const, hu.2, nsmul_eq_mul]
          _ ≤ m * L + ∑ i ∈ t, g i := by
            have := Finset.sum_le_sum_of_subset_of_nonneg hu.1 (fun i _ _ => hg i)
            linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sup_empty]
        simpa using hnn
    have hk := OMA.W258.key d hd _ (m * L) S g hg hf q Finset.univ (le_of_eq hS)
    refine le_trans hk ?_
    gcongr
    calc ∑ i, g i * (1 - d i / S) ^ q ≤ ∑ i, g i * Real.exp (-(q : ℝ) * L / S) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hLi : L < (d i : ℝ)
          · apply mul_le_mul_of_nonneg_left _ (hg i)
            have hdS : (d i : ℝ) ≤ S := by
              rw [← hS]
              exact Finset.single_le_sum (f := fun j => (d j : ℝ)) (fun j _ => by positivity)
                (Finset.mem_univ i)
            have hr : 0 ≤ 1 - (d i : ℝ) / S := by
              rw [sub_nonneg, div_le_one hSpos]
              exact hdS
            have h1 : 1 - (d i : ℝ) / S ≤ Real.exp (-L / S) := by
              have := Real.add_one_le_exp (-(d i : ℝ) / S)
              have h2 : -(d i : ℝ) / S ≤ -L / S :=
                div_le_div_of_nonneg_right (by linarith) hSpos.le
              have h3 := Real.exp_le_exp.mpr h2
              have h4 : -(d i : ℝ) / S + 1 = 1 - d i / S := by ring
              linarith
            calc (1 - (d i : ℝ) / S) ^ q ≤ Real.exp (-L / S) ^ q := pow_le_pow_left₀ hr h1 q
              _ = Real.exp (-(q : ℝ) * L / S) := by
                rw [← Real.exp_nat_mul]
                congr 1
                ring
          · simp [g, hLi]
      _ = (∑ i, g i) * Real.exp (-(q : ℝ) * L / S) := by rw [Finset.sum_mul]
      _ ≤ S * Real.exp (-(q : ℝ) * L / S) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          rw [← hS]
          apply Finset.sum_le_sum
          intro i _
          simp only [g]
          split_ifs
          · exact le_rfl
          · positivity
  refine ⟨part1, ?_⟩
  intro hmq
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq' : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le hm hmq)
  have hqm' : (m : ℝ) ≤ q := by exact_mod_cast hmq
  set S : ℝ := 2 * ((n : ℝ) - 1) with hSdef
  have hlog : 0 ≤ Real.log ((q : ℝ) / m) := Real.log_nonneg (by rw [le_div_iff₀ hm']; linarith)
  have := part1 (S / q * Real.log ((q : ℝ) / m)) (by positivity)
  refine le_trans this (le_of_eq ?_)
  have e : -(q : ℝ) * (S / q * Real.log ((q : ℝ) / m)) / S = -Real.log ((q : ℝ) / m) := by
    field_simp
  rw [e, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp
  ring

