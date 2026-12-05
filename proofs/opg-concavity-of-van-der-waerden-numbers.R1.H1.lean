import OMAReductions.R_opg_concavity_of_van_der_waerden_numbers_R1

-- Step opg-concavity-of-van-der-waerden-numbers.R1.H1: hypothesis H1 of reduction opg-concavity-of-van-der-waerden-numbers.R1
-- Credit: @ehsanmok
-- The finitary van der Waerden lemma is adapted from the merged proof of Erdos138.monoAP_guarantee_set_nonempty (by jacklarmer).

namespace OMA.R_opg_concavity_of_van_der_waerden_numbers_R1

open OMA.S_opg_concavity_of_van_der_waerden_numbers

-- Finitary van der Waerden for two colours, from the Hales-Jewett theorem.
lemma vdwH1_exists (L : ℕ) : ∃ N : ℕ, 0 < N ∧ ∀ color : ℕ → Bool,
    ∃ c : Bool, hasProgression color N L c := by
  classical
  obtain ⟨ι, fi, hj⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin L) Bool
  let := fi
  refine ⟨1 + Fintype.card ι * L, by omega, fun color => ?_⟩
  obtain ⟨line, col, mono⟩ := hj fun v => color (1 + ∑ i, (v i).val)
  let fx : ι → ℕ := fun i => ((line.idxFun i).map Fin.val).getD 0
  let wt : ι → ℕ := fun i => if line.idxFun i = none then 1 else 0
  have hd : 0 < ∑ i, wt i := by
    obtain ⟨i, hi⟩ := line.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, by simp [wt, hi]⟩
  have val (j : Fin L) : 1 + ∑ i, (line j i).val = (1 + ∑ i, fx i) + j.val * ∑ i, wt i := by
    have dig i : (line j i).val = fx i + j.val * wt i := by
      cases h : line.idxFun i <;> simp [Combinatorics.Line.coe_apply, fx, wt, h]
    simp only [dig, Finset.sum_add_distrib, Finset.mul_sum, Nat.add_assoc]
  refine ⟨col, 1 + ∑ i, fx i, ∑ i, wt i, by omega, hd, fun i hi => ?_⟩
  have hv := val ⟨i, hi⟩
  have hm := mono ⟨i, hi⟩
  simp only at hv hm
  rw [← hv]
  refine ⟨?_, hm⟩
  have hle : (∑ i' : ι, (line ⟨i, hi⟩ i').val) ≤ ∑ _i' : ι, L :=
    Finset.sum_le_sum fun i' _ => (line ⟨i, hi⟩ i').isLt.le
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  omega

-- Some endpoint forces a red k-term or a blue 3-term progression.
lemma vdwH1_force (k : ℕ) (hk : 3 ≤ k) : ∃ N : ℕ, 0 < N ∧ ∀ color : ℕ → Bool,
    hasProgression color N k true ∨ hasProgression color N 3 false := by
  obtain ⟨N, hN, h⟩ := vdwH1_exists k
  refine ⟨N, hN, fun color => ?_⟩
  obtain ⟨c, s, d, hs, hd, hc⟩ := h color
  cases c with
  | true => exact Or.inl ⟨s, d, hs, hd, hc⟩
  | false => exact Or.inr ⟨s, d, hs, hd, fun i hi => hc i (by omega)⟩

-- Blue points k, k+1, 2k avoid both progressions inside [1, 2k+1].
lemma vdwH1_lower (k : ℕ) (hk : 3 ≤ k) : 2 * k + 2 ≤ w k 3 := by
  obtain ⟨N, hN, hF⟩ := vdwH1_force k hk
  obtain ⟨hpos, hforce⟩ := w_mem (k := k) (ℓ := 3) (n := N) hN hF
  by_contra hlt
  push Not at hlt
  set n := w k 3 with hn
  rcases hforce (fun j => decide (j ≠ k ∧ j ≠ k + 1 ∧ j ≠ 2 * k)) with
    ⟨s, d, hs, hd, h⟩ | ⟨s, d, hs, hd, h⟩
  · simp only [decide_eq_true_eq] at h
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
    · have a1 := h (k - s)
      have a2 := h 0 (by omega)
      have a3 := h (k - 2) (by omega)
      have a4 := h (k - 1) (by omega)
      omega
    · have a1 := h (k - 1) (by omega)
      have a2 := h ((k - 1) / 2) (by omega)
      have a3 := h (k / 2) (by omega)
      have a4 := h ((k - 3) / 2) (by omega)
      have a5 := h ((k - 2) / 2) (by omega)
      omega
    · have a1 := h (k - 1) (by omega)
      have a2 := Nat.mul_le_mul_left (k - 1) hd3
      have hk3 : k = 3 := by omega
      subst hk3
      have b1 := h 1 (by omega)
      have b2 := h 2 (by omega)
      omega
  · have h0 := h 0 (by omega)
    have h1 := h 1 (by omega)
    have h2 := h 2 (by omega)
    simp only [decide_eq_false_iff_not] at h0 h1 h2
    omega

end OMA.R_opg_concavity_of_van_der_waerden_numbers_R1

theorem OMA.solution : OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.H1 := by
  intro k hk
  exact le_trans
    (OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.w_le (by omega)
      (OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.two_k_forces (k + 1) (by omega)))
    (by
      have := OMA.R_opg_concavity_of_van_der_waerden_numbers_R1.vdwH1_lower k hk
      omega)
