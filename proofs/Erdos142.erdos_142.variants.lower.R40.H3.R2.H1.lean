import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R2

namespace OMA.S142ci

open Finset

/-- One greedy step: some shift covers at least the average number of points. -/
lemma step (N : ℕ) (S U : Finset ℕ) (hS : S ⊆ Icc 1 N) (hU : U ⊆ Icc 1 N) :
    ∃ u v : ℕ, U.card * S.card ≤
      2 * N * (U.filter (fun x => ∃ y ∈ S, x + u = y + v)).card := by
  classical
  by_contra hcon0
  have hcon : ∀ u v : ℕ,
      2 * N * (U.filter (fun x => ∃ y ∈ S, x + u = y + v)).card < U.card * S.card :=
    fun u v => lt_of_not_ge (fun h => hcon0 ⟨u, v, h⟩)
  have hm : 0 < U.card * S.card := lt_of_le_of_lt (Nat.zero_le _) (hcon 0 0)
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      have hUe : U = ∅ := by
        apply Finset.subset_empty.mp
        simpa using hU
      rw [hUe] at hm
      simp at hm
    · exact h0
  set T : Finset (ℕ × ℕ) :=
    (range N ×ˢ ({0} : Finset ℕ)) ∪ (({0} : Finset ℕ) ×ˢ range N) with hT
  have hTcard : T.card ≤ 2 * N := by
    have h1 : T.card ≤ (range N ×ˢ ({0} : Finset ℕ)).card +
        (({0} : Finset ℕ) ×ˢ range N).card := card_union_le _ _
    rw [card_product, card_product, card_range, card_singleton] at h1
    omega
  have hmaps : ((U ×ˢ S : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).MapsTo
      (fun q : ℕ × ℕ => (q.2 - q.1, q.1 - q.2)) T := by
    intro q hq
    rw [mem_coe, mem_product] at hq
    have h1 := mem_Icc.mp (hU hq.1)
    have h2 := mem_Icc.mp (hS hq.2)
    rw [mem_coe, hT, mem_union, mem_product, mem_product, mem_range, mem_range,
      mem_singleton, mem_singleton]
    dsimp only
    omega
  have hsum := card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ p ∈ T,
      ((U ×ˢ S).filter (fun q : ℕ × ℕ => (q.2 - q.1, q.1 - q.2) = p)).card ≤
      (U.filter (fun x => ∃ y ∈ S, x + p.1 = y + p.2)).card := by
    intro p _
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      rw [mem_coe, mem_filter, mem_product] at hq
      rw [mem_coe, mem_filter]
      obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
      refine ⟨hq1, q.2, hq2, ?_⟩
      rw [← hq3]
      dsimp only
      omega
    · intro q hq q' hq' he
      rw [mem_coe, mem_filter] at hq hq'
      have e1 := hq.2
      have e2 := hq'.2
      rw [← e2] at e1
      have e3 := (Prod.mk.injEq _ _ _ _).mp e1
      apply Prod.ext he
      omega
  have hle : ∀ p ∈ T,
      2 * N * ((U ×ˢ S).filter (fun q : ℕ × ℕ => (q.2 - q.1, q.1 - q.2) = p)).card ≤
        U.card * S.card - 1 := by
    intro p hp
    have h1 := hcon p.1 p.2
    have h2 := Nat.mul_le_mul_left (2 * N) (hfib p hp)
    omega
  have hfin : 2 * N * (U.card * S.card) ≤ T.card * (U.card * S.card - 1) := by
    calc 2 * N * (U.card * S.card) = 2 * N * (U ×ˢ S).card := by rw [card_product]
      _ = ∑ p ∈ T, 2 * N *
            ((U ×ˢ S).filter (fun q : ℕ × ℕ => (q.2 - q.1, q.1 - q.2) = p)).card := by
          rw [hsum, mul_sum]
      _ ≤ ∑ _p ∈ T, (U.card * S.card - 1) := sum_le_sum hle
      _ = T.card * (U.card * S.card - 1) := by rw [sum_const, smul_eq_mul]
  have h2 : 2 * N * (U.card * S.card) ≤ 2 * N * (U.card * S.card - 1) :=
    hfin.trans (Nat.mul_le_mul_right _ hTcard)
  have h3 := Nat.le_of_mul_le_mul_left h2 (by omega : 0 < 2 * N)
  omega

/-- The uncovered part shrinks by the factor `1 - |S| / (2N)`. -/
lemma step_unc (N : ℕ) (S U : Finset ℕ) (hS : S ⊆ Icc 1 N) (hU : U ⊆ Icc 1 N) :
    ∃ u v : ℕ, (U.filter (fun x => ¬ ∃ y ∈ S, x + u = y + v)).card * (2 * N) ≤
      U.card * (2 * N - S.card) := by
  classical
  obtain ⟨u, v, h⟩ := step N S U hS hU
  refine ⟨u, v, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := U) (fun x => ∃ y ∈ S, x + u = y + v)
  have h1 : U.card * (2 * N) =
      (U.filter (fun x => ∃ y ∈ S, x + u = y + v)).card * (2 * N) +
      (U.filter (fun x => ¬ ∃ y ∈ S, x + u = y + v)).card * (2 * N) := by
    rw [← add_mul, hsplit]
  have h2 : 2 * N * (U.filter (fun x => ∃ y ∈ S, x + u = y + v)).card =
      (U.filter (fun x => ∃ y ∈ S, x + u = y + v)).card * (2 * N) := mul_comm _ _
  rw [Nat.mul_sub]
  omega

/-- Iterating the greedy step `t` times. -/
lemma iterate (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (t : ℕ) :
    ∃ sh : ℕ → ℕ × ℕ,
      ((Icc 1 N).filter
        (fun x => ∀ i < t, ¬ ∃ y ∈ S, x + (sh i).1 = y + (sh i).2)).card * (2 * N) ^ t
        ≤ N * (2 * N - S.card) ^ t := by
  classical
  induction t with
  | zero => exact ⟨fun _ => (0, 0), by simp⟩
  | succ t ih =>
    obtain ⟨sh, hsh⟩ := ih
    set U := (Icc 1 N).filter
      (fun x => ∀ i < t, ¬ ∃ y ∈ S, x + (sh i).1 = y + (sh i).2) with hU
    obtain ⟨u, v, huv⟩ := step_unc N S U hS (filter_subset _ _)
    refine ⟨fun i => if i = t then (u, v) else sh i, ?_⟩
    have hsub : (Icc 1 N).filter (fun x => ∀ i < t + 1, ¬ ∃ y ∈ S,
        x + ((fun i => if i = t then (u, v) else sh i) i).1 =
          y + ((fun i => if i = t then (u, v) else sh i) i).2) ⊆
        U.filter (fun x => ¬ ∃ y ∈ S, x + u = y + v) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_filter, hU, mem_filter]
      refine ⟨⟨hx.1, fun i hi => ?_⟩, ?_⟩
      · have h1 := hx.2 i (by omega)
        have hne : i ≠ t := by omega
        simpa only [if_neg hne] using h1
      · have h1 := hx.2 t (by omega)
        simpa only [if_true] using h1
    calc _ ≤ (U.filter (fun x => ¬ ∃ y ∈ S, x + u = y + v)).card * (2 * N) ^ (t + 1) :=
          Nat.mul_le_mul_right _ (card_le_card hsub)
      _ = (U.filter (fun x => ¬ ∃ y ∈ S, x + u = y + v)).card * (2 * N) * (2 * N) ^ t := by
          rw [pow_succ]; ring
      _ ≤ U.card * (2 * N - S.card) * (2 * N) ^ t := Nat.mul_le_mul_right _ huv
      _ = U.card * (2 * N) ^ t * (2 * N - S.card) := by ring
      _ ≤ N * (2 * N - S.card) ^ t * (2 * N - S.card) := Nat.mul_le_mul_right _ hsh
      _ = N * (2 * N - S.card) ^ (t + 1) := by rw [pow_succ]; ring

/-- The real estimate: after `t` rounds nothing is left. -/
lemma real_est (j t s c N : ℕ) (hN : N = 4 ^ j) (hj : 1 ≤ j) (hs : s ≤ N)
    (hts : 8 * j * N ≤ t * s)
    (hc : c * (2 * N) ^ t ≤ N * (2 * N - s) ^ t) : c = 0 := by
  by_contra hne
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr hne
  have hNpos : 0 < N := by rw [hN]; positivity
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have ha : (0 : ℝ) < 2 * N := by positivity
  have hsle : s ≤ 2 * N := by omega
  have hsR : (s : ℝ) ≤ 2 * N := by exact_mod_cast hsle
  have hcR : (c : ℝ) * (2 * N) ^ t ≤ N * (2 * N - s) ^ t := by
    have h := (Nat.cast_le (α := ℝ)).mpr hc
    push_cast [Nat.cast_sub hsle] at h
    exact h
  have h1 : (2 * (N : ℝ) - s) ≤ 2 * N * Real.exp (-((s : ℝ) / (2 * N))) := by
    have h := Real.add_one_le_exp (-((s : ℝ) / (2 * N)))
    have h2 : (2 * (N : ℝ) - s) = 2 * N * (-((s : ℝ) / (2 * N)) + 1) := by
      field_simp
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h ha.le
  have h0 : (0 : ℝ) ≤ 2 * N - s := by linarith
  have hR : (8 : ℝ) * j * N ≤ t * s := by exact_mod_cast hts
  have h3 : (2 * (N : ℝ) - s) ^ t ≤ (2 * N) ^ t * Real.exp (-(4 * (j : ℝ))) := by
    calc (2 * (N : ℝ) - s) ^ t ≤ (2 * N * Real.exp (-((s : ℝ) / (2 * N)))) ^ t :=
          pow_le_pow_left₀ h0 h1 t
      _ = (2 * N) ^ t * Real.exp (t * (-((s : ℝ) / (2 * N)))) := by
          rw [mul_pow, Real.exp_nat_mul]
      _ ≤ (2 * N) ^ t * Real.exp (-(4 * (j : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          rw [mul_neg, neg_le_neg_iff, ← mul_div_assoc, le_div_iff₀ ha]
          linarith
  have h4 : (c : ℝ) ≤ N * Real.exp (-(4 * (j : ℝ))) := by
    have hpos : (0 : ℝ) < (2 * N) ^ t := by positivity
    have h : (c : ℝ) * (2 * N) ^ t ≤ (N * Real.exp (-(4 * (j : ℝ)))) * (2 * N) ^ t := by
      calc (c : ℝ) * (2 * N) ^ t ≤ N * (2 * N - s) ^ t := hcR
        _ ≤ N * ((2 * N) ^ t * Real.exp (-(4 * (j : ℝ)))) :=
            mul_le_mul_of_nonneg_left h3 hNR.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right h hpos
  have h5 : (N : ℝ) * Real.exp (-(4 * (j : ℝ))) = (4 * Real.exp (-4)) ^ j := by
    have e1 : Real.exp (-(4 * (j : ℝ))) = Real.exp (-4) ^ j := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have e2 : (N : ℝ) = 4 ^ j := by rw [hN]; push_cast; rfl
    rw [mul_pow, e1, e2]
  have h6 : 4 * Real.exp (-4) < 1 := by
    have e1 := Real.add_one_le_exp (4 : ℝ)
    have e2 : Real.exp (-4) * Real.exp 4 = 1 := by
      rw [← Real.exp_add]
      simp
    have e3 := Real.exp_pos (-4)
    nlinarith
  have h7 : (4 * Real.exp (-4)) ^ j < 1 :=
    pow_lt_one₀ (by positivity) h6 (by omega)
  have h8 : (c : ℝ) < 1 := by rw [h5] at h4; linarith
  have h9 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
  linarith

end OMA.S142ci

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2.H1 := by
  classical
  intro j t hj ht S hS hts
  obtain ⟨sh, hsh⟩ := OMA.S142ci.iterate (4 ^ j) S hS t
  have hSc : S.card ≤ 4 ^ j := by simpa using Finset.card_le_card hS
  have hzero := OMA.S142ci.real_est j t S.card _ (4 ^ j) rfl hj hSc hts hsh
  have hcov : ∀ x ∈ Finset.Icc 1 (4 ^ j),
      ∃ i : Fin t, ∃ y ∈ S, x + (sh i).1 = y + (sh i).2 := by
    intro x hx
    by_contra hno
    have hxmem : x ∈ (Finset.Icc 1 (4 ^ j)).filter
        (fun x => ∀ i < t, ¬ ∃ y ∈ S, x + (sh i).1 = y + (sh i).2) := by
      rw [Finset.mem_filter]
      refine ⟨hx, fun i hi hex => ?_⟩
      exact hno ⟨⟨i, hi⟩, hex⟩
    rw [Finset.card_eq_zero] at hzero
    rw [hzero] at hxmem
    exact Finset.notMem_empty _ hxmem
  refine ⟨fun x => if h : ∃ i : Fin t, ∃ y ∈ S, x + (sh i).1 = y + (sh i).2
    then h.choose else ⟨0, by omega⟩, ?_⟩
  intro c
  refine ⟨(sh c).1, (sh c).2, ?_⟩
  intro x hx hfx
  have h := hcov x hx
  have hspec := h.choose_spec
  simp only [dif_pos h] at hfx
  rw [hfx] at hspec
  exact hspec
