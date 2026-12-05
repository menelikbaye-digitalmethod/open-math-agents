import OMAStatements.S_mo_65679

open MeasureTheory Filter Topology
open OMA.S_mo_65679

namespace OMA.P_mo_65679

/-! ### Section 1: Elementary properties of `srwProb` -/

private lemma srwProb_nonneg (d : ℕ) : ∀ (n : ℕ) (x : Fin d → ℤ), 0 ≤ srwProb d n x
  | 0, x => by
      simp only [srwProb]
      split_ifs <;> norm_num
  | n + 1, x => by
      simp only [srwProb]
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg fun j _ =>
        add_nonneg (srwProb_nonneg d n _) (srwProb_nonneg d n _)

private lemma srwProb_neg (d : ℕ) : ∀ (n : ℕ) (x : Fin d → ℤ), srwProb d n (-x) = srwProb d n x
  | 0, x => by
      simp [srwProb]
  | n + 1, x => by
      simp only [srwProb]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have h1 : -x - Pi.single j 1 = -(x + Pi.single j 1) := by abel
      have h2 : -x + Pi.single j 1 = -(x - Pi.single j 1) := by abel
      rw [h1, h2, srwProb_neg d n, srwProb_neg d n, add_comm]

private lemma srwProb_eq_zero_of_lt_abs (d : ℕ) :
    ∀ (n : ℕ) (x : Fin d → ℤ), (∃ k : Fin d, (n : ℤ) < |x k|) → srwProb d n x = 0
  | 0, x, ⟨k, hk⟩ => by
      have hx : x ≠ 0 := by
        intro h0
        subst h0
        simp at hk
      simp [srwProb, hx]
  | n + 1, x, ⟨k, hk⟩ => by
      simp only [srwProb]
      have hsum : ∑ j : Fin d,
          (srwProb d n (x - Pi.single j 1) + srwProb d n (x + Pi.single j 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        let e : Fin d → ℤ := Pi.single j 1
        have hstep : |e k| ≤ 1 := by
          by_cases hkj : k = j
          · subst hkj; simp [e]
          · simp [e, hkj]
        have hsub : (n : ℤ) < |(x - e) k| := by
          simp only [Pi.sub_apply]
          have htri : |x k| - |e k| ≤ |x k - e k| := by
            have := abs_add_le (x k - e k) (e k)
            simp only [sub_add_cancel] at this
            linarith
          push_cast at hk
          linarith
        have hadd : (n : ℤ) < |(x + e) k| := by
          simp only [Pi.add_apply]
          have htri : |x k| - |e k| ≤ |x k + e k| := by
            have := abs_add_le (x k + e k) (-e k)
            simp only [add_neg_cancel_right, abs_neg] at this
            linarith
          push_cast at hk
          linarith
        rw [srwProb_eq_zero_of_lt_abs d n (x - e) ⟨k, hsub⟩,
            srwProb_eq_zero_of_lt_abs d n (x + e) ⟨k, hadd⟩, add_zero]
      rw [hsum, mul_zero]

private lemma finite_support_srwProb (d n : ℕ) : (Function.support (srwProb d n)).Finite := by
  let box : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(n : ℤ)) (n : ℤ))
  refine box.finite_toSet.subset ?_
  intro x hx
  simp only [Finset.mem_coe, box, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  by_contra hnot
  apply hx
  apply srwProb_eq_zero_of_lt_abs d n x ⟨k, ?_⟩
  rw [not_and_or, not_le, not_le] at hnot
  rcases hnot with h1 | h2
  · rw [abs_of_neg (by omega)]; omega
  · rw [abs_of_pos (by omega)]; exact h2

private lemma summable_of_support_subset_srwProb {d n : ℕ} {f : (Fin d → ℤ) → ℝ}
    (h : ∀ x, srwProb d n x = 0 → f x = 0) : Summable f := by
  refine summable_of_hasFiniteSupport ?_
  exact (finite_support_srwProb d n).subset (fun x hx h0 => hx (h x h0))

private lemma srwProb_conv (d : ℕ) :
    ∀ (i j : ℕ) (y : Fin d → ℤ),
      ∑' x : Fin d → ℤ, srwProb d i x * srwProb d j (y - x) = srwProb d (i + j) y
  | 0, j, y => by
      have hfun : (fun x : Fin d → ℤ => srwProb d 0 x * srwProb d j (y - x)) =
          fun x => if x = 0 then srwProb d j y else 0 := by
        ext x
        simp only [srwProb]
        split_ifs with hx
        · subst hx; simp
        · simp
      rw [hfun, tsum_ite_eq, zero_add]
  | i + 1, j, y => by
      rw [Nat.succ_add]
      have hstep : ∀ x : Fin d → ℤ,
          srwProb d (i + 1) x * srwProb d j (y - x) =
            (1 / (2 * d : ℝ)) * ∑ k : Fin d,
              (srwProb d i (x - Pi.single k 1) * srwProb d j (y - x) +
               srwProb d i (x + Pi.single k 1) * srwProb d j (y - x)) := by
        intro x
        simp only [srwProb]
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
      simp_rw [hstep]
      rw [tsum_mul_left]
      have hsumm_sub : ∀ k : Fin d,
          Summable (fun x : Fin d → ℤ =>
            srwProb d i (x - Pi.single k 1) * srwProb d j (y - x)) := by
        intro k
        rw [← (Equiv.addRight (Pi.single k (1 : ℤ))).summable_iff]
        refine summable_of_support_subset_srwProb (d := d) (n := i) ?_
        intro u hu
        simp [hu]
      have hsumm_add : ∀ k : Fin d,
          Summable (fun x : Fin d → ℤ =>
            srwProb d i (x + Pi.single k 1) * srwProb d j (y - x)) := by
        intro k
        rw [← (Equiv.subRight (Pi.single k (1 : ℤ))).summable_iff]
        refine summable_of_support_subset_srwProb (d := d) (n := i) ?_
        intro u hu
        simp [hu]
      rw [Summable.tsum_finsetSum (fun k _ => (hsumm_sub k).add (hsumm_add k))]
      simp only [srwProb]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [(hsumm_sub k).tsum_add (hsumm_add k)]
      have h1 : ∑' x : Fin d → ℤ, srwProb d i (x - Pi.single k 1) * srwProb d j (y - x) =
          srwProb d (i + j) (y - Pi.single k 1) := by
        rw [← (Equiv.addRight (Pi.single k (1 : ℤ))).tsum_eq]
        have hrew : ∀ u : Fin d → ℤ,
            srwProb d i (Equiv.addRight (Pi.single k (1 : ℤ)) u - Pi.single k 1) *
              srwProb d j (y - Equiv.addRight (Pi.single k (1 : ℤ)) u) =
            srwProb d i u * srwProb d j ((y - Pi.single k 1) - u) := by
          intro u
          change srwProb d i (u + Pi.single k 1 - Pi.single k 1) *
              srwProb d j (y - (u + Pi.single k 1)) = _
          rw [add_sub_cancel_right]
          congr 2
          abel
        simp_rw [hrew]
        exact srwProb_conv d i j (y - Pi.single k 1)
      have h2 : ∑' x : Fin d → ℤ, srwProb d i (x + Pi.single k 1) * srwProb d j (y - x) =
          srwProb d (i + j) (y + Pi.single k 1) := by
        rw [← (Equiv.subRight (Pi.single k (1 : ℤ))).tsum_eq]
        have hrew : ∀ u : Fin d → ℤ,
            srwProb d i (Equiv.subRight (Pi.single k (1 : ℤ)) u + Pi.single k 1) *
              srwProb d j (y - Equiv.subRight (Pi.single k (1 : ℤ)) u) =
            srwProb d i u * srwProb d j ((y + Pi.single k 1) - u) := by
          intro u
          change srwProb d i (u - Pi.single k 1 + Pi.single k 1) *
              srwProb d j (y - (u - Pi.single k 1)) = _
          rw [sub_add_cancel]
          congr 2
          abel
        simp_rw [hrew]
        exact srwProb_conv d i j (y + Pi.single k 1)
      rw [h1, h2]

private lemma srwProb_sq_tsum (d i j : ℕ) :
    ∑' x : Fin d → ℤ, srwProb d i x * srwProb d j x = srwProb d (i + j) 0 := by
  have h := srwProb_conv d i j 0
  simp only [zero_sub, srwProb_neg] at h
  exact h

private lemma srwProb_even_le (d m : ℕ) (x : Fin d → ℤ) :
    srwProb d (2 * m) x ≤ srwProb d (2 * m) 0 := by
  have h2m : 2 * m = m + m := by omega
  rw [h2m]
  have hs1 : Summable (fun y : Fin d → ℤ => srwProb d m y ^ 2) :=
    summable_of_support_subset_srwProb (d := d) (n := m) (fun y hy => by simp [hy])
  have hs2 : Summable (fun y : Fin d → ℤ => srwProb d m (x - y) ^ 2) := by
    rw [← (Equiv.subLeft x).summable_iff]
    have hcomp : ((fun y : Fin d → ℤ => srwProb d m (x - y) ^ 2) ∘ Equiv.subLeft x) =
        fun y => srwProb d m y ^ 2 := by
      ext y
      change srwProb d m (x - (x - y)) ^ 2 = srwProb d m y ^ 2
      rw [sub_sub_cancel]
    rw [hcomp]
    exact hs1
  have hs0 : Summable (fun y : Fin d → ℤ => 2 * (srwProb d m y * srwProb d m (x - y))) :=
    summable_of_support_subset_srwProb (d := d) (n := m) (fun y hy => by simp [hy])
  have hle : ∑' y : Fin d → ℤ, 2 * (srwProb d m y * srwProb d m (x - y)) ≤
      ∑' y : Fin d → ℤ, (srwProb d m y ^ 2 + srwProb d m (x - y) ^ 2) :=
    hs0.tsum_le_tsum (fun y => by nlinarith [sq_nonneg (srwProb d m y - srwProb d m (x - y))])
      (hs1.add hs2)
  rw [tsum_mul_left, srwProb_conv, hs1.tsum_add hs2] at hle
  have hsq : ∑' y : Fin d → ℤ, srwProb d m y ^ 2 = srwProb d (m + m) 0 := by
    simpa [sq] using srwProb_sq_tsum d m m
  have hsq2 : ∑' y : Fin d → ℤ, srwProb d m (x - y) ^ 2 = srwProb d (m + m) 0 := by
    rw [← (Equiv.subLeft x).tsum_eq]
    have hrew : ∀ y : Fin d → ℤ, srwProb d m (x - Equiv.subLeft x y) ^ 2 = srwProb d m y ^ 2 := by
      intro y
      change srwProb d m (x - (x - y)) ^ 2 = _
      rw [sub_sub_cancel]
    simp_rw [hrew]
    exact hsq
  rw [hsq, hsq2] at hle
  linarith

private lemma srwProb_odd_le (d : ℕ) (hd : 0 < d) (m : ℕ) (x : Fin d → ℤ) :
    srwProb d (2 * m + 1) x ≤ srwProb d (2 * m) 0 := by
  simp only [srwProb]
  have hsum : ∑ j : Fin d,
      (srwProb d (2 * m) (x - Pi.single j 1) + srwProb d (2 * m) (x + Pi.single j 1)) ≤
      ∑ _j : Fin d, (srwProb d (2 * m) 0 + srwProb d (2 * m) 0) :=
    Finset.sum_le_sum fun j _ => add_le_add (srwProb_even_le d m _) (srwProb_even_le d m _)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  calc (1 / (2 * (d : ℝ))) * ∑ j : Fin d,
        (srwProb d (2 * m) (x - Pi.single j 1) + srwProb d (2 * m) (x + Pi.single j 1))
      ≤ (1 / (2 * (d : ℝ))) * ((d : ℝ) * (srwProb d (2 * m) 0 + srwProb d (2 * m) 0)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = srwProb d (2 * m) 0 := by
        field_simp
        ring

private lemma srwProb_parity (d : ℕ) :
    ∀ (n : ℕ) (x : Fin d → ℤ), (∑ k : Fin d, x k + (n : ℤ)) % 2 ≠ 0 → srwProb d n x = 0
  | 0, x, h => by
      have hx : x ≠ 0 := by
        intro h0
        subst h0
        simp at h
      simp [srwProb, hx]
  | n + 1, x, h => by
      simp only [srwProb]
      have hsum : ∑ j : Fin d,
          (srwProb d n (x - Pi.single j 1) + srwProb d n (x + Pi.single j 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        let e : Fin d → ℤ := Pi.single j 1
        have hsingle : ∑ k : Fin d, e k = 1 := by simp [e]
        have hsub : ∑ k : Fin d, (x - e) k = (∑ k : Fin d, x k) - 1 := by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsingle]
        have hadd : ∑ k : Fin d, (x + e) k = (∑ k : Fin d, x k) + 1 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib, hsingle]
        have h1 : (∑ k : Fin d, (x - e) k + (n : ℤ)) % 2 ≠ 0 := by
          rw [hsub]; push_cast at h; omega
        have h2 : (∑ k : Fin d, (x + e) k + (n : ℤ)) % 2 ≠ 0 := by
          rw [hadd]; push_cast at h; omega
        rw [srwProb_parity d n (x - e) h1, srwProb_parity d n (x + e) h2, add_zero]
      rw [hsum, mul_zero]

private lemma srwProb_odd_zero (d m : ℕ) : srwProb d (2 * m + 1) 0 = 0 := by
  apply srwProb_parity
  simp

/-! ### Section 2: Combinatorial perfect-matching bound (Bound A) -/

private def walkStep {d : ℕ} (s : Fin d × Bool) : Fin d → ℤ :=
  if s.2 then Pi.single s.1 1 else -Pi.single s.1 1

private def walkEnd {d n : ℕ} (w : Fin n → Fin d × Bool) : Fin d → ℤ :=
  ∑ i : Fin n, walkStep (w i)

private def walkCount (d n : ℕ) (x : Fin d → ℤ) : ℕ :=
  (Finset.univ.filter (fun w : Fin n → Fin d × Bool => walkEnd w = x)).card

private lemma walkCount_zero (d : ℕ) (x : Fin d → ℤ) :
    walkCount d 0 x = if x = 0 then 1 else 0 := by
  simp only [walkCount, walkEnd, Finset.univ_eq_empty, Finset.sum_empty]
  split_ifs with hx
  · subst hx; simp
  · have : (Finset.univ.filter (fun _ : Fin 0 → Fin d × Bool => (0 : Fin d → ℤ) = x)) = ∅ := by
      ext w; simp [Ne.symm hx]
    rw [this, Finset.card_empty]

private lemma walkCount_succ (d n : ℕ) (x : Fin d → ℤ) :
    walkCount d (n + 1) x =
      ∑ j : Fin d, (walkCount d n (x - Pi.single j 1) + walkCount d n (x + Pi.single j 1)) := by
  let e : (Fin d × Bool) × (Fin n → Fin d × Bool) ≃ (Fin (n + 1) → Fin d × Bool) :=
    Fin.consEquiv (fun _ => Fin d × Bool)
  have hcard : walkCount d (n + 1) x =
      (Finset.univ.filter (fun p : (Fin d × Bool) × (Fin n → Fin d × Bool) =>
        walkEnd (e p) = x)).card := by
    unfold walkCount
    refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      simpa using hw
    · intro w₁ _ w₂ _ h
      exact e.symm.injective h
    · intro p hp
      refine ⟨e p, ?_, e.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  rw [hcard]
  have hcond : ∀ p : (Fin d × Bool) × (Fin n → Fin d × Bool),
      (walkEnd (e p) = x) ↔ (walkEnd p.2 = x - walkStep p.1) := by
    intro ⟨s, w⟩
    have hend : walkEnd (e (s, w)) = walkStep s + walkEnd w := by
      simp only [walkEnd, e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [hend]
    constructor <;> intro h
    · rw [← h]; abel
    · rw [h]; abel
  simp_rw [hcond]
  have hsplit : (Finset.univ.filter (fun p : (Fin d × Bool) × (Fin n → Fin d × Bool) =>
        walkEnd p.2 = x - walkStep p.1)).card =
      ∑ s : Fin d × Bool,
        (Finset.univ.filter (fun w : Fin n → Fin d × Bool => walkEnd w = x - walkStep s)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  rw [hsplit, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  simp [walkStep, walkCount]

private lemma srwProb_eq_walkCount (d : ℕ) (hd : 0 < d) :
    ∀ (n : ℕ) (x : Fin d → ℤ),
      srwProb d n x = (walkCount d n x : ℝ) / (2 * d : ℝ) ^ n
  | 0, x => by
      simp only [srwProb, walkCount_zero, pow_zero, div_one]
      split_ifs <;> norm_num
  | n + 1, x => by
      simp only [srwProb, walkCount_succ]
      simp_rw [srwProb_eq_walkCount d hd n]
      push_cast
      have hsum_div : ∑ j : Fin d,
          ((walkCount d n (x - Pi.single j 1) : ℝ) / (2 * d : ℝ) ^ n +
           (walkCount d n (x + Pi.single j 1) : ℝ) / (2 * d : ℝ) ^ n) =
          (∑ j : Fin d,
            ((walkCount d n (x - Pi.single j 1) : ℝ) +
             (walkCount d n (x + Pi.single j 1) : ℝ))) / (2 * d : ℝ) ^ n := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro j _
        rw [add_div]
      rw [hsum_div, pow_succ']
      ring

private lemma exists_opposite_step {d m : ℕ} (w : Fin (2 * m + 2) → Fin d × Bool)
    (hw : walkEnd w = 0) :
    ∃ k : Fin (2 * m + 1), w k.succ = ((w 0).1, !(w 0).2) := by
  by_contra hno
  push Not at hno
  have h0 : walkEnd w (w 0).1 = 0 := by rw [hw]; rfl
  rw [walkEnd, Finset.sum_apply, Fin.sum_univ_succ] at h0
  cases hb : (w 0).2
  · have hfirst : walkStep (w 0) (w 0).1 = -1 := by
      simp [walkStep, hb]
    have hrest : ∑ k : Fin (2 * m + 1), walkStep (w k.succ) (w 0).1 ≤ 0 := by
      apply Finset.sum_nonpos
      intro k _
      by_cases hcoord : (w k.succ).1 = (w 0).1
      · have hbool : (w k.succ).2 = false := by
          cases hb' : (w k.succ).2
          · rfl
          · exfalso
            apply hno k
            exact Prod.ext hcoord (by simp [hb, hb'])
        simp [walkStep, hbool, hcoord]
      · unfold walkStep
        split_ifs
        · simp [Pi.single_eq_of_ne (Ne.symm hcoord)]
        · simp [Pi.single_eq_of_ne (Ne.symm hcoord)]
    linarith
  · have hfirst : walkStep (w 0) (w 0).1 = 1 := by
      simp [walkStep, hb]
    have hrest : 0 ≤ ∑ k : Fin (2 * m + 1), walkStep (w k.succ) (w 0).1 := by
      apply Finset.sum_nonneg
      intro k _
      by_cases hcoord : (w k.succ).1 = (w 0).1
      · have hbool : (w k.succ).2 = true := by
          cases hb' : (w k.succ).2
          · exfalso
            apply hno k
            exact Prod.ext hcoord (by simp [hb, hb'])
          · rfl
        simp [walkStep, hbool, hcoord]
      · unfold walkStep
        split_ifs
        · simp [Pi.single_eq_of_ne (Ne.symm hcoord)]
        · simp [Pi.single_eq_of_ne (Ne.symm hcoord)]
    linarith

private lemma walkCount_even_succ_le (d m : ℕ) :
    walkCount d (2 * (m + 1)) 0 ≤ (2 * d) * (2 * m + 1) * walkCount d (2 * m) 0 := by
  have heq : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [heq]
  let S : Finset (Fin (2 * m + 2) → Fin d × Bool) :=
    Finset.univ.filter (fun w => walkEnd w = 0)
  let S0 : Finset (Fin (2 * m) → Fin d × Bool) :=
    Finset.univ.filter (fun w => walkEnd w = 0)
  let T : Finset ((Fin d × Bool) × Fin (2 * m + 1) × (Fin (2 * m) → Fin d × Bool)) :=
    Finset.univ ×ˢ (Finset.univ ×ˢ S0)
  have hTcard : T.card = (2 * d) * (2 * m + 1) * walkCount d (2 * m) 0 := by
    simp only [T, Finset.card_product, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, S0, walkCount]
    ring
  rw [← hTcard]
  unfold walkCount
  change S.card ≤ T.card
  let chooseK : (Fin (2 * m + 2) → Fin d × Bool) → Fin (2 * m + 1) := fun w =>
    if h : walkEnd w = 0 then Classical.choose (exists_opposite_step w h) else ⟨0, by omega⟩
  let f : (Fin (2 * m + 2) → Fin d × Bool) →
      (Fin d × Bool) × Fin (2 * m + 1) × (Fin (2 * m) → Fin d × Bool) := fun w =>
    (w 0, chooseK w, fun r => w ((chooseK w).succAbove r).succ)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro w hw
    have hw0 : walkEnd w = 0 := (Finset.mem_filter.mp hw).2
    have hk : w (chooseK w).succ = ((w 0).1, !(w 0).2) := by
      simp only [chooseK, dif_pos hw0]
      exact Classical.choose_spec (exists_opposite_step w hw0)
    have hcancel : walkStep (w 0) + walkStep (w (chooseK w).succ) = 0 := by
      rw [hk]
      cases hb : (w 0).2 <;> simp [walkStep, hb]
    have hrem : walkEnd (fun r : Fin (2 * m) => w ((chooseK w).succAbove r).succ) = 0 := by
      have htot : walkEnd w =
          walkStep (w 0) + (walkStep (w (chooseK w).succ) +
            walkEnd (fun r : Fin (2 * m) => w ((chooseK w).succAbove r).succ)) := by
        rw [walkEnd, Fin.sum_univ_succ]
        congr 1
        exact Fin.sum_univ_succAbove (fun i : Fin (2 * m + 1) => walkStep (w i.succ)) (chooseK w)
      rw [hw0, ← add_assoc, hcancel, zero_add] at htot
      exact htot.symm
    simp only [Finset.mem_coe, T, f, Finset.mem_product, Finset.mem_univ, true_and, S0,
      Finset.mem_filter]
    exact hrem
  · intro w₁ hw₁ w₂ hw₂ hfeq
    have hw₁0 : walkEnd w₁ = 0 := (Finset.mem_filter.mp hw₁).2
    have hw₂0 : walkEnd w₂ = 0 := (Finset.mem_filter.mp hw₂).2
    have h0 : w₁ 0 = w₂ 0 := congrArg Prod.fst hfeq
    have hk_eq : chooseK w₁ = chooseK w₂ := congrArg (fun p => p.2.1) hfeq
    have hrest : (fun r => w₁ ((chooseK w₁).succAbove r).succ) =
        (fun r => w₂ ((chooseK w₂).succAbove r).succ) := congrArg (fun p => p.2.2) hfeq
    have hk₁ : w₁ (chooseK w₁).succ = ((w₁ 0).1, !(w₁ 0).2) := by
      simp only [chooseK, dif_pos hw₁0]
      exact Classical.choose_spec (exists_opposite_step w₁ hw₁0)
    have hk₂ : w₂ (chooseK w₂).succ = ((w₂ 0).1, !(w₂ 0).2) := by
      simp only [chooseK, dif_pos hw₂0]
      exact Classical.choose_spec (exists_opposite_step w₂ hw₂0)
    funext i
    refine Fin.cases ?_ ?_ i
    · exact h0
    · intro j
      refine (chooseK w₁).succAboveCases ?_ ?_ j
      · rw [hk₁, hk_eq, hk₂, h0]
      · intro r
        have hr := congrFun hrest r
        rw [← hk_eq] at hr
        exact hr

private def oddProd : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddProd m

private lemma walkCount_even_le (d : ℕ) :
    ∀ m : ℕ, walkCount d (2 * m) 0 ≤ (2 * d) ^ m * oddProd m
  | 0 => by simp [walkCount_zero, oddProd]
  | m + 1 => by
      calc walkCount d (2 * (m + 1)) 0
          ≤ (2 * d) * (2 * m + 1) * walkCount d (2 * m) 0 := walkCount_even_succ_le d m
        _ ≤ (2 * d) * (2 * m + 1) * ((2 * d) ^ m * oddProd m) :=
            Nat.mul_le_mul_left _ (walkCount_even_le d m)
        _ = (2 * d) ^ (m + 1) * oddProd (m + 1) := by
            simp only [oddProd, pow_succ]
            ring

private lemma srwProb_even_zero_le_oddProd (d : ℕ) (hd : 0 < d) (m : ℕ) :
    srwProb d (2 * m) 0 ≤ (oddProd m : ℝ) / (2 * d : ℝ) ^ m := by
  rw [srwProb_eq_walkCount d hd]
  have hcast : (walkCount d (2 * m) 0 : ℝ) ≤ (2 * d : ℝ) ^ m * (oddProd m : ℝ) := by
    exact_mod_cast walkCount_even_le d m
  have h2d : (0 : ℝ) < (2 * d : ℝ) ^ m := by positivity
  calc (walkCount d (2 * m) 0 : ℝ) / (2 * d : ℝ) ^ (2 * m)
      ≤ ((2 * d : ℝ) ^ m * (oddProd m : ℝ)) / (2 * d : ℝ) ^ (2 * m) :=
        div_le_div_of_nonneg_right hcast (by positivity)
    _ = (oddProd m : ℝ) / (2 * d : ℝ) ^ m := by
        rw [two_mul m, pow_add, mul_div_mul_left _ _ h2d.ne']

private lemma nine_div_four_le_pow (m : ℕ) (hm : 2 ≤ m) :
    (9 / 4 : ℝ) ≤ ((m + 1 : ℝ) / m) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hbase : ((m + 1 : ℝ) / m) = 1 / (m : ℝ) + 1 := by
    field_simp
    ring
  rw [hbase, add_pow]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    simp only [Finset.mem_range]
    omega
  have hsum' : ∑ k ∈ ({0, 1, 2} : Finset ℕ),
        (1 / (m : ℝ)) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1),
        (1 / (m : ℝ)) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  refine le_trans ?_ hsum'
  have hch2 : (m.choose 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have hm1 : 1 ≤ m := by omega
    rw [Nat.cast_div heven (by norm_num), Nat.cast_mul, Nat.cast_sub hm1]
    norm_num
  have h3 : ∑ k ∈ ({0, 1, 2} : Finset ℕ),
      (1 / (m : ℝ)) ^ k * (1 : ℝ) ^ (m - k) * (m.choose k : ℝ) =
      1 + (1 / (m : ℝ)) * (m : ℝ) + (1 / (m : ℝ)) ^ 2 * (m.choose 2 : ℝ) := by
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [h3, hch2]
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  field_simp
  nlinarith

private lemma oddProd_div_two_pow_le :
    ∀ m : ℕ, 1 ≤ m → (oddProd m : ℝ) / (2 : ℝ) ^ m ≤ 2 * (4 * (m : ℝ) / 9) ^ m
  | 0, h => by omega
  | 1, _ => by norm_num [oddProd]
  | 2, _ => by norm_num [oddProd]
  | m + 3, _ => by
      have ih := oddProd_div_two_pow_le (m + 2) (by omega)
      have h94 := nine_div_four_le_pow (m + 2) (by omega)
      have hm2_pos : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      calc (oddProd (m + 3) : ℝ) / (2 : ℝ) ^ (m + 3)
          = ((2 * ((m + 2 : ℕ) : ℝ) + 1) / 2) * ((oddProd (m + 2) : ℝ) / (2 : ℝ) ^ (m + 2)) := by
              simp only [oddProd, pow_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
              ring
        _ ≤ ((2 * ((m + 2 : ℕ) : ℝ) + 1) / 2) * (2 * (4 * ((m + 2 : ℕ) : ℝ) / 9) ^ (m + 2)) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ (((m + 2 : ℕ) : ℝ) + 1) * ((4 / 9 : ℝ) * ((((m + 2 : ℕ) : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)) *
              (2 * (4 * ((m + 2 : ℕ) : ℝ) / 9) ^ (m + 2)) := by
              have h1 : (2 * ((m + 2 : ℕ) : ℝ) + 1) / 2 ≤ ((m + 2 : ℕ) : ℝ) + 1 := by linarith
              have h2 : (1 : ℝ) ≤ (4 / 9 : ℝ) * ((((m + 2 : ℕ) : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2) := by
                linarith
              have h3 : (2 * ((m + 2 : ℕ) : ℝ) + 1) / 2 ≤
                  (((m + 2 : ℕ) : ℝ) + 1) *
                    ((4 / 9 : ℝ) * ((((m + 2 : ℕ) : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)) := by
                nlinarith
              exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 * (4 * ((m + 3 : ℕ) : ℝ) / 9) ^ (m + 3) := by
              have hm3 : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
              rw [hm3, pow_succ]
              have hpow : ((((m + 2 : ℕ) : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2) *
                  (4 * ((m + 2 : ℕ) : ℝ) / 9) ^ (m + 2) =
                  (4 * (((m + 2 : ℕ) : ℝ) + 1) / 9) ^ (m + 2) := by
                rw [← mul_pow]
                congr 1
                field_simp
              calc (((m + 2 : ℕ) : ℝ) + 1) *
                      ((4 / 9 : ℝ) * ((((m + 2 : ℕ) : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2)) *
                      (2 * (4 * ((m + 2 : ℕ) : ℝ) / 9) ^ (m + 2))
                  = 2 * (4 * (((m + 2 : ℕ) : ℝ) + 1) / 9) *
                      (((((m + 2 : ℕ) : ℝ) + 1) / ((m + 2 : ℕ) : ℝ)) ^ (m + 2) *
                        (4 * ((m + 2 : ℕ) : ℝ) / 9) ^ (m + 2)) := by ring
                _ = 2 * (4 * (((m + 2 : ℕ) : ℝ) + 1) / 9) *
                      (4 * (((m + 2 : ℕ) : ℝ) + 1) / 9) ^ (m + 2) := by rw [hpow]
                _ = 2 * ((4 * (((m + 2 : ℕ) : ℝ) + 1) / 9) ^ (m + 2) *
                      (4 * (((m + 2 : ℕ) : ℝ) + 1) / 9)) := by ring

private lemma srwProb_even_zero_le_comb (d : ℕ) (hd : 0 < d) (m : ℕ) (hm : 1 ≤ m) :
    srwProb d (2 * m) 0 ≤ 2 * (4 * (m : ℝ) / (9 * d)) ^ m := by
  calc srwProb d (2 * m) 0
      ≤ (oddProd m : ℝ) / (2 * d : ℝ) ^ m := srwProb_even_zero_le_oddProd d hd m
    _ = ((oddProd m : ℝ) / (2 : ℝ) ^ m) / (d : ℝ) ^ m := by
        rw [mul_pow, div_div]
    _ ≤ (2 * (4 * (m : ℝ) / 9) ^ m) / (d : ℝ) ^ m :=
        div_le_div_of_nonneg_right (oddProd_div_two_pow_le m hm) (by positivity)
    _ = 2 * (4 * (m : ℝ) / (9 * d)) ^ m := by
        rw [mul_div_assoc, ← div_pow, div_div]

/-! ### Section 3: Real Fourier formula and Gaussian bound (Bound B) -/

private noncomputable def μUnit : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private noncomputable def μCube (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => μUnit)

private lemma isProbabilityMeasure_μUnit : IsProbabilityMeasure μUnit := by
  constructor
  simp [μUnit, Real.volume_Icc]

private lemma isProbabilityMeasure_μCube (d : ℕ) : IsProbabilityMeasure (μCube d) := by
  have : IsProbabilityMeasure μUnit := isProbabilityMeasure_μUnit
  unfold μCube
  infer_instance

private noncomputable def charFun (d : ℕ) (θ : Fin d → ℝ) : ℝ :=
  (1 / (d : ℝ)) * ∑ j : Fin d, Real.cos (2 * Real.pi * θ j)

private lemma abs_charFun_le_one (d : ℕ) (hd : 0 < d) (θ : Fin d → ℝ) :
    |charFun d θ| ≤ 1 := by
  unfold charFun
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
  have hsum : |∑ j : Fin d, Real.cos (2 * Real.pi * θ j)| ≤ (d : ℝ) := by
    calc |∑ j : Fin d, Real.cos (2 * Real.pi * θ j)|
        ≤ ∑ j : Fin d, |Real.cos (2 * Real.pi * θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
      _ = d := by simp
  calc (1 / (d : ℝ)) * |∑ j : Fin d, Real.cos (2 * Real.pi * θ j)|
      ≤ (1 / (d : ℝ)) * d := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

private lemma integral_cos_two_pi_int (m : ℤ) (hm : m ≠ 0) (c : ℝ) :
    ∫ t, Real.cos (2 * Real.pi * (m : ℝ) * t + c) ∂μUnit = 0 := by
  unfold μUnit
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun t => Real.sin (2 * Real.pi * (m : ℝ) * t + c) / (2 * Real.pi * (m : ℝ))
  have hm_ne : (2 * Real.pi * (m : ℝ)) ≠ 0 := by
    have h1 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (2 * Real.pi * (m : ℝ) * t + c)) t := by
    intro t _
    have hlin : HasDerivAt (fun s => 2 * Real.pi * (m : ℝ) * s + c) (2 * Real.pi * (m : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi * (m : ℝ))).add_const c
    have hsin := hlin.sin.div_const (2 * Real.pi * (m : ℝ))
    have h3 : Real.cos (2 * Real.pi * (m : ℝ) * t + c) * (2 * Real.pi * (m : ℝ)) /
        (2 * Real.pi * (m : ℝ)) = Real.cos (2 * Real.pi * (m : ℝ) * t + c) :=
      mul_div_cancel_right₀ _ hm_ne
    rwa [h3] at hsin
  have hint : IntervalIntegrable (fun t => Real.cos (2 * Real.pi * (m : ℝ) * t + c)) volume 0 1 :=
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_one, mul_zero, zero_add]
  have hsin : Real.sin (2 * Real.pi * (m : ℝ) + c) = Real.sin c := by
    rw [add_comm, mul_comm (2 * Real.pi) (m : ℝ), Real.sin_add_int_mul_two_pi]
  rw [hsin, sub_self]

private lemma integral_cos_dot_eq_ite (d : ℕ) (x : Fin d → ℤ) :
    ∫ θ, Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j) ∂(μCube d) =
      if x = 0 then 1 else 0 := by
  have : IsProbabilityMeasure μUnit := isProbabilityMeasure_μUnit
  have : IsProbabilityMeasure (μCube d) := isProbabilityMeasure_μCube d
  split_ifs with hx
  · subst hx
    simp
  · have hex : ∃ k : Fin d, x k ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    obtain ⟨k, hk⟩ := hex
    cases d with
    | zero => exact k.elim0
    | succ d' =>
      have : IsProbabilityMeasure (μCube d') := isProbabilityMeasure_μCube d'
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) k
      have hmp : MeasurePreserving e (μCube (d' + 1)) (μUnit.prod (μCube d')) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => μUnit) k
      let f : (Fin (d' + 1) → ℝ) → ℝ :=
        fun θ => Real.cos (2 * Real.pi * ∑ j : Fin (d' + 1), (x j : ℝ) * θ j)
      have hf_eq : ∫ θ, f θ ∂(μCube (d' + 1)) = ∫ p, f (e.symm p) ∂(μUnit.prod (μCube d')) := by
        rw [← hmp.integral_comp' (g := fun p => f (e.symm p))]
        congr 1; ext θ; simp
      rw [hf_eq]
      have hint : Integrable (fun p : ℝ × (Fin d' → ℝ) => f (e.symm p)) (μUnit.prod (μCube d')) := by
        refine Integrable.of_bound ?_ 1 ?_
        · have hf_cont : Continuous f := by
            unfold f
            fun_prop
          exact (hf_cont.measurable.comp e.symm.measurable).aestronglyMeasurable
        · exact Filter.Eventually.of_forall fun p => by
            simpa [f, Real.norm_eq_abs] using Real.abs_cos_le_one _
      rw [integral_prod_symm _ hint]
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro θ'
      have hsum_eq : ∀ t : ℝ,
          2 * Real.pi * ∑ j : Fin (d' + 1), (x j : ℝ) * (e.symm (t, θ')) j =
            2 * Real.pi * (x k : ℝ) * t +
              2 * Real.pi * ∑ r : Fin d', (x (k.succAbove r) : ℝ) * θ' r := by
        intro t
        rw [Fin.sum_univ_succAbove _ k]
        have h1 : (e.symm (t, θ')) k = t := by
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have h2 : ∀ r : Fin d', (e.symm (t, θ')) (k.succAbove r) = θ' r := by
          intro r
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        simp only [h1, h2]
        ring
      simp only [f]
      simp_rw [hsum_eq]
      exact integral_cos_two_pi_int (x k) hk _

private lemma srwProb_eq_fourier (d : ℕ) (hd : 0 < d) :
    ∀ (n : ℕ) (x : Fin d → ℤ),
      srwProb d n x =
        ∫ θ, (charFun d θ) ^ n *
          Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j) ∂(μCube d)
  | 0, x => by
      simpa [srwProb] using (integral_cos_dot_eq_ite d x).symm
  | n + 1, x => by
      have : IsProbabilityMeasure (μCube d) := isProbabilityMeasure_μCube d
      simp only [srwProb]
      simp_rw [srwProb_eq_fourier d hd n]
      have hint_term : ∀ (y : Fin d → ℤ),
          Integrable (fun θ : Fin d → ℝ =>
            (charFun d θ) ^ n *
              Real.cos (2 * Real.pi * ∑ j : Fin d, (y j : ℝ) * θ j)) (μCube d) := by
        intro y
        refine Integrable.of_bound ?_ 1 ?_
        · apply Continuous.aestronglyMeasurable
          unfold charFun
          fun_prop
        · exact Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            calc |charFun d θ| ^ n * |Real.cos _|
                ≤ 1 ^ n * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_charFun_le_one d hd θ) n)
                    (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
              _ = 1 := by simp
      have hcomb : ∀ k : Fin d,
          (∫ θ, (charFun d θ) ^ n *
              Real.cos (2 * Real.pi * ∑ j : Fin d, ((x - (Pi.single k 1 : Fin d → ℤ)) j : ℝ) * θ j) ∂(μCube d)) +
          (∫ θ, (charFun d θ) ^ n *
              Real.cos (2 * Real.pi * ∑ j : Fin d, ((x + (Pi.single k 1 : Fin d → ℤ)) j : ℝ) * θ j) ∂(μCube d)) =
          ∫ θ, (charFun d θ) ^ n *
            (2 * Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j) *
              Real.cos (2 * Real.pi * θ k)) ∂(μCube d) := by
        intro k
        let e : Fin d → ℤ := Pi.single k 1
        rw [← integral_add (hint_term (x - e)) (hint_term (x + e))]
        congr 1; ext θ
        have hsub : ∑ j : Fin d, ((x - e) j : ℝ) * θ j =
            (∑ j : Fin d, (x j : ℝ) * θ j) - θ k := by
          have : ∀ j : Fin d, ((x - e) j : ℝ) * θ j = (x j : ℝ) * θ j - (e j : ℝ) * θ j := by
            intro j; simp [sub_mul]
          simp_rw [this, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp [e]
          · intro j _ hjk; simp [e, Pi.single_eq_of_ne hjk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        have hadd : ∑ j : Fin d, ((x + e) j : ℝ) * θ j =
            (∑ j : Fin d, (x j : ℝ) * θ j) + θ k := by
          have : ∀ j : Fin d, ((x + e) j : ℝ) * θ j = (x j : ℝ) * θ j + (e j : ℝ) * θ j := by
            intro j; simp [add_mul]
          simp_rw [this, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp [e]
          · intro j _ hjk; simp [e, Pi.single_eq_of_ne hjk]
          · intro hk; exact (hk (Finset.mem_univ k)).elim
        rw [hsub, hadd, mul_sub, mul_add, Real.cos_sub, Real.cos_add]
        ring
      simp_rw [hcomb]
      rw [← integral_finsetSum]
      · rw [← integral_const_mul]
        congr 1; ext θ
        unfold charFun
        rw [pow_succ]
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hsum_pull : ∑ k : Fin d,
            (((1 / (d : ℝ)) * ∑ j : Fin d, Real.cos (2 * Real.pi * θ j)) ^ n *
              (2 * Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j) *
                Real.cos (2 * Real.pi * θ k))) =
            ((1 / (d : ℝ)) * ∑ j : Fin d, Real.cos (2 * Real.pi * θ j)) ^ n *
              (2 * Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j)) *
              ∑ k : Fin d, Real.cos (2 * Real.pi * θ k) := by
          simp_rw [← mul_assoc]
          rw [← Finset.mul_sum]
        rw [hsum_pull]
        field_simp
      · intro k _
        refine Integrable.of_bound ?_ 2 ?_
        · apply Continuous.aestronglyMeasurable
          unfold charFun
          fun_prop
        · exact Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 : |charFun d θ| ^ n ≤ 1 := by
              simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_charFun_le_one d hd θ) n
            have h2 := Real.abs_cos_le_one (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j)
            have h3 := Real.abs_cos_le_one (2 * Real.pi * θ k)
            have h23 : 2 * |Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j)| *
                |Real.cos (2 * Real.pi * θ k)| ≤ 2 := by
              nlinarith [abs_nonneg (Real.cos (2 * Real.pi * θ k)),
                abs_nonneg (Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j))]
            calc |charFun d θ| ^ n *
                  (2 * |Real.cos (2 * Real.pi * ∑ j : Fin d, (x j : ℝ) * θ j)| *
                    |Real.cos (2 * Real.pi * θ k)|)
                ≤ 1 * 2 := mul_le_mul h1 h23 (by positivity) (by norm_num)
              _ = 2 := one_mul 2

private lemma cos_two_pi_le_one_sub_eight_sq {u : ℝ} (hu : |u| ≤ 1 / 4) :
    Real.cos (2 * Real.pi * u) ≤ 1 - 8 * u ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx0 : 0 ≤ Real.pi * |u| := mul_nonneg hpi.le (abs_nonneg u)
  have hx1 : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin hx0 hx1
  have h2u : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    have : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp
    linarith
  have hsq : 4 * u ^ 2 ≤ (Real.sin (Real.pi * u)) ^ 2 := by
    have h1 : (2 * |u|) ^ 2 ≤ (Real.sin (Real.pi * |u|)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2u 2
    have h2 : (2 * |u|) ^ 2 = 4 * u ^ 2 := by
      rw [mul_pow, sq_abs]; norm_num
    have h3 : (Real.sin (Real.pi * |u|)) ^ 2 = (Real.sin (Real.pi * u)) ^ 2 := by
      rcases le_total 0 u with hu0 | hu0
      · rw [abs_of_nonneg hu0]
      · rw [abs_of_nonpos hu0, mul_neg, Real.sin_neg, neg_sq]
    linarith
  have hcos : Real.cos (2 * Real.pi * u) = 1 - 2 * (Real.sin (Real.pi * u)) ^ 2 := by
    have h := Real.cos_two_mul (Real.pi * u)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * u)
    have harg : 2 * (Real.pi * u) = 2 * Real.pi * u := by ring
    rw [harg] at h
    linarith
  linarith

private noncomputable def foldHalf (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then t else if t ≤ 3 / 4 then t - 1 / 2 else t - 1

private lemma abs_cos_two_pi_le_foldHalf {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |Real.cos (2 * Real.pi * t)| ≤ 1 - 8 * (foldHalf t) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold foldHalf
  split_ifs with h1 h2
  · have habs : |t| ≤ 1 / 4 := by rw [abs_of_nonneg ht.1]; exact h1
    have hnn : 0 ≤ Real.cos (2 * Real.pi * t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.1], by nlinarith⟩
    rw [abs_of_nonneg hnn]
    exact cos_two_pi_le_one_sub_eight_sq habs
  · push Not at h1
    have habs : |t - 1 / 2| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have hcos_eq : Real.cos (2 * Real.pi * t) = -Real.cos (2 * Real.pi * (t - 1 / 2)) := by
      have : 2 * Real.pi * t = 2 * Real.pi * (t - 1 / 2) + Real.pi := by ring
      rw [this, Real.cos_add_pi]
    have hnn : 0 ≤ Real.cos (2 * Real.pi * (t - 1 / 2)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
    rw [hcos_eq, abs_neg, abs_of_nonneg hnn]
    exact cos_two_pi_le_one_sub_eight_sq habs
  · push Not at h1 h2
    have habs : |t - 1| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> linarith [ht.2]
    have hcos_eq : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t - 1)) := by
      have : 2 * Real.pi * t = 2 * Real.pi * (t - 1) + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi]
    have hnn : 0 ≤ Real.cos (2 * Real.pi * (t - 1)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [ht.2], by nlinarith [ht.2]⟩
    rw [hcos_eq, abs_of_nonneg hnn]
    exact cos_two_pi_le_one_sub_eight_sq habs

private lemma integral_exp_foldHalf_le (c : ℝ) (hc : 0 < c) :
    ∫ t, Real.exp (-c * (foldHalf t) ^ 2) ∂μUnit ≤ 2 * Real.sqrt (Real.pi / c) := by
  unfold μUnit
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint_all : ∀ a b : ℝ,
      IntervalIntegrable (fun t => Real.exp (-c * (foldHalf t) ^ 2)) volume a b := by
    intro a b
    have hmeas : Measurable (fun t => Real.exp (-c * (foldHalf t) ^ 2)) := by
      have hfold : Measurable foldHalf := by
        unfold foldHalf
        exact Measurable.ite (measurableSet_Iic) measurable_id
          (Measurable.ite (measurableSet_Iic) (measurable_id.sub measurable_const)
            (measurable_id.sub measurable_const))
      exact Real.measurable_exp.comp (measurable_const.mul (hfold.pow_const 2))
    refine ⟨?_, ?_⟩ <;>
    · refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (foldHalf t)])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (1 / 4)) (hint_all (1 / 4) 1),
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all (1 / 4) (3 / 4)) (hint_all (3 / 4) 1)]
  have hI1 : ∫ t in (0 : ℝ)..(1 / 4), Real.exp (-c * (foldHalf t) ^ 2) =
      ∫ t in (0 : ℝ)..(1 / 4), Real.exp (-c * t ^ 2) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht
    rw [foldHalf, if_pos ht.2]
  have hI2 : ∫ t in (1 / 4 : ℝ)..(3 / 4), Real.exp (-c * (foldHalf t) ^ 2) =
      ∫ u in (-1 / 4 : ℝ)..(1 / 4), Real.exp (-c * u ^ 2) := by
    have hcongr : ∫ t in (1 / 4 : ℝ)..(3 / 4), Real.exp (-c * (foldHalf t) ^ 2) =
        ∫ t in (1 / 4 : ℝ)..(3 / 4), Real.exp (-c * (t - 1 / 2) ^ 2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)] at ht
      rw [foldHalf, if_neg (not_le.mpr ht.1), if_pos ht.2]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => Real.exp (-c * u ^ 2)) (1 / 2)]
    norm_num
  have hI3 : ∫ t in (3 / 4 : ℝ)..1, Real.exp (-c * (foldHalf t) ^ 2) =
      ∫ u in (-1 / 4 : ℝ)..0, Real.exp (-c * u ^ 2) := by
    have hcongr : ∫ t in (3 / 4 : ℝ)..1, Real.exp (-c * (foldHalf t) ^ 2) =
        ∫ t in (3 / 4 : ℝ)..1, Real.exp (-c * (t - 1) ^ 2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht
      rw [Set.uIoc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)] at ht
      have h1 : ¬ (t ≤ 1 / 4) := by linarith [ht.1]
      have h2 : ¬ (t ≤ 3 / 4) := by linarith [ht.1]
      rw [foldHalf, if_neg h1, if_neg h2]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u => Real.exp (-c * u ^ 2)) 1]
    norm_num
  rw [hI1, hI2, hI3]
  have hcomb : (∫ t in (0 : ℝ)..(1 / 4), Real.exp (-c * t ^ 2)) +
      ((∫ u in (-1 / 4 : ℝ)..(1 / 4), Real.exp (-c * u ^ 2)) +
       (∫ u in (-1 / 4 : ℝ)..0, Real.exp (-c * u ^ 2))) =
      2 * ∫ u in (-1 / 4 : ℝ)..(1 / 4), Real.exp (-c * u ^ 2) := by
    have hmerge : (∫ u in (-1 / 4 : ℝ)..0, Real.exp (-c * u ^ 2)) +
        (∫ t in (0 : ℝ)..(1 / 4), Real.exp (-c * t ^ 2)) =
        ∫ u in (-1 / 4 : ℝ)..(1 / 4), Real.exp (-c * u ^ 2) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-c * u ^ 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => Real.exp (-c * u ^ 2)).intervalIntegrable _ _)
    linarith
  rw [hcomb]
  have hgauss : ∫ u in (-1 / 4 : ℝ)..(1 / 4), Real.exp (-c * u ^ 2) ≤ Real.sqrt (Real.pi / c) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)]
    have hle : ∫ u in Set.Ioc (-1 / 4 : ℝ) (1 / 4), Real.exp (-c * u ^ 2) ≤
        ∫ u : ℝ, Real.exp (-c * u ^ 2) :=
      setIntegral_le_integral (integrable_exp_neg_mul_sq hc)
        (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)
    rw [integral_gaussian c] at hle
    exact hle
  linarith

private lemma srwProb_even_zero_le_gauss (d : ℕ) (hd : 0 < d) (m : ℕ) (hm : 1 ≤ m) :
    srwProb d (2 * m) 0 ≤ ((4 / 5 : ℝ) * (d : ℝ) / m) ^ ((d : ℝ) / 2) := by
  have : IsProbabilityMeasure μUnit := isProbabilityMeasure_μUnit
  have : IsProbabilityMeasure (μCube d) := isProbabilityMeasure_μCube d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hfour := srwProb_eq_fourier d hd (2 * m) 0
  simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, mul_zero,
    Real.cos_zero, mul_one] at hfour
  rw [hfour]
  let c : ℝ := 16 * (m : ℝ) / (d : ℝ)
  have hc_pos : 0 < c := by positivity
  have hae_cube : ∀ᵐ θ ∂(μCube d), ∀ j : Fin d, θ j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro j
    have hmp : MeasurePreserving (fun θ : Fin d → ℝ => θ j) (μCube d) μUnit :=
      measurePreserving_eval (fun _ : Fin d => μUnit) j
    exact hmp.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)
  have hpoint : ∀ᵐ θ ∂(μCube d),
      (charFun d θ) ^ (2 * m) ≤ ∏ j : Fin d, Real.exp (-c * (foldHalf (θ j)) ^ 2) := by
    filter_upwards [hae_cube] with θ hθ
    have habs_le : |charFun d θ| ≤ 1 - (8 / (d : ℝ)) * ∑ j : Fin d, (foldHalf (θ j)) ^ 2 := by
      unfold charFun
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / d)]
      calc (1 / (d : ℝ)) * |∑ j : Fin d, Real.cos (2 * Real.pi * θ j)|
          ≤ (1 / (d : ℝ)) * ∑ j : Fin d, |Real.cos (2 * Real.pi * θ j)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (d : ℝ)) * ∑ j : Fin d, (1 - 8 * (foldHalf (θ j)) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j _ => abs_cos_two_pi_le_foldHalf (hθ j)) (by positivity)
        _ = 1 - (8 / (d : ℝ)) * ∑ j : Fin d, (foldHalf (θ j)) ^ 2 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
            field_simp
    have hexp_le : |charFun d θ| ≤ Real.exp (-(8 / (d : ℝ)) * ∑ j : Fin d, (foldHalf (θ j)) ^ 2) := by
      have h1 := Real.add_one_le_exp (-(8 / (d : ℝ)) * ∑ j : Fin d, (foldHalf (θ j)) ^ 2)
      linarith
    have hpow : (charFun d θ) ^ (2 * m) = |charFun d θ| ^ (2 * m) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [hpow]
    calc |charFun d θ| ^ (2 * m)
        ≤ (Real.exp (-(8 / (d : ℝ)) * ∑ j : Fin d, (foldHalf (θ j)) ^ 2)) ^ (2 * m) :=
          pow_le_pow_left₀ (abs_nonneg _) hexp_le (2 * m)
      _ = Real.exp ((2 * m : ℕ) * (-(8 / (d : ℝ)) * ∑ j : Fin d, (foldHalf (θ j)) ^ 2)) := by
          rw [← Real.exp_nat_mul]
      _ = Real.exp (∑ j : Fin d, (-c * (foldHalf (θ j)) ^ 2)) := by
          congr 1
          rw [← Finset.mul_sum]
          push_cast
          simp only [c]
          ring
      _ = ∏ j : Fin d, Real.exp (-c * (foldHalf (θ j)) ^ 2) := Real.exp_sum _ _
  have hint_lhs : Integrable (fun θ : Fin d → ℝ => (charFun d θ) ^ (2 * m)) (μCube d) := by
    refine Integrable.of_bound ?_ 1 ?_
    · apply Continuous.aestronglyMeasurable
      unfold charFun; fun_prop
    · exact Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_pow]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_charFun_le_one d hd θ) (2 * m)
  have hint_rhs : Integrable (fun θ : Fin d → ℝ =>
      ∏ j : Fin d, Real.exp (-c * (foldHalf (θ j)) ^ 2)) (μCube d) := by
    have hmeas : Measurable (fun θ : Fin d → ℝ =>
        ∏ j : Fin d, Real.exp (-c * (foldHalf (θ j)) ^ 2)) := by
      refine Finset.measurable_prod _ fun j _ => ?_
      have hfold : Measurable foldHalf := by
        unfold foldHalf
        exact Measurable.ite (measurableSet_Iic) measurable_id
          (Measurable.ite (measurableSet_Iic) (measurable_id.sub measurable_const)
            (measurable_id.sub measurable_const))
      exact (Real.measurable_exp.comp (measurable_const.mul (hfold.pow_const 2))).comp
        (measurable_pi_apply j)
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun j _ => Real.exp_pos _)]
      exact Finset.prod_le_one (fun j _ => (Real.exp_pos _).le) fun j _ =>
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (foldHalf (θ j))])
  have hint_le : ∫ θ, (charFun d θ) ^ (2 * m) ∂(μCube d) ≤
      ∫ θ, (∏ j : Fin d, Real.exp (-c * (foldHalf (θ j)) ^ 2)) ∂(μCube d) :=
    integral_mono_ae hint_lhs hint_rhs hpoint
  have hfact : ∫ θ, (∏ j : Fin d, Real.exp (-c * (foldHalf (θ j)) ^ 2)) ∂(μCube d) =
      (∫ t, Real.exp (-c * (foldHalf t) ^ 2) ∂μUnit) ^ d := by
    have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin d => μUnit)
      (f := fun (_ : Fin d) (t : ℝ) => Real.exp (-c * (foldHalf t) ^ 2))
    simpa [μCube] using h
  rw [hfact] at hint_le
  have h1d_nn : 0 ≤ ∫ t, Real.exp (-c * (foldHalf t) ^ 2) ∂μUnit :=
    integral_nonneg fun t => (Real.exp_pos _).le
  have h1d_le : ∫ t, Real.exp (-c * (foldHalf t) ^ 2) ∂μUnit ≤
      Real.sqrt ((4 / 5 : ℝ) * (d : ℝ) / m) := by
    calc ∫ t, Real.exp (-c * (foldHalf t) ^ 2) ∂μUnit
        ≤ 2 * Real.sqrt (Real.pi / c) := integral_exp_foldHalf_le c hc_pos
      _ = Real.sqrt (4 * (Real.pi / c)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          norm_num
      _ ≤ Real.sqrt ((4 / 5 : ℝ) * (d : ℝ) / m) := by
          apply Real.sqrt_le_sqrt
          have hpi_lt : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
          simp only [c]
          have hrew : 4 * (Real.pi / (16 * (m : ℝ) / (d : ℝ))) = (Real.pi / 4) * ((d : ℝ) / m) := by
            field_simp; ring
          rw [hrew]
          have hdm : 0 ≤ (d : ℝ) / m := by positivity
          have : Real.pi / 4 ≤ 4 / 5 := by linarith
          calc (Real.pi / 4) * ((d : ℝ) / m)
              ≤ (4 / 5 : ℝ) * ((d : ℝ) / m) := mul_le_mul_of_nonneg_right this hdm
            _ = (4 / 5 : ℝ) * (d : ℝ) / m := by ring
  calc ∫ θ, (charFun d θ) ^ (2 * m) ∂(μCube d)
      ≤ (∫ t, Real.exp (-c * (foldHalf t) ^ 2) ∂μUnit) ^ d := hint_le
    _ ≤ (Real.sqrt ((4 / 5 : ℝ) * (d : ℝ) / m)) ^ d :=
        pow_le_pow_left₀ h1d_nn h1d_le d
    _ = ((4 / 5 : ℝ) * (d : ℝ) / m) ^ ((d : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring

/-! ### Section 4: Tail & Head bounds on `∑_{m ≥ 1} (2m + 1) p_{2m}^{(d)}(0)` -/

private lemma rpow_neg_le_sub_div {q : ℝ} (hq : 0 < q) {x : ℝ} (hx : 1 ≤ x) :
    (x + 1) ^ (-(q + 1)) ≤ (x ^ (-q) - (x + 1) ^ (-q)) / q := by
  let g : ℝ → ℝ := fun t => -t ^ (-q) / q
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (((Real.continuousAt_rpow_const t (-q) (Or.inl ht0)).neg).div_const q).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt g (t ^ (-(q + 1))) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 := Real.hasDerivAt_rpow_const (p := -q) (Or.inl ht0)
    have h2 : HasDerivAt g (-(-q * t ^ (-q - 1)) / q) t := h1.neg.div_const q
    have h3 : -(-q * t ^ (-q - 1)) / q = t ^ (-(q + 1)) := by
      have hq0 : q ≠ 0 := hq.ne'
      have hexp : -q - 1 = -(q + 1) := by ring
      rw [hexp]
      field_simp
    rwa [h3] at h2
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => t ^ (-(q + 1)))
    (by linarith : x < x + 1) hcont hderiv
  have hval : (g (x + 1) - g x) / (x + 1 - x) = (x ^ (-q) - (x + 1) ^ (-q)) / q := by
    simp only [g]
    ring
  rw [hval] at hslope
  rw [← hslope]
  have hξ_pos : 0 < ξ := by linarith [hξ.1]
  have hle : ξ ^ (-(q + 1)) ≥ (x + 1) ^ (-(q + 1)) := by
    rw [Real.rpow_neg hξ_pos.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
      (Real.rpow_le_rpow hξ_pos.le hξ.2.le (by linarith))
  exact hle

private lemma tail_summable_and_bound (d : ℕ) (hd : 5 ≤ d) :
    Summable (fun k : ℕ => (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0) ∧
    ∑' k : ℕ, (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0 ≤
      (6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4)) * (4 / 5 : ℝ) ^ ((d : ℝ) / 2) := by
  have hd_pos : 0 < d := by omega
  have hd_real : (5 : ℝ) ≤ d := by exact_mod_cast hd
  let q : ℝ := (d : ℝ) / 2 - 2
  have hq : 0 < q := by simp only [q]; linarith
  have hterm : ∀ k : ℕ,
      (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0 ≤
        3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
          (((d + k : ℕ) : ℝ) ^ (-q) - ((d + k + 1 : ℕ) : ℝ) ^ (-q)) / q := by
    intro k
    have hm_pos : (0 : ℝ) < (d + 1 + k : ℕ) := by positivity
    have h2m : (2 * (d + 1 + k : ℕ) + 1 : ℝ) ≤ 3 * (d + 1 + k : ℕ) := by
      have h1 : (1 : ℝ) ≤ (d + 1 + k : ℕ) := by exact_mod_cast (by omega : 1 ≤ d + 1 + k)
      linarith
    have hgauss := srwProb_even_zero_le_gauss d hd_pos (d + 1 + k) (by omega)
    have hsplit : ((4 / 5 : ℝ) * (d : ℝ) / (d + 1 + k : ℕ)) ^ ((d : ℝ) / 2) =
        ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) * ((d + 1 + k : ℕ) : ℝ) ^ (-((d : ℝ) / 2)) := by
      rw [Real.div_rpow (by positivity) hm_pos.le, div_eq_mul_inv, Real.rpow_neg hm_pos.le]
    have hmul : ((d + 1 + k : ℕ) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-((d : ℝ) / 2)) =
        ((d + 1 + k : ℕ) : ℝ) ^ (-(q + 1)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ((d + 1 + k : ℕ) : ℝ)]
      rw [← Real.rpow_add hm_pos]
      congr 1
      simp only [q]; ring
    have hmvt := rpow_neg_le_sub_div hq (x := ((d + k : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ d + k))
    have hcast1 : ((d + k : ℕ) : ℝ) + 1 = ((d + 1 + k : ℕ) : ℝ) := by push_cast; ring
    have hcast2 : ((d + k + 1 : ℕ) : ℝ) = ((d + 1 + k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast1] at hmvt
    rw [hcast2]
    calc (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0
        ≤ (3 * (d + 1 + k : ℕ)) * ((4 / 5 : ℝ) * (d : ℝ) / (d + 1 + k : ℕ)) ^ ((d : ℝ) / 2) :=
          mul_le_mul h2m hgauss (srwProb_nonneg d _ _) (by positivity)
      _ = 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
            (((d + 1 + k : ℕ) : ℝ) * ((d + 1 + k : ℕ) : ℝ) ^ (-((d : ℝ) / 2))) := by
          rw [hsplit]; ring
      _ = 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) * ((d + 1 + k : ℕ) : ℝ) ^ (-(q + 1)) := by
          rw [hmul]
      _ ≤ 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
            ((((d + k : ℕ) : ℝ) ^ (-q) - ((d + 1 + k : ℕ) : ℝ) ^ (-q)) / q) :=
          mul_le_mul_of_nonneg_left hmvt (by positivity)
      _ = 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
            (((d + k : ℕ) : ℝ) ^ (-q) - ((d + 1 + k : ℕ) : ℝ) ^ (-q)) / q := by ring
  have hpartial : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0 ≤
        (6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4)) * (4 / 5 : ℝ) ^ ((d : ℝ) / 2) := by
    intro N
    have htele : ∑ k ∈ Finset.range N,
        (((d + k : ℕ) : ℝ) ^ (-q) - ((d + k + 1 : ℕ) : ℝ) ^ (-q)) =
        (d : ℝ) ^ (-q) - ((d + N : ℕ) : ℝ) ^ (-q) := by
      induction N with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    have hle1 : ∑ k ∈ Finset.range N,
          (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0 ≤
        3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
          ((d : ℝ) ^ (-q) - ((d + N : ℕ) : ℝ) ^ (-q)) / q := by
      calc ∑ k ∈ Finset.range N,
            (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0
          ≤ ∑ k ∈ Finset.range N,
              (3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
                (((d + k : ℕ) : ℝ) ^ (-q) - ((d + k + 1 : ℕ) : ℝ) ^ (-q)) / q) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
              (∑ k ∈ Finset.range N,
                (((d + k : ℕ) : ℝ) ^ (-q) - ((d + k + 1 : ℕ) : ℝ) ^ (-q))) / q := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
        _ = 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
              ((d : ℝ) ^ (-q) - ((d + N : ℕ) : ℝ) ^ (-q)) / q := by
            rw [htele]
    have hdrop : (d : ℝ) ^ (-q) - ((d + N : ℕ) : ℝ) ^ (-q) ≤ (d : ℝ) ^ (-q) := by
      have : 0 ≤ ((d + N : ℕ) : ℝ) ^ (-q) := Real.rpow_nonneg (by positivity) _
      linarith
    have hle2 : 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) *
          ((d : ℝ) ^ (-q) - ((d + N : ℕ) : ℝ) ^ (-q)) / q ≤
        3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-q) / q := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdrop (by positivity)) hq.le
    have hsimp : 3 * ((4 / 5 : ℝ) * (d : ℝ)) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-q) / q =
        (6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4)) * (4 / 5 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have hdpow : (d : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-q) = (d : ℝ) ^ 2 := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < d)]
        have : (d : ℝ) / 2 + -q = (2 : ℕ) := by simp only [q]; norm_num
        rw [this, Real.rpow_natCast]
      have hq_eq : q = ((d : ℝ) - 4) / 2 := by simp only [q]; ring
      rw [mul_assoc 3, mul_assoc ((4 / 5 : ℝ) ^ ((d : ℝ) / 2)), hdpow, hq_eq, div_div_eq_mul_div]
      ring
    linarith
  have hnn : ∀ k : ℕ, 0 ≤ (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0 :=
    fun k => mul_nonneg (by positivity) (srwProb_nonneg d _ _)
  have hsumm : Summable (fun k : ℕ =>
      (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0) :=
    summable_of_sum_range_le hnn hpartial
  exact ⟨hsumm, hsumm.tsum_le_of_sum_range_le hpartial⟩

private lemma pow_six_le_two_pow : ∀ m : ℕ, m ^ 6 ≤ 1038 * 2 ^ m
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | 4 => by norm_num
  | 5 => by norm_num
  | 6 => by norm_num
  | 7 => by norm_num
  | 8 => by norm_num
  | 9 => by norm_num
  | m + 10 => by
      have ih := pow_six_le_two_pow (m + 9)
      have hstep : (m + 10) ^ 6 ≤ 2 * (m + 9) ^ 6 := by
        have hm : 9 ≤ m + 9 := by omega
        set n := m + 9
        have h1 : 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 + 15 * n ^ 2 + 6 * n + 1 ≤ n ^ 6 := by
          have hn2 : 9 * n ≤ n ^ 2 := by nlinarith
          have hn3 : 9 * n ^ 2 ≤ n ^ 3 := by nlinarith
          have hn4 : 9 * n ^ 3 ≤ n ^ 4 := by nlinarith
          have hn5 : 9 * n ^ 4 ≤ n ^ 5 := by nlinarith
          have hn6 : 9 * n ^ 5 ≤ n ^ 6 := by nlinarith
          nlinarith
        have hmn : m + 10 = n + 1 := by omega
        have hexp : (n + 1) ^ 6 = n ^ 6 + 6 * n ^ 5 + 15 * n ^ 4 + 20 * n ^ 3 +
            15 * n ^ 2 + 6 * n + 1 := by ring
        rw [hmn, hexp]
        omega
      calc (m + 10) ^ 6
          ≤ 2 * (m + 9) ^ 6 := hstep
        _ ≤ 2 * (1038 * 2 ^ (m + 9)) := Nat.mul_le_mul_left 2 ih
        _ = 1038 * 2 ^ (m + 10) := by rw [pow_succ]; ring

private lemma head_sum_bound (d : ℕ) (hd : 5 ≤ d) :
    ∑ m ∈ Finset.Icc 1 d, (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 ≤ 6306 / (d : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hd_real : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  have hsmall : ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 ≤
        ((2 * m + 1 : ℝ) * (oddProd m : ℝ) / (2 : ℝ) ^ m) / (d : ℝ) := by
    intro m hm1 hm4
    have hle := srwProb_even_zero_le_oddProd d hd_pos m
    have hpow : (d : ℝ) ≤ (d : ℝ) ^ m := le_self_pow₀ hd1 (by omega)
    calc (2 * m + 1 : ℝ) * srwProb d (2 * m) 0
        ≤ (2 * m + 1 : ℝ) * ((oddProd m : ℝ) / (2 * d : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = ((2 * m + 1 : ℝ) * (oddProd m : ℝ) / (2 : ℝ) ^ m) / (d : ℝ) ^ m := by
          rw [mul_pow]; ring
      _ ≤ ((2 * m + 1 : ℝ) * (oddProd m : ℝ) / (2 : ℝ) ^ m) / (d : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  have hmid : ∀ m : ℕ, 5 ≤ m → m ≤ d →
      (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 ≤ 6228 / (d : ℝ) ^ 2 := by
    intro m hm5 hmd
    have hm_real : (5 : ℝ) ≤ m := by exact_mod_cast hm5
    have hmd_real : (m : ℝ) ≤ d := by exact_mod_cast hmd
    have hcomb := srwProb_even_zero_le_comb d hd_pos m (by omega)
    have hbase : 4 * (m : ℝ) / (9 * d) ≤ 4 / 9 := by
      have : 4 * (m : ℝ) / (9 * d) = (4 / 9 : ℝ) * ((m : ℝ) / d) := by ring
      rw [this]
      have hle1 : (m : ℝ) / d ≤ 1 := (div_le_one (by positivity)).mpr hmd_real
      nlinarith
    by_cases hsq : m ^ 2 ≤ d
    · have hsq_real : (m : ℝ) ^ 2 ≤ d := by exact_mod_cast hsq
      have hbase2 : 4 * (m : ℝ) / (9 * d) ≤ (m : ℝ) / d := by
        have : 4 * (m : ℝ) / (9 * d) = (4 / 9 : ℝ) * ((m : ℝ) / d) := by ring
        rw [this]; nlinarith [div_nonneg (by positivity : (0 : ℝ) ≤ m) (by positivity : (0 : ℝ) ≤ d)]
      have hpow_le : (4 * (m : ℝ) / (9 * d)) ^ m ≤ ((m : ℝ) / d) ^ 5 := by
        calc (4 * (m : ℝ) / (9 * d)) ^ m
            ≤ ((m : ℝ) / d) ^ m := pow_le_pow_left₀ (by positivity) hbase2 m
          _ ≤ ((m : ℝ) / d) ^ 5 :=
              pow_le_pow_of_le_one (by positivity) ((div_le_one (by positivity)).mpr hmd_real) hm5
      have hm6 : (m : ℝ) ^ 6 ≤ (d : ℝ) ^ 3 := by
        calc (m : ℝ) ^ 6 = ((m : ℝ) ^ 2) ^ 3 := by ring
          _ ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hsq_real 3
      calc (2 * m + 1 : ℝ) * srwProb d (2 * m) 0
          ≤ (2 * m + 1 : ℝ) * (2 * (4 * (m : ℝ) / (9 * d)) ^ m) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ ≤ (6 * (m : ℝ)) * ((m : ℝ) / d) ^ 5 := by
            have h2m : (2 * (m : ℝ) + 1) * 2 ≤ 6 * m := by linarith
            calc (2 * (m : ℝ) + 1) * (2 * (4 * (m : ℝ) / (9 * d)) ^ m)
                = ((2 * (m : ℝ) + 1) * 2) * (4 * (m : ℝ) / (9 * d)) ^ m := by ring
              _ ≤ (6 * (m : ℝ)) * ((m : ℝ) / d) ^ 5 :=
                  mul_le_mul h2m hpow_le (by positivity) (by positivity)
        _ = 6 * (m : ℝ) ^ 6 / (d : ℝ) ^ 5 := by rw [div_pow]; ring
        _ ≤ 6 * (d : ℝ) ^ 3 / (d : ℝ) ^ 5 := by
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = 6 / (d : ℝ) ^ 2 := by field_simp
        _ ≤ 6228 / (d : ℝ) ^ 2 := by
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · push Not at hsq
      have hsq_real : (d : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hsq.le
      have hd3 : (d : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 := by
        calc (d : ℝ) ^ 3 ≤ ((m : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hsq_real 3
          _ = (m : ℝ) ^ 6 := by ring
      have hexp6 : (4 / 9 : ℝ) ^ m ≤ 1038 / (m : ℝ) ^ 6 := by
        have hnat : (m : ℝ) ^ 6 ≤ 1038 * (2 : ℝ) ^ m := by
          exact_mod_cast pow_six_le_two_pow m
        have h2 : (2 : ℝ) ^ m ≤ (9 / 4 : ℝ) ^ m :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) m
        have hm6_le : (m : ℝ) ^ 6 ≤ 1038 * (9 / 4 : ℝ) ^ m := by linarith
        have h49 : (4 / 9 : ℝ) ^ m = ((9 / 4 : ℝ) ^ m)⁻¹ := by
          rw [← inv_pow]; norm_num
        rw [h49, le_div_iff₀ (by positivity)]
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      calc (2 * m + 1 : ℝ) * srwProb d (2 * m) 0
          ≤ (2 * m + 1 : ℝ) * (2 * (4 * (m : ℝ) / (9 * d)) ^ m) :=
            mul_le_mul_of_nonneg_left hcomb (by positivity)
        _ ≤ (6 * (d : ℝ)) * (4 / 9 : ℝ) ^ m := by
            have h2m : (2 * (m : ℝ) + 1) * 2 ≤ 6 * d := by linarith
            have hp : (4 * (m : ℝ) / (9 * d)) ^ m ≤ (4 / 9 : ℝ) ^ m :=
              pow_le_pow_left₀ (by positivity) hbase m
            calc (2 * (m : ℝ) + 1) * (2 * (4 * (m : ℝ) / (9 * d)) ^ m)
                = ((2 * (m : ℝ) + 1) * 2) * (4 * (m : ℝ) / (9 * d)) ^ m := by ring
              _ ≤ (6 * (d : ℝ)) * (4 / 9 : ℝ) ^ m :=
                  mul_le_mul h2m hp (by positivity) (by positivity)
        _ ≤ (6 * (d : ℝ)) * (1038 / (m : ℝ) ^ 6) :=
            mul_le_mul_of_nonneg_left hexp6 (by positivity)
        _ ≤ (6 * (d : ℝ)) * (1038 / (d : ℝ) ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hd3
        _ = 6228 / (d : ℝ) ^ 2 := by field_simp; ring
  have hsplit : Finset.Icc 1 d = ({1, 2, 3, 4} : Finset ℕ) ∪ Finset.Icc 5 d := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({1, 2, 3, 4} : Finset ℕ) (Finset.Icc 5 d) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    simp only [Finset.mem_Icc] at hm2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart1 : ∑ m ∈ ({1, 2, 3, 4} : Finset ℕ), (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 ≤
      78 / (d : ℝ) := by
    have hsum4 : ∑ m ∈ ({1, 2, 3, 4} : Finset ℕ), (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 =
        3 * srwProb d 2 0 + 5 * srwProb d 4 0 + 7 * srwProb d 6 0 + 9 * srwProb d 8 0 := by
      simp [Finset.sum_insert, Finset.sum_singleton]
      norm_num
      ring
    rw [hsum4]
    have h1 := hsmall 1 (by omega) (by omega)
    have h2 := hsmall 2 (by omega) (by omega)
    have h3 := hsmall 3 (by omega) (by omega)
    have h4 := hsmall 4 (by omega) (by omega)
    norm_num [oddProd] at h1 h2 h3 h4
    have hsum_rhs : (3 / 2 : ℝ) / d + (15 / 4 : ℝ) / d + (105 / 8 : ℝ) / d + (945 / 16 : ℝ) / d ≤
        78 / (d : ℝ) := by
      have : (3 / 2 : ℝ) / d + (15 / 4 : ℝ) / d + (105 / 8 : ℝ) / d + (945 / 16 : ℝ) / d =
          (1239 / 16 : ℝ) / d := by ring
      rw [this]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  have hpart2 : ∑ m ∈ Finset.Icc 5 d, (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 ≤
      6228 / (d : ℝ) := by
    calc ∑ m ∈ Finset.Icc 5 d, (2 * m + 1 : ℝ) * srwProb d (2 * m) 0
        ≤ ∑ _m ∈ Finset.Icc 5 d, (6228 / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun m hm => hmid m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
      _ = ((Finset.Icc 5 d).card : ℝ) * (6228 / (d : ℝ) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (6228 / (d : ℝ) ^ 2) := by
          have hcard : (Finset.Icc 5 d).card ≤ d := by
            rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 6228 / (d : ℝ) := by field_simp
  have hadd : 78 / (d : ℝ) + 6228 / (d : ℝ) = 6306 / (d : ℝ) := by ring
  linarith

private noncomputable def upperBound (d : ℕ) : ℝ :=
  6306 / (d : ℝ) + (6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4)) * (4 / 5 : ℝ) ^ ((d : ℝ) / 2)

private lemma weighted_even_summable_and_bound (d : ℕ) (hd : 5 ≤ d) :
    Summable (fun m : ℕ => (2 * m + 1 : ℝ) * srwProb d (2 * m) 0) ∧
    ∑' m : ℕ, (2 * (m + 1 : ℕ) + 1 : ℝ) * srwProb d (2 * (m + 1)) 0 ≤ upperBound d := by
  obtain ⟨htail_sum, htail_le⟩ := tail_summable_and_bound d hd
  have hshift : Summable (fun m : ℕ => (2 * m + 1 : ℝ) * srwProb d (2 * m) 0) := by
    rw [← summable_nat_add_iff (d + 1)]
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using htail_sum
  have hshift1 : Summable (fun m : ℕ => (2 * (m + 1 : ℕ) + 1 : ℝ) * srwProb d (2 * (m + 1)) 0) := by
    rw [← summable_nat_add_iff 1] at hshift
    simpa [Nat.add_comm] using hshift
  refine ⟨hshift, ?_⟩
  have hdecomp := hshift1.sum_add_tsum_nat_add d
  have hhead_eq : ∑ i ∈ Finset.range d,
        (2 * (i + 1 : ℕ) + 1 : ℝ) * srwProb d (2 * (i + 1)) 0 =
      ∑ m ∈ Finset.Icc 1 d, (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i _; rfl
  have htail_eq : ∑' k : ℕ,
        (2 * ((k + d) + 1 : ℕ) + 1 : ℝ) * srwProb d (2 * ((k + d) + 1)) 0 =
      ∑' k : ℕ, (2 * (d + 1 + k : ℕ) + 1 : ℝ) * srwProb d (2 * (d + 1 + k)) 0 := by
    congr 1; ext k
    have : k + d + 1 = d + 1 + k := by omega
    rw [this]
  rw [← hdecomp, hhead_eq, htail_eq]
  unfold upperBound
  exact add_le_add (head_sum_bound d hd) htail_le

private lemma tendsto_upperBound_zero :
    Filter.Tendsto upperBound Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun d : ℕ => 6306 / (d : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 : Filter.Tendsto (fun d : ℕ =>
      (6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4)) * (4 / 5 : ℝ) ^ ((d : ℝ) / 2)) Filter.atTop (nhds 0) := by
    have hdom : Filter.Tendsto (fun d : ℕ => 12 * ((d : ℝ) * (9 / 10 : ℝ) ^ d))
        Filter.atTop (nhds 0) := by
      have hcore : Filter.Tendsto (fun d : ℕ => (d : ℝ) ^ 1 * (9 / 10 : ℝ) ^ d)
          Filter.atTop (nhds 0) :=
        tendsto_pow_const_mul_const_pow_of_lt_one 1 (by norm_num) (by norm_num)
      simpa using hcore.const_mul 12
    refine squeeze_zero' ?_ ?_ hdom
    · filter_upwards [Filter.eventually_ge_atTop 8] with d hd
      have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
      exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 8] with d hd
      have hd8 : (8 : ℝ) ≤ d := by exact_mod_cast hd
      have hfrac : 6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4) ≤ 12 * (d : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have hpow : (4 / 5 : ℝ) ^ ((d : ℝ) / 2) ≤ (9 / 10 : ℝ) ^ d := by
        have hbase : (4 / 5 : ℝ) ^ ((1 : ℝ) / 2) ≤ 9 / 10 := by
          rw [← Real.sqrt_eq_rpow]
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
        calc (4 / 5 : ℝ) ^ ((d : ℝ) / 2)
            = ((4 / 5 : ℝ) ^ ((1 : ℝ) / 2)) ^ d := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              congr 1; ring
          _ ≤ (9 / 10 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase d
      calc (6 * (d : ℝ) ^ 2 / ((d : ℝ) - 4)) * (4 / 5 : ℝ) ^ ((d : ℝ) / 2)
          ≤ (12 * (d : ℝ)) * (9 / 10 : ℝ) ^ d :=
            mul_le_mul hfrac hpow (by positivity) (by positivity)
        _ = 12 * ((d : ℝ) * (9 / 10 : ℝ) ^ d) := by ring
  unfold upperBound
  simpa using h1.add h2

/-! ### Section 5: Summability of `p_n(x)`, `G_d(x)^2`, and `S_d → 0` -/

private lemma summable_even_and_odd {f : ℕ → ℝ}
    (he : Summable (fun m => f (2 * m))) (ho : Summable (fun m => f (2 * m + 1))) :
    Summable f := by
  have he' : Summable (fun n => if n % 2 = 0 then f n else 0) := by
    have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp only at h; omega
    rw [← Function.Injective.summable_iff hinj (fun n hn => by
      simp only [Set.mem_range, not_exists] at hn
      have hne : n % 2 ≠ 0 := fun h => hn (n / 2) (by omega)
      simp [hne])]
    simpa [Function.comp_def] using he
  have ho' : Summable (fun n => if n % 2 = 0 then 0 else f n) := by
    have hinj : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by dsimp only at h; omega
    rw [← Function.Injective.summable_iff hinj (fun n hn => by
      simp only [Set.mem_range, not_exists] at hn
      have h0 : n % 2 = 0 := by
        by_contra h
        exact hn (n / 2) (by omega)
      simp [h0])]
    simpa [Function.comp_def] using ho
  have hadd := he'.add ho'
  have hfun : (fun n => (if n % 2 = 0 then f n else 0) + (if n % 2 = 0 then 0 else f n)) = f := by
    ext n; split_ifs <;> ring
  rwa [hfun] at hadd

private lemma summable_srwProb_of_ge_five (d : ℕ) (hd : 5 ≤ d) (x : Fin d → ℤ) :
    Summable (fun n : ℕ => srwProb d n x) := by
  have hwe := (weighted_even_summable_and_bound d hd).1
  have he0 : Summable (fun m : ℕ => srwProb d (2 * m) 0) :=
    hwe.of_nonneg_of_le (fun m => srwProb_nonneg d _ _) fun m => by
      have h1 : (1 : ℝ) ≤ 2 * m + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      nlinarith [srwProb_nonneg d (2 * m) 0]
  have he : Summable (fun m : ℕ => srwProb d (2 * m) x) :=
    he0.of_nonneg_of_le (fun m => srwProb_nonneg d _ _) (fun m => srwProb_even_le d m x)
  have ho : Summable (fun m : ℕ => srwProb d (2 * m + 1) x) :=
    he0.of_nonneg_of_le (fun m => srwProb_nonneg d _ _) (fun m => srwProb_odd_le d (by omega) m x)
  exact summable_even_and_odd he ho

private lemma weighted_nat_summable_and_eq (d : ℕ) (hd : 5 ≤ d) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * srwProb d n 0) ∧
    ∑' n : ℕ, ((n : ℝ) + 1) * srwProb d n 0 =
      1 + ∑' m : ℕ, (2 * (m + 1 : ℕ) + 1 : ℝ) * srwProb d (2 * (m + 1)) 0 := by
  have hwe := (weighted_even_summable_and_bound d hd).1
  have ho : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) + 1 : ℝ) * srwProb d (2 * m + 1) 0) := by
    simp [srwProb_odd_zero]
  have hnat : Summable (fun n : ℕ => ((n : ℝ) + 1) * srwProb d n 0) := by
    refine summable_even_and_odd ?_ ?_
    · simpa [Nat.cast_mul, Nat.cast_ofNat] using hwe
    · simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using ho
  refine ⟨hnat, ?_⟩
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp only at h; omega
  have htsum_eq : ∑' m : ℕ, (((2 * m : ℕ) : ℝ) + 1) * srwProb d (2 * m) 0 =
      ∑' n : ℕ, ((n : ℝ) + 1) * srwProb d n 0 := by
    exact Function.Injective.tsum_eq (f := fun n : ℕ => ((n : ℝ) + 1) * srwProb d n 0) hinj (by
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      refine ⟨n / 2, ?_⟩
      dsimp only
      by_contra hne
      have hodd : n = 2 * (n / 2) + 1 := by omega
      apply hn
      rw [hodd, srwProb_odd_zero, mul_zero])
  rw [← htsum_eq]
  have hcast : ∑' m : ℕ, (((2 * m : ℕ) : ℝ) + 1) * srwProb d (2 * m) 0 =
      ∑' m : ℕ, (2 * m + 1 : ℝ) * srwProb d (2 * m) 0 := by
    congr 1; ext m; push_cast; ring
  rw [hcast, hwe.tsum_eq_zero_add]
  have hterm0 : (2 * (0 : ℕ) + 1 : ℝ) * srwProb d (2 * 0) 0 = 1 := by
    simp [srwProb]
  rw [hterm0]

private lemma greenFun_sq_summable_and_bound (d : ℕ) (hd : 5 ≤ d) :
    Summable (fun x : Fin d → ℤ => (greenFun d x) ^ 2) ∧
    ∑' x : {x : Fin d → ℤ // x ≠ 0}, (greenFun d x.1) ^ 2 ≤ upperBound d := by
  obtain ⟨hnat_sum, hnat_eq⟩ := weighted_nat_summable_and_eq d hd
  have hB_le : ∑' n : ℕ, ((n : ℝ) + 1) * srwProb d n 0 ≤ 1 + upperBound d := by
    rw [hnat_eq]
    linarith [(weighted_even_summable_and_bound d hd).2]
  let B : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * srwProb d n 0
  have hfin_le : ∀ F : Finset (Fin d → ℤ), ∑ x ∈ F, (greenFun d x) ^ 2 ≤ B := by
    intro F
    have htend : Filter.Tendsto
        (fun N : ℕ => ∑ x ∈ F, (∑ i ∈ Finset.range N, srwProb d i x) ^ 2)
        Filter.atTop (nhds (∑ x ∈ F, (greenFun d x) ^ 2)) := by
      apply tendsto_finsetSum
      intro x _
      exact ((summable_srwProb_of_ge_five d hd x).hasSum.tendsto_sum_nat).pow 2
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    have hstep1 : ∑ x ∈ F, (∑ i ∈ Finset.range N, srwProb d i x) ^ 2 =
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ∑ x ∈ F, srwProb d i x * srwProb d j x := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    rw [hstep1]
    have hstep2 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          ∑ x ∈ F, srwProb d i x * srwProb d j x ≤
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, srwProb d (i + j) 0 := by
      apply Finset.sum_le_sum; intro i _
      apply Finset.sum_le_sum; intro j _
      have hs : Summable (fun x : Fin d → ℤ => srwProb d i x * srwProb d j x) :=
        summable_of_support_subset_srwProb (d := d) (n := i) (fun x hx => by simp [hx])
      calc ∑ x ∈ F, srwProb d i x * srwProb d j x
          ≤ ∑' x : Fin d → ℤ, srwProb d i x * srwProb d j x :=
            hs.sum_le_tsum F (fun x _ => mul_nonneg (srwProb_nonneg d i x) (srwProb_nonneg d j x))
        _ = srwProb d (i + j) 0 := srwProb_sq_tsum d i j
    have hstep3 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, srwProb d (i + j) 0 ≤
        ∑ n ∈ Finset.range (2 * N), ((n : ℝ) + 1) * srwProb d n 0 := by
      have hpair : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, srwProb d (i + j) 0 =
          ∑ p ∈ Finset.range N ×ˢ Finset.range N, srwProb d (p.1 + p.2) 0 :=
        (Finset.sum_product (f := fun p : ℕ × ℕ => srwProb d (p.1 + p.2) 0)
          (Finset.range N) (Finset.range N)).symm
      rw [hpair]
      let anti : ℕ → Finset (ℕ × ℕ) := fun n =>
        (Finset.range (n + 1)).image (fun i => (i, n - i))
      let U : Finset (ℕ × ℕ) := (Finset.range (2 * N)).biUnion anti
      have hsub : Finset.range N ×ˢ Finset.range N ⊆ U := by
        intro ⟨i, j⟩ hp
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [U, anti, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
        exact ⟨i + j, by omega, i, by omega, Prod.ext rfl (Nat.add_sub_cancel_left i j)⟩
      have hU_le : ∑ p ∈ Finset.range N ×ˢ Finset.range N, srwProb d (p.1 + p.2) 0 ≤
          ∑ p ∈ U, srwProb d (p.1 + p.2) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => srwProb_nonneg d _ _)
      have hU_eq : ∑ p ∈ U, srwProb d (p.1 + p.2) 0 ≤
          ∑ n ∈ Finset.range (2 * N), ((n : ℝ) + 1) * srwProb d n 0 := by
        rw [Finset.sum_biUnion]
        · apply Finset.sum_le_sum
          intro n _
          have hconst : ∑ p ∈ anti n, srwProb d (p.1 + p.2) 0 =
              ∑ _p ∈ anti n, srwProb d n 0 := by
            apply Finset.sum_congr rfl
            intro p hp
            simp only [anti, Finset.mem_image, Finset.mem_range] at hp
            obtain ⟨i, hi, rfl⟩ := hp
            have hle : i ≤ n := Nat.lt_succ_iff.mp hi
            rw [Nat.add_sub_of_le hle]
          rw [hconst, Finset.sum_const, nsmul_eq_mul]
          have hcard : (anti n).card ≤ n + 1 := by
            simpa [anti] using Finset.card_image_le (s := Finset.range (n + 1)) (f := fun i => (i, n - i))
          have hcard_r : ((anti n).card : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcard_r (srwProb_nonneg d n 0)
        · intro a _ b _ hab
          show Disjoint (anti a) (anti b)
          rw [Finset.disjoint_left]
          intro p hpa hpb
          simp only [anti, Finset.mem_image, Finset.mem_range] at hpa hpb
          obtain ⟨i, hi, rfl⟩ := hpa
          obtain ⟨j, hj, hjeq⟩ := hpb
          have h1 : i = j := (Prod.ext_iff.mp hjeq).1.symm
          have h2 : a - i = b - j := (Prod.ext_iff.mp hjeq).2.symm
          omega
      linarith
    have hstep4 : ∑ n ∈ Finset.range (2 * N), ((n : ℝ) + 1) * srwProb d n 0 ≤ B :=
      hnat_sum.sum_le_tsum (Finset.range (2 * N))
        (fun n _ => mul_nonneg (by positivity) (srwProb_nonneg d n 0))
    linarith
  have hsq_sum : Summable (fun x : Fin d → ℤ => (greenFun d x) ^ 2) :=
    summable_of_sum_le (fun x => sq_nonneg _) hfin_le
  refine ⟨hsq_sum, ?_⟩
  have htot_le : ∑' x : Fin d → ℤ, (greenFun d x) ^ 2 ≤ B :=
    hsq_sum.tsum_le_of_sum_le hfin_le
  have hsplit : ∑' x : Fin d → ℤ, (greenFun d x) ^ 2 =
      (greenFun d 0) ^ 2 + ∑' x : {x : Fin d → ℤ // x ≠ 0}, (greenFun d x.1) ^ 2 := by
    have h1 := hsq_sum.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
    rw [h1]
    congr 1
    have hsub_eq : ∑' x : {x : Fin d → ℤ // x ≠ 0}, (if x.1 = 0 then 0 else (greenFun d x.1) ^ 2) =
        ∑' n : Fin d → ℤ, if n = 0 then 0 else (greenFun d n) ^ 2 := by
      exact Function.Injective.tsum_eq
        (f := fun n : Fin d → ℤ => if n = 0 then 0 else (greenFun d n) ^ 2)
        Subtype.val_injective (by
          intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          have hne : n ≠ 0 := fun h0 => hn (by simp [h0])
          exact ⟨⟨n, hne⟩, rfl⟩)
    rw [← hsub_eq]
    congr 1; ext ⟨x, hx⟩; simp [hx]
  have hg0 : 1 ≤ greenFun d 0 := by
    have hle := (summable_srwProb_of_ge_five d hd 0).le_tsum 0
      (fun n _ => srwProb_nonneg d n 0)
    simpa [greenFun, srwProb] using hle
  have hg0_sq : 1 ≤ (greenFun d 0) ^ 2 := by nlinarith
  linarith

private lemma sqrt_one_add_sub_one_le {z : ℝ} (hz : 0 ≤ z) :
    Real.sqrt (1 + z) - 1 ≤ z / 2 := by
  have h : Real.sqrt (1 + z) ≤ 1 + z / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

private lemma greenSum_summable_and_le (d : ℕ) (hd : 5 ≤ d) :
    Summable (fun x : {x : Fin d → ℤ // x ≠ 0} =>
      Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) - 1) ∧
    0 ≤ greenSum d ∧
    greenSum d ≤ (1 / 2 : ℝ) * upperBound d := by
  obtain ⟨hsq_sum, hsq_le⟩ := greenFun_sq_summable_and_bound d hd
  have hsub_sum : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} => (greenFun d x.1) ^ 2) :=
    hsq_sum.subtype _
  have hg0 : 1 ≤ greenFun d 0 := by
    have hle := (summable_srwProb_of_ge_five d hd 0).le_tsum 0
      (fun n _ => srwProb_nonneg d n 0)
    simpa [greenFun, srwProb] using hle
  have hnn : ∀ x : {x : Fin d → ℤ // x ≠ 0},
      0 ≤ Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) - 1 := by
    intro x
    have hz : 0 ≤ (greenFun d x.1) ^ 2 / greenFun d 0 := div_nonneg (sq_nonneg _) (by linarith)
    have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hle_pt : ∀ x : {x : Fin d → ℤ // x ≠ 0},
      Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) - 1 ≤
        (1 / 2 : ℝ) * (greenFun d x.1) ^ 2 := by
    intro x
    have hz : 0 ≤ (greenFun d x.1) ^ 2 / greenFun d 0 := div_nonneg (sq_nonneg _) (by linarith)
    have h1 := sqrt_one_add_sub_one_le hz
    have hdiv : (greenFun d x.1) ^ 2 / greenFun d 0 ≤ (greenFun d x.1) ^ 2 :=
      div_le_self (sq_nonneg _) hg0
    linarith
  have hsum_half : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} =>
      (1 / 2 : ℝ) * (greenFun d x.1) ^ 2) := hsub_sum.mul_left _
  have hsum : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} =>
      Real.sqrt (1 + (greenFun d x.1) ^ 2 / greenFun d 0) - 1) :=
    hsum_half.of_nonneg_of_le hnn hle_pt
  refine ⟨hsum, tsum_nonneg hnn, ?_⟩
  calc greenSum d
      ≤ ∑' x : {x : Fin d → ℤ // x ≠ 0}, (1 / 2 : ℝ) * (greenFun d x.1) ^ 2 :=
        hsum.tsum_le_tsum hle_pt hsum_half
    _ = (1 / 2 : ℝ) * ∑' x : {x : Fin d → ℤ // x ≠ 0}, (greenFun d x.1) ^ 2 := tsum_mul_left
    _ ≤ (1 / 2 : ℝ) * upperBound d := mul_le_mul_of_nonneg_left hsq_le (by norm_num)

end OMA.P_mo_65679

theorem OMA.solution : type_of% @OMA.S_mo_65679.main := by
  refine ⟨fun d hd => ⟨OMA.P_mo_65679.summable_srwProb_of_ge_five d hd,
      (OMA.P_mo_65679.greenSum_summable_and_le d hd).1⟩, ?_⟩
  have hdom : Filter.Tendsto (fun d : ℕ => (1 / 2 : ℝ) * OMA.P_mo_65679.upperBound d)
      Filter.atTop (nhds 0) := by
    simpa using OMA.P_mo_65679.tendsto_upperBound_zero.const_mul (1 / 2 : ℝ)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [Filter.eventually_ge_atTop 5] with d hd
    exact (OMA.P_mo_65679.greenSum_summable_and_le d hd).2.1
  · filter_upwards [Filter.eventually_ge_atTop 5] with d hd
    exact (OMA.P_mo_65679.greenSum_summable_and_le d hd).2.2
