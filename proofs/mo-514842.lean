import OMAStatements.S_mo_514842

namespace OMA.S_mo_514842

open Finset
open scoped BigOperators

private theorem inv_le_inv {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : y⁻¹ ≤ x⁻¹ :=
  inv_anti₀ hx h

private theorem inv_gap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x⁻¹ - y⁻¹ = (y - x) / (x * y) := by
  field_simp

private theorem bump_contracts {x y b : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hb : 0 ≤ b) :
    (x+b)⁻¹ - (y+b)⁻¹ ≤ x⁻¹ - y⁻¹ := by
  have hy := lt_of_lt_of_le hx hxy
  have hxb := add_pos_of_pos_of_nonneg hx hb
  have hyb := add_pos_of_pos_of_nonneg hy hb
  rw [inv_gap _ _ hxb hyb, inv_gap _ _ hx hy]
  rw [show y+b-(x+b)=y-x by ring]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) (mul_pos hx hy)
    (mul_le_mul (by linarith) (by linarith) hy.le hxb.le)

private theorem potential_antitone {ι : Type} [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hxy : ∀ i, x i ≤ y i) :
    potential y ≤ potential x :=
  sum_le_sum fun i _ => inv_le_inv (hx i) (hxy i)

private theorem level_exists {ι : Type} [Fintype ι] (x : ι → ℝ) (r : ℝ)
    (hx : ∀ i, 0 < x i) (hr : 0 < r) (hrx : r ≤ ∑ i, x i) :
    ∃ level > 0, (∑ i, min (x i) level) = r := by
  let f : ℝ → ℝ := fun t => ∑ i, min (x i) t
  let u : ℝ := ∑ i, x i
  have hu : 0 ≤ u := hr.le.trans hrx
  have hzero : f 0 = 0 := by
    simp [f, min_eq_right (le_of_lt (hx _))]
  have htop : f u = u := by
    have hi (i : ι) : x i ≤ u :=
      single_le_sum (fun j _ => (hx j).le) (mem_univ i)
    simp [f, min_eq_left (hi _), u]
  have hf : Continuous f :=
    continuous_finsetSum _ fun _ _ => continuous_const.min continuous_id
  have hmem : r ∈ Set.Icc (f 0) (f u) := by rw [hzero, htop]; exact ⟨hr.le, hrx⟩
  obtain ⟨t, ⟨ht, _⟩, htr⟩ := intermediate_value_Icc hu hf.continuousOn hmem
  have htpos : 0 < t := by
    by_contra! h
    have : t = 0 := le_antisymm h ht
    rw [this, hzero] at htr
    linarith
  exact ⟨t, htpos, htr⟩

private theorem waterLevel_spec {ι : Type} [Fintype ι] (x : ι → ℝ) (r : ℝ)
    (hx : ∀ i, 0 < x i) (hr : 0 < r) (hrx : r ≤ ∑ i, x i) :
    0 < waterLevel x r ∧ (∑ i, min (x i) (waterLevel x r)) = r := by
  classical
  have h := level_exists x r hx hr hrx
  unfold waterLevel
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem online_eq {ι : Type} [Fintype ι] (s : Schedule ι) (k : ℕ) (i : ι) :
    onlinePlan s k i = min (phaseStart s (onlinePlan s) k i)
      (waterLevel (phaseStart s (onlinePlan s) k) (s.remaining k)) := by
  cases k <;> rfl

private theorem online_feasible {ι : Type} [Fintype ι] [Nonempty ι]
    (s : Schedule ι) (o : ℕ → ι → ℝ) (n : ℕ)
    (ha : ∀ i, 0 < s.initial i) (hb : ∀ k i, 0 ≤ s.boost k i)
    (ho : Feasible s o n) :
    Feasible s (onlinePlan s) n ∧
      ∀ k < n, NearWaterFill (phaseStart s (onlinePlan s) k) (onlinePlan s k) 1 := by
  have h (k : ℕ) (hk : k < n) :
      (∀ i, 0 < onlinePlan s k i ∧ onlinePlan s k i ≤ phaseStart s (onlinePlan s) k i) ∧
      (∑ i, onlinePlan s k i) = s.remaining k ∧
      NearWaterFill (phaseStart s (onlinePlan s) k) (onlinePlan s k) 1 := by
    induction k with
    | zero =>
      have hr := (ho 0 hk).2
      have hrpos : 0 < s.remaining 0 := by
        rw [← hr]
        exact sum_pos (fun i _ => ((ho 0 hk).1 i).1) univ_nonempty
      have hrcap : s.remaining 0 ≤ ∑ i, s.initial i := by
        rw [← hr]
        exact sum_le_sum fun i _ => ((ho 0 hk).1 i).2
      have hw := waterLevel_spec s.initial (s.remaining 0) ha hrpos hrcap
      refine ⟨fun i => ⟨lt_min (ha i) hw.1, min_le_left _ _⟩, hw.2, ?_⟩
      refine ⟨waterLevel s.initial (s.remaining 0), hw.1, fun i => min_le_right _ _, ?_⟩
      intro i hi
      rw [online_eq] at hi ⊢
      simp only [phaseStart] at hi ⊢
      rw [one_mul, min_eq_right (by
        by_contra! hlt
        rw [min_eq_left hlt.le] at hi
        exact (lt_irrefl _ hi))]
    | succ k ih =>
      have hprev := ih (Nat.lt_of_succ_lt hk)
      let cap := phaseStart s (onlinePlan s) (k+1)
      have hcap (i : ι) : 0 < cap i := add_pos_of_pos_of_nonneg (hprev.1 i).1 (hb k i)
      have hsum : (∑ i, cap i) = ∑ i, phaseStart s o (k+1) i := by
        simp only [cap, phaseStart, Pi.add_apply, sum_add_distrib, hprev.2.1,
          (ho k (Nat.lt_of_succ_lt hk)).2]
      have hr := (ho (k+1) hk).2
      have hrpos : 0 < s.remaining (k+1) := by
        rw [← hr]
        exact sum_pos (fun i _ => ((ho _ hk).1 i).1) univ_nonempty
      have hrcap : s.remaining (k+1) ≤ ∑ i, cap i := by
        rw [← hr, hsum]
        exact sum_le_sum fun i _ => ((ho _ hk).1 i).2
      have hw := waterLevel_spec cap (s.remaining (k+1)) hcap hrpos hrcap
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [online_eq]
        exact ⟨lt_min (hcap i) hw.1, min_le_left _ _⟩
      · simp only [online_eq]
        exact hw.2
      · refine ⟨waterLevel cap (s.remaining (k+1)), hw.1, fun i => ?_, ?_⟩
        · rw [online_eq]
          exact min_le_right _ _
        · intro i hi
          rw [online_eq] at hi ⊢
          rw [one_mul, min_eq_right (by
            by_contra! hlt
            rw [min_eq_left hlt.le] at hi
            exact (lt_irrefl _ hi))]
  exact ⟨fun k hk => ⟨(h k hk).1, (h k hk).2.1⟩, fun k hk => (h k hk).2.2⟩

private theorem adjust_clip {ι : Type} [Fintype ι] (x z : ι → ℝ)
    (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < z i) (hs : (∑ i, z i) ≤ ∑ i, x i) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i ∧ v i ≤ x i ∧ min (x i) (z i) ≤ v i) ∧
      (∑ i, v i) = ∑ i, z i := by
  let m : ι → ℝ := fun i => min (x i) (z i)
  have hm (i : ι) : 0 < m i := lt_min (hx i) (hz i)
  have hmx (i : ι) : m i ≤ x i := min_le_left _ _
  have hmz : (∑ i, m i) ≤ ∑ i, z i := sum_le_sum fun _ _ => min_le_right _ _
  let d : ℝ := (∑ i, x i) - ∑ i, m i
  let w : ℝ := (∑ i, z i) - ∑ i, m i
  have hw : 0 ≤ w := sub_nonneg.mpr hmz
  have hwd : w ≤ d := sub_le_sub_right hs _
  by_cases hd : 0 < d
  · let t : ℝ := w/d
    have ht : 0 ≤ t := div_nonneg hw hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).2 hwd
    let v : ι → ℝ := fun i => m i + t * (x i - m i)
    have hmv (i : ι) : m i ≤ v i :=
      le_add_of_nonneg_right (mul_nonneg ht (sub_nonneg.mpr (hmx i)))
    refine ⟨v, fun i => ⟨(hm i).trans_le (hmv i), ?_, hmv i⟩, ?_⟩
    · have hle := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr (hmx i))
      dsimp [v]
      linarith
    · have htd : t * d = w := by dsimp [t]; field_simp
      simp only [v, sum_add_distrib, ← mul_sum, sum_sub_distrib]
      change (∑ i, m i) + t*d = _
      rw [htd]
      simp [w]
  · have h0 : w = 0 := le_antisymm (hwd.trans (le_of_not_gt hd)) hw
    exact ⟨m, fun i => ⟨hm i, hmx i, le_rfl⟩, (sub_eq_zero.mp h0).symm⟩

private theorem near_cost {ι : Type} [Fintype ι] (x g v : ι → ℝ) (rho : ℝ)
    (hr : 0 < rho) (hr1 : rho ≤ 1) (hg : ∀ i, 0 < g i ∧ g i ≤ x i)
    (hv : ∀ i, 0 < v i ∧ v i ≤ x i) (hm : NearWaterFill x g rho)
    (hs : (∑ i, g i) = ∑ i, v i) :
    rho ^ 2 * (potential g - potential x) ≤ potential v - potential x := by
  obtain ⟨M, hM, hgM, hfloor⟩ := hm
  have hr2 : 0 ≤ 1-rho^2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hM2 : 0 < M^2 := sq_pos_of_pos hM
  have hi (i : ι) :
      rho^2 * ((g i)⁻¹ - (x i)⁻¹) - ((v i)⁻¹ - (x i)⁻¹) ≤ (v i - g i)/M^2 := by
    have hgi := (hg i).1
    have hvi := (hv i).1
    have hd := mul_pos hgi hvi
    rcases lt_or_ge (g i) (v i) with h | h
    · have hlow := hfloor i (h.trans_le (hv i).2)
      have hprod : rho^2 * M^2 ≤ g i * v i := by
        calc
          rho^2 * M^2 = (rho*M)*(rho*M) := by ring
          _ ≤ g i * v i := mul_le_mul hlow (hlow.trans h.le) (mul_nonneg hr.le hM.le) hgi.le
      have hgap : rho^2 * ((g i)⁻¹ - (v i)⁻¹) ≤ (v i - g i)/M^2 := by
        rw [inv_gap _ _ hgi hvi]
        rw [← mul_div_assoc]
        apply (div_le_div_iff₀ hd hM2).2
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr h.le)
      have hx := sub_nonneg.mpr (inv_le_inv hvi (hv i).2)
      nlinarith [mul_nonneg hr2 hx]
    · have hprod : g i * v i ≤ M^2 := by
        rw [pow_two]
        exact mul_le_mul (hgM i) (h.trans (hgM i)) hvi.le hM.le
      have hgap : (g i)⁻¹ - (v i)⁻¹ ≤ (v i - g i)/M^2 := by
        rw [inv_gap _ _ hgi hvi]
        apply (div_le_div_iff₀ hd hM2).2
        exact mul_le_mul_of_nonpos_left hprod (sub_nonpos.mpr h)
      have hx := sub_nonneg.mpr (inv_le_inv hgi (hg i).2)
      nlinarith [mul_nonneg hr2 hx]
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hi i)
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, ← mul_sum, ← hs, sub_self,
    zero_mul] at h
  exact sub_nonpos.mp h

private theorem phase_cost {ι : Type} [Fintype ι]
    (a x g z : ι → ℝ) (rho : ℝ) (hr : 0 < rho) (hr1 : rho ≤ 1)
    (hg : ∀ i, 0 < g i ∧ g i ≤ x i) (hz : ∀ i, 0 < z i ∧ z i ≤ a i)
    (hxa : ∀ i, x i ≤ a i) (hs : (∑ i, g i) = ∑ i, z i)
    (hm : NearWaterFill x g rho) :
    rho^2 * (potential g - potential x) ≤ potential z - potential a := by
  have hx (i : ι) := (hg i).1.trans_le (hg i).2
  have ha (i : ι) := (hz i).1.trans_le (hz i).2
  have hzx : (∑ i, z i) ≤ ∑ i, x i := by
    rw [← hs]
    exact sum_le_sum fun i _ => (hg i).2
  obtain ⟨v, hv, hvsum⟩ := adjust_clip x z hx (fun i => (hz i).1) hzx
  apply (near_cost x g v rho hr hr1 hg (fun i => ⟨(hv i).1, (hv i).2.1⟩)
    hm (hs.trans hvsum.symm)).trans
  have hcoord (i : ι) : (v i)⁻¹ - (x i)⁻¹ ≤ (z i)⁻¹ - (a i)⁻¹ := by
    by_cases h : x i ≤ z i
    · have hvx : v i = x i := by
        apply le_antisymm (hv i).2.1
        simpa [min_eq_left h] using (hv i).2.2
      rw [hvx, sub_self]
      exact sub_nonneg.mpr (inv_le_inv (hz i).1 (hz i).2)
    · have hzv : z i ≤ v i := by
        simpa [min_eq_right (le_of_not_ge h)] using (hv i).2.2
      exact sub_le_sub (inv_le_inv (hz i).1 hzv) (inv_le_inv (hx i) (hxa i))
  simpa [potential, sum_sub_distrib] using
    sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hcoord i)

private theorem spend_succ {ι : Type} [Fintype ι] (s : Schedule ι)
    (x : ℕ → ι → ℝ) (k : ℕ) :
    spend s x (k+1) = spend s x k +
      (potential (x k) - potential (phaseStart s x k)) := by
  unfold spend
  exact sum_range_succ _ _

private theorem cap_le_free {ι : Type} [Fintype ι] (s : Schedule ι)
    (p : ℕ → ι → ℝ) (n : ℕ) (hp : Feasible s p n) :
    ∀ k < n, ∀ i, phaseStart s p k i ≤ freeHeight s k i := by
  intro k hk i
  induction k with
  | zero => rfl
  | succ k ih =>
    exact add_le_add
      (((hp k (Nat.lt_of_succ_lt hk)).1 i).2.trans (ih (Nat.lt_of_succ_lt hk)))
      le_rfl

private theorem end_debt_le_spend {ι : Type} [Fintype ι] (s : Schedule ι)
    (p : ℕ → ι → ℝ) (n : ℕ) (hp : Feasible s p n)
    (hb : ∀ k i, 0 ≤ s.boost k i) :
    ∀ k < n, potential (p k) - potential (freeHeight s k) ≤ spend s p (k+1) := by
  intro k hk
  induction k with
  | zero =>
    rw [spend_succ]
    simp [spend, phaseStart, freeHeight]
  | succ k ih =>
    have hprev := Nat.lt_of_succ_lt hk
    have hcoord (i : ι) :
        (phaseStart s p (k+1) i)⁻¹ - (freeHeight s (k+1) i)⁻¹ ≤
          (p k i)⁻¹ - (freeHeight s k i)⁻¹ :=
      bump_contracts ((hp k hprev).1 i).1
        (((hp k hprev).1 i).2.trans (cap_le_free s p n hp k hprev i)) (hb k i)
    have hsum : potential (phaseStart s p (k+1)) - potential (freeHeight s (k+1)) ≤
        potential (p k) - potential (freeHeight s k) := by
      simpa [potential, sum_sub_distrib] using
        sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => hcoord i)
    rw [spend_succ]
    linarith [ih hprev]

private theorem bound {ι : Type} [Fintype ι] (s : Schedule ι)
    (o g : ℕ → ι → ℝ) (n : ℕ) (rho : ℝ)
    (hr : 0 < rho) (hr1 : rho ≤ 1) (hb : ∀ k i, 0 ≤ s.boost k i)
    (ho : Feasible s o n) (hg : Feasible s g n)
    (hm : ∀ k < n, NearWaterFill (phaseStart s g k) (g k) rho) :
    spend s g n ≤ (n : ℝ) / rho ^ 2 * spend s o n := by
  have hprefix (k : ℕ) (hk : k < n) : spend s o (k+1) ≤ spend s o n := by
    unfold spend
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (Nat.succ_le_of_lt hk))
    intro j hj _
    have hjn := mem_range.mp hj
    exact sub_nonneg.mpr (potential_antitone (fun i => ((ho j hjn).1 i).1)
      (fun i => ((ho j hjn).1 i).2))
  have hphase (k : ℕ) (hk : k < n) :
      rho^2 * (potential (g k) - potential (phaseStart s g k)) ≤ spend s o n := by
    apply (phase_cost (freeHeight s k) (phaseStart s g k) (g k) (o k) rho hr hr1
      (hg k hk).1 (fun i => ⟨((ho k hk).1 i).1,
        ((ho k hk).1 i).2.trans (cap_le_free s o n ho k hk i)⟩)
      (cap_le_free s g n hg k hk) ((hg k hk).2.trans (ho k hk).2.symm) (hm k hk)).trans
    exact (end_debt_le_spend s o n ho hb k hk).trans (hprefix k hk)
  have hall := sum_le_sum (fun k hk => hphase k (mem_range.mp hk))
  simp only [← mul_sum, sum_const, card_range, nsmul_eq_mul] at hall
  change rho^2 * spend s g n ≤ (n : ℝ) * spend s o n at hall
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).2 (by simpa [mul_comm] using hall)

end OMA.S_mo_514842

open OMA.S_mo_514842

theorem OMA.solution : type_of% @OMA.S_mo_514842.main := by
  intro ι _ _ s o n ha hb ho
  obtain ⟨hg, hm⟩ := online_feasible s o n ha hb ho
  refine ⟨⟨hg, ?_⟩, fun g rho hr hr1 hfg hmg => bound s o g n rho hr hr1 hb ho hfg hmg⟩
  simpa using bound s o (onlinePlan s) n 1 zero_lt_one le_rfl hb ho hg hm

