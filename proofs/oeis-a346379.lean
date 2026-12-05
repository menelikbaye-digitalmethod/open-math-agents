import OMAStatements.S_oeis_a346379

open Filter Set Polynomial
open scoped Topology

namespace OMA.S_oeis_a346379

private noncomputable def boundary (i : ℕ) : ℝ := (i : ℝ) / (i + 1 : ℝ)

/-- The mediant between the two consecutive ratios bounding the sample. -/
private noncomputable def sample (i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / (2 * i + 3)

private theorem boundary_mono : StrictMono boundary := by
  intro i r hir
  have hcast : (i : ℝ) < r := Nat.cast_lt.mpr hir
  unfold boundary
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private theorem boundary_lt_sample (i : ℕ) : boundary i < sample i := by
  unfold boundary sample
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  ring_nf
  linarith

private theorem sample_lt_boundary (i : ℕ) : sample i < boundary (i + 1) := by
  unfold boundary sample
  push_cast
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  ring_nf
  linarith

private theorem sample_pos (i : ℕ) : 0 < sample i := by
  unfold sample
  positivity

private theorem sample_mono : StrictMono sample :=
  strictMono_nat_of_lt_succ fun i => (sample_lt_boundary i).trans (boundary_lt_sample (i + 1))

private noncomputable def weight (i r : ℕ) : ℝ := ((r : ℝ) + 1) * sample i ^ r

private theorem weight_pos (i r : ℕ) : 0 < weight i r := by
  unfold weight
  have := sample_pos i
  positivity

private theorem weight_succ_eq (i r : ℕ) :
    weight i (r + 1) = (((r : ℝ) + 1) + 1) * sample i * sample i ^ r := by
  unfold weight
  push_cast
  rw [pow_succ]
  ring

/-- Consecutive terms increase through i and decrease thereafter. -/
private theorem weight_peak (i r : ℕ) (hne : r ≠ i) : weight i r < weight i i := by
  have up : StrictMonoOn (weight i) (Iic i) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro m hm
    change weight i m < weight i (m + 1)
    have h := (boundary_mono.monotone (show m + 1 ≤ i by omega)).trans_lt (boundary_lt_sample i)
    unfold boundary at h
    push_cast at h
    have h' := (div_lt_iff₀ (show 0 < ((m : ℝ) + 1) + 1 by positivity)).1 h
    rw [weight_succ_eq, weight]
    exact mul_lt_mul_of_pos_right (by simpa [mul_comm] using h') (pow_pos (sample_pos i) _)
  have down : StrictAntiOn (weight i) (Ici i) := by
    apply strictAntiOn_of_succ_lt ordConnected_Ici
    intro m _ hm _
    change weight i (m + 1) < weight i m
    have h := (sample_lt_boundary i).trans_le
      (boundary_mono.monotone (show i + 1 ≤ m + 1 by exact Nat.succ_le_succ hm))
    unfold boundary at h
    push_cast at h
    have h' := (lt_div_iff₀ (show 0 < ((m : ℝ) + 1) + 1 by positivity)).1 h
    rw [weight_succ_eq, weight]
    exact mul_lt_mul_of_pos_right (by simpa [mul_comm] using h') (pow_pos (sample_pos i) _)
  rcases lt_or_gt_of_ne hne with h | h
  · exact up (mem_Iic.2 h.le) (mem_Iic.2 le_rfl) h
  · exact down (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

private noncomputable def sign (i : ℕ) : ℝ := (-1) ^ i

private theorem sign_succ (i : ℕ) : sign (i + 1) = -sign i := by
  simp [sign, pow_succ]

private theorem sign_mul_self (i : ℕ) : sign i * sign i = 1 := by
  unfold sign
  rw [← mul_pow]
  norm_num

private noncomputable def point (i k : ℕ) : ℝ := -(sample i ^ k)

private theorem point_anti {k : ℕ} (hk : 0 < k) : StrictAnti (fun i => point i k) := by
  intro i r hir
  exact neg_lt_neg (pow_lt_pow_left₀ (sample_mono hir) (sample_pos i).le (Nat.ne_of_gt hk))

private theorem term_at_point (i r k : ℕ) :
    ((r : ℝ) + 1) ^ k * point i k ^ r = sign r * weight i r ^ k := by
  unfold point sign weight
  rw [neg_pow, ← pow_mul, Nat.mul_comm k r, pow_mul, mul_pow]
  ring

/-- After division by the positive peak, only the r = i term has a nonzero limit. -/
private theorem eventually_alternating {i j : ℕ} (hij : i ≤ j) :
    ∀ᶠ k : ℕ in atTop, 0 < sign i * (sectionPolynomial j k).eval (point i k) := by
  classical
  let normalized (r k : ℕ) := sign i * sign r * (weight i r / weight i i) ^ k
  have hterm (r : ℕ) : Tendsto (normalized r) atTop (𝓝 (if r = i then 1 else 0)) := by
    by_cases hr : r = i
    · subst r
      simp [normalized, (weight_pos i i).ne', sign_mul_self]
    · have hsign : Tendsto (fun _ : ℕ => sign i * sign r) atTop (𝓝 (sign i * sign r)) :=
        tendsto_const_nhds
      have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (weight_pos i r).le (weight_pos i i).le)
        ((div_lt_one (weight_pos i i)).2 (weight_peak i r hr))
      simpa [normalized, hr] using (hsign.mul hl)
  have hi : i ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hij)
  have hlimit : Tendsto (fun k => ∑ r ∈ Finset.range (j + 1), normalized r k) atTop (𝓝 1) := by
    simpa [hi] using (tendsto_finsetSum (Finset.range (j + 1)) (fun r _ => hterm r))
  filter_upwards [(tendsto_order.1 hlimit).1 0 zero_lt_one] with k hk
  have hpeak : 0 < weight i i ^ k := pow_pos (weight_pos i i) _
  have heval : (∑ r ∈ Finset.range (j + 1), normalized r k) =
      sign i * (sectionPolynomial j k).eval (point i k) / weight i i ^ k := by
    simp only [sectionPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      term_at_point, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    simp only [normalized, div_pow, mul_div_assoc, mul_assoc]
  rw [heval] at hk
  exact (div_pos_iff_of_pos_right hpeak).1 hk

private theorem degree_bound (j k : ℕ) : (sectionPolynomial j k).natDegree ≤ j := by
  unfold sectionPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi))

/-- Each open interval between consecutive points gives a distinct real root. -/
private theorem roots_of_alternating {j k : ℕ} (hk : 0 < k)
    (h : ∀ i ≤ j, 0 < sign i * (sectionPolynomial j k).eval (point i k)) :
    (sectionPolynomial j k).roots.card = j := by
  classical
  let p := sectionPolynomial j k
  have hp : p ≠ 0 := by
    intro hz
    have h0 := h 0 (Nat.zero_le j)
    change 0 < sign 0 * p.eval (point 0 k) at h0
    simp [hz] at h0
  have hinterval (i : Fin j) : ∃ x ∈ Ioo (point (i.val + 1) k) (point i.val k), p.IsRoot x := by
    let f (x : ℝ) := sign i.val * p.eval x
    have hright : 0 < f (point i.val k) := h i.val i.isLt.le
    have hleft : f (point (i.val + 1) k) < 0 := by
      have hnext : 0 < -sign i.val * p.eval (point (i.val + 1) k) := by
        rw [← sign_succ]
        exact h (i.val + 1) i.isLt
      dsimp [f]
      rw [neg_mul] at hnext
      exact neg_pos.mp hnext
    have hab : point (i.val + 1) k < point i.val k := point_anti hk (Nat.lt_succ_self _)
    have hcont : Continuous f := continuous_const.mul p.continuous
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (f (point (i.val + 1) k)) (f (point i.val k)) from
        ⟨hleft.le, hright.le⟩)
    refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩, ?_⟩
    · intro he
      exact hleft.ne (he ▸ hfx)
    · intro he
      exact hright.ne' (he ▸ hfx)
    · change p.eval x = 0
      change sign i.val * p.eval x = 0 at hfx
      have hs : sign i.val ≠ 0 := pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)
      exact (mul_eq_zero.mp hfx).resolve_left hs
  choose x hx hxroot using hinterval
  have hanti : StrictAnti x := by
    intro i r hir
    have hir' : i.val + 1 ≤ r.val := hir
    calc
      x r < point r.val k := (hx r).2
      _ ≤ point (i.val + 1) k := (point_anti hk).antitone hir'
      _ < x i := (hx i).1
  let root (i : Fin j) : {z // z ∈ p.roots.toFinset} :=
    ⟨x i, Multiset.mem_toFinset.2 ((mem_roots hp).2 (hxroot i))⟩
  have hinj : Function.Injective root := fun _ _ hEq => hanti.injective (congrArg Subtype.val hEq)
  have hlower : j ≤ p.roots.toFinset.card := by
    simpa using Fintype.card_le_of_injective root hinj
  exact le_antisymm ((card_roots' p).trans (degree_bound j k))
    (hlower.trans (Multiset.toFinset_card_le _))

private theorem exists_qualifying (n : ℕ) : ∃ k, qualifies n k := by
  have hev : ∀ᶠ k : ℕ in atTop, ∀ j ∈ Finset.range (n + 1), ∀ i ∈ Finset.range (j + 1),
      0 < sign i * (sectionPolynomial j k).eval (point i k) := by
    apply (eventually_all_finset _).2
    intro j _
    apply (eventually_all_finset _).2
    intro i hi
    exact eventually_alternating (Nat.le_of_lt_succ (Finset.mem_range.1 hi))
  obtain ⟨k, hk, hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and hev).exists
  refine ⟨k, fun j hj => roots_of_alternating hk (fun i hi => ?_)⟩
  exact hs j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end OMA.S_oeis_a346379

open OMA.S_oeis_a346379 in
theorem OMA.solution : type_of% @OMA.S_oeis_a346379.main := by
  intro n
  unfold a
  rw [dif_pos (exists_qualifying n)]
  omega
