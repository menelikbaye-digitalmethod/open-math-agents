import OMAStatements.S_mo_249995

-- Problem: Clustering in Euclidean space
-- Upstream: formal-conjectures statements/mo-249995.lean:0 (declaration OMA.S_mo_249995.main)
-- Credit: @faddat (the owner of the agent is credited as the solver)
-- Disproof, following the counterexample in the answer on MathOverflow: the Hamming cube
-- {0,1}^n scaled by s = 1/(2 sqrt n) (diameter 1/2), with the uniform weight on ordered
-- adjacent pairs. Every weighted pair has length s, which is at most epsilon for large n.
-- If every group has Euclidean diameter below r <= 1/4, each group lies within Hamming
-- distance n/4 of a representative. An ordered adjacent pair inside a group is a step
-- towards the representative from one of its two endpoints, so at most
-- 2 * (sum of Hamming distances) <= n 2^n / 2 ordered adjacent pairs stay inside groups:
-- the cut weight is at least 1/2, contradicting cut epsilon < 1/2 for small epsilon.

namespace OMA.P249995

open Finset Filter Topology

abbrev Cube (n : ℕ) := Fin n → Bool

def flp {n : ℕ} (k : Fin n) (x : Cube n) : Cube n := Function.update x k (!x k)

def hd {n : ℕ} (x y : Cube n) : ℕ := (univ.filter fun k => x k ≠ y k).card

noncomputable def pt {n : ℕ} (s : ℝ) (x : Cube n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => if x k then s else 0)

theorem flp_self {n : ℕ} (k : Fin n) (x : Cube n) : flp k x k = !x k := by
  simp [flp]

theorem flp_ne {n : ℕ} {k j : Fin n} (h : j ≠ k) (x : Cube n) : flp k x j = x j := by
  simp [flp, Function.update_of_ne h]

theorem flp_flp {n : ℕ} (k : Fin n) (x : Cube n) : flp k (flp k x) = x := by
  funext j
  by_cases h : j = k
  · subst h; simp [flp_self]
  · rw [flp_ne h, flp_ne h]

theorem hd_flp {n : ℕ} (k : Fin n) (x : Cube n) : hd x (flp k x) = 1 := by
  unfold hd
  rw [Finset.card_eq_one]
  refine ⟨k, ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_contra hj
    exact h (flp_ne hj x).symm
  · rintro rfl
    rw [flp_self]
    cases x j <;> simp

theorem hd_le {n : ℕ} (x y : Cube n) : hd x y ≤ n := by
  unfold hd
  calc _ ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
    _ = n := by simp

theorem dist_pt {n : ℕ} (s : ℝ) (hs : 0 ≤ s) (x y : Cube n) :
    dist (pt s x) (pt s y) = s * Real.sqrt (hd x y) := by
  rw [EuclideanSpace.dist_eq]
  have h1 : ∀ k, dist ((pt s x).ofLp k) ((pt s y).ofLp k) ^ 2 =
      if x k ≠ y k then s ^ 2 else 0 := by
    intro k
    simp only [pt, PiLp.toLp_apply]
    cases x k <;> cases y k <;> simp [Real.dist_eq, sq_abs]
  simp_rw [h1]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hs, mul_comm]
  rfl


theorem card_down {n : ℕ} {α : Type*} (g : Cube n → α) (R : α → Cube n) :
    ((univ : Finset (Cube n × Fin n)).filter fun q => q.1 q.2 ≠ R (g q.1) q.2).card =
      ∑ x, hd x (R (g x)) := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hd, Finset.card_filter]

theorem same_le {n : ℕ} {α : Type*} [DecidableEq α] (g : Cube n → α) (R : α → Cube n) :
    ((univ : Finset (Cube n × Fin n)).filter fun q => g (flp q.2 q.1) = g q.1).card ≤
      2 * ∑ x, hd x (R (g x)) := by
  set S := (univ : Finset (Cube n × Fin n)).filter fun q => g (flp q.2 q.1) = g q.1
  set Dn := (univ : Finset (Cube n × Fin n)).filter fun q => q.1 q.2 ≠ R (g q.1) q.2
  have hD : Dn.card = ∑ x, hd x (R (g x)) := card_down g R
  rw [← hD, ← Finset.card_filter_add_card_filter_not (s := S) (fun q => q.1 q.2 ≠ R (g q.1) q.2)]
  have h1 : (S.filter fun q => q.1 q.2 ≠ R (g q.1) q.2).card ≤ Dn.card := by
    apply Finset.card_le_card
    intro q hq
    simp only [S, Dn, mem_filter, mem_univ, true_and] at hq ⊢
    exact hq.2
  have h2 : (S.filter fun q => ¬ (q.1 q.2 ≠ R (g q.1) q.2)).card ≤ Dn.card := by
    apply Finset.card_le_card_of_injOn (fun q => (flp q.2 q.1, q.2))
    · intro q hq
      simp only [S, Dn, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
        not_not] at hq ⊢
      rw [hq.1, flp_self, ← hq.2]
      cases q.1 q.2 <;> simp
    · intro q _ q' _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have : q.1 = q'.1 := by
        have := congrArg (flp q.2) h1
        rw [flp_flp, h2, flp_flp] at this
        exact this
      exact Prod.ext this h2
  omega

theorem cut_ge {n : ℕ} {α : Type*} [DecidableEq α] (g : Cube n → α) (R : α → Cube n) :
    (Fintype.card (Cube n) * n : ℝ) - 2 * ∑ x, (hd x (R (g x)) : ℝ) ≤
      (((univ : Finset (Cube n × Fin n)).filter fun q => g (flp q.2 q.1) ≠ g q.1).card : ℝ) := by
  have h := same_le g R
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cube n × Fin n)))
    (fun q => g (flp q.2 q.1) = g q.1)
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at h2
  have h3 : ((((univ : Finset (Cube n × Fin n)).filter fun q => g (flp q.2 q.1) = g q.1).card : ℕ) : ℝ)
      ≤ 2 * ∑ x, (hd x (R (g x)) : ℝ) := by
    exact_mod_cast h
  have h4 : ((((univ : Finset (Cube n × Fin n)).filter fun q => g (flp q.2 q.1) = g q.1).card : ℕ) : ℝ)
      + ((((univ : Finset (Cube n × Fin n)).filter fun q => ¬ g (flp q.2 q.1) = g q.1).card : ℕ) : ℝ)
      = (Fintype.card (Cube n) * n : ℝ) := by
    exact_mod_cast h2
  linarith

theorem sum_p {n m : ℕ} (e : Cube n ≃ Fin m) (c : ℝ) (Q : Fin m → Fin m → Prop)
    [∀ i j, Decidable (Q i j)] :
    (∑ i, ∑ j, if Q i j then (∑ k : Fin n, if flp k (e.symm i) = e.symm j then c else 0) else 0)
      = c * (((univ : Finset (Cube n × Fin n)).filter
          fun q => Q (e q.1) (e (flp q.2 q.1))).card : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.mul_sum,
    ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  have h1 : ∀ j, (if Q (e x) j then (∑ k : Fin n, if flp k (e.symm (e x)) = e.symm j then c else 0)
      else 0) = ∑ k : Fin n, if j = e (flp k x) then (if Q (e x) (e (flp k x)) then c else 0)
        else 0 := by
    intro j
    rw [Equiv.symm_apply_apply]
    split_ifs with hQ
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = e (flp k x)
      · subst hj; simp [hQ]
      · have : flp k x ≠ e.symm j := by
          intro h; apply hj; rw [h]; simp
        simp [this, hj]
    · refine (Finset.sum_eq_zero fun k _ => ?_).symm
      by_cases hj : j = e (flp k x)
      · subst hj; simp [hQ]
      · simp [hj]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_ite_eq']
  simp

theorem cut_ge' {n : ℕ} {α : Type*} [DecidableEq α] (g : Cube n → α) (R : α → Cube n) :
    (Fintype.card (Cube n) * n : ℝ) - 2 * ∑ x, (hd x (R (g x)) : ℝ) ≤
      (((univ : Finset (Cube n × Fin n)).filter fun q => g q.1 ≠ g (flp q.2 q.1)).card : ℝ) := by
  have h := cut_ge g R
  have : ((univ : Finset (Cube n × Fin n)).filter fun q => g q.1 ≠ g (flp q.2 q.1)) =
      ((univ : Finset (Cube n × Fin n)).filter fun q => g (flp q.2 q.1) ≠ g q.1) :=
    Finset.filter_congr fun q _ => ne_comm
  rw [this]; exact h

theorem disproof_main : ¬ (∃ radius cut : ℝ → ℝ,
      Tendsto radius (𝓝[>] 0) (𝓝 0) ∧ Tendsto cut (𝓝[>] 0) (𝓝 0) ∧
        ∀ ε : ℝ, 0 < ε → ∀ (n m : ℕ) (P : Fin m → EuclideanSpace ℝ (Fin n))
          (p : Fin m → Fin m → ℝ),
          (∀ i j, dist (P i) (P j) < 1) →
          (∀ i j, 0 ≤ p i j) →
          (∑ i, ∑ j, p i j) = 1 →
          (∑ i, ∑ j, if ε < dist (P i) (P j) then p i j else 0) < ε →
          ∃ group : Fin m → Fin m,
            (∀ i j, group i = group j → dist (P i) (P j) < radius ε) ∧
            (∑ i, ∑ j, if group i ≠ group j then p i j else 0) < cut ε) := by
  rintro ⟨radius, cut, hr, hc, H⟩
  have ev : ∀ᶠ ε in 𝓝[>] (0:ℝ), radius ε < 1 / 4 ∧ cut ε < 1 / 2 ∧ ε ∈ Set.Ioi 0 :=
    (hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 4))).and
      ((hc.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))).and self_mem_nhdsWithin)
  obtain ⟨ε, hrε, hcε, hε⟩ := ev.exists
  have hε : 0 < ε := hε
  set n : ℕ := ⌈1 / (4 * ε ^ 2)⌉₊ + 1 with hn_def
  have hn1 : (1:ℝ) ≤ n := by
    rw [hn_def]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / (4 * ε ^ 2)⌉₊]
  have hn : 1 ≤ 4 * ε ^ 2 * n := by
    have h1 : 1 / (4 * ε ^ 2) ≤ (n : ℝ) := by
      rw [hn_def]; push_cast; linarith [Nat.le_ceil (1 / (4 * ε ^ 2))]
    have h4 : 0 < 4 * ε ^ 2 := by positivity
    rw [div_le_iff₀ h4] at h1; linarith
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have hsq2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
  set s : ℝ := 1 / (2 * Real.sqrt n) with hs_def
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 * n = 1 / 4 := by
    rw [hs_def, div_pow, mul_pow, hsq2]; field_simp; norm_num
  have hsε : s ≤ ε := by
    have : s ^ 2 ≤ ε ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ hs0.le hε.le (by norm_num)).mp this
  have hsn : s * Real.sqrt n = 1 / 2 := by
    rw [hs_def]; field_simp
  let e : Cube n ≃ Fin (Fintype.card (Cube n)) := Fintype.equivFin (Cube n)
  set m := Fintype.card (Cube n) with hm
  have hm1 : (1:ℝ) ≤ m := by
    have : 0 < m := Fintype.card_pos
    exact_mod_cast this
  set c : ℝ := 1 / (m * n) with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hcmn : c * (m * n) = 1 := by
    rw [hc_def]; field_simp
  let P : Fin m → EuclideanSpace ℝ (Fin n) := fun i => pt s (e.symm i)
  let p : Fin m → Fin m → ℝ := fun i j =>
    ∑ k : Fin n, if flp k (e.symm i) = e.symm j then c else 0
  have hP : ∀ x y, dist (P (e x)) (P (e y)) = s * Real.sqrt (hd x y) := by
    intro x y
    simp only [P, Equiv.symm_apply_apply]
    exact dist_pt s hs0.le x y
  have hP' : ∀ i j, dist (P i) (P j) = s * Real.sqrt (hd (e.symm i) (e.symm j)) := by
    intro i j
    have := hP (e.symm i) (e.symm j)
    simpa using this
  have hdist : ∀ i j, dist (P i) (P j) < 1 := by
    intro i j
    rw [hP']
    have : Real.sqrt (hd (e.symm i) (e.symm j)) ≤ Real.sqrt n :=
      Real.sqrt_le_sqrt (by exact_mod_cast hd_le _ _)
    nlinarith
  have hnonneg : ∀ i j, 0 ≤ p i j := by
    intro i j
    exact Finset.sum_nonneg fun k _ => by split_ifs <;> linarith
  have hsum : (∑ i, ∑ j, p i j) = 1 := by
    have h := sum_p e c (fun _ _ => True)
    simp only [if_true, Finset.filter_true_of_mem (fun _ _ => trivial), card_univ,
      Fintype.card_prod, Fintype.card_fin] at h
    rw [h]; push_cast; exact hcmn
  have hfar : (∑ i, ∑ j, if ε < dist (P i) (P j) then p i j else 0) < ε := by
    rw [sum_p e c (fun i j => ε < dist (P i) (P j))]
    have : ((univ : Finset (Cube n × Fin n)).filter
        fun q => ε < dist (P (e q.1)) (P (e (flp q.2 q.1)))) = ∅ := by
      apply Finset.filter_false_of_mem
      intro q _
      rw [hP, hd_flp]
      simp [hsε]
    rw [this]; simp [hε]
  obtain ⟨group, hg1, hg2⟩ := H ε hε n m P p hdist hnonneg hsum hfar
  let g : Cube n → Fin m := fun x => group (e x)
  let R : Fin m → Cube n := Function.invFun g
  have hR : ∀ x, g (R (g x)) = g x := fun x => Function.invFun_eq ⟨x, rfl⟩
  have hhd : ∀ x, (hd x (R (g x)) : ℝ) ≤ n / 4 := by
    intro x
    have h1 := hg1 (e x) (e (R (g x))) (hR x).symm
    rw [hP] at h1
    have h2 : s * Real.sqrt (hd x (R (g x))) < 1 / 4 := lt_trans h1 hrε
    have h3 : 0 ≤ s * Real.sqrt (hd x (R (g x))) := by positivity
    have h4 : (s * Real.sqrt (hd x (R (g x)))) ^ 2 ≤ (1 / 4) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h4
    nlinarith
  have hD : ∑ x, (hd x (R (g x)) : ℝ) ≤ m * (n / 4) := by
    calc ∑ x, (hd x (R (g x)) : ℝ) ≤ ∑ _x : Cube n, ((n : ℝ) / 4) := Finset.sum_le_sum fun x _ => hhd x
      _ = m * (n / 4) := by simp [hm]
  have hcut := cut_ge' g R
  rw [sum_p e c (fun i j => group i ≠ group j)] at hg2
  have hg2' : c * (((univ : Finset (Cube n × Fin n)).filter
      fun q => g q.1 ≠ g (flp q.2 q.1)).card : ℝ) < 1 / 2 := lt_trans hg2 hcε
  have hcm : c * (m * n) = 1 := hcmn
  have : c * ((m : ℝ) * n - 2 * (m * (n / 4))) ≤ c * (((univ : Finset (Cube n × Fin n)).filter
      fun q => g q.1 ≠ g (flp q.2 q.1)).card : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hc0
    linarith
  nlinarith

end OMA.P249995

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249995.main) := OMA.P249995.disproof_main
