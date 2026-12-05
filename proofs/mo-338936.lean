import OMAStatements.S_mo_338936
import Mathlib

namespace MO338936Disproof

open OMA.S_mo_338936

private def hFactor (a b : Bool) : ℂ := if a && b then -1 else 1
private def lFactor (a b : Bool) : ℂ := if a && b then 0 else 1

private def H_om (k : ℕ) (u v : Fin (2 * k) → Bool) : ℂ :=
  ∏ t, hFactor (u t) (v t)

private def L_om (k : ℕ) (u v : Fin (2 * k) → Bool) : ℂ :=
  ∏ t, lFactor (u t) (v t)

private def A_om (k : ℕ) (u v : Fin (2 * k) → Bool) : ℂ :=
  H_om k u v - L_om k u v

private lemma hFactor_conj (a b : Bool) : starRingEnd ℂ (hFactor a b) = hFactor a b := by
  cases a <;> cases b <;> simp [hFactor]

private lemma H_om_conj (k : ℕ) (u v : Fin (2 * k) → Bool) :
    starRingEnd ℂ (H_om k u v) = H_om k u v := by
  simp [H_om, map_prod, hFactor_conj]

private lemma A_om_eq_H_of_inter (k : ℕ) (u v : Fin (2 * k) → Bool)
    (h : ∃ t, u t = true ∧ v t = true) : A_om k u v = H_om k u v := by
  rcases h with ⟨t, hu, hv⟩
  have hL : L_om k u v = 0 := by
    unfold L_om
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [lFactor, hu, hv])
  simp [A_om, hL]

private lemma A_om_eq_zero_of_disj (k : ℕ) (u v : Fin (2 * k) → Bool)
    (h : ∀ t, ¬ (u t = true ∧ v t = true)) : A_om k u v = 0 := by
  have hboth : ∀ t, (u t && v t) = false := by
    intro t
    cases hu : u t <;> cases hv : v t <;> simp_all
  have hH : H_om k u v = 1 := by
    simp [H_om, hFactor, hboth]
  have hL : L_om k u v = 1 := by
    simp [L_om, lFactor, hboth]
  simp [A_om, hH, hL]

private lemma sum_H_om_mul (k : ℕ) (v w : Fin (2 * k) → Bool) :
    ∑ u : Fin (2 * k) → Bool, H_om k u v * H_om k u w =
      if v = w then (2 : ℂ) ^ (2 * k) else 0 := by
  have h1 : ∀ u : Fin (2 * k) → Bool,
      H_om k u v * H_om k u w = ∏ t, (hFactor (u t) (v t) * hFactor (u t) (w t)) := by
    intro u
    simp only [H_om, Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun t b => hFactor b (v t) * hFactor b (w t))]
  have hinner : ∀ t : Fin (2 * k),
      (∑ b : Bool, hFactor b (v t) * hFactor b (w t)) = if v t = w t then (2 : ℂ) else 0 := by
    intro t
    cases v t <;> cases w t <;> (simp [hFactor]; try ring)
  simp_rw [hinner]
  by_cases hvw : v = w
  · subst hvw
    simp
  · rw [if_neg hvw]
    have hex : ∃ t, v t ≠ w t := Function.ne_iff.mp hvw
    rcases hex with ⟨t, ht⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

private lemma H_om_norm_sq (k : ℕ) (x : (Fin (2 * k) → Bool) → ℂ) :
    ∑ u, ‖∑ v, H_om k u v * x v‖ ^ 2 = (2 : ℝ) ^ (2 * k) * ∑ v, ‖x v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * starRingEnd ℂ z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnorm]
  have hexp : ∀ u : Fin (2 * k) → Bool,
      (∑ v, H_om k u v * x v) * starRingEnd ℂ (∑ w, H_om k u w * x w) =
        ∑ v, ∑ w, (H_om k u v * H_om k u w) * (x v * starRingEnd ℂ (x w)) := by
    intro u
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, H_om_conj]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  have hswap : ∀ v,
      ∑ u, ∑ w, (H_om k u v * H_om k u w) * (x v * starRingEnd ℂ (x w)) =
        ∑ w, (∑ u, H_om k u v * H_om k u w) * (x v * starRingEnd ℂ (x w)) := by
    intro v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_mul]
  simp_rw [hswap, sum_H_om_mul]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]

private lemma sum_H_om_row (k : ℕ) (u : Fin (2 * k) → Bool) :
    ∑ v : Fin (2 * k) → Bool, H_om k u v =
      if u = (fun _ => false) then (2 : ℂ) ^ (2 * k) else 0 := by
  unfold H_om
  rw [← Fintype.prod_sum (fun t b => hFactor (u t) b)]
  have hinner : ∀ t : Fin (2 * k),
      (∑ b : Bool, hFactor (u t) b) = if u t then (0 : ℂ) else 2 := by
    intro t
    cases u t <;> simp [hFactor]
  simp_rw [hinner]
  by_cases hu : u = (fun _ => false)
  · subst hu
    simp
  · rw [if_neg hu]
    have hex : ∃ t, u t ≠ false := Function.ne_iff.mp hu
    rcases hex with ⟨t, ht⟩
    have ht' : u t = true := by cases h : u t <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht'])

private lemma sum_L_om_row (k : ℕ) (u : Fin (2 * k) → Bool) :
    ∑ v : Fin (2 * k) → Bool, L_om k u v =
      ∏ t : Fin (2 * k), (if u t then (1 : ℂ) else 2) := by
  unfold L_om
  rw [← Fintype.prod_sum (fun t b => lFactor (u t) b)]
  refine Finset.prod_congr rfl fun t _ => ?_
  cases u t <;> simp [lFactor]

private lemma sum_A_om_row (k : ℕ) (u : Fin (2 * k) → Bool) :
    ∑ v : Fin (2 * k) → Bool, A_om k u v =
      if u = (fun _ => false) then 0 else -(∏ t : Fin (2 * k), (if u t then (1 : ℂ) else 2)) := by
  simp only [A_om, Finset.sum_sub_distrib, sum_H_om_row, sum_L_om_row]
  by_cases hu : u = (fun _ => false)
  · subst hu
    simp
  · simp [hu]

private lemma sum_A_om_row_norm_sq (k : ℕ) :
    ∑ u : Fin (2 * k) → Bool, ‖∑ v : Fin (2 * k) → Bool, A_om k u v‖ ^ 2 =
      (5 : ℝ) ^ (2 * k) - (4 : ℝ) ^ (2 * k) := by
  let g : (Fin (2 * k) → Bool) → ℝ := fun u => ∏ t : Fin (2 * k), (if u t = true then (1 : ℝ) else 4)
  have hg_term : ∀ u : Fin (2 * k) → Bool,
      ‖∏ t : Fin (2 * k), (if u t then (1 : ℂ) else 2)‖ ^ 2 = g u := by
    intro u
    rw [norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun t _ => ?_
    cases u t <;> norm_num
  have hsum_g : ∑ u : Fin (2 * k) → Bool, g u = (5 : ℝ) ^ (2 * k) := by
    simp only [g]
    rw [← Fintype.prod_sum (fun (_ : Fin (2 * k)) b => if b = true then (1 : ℝ) else 4)]
    simp
    norm_num
  have hg_zero : g (fun _ => false) = (4 : ℝ) ^ (2 * k) := by
    simp [g]
  have hpoint : ∀ u : Fin (2 * k) → Bool,
      ‖∑ v : Fin (2 * k) → Bool, A_om k u v‖ ^ 2 =
        if u = (fun _ => false) then 0 else g u := by
    intro u
    rw [sum_A_om_row]
    by_cases hu : u = (fun _ => false)
    · simp [hu]
    · simp only [if_neg hu, norm_neg, hg_term]
  simp_rw [hpoint]
  have hsplit : (∑ u : Fin (2 * k) → Bool, if u = (fun _ => false) then (0 : ℝ) else g u) +
      g (fun _ => false) = ∑ u : Fin (2 * k) → Bool, g u := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin (2 * k) => false))]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin (2 * k) => false))]
    simp only [ite_true, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [if_neg (Finset.ne_of_mem_erase hu)]
  linarith

private lemma opNorm_bddAbove {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) :
    BddAbove {r : ℝ | ∃ x : Fin m → ℂ, ∑ j, ‖x j‖ ^ 2 ≤ 1 ∧
      r = Real.sqrt (∑ i, ‖(M.mulVec x) i‖ ^ 2)} := by
  refine ⟨Real.sqrt (∑ i : Fin n, (∑ j : Fin m, ‖M i j‖) ^ 2), ?_⟩
  rintro r ⟨x, hx, rfl⟩
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ => ?_
  have hxj : ∀ j : Fin m, ‖x j‖ ≤ 1 := by
    intro j
    have hsq : ‖x j‖ ^ 2 ≤ 1 := le_trans
      (Finset.single_le_sum (fun j' _ => sq_nonneg ‖x j'‖) (Finset.mem_univ j)) hx
    nlinarith [norm_nonneg (x j)]
  have hi : ‖(M.mulVec x) i‖ ≤ ∑ j : Fin m, ‖M i j‖ := by
    calc ‖(M.mulVec x) i‖
        = ‖∑ j : Fin m, M i j * x j‖ := by rfl
      _ ≤ ∑ j : Fin m, ‖M i j * x j‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖M i j‖ * ‖x j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ j : Fin m, ‖M i j‖ * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxj j) (norm_nonneg _)
      _ = ∑ j : Fin m, ‖M i j‖ := by simp
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

private lemma opNorm_zero {n m : ℕ} : opNorm (0 : Matrix (Fin n) (Fin m) ℂ) = 0 := by
  unfold opNorm
  have hne : ({r : ℝ | ∃ x : Fin m → ℂ, ∑ j, ‖x j‖ ^ 2 ≤ 1 ∧
      r = Real.sqrt (∑ i, ‖((0 : Matrix (Fin n) (Fin m) ℂ).mulVec x) i‖ ^ 2)}).Nonempty := by
    refine ⟨0, 0, by simp, by simp⟩
  apply le_antisymm
  · apply csSup_le hne
    rintro r ⟨x, _, rfl⟩
    simp
  · apply le_csSup (opNorm_bddAbove 0)
    refine ⟨0, by simp, by simp⟩

private lemma opNorm_le_of_sq_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : Fin m → ℂ, ∑ j, ‖x j‖ ^ 2 ≤ 1 → ∑ i, ‖(M.mulVec x) i‖ ^ 2 ≤ c ^ 2) :
    opNorm M ≤ c := by
  unfold opNorm
  have hne : ({r : ℝ | ∃ x : Fin m → ℂ, ∑ j, ‖x j‖ ^ 2 ≤ 1 ∧
      r = Real.sqrt (∑ i, ‖(M.mulVec x) i‖ ^ 2)}).Nonempty := by
    refine ⟨0, 0, by simp, by simp⟩
  apply csSup_le hne
  rintro r ⟨x, hx, rfl⟩
  exact Real.sqrt_le_iff.mpr ⟨hc, h x hx⟩

private lemma le_opNorm_of_vec {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℂ)
    (x : Fin m → ℂ) (hx : ∑ j, ‖x j‖ ^ 2 ≤ 1) :
    Real.sqrt (∑ i, ‖(M.mulVec x) i‖ ^ 2) ≤ opNorm M := by
  exact le_csSup (opNorm_bddAbove M) ⟨x, hx, rfl⟩

private lemma disproof_for_k (k : ℕ)
    (hk : ((2 * k : ℝ) * (2 : ℝ) ^ k) ^ 2 <
      ((2 : ℝ) ^ k)⁻¹ ^ 2 * ((5 : ℝ) ^ (2 * k) - (4 : ℝ) ^ (2 * k))) :
    ¬ (∀ (n m k' : ℕ) (A : Matrix (Fin n) (Fin m) ℂ)
      (I : Fin k' → Finset (Fin n)) (J : Fin k' → Finset (Fin m)),
      (∀ i j, ∃ t, i ∈ I t ∧ j ∈ J t) →
      opNorm A ≤ ∑ t, opNorm (restrict A (I t) (J t))) := by
  intro hmain
  let Ω := Fin (2 * k) → Bool
  let n : ℕ := Fintype.card Ω
  let e : Ω ≃ Fin n := Fintype.equivFin Ω
  have hn : n = 2 ^ (2 * k) := by
    simp [n, Ω]
  let H : Matrix (Fin n) (Fin n) ℂ := fun i j => H_om k (e.symm i) (e.symm j)
  let A : Matrix (Fin n) (Fin n) ℂ := fun i j => A_om k (e.symm i) (e.symm j)
  let Idx := Fin (2 * k) ⊕ (Fin n × Fin n)
  let K : ℕ := Fintype.card Idx
  let f : Idx ≃ Fin K := Fintype.equivFin Idx
  let I' : Idx → Finset (Fin n)
    | Sum.inl t => Finset.univ.filter fun i => e.symm i t = true
    | Sum.inr (i0, j0) =>
        if ∀ t, ¬ (e.symm i0 t = true ∧ e.symm j0 t = true) then {i0} else ∅
  let J' : Idx → Finset (Fin n)
    | Sum.inl t => Finset.univ.filter fun j => e.symm j t = true
    | Sum.inr (i0, j0) =>
        if ∀ t, ¬ (e.symm i0 t = true ∧ e.symm j0 t = true) then {j0} else ∅
  let I : Fin K → Finset (Fin n) := fun c => I' (f.symm c)
  let J : Fin K → Finset (Fin n) := fun c => J' (f.symm c)
  have hcov : ∀ i j : Fin n, ∃ c : Fin K, i ∈ I c ∧ j ∈ J c := by
    intro i j
    by_cases hex : ∃ t : Fin (2 * k), e.symm i t = true ∧ e.symm j t = true
    · rcases hex with ⟨t, hi, hj⟩
      refine ⟨f (Sum.inl t), ?_, ?_⟩
      · simp [I, I', hi]
      · simp [J, J', hj]
    · have hdisj : ∀ t : Fin (2 * k), ¬ (e.symm i t = true ∧ e.symm j t = true) := by
        intro t ht
        exact hex ⟨t, ht⟩
      refine ⟨f (Sum.inr (i, j)), ?_, ?_⟩
      · simp only [I, f.symm_apply_apply, I', if_pos hdisj, Finset.mem_singleton]
      · simp only [J, f.symm_apply_apply, J', if_pos hdisj, Finset.mem_singleton]
  have hineq := hmain n n K A I J hcov
  have hH_norm : ∀ y : Fin n → ℂ,
      ∑ i : Fin n, ‖(H.mulVec y) i‖ ^ 2 = (2 : ℝ) ^ (2 * k) * ∑ j : Fin n, ‖y j‖ ^ 2 := by
    intro y
    have hlhs : ∑ i : Fin n, ‖(H.mulVec y) i‖ ^ 2 =
        ∑ u : Ω, ‖∑ v : Ω, H_om k u v * y (e v)‖ ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      change ‖∑ j : Fin n, H_om k (e.symm (e u)) (e.symm j) * y j‖ =
        ‖∑ v : Ω, H_om k u v * y (e v)‖
      rw [Equiv.symm_apply_apply, ← Equiv.sum_comp e]
      simp
    have hrhs : ∑ j : Fin n, ‖y j‖ ^ 2 = ∑ v : Ω, ‖y (e v)‖ ^ 2 := by
      rw [← Equiv.sum_comp e]
    rw [hlhs, hrhs, H_om_norm_sq]
  have hmain_bound : ∀ t : Fin (2 * k),
      opNorm (restrict A (I' (Sum.inl t)) (J' (Sum.inl t))) ≤ (2 : ℝ) ^ k := by
    intro t
    have hEq : restrict A (I' (Sum.inl t)) (J' (Sum.inl t)) =
        restrict H (I' (Sum.inl t)) (J' (Sum.inl t)) := by
      ext i j
      simp only [restrict]
      split_ifs with hij
      · have hi : e.symm i t = true := by simpa [I'] using hij.1
        have hj : e.symm j t = true := by simpa [J'] using hij.2
        exact A_om_eq_H_of_inter k (e.symm i) (e.symm j) ⟨t, hi, hj⟩
      · rfl
    rw [hEq]
    apply opNorm_le_of_sq_le _ ((2 : ℝ) ^ k) (by positivity)
    intro x hx
    let y : Fin n → ℂ := fun j => if j ∈ J' (Sum.inl t) then x j else 0
    have hy_norm : ∑ j : Fin n, ‖y j‖ ^ 2 ≤ 1 := by
      calc ∑ j : Fin n, ‖y j‖ ^ 2
          ≤ ∑ j : Fin n, ‖x j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [y]
            split_ifs
            · exact le_rfl
            · simp
        _ ≤ 1 := hx
    have hmul : ∀ i : Fin n,
        ((restrict H (I' (Sum.inl t)) (J' (Sum.inl t))).mulVec x) i =
          if i ∈ I' (Sum.inl t) then (H.mulVec y) i else 0 := by
      intro i
      by_cases hi : i ∈ I' (Sum.inl t)
      · rw [if_pos hi]
        change ∑ j : Fin n, (if i ∈ I' (Sum.inl t) ∧ j ∈ J' (Sum.inl t) then H i j else 0) * x j =
          ∑ j : Fin n, H i j * y j
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [y, hi, true_and]
        split_ifs <;> simp
      · rw [if_neg hi]
        change ∑ j : Fin n, (if i ∈ I' (Sum.inl t) ∧ j ∈ J' (Sum.inl t) then H i j else 0) * x j = 0
        simp [hi]
    calc ∑ i : Fin n, ‖((restrict H (I' (Sum.inl t)) (J' (Sum.inl t))).mulVec x) i‖ ^ 2
        ≤ ∑ i : Fin n, ‖(H.mulVec y) i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hmul i]
          split_ifs
          · exact le_rfl
          · simp
      _ = (2 : ℝ) ^ (2 * k) * ∑ j : Fin n, ‖y j‖ ^ 2 := hH_norm y
      _ ≤ (2 : ℝ) ^ (2 * k) * 1 := mul_le_mul_of_nonneg_left hy_norm (by positivity)
      _ = ((2 : ℝ) ^ k) ^ 2 := by rw [mul_one, ← pow_mul, mul_comm]
  have hzero_bound : ∀ p : Fin n × Fin n,
      opNorm (restrict A (I' (Sum.inr p)) (J' (Sum.inr p))) = 0 := by
    rintro ⟨i0, j0⟩
    have hzero : restrict A (I' (Sum.inr (i0, j0))) (J' (Sum.inr (i0, j0))) = 0 := by
      ext i j
      simp only [restrict, Matrix.zero_apply]
      by_cases hdisj : ∀ t : Fin (2 * k), ¬ (e.symm i0 t = true ∧ e.symm j0 t = true)
      · simp only [I', J', if_pos hdisj, Finset.mem_singleton]
        split_ifs with hij
        · rcases hij with ⟨rfl, rfl⟩
          exact A_om_eq_zero_of_disj k (e.symm i) (e.symm j) hdisj
        · rfl
      · simp only [I', J', if_neg hdisj, Finset.notMem_empty, and_self, ↓reduceIte]
    rw [hzero, opNorm_zero]
  have hrhs_le : ∑ c : Fin K, opNorm (restrict A (I c) (J c)) ≤ (2 * k : ℝ) * (2 : ℝ) ^ k := by
    have hreidx : ∑ c : Fin K, opNorm (restrict A (I c) (J c)) =
        ∑ idx : Idx, opNorm (restrict A (I' idx) (J' idx)) := by
      rw [← Equiv.sum_comp f]
      simp [I, J]
    rw [hreidx, Fintype.sum_sum_type]
    have hright : ∑ p : Fin n × Fin n, opNorm (restrict A (I' (Sum.inr p)) (J' (Sum.inr p))) = 0 := by
      simp [hzero_bound]
    rw [hright, add_zero]
    calc ∑ t : Fin (2 * k), opNorm (restrict A (I' (Sum.inl t)) (J' (Sum.inl t)))
        ≤ ∑ _t : Fin (2 * k), (2 : ℝ) ^ k := Finset.sum_le_sum fun t _ => hmain_bound t
      _ = (2 * k : ℝ) * (2 : ℝ) ^ k := by simp [Nat.cast_mul]
  let c0 : ℝ := ((2 : ℝ) ^ k)⁻¹
  let x : Fin n → ℂ := fun _ => (c0 : ℂ)
  have hx_norm : ∑ j : Fin n, ‖x j‖ ^ 2 ≤ 1 := by
    have hc0_nonneg : 0 ≤ c0 := by positivity
    have hterm : ∀ j : Fin n, ‖x j‖ ^ 2 = c0 ^ 2 := by
      intro j
      simp [x, Complex.norm_real, Real.norm_of_nonneg hc0_nonneg]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn]
    have h2 : (2 : ℝ) ^ (2 * k) * c0 ^ 2 = 1 := by
      simp only [c0, inv_pow, ← pow_mul]
      rw [mul_comm k 2]
      exact mul_inv_cancel₀ (by positivity)
    push_cast
    exact le_of_eq h2
  have hAx_sq : ∑ i : Fin n, ‖(A.mulVec x) i‖ ^ 2 =
      c0 ^ 2 * ((5 : ℝ) ^ (2 * k) - (4 : ℝ) ^ (2 * k)) := by
    have hreidx : ∑ i : Fin n, ‖(A.mulVec x) i‖ ^ 2 =
        ∑ u : Ω, ‖(c0 : ℂ) * ∑ v : Ω, A_om k u v‖ ^ 2 := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 1
      change ‖∑ j : Fin n, A_om k (e.symm (e u)) (e.symm j) * (c0 : ℂ)‖ =
        ‖(c0 : ℂ) * ∑ v : Ω, A_om k u v‖
      rw [Equiv.symm_apply_apply, ← Equiv.sum_comp e]
      simp only [Equiv.symm_apply_apply]
      rw [← Finset.sum_mul, mul_comm]
    rw [hreidx]
    have hc0_nonneg : 0 ≤ c0 := by positivity
    have hpull : ∀ u : Ω, ‖(c0 : ℂ) * ∑ v : Ω, A_om k u v‖ ^ 2 =
        c0 ^ 2 * ‖∑ v : Ω, A_om k u v‖ ^ 2 := by
      intro u
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hc0_nonneg]
    simp_rw [hpull]
    rw [← Finset.mul_sum, sum_A_om_row_norm_sq]
  have hlhs_ge : Real.sqrt (c0 ^ 2 * ((5 : ℝ) ^ (2 * k) - (4 : ℝ) ^ (2 * k))) ≤ opNorm A := by
    rw [← hAx_sq]
    exact le_opNorm_of_vec A x hx_norm
  have hcomb : Real.sqrt (c0 ^ 2 * ((5 : ℝ) ^ (2 * k) - (4 : ℝ) ^ (2 * k))) ≤
      (2 * k : ℝ) * (2 : ℝ) ^ k :=
    le_trans (le_trans hlhs_ge hineq) hrhs_le
  have hsq := (Real.sqrt_le_iff.mp hcomb).2
  linarith

private lemma disproof_body : ¬ (∀ (n m k : ℕ) (A : Matrix (Fin n) (Fin m) ℂ)
    (I : Fin k → Finset (Fin n)) (J : Fin k → Finset (Fin m)),
    (∀ i j, ∃ t, i ∈ I t ∧ j ∈ J t) →
    opNorm A ≤ ∑ t, opNorm (restrict A (I t) (J t))) :=
  disproof_for_k 16 (by norm_num)

end MO338936Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338936.main) :=
  MO338936Disproof.disproof_body
