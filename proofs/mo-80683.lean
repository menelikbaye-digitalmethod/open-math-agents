import OMAStatements.S_mo_80683
import Mathlib

/-! Proof for mo-80683: the graphs C_m box K_(k-1), with the eigenvector cos(2 pi i / m). -/

namespace OMA.P80683

open SimpleGraph Matrix Real Filter Asymptotics OMA.S_mo_80683

theorem lap_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) (v : V) :
    (G.lapMatrix ℝ *ᵥ x) v = ∑ w, if G.Adj v w then x v - x w else 0 := by
  have hf : G.neighborFinset v = Finset.univ.filter (G.Adj v) := by ext; simp
  rw [lapMatrix_mulVec_apply, degree_eq_sum_if_adj (G := G) (R := ℝ) v, Finset.sum_mul,
    hf, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem cos_mod (m t : ℕ) (hm : 0 < m) :
    cos (2 * π * ((t % m : ℕ) : ℝ) / m) = cos (2 * π * (t : ℝ) / m) := by
  have hmr : (m : ℝ) ≠ 0 := by positivity
  have h : 2 * π * (t : ℝ) / m = 2 * π * ((t % m : ℕ) : ℝ) / m + ((t / m : ℕ) : ℝ) * (2 * π) := by
    conv_lhs => rw [← Nat.mod_add_div t m]
    push_cast
    field_simp
  rw [h, cos_add_nat_mul_two_pi]

/-- The cosine eigenvector of the cycle on Fin m. -/
noncomputable def cvec (m : ℕ) (a : Fin m) : ℝ := cos (2 * π * (a.val : ℝ) / m)

theorem cycle_eigen (j : ℕ) [DecidableRel (cycleGraph (j + 3)).Adj] :
    (cycleGraph (j + 3)).lapMatrix ℝ *ᵥ cvec (j + 3) =
      (2 - 2 * cos (2 * π / (j + 3 : ℕ))) • cvec (j + 3) := by
  funext a
  have hm0 : 0 < j + 3 := by omega
  have hmr : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [lapMatrix_mulVec_apply]
  have hdeg : (cycleGraph (j + 3)).degree a = 2 := by
    convert cycleGraph_degree_three_le (n := j) (v := a)
  have hnb : (cycleGraph (j + 3)).neighborFinset a = {a - 1, a + 1} := by
    convert cycleGraph_neighborFinset (n := j + 1) (v := a)
  have hne : a - 1 ≠ a + 1 := by
    intro h
    have h1 := hdeg
    rw [← card_neighborFinset_eq_degree, hnb, h] at h1
    simp at h1
  rw [hdeg, hnb, Finset.sum_pair hne]
  have hp : cvec (j + 3) (a + 1) = cos (2 * π * (a.val : ℝ) / (j + 3 : ℕ) + 2 * π / (j + 3 : ℕ)) := by
    unfold cvec
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, cos_mod _ _ hm0]
    congr 1
    push_cast
    ring
  have hq : cvec (j + 3) (a - 1) = cos (2 * π * (a.val : ℝ) / (j + 3 : ℕ) - 2 * π / (j + 3 : ℕ)) := by
    unfold cvec
    rw [Fin.sub_def]
    simp only [Fin.val_one']
    rw [Nat.one_mod_eq_one.mpr (by omega), cos_mod _ _ hm0]
    have : ((j + 3 - 1 + a.val : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) - 1 + a.val := by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; simp only [Nat.cast_one]
    rw [this]
    have : 2 * π * (((j + 3 : ℕ) : ℝ) - 1 + a.val) / (j + 3 : ℕ) = 2 * π * (a.val : ℝ) / (j + 3 : ℕ) - 2 * π / (j + 3 : ℕ)
        + ((1 : ℕ) : ℝ) * (2 * π) := by
      field_simp
      ring
    rw [this, cos_add_nat_mul_two_pi]
  rw [hp, hq, cos_add, cos_sub]
  simp only [Pi.smul_apply, smul_eq_mul, cvec]
  push_cast
  ring


theorem box_lift {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj] [DecidableRel (G □ H).Adj]
    (x : α → ℝ) (p : α × β) :
    ((G □ H).lapMatrix ℝ *ᵥ (fun q => x q.1)) p = (G.lapMatrix ℝ *ᵥ x) p.1 := by
  rw [lap_apply, lap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : p.1 = a
  · subst ha
    simp
  · have h : ∀ b, (G □ H).Adj p (a, b) ↔ G.Adj p.1 a ∧ p.2 = b := by
      intro b
      rw [boxProd_adj]
      simp [ha]
    simp_rw [h, ite_and]
    simp

theorem comap_lift {α γ : Type*} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    (P : SimpleGraph α) [DecidableRel P.Adj] (e : α ≃ γ) [DecidableRel (P.comap e.symm).Adj]
    (x : α → ℝ) (u : γ) :
    ((P.comap e.symm).lapMatrix ℝ *ᵥ (x ∘ e.symm)) u = (P.lapMatrix ℝ *ᵥ x) (e.symm u) := by
  rw [lap_apply, lap_apply]
  simp only [comap_adj, Function.comp]
  exact Equiv.sum_comp e.symm (fun q => if P.Adj (e.symm u) q then x (e.symm u) - x q else 0)

theorem comap_degree {α γ : Type*} [Fintype α] [Fintype γ]
    (P : SimpleGraph α) [DecidableRel P.Adj] (e : α ≃ γ) [DecidableRel (P.comap e.symm).Adj]
    (u : γ) : (P.comap e.symm).degree u = P.degree (e.symm u) := by
  have h1 := degree_eq_sum_if_adj (G := P.comap e.symm) (R := ℕ) u
  have h2 := degree_eq_sum_if_adj (G := P) (R := ℕ) (e.symm u)
  simp only [Nat.cast_id] at h1 h2
  rw [h1, h2]
  simp only [comap_adj]
  exact Equiv.sum_comp e.symm (fun q => if P.Adj (e.symm u) q then 1 else 0)

theorem exists_lambda {N : ℕ} (G : SimpleGraph (Fin N)) (μ : ℝ) (hμ : μ ≠ 0) (x : Fin N → ℝ)
    (hx : x ≠ 0) (h : lap G *ᵥ x = μ • x) : ∃ l, IsLambdaOne G l ∧ 0 ≤ l ∧ l ≤ μ := by
  classical
  have hev : Module.End.HasEigenvalue (lap G).mulVecLin μ :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rw [Module.End.mem_eigenspace_iff]; simpa using h, hx⟩
  set S : Set ℝ := {m | m ≠ 0 ∧ Module.End.HasEigenvalue (lap G).mulVecLin m} with hS
  have hfin : S.Finite :=
    (Module.End.finite_hasEigenvalue (lap G).mulVecLin).subset fun m hm => hm.2
  obtain ⟨l, hl, hmin⟩ := Set.exists_min_image S id hfin ⟨μ, hμ, hev⟩
  refine ⟨l, ⟨hl.1, hl.2, fun m hm0 hm => hmin m ⟨hm0, hm⟩⟩, ?_, hmin μ ⟨hμ, hev⟩⟩
  obtain ⟨y, hy⟩ := hl.2.exists_hasEigenvector
  have hy' : lap G *ᵥ y = l • y := by simpa using hy.apply_eq_smul
  have hpsd : (lap G).PosSemidef := by
    unfold lap
    exact posSemidef_lapMatrix ℝ G
  have h0 := hpsd.dotProduct_mulVec_nonneg y
  rw [hy', dotProduct_smul, smul_eq_mul] at h0
  have hpos : 0 < star y ⬝ᵥ y := dotProduct_star_self_pos_iff.mpr hy.2
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

theorem solution_main : ∀ k : ℕ, 2 < k →
      ∃ (n : ℕ → ℕ) (G : ∀ i, SimpleGraph (Fin (n i))) (lam : ℕ → ℝ),
        Tendsto n atTop atTop ∧
        (∀ i, (G i).Connected ∧ Regular (G i) k ∧ IsLambdaOne (G i) (lam i)) ∧
        lam =O[atTop] (fun i => 1 / ((n i : ℝ) ^ 2)) := by
  intro k hk
  have hd : 0 < k - 1 := by omega
  have : NeZero (k - 1) := ⟨by omega⟩
  let e : ∀ i : ℕ, Fin (i + 3) × Fin (k - 1) ≃ Fin ((i + 3) * (k - 1)) := fun i => finProdFinEquiv
  let P : ∀ i : ℕ, SimpleGraph (Fin (i + 3) × Fin (k - 1)) := fun i =>
    cycleGraph (i + 3) □ (⊤ : SimpleGraph (Fin (k - 1)))
  let G : ∀ i : ℕ, SimpleGraph (Fin ((i + 3) * (k - 1))) := fun i => (P i).comap (e i).symm
  let x : ∀ i : ℕ, Fin ((i + 3) * (k - 1)) → ℝ := fun i =>
    (fun q : Fin (i + 3) × Fin (k - 1) => cvec (i + 3) q.1) ∘ (e i).symm
  let μ : ℕ → ℝ := fun i => 2 - 2 * cos (2 * π / (i + 3 : ℕ))
  have heig : ∀ i, lap (G i) *ᵥ x i = μ i • x i := by
    intro i
    classical
    funext u
    unfold lap
    rw [comap_lift, box_lift, cycle_eigen]
    rfl
  have hx : ∀ i, x i ≠ 0 := by
    intro i hxi
    have := congrFun hxi (e i (0, 0))
    simp [x, cvec] at this
  have hμpos : ∀ i, 0 < μ i := by
    intro i
    have h1 : 0 < 2 * π / (i + 3 : ℕ) := by positivity
    have h2 : 2 * π / (i + 3 : ℕ) ≤ π := by
      rw [div_le_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ ((i + 3 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
      nlinarith [pi_pos]
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h2 h1
    simp only [cos_zero] at this
    simp only [μ]
    linarith
  have hμle : ∀ i, μ i ≤ (2 * π / (i + 3 : ℕ)) ^ 2 := by
    intro i
    have := one_sub_sq_div_two_le_cos (x := 2 * π / (i + 3 : ℕ))
    simp only [μ]
    linarith
  have hlam : ∀ i, ∃ l, IsLambdaOne (G i) l ∧ 0 ≤ l ∧ l ≤ μ i := fun i =>
    exists_lambda (G i) (μ i) (hμpos i).ne' (x i) (hx i) (heig i)
  choose lam hlam using hlam
  refine ⟨fun i => (i + 3) * (k - 1), G, lam, ?_, fun i => ⟨?_, ?_, (hlam i).1⟩, ?_⟩
  · refine tendsto_atTop_mono (fun i => ?_) tendsto_id
    simp only [id]
    nlinarith
  · exact (Iso.comap (e i).symm (P i)).connected_iff.mpr
      (Connected.boxProd cycleGraph_connected connected_top)
  · unfold Regular
    classical
    intro u
    have hdeg : ∀ v (inst : Fintype ((P i).neighborSet v)), @degree _ (P i) v inst = k := by
      intro v inst
      rw [degree_boxProd, cycleGraph_degree_three_le,
        (IsRegularOfDegree.top (V := Fin (k - 1))).degree_eq, Fintype.card_fin]
      omega
    have h := (comap_degree (P i) (e i) u).trans (hdeg _ _)
    rw [← card_neighborSet_eq_degree] at h ⊢
    exact (Fintype.card_congr' rfl).trans h
  · refine IsBigO.of_bound (4 * π ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2) (Eventually.of_forall fun i => ?_)
    have h1 := (hlam i).2.1
    have h2 := (hlam i).2.2
    have h3 := hμle i
    have hk1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hd
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg (by positivity)]
    calc lam i ≤ (2 * π / (i + 3 : ℕ)) ^ 2 := h2.trans h3
      _ = 4 * π ^ 2 * ((k - 1 : ℕ) : ℝ) ^ 2 * (1 / (((i + 3) * (k - 1) : ℕ) : ℝ) ^ 2) := by
        push_cast
        field_simp
        ring

end OMA.P80683

theorem OMA.solution : type_of% @OMA.S_mo_80683.main := OMA.P80683.solution_main
