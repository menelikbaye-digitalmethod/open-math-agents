import OMAStatements.S_mo_60917

-- Problem: When is polytope compatible with network flow?
-- Upstream: formal-conjectures statements/mo-60917.lean:0 (declaration OMA.S_mo_60917.main)
-- Credit: @gfreestates-stack (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo60917

open Set Finset BigOperators
open OMA.S_mo_60917

/-! ### Part 1: Universal representation of convex hulls -/

private lemma mem_unit_flow_iff {m : ℕ} (x : Fin m → ℝ) :
    x ∈ flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1, 1] (fun _ => 1) ↔
      (∑ e : Fin m, x e = 1) ∧ ∀ e : Fin m, 0 ≤ x e := by
  simp only [flow, Set.mem_ofPred_eq, funext_iff, Matrix.mulVec, dotProduct]
  constructor
  · rintro ⟨hmat, hbox⟩
    have h1 := hmat 1
    simp only [Fin.isValue, Matrix.cons_val_one, ↓reduceIte,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, sub_zero, one_mul] at h1
    exact ⟨h1, fun e => (hbox e).1⟩
  · rintro ⟨hsum, hnonneg⟩
    refine ⟨fun i => ?_, fun e => ⟨hnonneg e, ?_⟩⟩
    · fin_cases i
      · change ∑ e : Fin m, ((if (0 : Fin 2) = 1 then 1 else 0 : ℝ) -
            (if (0 : Fin 2) = 0 then 1 else 0)) * x e = -1
        simp [hsum]
      · change ∑ e : Fin m, ((if (1 : Fin 2) = 1 then 1 else 0 : ℝ) -
            (if (1 : Fin 2) = 0 then 1 else 0)) * x e = 1
        simp [hsum]
    · calc x e ≤ ∑ e' : Fin m, x e' :=
            Finset.single_le_sum (fun e' _ => hnonneg e') (Finset.mem_univ e)
        _ = 1 := hsum

private lemma part1 (d m : ℕ) (v : Fin m → Fin d → ℝ) :
    ∃ L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ),
      L '' flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1, 1] (fun _ => 1) =
        convexHull ℝ (range v) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x => ∑ e : Fin m, x e • v e
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [mul_smul, Finset.smul_sum] }
  refine ⟨L, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    rw [mem_unit_flow_iff] at hx
    have hcm : (Finset.univ : Finset (Fin m)).centerMass x v = L x := by
      simp [Finset.centerMass, hx.1, L]
    rw [← hcm]
    exact (convex_convexHull ℝ (range v)).centerMass_mem
      (fun e _ => hx.2 e) (by linarith [hx.1])
      (fun e _ => subset_convexHull ℝ (range v) ⟨e, rfl⟩)
  · have hconv : Convex ℝ (L '' flow (fun _ : Fin m => (0 : Fin 2)) (fun _ => 1) ![-1, 1]
        (fun _ => 1)) := by
      apply Convex.linear_image
      intro x hx y hy a b ha hb hab
      rw [mem_unit_flow_iff] at hx hy ⊢
      refine ⟨?_, fun e => add_nonneg (mul_nonneg ha (hx.2 e)) (mul_nonneg hb (hy.2 e))⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx.1, hy.1, mul_one, hab]
    refine convexHull_min ?_ hconv
    rintro _ ⟨e₀, rfl⟩
    let x₀ : Fin m → ℝ := Pi.single e₀ 1
    refine ⟨x₀, ?_, ?_⟩
    · rw [mem_unit_flow_iff]
      refine ⟨by simp [x₀], fun e => ?_⟩
      by_cases h : e = e₀
      · subst h; simp [x₀]
      · simp [x₀, Pi.single_eq_of_ne h]
    · change ∑ e : Fin m, x₀ e • v e = v e₀
      simp [x₀, Pi.single_apply]

/-! ### Part 2A: Extreme points of `cube d` -/

private lemma binary_sum_lt {d : ℕ} (j : ℕ) (hj : j < 2 ^ d) :
    ∑ i : Fin d, (if j.testBit i.val then (2 : ℕ) ^ i.val else 0) = j := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this
    simp
  | succ d ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : j / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      omega
    have hsub := ih (j / 2) hdiv
    have hshift :
        ∑ x : Fin d, (if j.testBit (x.succ : ℕ) then (2 : ℕ) ^ (x.succ : ℕ) else 0) =
          2 * ∑ x : Fin d, (if (j / 2).testBit x.val then (2 : ℕ) ^ x.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fin.val_succ, Nat.testBit_succ, pow_succ', mul_ite, mul_zero]
    rw [hshift, hsub]
    simp only [Fin.val_zero, pow_zero, Nat.testBit_zero]
    have hmod : (if decide (j % 2 = 1) = true then 1 else 0) = j % 2 := by
      rcases Nat.mod_two_eq_zero_or_one j with h | h <;> simp [h]
    rw [hmod]
    omega

private lemma binary_sum_real {d : ℕ} (j : ℕ) (hj : j < 2 ^ d) :
    ∑ i : Fin d, (2 : ℝ) ^ (i : ℕ) * (if j.testBit i.val then (1 : ℝ) else 0) = (j : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (binary_sum_lt j hj)
  push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hb : j.testBit i.val <;> simp [hb]

private noncomputable def cubeVertex (d : ℕ) (j : Fin (2 ^ d)) : ℝ × (Fin d → ℝ) :=
  let t : ℝ := 1 / (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ)
  (t, fun i => if j.val.testBit i.val then t else 0)

private lemma cubeVertex_mem {d : ℕ} (j : Fin (2 ^ d)) : cubeVertex d j ∈ cube d := by
  have hpos : (0 : ℝ) < (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ) := by
    have : 0 < (2 ^ d) ^ 2 + j.val := by positivity
    exact_mod_cast this
  refine ⟨fun i => ?_, ?_⟩
  · dsimp [cubeVertex]
    by_cases hb : j.val.testBit i.val <;> simp [hb] <;> positivity
  · dsimp [cubeVertex]
    have hsum :
        ∑ i : Fin d, (2 : ℝ) ^ (i : ℕ) *
          (if j.val.testBit i.val then (1 / (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ)) else 0) =
        (j.val : ℝ) * (1 / (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ)) := by
      rw [← binary_sum_real j.val j.isLt, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : j.val.testBit i.val <;> simp [hb]
    rw [hsum]
    have hne : (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ) ≠ 0 := hpos.ne'
    push_cast at hne ⊢
    field_simp [hne]

private lemma cubeVertex_extreme {d : ℕ} (j : Fin (2 ^ d))
    {y₁ y₂ : ℝ × (Fin d → ℝ)} (hy₁ : y₁ ∈ cube d) (hy₂ : y₂ ∈ cube d)
    (hmid : y₁ + y₂ = cubeVertex d j + cubeVertex d j) :
    y₁ = cubeVertex d j := by
  have hcoords : ∀ i : Fin d, y₁.2 i = if j.val.testBit i.val then y₁.1 else 0 := by
    intro i
    have h2 : y₁.2 i + y₂.2 i = (cubeVertex d j).2 i + (cubeVertex d j).2 i := by
      have := congrArg (fun p : ℝ × (Fin d → ℝ) => p.2 i) hmid
      simpa using this
    have h1 : y₁.1 + y₂.1 = (cubeVertex d j).1 + (cubeVertex d j).1 := by
      have := congrArg Prod.fst hmid
      simpa using this
    by_cases hb : j.val.testBit i.val
    · rw [if_pos hb]
      have hcv : (cubeVertex d j).2 i = (cubeVertex d j).1 := by simp [cubeVertex, hb]
      have hle1 := (hy₁.1 i).2
      have hle2 := (hy₂.1 i).2
      linarith
    · rw [if_neg hb]
      have hcv : (cubeVertex d j).2 i = 0 := by simp [cubeVertex, hb]
      have hge1 := (hy₁.1 i).1
      have hge2 := (hy₂.1 i).1
      linarith
  have hsum1 : ∑ i : Fin d, (2 : ℝ) ^ (i : ℕ) * y₁.2 i = (j.val : ℝ) * y₁.1 := by
    rw [← binary_sum_real j.val j.isLt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoords i]
    by_cases hb : j.val.testBit i.val <;> simp [hb]
  have heq := hy₁.2
  rw [hsum1] at heq
  have hpos : (0 : ℝ) < (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ) := by
    have : 0 < (2 ^ d) ^ 2 + j.val := by positivity
    exact_mod_cast this
  have hne : (((2 ^ d) ^ 2 : ℕ) : ℝ) + (j.val : ℝ) ≠ 0 := by
    have : (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ) = (((2 ^ d) ^ 2 : ℕ) : ℝ) + (j.val : ℝ) := by
      push_cast; ring
    rw [← this]; exact hpos.ne'
  have hfst : y₁.1 = (cubeVertex d j).1 := by
    dsimp [cubeVertex]
    have hfac : ((((2 ^ d) ^ 2 : ℕ) : ℝ) + (j.val : ℝ)) * y₁.1 = 1 := by linarith
    push_cast at hne hfac ⊢
    field_simp [hne]
    linarith
  ext
  · exact hfst
  · exact (hcoords _).trans (by simp [cubeVertex, hfst])

/-! ### Part 2B: Lifting extreme points via lexicographic maximization -/

private lemma flow_isCompact {n m : ℕ} (tail head : Fin m → Fin n) (s : Fin n → ℝ)
    (u : Fin m → ℝ) : IsCompact (flow tail head s u) := by
  let B : Matrix (Fin n) (Fin m) ℝ :=
    fun i e => (if i = head e then 1 else 0 : ℝ) - (if i = tail e then 1 else 0)
  have hbox : IsCompact (Set.univ.pi fun e : Fin m => Set.Icc (0 : ℝ) (u e)) :=
    isCompact_univ_pi fun e => isCompact_Icc
  have hclosed : IsClosed {x : Fin m → ℝ | B.mulVec x = s} := by
    have hcont : Continuous (fun x : Fin m → ℝ => B.mulVec x) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_apply e)
    exact isClosed_eq hcont continuous_const
  have heq : flow tail head s u =
      (Set.univ.pi fun e : Fin m => Set.Icc (0 : ℝ) (u e)) ∩ {x : Fin m → ℝ | B.mulVec x = s} := by
    ext x
    simp only [flow, B, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, Set.mem_ofPred_eq, and_comm]
  rw [heq]
  exact hbox.inter_right hclosed

private lemma exists_lex_extreme {m : ℕ} (P : Set (Fin m → ℝ)) (hPc : IsCompact P)
    (hPne : P.Nonempty) :
    ∃ x ∈ P, ∀ δ : Fin m → ℝ, x + δ ∈ P → x - δ ∈ P → δ = 0 := by
  suffices h : ∀ k : ℕ, k ≤ m → ∃ Q : Set (Fin m → ℝ),
      Q ⊆ P ∧ IsCompact Q ∧ Q.Nonempty ∧
      ∀ x ∈ Q, ∀ δ : Fin m → ℝ, x + δ ∈ P → x - δ ∈ P →
        (∀ i : Fin m, i.val < k → δ i = 0) ∧ (x + δ ∈ Q ∧ x - δ ∈ Q) by
    obtain ⟨Q, hQP, _, ⟨x, hxQ⟩, hQ⟩ := h m le_rfl
    refine ⟨x, hQP hxQ, fun δ h1 h2 => funext fun i => (hQ x hxQ δ h1 h2).1 i i.isLt⟩
  intro k hk
  induction k with
  | zero =>
    exact ⟨P, Subset.rfl, hPc, hPne,
      fun _ _ _ h1 h2 => ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), h1, h2⟩⟩
  | succ k ih =>
    obtain ⟨Q, hQP, hQc, hQne, hQ⟩ := ih (Nat.le_of_succ_le hk)
    let idx : Fin m := ⟨k, hk⟩
    obtain ⟨x₀, hx₀Q, hx₀max⟩ := hQc.exists_isMaxOn hQne (continuous_apply idx).continuousOn
    let M := x₀ idx
    let Q' := {x ∈ Q | x idx = M}
    have hQ'Q : Q' ⊆ Q := fun _ hx => hx.1
    have hQ'c : IsCompact Q' := hQc.inter_right (isClosed_eq (continuous_apply idx) continuous_const)
    have hQ'ne : Q'.Nonempty := ⟨x₀, hx₀Q, rfl⟩
    refine ⟨Q', hQ'Q.trans hQP, hQ'c, hQ'ne, fun x hxQ' δ h1 h2 => ?_⟩
    obtain ⟨hprev, h1Q, h2Q⟩ := hQ x hxQ'.1 δ h1 h2
    have hle1 : (x + δ) idx ≤ M := hx₀max h1Q
    have hle2 : (x - δ) idx ≤ M := hx₀max h2Q
    have hxM : x idx = M := hxQ'.2
    have hδk : δ idx = 0 := by
      simp only [Pi.add_apply, Pi.sub_apply, hxM] at hle1 hle2
      linarith
    refine ⟨fun i hi => ?_, ⟨h1Q, by simp [Pi.add_apply, hxM, hδk]⟩,
      ⟨h2Q, by simp [Pi.sub_apply, hxM, hδk]⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact hprev i hlt
    · have : i = idx := Fin.ext heq
      rw [this]
      exact hδk

private lemma exists_extreme_preimage {d n m : ℕ}
    (tail head : Fin m → Fin n) (s : Fin n → ℝ) (u : Fin m → ℝ)
    (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
    (heq : cube d = L '' flow tail head s u) (j : Fin (2 ^ d)) :
    ∃ x ∈ flow tail head s u, L x = cubeVertex d j ∧
      ∀ δ : Fin m → ℝ, x + δ ∈ flow tail head s u → x - δ ∈ flow tail head s u → δ = 0 := by
  let F := flow tail head s u
  let P := F ∩ L ⁻¹' {cubeVertex d j}
  have hPne : P.Nonempty := by
    have hmem : cubeVertex d j ∈ L '' F := heq ▸ cubeVertex_mem j
    obtain ⟨x, hxF, hxL⟩ := hmem
    exact ⟨x, hxF, hxL⟩
  have hPc : IsCompact P := by
    have hLcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
    exact (flow_isCompact tail head s u).inter_right (isClosed_singleton.preimage hLcont)
  obtain ⟨x, hxP, hxext⟩ := exists_lex_extreme P hPc hPne
  refine ⟨x, hxP.1, hxP.2, fun δ h1 h2 => ?_⟩
  have hy1 : L (x + δ) ∈ cube d := heq.symm ▸ ⟨x + δ, h1, rfl⟩
  have hy2 : L (x - δ) ∈ cube d := heq.symm ▸ ⟨x - δ, h2, rfl⟩
  have hmid : L (x + δ) + L (x - δ) = cubeVertex d j + cubeVertex d j := by
    rw [map_add, map_sub, hxP.2]
    abel
  have hL1 : L (x + δ) = cubeVertex d j := cubeVertex_extreme j hy1 hy2 hmid
  have hL2 : L (x - δ) = cubeVertex d j := by
    have hmid' : L (x - δ) + L (x + δ) = cubeVertex d j + cubeVertex d j := by
      rw [add_comm]; exact hmid
    exact cubeVertex_extreme j hy2 hy1 hmid'
  exact hxext δ ⟨h1, hL1⟩ ⟨h2, hL2⟩

/-! ### Part 2C: Forest-cut representation of extreme flows -/

private def incMat {n m : ℕ} (tail head : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  fun i e => (if i = head e then 1 else 0 : ℝ) - (if i = tail e then 1 else 0)

private lemma incMat_mulVec_single {n m : ℕ} (tail head : Fin m → Fin n) (f : Fin m) (i : Fin n) :
    (incMat tail head).mulVec (Pi.single f (1 : ℝ)) i =
      (if i = head f then 1 else 0 : ℝ) - (if i = tail f then 1 else 0) := by
  simp [incMat, Matrix.mulVec, dotProduct, Pi.single_apply]

private lemma free_arcs_acyclic {n m : ℕ} (tail head : Fin m → Fin n)
    (s : Fin n → ℝ) (u : Fin m → ℝ) {x : Fin m → ℝ}
    (hxF : x ∈ flow tail head s u)
    (hxext : ∀ δ : Fin m → ℝ, x + δ ∈ flow tail head s u → x - δ ∈ flow tail head s u → δ = 0)
    (S : Finset (Fin m)) (hS : ∀ e ∈ S, 0 < x e ∧ x e < u e)
    (δ : Fin m → ℝ) (hsupp : ∀ e, e ∉ S → δ e = 0)
    (hker : (incMat tail head).mulVec δ = 0) : δ = 0 := by
  by_contra hne
  have hpos_m : ∃ e ∈ S, δ e ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    funext e
    by_cases he : e ∈ S
    · exact hall e he
    · exact hsupp e he
  have hSne : S.Nonempty := ⟨hpos_m.choose, hpos_m.choose_spec.1⟩
  let ε : ℝ := S.inf' hSne
    fun e => min (x e) (u e - x e) / (|δ e| + 1)
  have hεpos : 0 < ε := by
    refine (Finset.lt_inf'_iff hSne).mpr fun e he => ?_
    have h1 := (hS e he).1
    have h2 := (hS e he).2
    have hnum : 0 < min (x e) (u e - x e) := lt_min h1 (sub_pos.mpr h2)
    have hden : 0 < |δ e| + 1 := by positivity
    exact div_pos hnum hden
  have hbound : ∀ e ∈ S, ε * |δ e| ≤ min (x e) (u e - x e) := by
    intro e he
    have hle : ε ≤ min (x e) (u e - x e) / (|δ e| + 1) := Finset.inf'_le _ he
    have hden : 0 < |δ e| + 1 := by positivity
    have h1 : ε * (|δ e| + 1) ≤ min (x e) (u e - x e) := (le_div_iff₀ hden).mp hle
    nlinarith [abs_nonneg (δ e)]
  have hmem : ∀ c : ℝ, |c| ≤ ε → x + c • δ ∈ flow tail head s u := by
    intro c hc
    refine ⟨?_, fun e => ?_⟩
    · change (incMat tail head).mulVec (x + c • δ) = s
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hker, smul_zero, add_zero]
      exact hxF.1
    · by_cases he : e ∈ S
      · have hb := hbound e he
        have hcab : |c * δ e| ≤ min (x e) (u e - x e) := by
          rw [abs_mul]
          exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans hb
        have h1 : |c * δ e| ≤ x e := hcab.trans (min_le_left _ _)
        have h2 : |c * δ e| ≤ u e - x e := hcab.trans (min_le_right _ _)
        rw [abs_le] at h1 h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by linarith, by linarith⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsupp e he, mul_zero, add_zero]
        exact hxF.2 e
  have hplus : x + ε • δ ∈ flow tail head s u := hmem ε (by rw [abs_of_pos hεpos])
  have hminus : x - ε • δ ∈ flow tail head s u := by
    rw [sub_eq_add_neg, ← neg_smul]
    exact hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  have hzero := hxext (ε • δ) hplus hminus
  have : δ = 0 := by
    funext e
    have := congrFun hzero e
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left hεpos.ne'
  exact hne this

private lemma path_flow_of_reflTransGen {n m : ℕ} (tail head : Fin m → Fin n)
    (T : Finset (Fin m)) (b : Fin n) :
    let adj : Fin n → Fin n → Prop := fun u v =>
      ∃ f ∈ T, (tail f = u ∧ head f = v) ∨ (tail f = v ∧ head f = u)
    ∀ u : Fin n, Relation.ReflTransGen adj b u →
      ∃ δ : Fin m → ℝ, (∀ e, e ∉ T → δ e = 0) ∧
        ∀ i : Fin n, (incMat tail head).mulVec δ i =
          (if i = u then 1 else 0 : ℝ) - (if i = b then 1 else 0) := by
  intro adj u hreach
  induction hreach with
  | refl =>
    refine ⟨0, fun _ _ => rfl, fun i => ?_⟩
    simp [Matrix.mulVec_zero]
  | @tail v w _ hvw ih =>
    obtain ⟨δ, hsupp, hB⟩ := ih
    obtain ⟨f, hfT, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := hvw
    · refine ⟨δ + Pi.single f 1, fun e he => ?_, fun i => ?_⟩
      · have hne : e ≠ f := fun h => he (h ▸ hfT)
        simp [hsupp e he, Pi.single_eq_of_ne hne]
      · rw [Matrix.mulVec_add, Pi.add_apply, hB i, incMat_mulVec_single, ht, hh]
        ring
    · refine ⟨δ - Pi.single f 1, fun e he => ?_, fun i => ?_⟩
      · have hne : e ≠ f := fun h => he (h ▸ hfT)
        simp [hsupp e he, Pi.single_eq_of_ne hne]
      · rw [Matrix.mulVec_sub, Pi.sub_apply, hB i, incMat_mulVec_single, ht, hh]
        ring

private lemma sum_incMat_mulVec {n m : ℕ} (tail head : Fin m → Fin n)
    (C : Finset (Fin n)) (x : Fin m → ℝ) :
    ∑ i ∈ C, (incMat tail head).mulVec x i =
      ∑ f : Fin m, ((if head f ∈ C then 1 else 0 : ℝ) - (if tail f ∈ C then 1 else 0)) * x f := by
  simp only [incMat, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq']

private lemma extreme_flow_coord_repr {n m : ℕ} (tail head : Fin m → Fin n)
    (s : Fin n → ℝ) (u : Fin m → ℝ) {x : Fin m → ℝ}
    (hxF : x ∈ flow tail head s u)
    (hxext : ∀ δ : Fin m → ℝ, x + δ ∈ flow tail head s u → x - δ ∈ flow tail head s u → δ = 0)
    (e₀ : Fin m) :
    ∃ (α : Fin n → ℤ) (γ : Fin m → ℤ),
      (∀ v, |α v| ≤ 1) ∧ (∀ f, |γ f| ≤ 1) ∧
      (∀ v, (∀ f, tail f ≠ v ∧ head f ≠ v) → α v = 0) ∧
      x e₀ = (∑ v : Fin n, (α v : ℝ) * s v) + (∑ f : Fin m, (γ f : ℝ) * u f) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun e => 0 < x e ∧ x e < u e
  have hS : ∀ e ∈ S, 0 < x e ∧ x e < u e := fun e he => (Finset.mem_filter.mp he).2
  by_cases he₀ : e₀ ∈ S
  · let T : Finset (Fin m) := S.erase e₀
    let adj : Fin n → Fin n → Prop := fun a b =>
      ∃ f ∈ T, (tail f = a ∧ head f = b) ∨ (tail f = b ∧ head f = a)
    let C : Finset (Fin n) := Finset.univ.filter fun v => Relation.ReflTransGen adj (head e₀) v
    have hheadC : head e₀ ∈ C := by
      simp [C, Relation.ReflTransGen.refl]
    have htailC : tail e₀ ∉ C := by
      intro hmem
      have hreach : Relation.ReflTransGen adj (head e₀) (tail e₀) :=
        (Finset.mem_filter.mp hmem).2
      obtain ⟨δ, hsupp, hB⟩ := path_flow_of_reflTransGen tail head T (head e₀) (tail e₀) hreach
      let δ' : Fin m → ℝ := δ + Pi.single e₀ 1
      have hsupp' : ∀ e, e ∉ S → δ' e = 0 := by
        intro e he
        have heT : e ∉ T := fun h => he (Finset.mem_of_mem_erase h)
        have hne : e ≠ e₀ := fun h => he (h ▸ he₀)
        simp [δ', hsupp e heT, Pi.single_eq_of_ne hne]
      have hker' : (incMat tail head).mulVec δ' = 0 := by
        funext i
        rw [Matrix.mulVec_add, Pi.add_apply, hB i, incMat_mulVec_single]
        simp only [Pi.zero_apply]
        ring
      have hzero := free_arcs_acyclic tail head s u hxF hxext S hS δ' hsupp' hker'
      have h1 := congrFun hzero e₀
      have he₀T : e₀ ∉ T := Finset.notMem_erase e₀ S
      simp [δ', hsupp e₀ he₀T] at h1
    have hT_same : ∀ f ∈ T, (head f ∈ C ↔ tail f ∈ C) := by
      intro f hf
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Relation.ReflTransGen.tail h ⟨f, hf, Or.inr ⟨rfl, rfl⟩⟩,
             fun h => Relation.ReflTransGen.tail h ⟨f, hf, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hsumC : ∑ v ∈ C, s v =
        ∑ f : Fin m, ((if head f ∈ C then 1 else 0 : ℝ) - (if tail f ∈ C then 1 else 0)) * x f := by
      rw [← sum_incMat_mulVec]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact (congrFun hxF.1 v).symm
    let coeff (f : Fin m) : ℤ := (if head f ∈ C then 1 else 0) - (if tail f ∈ C then 1 else 0)
    have hcoeff_e₀ : coeff e₀ = 1 := by simp [coeff, hheadC, htailC]
    have hcoeff_T : ∀ f ∈ T, coeff f = 0 := by
      intro f hf
      simp only [coeff]
      by_cases h : head f ∈ C
      · have h' := (hT_same f hf).mp h; simp [h, h']
      · have h' : tail f ∉ C := fun ht => h ((hT_same f hf).mpr ht); simp [h, h']
    have hcoeff_abs : ∀ f, |coeff f| ≤ 1 := by
      intro f
      simp only [coeff]
      split_ifs <;> norm_num
    let β (f : Fin m) : ℤ := if x f = u f then 1 else 0
    have hnonS : ∀ f, f ∉ S → x f = (β f : ℝ) * u f := by
      intro f hf
      have hb := hxF.2 f
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hf
      by_cases hu : x f = u f
      · simp [β, hu]
      · have h0 : x f = 0 := by
          rcases hf with hle | hge
          · linarith
          · exact absurd (le_antisymm hb.2 hge) hu
        simp [β, h0]
    let Vact : Finset (Fin n) := Finset.univ.image tail ∪ Finset.univ.image head
    have houtside : ∀ v, v ∉ Vact → s v = 0 := by
      intro v hv
      have h1 : ∀ f : Fin m, tail f ≠ v := fun f hf =>
        hv (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, hf⟩))
      have h2 : ∀ f : Fin m, head f ≠ v := fun f hf =>
        hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, hf⟩))
      have hBv := (congrFun hxF.1 v).symm
      rw [hBv]
      simp [Matrix.mulVec, dotProduct, Ne.symm (h1 _), Ne.symm (h2 _)]
    let α : Fin n → ℤ := fun v => if v ∈ C ∧ v ∈ Vact then 1 else 0
    let γ : Fin m → ℤ := fun f => if f ∈ S then 0 else -coeff f * β f
    refine ⟨α, γ, ?_, ?_, ?_, ?_⟩
    · intro v; dsimp [α]; split_ifs <;> norm_num
    · intro f; dsimp [γ]; split_ifs
      · norm_num
      · dsimp [β]; split_ifs
        · simpa using hcoeff_abs f
        · norm_num
    · intro v hv
      have hnot : v ∉ Vact := by
        simp only [Vact, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          not_or, not_exists]
        exact ⟨fun f => (hv f).1, fun f => (hv f).2⟩
      simp [α, hnot]
    · have hsumα : ∑ v : Fin n, (α v : ℝ) * s v = ∑ v ∈ C, s v := by
        have h1 : ∑ v : Fin n, (α v : ℝ) * s v = ∑ v ∈ C.filter (· ∈ Vact), s v := by
          rw [← Finset.sum_subset (Finset.subset_univ (C.filter (· ∈ Vact)))]
          · refine Finset.sum_congr rfl fun v hv => ?_
            simp only [Finset.mem_filter] at hv
            simp [α, hv.1, hv.2]
          · intro v _ hv
            simp only [Finset.mem_filter, not_and] at hv
            by_cases hC : v ∈ C
            · simp [α, hC, hv hC]
            · simp [α, hC]
        rw [h1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvC hvnot => ?_
        have hnv : v ∉ Vact := by
          intro hvV; exact hvnot (Finset.mem_filter.mpr ⟨hvC, hvV⟩)
        exact houtside v hnv
      rw [hsumα, hsumC]
      have hsplit :
          ∑ f : Fin m, ((if head f ∈ C then 1 else 0 : ℝ) - (if tail f ∈ C then 1 else 0)) * x f =
            x e₀ + ∑ f ∈ Finset.univ.filter (· ∉ S), (coeff f : ℝ) * ((β f : ℝ) * u f) := by
        have hrew : ∀ f : Fin m,
            ((if head f ∈ C then 1 else 0 : ℝ) - (if tail f ∈ C then 1 else 0)) * x f =
              (coeff f : ℝ) * x f := by
          intro f; simp [coeff]
        simp_rw [hrew]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
        congr 1
        · have hSfilt : Finset.univ.filter (· ∈ S) = S := by ext f; simp
          rw [hSfilt, ← Finset.add_sum_erase _ _ he₀]
          have hTzero : ∑ f ∈ S.erase e₀, (coeff f : ℝ) * x f = 0 :=
            Finset.sum_eq_zero fun f hf => by simp [hcoeff_T f hf]
          rw [hTzero, add_zero, hcoeff_e₀]
          simp
        · refine Finset.sum_congr rfl fun f hf => ?_
          rw [hnonS f (Finset.mem_filter.mp hf).2]
      rw [hsplit]
      have hsumγ : ∑ f : Fin m, (γ f : ℝ) * u f =
          -(∑ f ∈ Finset.univ.filter (· ∉ S), (coeff f : ℝ) * ((β f : ℝ) * u f)) := by
        rw [← Finset.sum_neg_distrib]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ S)))]
        · refine Finset.sum_congr rfl fun f hf => ?_
          have hnf : f ∉ S := (Finset.mem_filter.mp hf).2
          simp only [γ, hnf, ↓reduceIte, Int.cast_mul, Int.cast_neg]
          ring
        · intro f _ hf
          have hfS : f ∈ S := by
            by_contra hnf
            exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnf⟩)
          simp [γ, hfS]
      rw [hsumγ]
      ring
  · have hb := hxF.2 e₀
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at he₀
    by_cases hu : x e₀ = u e₀
    · refine ⟨0, Pi.single e₀ 1, fun _ => by simp, fun f => ?_, fun _ _ => rfl, ?_⟩
      · by_cases h : f = e₀
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
      · simp [Pi.single_apply, hu]
    · have h0 : x e₀ = 0 := by
        rcases he₀ with hle | hge
        · linarith
        · exact absurd (le_antisymm hb.2 hge) hu
      refine ⟨0, 0, fun _ => by simp, fun _ => by simp, fun _ _ => rfl, ?_⟩
      simp [h0]

private lemma cube_proj_pm1_matrix {d n m : ℕ}
    (tail head : Fin m → Fin n) (s : Fin n → ℝ) (u : Fin m → ℝ)
    (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
    (heq : cube d = L '' flow tail head s u) :
    ∃ (q : ℕ) (C : Matrix (Fin (2 ^ d)) (Fin q) ℤ) (w : Fin q → ℝ),
      q ≤ 3 * m ^ 2 ∧
      (∀ j k, |C j k| ≤ 1) ∧
      ∀ j : Fin (2 ^ d),
        ∑ k : Fin q, (C j k : ℝ) * w k = 1 / (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ) := by
  classical
  let Vact : Finset (Fin n) := Finset.univ.image tail ∪ Finset.univ.image head
  have hVcard : Vact.card ≤ 2 * m := by
    calc Vact.card ≤ (Finset.univ.image tail).card + (Finset.univ.image head).card :=
          Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin m)).card + (Finset.univ : Finset (Fin m)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * m := by simp [two_mul]
  let ι := Fin m × (↥Vact ⊕ Fin m)
  let q := Fintype.card ι
  have hq : q ≤ 3 * m ^ 2 := by
    dsimp [q, ι]
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    nlinarith
  let eIdx : ι ≃ Fin q := Fintype.equivFin ι
  let ℓ : Fin m → ℝ := fun e => (L (Pi.single e (1 : ℝ))).1
  have hL1 : ∀ x : Fin m → ℝ, (L x).1 = ∑ e : Fin m, ℓ e * x e := by
    intro x
    have hx : x = ∑ e : Fin m, x e • Pi.single e (1 : ℝ) := by
      ext e'; simp [Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [Prod.fst_sum, map_smul, Prod.smul_fst, smul_eq_mul, ℓ]
    refine Finset.sum_congr rfl fun e _ => mul_comm _ _
  let wι : ι → ℝ := fun p => match p.2 with
    | Sum.inl v => ℓ p.1 * s v.val
    | Sum.inr f => ℓ p.1 * u f
  have hrow : ∀ j : Fin (2 ^ d), ∃ c : ι → ℤ, (∀ p, |c p| ≤ 1) ∧
      ∑ p : ι, (c p : ℝ) * wι p = 1 / (((2 ^ d) ^ 2 + j.val : ℕ) : ℝ) := by
    intro j
    obtain ⟨x, hxF, hxL, hxext⟩ := exists_extreme_preimage tail head s u L heq j
    choose α γ hα hγ hα0 hxe using fun e => extreme_flow_coord_repr tail head s u hxF hxext e
    let c : ι → ℤ := fun p => match p.2 with
      | Sum.inl v => α p.1 v.val
      | Sum.inr f => γ p.1 f
    refine ⟨c, fun p => ?_, ?_⟩
    · rcases p with ⟨e, v | f⟩
      · exact hα e v.val
      · exact hγ e f
    · have hsum : ∑ p : ι, (c p : ℝ) * wι p = (L x).1 := by
        rw [hL1, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Fintype.sum_sum_type, hxe e, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_coe_sort Vact (fun v => (α e v : ℝ) * (ℓ e * s v))]
          rw [← Finset.sum_subset (Finset.subset_univ Vact)]
          · refine Finset.sum_congr rfl fun v _ => by ring
          · intro v _ hv
            have hnot : ∀ f : Fin m, tail f ≠ v ∧ head f ≠ v := fun f =>
              ⟨fun ht => hv (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, ht⟩)),
               fun hh => hv (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f, Finset.mem_univ _, hh⟩))⟩
            simp [hα0 e v hnot]
        · refine Finset.sum_congr rfl fun f _ => by ring
      rw [hsum, hxL]
      rfl
  choose cι hcι hsumι using hrow
  refine ⟨q, fun j k => cι j (eIdx.symm k), fun k => wι (eIdx.symm k), hq,
    fun j k => hcι j (eIdx.symm k), fun j => ?_⟩
  rw [← hsumι j]
  exact Fintype.sum_equiv eIdx.symm _ _ fun k => rfl

/-! ### Part 2D: Matrix rank + adjugate common denominator bound -/

private lemma abs_det_le_factorial {r : ℕ} (D : Matrix (Fin r) (Fin r) ℤ)
    (hD : ∀ i j, |D i j| ≤ 1) : |D.det| ≤ (r.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i : Fin r, D (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin r), |Equiv.Perm.sign σ • ∏ i : Fin r, D (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), (1 : ℤ) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
        · rw [h, one_smul, Finset.abs_prod]
          exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hD (σ i) i)
        · rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul, abs_neg,
            Finset.abs_prod]
          exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hD (σ i) i)
    _ = (r.factorial : ℤ) := by
        simp [Fintype.card_perm]

private lemma common_denom_of_pm1_matrix {N q K : ℕ} (hK : 0 < K)
    (C : Matrix (Fin N) (Fin q) ℤ) (w : Fin q → ℝ)
    (hC : ∀ j k, |C j k| ≤ 1)
    (hCw : ∀ j : Fin N, ∑ k : Fin q, (C j k : ℝ) * w k = 1 / ((K + j.val : ℕ) : ℝ)) :
    ∃ (r M : ℕ), r ≤ q ∧ 0 < M ∧ M ≤ r.factorial * (K + N) ^ r ∧
      ∀ j : Fin N, (K + j.val) ∣ M := by
  classical
  let CQ : Matrix (Fin N) (Fin q) ℚ := C.map (Int.cast : ℤ → ℚ)
  -- Pick a maximum-cardinality linearly independent subset of rows of CQ
  let good (I : Finset (Fin N)) : Prop := LinearIndependent ℚ (fun i : I => CQ i.val)
  have hne_good : (Finset.univ.filter good).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, linearIndependent_empty_type⟩⟩
  obtain ⟨I, hIgood, hImax⟩ := Finset.exists_max_image (Finset.univ.filter good) Finset.card hne_good
  have hIlin : LinearIndependent ℚ (fun i : I => CQ i.val) := (Finset.mem_filter.mp hIgood).2
  have hIspan : ∀ j : Fin N, CQ j ∈ Submodule.span ℚ (Set.range fun i : I => CQ i.val) := by
    intro j
    by_cases hj : j ∈ I
    · exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
    · by_contra hnot
      have hlin' : LinearIndependent ℚ (fun i : ↥(insert j I) => CQ i.val) := by
        rw [linearIndependent_iff']
        intro s g hg
        by_cases hjs : (⟨j, Finset.mem_insert_self j I⟩ : ↥(insert j I)) ∈ s
        · have hgj : g ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
            by_contra hne
            apply hnot
            have h1 := hg
            rw [← Finset.add_sum_erase _ _ hjs] at h1
            have h2 : CQ j = -(g ⟨j, Finset.mem_insert_self j I⟩)⁻¹ •
                ∑ x ∈ s.erase ⟨j, Finset.mem_insert_self j I⟩, g x • CQ x.val := by
              have h3 : g ⟨j, Finset.mem_insert_self j I⟩ • CQ j =
                  -(∑ x ∈ s.erase ⟨j, Finset.mem_insert_self j I⟩, g x • CQ x.val) :=
                eq_neg_of_add_eq_zero_left h1
              calc CQ j = (g ⟨j, Finset.mem_insert_self j I⟩)⁻¹ •
                    (g ⟨j, Finset.mem_insert_self j I⟩ • CQ j) := by
                      rw [inv_smul_smul₀ hne]
                _ = -(g ⟨j, Finset.mem_insert_self j I⟩)⁻¹ •
                    ∑ x ∈ s.erase ⟨j, Finset.mem_insert_self j I⟩, g x • CQ x.val := by
                      rw [h3, smul_neg, neg_smul]
            rw [h2]
            refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x hx => ?_)
            have hxne : x.val ≠ j := fun h =>
              (Finset.ne_of_mem_erase hx) (Subtype.ext h)
            have hxI : x.val ∈ I := (Finset.mem_insert.mp x.2).resolve_left hxne
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.val, hxI⟩, rfl⟩)
          rw [← Finset.add_sum_erase _ _ hjs, hgj, zero_smul, zero_add] at hg
          intro x hx
          by_cases hxj : x = ⟨j, Finset.mem_insert_self j I⟩
          · rw [hxj]; exact hgj
          · let s' : Finset I := (s.erase ⟨j, Finset.mem_insert_self j I⟩).attach.image
              fun y => ⟨y.1.val, (Finset.mem_insert.mp y.1.2).resolve_left
                (fun h => (Finset.ne_of_mem_erase y.2) (Subtype.ext h))⟩
            let g' : I → ℚ := fun i => g ⟨i.val, Finset.mem_insert_of_mem i.2⟩
            have hsum' : ∑ i ∈ s', g' i • CQ i.val = 0 := by
              rw [Finset.sum_image]
              · rw [← hg]
                refine Finset.sum_attach _ (fun y => g y • CQ y.val)
              · intro a _ b _ hab
                exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : I → Fin N) hab))
            have hzero' := (linearIndependent_iff'.mp hIlin) s' g' hsum'
            have hxI : x.val ∈ I :=
              (Finset.mem_insert.mp x.2).resolve_left (fun h => hxj (Subtype.ext h))
            have hxmem : (⟨x.val, hxI⟩ : I) ∈ s' := by
              refine Finset.mem_image.mpr
                ⟨⟨x, Finset.mem_erase.mpr ⟨hxj, hx⟩⟩, Finset.mem_attach _ _, rfl⟩
            exact hzero' ⟨x.val, hxI⟩ hxmem
        · let s' : Finset I := s.attach.image
            fun (y : {y : ↥(insert j I) // y ∈ s}) =>
              ⟨y.1.val, (Finset.mem_insert.mp y.1.2).resolve_left
                (fun h => hjs ((Subtype.ext h : y.1 = ⟨j, Finset.mem_insert_self j I⟩) ▸ y.2))⟩
          let g' : I → ℚ := fun i => g ⟨i.val, Finset.mem_insert_of_mem i.2⟩
          have hsum' : ∑ i ∈ s', g' i • CQ i.val = 0 := by
            rw [Finset.sum_image]
            · rw [← hg]
              exact Finset.sum_attach s (fun y => g y • CQ y.val)
            · intro a _ b _ hab
              exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : I → Fin N) hab))
          have hzero' := (linearIndependent_iff'.mp hIlin) s' g' hsum'
          intro x hx
          have hxne : x.val ≠ j := fun h =>
            hjs ((Subtype.ext h : x = ⟨j, Finset.mem_insert_self j I⟩) ▸ hx)
          have hxI : x.val ∈ I := (Finset.mem_insert.mp x.2).resolve_left hxne
          have hxmem : (⟨x.val, hxI⟩ : I) ∈ s' :=
            Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
          exact hzero' ⟨x.val, hxI⟩ hxmem
      have hcard_le := hImax (insert j I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlin'⟩)
      rw [Finset.card_insert_of_notMem hj] at hcard_le
      omega
  let r := I.card
  have hrq : r ≤ q := by
    have hcard := hIlin.fintype_card_le_finrank
    simpa [r] using hcard
  -- Now pick r linearly independent columns of the r x q matrix CI
  let CI : Matrix I (Fin q) ℚ := fun i k => CQ i.val k
  let colVec : Fin q → (I → ℚ) := fun k i => CI i k
  have hCI_col_span : Submodule.span ℚ (Set.range colVec) = ⊤ := by
    have hrange_eq : LinearMap.range (Matrix.mulVecLin CI) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hrank : CI.rank = Fintype.card I := by
        rw [← Matrix.rank_transpose CI]
        have hspan_card : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun i : I => CQ i.val))) =
            Fintype.card I := finrank_span_eq_card hIlin
        have heq_range : LinearMap.range (Matrix.mulVecLin CI.transpose) =
            Submodule.span ℚ (Set.range (fun i : I => CQ i.val)) := by
          ext x
          simp only [LinearMap.mem_range, Matrix.mulVecLin_apply,
            Submodule.mem_span_range_iff_exists_fun]
          constructor
          · rintro ⟨v, rfl⟩
            refine ⟨v, ?_⟩
            ext k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun i _ => by simp [CI, mul_comm]
          · rintro ⟨v, rfl⟩
            refine ⟨v, ?_⟩
            ext k
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
              Matrix.transpose_apply]
            refine Finset.sum_congr rfl fun i _ => by simp [CI, mul_comm]
        rw [Matrix.rank, heq_range, hspan_card]
      rw [← Matrix.rank, hrank, Module.finrank_pi]
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : x ∈ LinearMap.range (Matrix.mulVecLin CI) := by rw [hrange_eq]; trivial
    obtain ⟨v, rfl⟩ := hx
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨v, ?_⟩
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => by simp [colVec, mul_comm]
  -- Extract a basis of I → ℚ from the columns of CI
  obtain ⟨Jset, hJsub, hJspan, hJli⟩ := exists_linearIndependent ℚ (Set.range colVec)
  rw [hCI_col_span] at hJspan
  have hJfin : Jset.Finite := Set.Finite.subset (Set.finite_range _) hJsub
  let Jfin : Finset (I → ℚ) := hJfin.toFinset
  have hJcard : Jfin.card = r := by
    let eJ : Jfin ≃ Jset := Equiv.subtypeEquivRight fun y => hJfin.mem_toFinset
    have hli : LinearIndependent ℚ (fun x : Jfin => (x : I → ℚ)) :=
      hJli.comp eJ eJ.injective
    have hsp : Submodule.span ℚ (Set.range fun x : Jfin => (x : I → ℚ)) = ⊤ := by
      rw [show Set.range (fun x : Jfin => (x : I → ℚ)) = Jset by
        ext y; simp [Jfin]]
      exact hJspan
    have hcard := finrank_span_eq_card hli
    rw [hsp, finrank_top, Module.finrank_pi] at hcard
    simpa [r] using hcard.symm
  have hIcard : Fintype.card I = r := Fintype.card_coe I
  let eRow : Fin r ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  let eColSet : Fin r ≃ Jfin := (Fintype.equivFinOfCardEq (by simpa using hJcard)).symm
  have hJmem : ∀ t : Fin r, ∃ k : Fin q, colVec k = (eColSet t).val := fun t =>
    hJsub (hJfin.mem_toFinset.mp (eColSet t).2)
  choose colIdx hcolIdx using hJmem
  -- Define the r x r integer submatrix D
  let D : Matrix (Fin r) (Fin r) ℤ := fun a b => C (eRow a).val (colIdx b)
  let DQ : Matrix (Fin r) (Fin r) ℚ := D.map (Int.cast : ℤ → ℚ)
  have hDQ_det_ne : DQ.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hcomb : ∑ b : Fin r, v b • (eColSet b).val = 0 := by
      ext i
      have hi := congrFun hv (eRow.symm i)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hcb := congrFun (hcolIdx b) i
      have hDQij : DQ (eRow.symm i) b = (C i.val (colIdx b) : ℚ) := by
        change ((D (eRow.symm i) b : ℤ) : ℚ) = _
        simp [D]
      simp only [colVec, CI, CQ, Matrix.map_apply] at hcb
      rw [hDQij, ← hcb, mul_comm]
    have hli : LinearIndependent ℚ (fun b : Fin r => (eColSet b).val) := by
      let emb : Fin r ↪ Jset :=
        ⟨fun b => ⟨(eColSet b).val, hJfin.mem_toFinset.mp (eColSet b).2⟩,
         fun a b hab => eColSet.injective (Subtype.ext (congrArg (Subtype.val : Jset → (I → ℚ)) hab))⟩
      exact hJli.comp emb emb.injective
    have hzero := Fintype.linearIndependent_iff.mp hli v hcomb
    exact hv_ne (funext hzero)
  have hD_det_ne : D.det ≠ 0 := by
    intro h0
    apply hDQ_det_ne
    have : DQ.det = (D.det : ℚ) := by
      simpa [DQ] using (RingHom.map_det (Int.castRingHom ℚ) D).symm
    rw [this, h0, Int.cast_zero]
  let M : ℕ := D.det.natAbs * ∏ a : Fin r, (K + (eRow a).val.val)
  have hMpos : 0 < M := by
    apply Nat.mul_pos (Int.natAbs_pos.mpr hD_det_ne)
    exact Finset.prod_pos fun a _ => Nat.add_pos_left hK _
  have hMle : M ≤ r.factorial * (K + N) ^ r := by
    have hdet_le : D.det.natAbs ≤ r.factorial := by
      have h1 := abs_det_le_factorial D (fun a b => hC (eRow a).val (colIdx b))
      zify
      exact h1
    have hprod_le : ∏ a : Fin r, (K + (eRow a).val.val) ≤ (K + N) ^ r := by
      calc ∏ a : Fin r, (K + (eRow a).val.val)
          ≤ ∏ _a : Fin r, (K + N) :=
            Finset.prod_le_prod' fun a _ => Nat.add_le_add_left (le_of_lt (eRow a).val.isLt) K
        _ = (K + N) ^ r := by simp
    exact Nat.mul_le_mul hdet_le hprod_le
  refine ⟨r, M, hrq, hMpos, hMle, fun j => ?_⟩
  -- Express row j of CQ as a ℚ-linear combination of the r rows eRow a
  have hjmem := hIspan j
  rw [Submodule.mem_span_range_iff_exists_fun] at hjmem
  obtain ⟨vI, hvI⟩ := hjmem
  let v : Fin r → ℚ := fun a => vI (eRow a)
  have hv_eq : ∀ k : Fin q, ∑ a : Fin r, v a * CQ (eRow a).val k = CQ j k := by
    intro k
    have hk := congrFun hvI k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [← hk]
    exact Fintype.sum_equiv eRow (fun a => v a * CQ (eRow a).val k)
      (fun i => vI i * CQ i.val k) fun a => rfl
  -- Apply to w to relate y j = ∑ a, v a * y (eRow a) in ℝ, hence in ℚ
  have hyR : (1 / ((K + j.val : ℕ) : ℝ)) =
      ∑ a : Fin r, (v a : ℝ) * (1 / ((K + (eRow a).val.val : ℕ) : ℝ)) := by
    rw [← hCw j]
    have h1 : ∀ k : Fin q, (C j k : ℝ) = ∑ a : Fin r, (v a : ℝ) * (C (eRow a).val k : ℝ) := by
      intro k
      have hq' := congrArg (fun x : ℚ => (x : ℝ)) (hv_eq k)
      simp only [CQ, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at hq'
      exact hq'.symm
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hCw (eRow a).val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hyQ : (1 / ((K + j.val : ℕ) : ℚ)) =
      ∑ a : Fin r, v a * (1 / ((K + (eRow a).val.val : ℕ) : ℚ)) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast at hyR ⊢
    exact hyR
  -- Show D.det * v a is an integer using adjugate of D
  have hvecD : Matrix.vecMul v DQ = fun b => (C j (colIdx b) : ℚ) := by
    ext b
    simp only [Matrix.vecMul, dotProduct, DQ, Matrix.map_apply]
    simpa [D, CQ] using hv_eq (colIdx b)
  let zvec : Fin r → ℤ := Matrix.vecMul (fun b => C j (colIdx b)) D.adjugate
  have hdet_v : ∀ a : Fin r, (D.det : ℚ) * v a = (zvec a : ℚ) := by
    intro a
    have hmul := congrArg (fun u => Matrix.vecMul u DQ.adjugate) hvecD
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at hmul
    have ha := congrFun hmul a
    have hdet_map : DQ.det = (D.det : ℚ) := by
      simpa [DQ] using (RingHom.map_det (Int.castRingHom ℚ) D).symm
    have hadj_map : DQ.adjugate = D.adjugate.map (Int.cast : ℤ → ℚ) := by
      simpa [DQ] using (RingHom.map_adjugate (Int.castRingHom ℚ) D).symm
    rw [hdet_map, hadj_map] at ha
    simpa [Pi.smul_apply, smul_eq_mul, zvec, Matrix.vecMul, dotProduct] using ha
  -- Multiply hyQ by D.det * ∏ (K + eRow a)
  let P : ℕ := ∏ a : Fin r, (K + (eRow a).val.val)
  let Z : ℤ := ∑ a : Fin r, zvec a * ((∏ b ∈ Finset.univ.erase a, (K + (eRow b).val.val) : ℕ) : ℤ)
  have hZQ : ((D.det * (P : ℤ) : ℤ) : ℚ) = (Z : ℚ) * ((K + j.val : ℕ) : ℚ) := by
    have hkj : ((K + j.val : ℕ) : ℚ) ≠ 0 := by
      have : 0 < K + j.val := Nat.add_pos_left hK _
      exact_mod_cast this.ne'
    have h1 := congrArg (fun x : ℚ => ((D.det : ℚ) * (P : ℚ)) * x) hyQ
    have hlhs : (D.det : ℚ) * (P : ℚ) * (1 / ((K + j.val : ℕ) : ℚ)) =
        ((D.det * (P : ℤ) : ℤ) : ℚ) / ((K + j.val : ℕ) : ℚ) := by
      simp only [Int.cast_mul, Int.cast_natCast]
      ring
    have hrhs : (D.det : ℚ) * (P : ℚ) *
        ∑ a : Fin r, v a * (1 / ((K + (eRow a).val.val : ℕ) : ℚ)) = (Z : ℚ) := by
      rw [Finset.mul_sum]
      simp only [Z, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hPsplit : P = (K + (eRow a).val.val) *
          ∏ b ∈ Finset.univ.erase a, (K + (eRow b).val.val) :=
        (Finset.mul_prod_erase Finset.univ (fun b : Fin r => K + (eRow b).val.val)
          (Finset.mem_univ a)).symm
      have hka : ((K + (eRow a).val.val : ℕ) : ℚ) ≠ 0 := by
        have : 0 < K + (eRow a).val.val := Nat.add_pos_left hK _
        exact_mod_cast this.ne'
      rw [hPsplit, Nat.cast_mul]
      have hrearr : (D.det : ℚ) *
            (((K + (eRow a).val.val : ℕ) : ℚ) *
              ((∏ b ∈ Finset.univ.erase a, (K + (eRow b).val.val) : ℕ) : ℚ)) *
            (v a * (1 / ((K + (eRow a).val.val : ℕ) : ℚ))) =
          ((D.det : ℚ) * v a) *
            ((∏ b ∈ Finset.univ.erase a, (K + (eRow b).val.val) : ℕ) : ℚ) *
            (((K + (eRow a).val.val : ℕ) : ℚ) / ((K + (eRow a).val.val : ℕ) : ℚ)) := by ring
      rw [hrearr, div_self hka, mul_one, hdet_v a]
    rw [hlhs, hrhs] at h1
    exact (div_eq_iff hkj).mp h1
  have hZint : D.det * (P : ℤ) = Z * ((K + j.val : ℕ) : ℤ) := by
    exact_mod_cast hZQ
  have hdvdZ : ((K + j.val : ℕ) : ℤ) ∣ D.det * (P : ℤ) := ⟨Z, by linarith⟩
  have hdvdN : (K + j.val) ∣ (D.det * (P : ℤ)).natAbs := by
    exact Int.natCast_dvd.mp hdvdZ
  have hPabs : (P : ℤ).natAbs = P := Int.natAbs_natCast P
  rw [Int.natAbs_mul, hPabs] at hdvdN
  exact hdvdN

/-! ### Part 2E: Finite-difference lower bound and final arithmetic contradiction -/

private lemma finite_diff_inv : ∀ (n K : ℕ), 0 < K →
    ∑ j ∈ Finset.range (n + 1),
      ((-1 : ℚ) ^ j * (n.choose j : ℚ) / ((K + j : ℕ) : ℚ)) =
    (n.factorial : ℚ) / (∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ)) := by
  intro n
  induction n with
  | zero =>
    intro K _
    simp
  | succ n ih =>
    intro K hK
    have h1 := ih K hK
    have h2 := ih (K + 1) (Nat.succ_pos K)
    have hdiff :
        ∑ j ∈ Finset.range (n + 1 + 1),
          ((-1 : ℚ) ^ j * ((n + 1).choose j : ℚ) / ((K + j : ℕ) : ℚ)) =
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℚ) ^ j * (n.choose j : ℚ) / ((K + j : ℕ) : ℚ))) -
        (∑ j ∈ Finset.range (n + 1),
          ((-1 : ℚ) ^ j * (n.choose j : ℚ) / (((K + 1) + j : ℕ) : ℚ))) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.add_zero]
      have hsplit :
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * ((n + 1).choose (k + 1) : ℚ) / ((K + (k + 1) : ℕ) : ℚ) =
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) / ((K + (k + 1) : ℕ) : ℚ)) -
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ k * (n.choose k : ℚ) / (((K + 1) + k : ℕ) : ℚ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Nat.choose_succ_succ]
        have hidx : K + (k + 1) = (K + 1) + k := by omega
        rw [hidx]
        push_cast
        rw [pow_succ']
        ring
      rw [hsplit]
      have hshift :
          (∑ k ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ (k + 1) * (n.choose (k + 1) : ℚ) / ((K + (k + 1) : ℕ) : ℚ)) +
            1 / (K : ℚ) =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℚ) ^ j * (n.choose j : ℚ) / ((K + j : ℕ) : ℚ) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
        simp only [Nat.cast_zero, mul_zero, zero_div, add_zero]
        rw [Finset.sum_range_succ']
        simp
      linarith
    rw [hdiff, h1, h2]
    let A : ℚ := ∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ)
    let B : ℚ := ∏ j ∈ Finset.range (n + 1), (((K + 1) + j : ℕ) : ℚ)
    let Cprod : ℚ := ∏ j ∈ Finset.range (n + 1 + 1), ((K + j : ℕ) : ℚ)
    have hneA : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
      have : 0 < K + j := Nat.add_pos_left hK j
      exact_mod_cast this.ne'
    have hneB : B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => by
      have : 0 < (K + 1) + j := Nat.add_pos_left (Nat.succ_pos K) j
      exact_mod_cast this.ne'
    have hP0 : Cprod = A * ((K + (n + 1) : ℕ) : ℚ) := Finset.prod_range_succ _ _
    have hP1 : Cprod = (K : ℚ) * B := by
      dsimp [Cprod, B]
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have : K + (j + 1) = (K + 1) + j := by omega
      rw [this]
    have hKNpos : ((K + (n + 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < K + (n + 1) := Nat.add_pos_left hK _
      exact_mod_cast this.ne'
    have hneC : Cprod ≠ 0 := by rw [hP0]; exact mul_ne_zero hneA hKNpos
    change (n.factorial : ℚ) / A - (n.factorial : ℚ) / B = ((n + 1).factorial : ℚ) / Cprod
    rw [div_sub_div _ _ hneA hneB, div_eq_div_iff (mul_ne_zero hneA hneB) hneC]
    have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkey : ((n.factorial : ℚ) * B - A * (n.factorial : ℚ)) * Cprod =
        (n.factorial : ℚ) * (B * Cprod - A * Cprod) := by ring
    rw [hkey, hfac]
    have hBC : B * Cprod = B * (A * ((K + (n + 1) : ℕ) : ℚ)) := by rw [hP0]
    have hAC : A * Cprod = A * ((K : ℚ) * B) := by rw [hP1]
    rw [hBC, hAC]
    push_cast
    ring

private lemma common_mult_lower_bound {N K M : ℕ} (hN : 0 < N) (hK : 0 < K) (hM : 0 < M)
    (hdvd : ∀ j : Fin N, (K + j.val) ∣ M) :
    K ^ N ≤ (N - 1).factorial * M := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hid := finite_diff_inv n K hK
  have hMmul := congrArg (fun x : ℚ => (M : ℚ) * x) hid
  have hdvd' : ∀ j ∈ Finset.range (n + 1), (K + j) ∣ M := fun j hj =>
    hdvd ⟨j, Finset.mem_range.mp hj⟩
  let Z : ℤ := ∑ j ∈ Finset.range (n + 1),
    (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((M / (K + j) : ℕ) : ℤ)
  have hLHS : (M : ℚ) *
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ j * (n.choose j : ℚ) / ((K + j : ℕ) : ℚ)) = (Z : ℚ) := by
    rw [Finset.mul_sum]
    simp only [Z, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hkj_pos : 0 < K + j := Nat.add_pos_left hK j
    have hkj_ne : ((K + j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hkj_pos.ne'
    have hdiv : ((M / (K + j) : ℕ) : ℚ) * ((K + j : ℕ) : ℚ) = (M : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd' j hj)
    rw [← hdiv]
    field_simp [hkj_ne]
  rw [hLHS] at hMmul
  have hprod_pos : (0 : ℚ) < ∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ) :=
    Finset.prod_pos fun j _ => by exact_mod_cast Nat.add_pos_left hK j
  have hZpos : (0 : ℚ) < (Z : ℚ) := by
    rw [hMmul]
    exact mul_pos (by exact_mod_cast hM)
      (div_pos (by exact_mod_cast Nat.factorial_pos n) hprod_pos)
  have hZge1 : (1 : ℤ) ≤ Z := by
    have : (0 : ℤ) < Z := by exact_mod_cast hZpos
    omega
  have h1le : (1 : ℚ) ≤ (M : ℚ) * ((n.factorial : ℚ) /
      (∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ))) := by
    rw [← hMmul]
    exact_mod_cast hZge1
  have hprod_le : (∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ)) ≤
      (M : ℚ) * (n.factorial : ℚ) := by
    rw [mul_div_assoc', le_div_iff₀ hprod_pos, one_mul] at h1le
    exact h1le
  have hKN_le : (K ^ (n + 1) : ℚ) ≤ ∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ) := by
    calc (K ^ (n + 1) : ℚ) = ∏ _j ∈ Finset.range (n + 1), (K : ℚ) := by simp
      _ ≤ ∏ j ∈ Finset.range (n + 1), ((K + j : ℕ) : ℚ) :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
          exact_mod_cast Nat.le_add_right K j
  have hnat : (K ^ (n + 1) : ℚ) ≤ ((n.factorial * M : ℕ) : ℚ) := by
    push_cast
    linarith [hKN_le, hprod_le]
  have hfin : K ^ (n + 1) ≤ n.factorial * M := by exact_mod_cast hnat
  simpa using hfin

private lemma factorial_le_pow_of_le {a b : ℕ} (hab : a ≤ b) : a.factorial ≤ b ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul hab (ih (Nat.le_of_succ_le hab))

private lemma part2 (d n m : ℕ) (hd : 0 < d) (tail head : Fin m → Fin n)
    (s : Fin n → ℝ) (u : Fin m → ℝ)
    (L : (Fin m → ℝ) →ₗ[ℝ] (ℝ × (Fin d → ℝ)))
    (heq : cube d = L '' flow tail head s u) : 2 ^ d + 1 ≤ 12 * m ^ 2 := by
  let N := 2 ^ d
  let K := N ^ 2
  have hN2 : 2 ≤ N := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    simpa [N] using this
  have hNpos : 0 < N := by omega
  have hKpos : 0 < K := by dsimp [K]; positivity
  obtain ⟨q, C, w, hq, hC, hCw⟩ := cube_proj_pm1_matrix tail head s u L heq
  obtain ⟨r, M, hrq, hMpos, hMle, hdvd⟩ := common_denom_of_pm1_matrix hKpos C w hC hCw
  have hlow := common_mult_lower_bound hNpos hKpos hMpos hdvd
  by_contra hlt
  push Not at hlt
  have h4r : 4 * r ≤ N := by
    have : 4 * r ≤ 4 * q := Nat.mul_le_mul_left 4 hrq
    have : 4 * q ≤ 12 * m ^ 2 := by nlinarith
    omega
  have hrN : r ≤ N := by omega
  have h1 : (N - 1).factorial ≤ N ^ (N - 1) := factorial_le_pow_of_le (Nat.sub_le N 1)
  have h2 : r.factorial ≤ N ^ r := factorial_le_pow_of_le hrN
  have hKN : K + N ≤ N ^ 3 := by
    dsimp [K]
    nlinarith
  have h3 : (K + N) ^ r ≤ (N ^ 3) ^ r := Nat.pow_le_pow_left hKN r
  have hpow3 : (N ^ 3) ^ r = N ^ (3 * r) := by rw [← pow_mul]
  have hupper : (N - 1).factorial * M ≤ N ^ (N - 1 + 4 * r) := by
    calc (N - 1).factorial * M
        ≤ N ^ (N - 1) * (r.factorial * (K + N) ^ r) := Nat.mul_le_mul h1 hMle
      _ ≤ N ^ (N - 1) * (N ^ r * (N ^ 3) ^ r) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h3)
      _ = N ^ (N - 1) * (N ^ r * N ^ (3 * r)) := by rw [hpow3]
      _ = N ^ (N - 1 + 4 * r) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have hexp_lt : N - 1 + 4 * r < 2 * N := by omega
  have hstrict : N ^ (N - 1 + 4 * r) < N ^ (2 * N) :=
    Nat.pow_lt_pow_right hN2 hexp_lt
  have hKN_eq : K ^ N = N ^ (2 * N) := by
    dsimp [K]
    rw [← pow_mul]
  omega

end OMA.Mo60917

theorem OMA.solution : type_of% @OMA.S_mo_60917.main := by
  exact ⟨OMA.Mo60917.part1, OMA.Mo60917.part2⟩
