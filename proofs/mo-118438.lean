import OMAStatements.S_mo_118438

/-!
Disproof of MathOverflow 118438 (`OMA.S_mo_118438.main`).

We take `E` to be the closed subspace of `ℓ^∞(Option ℝ, ℝ)` consisting of bounded functions
`f : Option ℝ → ℝ` that agree with `f none` outside a countable subset of `ℝ`. For every
functional `φ ∈ E'`, a maximal finite packing argument produces a countable set `C_φ ⊆ ℝ`
outside which `φ` vanishes on indicators of countable sets. Setting `u φ := φ p_{C_φ}`, where
`p_C` equals `0` on `some '' C` and `1` elsewhere, gives a bounded linear functional `u ∈ E''`
that is sequentially weak-star continuous (any countable sequence of functionals shares a
countable union of good sets `C`), yet `u (ev (some x)) = 0` for all `x : ℝ` and
`u (ev none) = 1`, which cannot come from evaluation at any `f ∈ E` because `ℝ` is uncountable.
-/

namespace MO118438

open Filter Topology

abbrev LInf : Type := lp (fun _ : Option ℝ => ℝ) ⊤

def supportSet (f : Option ℝ → ℝ) : Set ℝ :=
  {x : ℝ | f (some x) ≠ f none}

def ESub : Submodule ℝ LInf where
  carrier := {f : LInf | (supportSet f).Countable}
  zero_mem' := by
    simp [supportSet]
  add_mem' {f g} hf hg := by
    refine (hf.union hg).mono ?_
    intro x hx
    simp only [supportSet, Set.mem_ofPred_eq, lp.coeFn_add, Pi.add_apply, ne_eq] at hx
    simp only [Set.mem_union, supportSet, Set.mem_ofPred_eq, ne_eq]
    by_contra h
    push Not at h
    exact hx (by simp [h.1, h.2])
  smul_mem' c {f} hf := by
    refine hf.mono ?_
    intro x hx
    simp only [supportSet, Set.mem_ofPred_eq, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ne_eq]
      at hx ⊢
    intro h
    exact hx (by simp [h])

abbrev E : Type := ↥ESub

lemma closed_ESub : IsClosed (ESub : Set LInf) := by
  rw [← closure_subset_iff_isClosed]
  intro f hf
  rw [Metric.mem_closure_iff] at hf
  choose g hg_mem hg_dist using fun n : ℕ => hf (1 / ((n : ℝ) + 1)) (by positivity)
  refine (Set.countable_iUnion fun n => hg_mem n).mono ?_
  intro x hx
  simp only [Set.mem_iUnion, supportSet, Set.mem_ofPred_eq, ne_eq] at hx ⊢
  by_contra h_all
  push Not at h_all
  apply hx
  apply sub_eq_zero.mp
  by_contra hne
  have hpos : 0 < |f (some x) - f none| / 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have h1 : |f (some x) - g n (some x)| ≤ dist f (g n) := by
    simpa [dist_eq_norm, lp.coeFn_sub, Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (f - g n) (some x)
  have h2 : |g n none - f none| ≤ dist f (g n) := by
    simpa [dist_eq_norm, lp.coeFn_sub, abs_sub_comm, Real.norm_eq_abs] using
      lp.norm_apply_le_norm ENNReal.top_ne_zero (f - g n) none
  have hle : |f (some x) - f none| ≤ |f (some x) - g n (some x)| + |g n none - f none| := by
    calc |f (some x) - f none|
        = |(f (some x) - g n (some x)) + (g n none - f none)| := by
            rw [h_all n]
            ring_nf
      _ ≤ _ := abs_add_le _ _
  linarith [hg_dist n]

noncomputable def mkE (g : Option ℝ → ℝ) (hb : ∀ z, |g z| ≤ 1)
    (hc : (supportSet g).Countable) : E :=
  ⟨⟨g, memℓp_infty ⟨1, by rintro _ ⟨z, rfl⟩; simpa using hb z⟩⟩, hc⟩

lemma norm_mkE_le (g : Option ℝ → ℝ) (hb : ∀ z, |g z| ≤ 1)
    (hc : (supportSet g).Countable) : ‖mkE g hb hc‖ ≤ 1 := by
  change ‖(mkE g hb hc : LInf)‖ ≤ 1
  exact lp.norm_le_of_forall_le zero_le_one (fun z => by simpa [mkE] using hb z)

noncomputable def indFun (B : Set ℝ) : Option ℝ → ℝ
  | some x => by classical exact if x ∈ B then 1 else 0
  | none => 0

lemma indFun_abs_le (B : Set ℝ) (z : Option ℝ) : |indFun B z| ≤ 1 := by
  cases z with
  | none => simp [indFun]
  | some x =>
      simp only [indFun]
      split_ifs <;> norm_num

lemma supportSet_indFun (B : Set ℝ) : supportSet (indFun B) = B := by
  ext x
  simp [supportSet, indFun]

noncomputable def ind (B : Set ℝ) (hB : B.Countable) : E :=
  mkE (indFun B) (indFun_abs_le B) (by simpa [supportSet_indFun] using hB)

noncomputable def pFun (C : Set ℝ) : Option ℝ → ℝ
  | some x => by classical exact if x ∈ C then 0 else 1
  | none => 1

lemma pFun_abs_le (C : Set ℝ) (z : Option ℝ) : |pFun C z| ≤ 1 := by
  cases z with
  | none => simp [pFun]
  | some x =>
      simp only [pFun]
      split_ifs <;> norm_num

lemma supportSet_pFun (C : Set ℝ) : supportSet (pFun C) = C := by
  ext x
  simp [supportSet, pFun]

noncomputable def pVec (C : Set ℝ) (hC : C.Countable) : E :=
  mkE (pFun C) (pFun_abs_le C) (by simpa [supportSet_pFun] using hC)

lemma pVec_sub_pVec {A C : Set ℝ} (hA : A.Countable) (hC : C.Countable) (hAC : A ⊆ C) :
    pVec A hA - pVec C hC = ind (C \ A) (hC.mono Set.sdiff_subset) := by
  ext z
  cases z with
  | none =>
      change pFun A none - pFun C none = indFun (C \ A) none
      simp [pFun, indFun]
  | some x =>
      change pFun A (some x) - pFun C (some x) = indFun (C \ A) (some x)
      simp only [pFun, indFun, Set.mem_sdiff]
      by_cases hxA : x ∈ A
      · have hxC : x ∈ C := hAC hxA
        simp [hxA, hxC]
      · by_cases hxC : x ∈ C <;> simp [hxA, hxC]

lemma finite_disjoint_bound (φ : E →L[ℝ] ℝ) (k m : ℕ)
    (B : Fin m → Set ℝ) (hB : ∀ i, (B i).Countable)
    (hdisj : Pairwise fun i j => Disjoint (B i) (B j))
    (hlarge : ∀ i, 1 / ((k : ℝ) + 1) ≤ |φ (ind (B i) (hB i))|) :
    (m : ℝ) ≤ ‖φ‖ * ((k : ℝ) + 1) := by
  classical
  let sgn : Fin m → ℝ := fun i => if 0 ≤ φ (ind (B i) (hB i)) then 1 else -1
  let v : E := ∑ i : Fin m, sgn i • ind (B i) (hB i)
  have hv_le : ‖v‖ ≤ 1 := by
    change ‖(v : LInf)‖ ≤ 1
    refine lp.norm_le_of_forall_le zero_le_one fun z => ?_
    have hz : (v : LInf) z = ∑ i : Fin m, sgn i * indFun (B i) z := by
      simp only [v, Submodule.coe_sum, SetLike.val_smul, lp.coeFn_sum, lp.coeFn_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [Real.norm_eq_abs, hz]
    cases z with
    | none => simp [indFun]
    | some x =>
        by_cases hex : ∃ i₀ : Fin m, x ∈ B i₀
        · obtain ⟨i₀, hi₀⟩ := hex
          have hsum : (∑ i : Fin m, sgn i * indFun (B i) (some x)) = sgn i₀ := by
            rw [Finset.sum_eq_single i₀]
            · simp [indFun, hi₀]
            · intro i _ hne
              have hnot : x ∉ B i := fun hmem =>
                Set.disjoint_left.mp (hdisj hne) hmem hi₀
              simp [indFun, hnot]
            · intro hi_mem
              exact (hi_mem (Finset.mem_univ i₀)).elim
          rw [hsum]
          by_cases hs : 0 ≤ φ (ind (B i₀) (hB i₀))
          · have hval : sgn i₀ = 1 := if_pos hs
            rw [hval]
            norm_num
          · have hval : sgn i₀ = -1 := if_neg hs
            rw [hval]
            norm_num
        · push Not at hex
          have hsum : (∑ i : Fin m, sgn i * indFun (B i) (some x)) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [indFun, hex i]
          rw [hsum]
          norm_num
  have hsum_ge : (m : ℝ) / ((k : ℝ) + 1) ≤ φ v := by
    have hφv : φ v = ∑ i : Fin m, |φ (ind (B i) (hB i))| := by
      simp only [v, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : 0 ≤ φ (ind (B i) (hB i))
      · have hs : sgn i = 1 := if_pos h
        rw [hs, one_mul, abs_of_nonneg h]
      · have hs : sgn i = -1 := if_neg h
        rw [hs, neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    rw [hφv]
    calc (m : ℝ) / ((k : ℝ) + 1)
        = ∑ _i : Fin m, (1 / ((k : ℝ) + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ i : Fin m, |φ (ind (B i) (hB i))| := Finset.sum_le_sum fun i _ => hlarge i
  have hle_norm : φ v ≤ ‖φ‖ := by
    calc φ v ≤ |φ v| := le_abs_self _
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ ≤ ‖φ‖ * 1 := by gcongr
      _ = ‖φ‖ := mul_one _
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  exact (div_le_iff₀ hk_pos).mp (hsum_ge.trans hle_norm)

lemma exists_goodSet_step (φ : E →L[ℝ] ℝ) (k : ℕ) :
    ∃ C : Set ℝ, C.Countable ∧
      ∀ (A : Set ℝ) (hA : A.Countable), Disjoint A C →
        |φ (ind A hA)| < 1 / ((k : ℝ) + 1) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ (B : Fin m → Set ℝ) (hB : ∀ i, (B i).Countable),
      (Pairwise fun i j => Disjoint (B i) (B j)) ∧
        ∀ i, 1 / ((k : ℝ) + 1) ≤ |φ (ind (B i) (hB i))|
  let M : ℕ := Nat.floor (‖φ‖ * ((k : ℝ) + 1))
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let mMax : ℕ := Nat.findGreatest P M
  have hmMax : P mMax := Nat.findGreatest_spec (P := P) (Nat.zero_le M) hP0
  have hnot : ¬ P (mMax + 1) := by
    rintro ⟨B, hB, hdisj, hlarge⟩
    have hbound : ((mMax + 1 : ℕ) : ℝ) ≤ ‖φ‖ * ((k : ℝ) + 1) :=
      finite_disjoint_bound φ k (mMax + 1) B hB hdisj hlarge
    have hleM : mMax + 1 ≤ M := Nat.le_floor hbound
    exact Nat.lt_irrefl mMax (Nat.le_findGreatest hleM ⟨B, hB, hdisj, hlarge⟩)
  obtain ⟨B, hB, hdisj, hlarge⟩ := hmMax
  refine ⟨⋃ i : Fin mMax, B i, Set.countable_iUnion hB, fun A hA hdisjA => ?_⟩
  by_contra hle
  push Not at hle
  apply hnot
  let B' : Fin (mMax + 1) → Set ℝ := Fin.snoc B A
  have hB' : ∀ i, (B' i).Countable := by
    refine Fin.lastCases ?_ ?_
    · simpa [B'] using hA
    · intro i
      simpa [B'] using hB i
  have eq_cast_or_last : ∀ i : Fin (mMax + 1),
      (∃ i' : Fin mMax, i = i'.castSucc) ∨ i = Fin.last mMax := fun i =>
    if h : i.val < mMax then Or.inl ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    else Or.inr (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp i.isLt) (not_lt.mp h)))
  have hdisj' : Pairwise fun i j => Disjoint (B' i) (B' j) := by
    intro i j hij
    rcases eq_cast_or_last i with ⟨i', rfl⟩ | rfl <;>
      rcases eq_cast_or_last j with ⟨j', rfl⟩ | rfl
    · have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
      simp only [B', Fin.snoc_castSucc]
      exact hdisj hij'
    · simp only [B', Fin.snoc_castSucc, Fin.snoc_last]
      exact (hdisjA.mono_right (Set.subset_iUnion B i')).symm
    · simp only [B', Fin.snoc_last, Fin.snoc_castSucc]
      exact hdisjA.mono_right (Set.subset_iUnion B j')
    · exact (hij rfl).elim
  have hlarge' : ∀ i, 1 / ((k : ℝ) + 1) ≤ |φ (ind (B' i) (hB' i))| := by
    refine Fin.lastCases ?_ ?_
    · simpa [B'] using hle
    · intro i
      simpa [B'] using hlarge i
  exact ⟨B', hB', hdisj', hlarge'⟩

lemma exists_goodSet (φ : E →L[ℝ] ℝ) :
    ∃ C : Set ℝ, C.Countable ∧
      ∀ (A : Set ℝ) (hA : A.Countable), Disjoint A C → φ (ind A hA) = 0 := by
  choose C hC_cnt hC_lt using fun k : ℕ => exists_goodSet_step φ k
  refine ⟨⋃ k : ℕ, C k, Set.countable_iUnion hC_cnt, fun A hA hdisj => ?_⟩
  by_contra hne
  have hpos : 0 < |φ (ind A hA)| := abs_pos.mpr hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  have hlt := hC_lt k A hA (hdisj.mono_right (Set.subset_iUnion C k))
  linarith

noncomputable def goodSet (φ : E →L[ℝ] ℝ) : Set ℝ :=
  (exists_goodSet φ).choose

lemma goodSet_countable (φ : E →L[ℝ] ℝ) : (goodSet φ).Countable :=
  (exists_goodSet φ).choose_spec.1

lemma goodSet_vanish (φ : E →L[ℝ] ℝ) (A : Set ℝ) (hA : A.Countable)
    (hdisj : Disjoint A (goodSet φ)) : φ (ind A hA) = 0 :=
  (exists_goodSet φ).choose_spec.2 A hA hdisj

lemma eval_pVec_eq (φ : E →L[ℝ] ℝ) {C : Set ℝ} (hC : C.Countable) (hsub : goodSet φ ⊆ C) :
    φ (pVec C hC) = φ (pVec (goodSet φ) (goodSet_countable φ)) := by
  have hdiff := congrArg φ (pVec_sub_pVec (goodSet_countable φ) hC hsub)
  rw [map_sub, goodSet_vanish φ (C \ goodSet φ) (hC.mono Set.sdiff_subset)
    disjoint_sdiff_self_left, sub_eq_zero] at hdiff
  exact hdiff.symm

noncomputable def uLin : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ where
  toFun φ := φ (pVec (goodSet φ) (goodSet_countable φ))
  map_add' φ ψ := by
    let C := goodSet (φ + ψ) ∪ goodSet φ ∪ goodSet ψ
    have hC : C.Countable :=
      ((goodSet_countable (φ + ψ)).union (goodSet_countable φ)).union (goodSet_countable ψ)
    rw [← eval_pVec_eq (φ + ψ) hC (Set.subset_union_left.trans Set.subset_union_left),
        ← eval_pVec_eq φ hC (Set.subset_union_right.trans Set.subset_union_left),
        ← eval_pVec_eq ψ hC Set.subset_union_right]
    rfl
  map_smul' c φ := by
    let C := goodSet (c • φ) ∪ goodSet φ
    have hC : C.Countable := (goodSet_countable (c • φ)).union (goodSet_countable φ)
    rw [← eval_pVec_eq (c • φ) hC Set.subset_union_left,
        ← eval_pVec_eq φ hC Set.subset_union_right]
    rfl

noncomputable def u : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  { uLin with
    cont := AddMonoidHomClass.continuous_of_bound uLin 1 fun φ => by
      change |φ (pVec (goodSet φ) (goodSet_countable φ))| ≤ 1 * ‖φ‖
      calc |φ (pVec (goodSet φ) (goodSet_countable φ))|
          ≤ ‖φ‖ * ‖pVec (goodSet φ) (goodSet_countable φ)‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * 1 := by gcongr; exact norm_mkE_le _ _ _
        _ = 1 * ‖φ‖ := by ring }

lemma u_apply (φ : E →L[ℝ] ℝ) : u φ = φ (pVec (goodSet φ) (goodSet_countable φ)) := rfl

lemma u_seq_weakStar (φ : ℕ → (E →L[ℝ] ℝ)) (φ₀ : E →L[ℝ] ℝ)
    (hconv : ∀ x : E, Tendsto (fun n => φ n x) atTop (𝓝 (φ₀ x))) :
    Tendsto (fun n => u (φ n)) atTop (𝓝 (u φ₀)) := by
  let C := goodSet φ₀ ∪ ⋃ n : ℕ, goodSet (φ n)
  have hC : C.Countable :=
    (goodSet_countable φ₀).union (Set.countable_iUnion fun n => goodSet_countable (φ n))
  have h0 : u φ₀ = φ₀ (pVec C hC) :=
    (u_apply φ₀).trans (eval_pVec_eq φ₀ hC Set.subset_union_left).symm
  have hn : ∀ n : ℕ, u (φ n) = φ n (pVec C hC) := fun n =>
    (u_apply (φ n)).trans
      (eval_pVec_eq (φ n) hC
        ((Set.subset_iUnion (fun k => goodSet (φ k)) n).trans Set.subset_union_right)).symm
  simp_rw [h0, hn]
  exact hconv (pVec C hC)

noncomputable def ev (z : Option ℝ) : E →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : Option ℝ => ℝ) ⊤ z).comp ESub.subtypeL

lemma u_ev_some (x : ℝ) : u (ev (some x)) = 0 := by
  let C := goodSet (ev (some x)) ∪ {x}
  have hC : C.Countable := (goodSet_countable (ev (some x))).union (Set.countable_singleton x)
  rw [u_apply, ← eval_pVec_eq (ev (some x)) hC Set.subset_union_left]
  change pFun C (some x) = 0
  have hx : x ∈ C := Set.subset_union_right (Set.mem_singleton x)
  simp [pFun, hx]

lemma u_ev_none : u (ev none) = 1 := by
  rw [u_apply]
  change pFun (goodSet (ev none)) none = 1
  simp [pFun]

end MO118438

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_118438.main) := by
  intro h
  obtain ⟨f, hf⟩ :=
    @h MO118438.E inferInstance inferInstance MO118438.closed_ESub.completeSpace_coe
      MO118438.u MO118438.u_seq_weakStar
  have h_univ : (Set.univ : Set ℝ) ⊆ MO118438.supportSet (f : MO118438.LInf) := by
    intro x _
    have h1 : (f : MO118438.LInf) (some x) = 0 := by
      change MO118438.ev (some x) f = 0
      rw [← hf, MO118438.u_ev_some]
    have h2 : (f : MO118438.LInf) none = 1 := by
      change MO118438.ev none f = 1
      rw [← hf, MO118438.u_ev_none]
    simp [MO118438.supportSet, h1, h2]
  exact Set.not_countable_univ (f.2.mono h_univ)
