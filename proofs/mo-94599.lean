import OMAStatements.S_mo_94599

namespace OMA.EllipticLayer

open OMA.S_mo_94599 Set Bornology Real
open scoped Laplacian ContDiff

private lemma adaptive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} {F G : ℝ → ℝ → ℝ} {u v : E → ℝ}
    (dom : Domain Ω) (sol : Solves Ω F G u v) {C : ℝ} (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ Bound Ω u v ε C := by
  obtain ⟨_,_,hb⟩ := dom
  obtain ⟨_,_,hu,hv,hbd,pos⟩ := sol
  let K := {x ∈ closure Ω | C ≤ v x}
  have hK : IsCompact K := hb.isCompact_closure.of_isClosed_subset
    (isClosed_closure.isClosed_le continuousOn_const hv) (fun _ hx => hx.1)
  have inside : K ⊆ Ω := by
    intro x hx
    by_contra ho
    have hfront : x ∈ frontier Ω := ⟨hx.1,fun h => ho (interior_subset h)⟩
    have hv0 := (hbd x hfront).2
    have := hx.2
    linarith
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne (hu.mono fun _ hx => hx.1)
    refine ⟨u p,(pos p (inside hp)).1,fun x hx hx' => ?_⟩
    by_contra! hhigh
    exact hx'.not_ge (hmin ⟨subset_closure hx,hhigh.le⟩)
  · refine ⟨1,by norm_num,fun x hx _ => ?_⟩
    by_contra! hhigh
    exact hne ⟨x,subset_closure hx,hhigh.le⟩

private lemma sine_lap (x : ℝ) : -(Δ sin) x = sin x := by
  simp [InnerProductSpace.laplacian_eq_iteratedDeriv_real,iteratedDeriv_succ,Real.deriv_sin,Real.deriv_cos]

private lemma interval_sol {M : ℝ} (hm : 0 < M) :
    Solves (Ioo 0 π) (fun x _ => x) (fun _ y => y) sin (fun x => M*sin x) := by
  have sm : ContDiff ℝ ∞ (fun x => M*sin x) := contDiff_const.mul contDiff_sin
  refine ⟨contDiff_sin.contDiffOn,sm.contDiffOn,continuous_sin.continuousOn,sm.continuous.continuousOn,?_,?_⟩
  · rw [frontier_Ioo pi_pos]
    intro x hx
    rcases hx with h | h
    · subst x
      simp
    · rcases h with rfl
      simp
  · intro x hx
    have hs := sin_pos_of_mem_Ioo hx
    refine ⟨hs,mul_pos hm hs,sine_lap x,?_⟩
    change -(Δ (M • sin)) x = M * sin x
    rw [InnerProductSpace.laplacian_smul M (contDiff_sin (n:=2)).contDiffAt]
    have := sine_lap x
    simp only [smul_eq_mul]
    rw [← mul_neg, this]

end OMA.EllipticLayer

open Set Real OMA.S_mo_94599 OMA.EllipticLayer in
theorem OMA.solution : type_of% @OMA.S_mo_94599.main := by
  refine ⟨fun _ _ _ _ _ _ _ dom _ _ h _ hC => adaptive dom h hC,?_⟩
  intro h
  have dom : Domain (Ioo (0:ℝ) π) := ⟨isOpen_Ioo,isConnected_Ioo pi_pos,(isCompact_Icc (a:=0) (b:=π)).isBounded.subset Ioo_subset_Icc_self⟩
  obtain ⟨C,ε,hC,hε,hB⟩ := h ℝ (Ioo 0 π) (fun x _ => x) (fun _ y => y) dom
  let x := min (ε/2) (π/2)
  have x₀ : 0 < x := lt_min (by linarith) (half_pos pi_pos)
  have xπ : x < π := lt_of_le_of_lt (min_le_right _ _) (by linarith [pi_pos])
  have xs : 0 < sin x := sin_pos_of_mem_Ioo ⟨x₀,xπ⟩
  have xε : sin x < ε := (sin_le x₀.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let M := (C+1)/sin x
  have hm : 0 < M := div_pos (by linarith) xs
  have bad := hB sin (fun z => M*sin z) (interval_sol hm) x ⟨x₀,xπ⟩ xε
  dsimp [M] at bad
  rw [div_mul_cancel₀ _ xs.ne'] at bad
  linarith
