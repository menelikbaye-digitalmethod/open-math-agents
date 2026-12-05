import OMAStatements.S_mo_506174

open scoped ContDiff

private theorem independent_bumps (m L : ℕ) : ∃ φ : ℝ → ℝ,
    (∀ j : Fin m, ∀ k : Fin L,
      ContDiff ℝ ∞ (fun x : ℝ => φ (2 ^ (j : ℕ) * x - (k : ℝ))) ∧
      HasCompactSupport (fun x : ℝ => φ (2 ^ (j : ℕ) * x - (k : ℝ)))) ∧
    LinearIndependent ℝ (fun p : Fin m × Fin L => fun x : ℝ =>
      φ (2 ^ (p.1 : ℕ) * x - (p.2 : ℝ))) := by
  classical
  let c : ℝ := L + 2
  let φ : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨φ, ?_, ?_⟩
  · intro j k
    have hpow : (2 : ℝ) ^ (j : ℕ) ≠ 0 := by positivity
    let E : ℝ ≃ₜ ℝ := {
      toFun := fun x => 2 ^ (j : ℕ) * x - (k : ℝ)
      invFun := fun y => (y + k) / 2 ^ (j : ℕ)
      left_inv := by intro x; field_simp; ring
      right_inv := by intro y; field_simp; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
    exact ⟨φ.contDiff.comp (by fun_prop), φ.hasCompactSupport.comp_homeomorph E⟩
  · rw [Fintype.linearIndependent_iff]
    intro g h i
    let x : ℝ := (c + i.2) / 2 ^ (i.1 : ℕ)
    have hc : (0 : ℝ) ≤ c := by dsimp [c]; positivity
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have heq : (2 : ℝ) ^ (i.1 : ℕ) * x = c + i.2 := by
      dsimp [x]; field_simp
    have hone : φ (2 ^ (i.1 : ℕ) * x - (i.2 : ℝ)) = 1 := by
      rw [heq, add_sub_cancel_right]
      apply φ.one_of_mem_closedBall
      simpa only [Metric.mem_closedBall, dist_self] using φ.rIn_pos.le
    have hzero (p : Fin m × Fin L) (hp : p ≠ i) :
        φ (2 ^ (p.1 : ℕ) * x - (p.2 : ℝ)) = 0 := by
      apply φ.zero_of_le_dist
      change (1 / 2 : ℝ) ≤ dist _ c
      rw [Real.dist_eq, le_abs]
      rcases lt_trichotomy (p.1 : ℕ) (i.1 : ℕ) with hlt | he | hgt
      · right
        have hpow : (2 : ℝ) ^ ((p.1 : ℕ) + 1) ≤ 2 ^ (i.1 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hlt
        rw [pow_succ] at hpow
        have hh := mul_le_mul_of_nonneg_right hpow hx
        rw [heq] at hh
        have hi : (i.2 : ℝ) ≤ L := by exact_mod_cast i.2.isLt.le
        have hp' : (0 : ℝ) ≤ p.2 := by positivity
        dsimp [c] at *
        linarith
      · have hji : p.1 = i.1 := Fin.ext he
        have hn : (p.2 : ℕ) ≠ (i.2 : ℕ) := fun h => hp (Prod.ext hji (Fin.ext h))
        rw [hji, heq]
        rcases lt_or_gt_of_ne hn with h | h
        · left
          have hh : (p.2 : ℝ) + 1 ≤ i.2 := by exact_mod_cast h
          linarith
        · right
          have hh : (i.2 : ℝ) + 1 ≤ p.2 := by exact_mod_cast h
          linarith
      · left
        have hpow : (2 : ℝ) ^ ((i.1 : ℕ) + 1) ≤ 2 ^ (p.1 : ℕ) :=
          pow_le_pow_right₀ (by norm_num) hgt
        rw [pow_succ] at hpow
        have hh := mul_le_mul_of_nonneg_right hpow hx
        rw [mul_right_comm, heq] at hh
        have hi : (p.2 : ℝ) ≤ L := by exact_mod_cast p.2.isLt.le
        have hp' : (0 : ℝ) ≤ i.2 := by positivity
        dsimp [c] at *
        linarith
    have hv := congrFun h x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
    rw [Finset.sum_eq_single i, hone, mul_one] at hv
    · exact hv
    · intro b _ hbi
      rw [hzero b hbi, mul_zero]
    · simp

private theorem impossible_bound (m L : ℕ) (φ : ℝ → ℝ) (c : ℝ)
    (hbound : OMA.S_mo_506174.expansionBound ℝ 1 (1/2) c)
    (hphi : ∀ j : Fin m, ∀ k : Fin L,
      ContDiff ℝ ∞ (fun x : ℝ => φ (2^(j:ℕ)*x-(k:ℝ))) ∧
        HasCompactSupport (fun x : ℝ => φ (2^(j:ℕ)*x-(k:ℝ))))
    (hind : LinearIndependent ℝ (fun p : Fin m × Fin L => fun x : ℝ =>
      φ (2^(p.1:ℕ)*x-(p.2:ℝ)))) :
    (1+c) * (m * L : ℕ) ≤ (m*(L+2^m)+L : ℕ) := by
  classical
  let f (j k : ℕ) (x : ℝ) := φ ((2:ℝ)^j*x-k)
  let e : Fin (m*L) ≃ Fin m × Fin L := finProdFinEquiv.symm
  let F (i : Fin (m*L)) := f (e i).1 (e i).2
  let G : (Fin m × Fin (L+2^m) ⊕ Fin L) → ℝ → ℝ := Sum.elim
    (fun p => f p.1 p.2) (fun k x => f 0 k ((1/2)*x))
  let W := Submodule.span ℝ (Set.range G)
  have orig (i : Fin (m*L)) : F i ∈ W := by
    apply Submodule.subset_span; exact ⟨.inl ((e i).1,⟨(e i).2,lt_of_lt_of_le (e i).2.isLt (Nat.le_add_right _ _)⟩),rfl⟩
  have trans (i : Fin (m*L)) : (fun x => F i (x-1)) ∈ W := by
    let j := (e i).1
    let k := (e i).2
    have hp : 2^(j:ℕ) ≤ 2^m := Nat.pow_le_pow_right (by decide) j.isLt.le
    have hk := k.isLt
    apply Submodule.subset_span
    refine ⟨.inl (j,⟨(k:ℕ)+2^(j:ℕ),by omega⟩),?_⟩
    funext x
    change φ ((2:ℝ)^(j:ℕ)*x-((k:ℕ)+2^(j:ℕ):ℕ)) = φ ((2:ℝ)^(j:ℕ)*(x-1)-(k:ℕ))
    push_cast; congr 1; ring
  have dil (i : Fin (m*L)) : (fun x => F i ((1/2)*x)) ∈ W := by
    let j := (e i).1
    let k := (e i).2
    apply Submodule.subset_span
    change ∃ z, G z = fun x => f (j:ℕ) (k:ℕ) ((1/2)*x)
    cases hj : (j:ℕ) with
    | zero => exact ⟨.inr k,rfl⟩
    | succ z =>
      have hz := j.isLt
      refine ⟨.inl (⟨z,by omega⟩,⟨k,lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩),?_⟩
      funext x
      change φ ((2:ℝ)^z*x-(k:ℕ)) = φ ((2:ℝ)^(z+1)*((1/2)*x)-(k:ℕ))
      rw [pow_succ]; congr 1; ring
  have hsub := sup_le (sup_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr orig))
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr trans)))
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr dil))
  letI : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range G)
  have hdim := Submodule.finrank_mono hsub
  have hcard := finrank_range_le_card (R:=ℝ) G
  have hier : LinearIndependent ℝ F := hind.comp e e.injective
  have lower := finrank_span_eq_card hier
  simp only [Fintype.card_fin] at lower
  have ub : Module.finrank ℝ W ≤ m*(L+2^m)+L := by
    simpa [W,Set.finrank,Fintype.card_prod] using hcard
  have h := hbound (m*L) F (fun i => hphi (e i).1 (e i).2)
  dsimp only at h
  rw [lower] at h
  exact h.trans (by exact_mod_cast hdim.trans ub)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506174.main) := by
  intro h
  obtain ⟨c, hc, hbound, _⟩ := h 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (2/c)
  have hg : 2 < c * m := by simpa [mul_comm] using (div_lt_iff₀ hc).mp hm
  have hmpos : 0 < (m : ℝ) := lt_trans (by positivity : 0 < 2/c) hm
  obtain ⟨φ, hp, hi⟩ := independent_bumps m (m*2^m)
  have hsmall := impossible_bound m (m*2^m) φ c hbound hp hi
  push_cast at hsmall
  have hlarge := mul_lt_mul_of_pos_right hg
    (mul_pos hmpos (by positivity : (0:ℝ) < 2^m))
  nlinarith
