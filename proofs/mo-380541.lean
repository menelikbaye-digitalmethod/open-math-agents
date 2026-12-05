import OMAStatements.S_mo_380541

open OMA.S_mo_380541
open Set
open scoped BigOperators LinearAlgebra.Projectivization

private theorem indep_coord {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → Quad r) (f : ι → Monomial r)
    (h : ∀ i j, q i (f j) = if i = j then 1 else 0) : LinearIndependent ℂ q := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have hh := congrFun ha (f i)
  simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, mul_ite] using hh

@[simp] private theorem eval_mono {r : ℕ} (p : Monomial r) (x : Vec r) :
    evalQuad (mono p) x = x p.val.1 * x p.val.2 := by
  classical
  simp [evalQuad, mono, Pi.single_apply, ite_mul]

@[simp] private theorem eval_sub {r : ℕ} (q q' : Quad r) (x : Vec r) :
    evalQuad (q-q') x = evalQuad q x - evalQuad q' x := by
  simp [evalQuad, sub_mul, Finset.sum_sub_distrib]

private noncomputable def axis {r : ℕ} (i : Fin r) : Vec r := Pi.single i 1

private theorem axis_ne_zero {r : ℕ} (i : Fin r) : axis i ≠ 0 := by
  intro hi
  have hh := congrFun hi i
  simp [axis] at hh

private noncomputable def axisPoint {r : ℕ} (i : Fin r) : ℙ ℂ (Vec r) :=
  Projectivization.mk ℂ (axis i) (axis_ne_zero i)

private theorem axis_inj (r : ℕ) : Function.Injective (axisPoint (r := r)) := by
  classical
  intro i j h
  by_contra hij
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have he := congrFun hc i
  simp [axis, Pi.single_apply, hij, ne_comm] at he

private theorem exists_coord_ne_zero {r : ℕ} {x : Vec r} (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private theorem axis_of_sparse {r : ℕ} {x : Vec r} (hx : x ≠ 0) {i : Fin r}
    (hzero : ∀ j, j ≠ i → x j = 0) :
    Projectivization.mk ℂ x hx = axisPoint i := by
  classical
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨x i, ?_⟩
  ext j
  by_cases h : j=i
  · subst j
    simp [axis]
  · simp [axis, Pi.single_apply, h, ne_comm, hzero j h]

private theorem axes_result (r k : ℕ) (hk : k ≤ r) :
    LinearIndependent ℂ (axisQuad (r := r) (k := k)) ∧
      (baseLocus (axisQuad (r := r) (k := k))).Finite ∧
      (baseLocus (axisQuad (r := r) (k := k))).ncard = k := by
  classical
  let f (i : Fin k) := axisPoint (Fin.castLE hk i)
  have he : baseLocus (axisQuad (r := r) (k := k)) = range f := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl, hvan⟩
      obtain ⟨i, hi⟩ := exists_coord_ne_zero hx
      have hi' : i.val < k := by
        by_contra hbad
        let t : AxisIndex r k := ⟨squarePos i, fun h => hbad h.2⟩
        have h := hvan t
        exact (mul_ne_zero hi hi) (by simpa [axisQuad, t, squarePos] using h)
      have hz (j : Fin r) (hj : j ≠ i) : x j = 0 := by
        rcases lt_or_gt_of_ne hj with h | h
        · let t : AxisIndex r k := ⟨⟨(j,i),h.le⟩, fun hh => h.ne hh.1⟩
          have hp : x j * x i = 0 := by simpa [axisQuad, t] using hvan t
          exact (mul_eq_zero.mp hp).resolve_right hi
        · let t : AxisIndex r k := ⟨⟨(i,j),h.le⟩, fun hh => h.ne hh.1⟩
          have hp : x i * x j = 0 := by simpa [axisQuad, t] using hvan t
          exact (mul_eq_zero.mp hp).resolve_left hi
      exact ⟨⟨i.val,hi'⟩, (axis_of_sparse hx hz).symm⟩
    · rintro ⟨i, rfl⟩
      let j := Fin.castLE hk i
      refine ⟨axis j, axis_ne_zero j, rfl, fun t => ?_⟩
      rw [axisQuad, eval_mono]
      have hbad : ¬ (t.val.val.1 = j ∧ t.val.val.2 = j) := by
        rintro ⟨h₁,h₂⟩
        exact t.property ⟨h₁.trans h₂.symm, by rw [h₁]; exact i.isLt⟩
      by_cases h₁ : t.val.val.1 = j <;> by_cases h₂ : t.val.val.2 = j
      · exact False.elim (hbad ⟨h₁,h₂⟩)
      · simp [axis, Pi.single_apply, h₂, ne_comm]
      · simp [axis, Pi.single_apply, h₁, ne_comm]
      · simp [axis, Pi.single_apply, h₁, ne_comm]
  have hfi : Function.Injective f := (axis_inj r).comp (Fin.castLE_injective hk)
  refine ⟨?_, he ▸ finite_range f, ?_⟩
  · apply indep_coord _ Subtype.val
    intro i j
    by_cases h : i=j
    · subst j
      simp [axisQuad, mono]
    · have h' : i.val ≠ j.val := fun H => h (Subtype.ext H)
      simp [axisQuad, mono, Pi.single_apply, h, h', ne_comm]
  · rw [he, ncard_range_of_injective hfi]
    simp [Nat.card_eq_fintype_card]

private theorem spare (n : ℕ) (i j : Fin (n+3)) :
    ∃ k : Fin (n+3), k ≠ i ∧ k ≠ j := by
  by_contra hn
  have h (k : Fin (n+3)) : k = i ∨ k = j := by
    by_cases hki : k = i
    · exact Or.inl hki
    · exact Or.inr (by by_contra hkj; exact hn ⟨k,hki,hkj⟩)
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1 <;> rcases h 2 with h2 | h2
  all_goals
    have hv0 := congrArg Fin.val h0
    have hv1 := congrArg Fin.val h1
    have hv2 := congrArg Fin.val h2
    change 0 = _ at hv0
    change 1 = _ at hv1
    change 2 = _ at hv2
    omega

private theorem frame_products (n : ℕ) (x : Vec (n+3))
    (h : ∀ p : FrameIndex n, evalQuad (frameQuad p) x = 0) :
    ∀ i j : Fin (n+3), i ≠ j → x i * x j = x 0 * x 1 := by
  have hsorted (i j : Fin (n+3)) (hij : i < j) : x i * x j = x 0 * x 1 := by
    let p : Monomial (n+3) := ⟨(i,j),hij.le⟩
    by_cases hp : p = anchor n
    · have h₀ : i = 0 := congrArg (fun q : Monomial (n+3) => q.val.1) hp
      have h₁ : j = 1 := congrArg (fun q : Monomial (n+3) => q.val.2) hp
      rw [h₀, h₁]
    · exact sub_eq_zero.mp (by simpa [frameQuad, p, anchor] using h ⟨p,hij,hp⟩)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hh | hh
  · exact hsorted i j hh
  · rw [mul_comm (x i)]
    exact hsorted j i hh

private theorem ones_ne_zero (n : ℕ) : (1 : Vec (n+3)) ≠ 0 := by
  intro he
  have hh := congrFun he 0
  simp at hh

private noncomputable def framePoint (n : ℕ) : Option (Fin (n+3)) → ℙ ℂ (Vec (n+3))
  | none => Projectivization.mk ℂ 1 (ones_ne_zero n)
  | some i => axisPoint i

private theorem framePoint_inj (n : ℕ) : Function.Injective (framePoint n) := by
  have hne (i : Fin (n+3)) : framePoint n none ≠ framePoint n (some i) := by
    intro h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    obtain ⟨j,hji,_⟩ := spare n i i
    have hh := congrFun hc j
    simp [axis, Pi.single_apply, hji, ne_comm] at hh
  intro a b h
  cases a <;> cases b
  · rfl
  · exact False.elim (hne _ h)
  · exact False.elim (hne _ h.symm)
  · congr 1
    exact axis_inj _ h

private theorem frame_result (n : ℕ) :
    LinearIndependent ℂ (frameQuad (n := n)) ∧
      (baseLocus (frameQuad (n := n))).Finite ∧
      (baseLocus (frameQuad (n := n))).ncard = n+4 := by
  classical
  have he : baseLocus (frameQuad (n := n)) = range (framePoint n) := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl,hxQ⟩
      have hh := frame_products n x hxQ
      by_cases hz : x 0 * x 1 = 0
      · obtain ⟨i,hi⟩ := exists_coord_ne_zero hx
        have hz' (j : Fin (n+3)) (hj : j ≠ i) : x j = 0 :=
          (mul_eq_zero.mp ((hh j i hj).trans hz)).resolve_right hi
        exact ⟨some i, (axis_of_sparse hx hz').symm⟩
      · have hnz (i : Fin (n+3)) : x i ≠ 0 := by
          obtain ⟨j,hj,_⟩ := spare n i i
          intro H
          exact hz ((hh j i hj).symm.trans (by simp [H]))
        have hall (i : Fin (n+3)) : x i = x 0 := by
          obtain ⟨j,hji,hj0⟩ := spare n i 0
          exact mul_right_cancel₀ (hnz j)
            ((hh i j (Ne.symm hji)).trans (hh 0 j (Ne.symm hj0)).symm)
        refine ⟨none, ?_⟩
        symm
        exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨x 0, by ext i; simp [hall i]⟩
    · rintro ⟨i,rfl⟩
      cases i with
      | none => exact ⟨1,ones_ne_zero n,rfl,by simp [frameQuad, anchor]⟩
      | some i =>
        refine ⟨axis i,axis_ne_zero i,rfl, fun q => ?_⟩
        have hz (a b : Fin (n+3)) (hab : a ≠ b) : axis i a * axis i b = 0 := by
          by_cases h : a=i
          · have h' : b≠i := fun H => hab (h.trans H.symm)
            simp [axis, Pi.single_apply, h', ne_comm]
          · simp [axis, Pi.single_apply, h, ne_comm]
        simp only [frameQuad, eval_sub, eval_mono]
        rw [hz _ _ q.property.1.ne]
        change 0 - (axis i 0 * axis i 1) = 0
        rw [hz 0 1 (by intro h; have hv := congrArg Fin.val h; change 0 = 1 at hv; omega), sub_zero]
  refine ⟨?_, he ▸ finite_range (framePoint n), ?_⟩
  · apply indep_coord _ Subtype.val
    intro i j
    have ha : anchor n ≠ j.val := Ne.symm j.property.2
    by_cases h : i=j
    · subst j
      simp [frameQuad, mono, Pi.single_apply, ha, ne_comm]
    · have h' : i.val ≠ j.val := fun H => h (Subtype.ext H)
      simp [frameQuad, mono, Pi.single_apply, ha, h, h', ne_comm]
  · rw [he, ncard_range_of_injective (framePoint_inj n)]
    simp [Nat.card_eq_fintype_card, add_comm]
    omega

private def signVec (s : Fin 2 → Bool) : Vec 3 :=
  Fin.cases 1 (fun i => if s i then 1 else -1)

private theorem signVec_ne (s : Fin 2 → Bool) : signVec s ≠ 0 := by
  intro h
  have hh := congrFun h 0
  norm_num [signVec] at hh

private noncomputable def signPoint (s : Fin 2 → Bool) : ℙ ℂ (Vec 3) :=
  Projectivization.mk ℂ (signVec s) (signVec_ne s)

private theorem signPoint_inj : Function.Injective signPoint := by
  intro s t h
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  have h₀ := congrFun hc 0
  have h₁ : c = 1 := by simpa [signVec] using h₀
  funext i
  have hh := congrFun hc i.succ
  cases hs : s i <;> cases ht : t i
  · rfl
  · have he : (1 : ℂ) = -1 := by simpa [signVec, h₁, hs, ht] using hh
    exact False.elim ((by norm_num : (1 : ℂ) ≠ -1) he)
  · have he : (-1 : ℂ) = 1 := by simpa [signVec, h₁, hs, ht] using hh
    exact False.elim ((by norm_num : (-1 : ℂ) ≠ 1) he)
  · rfl

private theorem sign_result :
    LinearIndependent ℂ signQuad ∧ (baseLocus signQuad).Finite ∧ (baseLocus signQuad).ncard = 4 := by
  classical
  have he : baseLocus signQuad = range signPoint := by
    ext p
    constructor
    · rintro ⟨x,hx,rfl,hvan⟩
      have h (i : Fin 2) : x i.succ * x i.succ = x 0 * x 0 :=
        sub_eq_zero.mp (by simpa [signQuad, squarePos] using hvan i)
      have hsign (i : Fin 2) : x i.succ = x 0 ∨ x i.succ = -(x 0) := by
        have hfact : (x i.succ-x 0)*(x i.succ+x 0) = 0 := by
          linear_combination h i
        exact (mul_eq_zero.mp hfact).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      let s (i : Fin 2) := decide (x i.succ = x 0)
      refine ⟨s, ?_⟩
      symm
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨x 0, ?_⟩
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [signVec]
      · by_cases hj : x j.succ = x 0
        · simp [signVec,s,hj]
        · have hh := (hsign j).resolve_left hj
          have hs : s j = false := by simp [s,hj]
          simp [signVec,hs,hh]
    · rintro ⟨s,rfl⟩
      refine ⟨signVec s,signVec_ne s,rfl, fun i => ?_⟩
      cases hs : s i <;> norm_num [signQuad, squarePos, signVec, hs]
  refine ⟨?_, he ▸ finite_range signPoint, ?_⟩
  · apply indep_coord _ (fun i => squarePos i.succ)
    intro i j
    have h₀ : squarePos (0 : Fin 3) ≠ squarePos j.succ := by
      intro H
      exact Fin.succ_ne_zero j ((congrArg (fun p : Monomial 3 => p.val.1) H).symm)
    by_cases h : i = j
    · subst j
      simp [signQuad, mono, Pi.single_apply, h₀, ne_comm]
    · have h' : squarePos i.succ ≠ squarePos j.succ := by
        intro H
        exact h (Fin.succ_injective _ (congrArg (fun p : Monomial 3 => p.val.1) H))
      simp [signQuad, mono, Pi.single_apply, h, h₀, h', ne_comm]
  · rw [he, ncard_range_of_injective signPoint_inj]
    simp [Nat.card_eq_fintype_card, Fintype.card_pi]

theorem OMA.solution : type_of% @OMA.S_mo_380541.main := by
  exact ⟨axes_result, frame_result, sign_result⟩
