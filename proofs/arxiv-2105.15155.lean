import OMAStatements.S_arxiv_2105_15155

namespace OMA.S_arxiv_2105_15155

open Module
open scoped BigOperators Classical

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def rowHolds {n : ℕ} (v : Fin n → V) (i : Fin n) :
    Option (Fin i.val → K) → Prop
  | none => True
  | some a => ∑ j : Fin i.val, a j • v ⟨j.val, j.isLt.trans i.isLt⟩ = v i

private noncomputable def rowTerm {n : ℕ} (v : Fin n → V) (i : Fin n)
    (r : Option (Fin i.val → K)) : ℤ :=
  if rowHolds v i r then (if r.isSome then -1 else 1) else 0

/-- An independent prefix gives at most one dependence with the next pivot. -/
private theorem lastRow [Fintype K] {n : ℕ} (v : Fin (n+1) → V)
    (h : LinearIndependent K (Fin.init v)) :
    (∑ r : Option (Fin n → K), rowTerm v (Fin.last n) r) =
      if v (Fin.last n) ∈ Submodule.span K (Set.range (Fin.init v)) then 0 else 1 := by
  classical
  rw [Fintype.sum_option]
  let f := Fintype.linearCombination K (Fin.init v)
  simp only [rowTerm, rowHolds, if_true, Option.isSome_none, Option.isSome_some,
    Bool.false_eq_true, if_false]
  change 1 + (∑ a, if f a = v (Fin.last n) then (-1 : ℤ) else 0) = _
  have mem : v (Fin.last n) ∈ Submodule.span K (Set.range (Fin.init v)) ↔
      ∃ a, f a = v (Fin.last n) := Submodule.mem_span_range_iff_exists_fun K
  by_cases hm : v (Fin.last n) ∈ Submodule.span K (Set.range (Fin.init v))
  · obtain ⟨a, ha⟩ := mem.mp hm
    have eqv (b) : f b = v (Fin.last n) ↔ b = a := by
      rw [← ha]
      exact h.fintypeLinearCombination_injective.eq_iff
    simp [hm, eqv]
  · have hn (a) : f a ≠ v (Fin.last n) := fun he => hm (mem.mpr ⟨a, he⟩)
    simp [hm, hn]

/-- Expand the independence indicator one column at a time. If the prefix
already has a dependence its contribution is zero. -/
private theorem independenceProduct [Fintype K] {n : ℕ} (v : Fin n → V) :
    (∏ i, ∑ r : Option (Fin i.val → K), rowTerm v i r) =
      if LinearIndependent K v then 1 else 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have step (i : Fin n) (r : Option (Fin i.val → K)) :
        rowTerm v i.castSucc r = rowTerm (Fin.init v) i r := by
      cases r <;> simp [rowTerm, rowHolds, Fin.init]
    simp_rw [step]
    erw [ih (Fin.init v), linearIndependent_finSucc']
    by_cases h : LinearIndependent K (Fin.init v)
    · erw [lastRow v h]
      by_cases hm : v (Fin.last n) ∈ Submodule.span K (Set.range (Fin.init v)) <;> simp [h, hm]
    · simp [h]

private theorem allRows {m d : ℕ} (T : V →ₗ[K] V) (x : Fin m → V)
    (e : EchelonRows K (d*m)) :
    (∀ i, rowHolds (fun j => column T m d j x) i (e i)) ↔
      x ∈ LinearMap.ker (blockSystem T m d e) := by
  rw [LinearMap.mem_ker, funext_iff]
  apply forall_congr'
  intro i
  cases hi : e i <;> simp [hi, rowHolds, blockSystem, sub_eq_zero]
  exact eq_comm

private theorem tupleCount [Fintype K] [FiniteDimensional K V] (T : V →ₗ[K] V) (m d : ℕ) :
    (Nat.card {x : Fin m → V // LinearIndependent K (fun i => column T m d i x)} : ℤ) =
      ∑ e : EchelonRows K (d*m),
        (-1 : ℤ) ^ (Finset.univ.filter (fun i => (e i).isSome)).card *
          (Fintype.card K : ℤ) ^ finrank K (LinearMap.ker (blockSystem T m d e)) := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Fintype V := Fintype.ofFinite V
  let cols (x : Fin m → V) := fun i => column T m d i x
  calc
    _ = ∑ x, if LinearIndependent K (cols x) then (1 : ℤ) else 0 := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = ∑ x, ∑ e : EchelonRows K (d*m), ∏ i, rowTerm (cols x) i (e i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← independenceProduct, Fintype.prod_sum]
    _ = ∑ e : EchelonRows K (d*m), ∑ x, ∏ i, rowTerm (cols x) i (e i) :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      let s : ℤ := (-1 : ℤ) ^ (Finset.univ.filter (fun i => (e i).isSome)).card
      have sign : (∏ i, if (e i).isSome then (-1 : ℤ) else 1) = s := by
        simp [s, Finset.prod_ite]
      have term (x : Fin m → V) :
          (∏ i, rowTerm (cols x) i (e i)) =
            s * (if x ∈ LinearMap.ker (blockSystem T m d e) then 1 else 0) := by
        simp only [rowTerm, Fintype.prod_ite_zero, sign, cols, allRows, mul_ite, mul_one, mul_zero]
      simp_rw [term]
      rw [← Finset.mul_sum, Finset.sum_boole, ← Fintype.card_subtype]
      congr 1
      exact_mod_cast Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker (blockSystem T m d e))

private def iterates (T : V →ₗ[K] V) {m : ℕ} (d : ℕ) (x : Fin m → V)
    (p : Fin d × Fin m) := (T ^ p.1.val) (x p.2)

private theorem spanIterates (T : V →ₗ[K] V) {m d : ℕ} (x : Fin m → V) :
    (⨆ t : Fin d, (Submodule.span K (Set.range x)).map (T ^ t.val)) =
      Submodule.span K (Set.range (iterates T d x)) := by
  simp_rw [Submodule.map_span, ← Set.range_comp]
  simp only [Submodule.span_range_eq_iSup, iSup_prod]
  rfl

private theorem independentBlocks (T : V →ₗ[K] V) {m d : ℕ} (x : Fin m → V)
    (h : LinearIndependent K (iterates T d x)) :
    iSupIndep (fun t : Fin d => (Submodule.span K (Set.range x)).map (T ^ t.val)) := by
  simp_rw [Submodule.map_span, ← Set.range_comp]
  intro t
  let s : Set (Fin d × Fin m) := {p | p.1 = t}
  apply (h.disjoint_span_image (s := s) (t := sᶜ) disjoint_compl_right).mono
  · apply Submodule.span_mono
    rintro y ⟨j, rfl⟩
    exact ⟨(t,j), rfl, rfl⟩
  · refine iSup_le fun u => iSup_le fun hut => Submodule.span_mono ?_
    rintro y ⟨j, rfl⟩
    exact ⟨(u,j), hut, rfl⟩

private theorem independent_iff_splitting [FiniteDimensional K V] (T : V →ₗ[K] V)
    {m d : ℕ} (hd : d ≠ 0 ∨ m = 0) (dim : finrank K V = d*m) (x : Fin m → V) :
    LinearIndependent K (fun i => column T m d i x) ↔
      IsSplitting T m d (Submodule.span K (Set.range x)) := by
  change LinearIndependent K (iterates T d x ∘ finProdFinEquiv.symm) ↔ _
  rw [linearIndependent_equiv]
  have card : Fintype.card (Fin d × Fin m) = finrank K V := by simp [dim]
  constructor
  · intro h
    have h₀ : LinearIndependent K x := by
      rcases hd with hd | rfl
      · let z : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
        have hx := h.comp (fun j : Fin m => (z,j)) (fun a b hab => congrArg Prod.snd hab)
        simpa [iterates, z, Function.comp_def] using hx
      · exact linearIndependent_empty_type
    exact ⟨by simpa using finrank_span_eq_card h₀, independentBlocks T x h,
      (spanIterates T x).trans (h.span_eq_top_of_card_eq_finrank' card)⟩
  · intro hs
    apply linearIndependent_of_top_le_span_of_card_eq_finrank _ card
    rw [← spanIterates, hs.2.2]

private noncomputable def spaceTuples {m : ℕ} (W : Submodule K V) [FiniteDimensional K V]
    (hw : finrank K W = m) :
    {b : Fin m → W // LinearIndependent K b} ≃
      {x : Fin m → V // Submodule.span K (Set.range x) = W} := by
  let f (b : {b : Fin m → W // LinearIndependent K b}) :
      {x : Fin m → V // Submodule.span K (Set.range x) = W} :=
    ⟨fun j => (b.val j : V), by
      apply (W.span_range_subtype_eq_top_iff (fun j => (b.val j).property)).mp
      exact b.property.span_eq_top_of_card_eq_finrank' (by simp [hw])⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c h
    ext j
    exact congrFun (congrArg Subtype.val h) j
  · intro x
    have hx (j) : x.val j ∈ W := by
      exact x.property.le (Submodule.subset_span ⟨j, rfl⟩)
    let b (j : Fin m) : W := ⟨x.val j, hx j⟩
    have hb : Submodule.span K (Set.range b) = ⊤ :=
      (W.span_range_subtype_eq_top_iff hx).mpr x.property
    exact ⟨⟨b, linearIndependent_of_top_le_span_of_card_eq_finrank hb.ge (by simp [hw])⟩, rfl⟩

private theorem orderedBasisCount [Fintype K] [FiniteDimensional K V] (T : V →ₗ[K] V)
    {m d : ℕ} (hd : d ≠ 0 ∨ m = 0) (dim : finrank K V = d*m) :
    Nat.card {x : Fin m → V // LinearIndependent K (fun i => column T m d i x)} =
      Nat.card {W : Submodule K V // IsSplitting T m d W} *
        ∏ i : Fin m, (Fintype.card K ^ m - Fintype.card K ^ i.val) := by
  classical
  let : Finite V := Module.finite_of_finite K
  let : Finite (Submodule K V) :=
    Finite.of_injective (fun W : Submodule K V => (W : Set V)) SetLike.coe_injective
  let S := {W : Submodule K V // IsSplitting T m d W}
  let : Fintype S := Fintype.ofFinite _
  let F (W : S) := {x : Fin m → V // Submodule.span K (Set.range x) = W.val}
  let e : (Σ W : S, F W) ≃
      {x : Fin m → V // LinearIndependent K (fun i => column T m d i x)} := {
    toFun := fun ⟨W,x⟩ => ⟨x.val, (independent_iff_splitting T hd dim x.val).mpr
      (x.property.symm ▸ W.property)⟩
    invFun := fun x => ⟨⟨_, (independent_iff_splitting T hd dim x.val).mp x.property⟩,
      ⟨x.val, rfl⟩⟩
    left_inv := by
      rintro ⟨⟨W,hW⟩,⟨x,hx⟩⟩
      change Submodule.span K (Set.range x) = W at hx
      subst W
      rfl
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e.symm, Nat.card_sigma]
  have fiber (W : S) : Nat.card (F W) =
      ∏ i : Fin m, (Fintype.card K ^ m - Fintype.card K ^ i.val) := by
    rw [Nat.card_congr (spaceTuples W.val W.property.1).symm, card_linearIndependent,
      W.property.1]
    exact W.property.1.ge
  simp only [fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card (α := S)]

end OMA.S_arxiv_2105_15155

open OMA.S_arxiv_2105_15155 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_15155.main := by
  intro K V _ _ _ _ _ T m d dim
  classical
  by_cases bad : d = 0 ∧ m ≠ 0
  · have : IsEmpty {W : Submodule K V // IsSplitting T m d W} := by
      constructor
      intro W
      have h := W.val.finrank_le
      rw [W.property.1, dim, bad.1, zero_mul] at h
      exact bad.2 (Nat.eq_zero_of_le_zero h)
    rw [splittingCountFormula, if_pos bad, Nat.card_of_isEmpty]
  · have hd : d ≠ 0 ∨ m = 0 := by tauto
    have total := congrArg Int.toNat (tupleCount T m d).symm
    simp only [Int.toNat_natCast] at total
    rw [splittingCountFormula, if_neg bad, total, orderedBasisCount T hd dim, Nat.mul_div_cancel]
    exact Finset.prod_pos fun i _ => Nat.sub_pos_of_lt
      (Nat.pow_lt_pow_right Fintype.one_lt_card i.isLt)
