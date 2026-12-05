import OMAStatements.S_mo_130926

open OMA.S_mo_130926

namespace ParityLattice

abbrev E := Fin 3 → ℚ

def side (i : Fin 3) : E := fun j => if j = i then 0 else 1

def axis (i : Fin 3) : E := fun j => if j = i then 2 else 0

def L : Submodule ℤ E := Submodule.span ℤ (Set.range side)

lemma side_mem (i : Fin 3) : side i ∈ L := Submodule.subset_span ⟨i,rfl⟩

lemma axis_mem (i : Fin 3) : axis i ∈ L := by
  have he : axis i = side (i+1) + side (i+2) - side i := by
    funext j
    fin_cases i <;> fin_cases j <;> norm_num [axis,side,Pi.add_apply,Pi.sub_apply,Fin.ext_iff,Fin.val_add]
  rw [he]
  exact L.sub_mem (L.add_mem (side_mem _) (side_mem _)) (side_mem _)

lemma full : Submodule.span ℚ (L : Set E) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x = ∑ i : Fin 3, (x i / 2) • axis i := by
    funext j
    fin_cases j <;> simp [axis]
  rw [hx]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (axis_mem i))

def evenQ := AddSubgroup.zmultiples (2 : ℚ)

lemma even_total (x : E) (hx : x ∈ L) : x 0 + x 1 + x 2 ∈ evenQ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    have h : side i 0 + side i 1 + side i 2 = 2 := by fin_cases i <;> norm_num [side,Fin.ext_iff]
    rw [h]
    exact AddSubgroup.mem_zmultiples _
  | zero => simp
  | add x y _ _ hx hy =>
    convert evenQ.add_mem hx hy using 1
    simp only [Pi.add_apply]
    ring
  | smul z x _ hx =>
    convert evenQ.zsmul_mem hx z using 1
    simp [Pi.smul_apply,zsmul_eq_mul]

lemma axis_side_zero (i : Fin 3) : axis i * side i = 0 := by
  funext j
  by_cases h : j = i <;> simp [axis,side,Pi.mul_apply,h]

lemma axis_order (i : Fin 3) : axis i ∈ order L := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    by_cases hij : i = j
    · subst j
      rw [axis_side_zero]
      exact L.zero_mem
    · have he : axis i * side j = axis i := by
        funext k
        by_cases h : k = i <;> simp [Pi.mul_apply,axis,side,h,hij]
      rw [he]
      exact axis_mem i
  | zero => simp
  | add x y _ _ hx hy => simpa [mul_add] using L.add_mem hx hy
  | smul z x _ hx => simpa only [mul_smul_comm] using L.smul_mem z hx

abbrev R := order L
abbrev M := orderModule L

def gen (i : Fin 3) : M := ⟨side i, side_mem i⟩

lemma dual_gen (f : Module.Dual R M) (i : Fin 3) : (f (gen i)).val 0 ∈ evenQ := by
  let a : R := ⟨axis i, axis_order i⟩
  have haz : a • gen i = 0 := by
    apply Subtype.ext
    change axis i * side i = 0
    exact axis_side_zero i
  have hmul := f.map_smul a (gen i)
  rw [haz, map_zero] at hmul
  have hz := congrArg (fun r : R => r.val i) hmul
  change 0 = axis i i * (f (gen i)).val i at hz
  simp [axis] at hz
  have he (j : Fin 3) := even_total _ ((f (gen i)).property (side j) (side_mem j))
  fin_cases i
  · change (f (gen 0)).val 0 = 0 at hz
    change (f (gen 0)).val 0 ∈ evenQ
    rw [hz]; exact evenQ.zero_mem
  · change (f (gen 1)).val 1 = 0 at hz
    simpa [Pi.mul_apply,side,hz] using he 2
  · change (f (gen 2)).val 2 = 0 at hz
    simpa [Pi.mul_apply,side,hz] using he 1

lemma dual_even (f : Module.Dual R M) (x : M) : (f x).val 0 ∈ evenQ := by
  obtain ⟨x,hx⟩ := x
  change x ∈ L at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact dual_gen f i
  | zero =>
    change (f 0).val 0 ∈ evenQ
    simp
  | add x y hx hy h1 h2 =>
    change (f ((⟨x,hx⟩ : M) + ⟨y,hy⟩)).val 0 ∈ evenQ
    rw [map_add]
    exact evenQ.add_mem h1 h2
  | smul z x hx h =>
    change (f (z • (⟨x,hx⟩ : M))).val 0 ∈ evenQ
    rw [map_zsmul]
    exact evenQ.zsmul_mem h z

theorem not_invertible (h : Module.Invertible R M) : False := by
  obtain ⟨t,ht⟩ := h.bijective.surjective 1
  have he (s : TensorProduct R (Module.Dual R M) M) :
      ((contractLeft R M) s).val 0 ∈ evenQ := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => exact dual_even f x
    | add x y hx hy => rw [map_add]; exact evenQ.add_mem hx hy
  have h1 := he t
  rw [ht] at h1
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp h1
  change k • (2 : ℚ) = 1 at hk
  rw [zsmul_eq_mul] at hk
  have hZ : k * 2 = 1 := by exact_mod_cast hk
  omega

end ParityLattice

theorem OMA.solution : type_of% @OMA.S_mo_130926.main := by
  intro hall
  apply ParityLattice.not_invertible
  exact hall 3 (fun _ => ℚ) ParityLattice.L
    (Submodule.fg_span (Set.finite_range _)) ParityLattice.full
