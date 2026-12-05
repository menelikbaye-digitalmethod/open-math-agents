import OMAStatements.S_mo_82314
namespace ConeCounterexample
open OMA.S_mo_82314
open scoped TensorProduct Pointwise

abbrev G := Fin 3 → ℤ
abbrev E := TensorProduct ℤ ℚ G
def v (b c : Bool) : G := ![if b then 1 else 0, if c then 1 else 0, 1]
def corners : Finset G := Finset.univ.image (fun p : Bool × Bool => v p.1 p.2)
def P := AddSubmonoid.closure (corners : Set G)
noncomputable abbrev C := rationalCone P
noncomputable abbrev A := AddMonoidAlgebra ℤ C

theorem vertex_mem (b c : Bool) : v b c ∈ P :=
  AddSubmonoid.subset_closure (Finset.mem_image.mpr ⟨(b,c),Finset.mem_univ _,rfl⟩)

def bounds {D : Type*} [LE D] [Zero D] (w : Fin 3 → D) : Prop :=
  0 ≤ w 0 ∧ w 0 ≤ w 2 ∧ 0 ≤ w 1 ∧ w 1 ≤ w 2

theorem p_bounds {x : G} (h : x ∈ P) : bounds x := by
  induction h using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨b,c⟩,_,rfl⟩ := Finset.mem_image.mp hx
    cases b <;> cases c <;> unfold bounds <;> decide
  | zero => exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | add x y _ _ hx hy =>
    exact ⟨add_nonneg hx.1 hy.1, add_le_add hx.2.1 hy.2.1,
      add_nonneg hx.2.2.1 hy.2.2.1, add_le_add hx.2.2.2 hy.2.2.2⟩

theorem sharp (x : G) (hx : x ∈ P) (hn : -x ∈ P) : x = 0 := by
  obtain ⟨a,b,c,d⟩ := p_bounds hx
  obtain ⟨a',b',c',d'⟩ := p_bounds hn
  simp only [Pi.neg_apply] at a' b' c' d'
  funext i
  fin_cases i
  · change x 0 = 0; omega
  · change x 1 = 0; omega
  · change x 2 = 0; omega

theorem generates : AddSubgroup.closure (P : Set G) = ⊤ := by
  apply top_unique
  intro x _
  let S := AddSubgroup.closure (P : Set G)
  have hv (b c : Bool) : v b c ∈ S := AddSubgroup.subset_closure (vertex_mem b c)
  have hj : x = x 0 • (v true false - v false false) +
      x 1 • (v false true - v false false) + x 2 • v false false := by
    funext i
    fin_cases i <;> simp [v]
  rw [hj]
  exact S.add_mem (S.add_mem (S.zsmul_mem (S.sub_mem (hv _ _) (hv _ _)) _)
    (S.zsmul_mem (S.sub_mem (hv _ _) (hv _ _)) _)) (S.zsmul_mem (hv _ _) _)

noncomputable def coords : E ≃ₗ[ℤ] (Fin 3 → ℚ) :=
  (TensorProduct.piRight ℤ ℤ ℚ (fun _ : Fin 3 => ℤ)).trans
    (LinearEquiv.piCongrRight fun _ => TensorProduct.rid ℤ ℚ)

theorem coord_tmul (r : ℚ) (x : G) (i : Fin 3) :
    coords (r ⊗ₜ[ℤ] x) i = (x i : ℚ) * r := by
  change x i • r = _
  exact zsmul_eq_mul _ _

theorem cone_bounds (x : C) : bounds (coords x.val) := by
  rcases x with ⟨x,hx⟩
  change bounds (coords x)
  induction hx using AddSubmonoid.closure_induction with
  | mem w hw =>
    obtain ⟨r,p,hr,hp,rfl⟩ := hw
    obtain ⟨a,b,c,d⟩ := p_bounds hp
    unfold bounds
    simp only [coord_tmul]
    exact ⟨mul_nonneg (by exact_mod_cast a) hr, mul_le_mul_of_nonneg_right (by exact_mod_cast b) hr,
      mul_nonneg (by exact_mod_cast c) hr, mul_le_mul_of_nonneg_right (by exact_mod_cast d) hr⟩
  | zero => simp [bounds]
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact ⟨add_nonneg hx.1 hy.1, add_le_add hx.2.1 hy.2.1,
      add_nonneg hx.2.2.1 hy.2.2.1, add_le_add hx.2.2.2 hy.2.2.2⟩

noncomputable def edge (b : Bool) (r : ℚ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : C :=
  ⟨(1-r) ⊗ₜ[ℤ] v b false + r ⊗ₜ[ℤ] v b true,
    (rationalCone P).add_mem
      (AddSubmonoid.subset_closure ⟨_,_,sub_nonneg.mpr h₁,vertex_mem b false,rfl⟩)
      (AddSubmonoid.subset_closure ⟨_,_,h₀,vertex_mem b true,rfl⟩)⟩

theorem coord_edge (b : Bool) (r : ℚ) (h₀ h₁) :
    coords (edge b r h₀ h₁).val = ![if b then 1 else 0,r,1] := by
  funext j
  simp only [edge,map_add,Pi.add_apply,coord_tmul]
  cases b <;> fin_cases j <;> simp [v]

noncomputable abbrev leftV := edge false 0 (by norm_num) (by norm_num)
noncomputable abbrev rightV := edge true 0 (by norm_num) (by norm_num)

theorem height_zero (x : C) (h : coords x.val 2 = 0) : x = 0 := by
  obtain ⟨a,b,c,d⟩ := cone_bounds x
  apply Subtype.ext
  apply coords.injective
  change coords x.val = coords 0
  rw [map_zero]
  funext j
  fin_cases j
  · change coords x.val 0 = 0; linarith
  · change coords x.val 1 = 0; linarith
  · exact h

noncomputable abbrev mon (x : C) : A := AddMonoidAlgebra.single x 1
noncomputable abbrev rel := row ![mon leftV, mon rightV]

theorem rel_apply (f : Fin 2 → A) : rel f = f 0 * mon leftV + f 1 * mon rightV := by
  simp [rel,row,Fin.sum_univ_two, mul_comm, LinearMap.add_apply]

theorem coord_add (w z : C) (i : Fin 3) :
    coords (w+z).val i = coords w.val i + coords z.val i := by
  change coords (w.val+z.val) i = _
  rw [map_add,Pi.add_apply]

/-- Every monomial of the first component of a relation must cancel against
a translate by the opposite vertex; its height is therefore at least one. -/
theorem support_height {f : Fin 2 → A} (hf : f ∈ rel.ker) (a : C)
    (ha : a ∈ (f 0).coeff.support) : 1 ≤ coords a.val 2 := by
  classical
  by_contra! h
  have miss (d : C) : d + rightV ≠ a + leftV := by
    intro eq
    have he := congrArg (fun x : C => coords x.val 0) eq
    simp only [coord_add, rightV, leftV, coord_edge] at he
    change coords d.val 0 + 1 = coords a.val 0 + 0 at he
    have hd := (cone_bounds d).1
    have hb := (cone_bounds a).2.1
    linarith
  have hright : (f 1 * mon rightV).coeff (a+leftV) = 0 :=
    AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne 1 _ miss
  have hleft : (f 0 * mon leftV).coeff (a+leftV) = (f 0).coeff a := by
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul a (fun _ _ => add_right_cancel_iff), mul_one]
  have hr := congrArg (fun x : A => x.coeff (a+leftV)) (LinearMap.mem_ker.mp hf)
  rw [rel_apply] at hr
  change (f 0 * mon leftV).coeff _ + (f 1 * mon rightV).coeff _ = 0 at hr
  rw [hleft,hright,add_zero] at hr
  exact Finsupp.mem_support_iff.mp ha hr

theorem rel_edge (r : ℚ) (h₀ h₁) :
    ![mon (edge true r h₀ h₁), -mon (edge false r h₀ h₁)] ∈ rel.ker := by
  have he : edge true r h₀ h₁ + leftV = edge false r h₀ h₁ + rightV := by
    apply Subtype.ext
    apply coords.injective
    funext i
    rw [coord_add,coord_add]
    simp only [leftV,rightV,coord_edge]
    fin_cases i <;> simp
  rw [LinearMap.mem_ker,rel_apply]
  change mon _ * mon _ + (-mon _) * mon _ = 0
  simp only [mon, neg_mul, AddMonoidAlgebra.single_mul_single, he, one_mul, add_neg_cancel]

theorem coeff_product_zero {b : C} (hb : coords b.val 2 = 1) {f : Fin 2 → A}
    (hf : f ∈ rel.ker) (hz : (f 0).coeff b = 0) (g : A) : (g * f 0).coeff b = 0 := by
  classical
  by_contra h
  have hsup := AddMonoidAlgebra.support_coeff_mul_subset g (f 0) (Finsupp.mem_support_iff.mpr h)
  obtain ⟨c,_,d,hd,hcd⟩ := Finset.mem_add.mp hsup
  have he := congrArg (fun z : C => coords z.val 2) hcd
  rw [coord_add,hb] at he
  have hdh := support_height hf d hd
  have nonneg := (cone_bounds c).1.trans (cone_bounds c).2.1
  have hc : c = 0 := height_zero c (by linarith)
  rw [hc,zero_add] at hcd
  exact Finsupp.mem_support_iff.mp (hcd ▸ hd) hz

theorem not_fg : ¬ rel.ker.FG := by
  classical
  rintro ⟨S,hS⟩
  let supp := S.biUnion (fun f => (f 0).coeff.support)
  obtain ⟨r,⟨h₀,h₁⟩,hr⟩ := (Set.Icc_infinite (show (0:ℚ) < 1 by norm_num)).exists_notMem_finset
    (supp.image fun a => coords a.val 1)
  let b := edge true r h₀ h₁
  have byval : coords b.val 1 = r := by rw [show b = edge true r h₀ h₁ from rfl,coord_edge]; rfl
  have bh : coords b.val 2 = 1 := by rw [show b = edge true r h₀ h₁ from rfl,coord_edge]; rfl
  let N : Submodule A (Fin 2 → A) :=
    { carrier := {f | f ∈ rel.ker ∧ (f 0).coeff b = 0}
      zero_mem' := ⟨rel.ker.zero_mem,rfl⟩
      add_mem' := fun {x y} hx hy => ⟨rel.ker.add_mem hx.1 hy.1, by
        change (x 0).coeff b + (y 0).coeff b = 0
        rw [hx.2,hy.2,add_zero]⟩
      smul_mem' := fun g f hf => ⟨rel.ker.smul_mem g hf.1, coeff_product_zero bh hf.1 hf.2 g⟩ }
  have sub : rel.ker ≤ N := by
    rw [← hS]
    apply Submodule.span_le.mpr
    intro f hf
    refine ⟨hS ▸ ?_,?_⟩
    · exact Submodule.subset_span hf
    · by_contra hn
      apply hr
      exact Finset.mem_image.mpr ⟨b,Finset.mem_biUnion.mpr ⟨f,hf,Finsupp.mem_support_iff.mpr hn⟩,byval⟩
  have bad := (sub (rel_edge r h₀ h₁)).2
  change (mon b).coeff b = 0 at bad
  simp [mon] at bad

end ConeCounterexample

open ConeCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82314.main) := by
  intro h
  exact not_fg (h G P generates sharp ⟨corners,rfl⟩ 2 _)
