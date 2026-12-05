import OMAStatements.S_mo_350003

-- Credit: @l0rinc

/-!
# A connected Hausdorff space with prescribed constant fiber sizes

For Dominic van der Zypen's question (https://mathoverflow.net/questions/350003),
take the finitely supported real-indexed product of circles with the subspace
topology. Its points can be joined by paths inside finite subproducts.

To obtain fibers of finite size n, multiply one coordinate by n. For an
infinite cardinal α at most the continuum, double α coordinates. The latter
kernel consists of finitely supported choices of two-torsion points on these
coordinates, and has cardinality α. All fibers are translates of the kernel.
-/

namespace MO350Circle

theorem onto (n : ℕ) (hn : 0<n) : Function.Surjective (nsmulAddMonoidHom (α := UnitAddCircle) n) := by
  intro y
  induction y using QuotientAddGroup.induction_on with
  | _ x =>
    refine ⟨((x/n : ℝ) : UnitAddCircle),?_⟩
    change n • ((x/n : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]

noncomputable def kernelEquiv (n : ℕ) (hn : 0<n) :
    ZMod n ≃+ (nsmulAddMonoidHom (α := UnitAddCircle) n).ker := by
  letI : NeZero n := ⟨hn.ne'⟩
  let f : ZMod n →+ (nsmulAddMonoidHom (α := UnitAddCircle) n).ker :=
    ZMod.toAddCircle.codRestrict _ (fun x => by
      change n • ZMod.toAddCircle x = 0
      rw [← map_nsmul]
      simp [nsmul_eq_mul])
  apply AddEquiv.ofBijective f
  constructor
  · intro x y he
    exact ZMod.toAddCircle_injective n (congrArg Subtype.val he)
  · intro y
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).mp y.property
    refine ⟨(m : ZMod n),Subtype.ext ?_⟩
    change ZMod.toAddCircle (m : ZMod n) = (y : UnitAddCircle)
    rw [ZMod.toAddCircle_natCast]
    simpa using hm

theorem cardinal_kernel (n : ℕ+) :
    Cardinal.mk {x : AddCircle (1 : ℝ) // (n : ℕ) • x = 0} = (n.val : Cardinal) := by
  let : NeZero n.val := ⟨n.property.ne'⟩
  change Cardinal.mk (nsmulAddMonoidHom (α := UnitAddCircle) n.val).ker = _
  rw [Cardinal.mk_congr (kernelEquiv n n.property).toEquiv.symm, Cardinal.mk_fintype, ZMod.card]

end MO350Circle

namespace MO350

noncomputable def scale (k : ℝ → ℕ+) :
    (ℝ →₀ AddCircle (1 : ℝ)) →+ (ℝ →₀ AddCircle (1 : ℝ)) where
  toFun x := Finsupp.onFinset x.support (fun i => (k i : ℕ) • x i) (by
    intro i hi
    exact Finsupp.mem_support_iff.mpr (fun hz => hi (by simp [hz])))
  map_zero' := by ext; simp [Finsupp.onFinset_apply]
  map_add' x y := by ext; simp [Finsupp.onFinset_apply]

@[simp] theorem scale_apply (k : ℝ → ℕ+) (x : ℝ →₀ AddCircle (1 : ℝ)) (i : ℝ) :
    scale k x i = (k i : ℕ) • x i := rfl

theorem scale_surjective_of (k : ℝ → ℕ+)
    (h : ∀ i, Function.Surjective (fun z : AddCircle (1 : ℝ) => (k i : ℕ) • z)) :
    Function.Surjective (scale k) := by
  classical
  intro x
  let y (i : ℝ) : AddCircle (1 : ℝ) :=
    if x i ≠ 0 then (h i (x i)).choose else 0
  let z := Finsupp.onFinset x.support y (fun i hi => by
    by_contra hni
    exact hi (by simp [y, Finsupp.notMem_support_iff.mp hni]))
  refine ⟨z, ?_⟩
  ext i
  by_cases hi : x i ≠ 0
  · simpa [z, y, hi] using (h i (x i)).choose_spec
  · simp_all [z, y]

theorem scale_surjective (k : ℝ → ℕ+) : Function.Surjective (scale k) :=
  scale_surjective_of k fun i => MO350Circle.onto (k i) (k i).pos

noncomputable def fiberEquivKer (k : ℝ → ℕ+) (y : ℝ →₀ AddCircle (1 : ℝ)) :
    (scale k) ⁻¹' {y} ≃ (scale k).ker :=
  AddMonoidHom.fiberEquivKerOfSurjective (scale_surjective k) y

theorem mk_fiber_scale (k : ℝ → ℕ+) (y : ℝ →₀ AddCircle (1 : ℝ)) :
    Cardinal.mk ((scale k) ⁻¹' {y}) = Cardinal.mk (scale k).ker :=
  Cardinal.mk_congr (fiberEquivKer k y)

abbrev C := AddCircle (1 : ℝ)
abbrev X := ℝ →₀ C

/-- The subspace topology inherited from the full product of circles. -/
noncomputable abbrev top : TopologicalSpace X :=
  TopologicalSpace.induced (fun x : X => (x : ℝ → C)) inferInstance

noncomputable scoped instance : TopologicalSpace X := top

theorem nontrivial_C : Nontrivial C := by
  refine ⟨⟨(0:C),((1/2:ℝ):C),?_⟩⟩
  intro h
  have hzero := h.symm
  rw [AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨n,hn⟩ := hzero
  have he : (2:ℝ)*(n:ℝ)=1 := by
    simp only [zsmul_eq_mul, mul_one] at hn
    linarith
  have : 2*n=(1:ℤ) := by exact_mod_cast he
  omega

theorem t2_X : T2Space X :=
  (show Topology.IsEmbedding (fun x : X => (x : ℝ → C)) from
    ⟨⟨rfl⟩,fun _ _ h => Finsupp.ext (congrFun h)⟩).t2Space

theorem continuous_coord (i : ℝ) : Continuous (fun x : X => x i) :=
  (continuous_apply i).comp (show Continuous (fun x : X => (x : ℝ → C)) from continuous_induced_dom)

theorem continuous_coords {Y : Type*} [TopologicalSpace Y] (f : Y → X)
    (hf : ∀ i, Continuous (fun x => f x i)) : Continuous f :=
  (continuous_induced_rng.mpr (continuous_pi hf))

theorem continuous_coord_nsmul (f : X → X) (m : ℝ → ℕ)
    (h : ∀ x i, f x i=m i • x i) : Continuous f := by
  apply continuous_coords
  intro i
  simp_rw [h]
  exact (continuous_nsmul (m i)).comp (continuous_coord i)

theorem connected_X : ConnectedSpace X := by
  classical
  let : PathConnectedSpace X := by
    refine ⟨⟨0⟩, ?_⟩
    intro x y
    let s := x.support ∪ y.support
    let g (t : unitInterval) (i : ℝ) : C :=
      if i ∈ s then (PathConnectedSpace.somePath (x i) (y i)) t else 0
    have hfin (t : unitInterval) : ∀ i, g t i ≠ 0 → i∈s := by
      intro i hi
      by_contra hi'
      exact hi (by simp [g,hi'])
    let γ (t : unitInterval) : X := Finsupp.onFinset s (g t) (hfin t)
    have he (t : unitInterval) (i : ℝ) : γ t i=g t i := Finsupp.onFinset_apply
    refine ⟨⟨⟨γ, continuous_coords γ (fun i => ?_)⟩,?_,?_⟩⟩
    · by_cases hi : i∈s
      · simpa only [he,g,if_pos hi] using (PathConnectedSpace.somePath (x i) (y i)).continuous
      · simpa only [he,g,if_neg hi] using (continuous_const : Continuous (fun _ : unitInterval => (0:C)))
    · apply Finsupp.ext
      intro i
      change γ 0 i=x i
      by_cases hi : i∈s
      · simp [he,g,hi]
      · have hx : i∉x.support := fun h => hi (Finset.mem_union_left _ h)
        simp [he,g,hi,Finsupp.notMem_support_iff.mp hx]
    · apply Finsupp.ext
      intro i
      change γ 1 i=y i
      by_cases hi : i∈s
      · simp [he,g,hi]
      · have hy : i∉y.support := fun h => hi (Finset.mem_union_right _ h)
        simp [he,g,hi,Finsupp.notMem_support_iff.mp hy]
  infer_instance

theorem mk_X : Cardinal.mk X = Cardinal.mk ℝ := by
  let : Nontrivial C := nontrivial_C
  rw [Cardinal.mk_finsupp_of_infinite]
  apply max_eq_left
  exact Cardinal.mk_le_of_surjective (f:=fun r : ℝ => (r : C)) QuotientAddGroup.mk_surjective

theorem infinite_X : Infinite X := by
  let : Nontrivial C := nontrivial_C
  obtain ⟨c,hc⟩ := exists_ne (0:C)
  exact Infinite.of_injective (fun i : ℝ => Finsupp.single i c) (Finsupp.single_left_injective hc)

end MO350

namespace MO350
noncomputable section
open scoped Classical

/-- Coordinates killed by multiplication by n. -/
abbrev Tor (A : Type) [AddCommGroup A] (n : ℕ) := {x : A // n • x = 0}
instance {A : Type} [AddCommGroup A] {n : ℕ} : Zero (Tor A n) :=
  ⟨⟨0, nsmul_zero n⟩⟩

/-- With weight n on S and unit weight elsewhere, the kernel is the direct
sum over S of the n-torsion of one coordinate. -/
theorem mk_selected_kernel {I A : Type} [AddCommGroup A] (S : Set I) (n : ℕ)
    (f : (I →₀ A) →+ (I →₀ A))
    (hf : ∀ x i, f x i = if i ∈ S then n • x i else x i) :
    Cardinal.mk f.ker = Cardinal.mk (S →₀ Tor A n) := by
  classical
  let extv (g : S →₀ Tor A n) : I →₀ A :=
    (g.mapRange Subtype.val rfl).extendDomain
  have ev (g : S →₀ Tor A n) (i : I) :
      extv g i = if h : i ∈ S then (g ⟨i,h⟩).val else 0 := by
    simp [extv, Finsupp.extendDomain_apply, Finsupp.mapRange_apply]
  let embed (g : S →₀ Tor A n) : f.ker := ⟨extv g, by
    apply Finsupp.ext
    intro i
    rw [hf, ev]
    by_cases hi : i ∈ S
    · simpa [hi] using (g ⟨i,hi⟩).property
    · simp [hi]⟩
  apply Eq.symm
  apply (Equiv.ofBijective embed ?_).cardinal_eq
  constructor
  · intro g h hh
    ext i
    have he := congrArg (fun z : f.ker => z.val i.val) hh
    change extv g i.val = extv h i.val at he
    simpa [ev, i.property] using he
  · intro x
    have hx : ∀ i, (if i ∈ S then n • x.val i else x.val i) = 0 := by
      intro i
      rw [← hf]
      exact DFunLike.congr_fun (show f x.val = 0 from x.property) i
    let gval (i : S) : Tor A n := ⟨x.val i.val, by simpa [i.property] using hx i.val⟩
    let g : S →₀ Tor A n := Finsupp.onFinset (x.val.subtypeDomain (· ∈ S)).support gval (by
      intro i hi
      apply Finsupp.mem_support_iff.mpr
      intro hz
      apply hi
      exact Subtype.ext hz)
    refine ⟨g, Subtype.ext (Finsupp.ext (fun i => ?_))⟩
    change extv g i = x.val i
    by_cases hi : i ∈ S
    · simp [ev, hi, g, gval, Finsupp.onFinset_apply]
    · simpa [ev, hi] using (hx i).symm
end
end MO350

namespace MO350
open Cardinal
open scoped Classical

/-- Prescribe the size of the kernel by choosing coordinates and weights. -/
theorem exists_scale (a : Cardinal.{0}) (ha : a ≠ 0) (hR : a ≤ Cardinal.mk ℝ) :
    ∃ k : ℝ → ℕ+, Cardinal.mk (scale k).ker = a := by
  classical
  have select (S : Set ℝ) (n : ℕ+) :
      Cardinal.mk (scale (fun i => if i ∈ S then n else 1)).ker =
      Cardinal.mk (S →₀ Tor UnitAddCircle n.val) := by
    apply mk_selected_kernel
    intro x i
    by_cases hi : i ∈ S <;> simp [hi]
  rcases lt_or_ge a ℵ₀ with hfin | hinf
  · obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hfin
    have hn : 0 < n := by contrapose! ha; simp [show n = 0 by omega]
    let m : ℕ+ := ⟨n,hn⟩
    let S : Set ℝ := {0}
    refine ⟨_, (select S m).trans ?_⟩
    change Cardinal.mk (({0} : Set ℝ) →₀ Tor UnitAddCircle m.val) = n
    rw [Cardinal.mk_finsupp_of_fintype, MO350Circle.cardinal_kernel m]
    simp [m]
  · obtain ⟨S, hs⟩ := Cardinal.le_mk_iff_exists_set.mp hR
    have : Infinite S := Cardinal.aleph0_le_mk_iff.mp (hs ▸ hinf)
    have ht : Cardinal.mk (Tor UnitAddCircle 2) = 2 := MO350Circle.cardinal_kernel 2
    have : Nontrivial (Tor UnitAddCircle 2) := Cardinal.one_lt_iff_nontrivial.mp (by rw [ht]; norm_num)
    refine ⟨_, (select S 2).trans ?_⟩
    change Cardinal.mk (S →₀ Tor UnitAddCircle 2) = a
    rw [Cardinal.mk_finsupp_of_infinite, ht, hs, max_eq_left]
    exact le_trans (Cardinal.natCast_lt_aleph0 (n := 2)).le hinf
end MO350

open scoped MO350

theorem OMA.solution : type_of% @OMA.S_mo_350003.main := by
  refine ⟨MO350.X, MO350.top, MO350.connected_X, MO350.t2_X, MO350.infinite_X, ?_⟩
  intro a ha hx
  obtain ⟨k, hk⟩ := MO350.exists_scale a ha (MO350.mk_X ▸ hx)
  refine ⟨MO350.scale k, MO350.continuous_coord_nsmul _ (fun i => (k i : ℕ)) (MO350.scale_apply k), ?_⟩
  exact fun y => (MO350.mk_fiber_scale k y).trans hk
