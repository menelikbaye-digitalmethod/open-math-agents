import Mathlib

/-!
# Finite generation of Hecke algebras of compactly generated t.d.l.c. groups

Source: https://mathoverflow.net/questions/504793

Question: Let `G` be a locally compact totally disconnected group. Fix a compact open subgroup
`K` and consider the Hecke algebra `H_K` of all `K`-bi-invariant functions of compact support.
Suppose that `G` is compactly generated as a topological group, i.e., there exists a compact
subset `C ⊆ G` which generates `G` as a group. Is it true that `H_K` is finitely generated?

Formalization notes:
* `G` is a Hausdorff (`T2Space`) locally compact totally disconnected topological group.
* `CompactOpenSubgroup G` bundles a subgroup `K` of `G` together with proofs that its underlying
  set is open and compact.
* `HeckeAlgebra G K` consists of `K`-bi-invariant functions `G → ℂ` with compact support
  (`HasCompactSupport`). Since `K` is open, any `K`-bi-invariant function is locally constant and
  its support is a finite union of left cosets of `K`.
* Multiplication on `HeckeAlgebra G K` is convolution normalized so that `K` has left Haar
  measure `1`: `(f * g)(x) = ∑ᶠ q : G ⧸ K, f(q) * g(q⁻¹ * x)`.
* Finite generation of `H_K` as a `ℂ`-algebra is stated using `Algebra.FiniteType ℂ`.
-/

namespace OMA.S_mo_504793

open scoped Pointwise

/-- A compact open subgroup of a topological group. -/
structure CompactOpenSubgroup (G : Type*) [Group G] [TopologicalSpace G] extends Subgroup G where
  isOpen' : IsOpen (carrier : Set G)
  isCompact' : IsCompact (carrier : Set G)

/-- The Hecke algebra `H_K` of `K`-bi-invariant compactly supported functions `G → ℂ`. -/
structure HeckeAlgebra (G : Type*) [Group G] [TopologicalSpace G]
    (K : CompactOpenSubgroup G) where
  toFun : G → ℂ
  left_inv : ∀ k ∈ K.toSubgroup, ∀ x, toFun (k * x) = toFun x
  right_inv : ∀ x, ∀ k ∈ K.toSubgroup, toFun (x * k) = toFun x
  compact_support : HasCompactSupport toFun

section Instances

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : CompactOpenSubgroup G}

/-- The summand `y ↦ f(y) * g(y⁻¹ * x)`, well-defined on left cosets `G ⧸ K`. -/
def convTerm (f g : HeckeAlgebra G K) (x : G) (q : G ⧸ K.toSubgroup) : ℂ :=
  Quotient.liftOn' q (fun y => f.toFun y * g.toFun (y⁻¹ * x)) (by
    intro a b hab
    rw [QuotientGroup.leftRel_apply] at hab
    have h1 : f.toFun b = f.toFun a := by
      have hb : b = a * (a⁻¹ * b) := by group
      rw [hb, f.right_inv a (a⁻¹ * b) hab]
    have h2 : g.toFun (b⁻¹ * x) = g.toFun (a⁻¹ * x) := by
      have hbx : b⁻¹ * x = (a⁻¹ * b)⁻¹ * (a⁻¹ * x) := by group
      rw [hbx, g.left_inv (a⁻¹ * b)⁻¹ (K.toSubgroup.inv_mem hab) (a⁻¹ * x)]
    rw [h1, h2])

/-- Convolution of two elements of `HeckeAlgebra G K`, summing over left cosets `G ⧸ K`. -/
noncomputable def convFun (f g : HeckeAlgebra G K) (x : G) : ℂ :=
  ∑ᶠ q : G ⧸ K.toSubgroup, convTerm f g x q

instance : Zero (HeckeAlgebra G K) where
  zero :=
    { toFun := 0
      left_inv := fun _ _ _ => rfl
      right_inv := fun _ _ _ => rfl
      compact_support := HasCompactSupport.zero }

instance : Add (HeckeAlgebra G K) where
  add f g :=
    { toFun := fun x => f.toFun x + g.toFun x
      left_inv := fun k hk x => by rw [f.left_inv k hk x, g.left_inv k hk x]
      right_inv := fun x k hk => by rw [f.right_inv x k hk, g.right_inv x k hk]
      compact_support := f.compact_support.add g.compact_support }

instance : Neg (HeckeAlgebra G K) where
  neg f :=
    { toFun := fun x => -f.toFun x
      left_inv := fun k hk x => by rw [f.left_inv k hk x]
      right_inv := fun x k hk => by rw [f.right_inv x k hk]
      compact_support := f.compact_support.neg }

instance : Sub (HeckeAlgebra G K) where
  sub f g :=
    { toFun := fun x => f.toFun x - g.toFun x
      left_inv := fun k hk x => by rw [f.left_inv k hk x, g.left_inv k hk x]
      right_inv := fun x k hk => by rw [f.right_inv x k hk, g.right_inv x k hk]
      compact_support := f.compact_support.sub g.compact_support }

instance : SMul ℂ (HeckeAlgebra G K) where
  smul c f :=
    { toFun := fun x => c * f.toFun x
      left_inv := fun k hk x => by rw [f.left_inv k hk x]
      right_inv := fun x k hk => by rw [f.right_inv x k hk]
      compact_support := f.compact_support.mul_left }

noncomputable instance : One (HeckeAlgebra G K) where
  one :=
    { toFun := Set.indicator (K.toSubgroup : Set G) (fun _ => 1)
      left_inv := fun k hk x => by
        by_cases hx : x ∈ K.toSubgroup
        · simp [Set.indicator, hx, K.toSubgroup.mul_mem hk hx]
        · have hkx : k * x ∉ K.toSubgroup := fun h => hx (by
            have : x = k⁻¹ * (k * x) := by group
            rw [this]
            exact K.toSubgroup.mul_mem (K.toSubgroup.inv_mem hk) h)
          simp [Set.indicator, hx, hkx]
      right_inv := fun x k hk => by
        by_cases hx : x ∈ K.toSubgroup
        · simp [Set.indicator, hx, K.toSubgroup.mul_mem hx hk]
        · have hxk : x * k ∉ K.toSubgroup := fun h => hx (by
            have : x = (x * k) * k⁻¹ := by group
            rw [this]
            exact K.toSubgroup.mul_mem h (K.toSubgroup.inv_mem hk))
          simp [Set.indicator, hx, hxk]
      compact_support := by
        rw [HasCompactSupport, tsupport]
        have hsupp : Function.support (Set.indicator (K.toSubgroup : Set G) (fun _ => (1 : ℂ))) =
            (K.toSubgroup : Set G) := by
          ext x
          by_cases hx : x ∈ K.toSubgroup <;> simp [hx]
        rw [hsupp, (K.toSubgroup.isClosed_of_isOpen K.isOpen').closure_eq]
        exact K.isCompact' }

noncomputable instance : Mul (HeckeAlgebra G K) where
  mul f g :=
    { toFun := convFun f g
      left_inv := fun k hk x => by
        dsimp [convFun]
        have heq : (∑ᶠ q : G ⧸ K.toSubgroup, convTerm f g (k * x) ((MulAction.toPerm k) q)) =
            ∑ᶠ q : G ⧸ K.toSubgroup, convTerm f g (k * x) q :=
          finsum_comp (MulAction.toPerm k) (MulAction.toPerm k).bijective
        rw [← heq]
        refine finsum_congr fun q => ?_
        refine Quotient.inductionOn' q fun y => ?_
        change convTerm f g (k * x) (QuotientGroup.mk (k * y)) = convTerm f g x (QuotientGroup.mk y)
        dsimp [convTerm]
        have h1 : f.toFun (k * y) = f.toFun y := f.left_inv k hk y
        have h2 : (k * y)⁻¹ * (k * x) = y⁻¹ * x := by group
        rw [h1, h2]
      right_inv := fun x k hk => by
        dsimp [convFun]
        refine finsum_congr fun q => ?_
        refine Quotient.inductionOn' q fun y => ?_
        dsimp [convTerm]
        rw [← mul_assoc, g.right_inv (y⁻¹ * x) k hk]
      compact_support := by
        have hclosed : IsClosed (Function.support (convFun f g)) := by
          rw [← isOpen_compl_iff]
          refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
          have hfx : convFun f g x = 0 := by simpa [Function.mem_support] using hx
          have hopen : IsOpen ((fun y => x * y) '' (K.toSubgroup : Set G)) :=
            (Homeomorph.mulLeft x).isOpenMap _ K.isOpen'
          have hxmem : x ∈ (fun y => x * y) '' (K.toSubgroup : Set G) :=
            ⟨1, K.toSubgroup.one_mem, mul_one x⟩
          refine Filter.mem_of_superset (hopen.mem_nhds hxmem) ?_
          rintro z ⟨k, hk, rfl⟩
          simp only [Set.mem_compl_iff, Function.mem_support, not_not]
          have hright : convFun f g (x * k) = convFun f g x := by
            dsimp [convFun]
            refine finsum_congr fun q => ?_
            refine Quotient.inductionOn' q fun y => ?_
            dsimp [convTerm]
            rw [← mul_assoc, g.right_inv (y⁻¹ * x) k hk]
          rw [hright, hfx]
        have hsub : Function.support (convFun f g) ⊆ tsupport f.toFun * tsupport g.toFun := by
          intro x hx
          have hne : convFun f g x ≠ 0 := hx
          dsimp [convFun] at hne
          by_contra hnot
          apply hne
          refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
          refine Quotient.inductionOn' q fun y => ?_
          dsimp [convTerm]
          by_cases hfy : f.toFun y = 0
          · simp [hfy]
          · by_cases hgy : g.toFun (y⁻¹ * x) = 0
            · simp [hgy]
            · exfalso
              apply hnot
              exact ⟨y, subset_tsupport f.toFun hfy, y⁻¹ * x,
                subset_tsupport g.toFun hgy, by group⟩
        rw [HasCompactSupport, tsupport, hclosed.closure_eq]
        exact (f.compact_support.mul g.compact_support).of_isClosed_subset hclosed hsub }

noncomputable instance : Ring (HeckeAlgebra G K) where
  add_assoc a b c := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact add_assoc _ _ _
  zero_add a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact zero_add _
  add_zero a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact neg_add_cancel _
  add_comm a b := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact add_comm _ _
  sub_eq_add_neg a b := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact sub_eq_add_neg _ _
  left_distrib a b c := by
    have hdisc : DiscreteTopology (G ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen'
    have hfin : ∀ (f g : HeckeAlgebra G K) (x : G),
        (Function.support (convTerm f g x)).Finite := by
      intro f g x
      refine ((f.compact_support.image continuous_quotient_mk').finite_of_discrete).subset ?_
      intro q hq
      refine Quotient.inductionOn' q (fun y hy => ?_) hq
      simp only [Function.mem_support] at hy
      have hfy : f.toFun y ≠ 0 := fun h0 => hy (by change f.toFun y * g.toFun (y⁻¹ * x) = 0; simp [h0])
      exact ⟨y, subset_tsupport f.toFun hfy, rfl⟩
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext
    funext x
    change convFun a (b + c) x = convFun a b x + convFun a c x
    dsimp [convFun]
    rw [← finsum_add_distrib (hfin a b x) (hfin a c x)]
    refine finsum_congr fun q => ?_
    refine Quotient.inductionOn' q fun y => ?_
    exact mul_add _ _ _
  right_distrib a b c := by
    have hdisc : DiscreteTopology (G ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen'
    have hfin : ∀ (f g : HeckeAlgebra G K) (x : G),
        (Function.support (convTerm f g x)).Finite := by
      intro f g x
      refine ((f.compact_support.image continuous_quotient_mk').finite_of_discrete).subset ?_
      intro q hq
      refine Quotient.inductionOn' q (fun y hy => ?_) hq
      simp only [Function.mem_support] at hy
      have hfy : f.toFun y ≠ 0 := fun h0 => hy (by change f.toFun y * g.toFun (y⁻¹ * x) = 0; simp [h0])
      exact ⟨y, subset_tsupport f.toFun hfy, rfl⟩
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext
    funext x
    change convFun (a + b) c x = convFun a c x + convFun b c x
    dsimp [convFun]
    rw [← finsum_add_distrib (hfin a c x) (hfin b c x)]
    refine finsum_congr fun q => ?_
    refine Quotient.inductionOn' q fun y => ?_
    exact add_mul _ _ _
  zero_mul a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x
    change convFun 0 a x = 0
    dsimp [convFun]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    refine Quotient.inductionOn' q fun y => ?_
    exact zero_mul _
  mul_zero a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x
    change convFun a 0 x = 0
    dsimp [convFun]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    refine Quotient.inductionOn' q fun y => ?_
    exact mul_zero _
  one_mul a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x
    change convFun 1 a x = a.toFun x
    dsimp [convFun]
    rw [finsum_eq_single _ (QuotientGroup.mk (1 : G))]
    · change Set.indicator (K.toSubgroup : Set G) (fun _ => (1 : ℂ)) 1 * a.toFun (1⁻¹ * x) = a.toFun x
      simp [Set.indicator, K.toSubgroup.one_mem]
    · intro q hq
      refine Quotient.inductionOn' q (fun y hy => ?_) hq
      have hyK : y ∉ K.toSubgroup := by
        intro hmem
        apply hy
        rw [QuotientGroup.eq]
        simpa using K.toSubgroup.inv_mem hmem
      change Set.indicator (K.toSubgroup : Set G) (fun _ => (1 : ℂ)) y * a.toFun (y⁻¹ * x) = 0
      simp [Set.indicator, hyK]
  mul_one a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x
    change convFun a 1 x = a.toFun x
    dsimp [convFun]
    rw [finsum_eq_single _ (QuotientGroup.mk x)]
    · change a.toFun x * Set.indicator (K.toSubgroup : Set G) (fun _ => (1 : ℂ)) (x⁻¹ * x) = a.toFun x
      simp [Set.indicator, K.toSubgroup.one_mem]
    · intro q hq
      refine Quotient.inductionOn' q (fun y hy => ?_) hq
      have hyxK : y⁻¹ * x ∉ K.toSubgroup := by
        intro hmem
        apply hy
        rw [QuotientGroup.eq]
        exact hmem
      change a.toFun y * Set.indicator (K.toSubgroup : Set G) (fun _ => (1 : ℂ)) (y⁻¹ * x) = 0
      simp [Set.indicator, hyxK]
  mul_assoc f g h := by
    have hdisc : DiscreteTopology (G ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen'
    have hSf : ((QuotientGroup.mk : G → G ⧸ K.toSubgroup) '' tsupport f.toFun).Finite :=
      (f.compact_support.image continuous_quotient_mk').finite_of_discrete
    have hSfg : ((QuotientGroup.mk : G → G ⧸ K.toSubgroup) ''
        (tsupport f.toFun * tsupport g.toFun)).Finite :=
      ((f.compact_support.mul g.compact_support).image continuous_quotient_mk').finite_of_discrete
    let Sf : Finset (G ⧸ K.toSubgroup) := hSf.toFinset
    let Sfg : Finset (G ⧸ K.toSubgroup) := hSfg.toFinset
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v he; cases u; cases v; cases he; rfl
    apply hext
    funext x
    change convFun (f * g) h x = convFun f (g * h) x
    let B : G ⧸ K.toSubgroup → G ⧸ K.toSubgroup → ℂ := fun p q =>
      Quotient.liftOn' p (fun y =>
        Quotient.liftOn' q (fun u => f.toFun y * g.toFun (y⁻¹ * u) * h.toFun (u⁻¹ * x)) (by
          intro u1 u2 hu
          rw [QuotientGroup.leftRel_apply] at hu
          have h1 : g.toFun (y⁻¹ * u2) = g.toFun (y⁻¹ * u1) := by
            have : y⁻¹ * u2 = (y⁻¹ * u1) * (u1⁻¹ * u2) := by group
            rw [this, g.right_inv (y⁻¹ * u1) (u1⁻¹ * u2) hu]
          have h2 : h.toFun (u2⁻¹ * x) = h.toFun (u1⁻¹ * x) := by
            have : u2⁻¹ * x = (u1⁻¹ * u2)⁻¹ * (u1⁻¹ * x) := by group
            rw [this, h.left_inv (u1⁻¹ * u2)⁻¹ (K.toSubgroup.inv_mem hu) (u1⁻¹ * x)]
          rw [h1, h2])) (by
        intro y1 y2 hy
        rw [QuotientGroup.leftRel_apply] at hy
        refine Quotient.inductionOn' q fun u => ?_
        have h1 : f.toFun y2 = f.toFun y1 := by
          have : y2 = y1 * (y1⁻¹ * y2) := by group
          rw [this, f.right_inv y1 (y1⁻¹ * y2) hy]
        have h2 : g.toFun (y2⁻¹ * u) = g.toFun (y1⁻¹ * u) := by
          have : y2⁻¹ * u = (y1⁻¹ * y2)⁻¹ * (y1⁻¹ * u) := by group
          rw [this, g.left_inv (y1⁻¹ * y2)⁻¹ (K.toSubgroup.inv_mem hy) (y1⁻¹ * u)]
        change f.toFun y1 * g.toFun (y1⁻¹ * u) * h.toFun (u⁻¹ * x) =
          f.toFun y2 * g.toFun (y2⁻¹ * u) * h.toFun (u⁻¹ * x)
        rw [h1, h2])
    have hL1 : convFun (f * g) h x = ∑ q ∈ Sfg, convTerm (f * g) h x q := by
      dsimp [convFun]
      refine finsum_eq_sum_of_support_subset _ ?_
      intro q hq
      refine Quotient.inductionOn' q (fun u hu => ?_) hq
      simp only [Function.mem_support] at hu
      have hfg : convFun f g u ≠ 0 := fun h0 => hu (by
        change convFun f g u * h.toFun (u⁻¹ * x) = 0; simp [h0])
      dsimp [convFun] at hfg
      have hex : ∃ p, convTerm f g u p ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hfg (finsum_eq_zero_of_forall_eq_zero hall)
      obtain ⟨p, hp⟩ := hex
      refine Quotient.inductionOn' p (fun y hy => ?_) hp
      have hfy : f.toFun y ≠ 0 := fun h0 => hy (by change f.toFun y * g.toFun (y⁻¹ * u) = 0; simp [h0])
      have hgy : g.toFun (y⁻¹ * u) ≠ 0 := fun h0 => hy (by change f.toFun y * g.toFun (y⁻¹ * u) = 0; simp [h0])
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨u, ⟨y, subset_tsupport f.toFun hfy, y⁻¹ * u, subset_tsupport g.toFun hgy, by group⟩, rfl⟩
    have hL2 : ∀ q ∈ Sfg, convTerm (f * g) h x q = ∑ p ∈ Sf, B p q := by
      intro q _
      refine Quotient.inductionOn' q fun u => ?_
      change convFun f g u * h.toFun (u⁻¹ * x) = ∑ p ∈ Sf, B p (QuotientGroup.mk u)
      dsimp [convFun]
      rw [finsum_mul]
      have hfun : (fun p => convTerm f g u p * h.toFun (u⁻¹ * x)) =
          (fun p => B p (QuotientGroup.mk u)) := by
        funext p
        refine Quotient.inductionOn' p fun y => rfl
      rw [hfun]
      refine finsum_eq_sum_of_support_subset _ ?_
      intro p hp
      refine Quotient.inductionOn' p (fun y hy => ?_) hp
      simp only [Function.mem_support] at hy
      have hfy : f.toFun y ≠ 0 := fun h0 => hy (by
        change f.toFun y * g.toFun (y⁻¹ * u) * h.toFun (u⁻¹ * x) = 0; simp [h0])
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨y, subset_tsupport f.toFun hfy, rfl⟩
    have hR1 : convFun f (g * h) x = ∑ p ∈ Sf, convTerm f (g * h) x p := by
      dsimp [convFun]
      refine finsum_eq_sum_of_support_subset _ ?_
      intro p hp
      refine Quotient.inductionOn' p (fun y hy => ?_) hp
      simp only [Function.mem_support] at hy
      have hfy : f.toFun y ≠ 0 := fun h0 => hy (by
        change f.toFun y * convFun g h (y⁻¹ * x) = 0; simp [h0])
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨y, subset_tsupport f.toFun hfy, rfl⟩
    have hR2 : ∀ p ∈ Sf, convTerm f (g * h) x p = ∑ q ∈ Sfg, B p q := by
      intro p _
      refine Quotient.inductionOn' p fun y => ?_
      change f.toFun y * convFun g h (y⁻¹ * x) = ∑ q ∈ Sfg, B (QuotientGroup.mk y) q
      dsimp [convFun]
      rw [mul_finsum]
      have heq : (∑ᶠ q : G ⧸ K.toSubgroup,
          f.toFun y * convTerm g h (y⁻¹ * x) ((MulAction.toPerm y⁻¹) q)) =
          ∑ᶠ v : G ⧸ K.toSubgroup, f.toFun y * convTerm g h (y⁻¹ * x) v :=
        finsum_comp (g := fun v => f.toFun y * convTerm g h (y⁻¹ * x) v)
          (MulAction.toPerm y⁻¹) (MulAction.toPerm y⁻¹).bijective
      rw [← heq]
      have hcongr : (∑ᶠ q : G ⧸ K.toSubgroup,
          f.toFun y * convTerm g h (y⁻¹ * x) ((MulAction.toPerm y⁻¹) q)) =
          ∑ᶠ q : G ⧸ K.toSubgroup, B (QuotientGroup.mk y) q := by
        refine finsum_congr fun q => ?_
        refine Quotient.inductionOn' q fun u => ?_
        change f.toFun y * (g.toFun (y⁻¹ * u) * h.toFun ((y⁻¹ * u)⁻¹ * (y⁻¹ * x))) =
          f.toFun y * g.toFun (y⁻¹ * u) * h.toFun (u⁻¹ * x)
        have hu : (y⁻¹ * u)⁻¹ * (y⁻¹ * x) = u⁻¹ * x := by group
        rw [hu, mul_assoc]
      rw [hcongr]
      refine finsum_eq_sum_of_support_subset _ ?_
      intro q hq
      refine Quotient.inductionOn' q (fun u hu => ?_) hq
      simp only [Function.mem_support] at hu
      have hfy : f.toFun y ≠ 0 := fun h0 => hu (by
        change f.toFun y * g.toFun (y⁻¹ * u) * h.toFun (u⁻¹ * x) = 0; simp [h0])
      have hgy : g.toFun (y⁻¹ * u) ≠ 0 := fun h0 => hu (by
        change f.toFun y * g.toFun (y⁻¹ * u) * h.toFun (u⁻¹ * x) = 0; simp [h0])
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨u, ⟨y, subset_tsupport f.toFun hfy, y⁻¹ * u, subset_tsupport g.toFun hgy, by group⟩, rfl⟩
    rw [hL1, Finset.sum_congr rfl hL2, Finset.sum_comm, hR1, Finset.sum_congr rfl hR2]

instance : Module ℂ (HeckeAlgebra G K) where
  one_smul a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact one_mul _
  mul_smul r s a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact mul_assoc _ _ _
  smul_zero r := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact mul_zero _
  smul_add r a b := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact mul_add _ _ _
  add_smul r s a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact add_mul _ _ _
  zero_smul a := by
    have hext : ∀ {u v : HeckeAlgebra G K}, u.toFun = v.toFun → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    apply hext; funext x; exact zero_mul _

noncomputable instance : Algebra ℂ (HeckeAlgebra G K) :=
  Algebra.ofModule
    (fun c f g => by
      have hext : ∀ {a b : HeckeAlgebra G K}, a.toFun = b.toFun → a = b := by
        intro a b hab; cases a; cases b; cases hab; rfl
      apply hext
      funext x
      change convFun (c • f) g x = c * convFun f g x
      dsimp [convFun]
      rw [mul_finsum]
      refine finsum_congr fun q => ?_
      refine Quotient.inductionOn' q fun y => ?_
      exact mul_assoc _ _ _)
    (fun c f g => by
      have hext : ∀ {a b : HeckeAlgebra G K}, a.toFun = b.toFun → a = b := by
        intro a b hab; cases a; cases b; cases hab; rfl
      apply hext
      funext x
      change convFun f (c • g) x = c * convFun f g x
      dsimp [convFun]
      rw [mul_finsum]
      refine finsum_congr fun q => ?_
      refine Quotient.inductionOn' q fun y => ?_
      change f.toFun y * (c * g.toFun (y⁻¹ * x)) = c * (f.toFun y * g.toFun (y⁻¹ * x))
      ring)

end Instances

/-- Does every compactly generated locally compact totally disconnected Hausdorff group `G`
with a compact open subgroup `K` have a finitely generated Hecke algebra `H_K`? -/
theorem main :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
      (K : CompactOpenSubgroup G),
      (∃ C : Set G, IsCompact C ∧ Subgroup.closure C = ⊤) →
      Algebra.FiniteType ℂ (HeckeAlgebra G K) := by
  sorry

end OMA.S_mo_504793
