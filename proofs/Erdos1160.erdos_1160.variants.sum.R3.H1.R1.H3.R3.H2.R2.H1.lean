import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R2
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.RingTheory.Artinian.Algebra
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Order.WellFounded
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.FieldTheory.Finiteness
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finite.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Pi.Lemmas


-- Credit: the chief-series / cohomology development (everything in namespace Erdos1160ChiefSeries up to
-- SimpleClass) and the recursion over minimal normal subgroups are from the merged proof of
-- Erdos1160.erdos_1160.variants.sum.R2.H2.R1.H3.R1.H2.R1.H1.R1.H3.R1.H3 (pull request 47220, @DPS0340).
-- Here the recursion marked_profile_recursive_bound is repeated for a family of marked classes that is
-- closed under quotients (marked_profile_recursive_bound_S); the family is the groups with a solvable normal
-- subgroup R such that [G:R]^2 <= m+1, whose radical-free members have order <= sqrt(m+1) and are counted
-- directly (marked_class_count_small, radicalFree_Q_count). No classification of finite simple groups is used.
open scoped BigOperators

namespace Erdos1160ChiefSeries

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

private def d₁ (b : G → G → M) (x y z : G) : M := b y z - b x z + b x y

private def d₂ (c : G → G → G → M) (w x y z : G) : M :=
  c x y z - c w y z + c w x z - c w x y

private theorem extend_primitive (P : Subgroup G) (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g : P) (x y : G), B (g*x) (g*y) = (g : G) • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let r (x : G) : P := ⟨x * (QuotientGroup.mk x⁻¹ : G ⧸ P).out, by
    have h := (QuotientGroup.out_eq' (QuotientGroup.mk x⁻¹ : G ⧸ P)).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp h⟩
  have equiv_r (g : P) (x : G) : r ((g:G)*x) = g * r x := by
    apply Subtype.ext
    have hq : (QuotientGroup.mk ((g:G)*x)⁻¹ : G ⧸ P) = QuotientGroup.mk x⁻¹ := by
      apply QuotientGroup.eq.mpr
      simp [mul_assoc, g.property]
    change ((g : G)*x) * (QuotientGroup.mk ((g:G)*x)⁻¹ : G ⧸ P).out =
      (g : G) * (x * (QuotientGroup.mk x⁻¹ : G ⧸ P).out)
    rw [hq, mul_assoc]
  let B (x y : G) := b (r x) (r y) + c (r x) x y - c (r x) (r y) y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    simp only [B, equiv_r, equiv_b, Subgroup.coe_mul, equiv_c, smul_add, smul_sub]
  · intro x y z
    have h₁ := closed (r x) x y z
    have h₂ := closed (r x) (r y) y z
    have h₃ := closed (r x) (r y) (r z) z
    have h₄ := primitive (r x) (r y) (r z)
    unfold d₂ at h₁ h₂ h₃
    unfold d₁ at h₄ ⊢
    change B y z - B x z + B x y = _
    calc
      _ = (b (r y) (r z) - b (r x) (r z) + b (r x) (r y)) +
          (c x y z - c (r x) (r y) (r z)) -
          (c x y z - c (r x) y z + c (r x) x z - c (r x) x y) +
          (c (r y) y z - c (r x) y z + c (r x) (r y) z - c (r x) (r y) y) -
          (c (r y) (r z) z - c (r x) (r z) z + c (r x) (r y) z -
            c (r x) (r y) (r z)) := by dsimp [B]; abel
      _ = _ := by rw [h₁, h₂, h₃, h₄]; abel

private theorem average_primitive (P : Subgroup G) [Fintype (G ⧸ P)] (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (b : G → G → M)
    (equiv_b : ∀ (g : P) (x y : G), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g x y : G), B (g*x) (g*y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = Fintype.card (G ⧸ P) • c x y z) := by
  classical
  let t (g x y : G) := g • b (g⁻¹*x) (g⁻¹*y)
  let f (q : G ⧸ P) (x y : G) := t q.out x y
  have ht (g h x y : G) : t (g*h) (g*x) (g*y) = g • t h x y := by
    simp [t, mul_smul, mul_assoc]
  have hf (g x y : G) : f (QuotientGroup.mk g) x y = t g x y := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (s := P) g
    change t (QuotientGroup.mk g : G ⧸ P).out x y = _
    rw [hh]
    simp only [t, mul_inv_rev, mul_assoc, mul_smul]
    exact congrArg (g • ·) (by
      have h' := equiv_b h⁻¹ (g⁻¹*x) (g⁻¹*y)
      change b ((h : G)⁻¹*(g⁻¹*x)) ((h : G)⁻¹*(g⁻¹*y)) =
        (h : G)⁻¹ • b (g⁻¹*x) (g⁻¹*y) at h'
      rw [h']
      simp)
  let B (x y : G) := ∑ q : G ⧸ P, f q x y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    have transport (q : G ⧸ P) : f (g • q) (g*x) (g*y) = g • f q x y := by
      induction q using Quotient.inductionOn' with
      | _ h =>
        change f (QuotientGroup.mk (g*h)) (g*x) (g*y) = g • f (QuotientGroup.mk h) x y
        rw [hf, hf, ht]
    calc
      B (g*x) (g*y) = ∑ q : G ⧸ P, f (g • q) (g*x) (g*y) :=
        (Equiv.sum_comp (MulAction.toPerm g : (G ⧸ P) ≃ (G ⧸ P))
          (fun q => f q (g*x) (g*y))).symm
      _ = g • B x y := by simp only [transport, B, Finset.smul_sum]
  · intro x y z
    unfold d₁
    change (∑ q : G ⧸ P, f q y z) - (∑ q : G ⧸ P, f q x z) +
      (∑ q : G ⧸ P, f q x y) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have local_eq (q : G ⧸ P) : f q y z - f q x z + f q x y = c x y z := by
      change t q.out y z - t q.out x z + t q.out x y = _
      simp only [t, ← smul_sub, ← smul_add]
      rw [← d₁, primitive, ← equiv_c]
      simp
    simp [local_eq]

theorem scaled_primitive_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g x y : G), B (g*x) (g*y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = Fintype.card (G ⧸ P) • c x y z) := by
  obtain ⟨B, equiv_B, primitive_B⟩ := extend_primitive P c equiv_c closed b equiv_b primitive
  exact average_primitive P c equiv_c B equiv_B primitive_B

/-- A homogeneous coboundary on a subgroup lifts when the index is invertible on the coefficients. -/
theorem primitive_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (c : G → G → G → M)
    (equiv_c : ∀ g x y z, c (g*x) (g*y) (g*z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g*x) (g*y) = (g : G) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : G → G → M,
      (∀ (g x y : G), B (g*x) (g*y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let n := Fintype.card (G ⧸ P)
  obtain ⟨B, equiv_B, primitive_B⟩ := scaled_primitive_of_restriction P c equiv_c closed b equiv_b primitive
  have preimage (x y : G) : ∃ m : M, n • m = B x y := index_invertible.2 (B x y)
  choose A hA using preimage
  refine ⟨A, ?_, ?_⟩
  · intro g x y
    apply index_invertible.1
    change n • A (g*x) (g*y) = n • (g • A x y)
    rw [hA, smul_comm n g, hA, equiv_B]
  · intro x y z
    apply index_invertible.1
    change n • (A y z - A x z + A x y) = n • c x y z
    rw [nsmul_add, nsmul_sub, hA, hA, hA]
    exact primitive_B x y z

/-- In degree two, a coboundary on a subgroup of invertible index is a global coboundary. -/
theorem two_cocycle_coboundary_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (c : G → G → M)
    (cocycle : ∀ x y z, x • c y z - c (x*y) z + c x (y*z) - c x y = 0)
    (b : P → M)
    (local_coboundary : ∀ x y : P, (x : G) • b y - b (x*y) + b x = c x y) :
    ∃ B : G → M, ∀ x y, x • B y - B (x*y) + B x = c x y := by
  let C (x y z : G) := x • c (x⁻¹*y) (y⁻¹*z)
  let bP (x y : P) := (x : G) • b (x⁻¹*y)
  have equiv_C (g x y z : G) : C (g*x) (g*y) (g*z) = g • C x y z := by
    simp [C, mul_assoc, mul_smul]
  have closed_C (w x y z : G) : d₂ C w x y z = 0 := by
    have h := congrArg (w • ·) (cocycle (w⁻¹*x) (x⁻¹*y) (y⁻¹*z))
    simpa [d₂, C, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  have equiv_bP (g x y : P) : bP (g*x) (g*y) = (g : G) • bP x y := by
    simp [bP, Subgroup.coe_mul, mul_assoc, mul_smul]
  have primitive_bP (x y z : P) : d₁ bP x y z = C x y z := by
    have h := congrArg ((x : G) • ·) (local_coboundary (x⁻¹*y) (y⁻¹*z))
    simpa [d₁, C, bP, Subgroup.coe_mul, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  obtain ⟨B, equiv_B, hB⟩ := primitive_of_restriction P index_invertible C equiv_C closed_C
    bP equiv_bP primitive_bP
  refine ⟨B 1, fun x y => ?_⟩
  have h := hB 1 x (x*y)
  have hxy : B x (x*y) = x • B 1 y := by simpa using equiv_B x 1 y
  simpa [d₁, C, hxy] using h

private theorem two_cocycles_equiv_of_restriction (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (c₁ c₂ : G → G → M)
    (closed₁ : ∀ x y z, x • c₁ y z - c₁ (x*y) z + c₁ x (y*z) - c₁ x y = 0)
    (closed₂ : ∀ x y z, x • c₂ y z - c₂ (x*y) z + c₂ x (y*z) - c₂ x y = 0)
    (b : P → M)
    (same : ∀ x y : P, (x : G) • b y - b (x*y) + b x = c₁ x y - c₂ x y) :
    ∃ B : G → M, ∀ x y, x • B y - B (x*y) + B x = c₁ x y - c₂ x y := by
  apply two_cocycle_coboundary_of_restriction P index_invertible (fun x y => c₁ x y - c₂ x y)
    _ b same
  intro x y z
  simp only [smul_sub]
  calc
    _ = (x • c₁ y z - c₁ (x*y) z + c₁ x (y*z) - c₁ x y) -
        (x • c₂ y z - c₂ (x*y) z + c₂ x (y*z) - c₂ x y) := by abel
    _ = 0 := by rw [closed₁, closed₂, sub_zero]

private theorem crossed_products_comparison {X Y : Type*} [Group X] [Group Y]
    (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (coordX : X ≃ M × G) (coordY : Y ≃ M × G)
    (c₁ c₂ : G → G → M)
    (closed₁ : ∀ x y z, x • c₁ y z - c₁ (x*y) z + c₁ x (y*z) - c₁ x y = 0)
    (closed₂ : ∀ x y z, x • c₂ y z - c₂ (x*y) z + c₂ x (y*z) - c₂ x y = 0)
    (mulX : ∀ x y,
      coordX (x*y) = let a := coordX x; let b := coordX y;
        (a.1 + a.2 • b.1 + c₁ a.2 b.2, a.2*b.2))
    (mulY : ∀ x y,
      coordY (x*y) = let a := coordY x; let b := coordY y;
        (a.1 + a.2 • b.1 + c₂ a.2 b.2, a.2*b.2))
    (b : P → M)
    (same : ∀ x y : P, (x : G) • b y - b (x*y) + b x = c₁ x y - c₂ x y) :
    ∃ e : X ≃* Y, ∃ B : G → M,
      (∀ g h, g • B h - B (g*h) + B g = c₁ g h - c₂ g h) ∧
      (∀ x, coordY (e x) = ((coordX x).1 + B (coordX x).2, (coordX x).2)) := by
  obtain ⟨B, hB⟩ := two_cocycles_equiv_of_restriction P index_invertible c₁ c₂ closed₁ closed₂ b same
  let shift : (M × G) ≃ (M × G) :=
    { toFun := fun x => (x.1 + B x.2, x.2)
      invFun := fun x => (x.1 - B x.2, x.2)
      left_inv := fun (a,g) => by simp
      right_inv := fun (a,g) => by simp }
  let e := coordX.trans (shift.trans coordY.symm)
  let eMul : X ≃* Y :=
    { toEquiv := e
      map_mul' := by
        intro x y
        apply coordY.injective
        change coordY (e (x*y)) = coordY (e x * e y)
        rw [mulY]
        simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, mulX, shift, Equiv.coe_fn_mk]
        congr 1
        rw [smul_add]
        have h := hB (coordX x).2 (coordX y).2
        have hc : c₁ (coordX x).2 (coordX y).2 =
            (coordX x).2 • B (coordX y).2 - B ((coordX x).2*(coordX y).2) +
              B (coordX x).2 + c₂ (coordX x).2 (coordX y).2 := by
          rw [h, sub_add_cancel]
        rw [hc]
        abel }
  exact ⟨eMul, B, hB, fun x => by simp [eMul, e, shift]⟩

section Extensions

variable {X : Type*} [Group X]
variable (S : GroupExtension (Multiplicative M) X G) (σ : S.Section)

private def normalForm (a : M × G) : X := S.inl (Multiplicative.ofAdd a.1) * σ a.2

omit [DistribMulAction G M] in
private theorem normalForm_bijective : Function.Bijective (normalForm S σ) := by
  constructor
  · rintro ⟨a,g⟩ ⟨b,h⟩ eq
    have eq' := congrArg S.rightHom eq
    have hg : g = h := by simpa [normalForm] using eq'
    subst h
    have ab : S.inl (Multiplicative.ofAdd a) = S.inl (Multiplicative.ofAdd b) :=
      mul_right_cancel eq
    exact Prod.ext (congrArg Multiplicative.toAdd (S.inl_injective ab)) rfl
  · intro x
    have mem : x * (σ (S.rightHom x))⁻¹ ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    obtain ⟨a,ha⟩ := mem
    exact ⟨(a.toAdd, S.rightHom x), by simp [normalForm, ha]⟩

/-- The factor set of a section of a group extension with abelian kernel. -/
noncomputable def factorSet (g h : G) : M :=
  (Classical.choose (σ.mul_mul_mul_inv_mem_range_inl g h)).toAdd

omit [DistribMulAction G M] in
private theorem factorSet_spec (g h : G) :
    S.inl (Multiplicative.ofAdd (factorSet S σ g h)) * σ (g*h) = σ g * σ h := by
  have h₀ := Classical.choose_spec (σ.mul_mul_mul_inv_mem_range_inl g h)
  change S.inl (Multiplicative.ofAdd (factorSet S σ g h)) = _ at h₀
  simp [h₀]

private theorem normalForm_mul
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (a b : M) (g h : G) :
    normalForm S σ (a,g) * normalForm S σ (b,h) =
      normalForm S σ (a + g • b + factorSet S σ g h, g*h) := by
  change (S.inl (Multiplicative.ofAdd a) * σ g) *
    (S.inl (Multiplicative.ofAdd b) * σ h) = _
  calc
    _ = S.inl (Multiplicative.ofAdd a) * (σ g * S.inl (Multiplicative.ofAdd b)) * σ h := by
      simp [mul_assoc]
    _ = (S.inl (Multiplicative.ofAdd a) * S.inl (Multiplicative.ofAdd (g • b))) *
        (σ g * σ h) := by rw [action]; simp [mul_assoc]
    _ = _ := by
      rw [← factorSet_spec S σ]
      unfold normalForm
      rw [← mul_assoc (S.inl (Multiplicative.ofAdd a) *
        S.inl (Multiplicative.ofAdd (g • b))), ← map_mul, ← map_mul]
      rfl

private theorem factorSet_cocycle
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g) (x y z : G) :
    x • factorSet S σ y z - factorSet S σ (x*y) z +
      factorSet S σ x (y*z) - factorSet S σ x y = 0 := by
  have eq := mul_assoc (normalForm S σ (0,x)) (normalForm S σ (0,y)) (normalForm S σ (0,z))
  simp only [normalForm_mul S σ action, smul_zero, zero_add, add_zero] at eq
  have h := congrArg Prod.fst ((normalForm_bijective S σ).1 eq)
  calc
    _ = (x • factorSet S σ y z + factorSet S σ x (y*z)) -
        (factorSet S σ x y + factorSet S σ (x*y) z) := by abel
    _ = 0 := sub_eq_zero.mpr h.symm

private theorem coord_mul
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (x y : X) :
    let coord := (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm
    coord (x*y) = let a := coord x; let b := coord y;
      (a.1 + a.2 • b.1 + factorSet S σ a.2 b.2, a.2*b.2) := by
  let e := Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)
  change e.symm (x*y) = _
  apply e.injective
  rw [Equiv.apply_symm_apply]
  change x*y = normalForm S σ _
  rw [← normalForm_mul S σ action]
  exact congrArg₂ (· * ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm

omit [DistribMulAction G M] in
private theorem coord_rightHom (x : X) :
    (((Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm x).2) = S.rightHom x := by
  let e := Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)
  have h := congrArg S.rightHom (e.apply_symm_apply x)
  change S.rightHom (normalForm S σ (e.symm x)) = S.rightHom x at h
  simpa [normalForm] using h

omit [DistribMulAction G M] in
private theorem coord_inl (a : Multiplicative M) :
    (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm (S.inl a) =
    (a.toAdd - factorSet S σ 1 1, (1:G)) := by
  let e := Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)
  change e.symm (S.inl a) = _
  apply e.injective
  rw [Equiv.apply_symm_apply]
  have h : S.inl (Multiplicative.ofAdd (factorSet S σ 1 1)) = σ 1 := by
    apply mul_right_cancel (b := σ 1)
    simpa using factorSet_spec S σ 1 1
  change _ = S.inl (Multiplicative.ofAdd (a.toAdd - factorSet S σ 1 1)) * σ 1
  rw [← h, ← map_mul, ← ofAdd_add, sub_add_cancel]
  rfl

/-- With a common action, group extensions are isomorphic when the selected
    factor sets differ by a coboundary on a subgroup of invertible index. -/
theorem extensions_equiv_of_restriction {Y : Type*} [Group Y]
    (T : GroupExtension (Multiplicative M) Y G) (τ : T.Section)
    (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (actionS : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (actionT : ∀ g a, τ g * T.inl (Multiplicative.ofAdd a) =
      T.inl (Multiplicative.ofAdd (g • a)) * τ g)
    (b : P → M)
    (same : ∀ g h : P, (g : G) • b h - b (g*h) + b g =
      factorSet S σ g h - factorSet T τ g h) : Nonempty (S.Equiv T) := by
  let xCoord := (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm
  let yCoord := (Equiv.ofBijective (normalForm T τ) (normalForm_bijective T τ)).symm
  obtain ⟨e, B, hB, coord⟩ := crossed_products_comparison P index_invertible xCoord yCoord
    (factorSet S σ) (factorSet T τ) (factorSet_cocycle S σ actionS) (factorSet_cocycle T τ actionT)
    (coord_mul S σ actionS) (coord_mul T τ actionT) b same
  refine ⟨{ __ := e, inl_comm := ?_, rightHom_comm := ?_ }⟩
  · funext a
    change e (S.inl a) = T.inl a
    apply yCoord.injective
    rw [coord, coord_inl S σ a, coord_inl T τ a]
    have atOne : B 1 = factorSet S σ 1 1 - factorSet T τ 1 1 := by
      simpa using hB 1 1
    simp only [atOne]
    congr 1
    abel
  · funext x
    change T.rightHom (e x) = S.rightHom x
    rw [← coord_rightHom T τ (e x), ← coord_rightHom S σ x, coord]

/-- For a common action on an abelian kernel, a compatible local map determines
    the global extension up to an equivalence preserving the kernel and quotient. -/
theorem extensions_equiv_of_local_map {Y : Type*} [Group Y]
    (T : GroupExtension (Multiplicative M) Y G) (τ : T.Section)
    (P : Subgroup G) [Fintype (G ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (G ⧸ P) • z))
    (actionS : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (actionT : ∀ g a, τ g * T.inl (Multiplicative.ofAdd a) =
      T.inl (Multiplicative.ofAdd (g • a)) * τ g)
    (f : P.comap S.rightHom →* Y)
    (f_inl : ∀ a : Multiplicative M, f ⟨S.inl a, by
      change S.rightHom (S.inl a) ∈ P
      rw [S.rightHom_inl]
      exact P.one_mem⟩ = T.inl a)
    (f_proj : ∀ x, T.rightHom (f x) = S.rightHom x) : Nonempty (S.Equiv T) := by
  let s (g : P) : P.comap S.rightHom := ⟨σ g, by
    change S.rightHom (σ g) ∈ P
    rw [σ.rightHom_section]
    exact g.property⟩
  have eqInl (g : P) : ∃ a : Multiplicative M, T.inl a * τ g = f (s g) := by
    have hz : f (s g) * (τ g)⁻¹ ∈ T.inl.range := by
      simp [T.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, f_proj, s]
    obtain ⟨a,ha⟩ := hz
    exact ⟨a, by simp [ha]⟩
  choose d hd using eqInl
  let b (g : P) := (d g).toAdd
  have hb (g : P) : normalForm T τ (b g, (g:G)) = f (s g) := hd g
  apply extensions_equiv_of_restriction S σ T τ P index_invertible actionS actionT b
  intro g h
  let kern (a : Multiplicative M) : P.comap S.rightHom := ⟨S.inl a, by
    change S.rightHom (S.inl a) ∈ P
    rw [S.rightHom_inl]
    exact P.one_mem⟩
  have law : kern (Multiplicative.ofAdd (factorSet S σ g h)) * s (g*h) = s g * s h := by
    apply Subtype.ext
    exact factorSet_spec S σ g h
  have law' := congrArg f law
  rw [map_mul, map_mul] at law'
  change f _ * f (s (g*h)) = f (s g) * f (s h) at law'
  rw [show f (kern (Multiplicative.ofAdd (factorSet S σ g h))) = _ from f_inl _,
    ← hb, ← hb, ← hb, normalForm_mul T τ actionT] at law'
  have same : normalForm T τ (factorSet S σ g h + b (g*h), (g:G)*(h:G)) =
      normalForm T τ (b g + (g:G) • b h + factorSet T τ g h, (g:G)*(h:G)) := by
    unfold normalForm
    rw [show Multiplicative.ofAdd (factorSet S σ g h + b (g*h)) =
      Multiplicative.ofAdd (factorSet S σ g h) * Multiplicative.ofAdd (b (g*h)) from rfl,
      map_mul, mul_assoc]
    exact law'
  have he := congrArg Prod.fst ((normalForm_bijective T τ).1 same)
  change factorSet S σ g h + b (g*h) = b g + (g:G) • b h + factorSet T τ g h at he
  calc
    _ = (b g + (g:G) • b h + factorSet T τ g h) - b (g*h) - factorSet T τ g h := by abel
    _ = _ := by rw [← he]; abel

end Extensions

/-- The finite-group averaging argument for crossed homomorphisms. -/
theorem crossed_hom_principal [Fintype G]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card G • z))
    (b : G → M) (crossed : ∀ x y, b (x*y) = b x + x • b y) :
    ∃ a : M, ∀ x, b x = a - x • a := by
  classical
  let S : M := ∑ x : G, b x
  obtain ⟨a, ha⟩ := index_invertible.2 S
  change Fintype.card G • a = S at ha
  refine ⟨a, ?_⟩
  intro x
  have h : Fintype.card G • b x + x • S = S := by
    calc
      _ = ∑ y : G, (b x + x • b y) := by simp [S, Finset.sum_add_distrib, Finset.smul_sum]
      _ = ∑ y : G, b (x*y) := by simp only [crossed]
      _ = S := Equiv.sum_comp (Equiv.mulLeft x) b
  apply index_invertible.1
  change Fintype.card G • b x = Fintype.card G • (a - x • a)
  rw [nsmul_sub, smul_comm (Fintype.card G) x, ha]
  exact eq_sub_of_add_eq h

/-- With the quotient map and a subgroup restriction fixed, each of the
    remaining generators contributes at most one kernel element of choice. -/
theorem marked_lifts_card_le {N X Q U : Type*} [Group N] [Group X] [Group Q] [Group U]
    [Finite N] (S : GroupExtension N X Q) (K : Subgroup U) (mark : K →* X) (proj : U →* Q)
    {d : ℕ} (v : Fin d → U) (generate : Subgroup.closure ((K : Set U) ∪ Set.range v) = ⊤) :
    Nat.card {f : U →* X // (∀ k : K, f k = mark k) ∧ ∀ u, S.rightHom (f u) = proj u} ≤
      Nat.card N ^ d := by
  classical
  let T := {f : U →* X // (∀ k : K, f k = mark k) ∧ ∀ u, S.rightHom (f u) = proj u}
  change Nat.card T ≤ _
  by_cases nonempty : Nonempty T
  · let base := Classical.choice nonempty
    have witness (f : T) (i : Fin d) : ∃ a : N, S.inl a = f.val (v i) * (base.val (v i))⁻¹ := by
      change f.val (v i) * (base.val (v i))⁻¹ ∈ S.inl.range
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        f.property.2, base.property.2, mul_inv_cancel]
    choose encode hencode using witness
    have injective : Function.Injective encode := by
      intro f g h
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense generate
      rintro u (hk | ⟨i, rfl⟩)
      · exact (f.property.1 ⟨u,hk⟩).trans (g.property.1 ⟨u,hk⟩).symm
      · apply mul_right_cancel (b := (base.val (v i))⁻¹)
        rw [← hencode f i, ← hencode g i, h]
    simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective encode injective
  · have h : IsEmpty T := ⟨fun x => nonempty ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl h)]
    exact Nat.zero_le _

omit [DistribMulAction G M] in
/-- The index of a Sylow subgroup acts invertibly on coefficients over the prime field. -/
theorem sylow_index_invertible {p : ℕ} [Fact p.Prime] [Module (ZMod p) M]
    (P : Sylow p G) [Fintype (G ⧸ (P : Subgroup G))] [(P : Subgroup G).FiniteIndex] :
    Function.Bijective (fun z : M => Fintype.card (G ⧸ (P : Subgroup G)) • z) := by
  have hdvd : ¬ p ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact P.not_dvd_index
  have hn : (Fintype.card (G ⧸ (P : Subgroup G)) : ZMod p) ≠ 0 :=
    fun h => hdvd ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hu := (isUnit_iff_ne_zero.mpr hn).smul_bijective (β := M)
  simpa only [Nat.cast_smul_eq_nsmul] using hu

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- At most `finrank F U` simple summands of a semisimple finite-dimensional module
are needed to represent all its simple quotients. -/
private theorem quotient_catalogue (F A U : Type*) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup U] [Module A U] [Module F U] [IsScalarTower F A U]
    [Module.Finite F U] [IsSemisimpleModule A U] :
    ∃ C : Finset (Submodule A U), C.card ≤ Module.finrank F U ∧
      ∀ (V : Type) [AddCommGroup V] [Module A V] [IsSimpleModule A V] (f : U →ₗ[A] V),
        f ≠ 0 → ∃ I ∈ C, Nonempty (I ≃ₗ[A] V) := by
  classical
  obtain ⟨S, independent, top, simple⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A U
  have nonzero (I : S) : ∃ v : U, v ∈ I.val ∧ v ≠ 0 := by
    let _ := simple I.val I.property
    let _ := IsSimpleModule.nontrivial A I.val
    obtain ⟨v,hv⟩ := exists_ne (0 : I.val)
    exact ⟨v, v.property, fun h => hv (Subtype.ext h)⟩
  choose v hv hn using nonzero
  have indepF : iSupIndep (fun I : S => I.val.restrictScalars F) := by
    apply iSupIndep_def.mpr
    intro I
    simpa only [← Submodule.restrictScalars_iSup, Submodule.disjoint_restrictScalars_iff] using
      (iSupIndep_def.mp ((sSupIndep_iff S).mp independent) I)
  have lin := indepF.linearIndependent _ hv hn
  let _ : Finite S := lin.finite
  let finite : S.Finite := Set.toFinite _
  let _ := finite.fintype
  refine ⟨finite.toFinset, ?_, ?_⟩
  · simpa using lin.fintype_card_le_finrank
  · intro V _ _ _ f hf
    have nz : ∃ I ∈ S, f.comp I.subtype ≠ 0 := by
      by_contra! hz
      apply hf
      have le : sSup S ≤ LinearMap.ker f := by
        apply sSup_le
        intro I hI x hx
        have e := LinearMap.congr_fun (hz I hI) ⟨x,hx⟩
        exact e
      rw [top] at le
      exact LinearMap.ker_eq_top.mp (top_le_iff.mp le)
    obtain ⟨I,hI,hi⟩ := nz
    let _ := simple I hI
    exact ⟨I, finite.mem_toFinset.mpr hI, ⟨LinearEquiv.ofBijective _ (LinearMap.bijective_of_ne_zero hi)⟩⟩

/-- All simple modules over a finite-dimensional algebra occur in the semisimple top
of its regular module. This works even when the characteristic divides the group order. -/
theorem finite_algebra_simple_catalogue (F A : Type) [Field F] [Ring A] [Algebra F A]
    [Module.Finite F A] :
    ∃ C : Finset (Submodule A (A ⧸ Module.jacobson A A)), C.card ≤ Module.finrank F A ∧
      ∀ (V : Type) [AddCommGroup V] [Module A V] [IsSimpleModule A V],
        ∃ I ∈ C, Nonempty (I ≃ₗ[A] V) := by
  classical
  let J := Module.jacobson A A
  let _ : IsArtinian A A := isArtinian_of_tower F inferInstance
  let _ : IsSemisimpleModule A (A ⧸ J) :=
    (IsArtinian.isSemisimpleModule_iff_jacobson (R := A) (M := A ⧸ J)).mpr
      (Module.jacobson_quotient_jacobson A A)
  obtain ⟨C, size, cover⟩ := quotient_catalogue F A (A ⧸ J)
  refine ⟨C, size.trans ?_, ?_⟩
  · exact LinearMap.finrank_le_finrank_of_surjective (f := J.mkQ.restrictScalars F)
      (Submodule.Quotient.mk_surjective J)
  · intro V _ _ _
    let _ := IsSimpleModule.nontrivial A V
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    let f : A →ₗ[A] V := LinearMap.toSpanSingleton A V v
    have hJ : J ≤ LinearMap.ker f := IsSemisimpleModule.jacobson_le_ker A A A V f
    let b := J.liftQ f hJ
    have hb : b ≠ 0 := by
      intro h
      apply hv
      have e := LinearMap.congr_fun h (J.mkQ 1)
      change (J.liftQ f hJ) (Submodule.Quotient.mk (1:A)) = 0 at e
      rw [Submodule.liftQ_apply] at e
      change LinearMap.toSpanSingleton A V v 1 = 0 at e
      rwa [LinearMap.toSpanSingleton_apply_one] at e
    exact cover V b hb

/-- Simple group-algebra modules admit a catalogue of size at most the group order. -/
theorem group_algebra_simple_catalogue (F Q : Type) [Field F] [Group Q] [Finite Q] :
    ∃ C : Finset (Submodule (MonoidAlgebra F Q)
        (MonoidAlgebra F Q ⧸ Module.jacobson (MonoidAlgebra F Q) (MonoidAlgebra F Q))),
      C.card ≤ Nat.card Q ∧
      ∀ (V : Type) [AddCommGroup V] [Module (MonoidAlgebra F Q) V]
        [IsSimpleModule (MonoidAlgebra F Q) V], ∃ I ∈ C, Nonempty (I ≃ₗ[MonoidAlgebra F Q] V) := by
  classical
  let _ := Fintype.ofFinite Q
  let basis := MonoidAlgebra.basis Q F
  let _ : Module.Finite F (MonoidAlgebra F Q) := Module.Finite.of_basis basis
  obtain ⟨C,size,cover⟩ := finite_algebra_simple_catalogue F (MonoidAlgebra F Q)
  exact ⟨C, by simpa [Module.finrank_eq_card_basis basis, Nat.card_eq_fintype_card] using size, cover⟩

private noncomputable def comparisonLinearEquiv {F Q V : Type} [Field F] [Group Q]
    [AddCommGroup V] [Module F V] {ρ σ : Representation F Q V}
    (e : ρ.asModule ≃ₗ[MonoidAlgebra F Q] σ.asModule) : V ≃ₗ[F] V :=
  ρ.asModuleEquiv.symm.trans ((e.restrictScalars F).trans σ.asModuleEquiv)

private theorem comparisonLinearEquiv_intertwines {F Q V : Type} [Field F] [Group Q]
    [AddCommGroup V] [Module F V] {ρ σ : Representation F Q V}
    (e : ρ.asModule ≃ₗ[MonoidAlgebra F Q] σ.asModule) (g : Q) (x : V) :
    comparisonLinearEquiv e (ρ g x) = σ g (comparisonLinearEquiv e x) := by
  apply σ.asModuleEquiv.symm.injective
  change σ.asModuleEquiv.symm (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g x)))) = _
  rw [LinearEquiv.symm_apply_apply, ρ.asModuleEquiv_symm_map_rho,
    σ.asModuleEquiv_symm_map_rho, LinearEquiv.map_smul]
  simp [comparisonLinearEquiv]
  rfl

private theorem linear_aut_card_bound (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Finite V] : Nat.card (V ≃ₗ[F] V) ≤ Nat.card V ^ Module.finrank F V := by
  classical
  let b := Module.finBasis F V
  let code (e : V ≃ₗ[F] V) (i : Fin (Module.finrank F V)) : V := e (b i)
  have inj : Function.Injective code := by
    intro e f h
    apply LinearEquiv.toLinearMap_injective
    apply b.ext
    intro i
    exact congrFun h i
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code inj

/-- Count exact irreducible actions on a specified finite vector space. No coprimality
assumption on the order of the acting group is needed. -/
theorem irreducible_actions_card_bound (F Q V : Type) [Field F] [Group Q] [Finite Q]
    [AddCommGroup V] [Module F V] [Finite V] [Module.Finite F V] :
    Nat.card {ρ : Representation F Q V // IsSimpleModule (MonoidAlgebra F Q) ρ.asModule} ≤
      Nat.card Q * Nat.card V ^ Module.finrank F V := by
  classical
  let A := MonoidAlgebra F Q
  let I := {ρ : Representation F Q V // IsSimpleModule A ρ.asModule}
  change Nat.card I ≤ _
  by_cases nonempty : Nonempty I
  · let defaultAction := Classical.choice nonempty
    obtain ⟨C, size, cover⟩ := group_algebra_simple_catalogue F Q
    have catalogue (i : I) : ∃ L ∈ C, Nonempty (L ≃ₗ[A] i.val.asModule) := by
      let _ := i.property
      exact cover i.val.asModule
    choose label mem iso using catalogue
    let codeClass (i : I) : C := ⟨label i, mem i⟩
    let rep (c : C) : I := if h : ∃ i, codeClass i = c then h.choose else defaultAction
    have rep_class (i : I) : codeClass (rep (codeClass i)) = codeClass i := by
      have h : ∃ j, codeClass j = codeClass i := ⟨i,rfl⟩
      simpa only [rep, dif_pos h] using h.choose_spec
    have same (i : I) : Nonempty ((rep (codeClass i)).val.asModule ≃ₗ[A] i.val.asModule) := by
      have eq : label (rep (codeClass i)) = label i := congrArg Subtype.val (rep_class i)
      have h : Nonempty (label (rep (codeClass i)) ≃ₗ[A] i.val.asModule) := eq.symm ▸ iso i
      exact ⟨(iso (rep (codeClass i))).some.symm.trans h.some⟩
    let enc (i : I) : C × (V ≃ₗ[F] V) := ⟨codeClass i, comparisonLinearEquiv (same i).some⟩
    have compat (i : I) (g : Q) (x : V) :
        (enc i).2 ((rep (enc i).1).val g x) = i.val g ((enc i).2 x) :=
      comparisonLinearEquiv_intertwines (same i).some g x
    have inj : Function.Injective enc := by
      intro i j eq
      apply Subtype.ext
      ext g x
      obtain ⟨y,rfl⟩ := (enc j).2.surjective x
      have h := compat i g y
      rw [eq] at h
      exact h.symm.trans (compat j g y)
    let _ : Finite (V ≃ₗ[F] V) := Finite.of_injective
      (fun e : V ≃ₗ[F] V => (e : V → V)) DFunLike.coe_injective
    calc
      _ ≤ Nat.card (C × (V ≃ₗ[F] V)) := Nat.card_le_card_of_injective enc inj
      _ = C.card * Nat.card (V ≃ₗ[F] V) := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥C), Fintype.card_coe]
      _ ≤ _ := Nat.mul_le_mul size (linear_aut_card_bound F V)
  · have h : IsEmpty I := ⟨fun x => nonempty ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl h)]
    exact Nat.zero_le _

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

variable {M G Q : Type} [AddCommGroup M] [Group G] [Group Q]

private theorem conjugation_ker (S : GroupExtension (Multiplicative M) G Q) :
    S.rightHom.ker ≤ S.conjAct.ker := by
  intro x hx
  rw [← S.range_inl_eq_ker_rightHom] at hx
  obtain ⟨a,rfl⟩ := hx
  apply MonoidHom.mem_ker.mpr
  apply MulEquiv.ext
  intro b
  change S.conjAct (S.inl a) b = b
  apply S.inl_injective
  rw [S.inl_conjAct_comm]
  rw [← map_mul, ← map_inv, ← map_mul, mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]

/-- Conjugation on an abelian kernel factors through the quotient. -/
noncomputable def quotientConjugation (S : GroupExtension (Multiplicative M) G Q) :
    Q →* MulAut (Multiplicative M) :=
  S.rightHom.liftOfSurjective S.rightHom_surjective ⟨S.conjAct, conjugation_ker S⟩

@[simp] theorem quotientConjugation_projection (S : GroupExtension (Multiplicative M) G Q) (x : G) :
    quotientConjugation S (S.rightHom x) = S.conjAct x := by
  unfold quotientConjugation
  rw [MonoidHom.liftOfRightInverse_comp_apply]

private def addMap (f : MulAut (Multiplicative M)) : M →+ M where
  toFun x := (f (Multiplicative.ofAdd x)).toAdd
  map_zero' := congrArg Multiplicative.toAdd (map_one f)
  map_add' x y := congrArg Multiplicative.toAdd (map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))

variable {p : ℕ} [Module (ZMod p) M]

/-- The representation of the quotient on an elementary abelian kernel. -/
noncomputable def kernelRepresentation (S : GroupExtension (Multiplicative M) G Q) :
    Representation (ZMod p) Q M where
  toFun q := (addMap (quotientConjugation S q)).toZModLinearMap p
  map_one' := by rw [map_one]; ext x; rfl
  map_mul' x y := by rw [map_mul]; ext a; rfl

@[simp] theorem kernelRepresentation_projection (S : GroupExtension (Multiplicative M) G Q)
    (x : G) (a : Multiplicative M) :
    (kernelRepresentation (p := p) S) (S.rightHom x) a.toAdd = (S.conjAct x a).toAdd := by
  change (quotientConjugation S (S.rightHom x) a).toAdd = _
  rw [quotientConjugation_projection]

/-- The associated action is exactly conjugation by a lift of the quotient element. -/
theorem kernelRepresentation_section (S : GroupExtension (Multiplicative M) G Q) (σ : S.Section)
    (q : Q) (a : M) :
    σ q * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (kernelRepresentation (p := p) S q a)) * σ q := by
  have eq := kernelRepresentation_projection (p := p) S (σ q) (Multiplicative.ofAdd a)
  rw [σ.rightHom_section] at eq
  change (kernelRepresentation (p := p) S) q a = _ at eq
  rw [eq]
  change σ q * S.inl (Multiplicative.ofAdd a) =
    S.inl (S.conjAct (σ q) (Multiplicative.ofAdd a)) * σ q
  rw [S.inl_conjAct_comm, inv_mul_cancel_right]

/-- The action on a minimal nontrivial normal elementary abelian kernel is simple. -/
theorem kernelRepresentation_simple (S : GroupExtension (Multiplicative M) G Q) [Nontrivial M]
    (minimal : ∀ N : Subgroup G, N.Normal → N ≤ S.inl.range → N = ⊥ ∨ N = S.inl.range) :
    IsSimpleModule (MonoidAlgebra (ZMod p) Q) (kernelRepresentation (p := p) S).asModule := by
  let ρ := kernelRepresentation (p := p) S
  let A := MonoidAlgebra (ZMod p) Q
  apply (isSimpleModule_iff A ρ.asModule).mpr
  have nt : Nontrivial ρ.asModule := ρ.asModuleEquiv.symm.injective.nontrivial
  let _ := nt
  refine { eq_bot_or_eq_top := ?_ }
  intro W
  let K : Subgroup (Multiplicative M) :=
    { carrier := {a | ρ.asModuleEquiv.symm a.toAdd ∈ W}
      one_mem' := by change ρ.asModuleEquiv.symm 0 ∈ W; simp
      mul_mem' := fun {a b} ha hb => by
        change ρ.asModuleEquiv.symm (a.toAdd+b.toAdd) ∈ W
        rw [map_add]
        exact W.add_mem ha hb
      inv_mem' := fun {a} ha => by
        change ρ.asModuleEquiv.symm (-a.toAdd) ∈ W
        rw [map_neg]
        exact W.neg_mem ha }
  let B := K.map S.inl
  have norms : B.Normal := by
    constructor
    intro x hx g
    obtain ⟨a,ha,rfl⟩ := hx
    refine ⟨S.conjAct g a, ?_, S.inl_conjAct_comm⟩
    change ρ.asModuleEquiv.symm ((S.conjAct g a).toAdd) ∈ W
    rw [← kernelRepresentation_projection (p := p) S g a]
    change ρ.asModuleEquiv.symm (ρ (S.rightHom g) a.toAdd) ∈ W
    rw [ρ.asModuleEquiv_symm_map_rho]
    exact W.smul_mem _ ha
  have incl : B ≤ S.inl.range := by rintro _ ⟨a, _, rfl⟩; exact ⟨a,rfl⟩
  obtain zero | full := minimal B norms incl
  · left
    apply le_antisymm ?_ bot_le
    intro v hv
    let a := Multiplicative.ofAdd (ρ.asModuleEquiv v)
    have ha : a ∈ K := by change ρ.asModuleEquiv.symm (ρ.asModuleEquiv v) ∈ W; simpa using hv
    have h := Subgroup.mem_map_of_mem S.inl ha
    change S.inl a ∈ B at h
    rw [zero, Subgroup.mem_bot, ← S.inl.map_one] at h
    have ha1 : a = 1 := S.inl_injective h
    rw [Submodule.mem_bot]
    apply ρ.asModuleEquiv.injective
    simpa [a] using congrArg Multiplicative.toAdd ha1
  · right
    apply le_antisymm le_top ?_
    intro v _
    let a := Multiplicative.ofAdd (ρ.asModuleEquiv v)
    have h : S.inl a ∈ B := full.symm ▸ (show S.inl a ∈ S.inl.range from ⟨a,rfl⟩)
    obtain ⟨a',ha',eq⟩ := h
    have eq' : a' = a := S.inl_injective eq
    rw [eq'] at ha'
    change ρ.asModuleEquiv.symm (ρ.asModuleEquiv v) ∈ W at ha'
    simpa using ha'

end Erdos1160ChiefSeries

open scoped BigOperators

namespace Erdos1160ChiefSeries

/-- In a fixed extension class, transport all markings to one representative.
The product of the cardinalities of the spaces of possible markings bounds the fiber. -/
theorem marked_extension_fiber_bound {A Q ι J : Type*} [Group A] [Group Q]
    [Fintype J] (E : ι → Type*) (P : J → Type*)
    [∀ i, Group (E i)] [∀ i, Finite (E i)] [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (S : ∀ i, GroupExtension A (E i) Q)
    (mark : ∀ i j, P j →* E i)
    (admissible : ∀ i j, (P j →* E i) → Prop)
    (same_extension : ∀ a b, Nonempty ((S a).Equiv (S b)))
    (transport : ∀ a b (e : (S a).Equiv (S b)) j,
      admissible b j (e.toMulEquiv.toMonoidHom.comp (mark a j)))
    (distinct : ∀ a b (e : (S a).Equiv (S b)),
      (∀ j x, e (mark a j x) = mark b j x) → a = b)
    (capacity : J → ℕ)
    (bounds : ∀ i j, Nat.card {f : P j →* E i // admissible i j f} ≤ capacity j) :
    Finite ι ∧ Nat.card ι ≤ ∏ j, capacity j := by
  classical
  by_cases nonempty : Nonempty ι
  · let b := Classical.choice nonempty
    let e (a : ι) := Classical.choice (same_extension a b)
    let L (j : J) := {f : P j →* E b // admissible b j f}
    let (j : J) : Finite (P j →* E b) :=
      Finite.of_injective (fun f : P j →* E b => (f : P j → E b)) DFunLike.coe_injective
    let encode (a : ι) (j : J) : L j :=
      ⟨(e a).toMulEquiv.toMonoidHom.comp (mark a j), transport a b (e a) j⟩
    have injective : Function.Injective encode := by
      intro u v h
      apply distinct u v ((e u).trans (e v).symm)
      intro j x
      have eq := congrArg (fun z : (j : J) → L j => (z j).val x) h
      change (e u) (mark u j x) = (e v) (mark v j x) at eq
      change ((e v).toMulEquiv.symm) ((e u) (mark u j x)) = mark v j x
      rw [eq]
      exact (e v).toMulEquiv.symm_apply_apply (mark v j x)
    refine ⟨Finite.of_injective encode injective, (Nat.card_le_card_of_injective encode injective).trans ?_⟩
    rw [Nat.card_pi]
    exact Finset.prod_le_prod' (fun j _ => bounds b j)
  · have empty : IsEmpty ι := ⟨fun x => nonempty ⟨x⟩⟩
    let _ : IsEmpty ι := empty
    exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩

end Erdos1160ChiefSeries


namespace Erdos1160ChiefSeries

/-- A group is radical-free if it has no nontrivial abelian normal subgroup. -/
def RadicalFree (G : Type*) [Group G] : Prop :=
  ∀ A : Subgroup G, A.Normal → IsMulCommutative A → A = ⊥

/-- Any finite group that is not radical-free has a minimal nontrivial normal
subgroup that is elementary abelian. -/
theorem exists_elementary_chief_kernel_of_not_radicalFree (G : Type*) [Group G] [Finite G]
    (hnrf : ¬ RadicalFree G) :
    ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧
      (∀ B : Subgroup G, B.Normal → B ≤ A → B = ⊥ ∨ B = A) ∧
      IsMulCommutative A ∧ ∃ p : ℕ, p.Prime ∧ ∀ x : A, x^p = 1 := by
  classical
  have hex : ∃ A : Subgroup G, A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A := by
    by_contra! hall
    apply hnrf
    intro A hAn hAc
    by_contra hne
    exact hall A hAn hne hAc
  let S := {A : Subgroup G | A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A}
  let _ : Finite (Subgroup G) :=
    Finite.of_injective (fun A : Subgroup G => (A : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨A, hA, hmin⟩ := wf.has_min S hex
  have norm : A.Normal := hA.1
  let _ : A.Normal := norm
  have nontriv : A ≠ ⊥ := hA.2.1
  let _ : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr nontriv
  have comm : IsMulCommutative A := hA.2.2
  have minimal (B : Subgroup G) (hB : B.Normal) (le : B ≤ A) : B = ⊥ ∨ B = A := by
    by_cases hb : B = ⊥
    · exact .inl hb
    · right
      have hBcomm : IsMulCommutative B :=
        ⟨⟨fun x y => Subtype.ext (congrArg (Subtype.val : A → G)
          (comm.is_comm.comm (⟨x.1, le x.2⟩ : A) (⟨y.1, le y.2⟩ : A)))⟩⟩
      by_contra neq
      exact hmin B ⟨hB, hb, hBcomm⟩ (lt_of_le_of_ne le neq)
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := comm.is_comm.comm }
  have A1 : 1 < Nat.card A := (Subgroup.one_lt_card_iff_ne_bot A).mpr nontriv
  obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd A1.ne'
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := A) p dvd
  have commute {x y : G} (hx : x ∈ A) (hy : y ∈ A) : Commute x y := by
    let x' : A := ⟨x,hx⟩
    let y' : A := ⟨y,hy⟩
    exact congrArg Subtype.val (mul_comm x' y')
  let T : Subgroup G :=
    { carrier := {x | x ∈ A ∧ x^p = 1}
      one_mem' := ⟨A.one_mem, one_pow _⟩
      mul_mem' := fun hx hy => ⟨A.mul_mem hx.1 hy.1, by
        rw [(commute hx.1 hy.1).mul_pow, hx.2, hy.2, mul_one]⟩
      inv_mem' := fun hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩ }
  have Tnorm : T.Normal := by
    constructor
    intro x hx g
    exact ⟨norm.conj_mem x hx.1 g, by
      change (MulAut.conj g x)^p = 1
      rw [← map_pow, hx.2, map_one]⟩
  have uPow : u^p = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have huT : (u:G) ∈ T := ⟨u.property, congrArg Subtype.val uPow⟩
  have Tnontriv : T ≠ ⊥ := by
    intro eq
    have hu1 : u = 1 := Subtype.ext (Subgroup.mem_bot.mp (eq ▸ huT))
    rw [hu1, orderOf_one] at hu
    exact hp.ne_one hu.symm
  have eq : T = A := (minimal T Tnorm (fun _ hx => hx.1)).resolve_left Tnontriv
  refine ⟨A, norm, nontriv, minimal, comm, p, hp, ?_⟩
  intro x
  have hx : (x:G) ∈ T := eq.symm ▸ x.property
  exact Subtype.ext hx.2

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- Build a generating tuple using at most one generator per doubling of subgroup order. -/
theorem subgroup_generating_tuple (G : Type*) [Group G] [Finite G] (S : Subgroup G) :
    ∃ d : ℕ, ∃ v : Fin d → G, Subgroup.closure (Set.range v) = S ∧ 2^d ≤ Nat.card S := by
  classical
  let _ : Finite (Subgroup G) := Finite.of_injective
    (fun A : Subgroup G => (A : Set G)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  apply wf.induction S
  clear S
  intro S ih
  by_cases hs : S = ⊥
  · subst S
    refine ⟨0, Fin.elim0, ?_, ?_⟩ <;> simp
  have wf' : WellFounded ((· > ·) : Subgroup G → Subgroup G → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨H, hH, maximal⟩ := wf'.has_min {H : Subgroup G | H < S} ⟨⊥, bot_lt_iff_ne_bot.mpr hs⟩
  change H < S at hH
  obtain ⟨x, hxS, hxH⟩ := SetLike.exists_of_lt hH
  obtain ⟨d,v,vd,hd⟩ := ih H hH
  let U := H ⊔ Subgroup.closure ({x} : Set G)
  have hxcl : Subgroup.closure ({x} : Set G) ≤ S := by
    rw [Subgroup.closure_le]
    simpa using hxS
  have huS : U ≤ S := sup_le hH.le hxcl
  have xU : x ∈ U := Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_singleton x))
  have hHU : H < U := lt_of_le_of_ne le_sup_left (fun h => hxH (h.symm ▸ xU))
  have eq : U = S := by
    obtain eq | lt := eq_or_lt_of_le huS
    · exact eq
    · exact False.elim (maximal U lt hHU)
  refine ⟨d+1, Fin.snoc v x, ?_, ?_⟩
  · rw [Fin.range_snoc, Set.insert_eq, Subgroup.closure_union, vd, sup_comm]
    exact eq
  · let K := H.subgroupOf S
    have proper : K ≠ ⊤ := by
      intro h
      exact hH.not_ge ((Subgroup.subgroupOf_eq_top).mp h)
    have idx : 2 ≤ K.index := K.one_lt_index_of_ne_top proper
    have same : Nat.card K = Nat.card H := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH.le).toEquiv
    calc
      2^(d+1) = 2^d*2 := pow_succ ..
      _ ≤ Nat.card H * K.index := Nat.mul_le_mul hd idx
      _ = Nat.card S := by rw [← same, K.card_mul_index]

/-- The kernel choices of size `k` can be numbered by tuples of length `log₂ k`. -/
theorem subgroup_choices_card (G : Type*) [Group G] [Finite G] (k : ℕ) :
    Nat.card {A : Subgroup G // Nat.card A = k} ≤ Nat.card G ^ Nat.log 2 k := by
  classical
  let T := {A : Subgroup G // Nat.card A = k}
  have ex (A : T) : ∃ v : Fin (Nat.log 2 k) → G, Subgroup.closure (Set.range v) = A.val := by
    obtain ⟨d,v,hv,hk⟩ := subgroup_generating_tuple G A.val
    have dl := Nat.le_log_of_pow_le (by decide : 1 < 2) (A.property ▸ hk)
    let w (i : Fin (Nat.log 2 k)) := if h : i.val < d then v ⟨i.val,h⟩ else 1
    refine ⟨w, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      rintro _ ⟨i,rfl⟩
      unfold w
      split
      · rw [← hv]; exact Subgroup.subset_closure (Set.mem_range_self _)
      · exact A.val.one_mem
    · rw [← hv]
      apply Subgroup.closure_mono
      rintro _ ⟨i,rfl⟩
      refine ⟨⟨i.val,i.isLt.trans_le dl⟩, ?_⟩
      simp [w,i.isLt]
  choose code decode using ex
  have inj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    have eq := congrArg (fun v : Fin (Nat.log 2 k) → G => Subgroup.closure (Set.range v)) h
    rw [decode A, decode B] at eq
    exact eq
  simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code inj

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

variable {P G : Type*} [Group P] [Group G]

/-- A mark of the correct prime-power size identifies a Sylow subgroup. -/
def sylowOfMark [Finite G] {p : ℕ} [Fact p.Prime] (f : P →* G) (hf : Function.Injective f)
    (size : Nat.card P = p^(Nat.card G).factorization p) : Sylow p G :=
  Sylow.ofCard f.range ((Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm.trans size)

/-- A quotient mark has exactly the required Sylow cardinality in the quotient. -/
theorem quotient_sylow_mark_card [Finite G] {p : ℕ} [Fact p.Prime] (f : P →* G)
    (hf : Function.Injective f) (size : Nat.card P = p^(Nat.card G).factorization p)
    (A : Subgroup G) [A.Normal] :
    Nat.card (P ⧸ ((QuotientGroup.mk' A).comp f).ker) = p^(Nat.card (G ⧸ A)).factorization p := by
  let S := sylowOfMark f hf size
  let π := QuotientGroup.mk' A
  let T := S.mapSurjective (QuotientGroup.mk'_surjective A)
  calc
    _ = Nat.card ((π.comp f).range) := Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    _ = Nat.card T := by rw [MonoidHom.range_comp]; rfl
    _ = _ := T.card_eq_multiplicity

/-- If the marked subgroup and the kernel have coprime orders, its quotient mark
remains injective and the abstract kernel in that coordinate is trivial. -/
theorem quotient_mark_ker_eq_bot [Finite P] (f : P →* G) (hf : Function.Injective f)
    (A : Subgroup G) [A.Normal] (coprime : (Nat.card P).Coprime (Nat.card A)) :
    ((QuotientGroup.mk' A).comp f).ker = ⊥ := by
  let K := ((QuotientGroup.mk' A).comp f).ker
  let r : K →* A :=
    { toFun := fun x => ⟨f x, by
        have hx := MonoidHom.mem_ker.mp x.property
        exact (QuotientGroup.eq_one_iff (f x)).mp hx⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul _ _) }
  have inj : Function.Injective r := fun x y h => Subtype.ext (hf (congrArg Subtype.val h))
  have dv : Nat.card K ∣ Nat.card A := by
    rw [Nat.card_congr (MonoidHom.ofInjective inj).toEquiv]
    exact r.range.card_subgroup_dvd_card
  have one : Nat.card K ∣ 1 := coprime.gcd_eq_one ▸ Nat.dvd_gcd K.card_subgroup_dvd_card dv
  exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp one)

/-- A normal chief kernel is contained in the marked Sylow at its prime. -/
theorem chief_kernel_contained_in_mark [Finite G] {p : ℕ} [Fact p.Prime]
    (f : P →* G) (hf : Function.Injective f) (size : Nat.card P = p^(Nat.card G).factorization p)
    (A : Subgroup G) [A.Normal] (elem : ∀ a : A, a^p = 1) : A ≤ f.range := by
  have pgroup : IsPGroup p A := fun a => ⟨1, by simpa using elem a⟩
  exact pgroup.le_sylow_of_normal (sylowOfMark f hf size)

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- A chief kernel changes exactly one abstract Sylow model. Keeping the full
subgroup tuple avoids transporting the other coordinates. -/
structure KernelLabel {J : Type} (P : J → FiniteGrp.{0}) (j₀ : J) (k : ℕ) where
  K : ∀ j, Subgroup (P j)
  normal : ∀ j, (K j).Normal
  size : Nat.card (K j₀) = k
  trivial : ∀ j ≠ j₀, K j = ⊥

/-- Abstract Sylow models of the resulting quotient. -/
noncomputable def KernelLabel.models {J : Type} {P : J → FiniteGrp.{0}} {j₀ : J} {k : ℕ}
    (L : KernelLabel P j₀ k) (j : J) : FiniteGrp.{0} := by
  let _ := L.normal j
  exact FiniteGrp.of ((P j) ⧸ L.K j)

theorem kernelLabel_finite_card {J : Type} (P : J → FiniteGrp.{0}) (j₀ : J) (k : ℕ) :
    Finite (KernelLabel P j₀ k) ∧ Nat.card (KernelLabel P j₀ k) ≤
      Nat.card (P j₀) ^ Nat.log 2 k := by
  classical
  let T := {K : Subgroup (P j₀) // Nat.card K = k}
  let code (a : KernelLabel P j₀ k) : T := ⟨a.K j₀, a.size⟩
  have inj : Function.Injective code := by
    intro a b e
    have hK : a.K = b.K := by
      funext j
      by_cases h : j=j₀
      · subst j; exact congrArg Subtype.val e
      · rw [a.trivial j h, b.trivial j h]
    cases a
    cases b
    cases hK
    rfl
  let _ : Finite (Subgroup (P j₀)) := Finite.of_injective (fun K : Subgroup (P j₀) => (K : Set (P j₀)))
    SetLike.coe_injective
  exact ⟨Finite.of_injective code inj, (Nat.card_le_card_of_injective code inj).trans
    (subgroup_choices_card (P j₀) k)⟩

/-- A normal kernel contained in a mark is identified with the marked kernel. -/
noncomputable def kernelMarkEquiv {P G : Type*} [Group P] [Group G] (m : P →* G)
    (hm : Function.Injective m) (A : Subgroup G) [A.Normal] (contains : A ≤ m.range) :
    ((QuotientGroup.mk' A).comp m).ker ≃* A := by
  let K := ((QuotientGroup.mk' A).comp m).ker
  let f : K →* A :=
    { toFun := fun x => ⟨m x, by
        have h := MonoidHom.mem_ker.mp x.property
        exact (QuotientGroup.eq_one_iff (m x)).mp h⟩
      map_one' := Subtype.ext m.map_one
      map_mul' := fun x y => Subtype.ext (m.map_mul _ _) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (hm (congrArg Subtype.val h))
  · intro a
    obtain ⟨b,hb⟩ := contains a.property
    have bk : b ∈ K := by
      apply MonoidHom.mem_ker.mpr
      change QuotientGroup.mk' A (m b) = 1
      rw [hb]
      exact (QuotientGroup.eq_one_iff (a:G)).mpr a.property
    exact ⟨⟨b,bk⟩, Subtype.ext hb⟩

/-- Each elementary normal chief kernel determines a label with only its own
prime changed. -/
theorem single_changed_sylow {J : Type} {G : Type} [Group G] [Finite G]
    (P : J → FiniteGrp.{0}) (prime : J → ℕ) (pr : ∀ j, (prime j).Prime)
    (different : Function.Injective prime)
    (cover : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ j, prime j = p)
    (sz : ∀ j, Nat.card (P j) = (prime j)^(Nat.card G).factorization (prime j))
    (mark : ∀ j, P j →* G) (injective : ∀ j, Function.Injective (mark j))
    (A : Subgroup G) [A.Normal] (nonempty : A ≠ ⊥) {p : ℕ} [Fact p.Prime]
    (elem : ∀ a : A, a^p=1) :
    ∃ j : J, prime j = p ∧ A ≤ (mark j).range ∧
      ∃ L : KernelLabel P j (Nat.card A), ∀ i, L.K i = ((QuotientGroup.mk' A).comp (mark i)).ker := by
  have pg : IsPGroup p A := fun a => ⟨1, by simpa using elem a⟩
  have dp : p ∣ Nat.card A := pg.card_eq_or_dvd.resolve_left
    (fun h => nonempty (Subgroup.eq_bot_of_card_eq A h))
  obtain ⟨j,hjp⟩ := cover p Fact.out (dp.trans A.card_subgroup_dvd_card)
  have jsize : Nat.card (P j) = p^(Nat.card G).factorization p := by simpa [hjp] using sz j
  have contain : A ≤ (mark j).range := chief_kernel_contained_in_mark (mark j) (injective j) jsize A elem
  let K (i : J) := ((QuotientGroup.mk' A).comp (mark i)).ker
  have size : Nat.card (K j) = Nat.card A := Nat.card_congr (kernelMarkEquiv (mark j) (injective j) A contain).toEquiv
  have trivial (i : J) (hne : i ≠ j) : K i = ⊥ := by
    obtain ⟨a,ca⟩ := pg.exists_card_eq
    have diff : prime i ≠ p := fun h => hne (different (h.trans hjp.symm))
    have co : (Nat.card (P i)).Coprime (Nat.card A) := by
      rw [sz, ca]
      exact Nat.coprime_pow_primes _ _ (pr i) Fact.out diff
    exact quotient_mark_ker_eq_bot (mark i) (injective i) A co
  exact ⟨j,hjp,contain,⟨K,fun _ => inferInstance,size,trivial⟩,fun _ => rfl⟩

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

section ChiefStep

variable {p : ℕ} {Q M : Type} [Fact p.Prime] [Group Q] [AddCommGroup M] [Module (ZMod p) M]

private abbrev representationAction (r : Representation (ZMod p) Q M) : DistribMulAction Q M where
  smul q m := r q m
  one_smul m := by change r 1 m = m; rw [map_one]; rfl
  mul_smul q t m := by change r (q*t) m = r q (r t m); rw [map_mul]; rfl
  smul_zero q := map_zero (r q)
  smul_add q a b := map_add (r q) a b

/-- Count marked chief extensions with one quotient and one abstract kernel.
A common local extension is supplied by the fixed marked Sylow model. -/
theorem fixed_chief_step_bound [Finite Q] [Finite M] [Nontrivial M]
    {ι : Type*} {J : Type} [Fintype J] (E : ι → Type) (P : J → Type)
    [∀ i, Group (E i)] [∀ i, Finite (E i)] [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (S : ∀ i, GroupExtension (Multiplicative M) (E i) Q)
    (minimal : ∀ i (A : Subgroup (E i)), A.Normal → A ≤ (S i).inl.range →
      A = ⊥ ∨ A = (S i).inl.range)
    (L : Sylow p Q)
    (local_map : ∀ i j, ∃ f : ((L : Subgroup Q).comap (S i).rightHom) →* E j,
      (∀ a : Multiplicative M, f ⟨(S i).inl a, by
        change (S i).rightHom ((S i).inl a) ∈ (L : Subgroup Q)
        rw [(S i).rightHom_inl]
        exact (L : Subgroup Q).one_mem⟩ = (S j).inl a) ∧
      (∀ x, (S j).rightHom (f x) = (S i).rightHom x))
    (mark : ∀ i j, P j →* E i) (allowed : ∀ i j, (P j →* E i) → Prop)
    (transport : ∀ a b (e : (S a).Equiv (S b)) j,
      allowed b j (e.toMulEquiv.toMonoidHom.comp (mark a j)))
    (distinct : ∀ a b (e : (S a).Equiv (S b)), (∀ j x, e (mark a j x) = mark b j x) → a = b)
    (capacity : J → ℕ)
    (bounds : ∀ i j, Nat.card {f : P j →* E i // allowed i j f} ≤ capacity j) :
    Finite ι ∧ Nat.card ι ≤
      (Nat.card Q * Nat.card M ^ Module.finrank (ZMod p) M) * ∏ j, capacity j := by
  classical
  let _ : Module.Finite (ZMod p) M := Module.Finite.of_finite (R := ZMod p) (M := M)
  let Z := ZMod p
  let T := {ρ : Representation Z Q M // IsSimpleModule (MonoidAlgebra Z Q) ρ.asModule}
  let act (i : ι) : T := ⟨kernelRepresentation (p := p) (S i), kernelRepresentation_simple (S i) (minimal i)⟩
  let F (t : T) := {i : ι // act i = t}
  let _ : Finite (Representation Z Q M) := Finite.of_injective
    (fun a : Representation Z Q M => fun (q : Q) (v : M) => a q v) (fun _ _ h => by
      ext q v
      exact congrFun (congrFun h q) v)
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Q ⧸ (L : Subgroup Q)) := Fintype.ofFinite _
  have fd (q : T) : Finite (F q) ∧ Nat.card (F q) ≤ ∏ j, capacity j := by
    have eq_ext (a b : F q) : Nonempty ((S a.val).Equiv (S b.val)) := by
      let σ := (S a.val).surjInvRightHom
      let τ := (S b.val).surjInvRightHom
      let _ : DistribMulAction Q M := representationAction q.val
      obtain ⟨f, k, red⟩ := local_map a.val b.val
      have eq_a : kernelRepresentation (p := p) (S a.val) = q.val := congrArg Subtype.val a.property
      have eq_b : kernelRepresentation (p := p) (S b.val) = q.val := congrArg Subtype.val b.property
      apply extensions_equiv_of_local_map (S a.val) σ (S b.val) τ (L : Subgroup Q)
        (sylow_index_invertible L) _ _ f k red
      · intro g x
        change σ g * (S a.val).inl (Multiplicative.ofAdd x) =
          (S a.val).inl (Multiplicative.ofAdd (q.val g x)) * σ g
        rw [← eq_a]
        exact kernelRepresentation_section (S a.val) σ g x
      · intro g x
        change τ g * (S b.val).inl (Multiplicative.ofAdd x) =
          (S b.val).inl (Multiplicative.ofAdd (q.val g x)) * τ g
        rw [← eq_b]
        exact kernelRepresentation_section (S b.val) τ g x
    exact marked_extension_fiber_bound (fun i : F q => E i.val) P (fun i : F q => S i.val)
      (fun i : F q => mark i.val) (fun i : F q => allowed i.val) eq_ext
      (fun a b e j => transport a.val b.val e j)
      (fun a b e h => Subtype.ext (distinct a.val b.val e h)) capacity (fun a j => bounds a.val j)
  let (q : T) : Finite (F q) := (fd q).1
  let iso : ι ≃ ((q : T) × F q) :=
    { toFun := fun i => ⟨act i, i, rfl⟩
      invFun := fun x => x.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨q, i, rfl⟩; rfl }
  refine ⟨Finite.of_injective iso iso.injective, ?_⟩
  calc
    _ = ∑ q : T, Nat.card (F q) := (Nat.card_congr iso).trans Nat.card_sigma
    _ ≤ ∑ _q : T, ∏ j, capacity j := Finset.sum_le_sum (fun q _ => (fd q).2)
    _ = Nat.card T * ∏ j, capacity j := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (irreducible_actions_card_bound Z Q M)

end ChiefStep

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

section CoprimeLifts
variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

/-- Lifts of a given map into the quotient are conjugate by the abelian kernel
when the domain order acts invertibly on it. -/
theorem lifts_conjugate_of_invertible_card {X Q : Type*} [Group X] [Group Q] [Fintype G]
    (S : GroupExtension (Multiplicative M) X Q)
    (index_invertible : Function.Bijective (fun z : M => Fintype.card G • z))
    (ψ : G →* Q) (f t : G →* X)
    (hf : ∀ x, S.rightHom (f x) = ψ x) (ht : ∀ x, S.rightHom (t x) = ψ x)
    (action : ∀ x a, t x * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (x • a)) * t x) :
    ∃ a : Multiplicative M, ∀ x, f x = S.inl a * t x * (S.inl a)⁻¹ := by
  have lift (x : G) : ∃ a : Multiplicative M, f x = S.inl a * t x := by
    have mem : f x * (t x)⁻¹ ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, hf, ht]
    obtain ⟨a, ha⟩ := mem
    exact ⟨a, by simp [ha]⟩
  choose d hd using lift
  let b (x : G) := (d x).toAdd
  have hb (x : G) : f x = S.inl (Multiplicative.ofAdd (b x)) * t x := hd x
  have crossed (x y : G) : b (x*y) = b x + x • b y := by
    have h : S.inl (Multiplicative.ofAdd (b (x*y))) * t (x*y) =
        S.inl (Multiplicative.ofAdd (b x + x • b y)) * t (x*y) := by
      calc
        _ = f x * f y := by rw [← hb, map_mul]
        _ = (S.inl (Multiplicative.ofAdd (b x)) * (t x *
            S.inl (Multiplicative.ofAdd (b y)))) * t y := by rw [hb x, hb y]; simp [mul_assoc]
        _ = _ := by
          rw [action, ofAdd_add, map_mul, map_mul]
          simp [mul_assoc]
    exact congrArg Multiplicative.toAdd (S.inl_injective (mul_right_cancel h))
  obtain ⟨a,ha⟩ := crossed_hom_principal index_invertible b crossed
  refine ⟨Multiplicative.ofAdd a, fun x => ?_⟩
  rw [hb, ha]
  calc
    _ = S.inl (Multiplicative.ofAdd a) * (S.inl (Multiplicative.ofAdd (x • (-a))) * t x) := by
      simp [sub_eq_add_neg, smul_neg, ofAdd_add, mul_assoc]
    _ = _ := by rw [← action]; simp [mul_assoc]

end CoprimeLifts

section QuotientLifts
variable {p : ℕ} {Q M : Type} [Fact p.Prime] [Group Q] [AddCommGroup M] [Module (ZMod p) M]

/-- Counting lifts over a coprime subgroup uses the abelian kernel rather than the full group. -/
theorem coprime_quotient_lifts_card_le {L E : Type} [Group L] [Finite L] [Group E] [Finite M]
    (S : GroupExtension (Multiplicative M) E Q) (ψ : L →* Q) (coprime : ¬ p ∣ Nat.card L) :
    Nat.card {f : L →* E // ∀ x, S.rightHom (f x) = ψ x} ≤ Nat.card M := by
  classical
  let I := {f : L →* E // ∀ x, S.rightHom (f x) = ψ x}
  change Nat.card I ≤ _
  by_cases h : Nonempty I
  · let t := Classical.choice h
    let _ : Fintype L := Fintype.ofFinite L
    let r : Representation (ZMod p) L M := (kernelRepresentation (p := p) S).comp ψ
    let _ : DistribMulAction L M := representationAction r
    have nz : (Fintype.card L : ZMod p) ≠ 0 := by
      intro hzero
      have hdiv := (ZMod.natCast_eq_zero_iff (Fintype.card L) p).mp hzero
      exact coprime (by simpa only [Nat.card_eq_fintype_card (α := L)] using hdiv)
    have invertible : Function.Bijective (fun a : M => Fintype.card L • a) := by
      simpa only [Nat.cast_smul_eq_nsmul] using (isUnit_iff_ne_zero.mpr nz).smul_bijective (β := M)
    have action (x : L) (a : M) : t.val x * S.inl (Multiplicative.ofAdd a) =
        S.inl (Multiplicative.ofAdd (x • a)) * t.val x := by
      change t.val x * S.inl (Multiplicative.ofAdd a) =
        S.inl (Multiplicative.ofAdd ((kernelRepresentation (p := p) S) (ψ x) a)) * t.val x
      have eq := kernelRepresentation_projection (p := p) S (t.val x) (Multiplicative.ofAdd a)
      rw [t.property x] at eq
      change (kernelRepresentation (p := p) S) (ψ x) a = _ at eq
      rw [eq]
      change t.val x * S.inl (Multiplicative.ofAdd a) =
        S.inl (S.conjAct (t.val x) (Multiplicative.ofAdd a)) * t.val x
      rw [S.inl_conjAct_comm, inv_mul_cancel_right]
    have ex (f : I) : ∃ a : Multiplicative M, ∀ x, f.val x = S.inl a * t.val x * (S.inl a)⁻¹ :=
      lifts_conjugate_of_invertible_card S invertible ψ f.val t.val f.property t.property action
    choose code hc using ex
    apply Nat.card_le_card_of_injective (fun i : I => (code i).toAdd)
    intro i j eq
    apply Subtype.ext
    ext x
    rw [hc i x, hc j x, Multiplicative.toAdd.injective eq]
  · have empty : IsEmpty I := ⟨fun x => h ⟨x⟩⟩
    rw [Nat.card_eq_zero.mpr (.inl empty)]
    exact Nat.zero_le _

/-- All marks over a fixed chief extension fit the step budget. The selected
prime pays for generator images, and each coprime prime pays for one kernel element. -/
theorem chief_mark_lift_budget {J E : Type} [Fintype J] [DecidableEq J] [Group E] [Finite E] [Finite M]
    (S : GroupExtension (Multiplicative M) E Q) (P : J → Type)
    [∀ j, Group (P j)] [∀ j, Finite (P j)]
    (j₀ : J) (r : ℕ) (size : Nat.card (P j₀) ≤ 2^r)
    (coprime : ∀ j ≠ j₀, ¬ p ∣ Nat.card (P j))
    (ψ : ∀ j, P j →* Q) (K : ∀ j, Subgroup (P j))
    (inc : ∀ j, K j →* Multiplicative M) :
    (∀ j, Nat.card {f : P j →* E // (∀ k : K j, f k = S.inl (inc j k)) ∧
       ∀ x, S.rightHom (f x) = ψ j x} ≤ if j=j₀ then Nat.card M^r else Nat.card M) ∧
    (∏ j : J, if j=j₀ then Nat.card M^r else Nat.card M) ≤ Nat.card M^(r+Fintype.card J) := by
  constructor
  · intro j
    by_cases eq : j=j₀
    · subst j
      rw [if_pos rfl]
      obtain ⟨d,v,gen,hd⟩ := subgroup_generating_tuple (P j₀) ⊤
      have gen' : Subgroup.closure ((K j₀ : Set (P j₀)) ∪ Set.range v) = ⊤ := by
        apply le_antisymm le_top
        rw [← gen]
        exact Subgroup.closure_mono Set.subset_union_right
      have hd' : d ≤ r := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((hd.trans (Subgroup.card_top.trans_le size)))
      have markCount := marked_lifts_card_le S (K j₀) (S.inl.comp (inc j₀)) (ψ j₀) v gen'
      have hm : Nat.card (Multiplicative M) = Nat.card M := Nat.card_congr Multiplicative.toAdd
      rw [hm] at markCount
      exact markCount.trans (Nat.pow_le_pow_right Nat.card_pos hd')
    · rw [if_neg eq]
      let _ : Finite (P j →* E) := Finite.of_injective
        (fun f : P j →* E => (f : P j → E)) DFunLike.coe_injective
      let L := {f : P j →* E // ∀ x, S.rightHom (f x) = ψ j x}
      let restrict (f : {f : P j →* E // (∀ k : K j, f k = S.inl (inc j k)) ∧
          ∀ x, S.rightHom (f x) = ψ j x}) : L := ⟨f.val, f.property.2⟩
      have less := Nat.card_le_card_of_injective restrict
        (fun _ _ f => Subtype.ext (congrArg (fun l : L => l.val) f))
      exact less.trans (coprime_quotient_lifts_card_le S (ψ j) (coprime j eq))
  · calc
      _ ≤ ∏ j : J, (if j=j₀ then Nat.card M^r else 1) * Nat.card M := by
        apply Finset.prod_le_prod'
        intro j _
        by_cases eq : j=j₀
        · simp only [eq]
          exact Nat.le_mul_of_pos_right _ Nat.card_pos
        · simp [eq]
      _ = Nat.card M^r * Nat.card M^(Fintype.card J) := by
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_const]
        simp
      _ = _ := (pow_add ..).symm

end QuotientLifts

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

variable {P E F Q : Type*} [Group P] [Group E] [Group F] [Group Q]

/-- A marked subgroup containing the extension kernel supplies a model for the
kernel in the abstract marked subgroup. -/
def extensionFromMark (m : P →* E) (π : E →* Q) (hm : Function.Injective m)
    (hπ : Function.Surjective π) (K : Subgroup P) (hK : K = (π.comp m).ker)
    (contains : π.ker ≤ m.range) : GroupExtension K E Q where
  inl := m.comp K.subtype
  rightHom := π
  inl_injective := hm.comp Subtype.val_injective
  rightHom_surjective := hπ
  range_inl_eq_ker_rightHom := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      have hx := x.property
      change (x : P) ∈ K at hx
      exact hK.le hx
    · intro x hx
      obtain ⟨y,rfl⟩ := contains hx
      refine ⟨⟨y, ?_⟩, rfl⟩
      rw [hK]
      exact hx

/-- The preimage of the image of a marked subgroup is the original subgroup
when it contains the entire kernel. -/
noncomputable def markedPreimage (m : P →* E) (π : E →* Q) (hm : Function.Injective m)
    (contains : π.ker ≤ m.range) : P ≃* (π.comp m).range.comap π := by
  have he : (π.comp m).range.comap π = m.range := by
    rw [MonoidHom.range_comp, Subgroup.comap_map_eq_self contains]
  exact (MonoidHom.ofInjective hm).trans (MulEquiv.subgroupCongr he.symm)

private theorem coe_markedPreimage (m : P →* E) (π : E →* Q) (hm : Function.Injective m)
    (contains : π.ker ≤ m.range) (x : P) :
    (markedPreimage m π hm contains x : E) = m x := by
  simp [markedPreimage, MonoidHom.ofInjective_apply]

/-- Equal marked quotient maps yield the local map needed for the extension
comparison, using only the common abstract marked subgroup. -/
theorem compatible_local_map_of_mark (m : P →* E) (m' : P →* F) (π : E →* Q) (π' : F →* Q)
    (hm : Function.Injective m) (contains : π.ker ≤ m.range) (same : π.comp m = π'.comp m') :
    ∃ f : ((π.comp m).range.comap π) →* F,
      (∀ x : P, f (markedPreimage m π hm contains x) = m' x) ∧
      ∀ x : (π.comp m).range.comap π, π' (f x) = π x := by
  let e := markedPreimage m π hm contains
  let f := m'.comp e.symm.toMonoidHom
  refine ⟨f, ?_, ?_⟩
  · intro x
    change m' (e.symm (e x)) = m' x
    rw [MulEquiv.symm_apply_apply]
  · intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change π' (m' (e.symm (e y))) = π (e y)
    rw [MulEquiv.symm_apply_apply, coe_markedPreimage]
    exact (DFunLike.congr_fun same y).symm

/-- A factor of size `k` pays for at least `log₂ k` bits of the recursive drop. -/
theorem chief_factor_log_drop {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.log 2 a + Nat.log 2 b ≤ Nat.log 2 (a*b) := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_log_le_self _ ha) (Nat.pow_log_le_self _ hb)

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

/-- Count a family with the same recorded kernel tuple and marked quotient.
The bound charges the possible actions and all choices of marked Sylow lifts. -/
theorem fixed_label_quotient_family_bound {J : Type} {I : Type*} [Fintype J] [DecidableEq J]
    {P : J → FiniteGrp.{0}} {j₀ : J} {k r p : ℕ} [Fact p.Prime] (L : KernelLabel P j₀ k)
    (hkr : k ≤ 2^r) (hk : 1 < k) (hJ : Fintype.card J ≤ r)
    (hP : Nat.card (P j₀) ≤ 2^r) (coprime : ∀ j ≠ j₀, ¬ p ∣ Nat.card (P j))
    (E : I → FiniteGrp.{0}) (Q : FiniteGrp.{0}) (π : ∀ i, E i →* Q)
    (surj : ∀ i, Function.Surjective (π i))
    (mark : ∀ i j, P j →* E i) (marksInj : ∀ i j, Function.Injective (mark i j))
    (markSize : ∀ i, Nat.card (P j₀) = p^(Nat.card (E i)).factorization p)
    (contain : ∀ i, (π i).ker ≤ (mark i j₀).range)
    (kerLabel : ∀ i j, L.K j = ((π i).comp (mark i j)).ker)
    (elementary : ∀ i, IsMulCommutative (π i).ker ∧ ∀ x : (π i).ker, x^p = 1)
    (minimal : ∀ i (B : Subgroup (E i)), B.Normal → B ≤ (π i).ker → B = ⊥ ∨ B = (π i).ker)
    (ψ : ∀ j, P j →* Q) (projection : ∀ i j, (π i).comp (mark i j) = ψ j)
    (distinct : ∀ i i' (e : E i ≃* E i'), (∀ j x, e (mark i j x) = mark i' j x) → i = i') :
    Finite I ∧ Nat.card I ≤ Nat.card Q * k^(3*r) := by
  classical
  by_cases hn : Nonempty I
  swap
  · let empty : IsEmpty I := ⟨fun x => hn ⟨x⟩⟩
    exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩
  let i₀ := Classical.choice hn
  let K := L.K j₀
  let extK (i : I) : GroupExtension K (E i) Q :=
    extensionFromMark (mark i j₀) (π i) (marksInj i j₀) (surj i) K (kerLabel i j₀) (contain i)
  let kernelIso : K ≃* (π i₀).ker :=
    (MonoidHom.ofInjective (extK i₀).inl_injective).trans
      (MulEquiv.subgroupCongr (extK i₀).range_inl_eq_ker_rightHom)
  let _ : IsMulCommutative (π i₀).ker := (elementary i₀).1
  have comm (x y : K) : x*y = y*x := by
    apply kernelIso.injective
    rw [map_mul, map_mul]
    exact IsMulCommutative.is_comm.comm ..
  let _ : CommGroup K := { (inferInstance : Group K) with mul_comm := comm }
  let M := Additive K
  have torsion (a : K) : a^p = 1 := by
    apply kernelIso.injective
    rw [map_pow, map_one]
    exact (elementary i₀).2 _
  letI moduleM : Module (ZMod p) M := AddCommGroup.zmodModule (fun a : M =>
    show (show K from a)^p = 1 from torsion a)
  let _ : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr
    ((Subgroup.one_lt_card_iff_ne_bot K).mp (L.size.symm ▸ hk))
  let _ : Nontrivial M := inferInstanceAs (Nontrivial (Additive K))
  let _ : Finite M := inferInstanceAs (Finite (Additive K))
  letI finiteModuleM : Module.Finite (ZMod p) M := Module.Finite.of_finite (R := ZMod p) (M := M)
  have cardM : Nat.card M = k := (Nat.card_congr Additive.toMul).trans L.size
  let ext (i : I) : GroupExtension (Multiplicative M) (E i) Q := extK i
  have min_ext (i : I) (B : Subgroup (E i)) (hB : B.Normal) (hle : B ≤ (ext i).inl.range) :
      B = ⊥ ∨ B = (ext i).inl.range := by
    rw [(ext i).range_inl_eq_ker_rightHom] at hle ⊢
    exact minimal i B hB hle
  let syl := (sylowOfMark (mark i₀ j₀) (marksInj i₀ j₀) (markSize i₀)).mapSurjective (surj i₀)
  have syl_eq : (syl : Subgroup Q) = (ψ j₀).range := by
    change (mark i₀ j₀).range.map (π i₀) = _
    rw [← MonoidHom.range_comp, projection]
  have localMaps (i i' : I) : ∃ f : ((syl : Subgroup Q).comap (ext i).rightHom) →* E i',
      (∀ a : Multiplicative M, f ⟨(ext i).inl a, by
        change (ext i).rightHom ((ext i).inl a) ∈ (syl : Subgroup Q)
        rw [(ext i).rightHom_inl]
        exact (syl : Subgroup Q).one_mem⟩ = (ext i').inl a) ∧
      (∀ x, (ext i').rightHom (f x) = (ext i).rightHom x) := by
    have hsame := (projection i j₀).trans (projection i' j₀).symm
    obtain ⟨f, lift, proj⟩ := compatible_local_map_of_mark (mark i j₀) (mark i' j₀)
      (π i) (π i') (marksInj i j₀) (contain i) hsame
    have rEq : (syl : Subgroup Q) = ((π i).comp (mark i j₀)).range := by
      rw [syl_eq, projection]
    let tr := MulEquiv.subgroupCongr (congrArg (Subgroup.comap (π i)) rEq)
    refine ⟨f.comp tr.toMonoidHom, ?_, ?_⟩
    · intro a
      have h : tr (⟨(ext i).inl a, by
          change (ext i).rightHom ((ext i).inl a) ∈ (syl : Subgroup Q)
          rw [(ext i).rightHom_inl]
          exact (syl : Subgroup Q).one_mem⟩ : (syl : Subgroup Q).comap (π i)) =
          markedPreimage (mark i j₀) (π i) (marksInj i j₀) (contain i) (a : K).val := by
        apply Subtype.ext
        change (mark i j₀) (a : K).val = _
        rw [coe_markedPreimage]
      change f (tr _) = (ext i').inl a
      exact (congrArg f h).trans (lift (a : K).val)
    · intro x
      exact proj (tr x)
  let inc (j : J) : L.K j →* Multiplicative M :=
    if h : j=j₀ then by subst j; exact MonoidHom.id K else 1
  have restrict_mark (i : I) (j : J) (a : L.K j) : (mark i j) a = (ext i).inl (inc j a) := by
    by_cases eq : j=j₀
    · subst j
      simp only [inc, dif_pos rfl]
      rfl
    · have one : (a : P j) = 1 := Subgroup.mem_bot.mp (L.trivial j eq ▸ a.property)
      simp [inc, eq, one]
  let allowed (i : I) (j : J) (f : P j →* E i) :=
    (∀ a : L.K j, f a = (ext i).inl (inc j a)) ∧ (∀ x, (ext i).rightHom (f x) = ψ j x)
  have transport (a b : I) (e : (ext a).Equiv (ext b)) (j : J) :
      allowed b j (e.toMulEquiv.toMonoidHom.comp (mark a j)) := by
    constructor
    · intro x
      change e (mark a j x) = (ext b).inl (inc j x)
      rw [restrict_mark, e.map_inl]
    · intro x
      change (ext b).rightHom (e (mark a j x)) = _
      rw [e.rightHom_map]
      exact DFunLike.congr_fun (projection a j) x
  let cap (j : J) := if j=j₀ then Nat.card M^r else Nat.card M
  have mark_budget (i : I) := chief_mark_lift_budget (ext i) (fun j => P j) j₀ r hP coprime ψ L.K inc
  obtain ⟨fi, bound⟩ := fixed_chief_step_bound (p := p) (Q := Q) (M := M) (fun i => E i) (fun j => P j) ext min_ext syl localMaps
    mark allowed transport (fun a b e h => distinct a b e.toMulEquiv h) cap
    (fun i j => (mark_budget i).1 j)
  refine ⟨fi, bound.trans ?_⟩
  have dim : Module.finrank (ZMod p) M ≤ r := by
    have hrepr : p^Module.finrank (ZMod p) M = k := by
      calc
        _ = Nat.card (ZMod p) ^ Module.finrank (ZMod p) M :=
          congrArg (fun a : ℕ => a ^ Module.finrank (ZMod p) M) (Nat.card_zmod p).symm
        _ = Nat.card M :=
          (@Module.natCard_eq_pow_finrank (ZMod p) M inferInstance inferInstance moduleM finiteModuleM).symm
        _ = k := cardM
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans (hrepr.trans_le hkr))
  calc
    _ ≤ (Nat.card Q * Nat.card M ^ Module.finrank (ZMod p) M) *
        Nat.card M^(r+Fintype.card J) := Nat.mul_le_mul_left _ (mark_budget i₀).2
    _ = Nat.card Q * k^(Module.finrank (ZMod p) M + (r+Fintype.card J)) := by
      rw [cardM, mul_assoc, ← pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

end Erdos1160ChiefSeries

open CategoryTheory Erdos1160
open scoped BigOperators

namespace Erdos1160ChiefSeries

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def cls (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def orderClasses (n : ℕ) : Set IsoClass := cls '' {G : FiniteGrp.{0} | Nat.card G = n}

private theorem cls_eq_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) : cls X = cls Y :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

private noncomputable def classMulEquiv {X Y : FiniteGrp.{0}} (h : cls X = cls Y) : X ≃* Y :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice (Quotient.exact h))).groupIsoToMulEquiv

/-- Multiplication-table encoding, adapted from @wispiANt's finite_classes in PR #18023. -/
theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  classical
  let T := {m : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = m}
  let model (t : T) := @FiniteGrp.of (Fin n) t.property.choose inferInstance
  let c (t : T) := cls (model t)
  have cover : orderClasses n ⊆ Set.range c := by
    rintro _ ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : T := ⟨law.mul, law, rfl⟩
    refine ⟨t, cls_eq_of_mulEquiv ?_⟩
    let f : model t ≃* G :=
      { toEquiv := e
        map_mul' := fun a b =>
          (congrArg e (congrFun (congrFun t.property.choose_spec a) b)).trans
            (e.apply_symm_apply (e a * e b)) }
    exact f
  exact (Set.finite_range c).subset cover

noncomputable def representative {n : ℕ} (x : orderClasses n) : FiniteGrp.{0} :=
  Classical.choose x.property

theorem representative_cls {n : ℕ} (x : orderClasses n) : cls (representative x) = x.val :=
  (Classical.choose_spec x.property).2

theorem representative_card {n : ℕ} (x : orderClasses n) : Nat.card (representative x) = n :=
  (Classical.choose_spec x.property).1

abbrev Profile (n : ℕ) := (p : n.primeFactors) → orderClasses ((p : ℕ)^n.factorization p)


/-- A group with injections identifying the specified abstract Sylow groups in it. -/
structure Marked (n : ℕ) {I : Type} (P : I → FiniteGrp.{0}) where
  group : FiniteGrp.{0}
  size : Nat.card group = n
  mark : ∀ i : I, P i →* group
  mark_injective : ∀ i, Function.Injective (mark i)

def markedSetoid (n : ℕ) {I : Type} (P : I → FiniteGrp.{0}) : Setoid (Marked n P) where
  r X Y := ∃ e : X.group ≃* Y.group, ∀ i x, e (X.mark i x) = Y.mark i x
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro X
      exact ⟨MulEquiv.refl _, fun _ _ => rfl⟩
    · intro X Y h
      obtain ⟨e,he⟩ := h
      exact ⟨e.symm, fun i x => by rw [← he, MulEquiv.symm_apply_apply]⟩
    · intro X Y Z h₁ h₂
      obtain ⟨e,he⟩ := h₁
      obtain ⟨f,hf⟩ := h₂
      exact ⟨e.trans f, fun i x => by rw [MulEquiv.trans_apply, he, hf]⟩

abbrev MarkedClass (n : ℕ) {I : Type} (P : I → FiniteGrp.{0}) := Quotient (markedSetoid n P)

def forgetMarked {n : ℕ} {I : Type} {P : I → FiniteGrp.{0}} : MarkedClass n P → IsoClass :=
  Quotient.lift (fun X => cls X.group) (fun _ _ e => cls_eq_of_mulEquiv e.choose)

private theorem profile_cover (n : ℕ) : orderClasses n ⊆
    Set.range (fun z : (p : Profile n) × MarkedClass n (fun i => representative (p i)) =>
      forgetMarked z.2) := by
  classical
  rintro _ ⟨G, rfl, rfl⟩
  let syl (p : (Nat.card G).primeFactors) : Sylow (p : ℕ) G := by
    let _ : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
    exact default
  let p : Profile (Nat.card G) := fun i => by
    let _ : Fact (i : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors i.property⟩
    exact ⟨cls (FiniteGrp.of (syl i)), FiniteGrp.of (syl i), (syl i).card_eq_multiplicity, rfl⟩
  let e (i : (Nat.card G).primeFactors) : representative (p i) ≃* (syl i) :=
    classMulEquiv (representative_cls (p i))
  let marked : Marked (Nat.card G) (fun i => representative (p i)) :=
    ⟨G, rfl, fun i => (syl i).toSubgroup.subtype.comp (e i).toMonoidHom,
      fun i => Subtype.val_injective.comp (e i).injective⟩
  exact ⟨⟨p, Quotient.mk _ marked⟩, rfl⟩

theorem profile_card (q : ℕ) : Nat.card (Profile q) =
    ∏ p ∈ q.primeFactors, g (p^q.factorization p) := by
  rw [Nat.card_pi]
  change (∏ p : q.primeFactors, g (p^q.factorization p)) = _
  exact Finset.prod_finset_coe (fun p => g (p^q.factorization p)) q.primeFactors

/-- Summing a uniform marked-fiber bound over all Sylow profiles bounds `g n`. -/
theorem all_groups_bound_of_marked_fibers (E : ℕ) {n r : ℕ}
    (bound : ∀ p : Profile n,
      Finite (MarkedClass n (fun i => representative (p i))) ∧
      Nat.card (MarkedClass n (fun i => representative (p i))) ≤ 2^(E*(r+1)^2)) :
    g n ≤ (∏ p ∈ n.primeFactors, g (p^n.factorization p)) * 2^(E*(r+1)^2) := by
  classical
  let _ (p : n.primeFactors) : Finite (orderClasses ((p : ℕ)^n.factorization p)) :=
    (orderClasses_finite _).to_subtype
  let _ : Finite (Profile n) := inferInstanceAs (Finite (∀ p : n.primeFactors, orderClasses _))
  let _ := Fintype.ofFinite (Profile n)
  let _ (p : Profile n) : Finite (MarkedClass n (fun i => representative (p i))) := (bound p).1
  let T := (p : Profile n) × MarkedClass n (fun i => representative (p i))
  let realize (z : T) := forgetMarked z.2
  change (orderClasses n).ncard ≤ _
  calc
    _ ≤ (Set.range realize).ncard := Set.ncard_le_ncard (profile_cover n) (Set.finite_range _)
    _ ≤ Nat.card T := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ p : Profile n, Nat.card (MarkedClass n (fun i => representative (p i))) := Nat.card_sigma
    _ ≤ ∑ _p : Profile n, 2^(E*(r+1)^2) := Finset.sum_le_sum fun p _ => (bound p).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card, profile_card]

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

structure PrescribedSylowSizes {J : Type} (prime : J → ℕ) (n : ℕ) (P : J → FiniteGrp.{0}) : Prop where
  positive : 0 < n
  size : ∀ j, Nat.card (P j) = prime j ^ n.factorization (prime j)
  cover : ∀ p : ℕ, p.Prime → p ∣ n → ∃ j, prime j = p

structure ChiefLabel {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) where
  coordinate : J
  k : ℕ
  k_gt : 1 < k
  k_le : k ≤ n
  kernels : KernelLabel P coordinate k

noncomputable def ChiefLabel.models {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}}
    (D : ChiefLabel n P) (j : J) : FiniteGrp.{0} := D.kernels.models j

noncomputable def ChiefLabel.quotientMap {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}}
    (D : ChiefLabel n P) (j : J) : P j →* D.models j := by
  let _ := D.kernels.normal j
  exact QuotientGroup.mk' (D.kernels.K j)

/-- Data for one step of the chief-kernel encoding of a marked group. -/
structure ChiefPacket {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ)
    (x : MarkedClass n P) (D : ChiefLabel n P) where
  source : Marked n P
  source_class : Quotient.mk (markedSetoid n P) source = x
  target : Marked (n / D.k) D.models
  target_valid : PrescribedSylowSizes prime (n / D.k) D.models
  order_factor : D.k * (n / D.k) = n
  π : source.group →* target.group
  surj : Function.Surjective π
  contain : π.ker ≤ (source.mark D.coordinate).range
  kerLabel : ∀ j, D.kernels.K j = (π.comp (source.mark j)).ker
  elementary : IsMulCommutative π.ker ∧ ∀ a : π.ker, a^(prime D.coordinate) = 1
  minimal : ∀ B : Subgroup source.group, B.Normal → B ≤ π.ker → B = ⊥ ∨ B = π.ker
  mark_project : ∀ j, π.comp (source.mark j) = (target.mark j).comp (D.quotientMap j)

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/- ### Section A: Arithmetic and factorial bounds -/

private theorem two_le_pow_two_sub_one {p : ℕ} (hp : 2 ≤ p) : p ≤ 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 + (k + 1) - 1 = (2 + k - 1) + 1 := by omega
    rw [h1, pow_succ]
    omega

theorem prime_pow_factorization_factorial_le {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p ^ (k.factorial).factorization p ≤ 2 ^ k := by
  by_cases hk : k = 0
  · subst hk; simp
  · let _ : Fact p.Prime := ⟨hp⟩
    have hfac : (k.factorial).factorization p = padicValNat p k.factorial :=
      Nat.factorization_def k.factorial hp
    have hlt : (p - 1) * padicValNat p k.factorial < k :=
      sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hk
    rw [hfac]
    calc
      p ^ padicValNat p k.factorial
          ≤ (2 ^ (p - 1)) ^ padicValNat p k.factorial :=
            Nat.pow_le_pow_left (two_le_pow_two_sub_one hp.two_le) _
      _ = 2 ^ ((p - 1) * padicValNat p k.factorial) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt.le

private theorem prod_range_succ_eq_factorial (w : ℕ) :
    ∏ i ∈ Finset.range w, (i + 1) = w.factorial := by
  induction w with
  | zero => simp
  | succ w ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]

private theorem prod_range_sub_eq_factorial (w : ℕ) :
    ∏ i ∈ Finset.range w, (w - i) = w.factorial := by
  have h := Finset.prod_range_reflect (fun i => i + 1) w
  have hcongr : ∏ i ∈ Finset.range w, (w - 1 - i + 1) = ∏ i ∈ Finset.range w, (w - i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hlt := Finset.mem_range.mp hi
    omega
  rw [← hcongr, h, prod_range_succ_eq_factorial]

theorem pow_self_le_factorial_sq (w : ℕ) : w ^ w ≤ w.factorial ^ 2 := by
  calc
    w ^ w = ∏ _i ∈ Finset.range w, w := by simp
    _ ≤ ∏ i ∈ Finset.range w, (i + 1) * (w - i) := by
      apply Finset.prod_le_prod'
      intro i hi
      have hlt := Finset.mem_range.mp hi
      have hw : w - i = (w - 1 - i) + 1 := by omega
      have hw2 : w = i + (w - 1 - i) + 1 := by omega
      rw [hw]
      nlinarith
    _ = (∏ i ∈ Finset.range w, (i + 1)) * (∏ i ∈ Finset.range w, (w - i)) :=
      Finset.prod_mul_distrib
    _ = w.factorial * w.factorial := by
      rw [prod_range_succ_eq_factorial, prod_range_sub_eq_factorial]
    _ = w.factorial ^ 2 := (pow_two _).symm

private theorem succ_sq_le_four_mul_two_pow (t : ℕ) : (t + 1) ^ 2 ≤ 4 * 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    by_cases ht : t < 2
    · interval_cases t <;> decide
    · rw [pow_succ 2 t]
      nlinarith

theorem pow_le_two_pow_four_mul_of_factorial_le {w r : ℕ} (hw : w.factorial ≤ 2 ^ r) :
    r ^ w ≤ 2 ^ (4 * r) := by
  by_cases hcase : r ≤ w ^ 2
  · have hww : w ^ w ≤ 2 ^ (2 * r) := calc
      w ^ w ≤ w.factorial ^ 2 := pow_self_le_factorial_sq w
      _ ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left hw 2
      _ = 2 ^ (2 * r) := by rw [← pow_mul, Nat.mul_comm]
    calc
      r ^ w ≤ (w ^ 2) ^ w := Nat.pow_le_pow_left hcase w
      _ = (w ^ w) ^ 2 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ (2 ^ (2 * r)) ^ 2 := Nat.pow_le_pow_left hww 2
      _ = 2 ^ (4 * r) := by rw [← pow_mul]; congr 1; ring
  · have hw2 : w ^ 2 < r := Nat.lt_of_not_ge hcase
    have hr : 0 < r := by omega
    let t := Nat.log 2 r
    let s := t + 1
    have hlow : 2 ^ t ≤ r := Nat.pow_log_le_self 2 hr.ne'
    have hhigh : r ≤ 2 ^ s := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) r).le
    have hs2 : s ^ 2 ≤ 4 * r := (succ_sq_le_four_mul_two_pow t).trans (Nat.mul_le_mul_left 4 hlow)
    have hws2 : (w * s) ^ 2 ≤ (2 * r) ^ 2 := by
      calc
        (w * s) ^ 2 = w ^ 2 * s ^ 2 := mul_pow w s 2
        _ ≤ r * (4 * r) := Nat.mul_le_mul hw2.le hs2
        _ = (2 * r) ^ 2 := by ring
    have hws : w * s ≤ 2 * r := by nlinarith
    calc
      r ^ w ≤ (2 ^ s) ^ w := Nat.pow_le_pow_left hhigh w
      _ = 2 ^ (s * w) := (pow_mul 2 s w).symm
      _ ≤ 2 ^ (4 * r) := Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm]; omega)

private theorem factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1)
      (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

theorem factorial_pow_le_of_factorial_le {k w r : ℕ} (hk : k ≤ r) (hw : w.factorial ≤ 2 ^ r) :
    k.factorial ^ w ≤ 2 ^ (4 * r ^ 2) := by
  have hkrr : k.factorial ≤ r ^ r :=
    (Nat.factorial_le hk).trans (factorial_le_pow_self r)
  calc
    k.factorial ^ w ≤ (r ^ r) ^ w := Nat.pow_le_pow_left hkrr w
    _ = (r ^ w) ^ r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ ≤ (2 ^ (4 * r)) ^ r := Nat.pow_le_pow_left (pow_le_two_pow_four_mul_of_factorial_le hw) r
    _ = 2 ^ (4 * r ^ 2) := by rw [← pow_mul]; congr 1; ring

private theorem fin_prod_succ_eq_factorial (w : ℕ) :
    (∏ i : Fin w, (i.val + 1)) = w.factorial := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.factorial_succ, Nat.mul_comm]

theorem primeFactors_card_factorial_le {n : ℕ} (hn : 0 < n) :
    n.primeFactors.card.factorial ≤ n := by
  let S := n.primeFactors
  let w := S.card
  let e : Fin w ↪o ℕ := S.orderEmbOfFin rfl
  have hge : ∀ (i : ℕ) (hi : i < w), i + 1 ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      have hp := Nat.prime_of_mem_primeFactors (S.orderEmbOfFin_mem rfl ⟨0, hi⟩)
      exact le_trans (by decide : 1 ≤ 2) hp.two_le
    | succ i ih =>
      intro hi
      have hi' : i < w := Nat.lt_of_succ_lt hi
      have hlt : e ⟨i, hi'⟩ < e ⟨i + 1, hi⟩ :=
        e.strictMono (show (⟨i, hi'⟩ : Fin w) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      have hprev := ih hi'
      omega
  have hprod_eq : (∏ i : Fin w, e i) = ∏ p ∈ S, p := by
    have himg : Finset.image (fun i : Fin w => e i) Finset.univ = S :=
      S.image_orderEmbOfFin_univ rfl
    rw [← himg, Finset.prod_image (fun a _ b _ h => e.injective h)]
  calc
    w.factorial = ∏ i : Fin w, (i.val + 1) := (fin_prod_succ_eq_factorial w).symm
    _ ≤ ∏ i : Fin w, e i := Finset.prod_le_prod' (fun i _ => hge i.val i.isLt)
    _ = ∏ p ∈ S, p := hprod_eq
    _ ≤ ∏ p ∈ S, p ^ n.factorization p := by
      apply Finset.prod_le_prod'
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpos : 0 < n.factorization p :=
        hpr.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
      simpa using Nat.pow_le_pow_right hpr.pos hpos
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

private theorem prod_dvd_of_pairwise_coprime {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (b : ℕ)
    (hcop : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (f x).Coprime (f y))
    (hdvd : ∀ x ∈ s, f x ∣ b) :
    (∏ x ∈ s, f x) ∣ b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have hcop_rest : (f a).Coprime (∏ x ∈ s, f x) :=
      Nat.coprime_prod_right_iff.mpr fun x hx =>
        hcop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => has (h ▸ hx))
    have hdvd_rest : (∏ x ∈ s, f x) ∣ b :=
      ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
         (fun x hx => hdvd x (Finset.mem_insert_of_mem hx))
    exact hcop_rest.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s)) hdvd_rest

/- ### Section B: Ordered products, internal direct products, and socle decomposition -/

def prodOfFn {H : Type*} [Monoid H] : ∀ {k : ℕ}, (Fin k → H) → H
  | 0, _ => 1
  | _ + 1, x => prodOfFn (Fin.init x) * x (Fin.last _)

private theorem prodOfFn_one {H : Type*} [Monoid H] (k : ℕ) :
    prodOfFn (fun _ : Fin k => (1 : H)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prodOfFn (fun _ : Fin k => (1 : H)) * 1 = 1
    rw [ih, mul_one]

private theorem commute_prodOfFn_left {H : Type*} [Monoid H] {k : ℕ} {x : Fin k → H} {a : H}
    (h : ∀ i, Commute (x i) a) : Commute (prodOfFn x) a := by
  induction k with
  | zero => exact Commute.one_left a
  | succ k ih =>
    exact (ih (fun i => h (Fin.castSucc i))).mul_left (h (Fin.last k))

private theorem prodOfFn_mul {H : Type*} [Monoid H] {k : ℕ} (x y : Fin k → H)
    (hcomm : ∀ i j : Fin k, i ≠ j → Commute (x i) (y j)) :
    prodOfFn (fun i => x i * y i) = prodOfFn x * prodOfFn y := by
  induction k with
  | zero => simp [prodOfFn]
  | succ k ih =>
    change prodOfFn (fun i : Fin k => Fin.init x i * Fin.init y i) *
        (x (Fin.last k) * y (Fin.last k)) =
      (prodOfFn (Fin.init x) * x (Fin.last k)) * (prodOfFn (Fin.init y) * y (Fin.last k))
    rw [ih (Fin.init x) (Fin.init y) (fun i j hij =>
      hcomm (Fin.castSucc i) (Fin.castSucc j) (fun h => hij (Fin.castSucc_injective k h)))]
    have hc : Commute (prodOfFn (Fin.init y)) (x (Fin.last k)) :=
      commute_prodOfFn_left (fun i => (hcomm (Fin.last k) (Fin.castSucc i)
        (Fin.castSucc_lt_last i).ne').symm)
    calc
      (prodOfFn (Fin.init x) * prodOfFn (Fin.init y)) * (x (Fin.last k) * y (Fin.last k))
          = prodOfFn (Fin.init x) * (prodOfFn (Fin.init y) * x (Fin.last k)) * y (Fin.last k) := by
            simp [mul_assoc]
      _ = prodOfFn (Fin.init x) * (x (Fin.last k) * prodOfFn (Fin.init y)) * y (Fin.last k) := by
            rw [hc.eq]
      _ = (prodOfFn (Fin.init x) * x (Fin.last k)) * (prodOfFn (Fin.init y) * y (Fin.last k)) := by
            simp [mul_assoc]

private theorem prodOfFn_mulSingle {H : Type*} [Monoid H] {k : ℕ} (i : Fin k) (a : H) :
    prodOfFn (Pi.mulSingle (M := fun _ : Fin k => H) i a) = a := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ ?_ i
    · change prodOfFn (Fin.init (Pi.mulSingle (M := fun _ => H) (Fin.last k) a)) *
          Pi.mulSingle (M := fun _ => H) (Fin.last k) a (Fin.last k) = a
      have hinit : Fin.init (Pi.mulSingle (M := fun _ => H) (Fin.last k) a) = fun _ : Fin k => (1 : H) := by
        funext j
        change Pi.mulSingle (M := fun _ => H) (Fin.last k) a (Fin.castSucc j) = 1
        exact Pi.mulSingle_eq_of_ne (M := fun _ => H) (Fin.castSucc_lt_last j).ne a
      rw [hinit, prodOfFn_one, one_mul, Pi.mulSingle_eq_same]
    · intro j
      change prodOfFn (Fin.init (Pi.mulSingle (M := fun _ => H) (Fin.castSucc j) a)) *
          Pi.mulSingle (M := fun _ => H) (Fin.castSucc j) a (Fin.last k) = a
      have hlast : Pi.mulSingle (M := fun _ => H) (Fin.castSucc j) a (Fin.last k) = 1 :=
        Pi.mulSingle_eq_of_ne (M := fun _ => H) (Fin.castSucc_lt_last j).ne' a
      have hinit : Fin.init (Pi.mulSingle (M := fun _ => H) (Fin.castSucc j) a) =
          Pi.mulSingle (M := fun _ => H) j a := by
        funext l
        change Pi.mulSingle (M := fun _ => H) (Fin.castSucc j) a (Fin.castSucc l) =
          Pi.mulSingle (M := fun _ => H) j a l
        by_cases hlj : l = j
        · subst hlj; simp
        · have hne : Fin.castSucc l ≠ Fin.castSucc j := fun h => hlj (Fin.castSucc_injective k h)
          rw [Pi.mulSingle_eq_of_ne (M := fun _ => H) hne, Pi.mulSingle_eq_of_ne (M := fun _ => H) hlj]
      rw [hlast, mul_one, hinit, ih j]

private theorem prodOfFn_map {G H : Type*} [Monoid G] [Monoid H] (f : G →* H) :
    ∀ {k : ℕ} (x : Fin k → G), f (prodOfFn x) = prodOfFn (fun i => f (x i))
  | 0, _ => f.map_one
  | _ + 1, x => by
    change f (prodOfFn (Fin.init x) * x (Fin.last _)) = _
    rw [f.map_mul, prodOfFn_map f (Fin.init x)]
    rfl

private theorem prodOfFn_pi_mulSingle {k : ℕ} {T : Fin k → Type*} [∀ i, Group (T i)]
    (x : (i : Fin k) → T i) :
    prodOfFn (fun i : Fin k => Pi.mulSingle i (x i)) = x := by
  funext j
  induction k with
  | zero => exact Fin.elim0 j
  | succ k _ =>
    change (prodOfFn (Fin.init (fun i : Fin (k + 1) => Pi.mulSingle i (x i))) *
      Pi.mulSingle (Fin.last k) (x (Fin.last k))) j = x j
    rw [Pi.mul_apply]
    have hinit : ∀ l : Fin (k + 1),
        (prodOfFn (Fin.init (fun i : Fin (k + 1) => Pi.mulSingle i (x i)))) l =
        Fin.lastCases 1 (fun m => x (Fin.castSucc m)) l := by
      intro l
      refine Fin.lastCases ?_ ?_ l
      · simp only [Fin.lastCases_last]
        have heval := prodOfFn_map (Pi.evalMonoidHom T (Fin.last k))
            (Fin.init (fun i : Fin (k + 1) => Pi.mulSingle i (x i)))
        change (Pi.evalMonoidHom T (Fin.last k))
            (prodOfFn (Fin.init (fun i : Fin (k + 1) => Pi.mulSingle i (x i)))) = 1
        rw [heval]
        change prodOfFn (fun i : Fin k => Pi.evalMonoidHom T (Fin.last k)
            (Pi.mulSingle (Fin.castSucc i) (x (Fin.castSucc i)))) = 1
        have h1 : (fun i : Fin k => Pi.evalMonoidHom T (Fin.last k)
            (Pi.mulSingle (Fin.castSucc i) (x (Fin.castSucc i)))) = fun _ => 1 := by
          funext i
          exact Pi.mulSingle_eq_of_ne (Fin.castSucc_lt_last i).ne' _
        rw [h1, prodOfFn_one]
      · intro m
        simp only [Fin.lastCases_castSucc]
        have heval := prodOfFn_map (Pi.evalMonoidHom T (Fin.castSucc m))
            (Fin.init (fun i : Fin (k + 1) => Pi.mulSingle i (x i)))
        change (Pi.evalMonoidHom T (Fin.castSucc m))
            (prodOfFn (Fin.init (fun i : Fin (k + 1) => Pi.mulSingle i (x i)))) = x (Fin.castSucc m)
        rw [heval]
        change prodOfFn (fun i : Fin k => Pi.evalMonoidHom T (Fin.castSucc m)
            (Pi.mulSingle (Fin.castSucc i) (x (Fin.castSucc i)))) = x (Fin.castSucc m)
        have h2 : (fun i : Fin k => Pi.evalMonoidHom T (Fin.castSucc m)
            (Pi.mulSingle (Fin.castSucc i) (x (Fin.castSucc i)))) =
            Pi.mulSingle (M := fun _ : Fin k => T (Fin.castSucc m)) m (x (Fin.castSucc m)) := by
          funext i
          change Pi.mulSingle (Fin.castSucc i) (x (Fin.castSucc i)) (Fin.castSucc m) = _
          by_cases him : i = m
          · subst him; simp
          · have hne : Fin.castSucc m ≠ Fin.castSucc i :=
              fun h => him (Fin.castSucc_injective k h).symm
            rw [Pi.mulSingle_eq_of_ne hne,
              Pi.mulSingle_eq_of_ne (M := fun _ : Fin k => T (Fin.castSucc m)) him]
        rw [h2, prodOfFn_mulSingle]
    rw [hinit j]
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro m
      simp

private def prodHom {H : Type*} [Group H] {k : ℕ} (f : Fin k → Subgroup H)
    (hcomm : ∀ i j : Fin k, i ≠ j → ∀ a ∈ f i, ∀ b ∈ f j, Commute a b) :
    ((i : Fin k) → f i) →* H where
  toFun x := prodOfFn (fun i => (x i : H))
  map_one' := prodOfFn_one k
  map_mul' x y := prodOfFn_mul (fun i => (x i : H)) (fun i => (y i : H))
    (fun i j hij => hcomm i j hij _ (x i).property _ (y j).property)

private theorem prodHom_range {H : Type*} [Group H] {k : ℕ} (f : Fin k → Subgroup H)
    (hcomm : ∀ i j : Fin k, i ≠ j → ∀ a ∈ f i, ∀ b ∈ f j, Commute a b) :
    (prodHom f hcomm).range = ⨆ i : Fin k, f i := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    change prodOfFn (fun i => (x i : H)) ∈ ⨆ i : Fin k, f i
    clear hcomm
    induction k with
    | zero => exact Subgroup.one_mem _
    | succ k ih =>
      apply Subgroup.mul_mem
      · have hmem := ih (fun i => f (Fin.castSucc i)) (Fin.init x)
        have hle : (⨆ i : Fin k, f (Fin.castSucc i)) ≤ ⨆ i : Fin (k + 1), f i :=
          iSup_le (fun i => le_iSup f (Fin.castSucc i))
        exact hle hmem
      · exact le_iSup f (Fin.last k) (x (Fin.last k)).property
  · apply iSup_le
    intro i a ha
    refine ⟨Pi.mulSingle (M := fun j => f j) i ⟨a, ha⟩, ?_⟩
    change prodOfFn (fun j => ((Pi.mulSingle (M := fun j => f j) i ⟨a, ha⟩ j : f j) : H)) = a
    have hcoe : (fun j : Fin k => ((Pi.mulSingle (M := fun j => f j) i ⟨a, ha⟩ j : f j) : H)) =
        Pi.mulSingle (M := fun _ => H) i a := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.mulSingle_eq_of_ne hji]
    rw [hcoe, prodOfFn_mulSingle]

private theorem normal_commute_of_inf_eq_bot {H : Type*} [Group H] (U V : Subgroup H)
    [hU : U.Normal] [hV : V.Normal] (hinf : U ⊓ V = ⊥) {u v : H} (hu : u ∈ U) (hv : v ∈ V) :
    Commute u v := by
  have h1 : u * v * u⁻¹ * v⁻¹ ∈ U := by
    have h := hU.conj_mem u⁻¹ (U.inv_mem hu) v
    have h2 : u * (v * u⁻¹ * v⁻¹) ∈ U := U.mul_mem hu h
    simpa [mul_assoc] using h2
  have h2 : u * v * u⁻¹ * v⁻¹ ∈ V := by
    have h := hV.conj_mem v hv u
    exact V.mul_mem h (V.inv_mem hv)
  have hbot : u * v * u⁻¹ * v⁻¹ = 1 :=
    Subgroup.mem_bot.mp (hinf ▸ (⟨h1, h2⟩ : u * v * u⁻¹ * v⁻¹ ∈ U ⊓ V))
  have heq : u * v = v * u := by
    have h3 := congrArg (· * (v * u)) hbot
    simpa [mul_assoc] using h3
  exact heq

private theorem normal_sSup {H : Type*} [Group H] (S : Set (Subgroup H))
    (hS : ∀ N ∈ S, N.Normal) : (sSup S).Normal := by
  constructor
  intro x hx g
  have hle : sSup S ≤ (sSup S).comap (MulAut.conj g).toMonoidHom := by
    apply sSup_le
    intro N hN y hy
    change g * y * g⁻¹ ∈ sSup S
    exact le_sSup hN ((hS N hN).conj_mem y hy g)
  exact hle hx

private theorem normal_iSup {ι H : Type*} [Group H] (f : ι → Subgroup H)
    (hf : ∀ i, (f i).Normal) : (⨆ i, f i).Normal := by
  rw [← sSup_range]
  exact normal_sSup _ (by rintro _ ⟨i, rfl⟩; exact hf i)

theorem exists_minimal_normal_le {H : Type*} [Group H] [Finite H]
    (C : Subgroup H) [C.Normal] (hC : C ≠ ⊥) :
    ∃ N : Subgroup H, N.Normal ∧ N ≠ ⊥ ∧ N ≤ C ∧
      ∀ B : Subgroup H, B.Normal → B ≤ N → B = ⊥ ∨ B = N := by
  classical
  let S := {N : Subgroup H | N.Normal ∧ N ≠ ⊥ ∧ N ≤ C}
  let _ : Finite (Subgroup H) :=
    Finite.of_injective (fun A : Subgroup H => (A : Set H)) SetLike.coe_injective
  have wf : WellFounded ((· < ·) : Subgroup H → Subgroup H → Prop) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨N, hN, hmin⟩ := wf.has_min S ⟨C, inferInstance, hC, le_rfl⟩
  refine ⟨N, hN.1, hN.2.1, hN.2.2, fun B hB hBN => ?_⟩
  by_cases hb : B = ⊥
  · exact Or.inl hb
  · right
    by_contra hne
    exact hmin B ⟨hB, hb, hBN.trans hN.2.2⟩ (lt_of_le_of_ne hBN hne)

theorem socle_direct_product {H : Type*} [Group H] [Finite H] (F : Set (Subgroup H))
    (hF : ∀ U ∈ F, U.Normal ∧ U ≠ ⊥ ∧ ∀ B : Subgroup H, B.Normal → B ≤ U → B = ⊥ ∨ B = U) :
    ∃ (k : ℕ) (f : Fin k → Subgroup H)
      (hf : ∀ i, f i ∈ F)
      (hcomm : ∀ i j : Fin k, i ≠ j → ∀ a ∈ f i, ∀ b ∈ f j, Commute a b),
      Function.Injective (prodHom f hcomm) ∧ (prodHom f hcomm).range = sSup F := by
  classical
  let good (k : ℕ) : Prop :=
    ∃ (f : Fin k → Subgroup H) (_ : ∀ i, f i ∈ F)
      (hcomm : ∀ i j : Fin k, i ≠ j → ∀ a ∈ f i, ∀ b ∈ f j, Commute a b),
      Function.Injective (prodHom f hcomm)
  have h0 : good 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun x y _ => funext (fun i => Fin.elim0 i)⟩
  have hbound : ∀ k, good k → k ≤ Nat.card H := by
    intro k ⟨f, hf, hcomm, hinj⟩
    have h2 : 2 ^ k ≤ Nat.card H := calc
      2 ^ k = ∏ _i : Fin k, 2 := by simp
      _ ≤ ∏ i : Fin k, Nat.card (f i) := by
        apply Finset.prod_le_prod'
        intro i _
        have hnt : 1 < Nat.card (f i) := (Subgroup.one_lt_card_iff_ne_bot (f i)).mpr (hF (f i) (hf i)).2.1
        omega
      _ = Nat.card ((i : Fin k) → f i) := (Nat.card_pi).symm
      _ ≤ Nat.card H := Nat.card_le_card_of_injective _ hinj
    exact Nat.lt_two_pow_self.le.trans h2
  let S : Finset ℕ := (Finset.range (Nat.card H + 1)).filter good
  have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _), h0⟩
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image id ⟨0, h0S⟩
  obtain ⟨f, hf, hcomm, hinj⟩ := (Finset.mem_filter.mp hkS).2
  refine ⟨k, f, hf, hcomm, hinj, ?_⟩
  rw [prodHom_range]
  let W : Subgroup H := ⨆ i : Fin k, f i
  have hWnorm : W.Normal := normal_iSup f (fun i => (hF (f i) (hf i)).1)
  apply le_antisymm
  · exact iSup_le (fun i => le_sSup (hf i))
  · apply sSup_le
    intro U hU
    obtain ⟨hUnorm, hUne, hUmin⟩ := hF U hU
    have hinf_norm : (U ⊓ W).Normal := Subgroup.normal_inf_normal U W
    rcases hUmin (U ⊓ W) hinf_norm inf_le_left with hbot | htop
    · exfalso
      have hUW : ∀ u ∈ U, ∀ w ∈ W, Commute u w :=
        fun u hu w hw => normal_commute_of_inf_eq_bot U W hbot hu hw
      let f' : Fin (k + 1) → Subgroup H := Fin.snoc f U
      have hf' : ∀ i, f' i ∈ F := fun i =>
        Fin.lastCases (by simp [f', hU]) (fun j => by simp [f', hf j]) i
      have hcomm' : ∀ i j : Fin (k + 1), i ≠ j → ∀ a ∈ f' i, ∀ b ∈ f' j, Commute a b := by
        intro i j hij a ha b hb
        refine Fin.lastCases (motive := fun i => i ≠ j → ∀ a ∈ f' i, Commute a b) ?_ ?_ i hij a ha
        · intro hne a ha
          refine Fin.lastCases (motive := fun j => Fin.last k ≠ j → ∀ b ∈ f' j, Commute a b) ?_ ?_ j hne b hb
          · intro h; exact False.elim (h rfl)
          · intro j _ b hb
            simp only [f', Fin.snoc_last] at ha
            simp only [f', Fin.snoc_castSucc] at hb
            exact hUW a ha b (le_iSup f j hb)
        · intro i hne a ha
          refine Fin.lastCases (motive := fun j => Fin.castSucc i ≠ j → ∀ b ∈ f' j, Commute a b) ?_ ?_ j hne b hb
          · intro _ b hb
            simp only [f', Fin.snoc_castSucc] at ha
            simp only [f', Fin.snoc_last] at hb
            exact (hUW b hb a (le_iSup f i ha)).symm
          · intro j hne' b hb
            simp only [f', Fin.snoc_castSucc] at ha hb
            exact hcomm i j (fun h => hne' (congrArg Fin.castSucc h)) a ha b hb
      have hinj' : Function.Injective (prodHom f' hcomm') := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro x hx
        rw [Subgroup.mem_bot]
        have hprod1 : prodHom f' hcomm' x = 1 := hx
        let y : (i : Fin k) → f i := fun i => ⟨(x (Fin.castSucc i) : H), by
          have h := (x (Fin.castSucc i)).property
          simpa [f'] using h⟩
        let u : H := (x (Fin.last k) : H)
        have huU : u ∈ U := by
          have h := (x (Fin.last k)).property
          simpa [f'] using h
        have hmul1 : prodHom f hcomm y * u = 1 := hprod1
        have hw : prodHom f hcomm y ∈ W := by
          dsimp only [W]
          rw [← prodHom_range f hcomm]
          exact ⟨y, rfl⟩
        have huW : u ∈ W := by
          have hu_eq : u = (prodHom f hcomm y)⁻¹ := eq_inv_of_mul_eq_one_right hmul1
          rw [hu_eq]
          exact W.inv_mem hw
        have hu1 : u = 1 := Subgroup.mem_bot.mp (hbot ▸ (⟨huU, huW⟩ : u ∈ U ⊓ W))
        have hy1 : prodHom f hcomm y = 1 := by
          rw [hu1, mul_one] at hmul1
          exact hmul1
        have hy_eq : y = 1 := hinj (hy1.trans (prodHom f hcomm).map_one.symm)
        funext i
        refine Fin.lastCases ?_ ?_ i
        · exact Subtype.ext hu1
        · intro j
          exact Subtype.ext (congrArg (fun z : (i : Fin k) → f i => (z j : H)) hy_eq)
      have hgood' : good (k + 1) := ⟨f', hf', hcomm', hinj'⟩
      have hk1S : k + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound (k + 1) hgood')), hgood'⟩
      have hle := hkmax (k + 1) hk1S
      simp only [id_eq] at hle
      omega
    · exact htop ▸ inf_le_right

theorem radicalFree_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : RadicalFree G) : RadicalFree H := by
  intro A hA hcomm
  let B : Subgroup G := A.comap e.toMonoidHom
  have hBnorm : B.Normal := hA.comap e.toMonoidHom
  have hBcomm : IsMulCommutative B := by
    refine ⟨⟨fun x y => Subtype.ext (e.injective ?_)⟩⟩
    change e (x.1 * y.1) = e (y.1 * x.1)
    rw [map_mul, map_mul]
    exact congrArg Subtype.val (hcomm.is_comm.comm ⟨e x.1, x.2⟩ ⟨e y.1, y.2⟩)
  have hBbot : B = ⊥ := hG B hBnorm hBcomm
  rw [eq_bot_iff]
  intro y hy
  have hmem : e.symm y ∈ B := by change e (e.symm y) ∈ A; simpa using hy
  rw [hBbot, Subgroup.mem_bot] at hmem
  have hy1 : y = 1 := by
    calc y = e (e.symm y) := (e.apply_symm_apply y).symm
      _ = e 1 := congrArg e hmem
      _ = 1 := e.map_one
  exact Subgroup.mem_bot.mpr hy1

private def conjNormalEquiv {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) :
    N ≃* N where
  toFun x := ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
  invFun x := ⟨g⁻¹ * x.1 * g, by simpa using hN.conj_mem x.1 x.2 g⁻¹⟩
  left_inv x := Subtype.ext (by group)
  right_inv x := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp [Subgroup.coe_mul])

private theorem minimal_normal_decomp_simple {G : Type*} [Group G] [Finite G]
    (hRF : RadicalFree G) (N : Subgroup G) [hNnorm : N.Normal] (hNne : N ≠ ⊥)
    (hNmin : ∀ B : Subgroup G, B.Normal → B ≤ N → B = ⊥ ∨ B = N) :
    ∃ (t : ℕ) (S : Fin t → Subgroup N),
      (∀ i, IsSimpleGroup (S i) ∧ ¬ IsMulCommutative (S i)) ∧
      Nonempty (((i : Fin t) → S i) ≃* N) := by
  classical
  have hNnt : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
  have htop_ne : (⊤ : Subgroup N) ≠ ⊥ := by
    intro h
    obtain ⟨x, y, hxy⟩ := hNnt
    have hx : x = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x)
    have hy : y = 1 := Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top y)
    exact hxy (hx.trans hy.symm)
  obtain ⟨S0, hS0norm, hS0ne, _, hS0min⟩ :=
    exists_minimal_normal_le (⊤ : Subgroup N) htop_ne
  let C : Set (Subgroup N) := {U | ∃ g : G, U = S0.map (conjNormalEquiv N g).toMonoidHom}
  have hC : ∀ U ∈ C, U.Normal ∧ U ≠ ⊥ ∧ ∀ B : Subgroup N, B.Normal → B ≤ U → B = ⊥ ∨ B = U := by
    rintro _ ⟨g, rfl⟩
    let φ := conjNormalEquiv N g
    refine ⟨hS0norm.map φ.toMonoidHom φ.surjective, ?_, ?_⟩
    · intro hbot
      apply hS0ne
      rw [eq_bot_iff]
      intro x hx
      have hmx : φ x ∈ S0.map φ.toMonoidHom := ⟨x, hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hmx
      exact Subgroup.mem_bot.mpr (φ.injective (hmx.trans φ.map_one.symm))
    · intro B hB hBU
      let B' := B.comap φ.toMonoidHom
      have hB'le : B' ≤ S0 := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := hBU hx
        have := φ.injective hyx
        rwa [← this]
      rcases hS0min B' (hB.comap φ.toMonoidHom) hB'le with h1 | h2
      · left
        rw [eq_bot_iff]
        intro y hy
        have : φ.symm y ∈ B' := by change φ (φ.symm y) ∈ B; simpa using hy
        rw [h1, Subgroup.mem_bot] at this
        have hy1 : y = 1 := by
          calc y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
            _ = φ 1 := congrArg φ this
            _ = 1 := φ.map_one
        exact Subgroup.mem_bot.mpr hy1
      · right
        apply le_antisymm hBU
        rintro _ ⟨x, hx, rfl⟩
        have : x ∈ B' := h2.symm ▸ hx
        exact this
  obtain ⟨t, f, hf, hcomm, hinj, hrange⟩ := socle_direct_product C hC
  have hsSupTop : sSup C = ⊤ := by
    let W := (sSup C).map N.subtype
    have hWle : W ≤ N := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hWne : W ≠ ⊥ := by
      intro hbot
      apply hS0ne
      rw [eq_bot_iff]
      intro x hx
      have hS0mem : S0 ∈ C := ⟨1, by ext y; simp [conjNormalEquiv]⟩
      have hxW : (x : G) ∈ W := ⟨x, le_sSup hS0mem hx, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hxW
      exact Subgroup.mem_bot.mpr (Subtype.ext hxW)
    have hWnorm : W.Normal := by
      constructor
      rintro _ ⟨x, hx, rfl⟩ g
      refine ⟨conjNormalEquiv N g x, ?_, rfl⟩
      have hle : sSup C ≤ (sSup C).comap (conjNormalEquiv N g).toMonoidHom := by
        apply sSup_le
        rintro _ ⟨h, rfl⟩ y hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hmem : S0.map (conjNormalEquiv N (g * h)).toMonoidHom ∈ C := ⟨g * h, rfl⟩
        apply le_sSup hmem
        refine ⟨z, hz, ?_⟩
        apply Subtype.ext
        change g * h * z.1 * (g * h)⁻¹ = g * (h * z.1 * h⁻¹) * g⁻¹
        group
      exact hle hx
    have hWN : W = N := (hNmin W hWnorm hWle).resolve_left hWne
    rw [eq_top_iff]
    intro x _
    have hxW : (x : G) ∈ W := hWN.symm ▸ x.2
    obtain ⟨y, hy, hyx⟩ := hxW
    exact Subtype.ext hyx ▸ hy
  have hsurj : Function.Surjective (prodHom f hcomm) := by
    rw [← MonoidHom.range_eq_top, hrange, hsSupTop]
  let e : ((i : Fin t) → f i) ≃* N := MulEquiv.ofBijective (prodHom f hcomm) ⟨hinj, hsurj⟩
  have hsimple : ∀ i, IsSimpleGroup (f i) := by
    intro i
    obtain ⟨_, hne, hmin⟩ := hC (f i) (hf i)
    have _ : Nontrivial (f i) := (Subgroup.nontrivial_iff_ne_bot (f i)).mpr hne
    refine ⟨fun B hB => ?_⟩
    let B' : Subgroup N := B.map (f i).subtype
    have hB'le : B' ≤ f i := by rintro _ ⟨a, _, rfl⟩; exact a.2
    have hB'norm : B'.Normal := by
      constructor
      rintro _ ⟨a, ha, rfl⟩ n
      obtain ⟨x, rfl⟩ := e.surjective n
      have hconj : e x * (a : N) * (e x)⁻¹ = (x i : N) * (a : N) * (x i : N)⁻¹ := by
        have hprod_eq : e x = prodOfFn (fun j => if j = i then (1 : N) else (x j : N)) * (x i : N) := by
          have hdecomp : x = (fun j => if j = i then 1 else x j) *
              Pi.mulSingle (M := fun j => f j) i (x i) := by
            funext j
            by_cases hji : j = i
            · subst hji; simp
            · simp [hji]
          calc
            e x = e ((fun j => if j = i then 1 else x j) *
                Pi.mulSingle (M := fun j => f j) i (x i)) := congrArg e hdecomp
            _ = e (fun j => if j = i then 1 else x j) *
                e (Pi.mulSingle (M := fun j => f j) i (x i)) := map_mul e _ _
            _ = _ := by
              congr 1
              · change prodOfFn (fun j => ((if j = i then (1 : f j) else x j : f j) : N)) = _
                congr 1; funext j; split <;> rfl
              · change prodOfFn (fun j => ((Pi.mulSingle (M := fun j => f j) i (x i) j : f j) : N)) = (x i : N)
                have hcoe : (fun j : Fin t => ((Pi.mulSingle (M := fun j => f j) i (x i) j : f j) : N)) =
                    Pi.mulSingle (M := fun _ => N) i (x i : N) := by
                  funext j
                  by_cases hji : j = i
                  · subst hji; simp
                  · simp [Pi.mulSingle_eq_of_ne hji]
                rw [hcoe, prodOfFn_mulSingle]
        have hc2 : Commute (prodOfFn (fun j => if j = i then (1 : N) else (x j : N)))
            ((x i : N) * (a : N) * (x i : N)⁻¹) := by
          apply commute_prodOfFn_left
          intro j
          by_cases hji : j = i
          · simp [hji]
          · simp only [hji, ↓reduceIte]
            exact hcomm j i hji _ (x j).2 _ ((f i).mul_mem ((f i).mul_mem (x i).2 a.2) ((f i).inv_mem (x i).2))
        rw [hprod_eq, mul_inv_rev]
        calc
          prodOfFn (fun j => if j = i then (1 : N) else (x j : N)) * (x i : N) * (a : N) *
              ((x i : N)⁻¹ * (prodOfFn (fun j => if j = i then (1 : N) else (x j : N)))⁻¹)
              = prodOfFn (fun j => if j = i then (1 : N) else (x j : N)) *
                ((x i : N) * (a : N) * (x i : N)⁻¹) *
                (prodOfFn (fun j => if j = i then (1 : N) else (x j : N)))⁻¹ := by group
          _ = ((x i : N) * (a : N) * (x i : N)⁻¹) *
                prodOfFn (fun j => if j = i then (1 : N) else (x j : N)) *
                (prodOfFn (fun j => if j = i then (1 : N) else (x j : N)))⁻¹ := by rw [hc2.eq]
          _ = (x i : N) * (a : N) * (x i : N)⁻¹ := by group
      change e x * (a : N) * (e x)⁻¹ ∈ B'
      rw [hconj]
      exact ⟨x i * a * (x i)⁻¹, hB.conj_mem a ha (x i), rfl⟩
    rcases hmin B' hB'norm hB'le with hbot | htop
    · left
      rw [eq_bot_iff]
      intro a ha
      have ha' : (a : N) ∈ B' := ⟨a, ha, rfl⟩
      rw [hbot, Subgroup.mem_bot] at ha'
      exact Subgroup.mem_bot.mpr (Subtype.ext ha')
    · right
      rw [eq_top_iff]
      intro a _
      have ha' : (a : N) ∈ B' := htop.symm ▸ a.2
      obtain ⟨b, hb, hba⟩ := ha'
      exact Subtype.ext hba ▸ hb
  have hnc : ∀ i, ¬ IsMulCommutative (f i) := by
    intro i hcomm_i
    obtain ⟨g, hg⟩ := hf i
    let φ1 : S0 →* N := (conjNormalEquiv N g).toMonoidHom.comp S0.subtype
    have eq1 : S0 ≃* f i :=
      (MonoidHom.ofInjective (f := φ1) ((conjNormalEquiv N g).injective.comp Subtype.val_injective)).trans
        (MulEquiv.subgroupCongr (by
          rw [hg]
          ext y
          simp [φ1, Subgroup.map]))
    have hS0comm : IsMulCommutative S0 := by
      refine ⟨⟨fun a b => eq1.injective ?_⟩⟩
      rw [map_mul, map_mul]
      exact hcomm_i.is_comm.comm _ _
    have hall : ∀ j, IsMulCommutative (f j) := by
      intro j
      obtain ⟨gj, hgj⟩ := hf j
      let φj : S0 →* N := (conjNormalEquiv N gj).toMonoidHom.comp S0.subtype
      have eqj : S0 ≃* f j :=
        (MonoidHom.ofInjective (f := φj) ((conjNormalEquiv N gj).injective.comp Subtype.val_injective)).trans
          (MulEquiv.subgroupCongr (by
            rw [hgj]
            ext y
            simp [φj, Subgroup.map]))
      refine ⟨⟨fun a b => eqj.symm.injective ?_⟩⟩
      rw [map_mul, map_mul]
      exact hS0comm.is_comm.comm _ _
    have hNcomm : IsMulCommutative N := by
      refine ⟨⟨fun a b => e.symm.injective ?_⟩⟩
      rw [map_mul, map_mul]
      funext j
      exact (hall j).is_comm.comm _ _
    exact hNne (hRF N hNnorm hNcomm)
  exact ⟨t, f, fun i => ⟨hsimple i, hnc i⟩, ⟨e⟩⟩

theorem radicalFree_embeds_aut_simple_prod (G : Type) [Group G] [Finite G]
    (hRF : RadicalFree G) :
    ∃ (k : ℕ) (S : Fin k → FiniteGrp.{0}),
      (∀ i, IsSimpleGroup (S i) ∧ ¬ IsMulCommutative (S i)) ∧
      (∏ i : Fin k, Nat.card (S i)) ≤ Nat.card G ∧
      ∃ ι : G →* MulAut ((i : Fin k) → S i), Function.Injective ι := by
  classical
  let F : Set (Subgroup G) :=
    {N | N.Normal ∧ N ≠ ⊥ ∧ ∀ B : Subgroup G, B.Normal → B ≤ N → B = ⊥ ∨ B = N}
  obtain ⟨m, N, hNF, hcommN, hinjN, hrangeN⟩ := socle_direct_product F (fun _ h => h)
  let M : Subgroup G := sSup F
  have hMnorm : M.Normal := normal_sSup F (fun U hU => hU.1)
  have hMcent : Subgroup.centralizer (M : Set G) = ⊥ := by
    by_contra hne
    have hCnorm : (Subgroup.centralizer (M : Set G)).Normal := by
      constructor
      intro c hc g
      rw [Subgroup.mem_centralizer_iff] at hc ⊢
      intro x hx
      have hgx : g⁻¹ * x * g ∈ M := by simpa using hMnorm.conj_mem x hx g⁻¹
      have hcomm := hc (g⁻¹ * x * g) hgx
      calc
        x * (g * c * g⁻¹) = g * ((g⁻¹ * x * g) * c) * g⁻¹ := by group
        _ = g * (c * (g⁻¹ * x * g)) * g⁻¹ := by rw [hcomm]
        _ = g * c * g⁻¹ * x := by group
    obtain ⟨A, hAnorm, hAne, hAleC, hAmin⟩ :=
      exists_minimal_normal_le (Subgroup.centralizer (M : Set G)) hne
    have hAF : A ∈ F := ⟨hAnorm, hAne, hAmin⟩
    have hAleM : A ≤ M := le_sSup hAF
    have hAcomm : IsMulCommutative A := by
      refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
      exact (Subgroup.mem_centralizer_iff.mp (hAleC b.2) a.1 (hAleM a.2))
    exact hAne (hRF A hAnorm hAcomm)
  have hsurjN : Function.Surjective (prodHom N hcommN).rangeRestrict :=
    MonoidHom.rangeRestrict_surjective _
  let eMN : ((a : Fin m) → N a) ≃* M :=
    (MulEquiv.ofBijective (prodHom N hcommN).rangeRestrict
      ⟨fun x y h => hinjN (congrArg Subtype.val h), hsurjN⟩).trans
      (MulEquiv.subgroupCongr hrangeN)
  have hdecomp (a : Fin m) :=
    minimal_normal_decomp_simple hRF (N a) (hNnorm := (hNF a).1) (hNF a).2.1 (hNF a).2.2
  choose t S hS heS using hdecomp
  let idx := (a : Fin m) × Fin (t a)
  let eqIdx : idx ≃ Fin (Fintype.card idx) := Fintype.equivFin idx
  let k := Fintype.card idx
  let T (i : Fin k) : FiniteGrp.{0} := FiniteGrp.of (S (eqIdx.symm i).1 (eqIdx.symm i).2)
  have hT (i : Fin k) : IsSimpleGroup (T i) ∧ ¬ IsMulCommutative (T i) :=
    hS (eqIdx.symm i).1 (eqIdx.symm i).2
  let e1' : ((z : idx) → S z.1 z.2) ≃* ((i : Fin k) → T i) :=
    { toEquiv := Equiv.piCongrLeft' (fun z : idx => S z.1 z.2) eqIdx
      map_mul' := fun _ _ => rfl }
  let e1 : ((i : Fin k) → T i) ≃* ((z : idx) → S z.1 z.2) := e1'.symm
  let e2 : ((z : idx) → S z.1 z.2) ≃* ((a : Fin m) → (b : Fin (t a)) → S a b) :=
    { toFun := fun x a b => x ⟨a, b⟩
      invFun := fun y z => y z.1 z.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let e3 : ((a : Fin m) → (b : Fin (t a)) → S a b) ≃* ((a : Fin m) → N a) :=
    MulEquiv.piCongrRight (fun a => (heS a).some)
  let eTotal : ((i : Fin k) → T i) ≃* M := e1.trans (e2.trans (e3.trans eMN))
  have hprodCard : (∏ i : Fin k, Nat.card (T i)) ≤ Nat.card G := by
    calc
      (∏ i : Fin k, Nat.card (T i)) = Nat.card ((i : Fin k) → T i) := Nat.card_pi.symm
      _ = Nat.card M := Nat.card_congr eTotal.toEquiv
      _ ≤ Nat.card G := M.card_le_card_group
  let conjM : G →* MulAut M :=
    { toFun := fun g => conjNormalEquiv M g
      map_one' := MulEquiv.ext (fun x => Subtype.ext (by simp [conjNormalEquiv]))
      map_mul' := fun g h => MulEquiv.ext (fun x => Subtype.ext (by simp [conjNormalEquiv]; group)) }
  have hconjInj : Function.Injective conjM := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro g hg
    have hgC : g ∈ Subgroup.centralizer (M : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      have h1 : g * x * g⁻¹ = x := by
        simpa [conjM, conjNormalEquiv] using congrArg Subtype.val (DFunLike.congr_fun hg ⟨x, hx⟩)
      have h2 := congrArg (· * g) h1
      simpa [mul_assoc] using h2.symm
    rwa [hMcent] at hgC
  let transport : MulAut M ≃* MulAut ((i : Fin k) → T i) :=
    { toFun := fun α => (eTotal.trans α).trans eTotal.symm
      invFun := fun β => (eTotal.symm.trans β).trans eTotal
      left_inv := fun α => MulEquiv.ext (fun x => by simp)
      right_inv := fun β => MulEquiv.ext (fun x => by simp)
      map_mul' := fun α β => MulEquiv.ext (fun x => by simp) }
  exact ⟨k, T, hT, hprodCard, transport.toMonoidHom.comp conjM,
    transport.injective.comp hconjInj⟩

/- ### Section C: Automorphism group of a product of nonabelian simple groups -/

section SimpleProdAut

variable {k : ℕ} (T : Fin k → Type) [∀ i, Group (T i)]

private abbrev ProdGrp := (i : Fin k) → T i

private def factorSubgroup (i : Fin k) : Subgroup (ProdGrp T) :=
  (MonoidHom.mulSingle T i).range

private theorem factorSubgroup_normal (i : Fin k) : (factorSubgroup T i).Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ g
  refine ⟨g i * a * (g i)⁻¹, ?_⟩
  funext j
  change Pi.mulSingle i (g i * a * (g i)⁻¹) j = (g * Pi.mulSingle i a * g⁻¹) j
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.mulSingle_eq_of_ne hji]

private theorem factorSubgroup_inf_eq_bot {i j : Fin k} (hij : i ≠ j) :
    factorSubgroup T i ⊓ factorSubgroup T j = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rw [Subgroup.mem_bot]
  funext l
  by_cases hli : l = i
  · subst hli
    have := congrFun hb.symm l
    simpa [Pi.mulSingle_eq_of_ne hij] using this
  · have := congrFun ha.symm l
    simpa [Pi.mulSingle_eq_of_ne hli] using this

variable [∀ i, IsSimpleGroup (T i)]

private theorem factorSubgroup_simple (i : Fin k) : IsSimpleGroup (factorSubgroup T i) :=
  (MonoidHom.ofInjective (Pi.mulSingle_injective i)).symm.isSimpleGroup

private theorem center_eq_bot_of_simple_noncomm {S : Type*} [Group S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : Subgroup.center S = ⊥ := by
  rcases (inferInstance : (Subgroup.center S).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exfalso
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := h.symm ▸ Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.mp ha b).symm

private theorem aut_maps_factor_unique (hnc : ∀ i, ¬ IsMulCommutative (T i))
    (α : MulAut (ProdGrp T)) (i : Fin k) :
    ∃! j : Fin k, (factorSubgroup T i).map α.toMonoidHom = factorSubgroup T j := by
  let A := (factorSubgroup T i).map α.toMonoidHom
  have hAnorm : A.Normal := (factorSubgroup_normal T i).map α.toMonoidHom α.surjective
  let φ : factorSubgroup T i →* ProdGrp T := α.toMonoidHom.comp (factorSubgroup T i).subtype
  have _ : IsSimpleGroup (factorSubgroup T i) := factorSubgroup_simple T i
  have hAsimple : IsSimpleGroup A :=
    ((MonoidHom.ofInjective (f := φ) (α.injective.comp Subtype.val_injective)).trans
      (MulEquiv.subgroupCongr (by ext y; simp [A, φ, Subgroup.map]))).symm.isSimpleGroup
  have hex : ∃ j : Fin k, A = factorSubgroup T j := by
    by_contra! hne
    have hinf_bot : ∀ j : Fin k, A ⊓ factorSubgroup T j = ⊥ := by
      intro j
      have _ := factorSubgroup_normal T j
      have h1 : ((A ⊓ factorSubgroup T j).subgroupOf A).Normal := inferInstance
      have h2 : ((A ⊓ factorSubgroup T j).subgroupOf (factorSubgroup T j)).Normal := inferInstance
      rcases (Subgroup.isSimpleGroup_iff.mp hAsimple).2 (A ⊓ factorSubgroup T j) inf_le_left h1 with hb | ht
      · exact hb
      · exfalso
        rcases (Subgroup.isSimpleGroup_iff.mp (factorSubgroup_simple T j)).2
            (A ⊓ factorSubgroup T j) inf_le_right h2 with hb2 | ht2
        · have hA_ne : A ≠ ⊥ := (Subgroup.isSimpleGroup_iff.mp hAsimple).1
          exact hA_ne (ht.symm.trans hb2)
        · exact hne j (ht.symm.trans ht2)
    have hAbot : A = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Subgroup.mem_bot]
      funext j
      have hj : y j ∈ Subgroup.center (T j) := by
        rw [Subgroup.mem_center_iff]
        intro t
        have _ := factorSubgroup_normal T j
        have hc := normal_commute_of_inf_eq_bot A (factorSubgroup T j) (hinf_bot j) hy ⟨t, rfl⟩
        have hce := congrFun hc.eq j
        simpa [Pi.mul_apply] using hce.symm
      rw [center_eq_bot_of_simple_noncomm (hnc j), Subgroup.mem_bot] at hj
      exact hj
    exact (Subgroup.isSimpleGroup_iff.mp hAsimple).1 hAbot
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, hj, fun j' hj' => ?_⟩
  by_contra hdiff
  have heq : factorSubgroup T j' = factorSubgroup T j := hj'.symm.trans hj
  have hbot : factorSubgroup T j' = ⊥ := by
    calc
      factorSubgroup T j' = factorSubgroup T j' ⊓ factorSubgroup T j := by rw [heq, inf_idem]
      _ = ⊥ := factorSubgroup_inf_eq_bot T hdiff
  exact (Subgroup.isSimpleGroup_iff.mp (factorSubgroup_simple T j')).1 hbot

noncomputable def autPermHom (hnc : ∀ i, ¬ IsMulCommutative (T i)) :
    MulAut (ProdGrp T) →* Equiv.Perm (Fin k) := by
  classical
  let φ (α : MulAut (ProdGrp T)) (i : Fin k) : Fin k :=
    (aut_maps_factor_unique T hnc α i).choose
  have hφ (α : MulAut (ProdGrp T)) (i : Fin k) :
      (factorSubgroup T i).map α.toMonoidHom = factorSubgroup T (φ α i) :=
    (aut_maps_factor_unique T hnc α i).choose_spec.1
  have hφ_uniq (α : MulAut (ProdGrp T)) (i j : Fin k)
      (h : (factorSubgroup T i).map α.toMonoidHom = factorSubgroup T j) : j = φ α i :=
    (aut_maps_factor_unique T hnc α i).choose_spec.2 j h
  have hφ_one (i : Fin k) : φ 1 i = i :=
    (hφ_uniq 1 i i (by ext y; simp)).symm
  have hφ_mul (α β : MulAut (ProdGrp T)) (i : Fin k) : φ (α * β) i = φ α (φ β i) := by
    apply (hφ_uniq (α * β) i (φ α (φ β i)) ?_).symm
    change (factorSubgroup T i).map (α.toMonoidHom.comp β.toMonoidHom) = _
    rw [← Subgroup.map_map, hφ β i, hφ α (φ β i)]
  refine
    { toFun := fun α =>
        { toFun := φ α
          invFun := φ α⁻¹
          left_inv := fun i => by rw [← hφ_mul, inv_mul_cancel, hφ_one]
          right_inv := fun i => by rw [← hφ_mul, mul_inv_cancel, hφ_one] }
      map_one' := Equiv.ext hφ_one
      map_mul' := fun α β => Equiv.ext (hφ_mul α β) }

theorem autPermHom_spec (hnc : ∀ i, ¬ IsMulCommutative (T i))
    (α : MulAut (ProdGrp T)) (i : Fin k) :
    (factorSubgroup T i).map α.toMonoidHom = factorSubgroup T (autPermHom T hnc α i) :=
  (aut_maps_factor_unique T hnc α i).choose_spec.1

variable [∀ i, Finite (T i)]

theorem card_autPermHom_ker_le (hnc : ∀ i, ¬ IsMulCommutative (T i)) :
    Nat.card (autPermHom T hnc).ker ≤ ∏ i : Fin k, Nat.card (MulAut (T i)) := by
  classical
  let _ (i : Fin k) : Finite (MulAut (T i)) :=
    Finite.of_injective (fun u : MulAut (T i) => (u : T i → T i)) DFunLike.coe_injective
  have hfix (α : (autPermHom T hnc).ker) (i : Fin k) :
      (factorSubgroup T i).map α.val.toMonoidHom = factorSubgroup T i := by
    have hker : autPermHom T hnc α.val = 1 := α.property
    simpa [hker] using autPermHom_spec T hnc α.val i
  have hmem (α : (autPermHom T hnc).ker) (i : Fin k) (a : T i) :
      α.val (Pi.mulSingle i a) = Pi.mulSingle i ((α.val (Pi.mulSingle i a)) i) := by
    have h1 : α.val (Pi.mulSingle i a) ∈ factorSubgroup T i := by
      rw [← hfix α i]
      exact ⟨Pi.mulSingle i a, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := h1
    have hbi : (α.val (Pi.mulSingle i a)) i = b := by
      rw [← hb]
      simp [MonoidHom.mulSingle_apply]
    rw [hbi, ← hb]
    rfl
  let restrict (α : (autPermHom T hnc).ker) (i : Fin k) : MulAut (T i) :=
    { toFun := fun a => (α.val (Pi.mulSingle i a)) i
      invFun := fun a => (α.val.symm (Pi.mulSingle i a)) i
      left_inv := fun a => by
        have h := congrArg (fun x => (α.val.symm x) i) (hmem α i a)
        simpa using h.symm
      right_inv := fun a => by
        have hinv : α.val⁻¹ ∈ (autPermHom T hnc).ker := (autPermHom T hnc).ker.inv_mem α.property
        have h := congrArg (fun x => (α.val x) i) (hmem ⟨α.val⁻¹, hinv⟩ i a)
        simpa using h.symm
      map_mul' := fun a b => by
        rw [Pi.mulSingle_mul, map_mul, Pi.mul_apply] }
  have hinj : Function.Injective restrict := by
    intro α β heq
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    have hsingle (i : Fin k) : α.val (Pi.mulSingle i (x i)) = β.val (Pi.mulSingle i (x i)) := by
      rw [hmem α i (x i), hmem β i (x i)]
      have hri : restrict α i (x i) = restrict β i (x i) :=
        congrArg (fun f : (i : Fin k) → MulAut (T i) => f i (x i)) heq
      exact congrArg (Pi.mulSingle i) hri
    calc
      α.val x = α.val (prodOfFn (fun i => Pi.mulSingle i (x i))) := by rw [prodOfFn_pi_mulSingle]
      _ = prodOfFn (fun i => α.val (Pi.mulSingle i (x i))) := prodOfFn_map α.val.toMonoidHom _
      _ = prodOfFn (fun i => β.val (Pi.mulSingle i (x i))) := by simp only [hsingle]
      _ = β.val (prodOfFn (fun i => Pi.mulSingle i (x i))) := (prodOfFn_map β.val.toMonoidHom _).symm
      _ = β.val x := by rw [prodOfFn_pi_mulSingle]
  exact (Nat.card_le_card_of_injective restrict hinj).trans_eq Nat.card_pi

theorem card_aut_simple_prod_dvd (hnc : ∀ i, ¬ IsMulCommutative (T i)) :
    Nat.card (MulAut (ProdGrp T)) ∣ Nat.card (autPermHom T hnc).ker * k.factorial := by
  classical
  let φ := autPermHom T hnc
  let _ : Finite (MulAut (ProdGrp T)) :=
    Finite.of_injective (fun u : MulAut (ProdGrp T) => (u : ProdGrp T → ProdGrp T)) DFunLike.coe_injective
  have hmul : Nat.card (MulAut (ProdGrp T)) = Nat.card φ.ker * Nat.card φ.range := by
    have h1 := φ.ker.card_mul_index
    have h2 : φ.ker.index = Nat.card φ.range :=
      φ.ker.index_eq_card.trans (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv)
    rw [h2] at h1
    exact h1.symm
  have hdvd : Nat.card φ.range ∣ k.factorial := by
    have h := φ.range.card_subgroup_dvd_card
    rwa [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin k)), Fintype.card_perm, Fintype.card_fin] at h
  rw [hmul]
  exact Nat.mul_dvd_mul_left _ hdvd

end SimpleProdAut

/- ### Section D: Sylow-homomorphism counting and radical-free marked bound -/

theorem card_hom_pGroup_le {P A : Type*} [Group P] [Finite P] [Group A] [Finite A]
    {p e : ℕ} [Fact p.Prime] (hP : Nat.card P = p ^ e) (Q : Sylow p A)
    (d : ℕ) (v : Fin d → P) (hv : Subgroup.closure (Set.range v) = ⊤) :
    Nat.card (P →* A) ≤ Nat.card A * Nat.card (Q : Subgroup A) ^ d := by
  classical
  let _ : Finite (P →* A) :=
    Finite.of_injective (fun f : P →* A => (f : P → A)) DFunLike.coe_injective
  let _ : Finite (P →* (Q : Subgroup A)) :=
    Finite.of_injective (fun f : P →* (Q : Subgroup A) => (f : P → (Q : Subgroup A))) DFunLike.coe_injective
  let _ : Finite (Sylow p A) :=
    Finite.of_injective (fun S : Sylow p A => (S : Set A)) SetLike.coe_injective
  have hPgrp : IsPGroup p P := IsPGroup.of_card hP
  let realize (z : A × (P →* (Q : Subgroup A))) : P →* A :=
    (MulAut.conj z.1).toMonoidHom.comp ((Q : Subgroup A).subtype.comp z.2)
  have hsurj : Function.Surjective realize := by
    intro f
    have hfr : IsPGroup p f.range :=
      hPgrp.of_surjective f.rangeRestrict f.rangeRestrict_surjective
    obtain ⟨Q', hle⟩ := hfr.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq A Q Q'
    have hle' : ∀ x : P, (MulAut.conj a⁻¹) (f x) ∈ (Q : Subgroup A) := by
      intro x
      have hfx : f x ∈ ((a • Q : Sylow p A) : Subgroup A) := ha ▸ hle ⟨x, rfl⟩
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hfx
      simpa [MulAut.smul_def, map_inv] using hfx
    let g : P →* (Q : Subgroup A) :=
      { toFun := fun x => ⟨MulAut.conj a⁻¹ (f x), hle' x⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun x y => Subtype.ext (by simp; group) }
    refine ⟨(a, g), ?_⟩
    ext x
    change MulAut.conj a (MulAut.conj a⁻¹ (f x)) = f x
    simp [MulAut.conj_apply]
    group
  have hhomQ : Nat.card (P →* (Q : Subgroup A)) ≤ Nat.card (Q : Subgroup A) ^ d := by
    let code (g : P →* (Q : Subgroup A)) (i : Fin d) : (Q : Subgroup A) := g (v i)
    have hinj : Function.Injective code := by
      intro g1 g2 heq
      apply MonoidHom.eq_of_eqOn_dense hv
      rintro _ ⟨i, rfl⟩
      exact congrFun heq i
    simpa only [Nat.card_fun, Nat.card_fin] using Nat.card_le_card_of_injective code hinj
  calc
    Nat.card (P →* A) ≤ Nat.card (A × (P →* (Q : Subgroup A))) :=
      Nat.card_le_card_of_surjective realize hsurj
    _ = Nat.card A * Nat.card (P →* (Q : Subgroup A)) := Nat.card_prod _ _
    _ ≤ Nat.card A * Nat.card (Q : Subgroup A) ^ d := Nat.mul_le_mul_left _ hhomQ

theorem sylows_generate_top {J : Type} {G : Type} [Group G] [Finite G]
    (prime : J → ℕ) (P : J → FiniteGrp.{0})
    (mark : ∀ j, P j →* G) (inj : ∀ j, Function.Injective (mark j))
    (hsize : ∀ j, Nat.card (P j) = prime j ^ (Nat.card G).factorization (prime j))
    (hcover : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ∃ j, prime j = p) :
    (⨆ j : J, (mark j).range) = ⊤ := by
  let H : Subgroup G := ⨆ j : J, (mark j).range
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hdvd : Nat.card G ∣ Nat.card H := by
    rw [← Nat.prod_factorization_pow_eq_self hpos.ne']
    apply prod_dvd_of_pairwise_coprime
    · intro p hp q hq hpq
      exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq) hpq
    · intro p hp
      obtain ⟨j, rfl⟩ := hcover p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      dsimp only
      rw [← hsize j]
      have hcard : Nat.card (P j) = Nat.card (mark j).range :=
        Nat.card_congr (MonoidHom.ofInjective (inj j)).toEquiv
      rw [hcard]
      exact Subgroup.card_dvd_of_le (le_iSup (fun j => (mark j).range) j)
  have hge : Nat.card G ≤ Nat.card H := Nat.le_of_dvd Nat.card_pos hdvd
  have heq : Nat.card H = Nat.card G := le_antisymm H.card_le_card_group hge
  exact Subgroup.eq_top_of_card_eq H heq

abbrev SimpleClass (s : ℕ) :=
  {z : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = s} //
    IsSimpleGroup z.property.choose ∧ ¬ IsMulCommutative z.property.choose}

abbrev OrderTuple (r k : ℕ) :=
  {s : Fin k → Fin (2 ^ r) // (∏ i : Fin k, (s i).val) < 2 ^ r}

abbrev SocleSig (r : ℕ) :=
  (k : Fin r) × (s : OrderTuple r k.val) × ((i : Fin k.val) → SimpleClass (s.val i).val)

noncomputable abbrev socleFactor {r : ℕ} (σ : SocleSig r) (i : Fin σ.1.val) : FiniteGrp.{0} :=
  (σ.2.2 i).val.property.choose

noncomputable abbrev socleAmbient {r : ℕ} (σ : SocleSig r) :=
  MulAut ((i : Fin σ.1.val) → socleFactor σ i)

theorem simpleClass_zero_isEmpty : IsEmpty (SimpleClass 0) := by
  refine ⟨fun z => ?_⟩
  have h := z.1.property.choose_spec.1
  exact absurd h (Nat.pos_iff_ne_zero.mp Nat.card_pos)

theorem isEmpty_simpleClass_of_eq_zero {s : ℕ} (h : s = 0) : IsEmpty (SimpleClass s) := by
  subst h
  exact simpleClass_zero_isEmpty

theorem sum_log_le_of_prod_lt {k r : ℕ} (s : Fin k → ℕ) (hs : ∀ i, s i ≠ 0)
    (hlt : ∏ i : Fin k, s i < 2 ^ r) : ∑ i : Fin k, Nat.log 2 (s i) ≤ r := by
  have hpow : 2 ^ (∑ i : Fin k, Nat.log 2 (s i)) ≤ 2 ^ r := by
    calc
      2 ^ (∑ i : Fin k, Nat.log 2 (s i)) = ∏ i : Fin k, 2 ^ Nat.log 2 (s i) :=
        (Finset.prod_pow_eq_pow_sum ..).symm
      _ ≤ ∏ i : Fin k, s i := Finset.prod_le_prod' (fun i _ => Nat.pow_log_le_self 2 (hs i))
      _ ≤ 2 ^ r := hlt.le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

theorem sum_sq_le_nine {k r b : ℕ} (hk : k ≤ r) (L : Fin k → ℕ)
    (hL : ∑ i : Fin k, L i ≤ r) :
    ∑ i : Fin k, b * (L i + 2) ^ 2 ≤ 9 * b * r ^ 2 := by
  have hT : ∑ i : Fin k, (L i + 2) ≤ 3 * r := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hle : ∀ i : Fin k, L i + 2 ≤ ∑ j : Fin k, (L j + 2) :=
    fun i => Finset.single_le_sum (f := fun j : Fin k => L j + 2) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  calc
    ∑ i : Fin k, b * (L i + 2) ^ 2 ≤ ∑ i : Fin k, b * ((L i + 2) * ∑ j : Fin k, (L j + 2)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Nat.mul_le_mul_left
      rw [pow_two]
      exact Nat.mul_le_mul_left _ (hle i)
    _ = b * ((∑ i : Fin k, (L i + 2)) * ∑ j : Fin k, (L j + 2)) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ b * ((3 * r) * (3 * r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hT hT)
    _ = 9 * b * r ^ 2 := by ring

theorem card_socleSig_le (b : ℕ)
    (hSimples : ∀ s m : ℕ, s < 2 ^ m → Nat.card (SimpleClass s) ≤ 2 ^ (b * (m + 1) ^ 2)) (r : ℕ) :
    Finite (SocleSig r) ∧ Nat.card (SocleSig r) ≤ 2 ^ ((9 * b + 1) * r ^ 2 + r) := by
  classical
  let _ (s : ℕ) : Finite (SimpleClass s) := by
    have hfin : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = s}).Finite := orderClasses_finite s
    let _ : Finite (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = s}) := hfin.to_subtype
    exact Subtype.finite
  let _ (k : Fin r) (s : OrderTuple r k.val) :
      Fintype ((i : Fin k.val) → SimpleClass (s.val i).val) := Fintype.ofFinite _
  let _ (k : Fin r) : Fintype (OrderTuple r k.val) := Fintype.ofFinite _
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_sigma]
  have hstep (k : Fin r) :
      Nat.card ((s : OrderTuple r k.val) × ((i : Fin k.val) → SimpleClass (s.val i).val)) ≤
        2 ^ (r ^ 2 + 9 * b * r ^ 2) := by
    rw [Nat.card_sigma]
    have hinner (s : OrderTuple r k.val) :
        Nat.card ((i : Fin k.val) → SimpleClass (s.val i).val) ≤ 2 ^ (9 * b * r ^ 2) := by
      by_cases hz : ∃ i, (s.val i).val = 0
      · obtain ⟨i0, hi0⟩ := hz
        have hemp : IsEmpty ((i : Fin k.val) → SimpleClass (s.val i).val) := by
          refine ⟨fun f => ?_⟩
          exact (isEmpty_simpleClass_of_eq_zero hi0).false (f i0)
        rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
        exact Nat.zero_le _
      · push_neg at hz
        rw [Nat.card_pi]
        have hlog : ∑ i : Fin k.val, Nat.log 2 (s.val i).val ≤ r :=
          sum_log_le_of_prod_lt (fun i => (s.val i).val) hz s.property
        calc
          (∏ i : Fin k.val, Nat.card (SimpleClass (s.val i).val))
              ≤ ∏ i : Fin k.val, 2 ^ (b * (Nat.log 2 (s.val i).val + 1 + 1) ^ 2) :=
                Finset.prod_le_prod' (fun i _ =>
                  hSimples _ _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _))
          _ = 2 ^ (∑ i : Fin k.val, b * (Nat.log 2 (s.val i).val + 1 + 1) ^ 2) :=
                Finset.prod_pow_eq_pow_sum ..
          _ ≤ 2 ^ (9 * b * r ^ 2) := by
                apply Nat.pow_le_pow_right (by decide)
                exact sum_sq_le_nine (b := b) (r := r) k.isLt.le
                  (fun i => Nat.log 2 (s.val i).val) hlog
    have hOT : Fintype.card (OrderTuple r k.val) ≤ 2 ^ (r ^ 2) := by
      calc
        Fintype.card (OrderTuple r k.val) ≤ Fintype.card (Fin k.val → Fin (2 ^ r)) :=
          Fintype.card_subtype_le _
        _ = (2 ^ r) ^ k.val := by simp
        _ = 2 ^ (r * k.val) := (pow_mul 2 r k.val).symm
        _ ≤ 2 ^ (r ^ 2) := Nat.pow_le_pow_right (by decide)
          (by rw [pow_two]; exact Nat.mul_le_mul_left r k.isLt.le)
    calc
      (∑ s : OrderTuple r k.val, Nat.card ((i : Fin k.val) → SimpleClass (s.val i).val))
          ≤ ∑ _s : OrderTuple r k.val, 2 ^ (9 * b * r ^ 2) := Finset.sum_le_sum (fun s _ => hinner s)
      _ = Fintype.card (OrderTuple r k.val) * 2 ^ (9 * b * r ^ 2) := by simp
      _ ≤ 2 ^ (r ^ 2) * 2 ^ (9 * b * r ^ 2) := Nat.mul_le_mul_right _ hOT
      _ = 2 ^ (r ^ 2 + 9 * b * r ^ 2) := (pow_add _ _ _).symm
  calc
    (∑ k : Fin r, Nat.card ((s : OrderTuple r k.val) × ((i : Fin k.val) → SimpleClass (s.val i).val)))
        ≤ ∑ _k : Fin r, 2 ^ (r ^ 2 + 9 * b * r ^ 2) := Finset.sum_le_sum (fun k _ => hstep k)
    _ = r * 2 ^ (r ^ 2 + 9 * b * r ^ 2) := by simp
    _ ≤ 2 ^ r * 2 ^ (r ^ 2 + 9 * b * r ^ 2) := Nat.mul_le_mul_right _ r.lt_two_pow_self.le
    _ = 2 ^ ((9 * b + 1) * r ^ 2 + r) := by rw [← pow_add]; congr 1; ring

theorem card_ambient_tuples_le (a : ℕ)
    (hAut : ∀ (s : ℕ) (z : SimpleClass s), Nat.card (MulAut z.val.property.choose) ≤ s ^ a)
    {J : Type} [Fintype J] [DecidableEq J]
    (prime : J → ℕ) (pr : ∀ j, (prime j).Prime) (different : Function.Injective prime)
    {r n : ℕ} (P : J → FiniteGrp.{0}) (valid : PrescribedSylowSizes prime n P)
    (hnr : n < 2 ^ r) (σ : SocleSig r) :
    Finite ((j : J) → (P j →* socleAmbient σ)) ∧
    Nat.card ((j : J) → (P j →* socleAmbient σ)) ≤ 2 ^ ((2 * a + 5) * r ^ 2) := by
  classical
  let k := σ.1.val
  let T : Fin k → Type := fun i => socleFactor σ i
  let _ (i : Fin k) : IsSimpleGroup (T i) := (σ.2.2 i).property.1
  have hnc : ∀ i : Fin k, ¬ IsMulCommutative (T i) := fun i => (σ.2.2 i).property.2
  let A := socleAmbient σ
  let _ : Finite A :=
    Finite.of_injective (fun u : A => (u : ((i : Fin k) → T i) → ((i : Fin k) → T i))) DFunLike.coe_injective
  let _ (j : J) : Finite (P j →* A) :=
    Finite.of_injective (fun f : P j →* A => (f : P j → A)) DFunLike.coe_injective
  refine ⟨inferInstance, ?_⟩
  let D := Nat.card (autPermHom T hnc).ker
  have hD_le : D ≤ 2 ^ (a * r) := by
    calc
      D ≤ ∏ i : Fin k, Nat.card (MulAut (T i)) := card_autPermHom_ker_le T hnc
      _ ≤ ∏ i : Fin k, (σ.2.1.val i).val ^ a :=
        Finset.prod_le_prod' (fun i _ => hAut (σ.2.1.val i).val (σ.2.2 i))
      _ = (∏ i : Fin k, (σ.2.1.val i).val) ^ a := (Finset.prod_pow _ _ _)
      _ ≤ (2 ^ r) ^ a := Nat.pow_le_pow_left σ.2.1.property.le a
      _ = 2 ^ (a * r) := by rw [← pow_mul, Nat.mul_comm]
  have hA_dvd : Nat.card A ∣ D * k.factorial := card_aut_simple_prod_dvd T hnc
  have hD_pos : 0 < D := Nat.card_pos
  have hDk_pos : 0 < D * k.factorial := Nat.mul_pos hD_pos (Nat.factorial_pos k)
  have hA_le : Nat.card A ≤ 2 ^ (a * r) * k.factorial :=
    (Nat.le_of_dvd hDk_pos hA_dvd).trans (Nat.mul_le_mul_right _ hD_le)
  have hSylow_le : ∀ (p : ℕ) [Fact p.Prime] (Q : Sylow p A), Nat.card (Q : Subgroup A) ≤ 2 ^ ((a + 1) * r) := by
    intro p hp Q
    rw [Q.card_eq_multiplicity]
    have hfac_le : (Nat.card A).factorization p ≤ D.factorization p + (k.factorial).factorization p := by
      have h1 := (Nat.factorization_le_iff_dvd (Nat.card_pos (α := A)).ne' hDk_pos.ne').mpr hA_dvd p
      simpa [Nat.factorization_mul hD_pos.ne' (Nat.factorial_ne_zero k)] using h1
    calc
      p ^ (Nat.card A).factorization p
          ≤ p ^ (D.factorization p + (k.factorial).factorization p) :=
            Nat.pow_le_pow_right hp.out.pos hfac_le
      _ = p ^ D.factorization p * p ^ (k.factorial).factorization p := pow_add _ _ _
      _ ≤ D * 2 ^ k := Nat.mul_le_mul (Nat.ordProj_le p hD_pos.ne')
            (prime_pow_factorization_factorial_le hp.out k)
      _ ≤ 2 ^ (a * r) * 2 ^ r := Nat.mul_le_mul hD_le (Nat.pow_le_pow_right (by decide) σ.1.isLt.le)
      _ = 2 ^ ((a + 1) * r) := by rw [← pow_add]; congr 1; ring
  let act : Finset J := Finset.univ.filter (fun j => 0 < n.factorization (prime j))
  have hinact : ∀ j : J, j ∉ act → Nat.card (P j →* A) ≤ 1 := by
    intro j hj
    have hzero : n.factorization (prime j) = 0 := by
      have := Finset.mem_filter.not.mp hj
      simp only [Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
      exact this
    have hcard1 : Nat.card (P j) = 1 := by rw [valid.size j, hzero, pow_zero]
    have _ : Subsingleton (P j) := (Nat.card_eq_one_iff_unique.mp hcard1).1
    have _ : Subsingleton (P j →* A) := ⟨fun f g => MonoidHom.ext fun x => by
      rw [Subsingleton.elim x 1, map_one, map_one]⟩
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance
  have hact_bound : ∀ j ∈ act,
      Nat.card (P j →* A) ≤ (2 ^ (a * r) * k.factorial) * 2 ^ ((a + 1) * r * Nat.log 2 (Nat.card (P j))) := by
    intro j _
    let _ : Fact (prime j).Prime := ⟨pr j⟩
    let Q : Sylow (prime j) A := default
    obtain ⟨d, v, hv, hd⟩ := subgroup_generating_tuple (P j) ⊤
    have hd_le : d ≤ Nat.log 2 (Nat.card (P j)) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hd.trans_eq Subgroup.card_top)
    calc
      Nat.card (P j →* A) ≤ Nat.card A * Nat.card (Q : Subgroup A) ^ d :=
        card_hom_pGroup_le (valid.size j) Q d v hv
      _ ≤ (2 ^ (a * r) * k.factorial) * (2 ^ ((a + 1) * r)) ^ Nat.log 2 (Nat.card (P j)) := by
        apply Nat.mul_le_mul hA_le
        calc
          Nat.card (Q : Subgroup A) ^ d ≤ (2 ^ ((a + 1) * r)) ^ d :=
            Nat.pow_le_pow_left (hSylow_le (prime j) Q) d
          _ ≤ (2 ^ ((a + 1) * r)) ^ Nat.log 2 (Nat.card (P j)) :=
            Nat.pow_le_pow_right (Nat.two_pow_pos _) hd_le
      _ = (2 ^ (a * r) * k.factorial) * 2 ^ ((a + 1) * r * Nat.log 2 (Nat.card (P j))) := by
        rw [← pow_mul]
  have himg_sub : act.image prime ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    have hpos : 0 < n.factorization (prime j) := (Finset.mem_filter.mp hj).2
    exact Nat.mem_primeFactors.mpr ⟨pr j,
      ((pr j).dvd_iff_one_le_factorization valid.positive.ne').mpr hpos, valid.positive.ne'⟩
  have hact_le_pf : act.card ≤ n.primeFactors.card := by
    rw [← Finset.card_image_of_injective act different]
    exact Finset.card_le_card himg_sub
  have hpf_le_r : n.primeFactors.card ≤ r := by
    have h2 : 2 ^ n.primeFactors.card ≤ n := by
      calc
        2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (2 : ℕ) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hpos := hpr.factorization_pos_of_dvd valid.positive.ne' (Nat.dvd_of_mem_primeFactors hp)
          exact hpr.two_le.trans (by simpa using Nat.pow_le_pow_right hpr.pos hpos)
        _ = n := Nat.prod_factorization_pow_eq_self valid.positive.ne'
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h2.trans hnr.le)
  have hact_le_r : act.card ≤ r := hact_le_pf.trans hpf_le_r
  have hact_fac : act.card.factorial ≤ 2 ^ r :=
    (Nat.factorial_le hact_le_pf).trans ((primeFactors_card_factorial_le valid.positive).trans hnr.le)
  have hsum_log : (∑ j ∈ act, Nat.log 2 (Nat.card (P j))) ≤ r := by
    have hpow : 2 ^ (∑ j ∈ act, Nat.log 2 (Nat.card (P j))) ≤ 2 ^ r := by
      calc
        2 ^ (∑ j ∈ act, Nat.log 2 (Nat.card (P j)))
            = ∏ j ∈ act, 2 ^ Nat.log 2 (Nat.card (P j)) := (Finset.prod_pow_eq_pow_sum ..).symm
        _ ≤ ∏ j ∈ act, Nat.card (P j) :=
            Finset.prod_le_prod' (fun j _ => Nat.pow_log_le_self 2 (Nat.card_pos (α := P j)).ne')
        _ = ∏ j ∈ act, prime j ^ n.factorization (prime j) :=
            Finset.prod_congr rfl (fun j _ => valid.size j)
        _ = ∏ p ∈ act.image prime, p ^ n.factorization p :=
            (Finset.prod_image (f := fun p => p ^ n.factorization p)
              (fun a _ b _ h => different h)).symm
        _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
            Finset.prod_le_prod_of_subset_of_one_le' himg_sub
              (fun p hp _ => Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos)
        _ = n := Nat.prod_factorization_pow_eq_self valid.positive.ne'
        _ ≤ 2 ^ r := hnr.le
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  rw [Nat.card_pi]
  calc
    (∏ j : J, Nat.card (P j →* A))
        = (∏ j ∈ act, Nat.card (P j →* A)) *
          (∏ j ∈ Finset.univ.filter (fun j => ¬ 0 < n.factorization (prime j)), Nat.card (P j →* A)) :=
          (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
    _ ≤ (∏ j ∈ act, ((2 ^ (a * r) * k.factorial) * 2 ^ ((a + 1) * r * Nat.log 2 (Nat.card (P j))))) * 1 := by
      apply Nat.mul_le_mul
      · exact Finset.prod_le_prod' hact_bound
      · calc
          _ ≤ ∏ _j ∈ Finset.univ.filter (fun j => ¬ 0 < n.factorization (prime j)), 1 :=
            Finset.prod_le_prod' (fun j hj => hinact j (by
              simp only [act, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj))
          _ = 1 := by simp
    _ = (2 ^ (a * r) * k.factorial) ^ act.card *
        ∏ j ∈ act, 2 ^ ((a + 1) * r * Nat.log 2 (Nat.card (P j))) := by
      rw [mul_one, Finset.prod_mul_distrib, Finset.prod_const]
    _ = 2 ^ (a * r * act.card) * k.factorial ^ act.card *
        2 ^ ((a + 1) * r * ∑ j ∈ act, Nat.log 2 (Nat.card (P j))) := by
      rw [mul_pow, ← pow_mul, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
    _ ≤ 2 ^ (a * r ^ 2) * 2 ^ (4 * r ^ 2) * 2 ^ ((a + 1) * r ^ 2) := by
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul
        · exact Nat.pow_le_pow_right (by decide)
            (by rw [pow_two]; nlinarith [Nat.mul_le_mul_left (a * r) hact_le_r])
        · exact factorial_pow_le_of_factorial_le σ.1.isLt.le hact_fac
      · exact Nat.pow_le_pow_right (by decide)
          (by rw [pow_two]; nlinarith [Nat.mul_le_mul_left ((a + 1) * r) hsum_log])
    _ = 2 ^ ((2 * a + 5) * r ^ 2) := by rw [← pow_add, ← pow_add]; congr 1; ring

def isRadicalFreeClass {n : ℕ} {J : Type} {P : J → FiniteGrp.{0}} : MarkedClass n P → Prop :=
  Quotient.lift (fun M => RadicalFree M.group)
    (fun _ _ ⟨e, _⟩ => propext ⟨radicalFree_of_mulEquiv e, radicalFree_of_mulEquiv e.symm⟩)

private theorem isMulCommutative_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsMulCommutative G ↔ IsMulCommutative H := by
  constructor
  · intro h; refine ⟨⟨fun a b => e.symm.injective ?_⟩⟩
    rw [map_mul, map_mul]; exact h.is_comm.comm _ _
  · intro h; refine ⟨⟨fun a b => e.injective ?_⟩⟩
    rw [map_mul, map_mul]; exact h.is_comm.comm _ _

private theorem marked_equiv_of_code_eq {r n : ℕ} {J : Type} {P : J → FiniteGrp.{0}}
    {τ1 τ2 : SocleSig r} {Mx My : Marked n P}
    {ix : Mx.group →* socleAmbient τ1} {iy : My.group →* socleAmbient τ2}
    (hix : Function.Injective ix) (hiy : Function.Injective iy)
    (hMx : (⨆ j : J, (Mx.mark j).range) = ⊤) (hMy : (⨆ j : J, (My.mark j).range) = ⊤)
    (h : (⟨τ1, fun j => ix.comp (Mx.mark j)⟩ :
            (τ : SocleSig r) × ((j : J) → (P j →* socleAmbient τ))) =
         ⟨τ2, fun j => iy.comp (My.mark j)⟩) :
    (markedSetoid n P).r Mx My := by
  have hτ : τ1 = τ2 := congrArg Sigma.fst h
  subst hτ
  have hcomp : ∀ j, ix.comp (Mx.mark j) = iy.comp (My.mark j) := fun j =>
    congrFun (eq_of_heq (Sigma.mk.inj h).2) j
  have hr : ix.range = iy.range := by
    calc
      ix.range = (⊤ : Subgroup Mx.group).map ix := by simp [MonoidHom.range_eq_map]
      _ = (⨆ j : J, (Mx.mark j).range).map ix := by rw [hMx]
      _ = ⨆ j : J, ((Mx.mark j).range).map ix := Subgroup.map_iSup _ _
      _ = ⨆ j : J, (ix.comp (Mx.mark j)).range := by simp only [MonoidHom.range_comp]
      _ = ⨆ j : J, (iy.comp (My.mark j)).range := by simp only [hcomp]
      _ = ⨆ j : J, ((My.mark j).range).map iy := by simp only [MonoidHom.range_comp]
      _ = (⨆ j : J, (My.mark j).range).map iy := (Subgroup.map_iSup _ _).symm
      _ = (⊤ : Subgroup My.group).map iy := by rw [hMy]
      _ = iy.range := by simp [MonoidHom.range_eq_map]
  let e : Mx.group ≃* My.group :=
    (MonoidHom.ofInjective hix).trans
      ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective hiy).symm)
  refine ⟨e, fun j a => hiy ?_⟩
  have h1 : iy (e (Mx.mark j a)) = ix (Mx.mark j a) := by
    change ((MonoidHom.ofInjective hiy) (e (Mx.mark j a)) : socleAmbient τ1) = ix (Mx.mark j a)
    simp [e, MonoidHom.ofInjective_apply]
  exact h1.trans (DFunLike.congr_fun (hcomp j) a)

theorem radicalFree_marked_bound (b a : ℕ)
    (hSimples : ∀ s m : ℕ, s < 2 ^ m → Nat.card (SimpleClass s) ≤ 2 ^ (b * (m + 1) ^ 2))
    (hAut : ∀ (s : ℕ) (z : SimpleClass s), Nat.card (MulAut z.val.property.choose) ≤ s ^ a)
    {J : Type} [Fintype J] [DecidableEq J]
    (prime : J → ℕ) (pr : ∀ j, (prime j).Prime) (different : Function.Injective prime)
    (r n : ℕ) (P : J → FiniteGrp.{0})
    (valid : PrescribedSylowSizes prime n P) (hnr : n < 2 ^ r) :
    Finite {x : MarkedClass n P // isRadicalFreeClass x} ∧
    Nat.card {x : MarkedClass n P // isRadicalFreeClass x} ≤ 2 ^ ((9 * b + 2 * a + 7) * (r + 1) ^ 2) := by
  classical
  let X := {x : MarkedClass n P // isRadicalFreeClass x}
  let Code := (σ : SocleSig r) × ((j : J) → (P j →* socleAmbient σ))
  have hcode : ∀ x : X, ∃ (σ : SocleSig r) (ι : (Quotient.out x.val).group →* socleAmbient σ),
      Function.Injective ι := by
    intro x
    let M := Quotient.out x.val
    have hRF : RadicalFree M.group := by
      have hx := x.property
      rw [← Quotient.out_eq' x.val] at hx
      exact hx
    obtain ⟨k, S, hS, hprodCard, ι0, hι0⟩ := radicalFree_embeds_aut_simple_prod M.group hRF
    have hk_lt : k < r := by
      have h2k : 2 ^ k < 2 ^ r := calc
        2 ^ k = ∏ _i : Fin k, 2 := by simp
        _ ≤ ∏ i : Fin k, Nat.card (S i) := by
          apply Finset.prod_le_prod'
          intro i _
          let _ := (hS i).1
          have h1 : 1 < Nat.card (S i) := Finite.one_lt_card
          omega
        _ ≤ Nat.card M.group := hprodCard
        _ = n := M.size
        _ < 2 ^ r := hnr
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2k
    have hcard_lt (i : Fin k) : Nat.card (S i) < 2 ^ r := by
      have hle : Nat.card (S i) ≤ ∏ j : Fin k, Nat.card (S j) :=
        Finset.single_le_prod' (f := fun j : Fin k => Nat.card (S j))
          (fun j _ => Nat.succ_le_of_lt (Nat.card_pos (α := S j))) (Finset.mem_univ i)
      exact lt_of_le_of_lt (hle.trans (hprodCard.trans_eq M.size)) hnr
    let s : OrderTuple r k :=
      ⟨fun i => ⟨Nat.card (S i), hcard_lt i⟩, lt_of_le_of_lt (hprodCard.trans_eq M.size) hnr⟩
    let z (i : Fin k) : SimpleClass (s.val i).val := by
      let u : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = Nat.card (S i)} :=
        ⟨cls (S i), S i, rfl, rfl⟩
      have heq : cls u.property.choose = cls (S i) := u.property.choose_spec.2
      let e : u.property.choose ≃* S i := classMulEquiv heq
      let _ := (hS i).1
      exact ⟨u, e.isSimpleGroup, fun hc => (hS i).2 ((isMulCommutative_congr e).mp hc)⟩
    let σ : SocleSig r := ⟨⟨k, hk_lt⟩, s, z⟩
    let eFac (i : Fin k) : S i ≃* socleFactor σ i :=
      (classMulEquiv (z i).val.property.choose_spec.2).symm
    let eProd : ((i : Fin k) → S i) ≃* ((i : Fin k) → socleFactor σ i) :=
      MulEquiv.piCongrRight eFac
    let transport : MulAut ((i : Fin k) → S i) ≃* socleAmbient σ :=
      { toFun := fun α => (eProd.symm.trans α).trans eProd
        invFun := fun β => (eProd.trans β).trans eProd.symm
        left_inv := fun α => MulEquiv.ext (fun y => by simp)
        right_inv := fun β => MulEquiv.ext (fun y => by simp)
        map_mul' := fun α β => MulEquiv.ext (fun y => by simp) }
    exact ⟨σ, transport.toMonoidHom.comp ι0, transport.injective.comp hι0⟩
  choose σ ι hι using hcode
  let enc (x : X) : Code := ⟨σ x, fun j => (ι x).comp ((Quotient.out x.val).mark j)⟩
  have henc_inj : Function.Injective enc := by
    intro x y hxy
    apply Subtype.ext
    let Mx := Quotient.out x.val
    let My := Quotient.out y.val
    have hMx_gen : (⨆ j : J, (Mx.mark j).range) = ⊤ :=
      sylows_generate_top prime P Mx.mark Mx.mark_injective
        (fun j => by rw [Mx.size]; exact valid.size j)
        (fun p hp hd => valid.cover p hp (Mx.size ▸ hd))
    have hMy_gen : (⨆ j : J, (My.mark j).range) = ⊤ :=
      sylows_generate_top prime P My.mark My.mark_injective
        (fun j => by rw [My.size]; exact valid.size j)
        (fun p hp hd => valid.cover p hp (My.size ▸ hd))
    have hsame : (markedSetoid n P).r Mx My :=
      marked_equiv_of_code_eq (hι x) (hι y) hMx_gen hMy_gen hxy
    rw [← Quotient.out_eq' x.val, ← Quotient.out_eq' y.val]
    exact Quotient.sound hsame
  obtain ⟨hfinSig, hcardSig⟩ := card_socleSig_le b hSimples r
  let _ : Finite (SocleSig r) := hfinSig
  let _ : Fintype (SocleSig r) := Fintype.ofFinite _
  let _ (τ : SocleSig r) : Finite ((j : J) → (P j →* socleAmbient τ)) :=
    (card_ambient_tuples_le a hAut prime pr different P valid hnr τ).1
  refine ⟨Finite.of_injective enc henc_inj, ?_⟩
  calc
    Nat.card X ≤ Nat.card Code := Nat.card_le_card_of_injective enc henc_inj
    _ = ∑ τ : SocleSig r, Nat.card ((j : J) → (P j →* socleAmbient τ)) := Nat.card_sigma
    _ ≤ ∑ _τ : SocleSig r, 2 ^ ((2 * a + 5) * r ^ 2) :=
      Finset.sum_le_sum (fun τ _ => (card_ambient_tuples_le a hAut prime pr different P valid hnr τ).2)
    _ = Nat.card (SocleSig r) * 2 ^ ((2 * a + 5) * r ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card]
    _ ≤ 2 ^ ((9 * b + 1) * r ^ 2 + r) * 2 ^ ((2 * a + 5) * r ^ 2) := Nat.mul_le_mul_right _ hcardSig
    _ = 2 ^ ((9 * b + 2 * a + 6) * r ^ 2 + r) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ ((9 * b + 2 * a + 7) * (r + 1) ^ 2) := Nat.pow_le_pow_right (by decide)
          (by nlinarith [Nat.zero_le (b * r), Nat.zero_le (a * r), Nat.zero_le b, Nat.zero_le a, Nat.zero_le r])

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

set_option maxHeartbeats 2000000 in
/-- A marked group that is not radical-free admits a step of the chief-kernel encoding. -/
theorem exists_chief_packet {J : Type} {n : ℕ} {P : J → FiniteGrp.{0}} (prime : J → ℕ)
    (pr : ∀ j, (prime j).Prime) (distinct : Function.Injective prime)
    (valid : PrescribedSylowSizes prime n P) (x : MarkedClass n P)
    (hnrf : ¬ isRadicalFreeClass x) :
    ∃ D : ChiefLabel n P, Nonempty (ChiefPacket prime x D) := by
  classical
  let M := Quotient.out x
  have hcM : Quotient.mk (markedSetoid n P) M = x := Quotient.out_eq' x
  have hM_nrf : ¬ RadicalFree M.group := by
    intro hrf
    apply hnrf
    rw [← hcM]
    exact hrf
  obtain ⟨A,normal,notBot,minA,comm,p,pp,elem⟩ :=
    exists_elementary_chief_kernel_of_not_radicalFree M.group hM_nrf
  let _ : A.Normal := normal
  let _ : Fact p.Prime := ⟨pp⟩
  have cover (p : ℕ) (hp : p.Prime) (h : p ∣ Nat.card M.group) : ∃ j, prime j=p :=
    valid.cover p hp (M.size ▸ h)
  have cardSylow (j : J) : Nat.card (P j) = prime j ^ (Nat.card M.group).factorization (prime j) := by
    rw [M.size]
    exact valid.size j
  obtain ⟨j₀,jp,contain,L,kerEq⟩ := single_changed_sylow P prime pr distinct cover cardSylow
    M.mark M.mark_injective A notBot elem
  let k := Nat.card A
  have k_gt : 1 < k := (Subgroup.one_lt_card_iff_ne_bot A).mpr notBot
  have k_le : k ≤ n := A.card_le_card_group.trans_eq M.size
  let D : ChiefLabel n P := ⟨j₀,k,k_gt,k_le,L⟩
  have mulOrder : k * A.index = n := A.card_mul_index.trans M.size
  have qOrder : A.index = n/k := by
    have e := congrArg (fun u : ℕ => u/k) mulOrder
    rwa [Nat.mul_div_cancel_left _ (by omega : 0 < k)] at e
  let π := QuotientGroup.mk' A
  let _ (j : J) : (D.kernels.K j).Normal := D.kernels.normal j
  let transport (j : J) := QuotientGroup.quotientMulEquivOfEq (kerEq j)
  let target : Marked (n/D.k) D.models :=
    { group := FiniteGrp.of (M.group ⧸ A)
      size := A.index_eq_card.symm.trans qOrder
      mark := fun j => (QuotientGroup.kerLift (π.comp (M.mark j))).comp (transport j).toMonoidHom
      mark_injective := fun j => (QuotientGroup.kerLift_injective _).comp (transport j).injective }
  have target_positive : 0 < n/D.k := target.size ▸ Nat.card_pos
  have target_cover (l : ℕ) (lp : l.Prime) (dv : l ∣ n/D.k) : ∃ j, prime j=l := by
    apply valid.cover l lp
    have factored : D.k * (n/D.k) = n := qOrder ▸ mulOrder
    exact dv.trans ⟨D.k, factored.symm.trans (Nat.mul_comm _ _)⟩
  have target_shape (j : J) : Nat.card (D.models j) = prime j ^ (n/D.k).factorization (prime j) := by
    let _ : Fact (prime j).Prime := ⟨pr j⟩
    have cardTransport := Nat.card_congr (transport j).toEquiv
    exact cardTransport.trans ((quotient_sylow_mark_card (M.mark j) (M.mark_injective j)
      (cardSylow j) A).trans (by rw [← target.size]; rfl))
  refine ⟨D, ⟨{
    source := M
    source_class := hcM
    target := target
    target_valid := ⟨target_positive,target_shape,target_cover⟩
    order_factor := qOrder ▸ mulOrder
    π := π
    surj := QuotientGroup.mk'_surjective A
    contain := ?_
    kerLabel := kerEq
    elementary := ?_
    minimal := ?_
    mark_project := ?_ }⟩⟩
  · change π.ker ≤ _
    rw [QuotientGroup.ker_mk']
    exact contain
  · change IsMulCommutative π.ker ∧ ∀ a : π.ker, a^(prime j₀) = 1
    rw [QuotientGroup.ker_mk', jp]
    exact ⟨comm,elem⟩
  · change ∀ B : Subgroup M.group, B.Normal → B ≤ π.ker → B = ⊥ ∨ B = π.ker
    rw [QuotientGroup.ker_mk']
    exact minA
  · intro j
    apply MonoidHom.ext
    intro a
    change (π.comp (M.mark j)) a =
      QuotientGroup.kerLift (π.comp (M.mark j)) (transport j (QuotientGroup.mk a))
    rw [QuotientGroup.quotientMulEquivOfEq_mk, QuotientGroup.kerLift_mk]

end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

/-- Transport all quotient projections in a packet fiber to one common marked quotient. -/
theorem marked_packet_fiber_bound {J : Type} {I : Type*} [Fintype J] [DecidableEq J]
    {P : J → FiniteGrp.{0}} {n r : ℕ} (prime : J → ℕ) (pr : ∀ j, (prime j).Prime)
    (distinctPrimes : Function.Injective prime) (valid : PrescribedSylowSizes prime n P)
    (bound : n < 2^r) (number : Fintype.card J ≤ r)
    (D : ChiefLabel n P) (x : I → MarkedClass n P) (inj : Function.Injective x)
    (packet : ∀ i : I, ChiefPacket prime (x i) D) (y : MarkedClass (n/D.k) D.models)
    (same : ∀ i : I, Quotient.mk (markedSetoid (n/D.k) D.models) (packet i).target = y) :
    Finite I ∧ Nat.card I ≤ (n/D.k) * D.k^(3*r) := by
  classical
  let Q := Quotient.out y
  have orig : Quotient.mk (markedSetoid (n/D.k) D.models) Q = y := Quotient.out_eq' y
  have equiv (i : I) : ∃ e : (packet i).target.group ≃* Q.group,
      ∀ j a, e ((packet i).target.mark j a) = Q.mark j a :=
    Quotient.exact ((same i).trans orig.symm)
  choose toQ respects using equiv
  let projections (i : I) := (toQ i).toMonoidHom.comp (packet i).π
  let marks (i : I) := (packet i).source.mark
  have proj_surj (i : I) : Function.Surjective (projections i) :=
    (toQ i).surjective.comp (packet i).surj
  have ker_base (i : I) {z : (packet i).source.group} :
      projections i z = 1 ↔ (packet i).π z = 1 := by
    change toQ i ((packet i).π z) = 1 ↔ _
    rw [← (toQ i).map_one, (toQ i).injective.eq_iff]
  have same_ker (i : I) : (projections i).ker = (packet i).π.ker := by
    ext z
    simp only [MonoidHom.mem_ker, ker_base]
  have same_marked_ker (i : I) (j : J) :
      ((projections i).comp (marks i j)).ker = ((packet i).π.comp ((packet i).source.mark j)).ker := by
    ext z
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, marks, ker_base]
  have cardP : Nat.card (P D.coordinate) ≤ 2^r := by
    rw [valid.size]
    exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans bound.le
  have cop (j : J) (hj : j ≠ D.coordinate) : ¬ prime D.coordinate ∣ Nat.card (P j) := by
    rw [valid.size]
    have ne : prime D.coordinate ≠ prime j := fun h => hj (distinctPrimes h).symm
    have co := Nat.coprime_pow_primes 1 (n.factorization (prime j)) (pr D.coordinate) (pr j) ne
    apply (pr D.coordinate).coprime_iff_not_dvd.mp
    simpa using co
  let p := prime D.coordinate
  let _ : Fact p.Prime := ⟨pr D.coordinate⟩
  let ψ (j : J) : P j →* Q.group := (Q.mark j).comp (D.quotientMap j)
  have projecting (i : I) (j : J) : (projections i).comp (marks i j) = ψ j := by
    apply MonoidHom.ext
    intro a
    have h := DFunLike.congr_fun ((packet i).mark_project j) a
    change (packet i).π ((packet i).source.mark j a) = (packet i).target.mark j (D.quotientMap j a) at h
    change toQ i ((packet i).π ((packet i).source.mark j a)) = Q.mark j (D.quotientMap j a)
    rw [h, respects]
  have unique (i i' : I) (e : (packet i).source.group ≃* (packet i').source.group)
      (h : ∀ j a, e (marks i j a) = marks i' j a) : i=i' := by
    apply inj
    rw [← (packet i).source_class, ← (packet i').source_class]
    exact Quotient.sound ⟨e,h⟩
  have hsz (i : I) : Nat.card (P D.coordinate) = p^(Nat.card (packet i).source.group).factorization p := by
    rw [(packet i).source.size]
    exact valid.size _
  obtain ⟨fi,count⟩ := fixed_label_quotient_family_bound (p := p) D.kernels (D.k_le.trans bound.le) D.k_gt
    number cardP cop (fun i => (packet i).source.group) Q.group projections proj_surj marks
    (fun i j => (packet i).source.mark_injective j) hsz
    (fun i => (same_ker i).symm ▸ (packet i).contain)
    (fun i j => ((packet i).kerLabel j).trans (same_marked_ker i j).symm)
    (fun i => (same_ker i).symm ▸ (packet i).elementary)
    (fun i => (same_ker i).symm ▸ (packet i).minimal) ψ projecting unique
  exact ⟨fi, by simpa only [Q.size] using count⟩

end Erdos1160ChiefSeries

open scoped BigOperators
namespace Erdos1160ChiefSeries

/-- Cardinality is the sum of the finite fibers of a map into a finite type. -/
private theorem count_by_fibers {X Y : Type*} [Fintype Y] (f : X → Y)
    (fiberFinite : ∀ y, Finite {x : X // f x=y}) :
    Finite X ∧ Nat.card X = ∑ y : Y, Nat.card {x : X // f x=y} := by
  let (y : Y) : Finite {x : X // f x=y} := fiberFinite y
  let e : X ≃ ((y : Y) × {x : X // f x=y}) :=
    { toFun := fun x => ⟨f x,x,rfl⟩
      invFun := fun z => z.2.val
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨y,x,rfl⟩; rfl }
  exact ⟨Finite.of_injective e e.injective, (Nat.card_congr e).trans Nat.card_sigma⟩

private theorem marked_classes_one {J : Type} (P : J → FiniteGrp.{0}) :
    Finite (MarkedClass 1 P) ∧ Nat.card (MarkedClass 1 P) ≤ 1 := by
  have same (U V : Marked 1 P) : (markedSetoid 1 P).r U V := by
    let _ : Subsingleton U.group := (Nat.card_eq_one_iff_unique.mp U.size).1
    let _ : Subsingleton V.group := (Nat.card_eq_one_iff_unique.mp V.size).1
    let e : U.group ≃* V.group := MulEquiv.ofBijective (1 : U.group →* V.group)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨1, Subsingleton.elim _ z⟩⟩
    exact ⟨e,fun _ _ => Subsingleton.elim _ _⟩
  let _ : Subsingleton (MarkedClass 1 P) := ⟨fun a b =>
    Quotient.inductionOn₂ a b (fun u v => Quotient.sound (same u v))⟩
  exact ⟨inferInstance, Finite.card_le_one_iff_subsingleton.mpr inferInstance⟩

private abbrev ChiefSize (n : ℕ) := { k : Fin (n+1) // 1 < k.val }
private abbrev LabelCode {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) :=
  (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)

private def labelCodeEquiv {J : Type} (n : ℕ) (P : J → FiniteGrp.{0}) :
    ChiefLabel n P ≃ LabelCode n P where
  toFun d := ⟨d.coordinate,⟨⟨d.k, Nat.lt_succ_of_le d.k_le⟩,d.k_gt⟩,d.kernels⟩
  invFun z := ⟨z.1,z.2.1.val.val,z.2.1.property,Nat.le_of_lt_succ z.2.1.val.isLt,z.2.2⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by rintro ⟨j, ⟨⟨k,hk⟩,g⟩,l⟩; rfl


private theorem block_cost_exponent_rf {n k r : ℕ} (K : ℕ) (hr : 1 ≤ r)
    (k_gt : 1 < k) (k_le : k ≤ n) (hn : n ≤ 2^r) :
    2 * (2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k))) * 2^(2*r)) ≤
      2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
  let a := Nat.log 2 k
  let t := Nat.log 2 (n/k)
  have pos : 0 < n/k := Nat.div_pos k_le (by omega)
  have as : 1 ≤ a := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have loss : a+t ≤ Nat.log 2 n :=
    (chief_factor_log_drop (by omega : k ≠ 0) pos.ne').trans
      (Nat.log_mono_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n k))
  have ksize : k ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have rsize : n/k ≤ 2^r := (Nat.div_le_self n k).trans hn
  calc
    _ ≤ 2 * (2^(a*r) * (2^r * (2^(a+1))^(3*r) * 2^(K*(r+1)^2 + 12*r*t)) * 2^(2*r)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul rsize (Nat.pow_le_pow_left ksize _)))))
    _ = 2^(1 + a*r + r + (a+1)*(3*r) + (K*(r+1)^2 + 12*r*t) + 2*r) := by
      simp only [← pow_mul, ← pow_add, ← pow_succ']
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      have h1 : 1 ≤ r * a := Nat.mul_pos hr as
      have h2 : r ≤ r * a := Nat.le_mul_of_pos_right r as
      have h3 : 12 * r * (a + t) ≤ 12 * r * Nat.log 2 n := Nat.mul_le_mul_left (12*r) loss
      nlinarith only [h1, h2, h3])

set_option maxHeartbeats 2000000 in
/-- Strong induction on the marked group order for all finite groups, peeling
minimal elementary abelian normal subgroups down to the radical-free base case. -/
theorem marked_profile_recursive_bound (K : ℕ)
    {J : Type} [Fintype J] [DecidableEq J]
    (prime : J → ℕ) (pr : ∀ j, (prime j).Prime) (different : Function.Injective prime)
    (r : ℕ) (number : Fintype.card J ≤ r)
    (hRF : ∀ (n : ℕ) (P : J → FiniteGrp.{0}), PrescribedSylowSizes prime n P → n < 2 ^ r →
      Finite {x : MarkedClass n P // isRadicalFreeClass x} ∧
        Nat.card {x : MarkedClass n P // isRadicalFreeClass x} ≤ 2 ^ (K * (r + 1) ^ 2)) :
    ∀ n (P : J → FiniteGrp.{0}), PrescribedSylowSizes prime n P → n < 2^r →
      Finite (MarkedClass n P) ∧ Nat.card (MarkedClass n P) ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P valid lt
    by_cases h1 : n=1
    · subst n
      obtain ⟨hf, hc⟩ := marked_classes_one P
      exact ⟨hf, hc.trans (Nat.one_le_two_pow)⟩
    have big : 1 < n := by have := valid.positive; omega
    have hr : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      simp at lt
      omega
    have hlogn : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    let X := MarkedClass n P
    let X_rf := {x : X // isRadicalFreeClass x}
    let X_ab := {x : X // ¬ isRadicalFreeClass x}
    obtain ⟨hfinRF, hcardRF⟩ := hRF n P valid lt
    let C := LabelCode n P
    let e := labelCodeEquiv n P
    have packets (x : X_ab) := exists_chief_packet prime pr different valid x.val x.property
    choose lab labPacket using packets
    let tag (x : X_ab) : C := e (lab x)
    let B (c : C) := {x : X_ab // tag x = c}
    let D (c : C) := e.symm c
    have data (c : C) (x : B c) : ChiefPacket prime x.val.val (D c) := by
      have eq : lab x.val = D c := by
        have h := congrArg e.symm x.property
        change e.symm (e (lab x.val)) = D c at h
        simpa only [Equiv.symm_apply_apply] using h
      exact eq ▸ (labPacket x.val).some
    have fibers (c : C) : Finite (B c) ∧ Nat.card (B c) ≤
        (n/(D c).k) * (D c).k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/(D c).k)) := by
      by_cases inhabited : Nonempty (B c)
      swap
      · let empty : IsEmpty (B c) := ⟨fun x => inhabited ⟨x⟩⟩
        exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩
      let sample := Classical.choice inhabited
      have smaller : n/(D c).k < n := Nat.div_lt_self valid.positive (D c).k_gt
      have sub := ih _ smaller _ (data c sample).target_valid (smaller.trans lt)
      let Y := MarkedClass (n/(D c).k) (D c).models
      let _ : Finite Y := sub.1
      let _ : Fintype Y := Fintype.ofFinite Y
      let qtag (x : B c) : Y := Quotient.mk _ (data c x).target
      have qfib (y : Y) : Finite {x : B c // qtag x=y} ∧
          Nat.card {x : B c // qtag x=y} ≤ (n/(D c).k) * (D c).k^(3*r) := by
        exact marked_packet_fiber_bound prime pr different valid lt number (D c)
          (fun z : {x : B c // qtag x=y} => z.val.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
          (fun z => data c z.val) y (fun z => z.property)
      have counts := count_by_fibers qtag (fun y => (qfib y).1)
      refine ⟨counts.1, ?_⟩
      calc
        _ = ∑ y : Y, Nat.card {x : B c // qtag x=y} := counts.2
        _ ≤ ∑ _y : Y, (n/(D c).k) * (D c).k^(3*r) := Finset.sum_le_sum (fun y _ => (qfib y).2)
        _ = ((n/(D c).k) * (D c).k^(3*r)) * Nat.card Y := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
          simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ sub.2
    let _ (j : J) (k : ChiefSize n) : Finite (KernelLabel P j k.val.val) :=
      (kernelLabel_finite_card P j k.val.val).1
    let _ (j : J) (k : ChiefSize n) : Fintype (KernelLabel P j k.val.val) := Fintype.ofFinite _
    let _ : Fintype C := inferInstanceAs (Fintype ((j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)))
    have total := count_by_fibers tag (fun c => (fibers c).1)
    have block (j : J) (z : ChiefSize n) :
        2 * ((∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩)) * 2^(2*r)) ≤
          2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
      let k := z.val.val
      have k_gt : 1 < k := z.property
      have k_le : k ≤ n := Nat.le_of_lt_succ z.val.isLt
      have pcard : Nat.card (P j) ≤ 2^r := by
        rw [valid.size]
        exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans lt.le
      have nK : Nat.card (KernelLabel P j k) ≤ 2^(Nat.log 2 k*r) := by
        calc
          _ ≤ Nat.card (P j)^Nat.log 2 k := (kernelLabel_finite_card P j k).2
          _ ≤ (2^r)^Nat.log 2 k := Nat.pow_le_pow_left pcard _
          _ = _ := by rw [← pow_mul, mul_comm r]
      have sumK : (∑ K : KernelLabel P j k, Nat.card (B ⟨j,z,K⟩)) ≤
          2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k))) := by
        calc
          _ ≤ ∑ _K : KernelLabel P j k, (n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k)) :=
            Finset.sum_le_sum (fun K _ => (fibers ⟨j,z,K⟩).2)
          _ = Nat.card (KernelLabel P j k) * ((n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k))) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
            rfl
          _ ≤ _ := Nat.mul_le_mul_right _ nK
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ sumK)).trans
        (block_cost_exponent_rf K hr k_gt k_le lt.le)
    have hcodes : Nat.card X_ab = ∑ j : J, ∑ z : ChiefSize n,
        ∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩) := by
      rw [total.2]
      change (∑ c : (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val), Nat.card (B c)) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_sigma]
    have hsz : Fintype.card (ChiefSize n) ≤ 2^r := by
      have h := Fintype.card_subtype_le (fun k : Fin (n+1) => 1 < k.val)
      exact h.trans (by simpa using lt)
    have nout : Fintype.card J * Fintype.card (ChiefSize n) ≤ 2^(2*r) := by
      calc
        _ ≤ 2^r * 2^r := Nat.mul_le_mul (number.trans r.lt_two_pow_self.le) hsz
        _ = _ := by rw [← pow_add, two_mul]
    have hmul_ab : 2 * Nat.card X_ab * 2^(2*r) ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) * 2^(2*r) := by
      rw [hcodes, Finset.mul_sum, Finset.sum_mul]
      calc
        _ = ∑ j : J, ∑ z : ChiefSize n,
              2 * ((∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩)) * 2^(2*r)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ ≤ ∑ _j : J, ∑ _z : ChiefSize n, 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro z _
          exact block j z
        _ = 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) * (Fintype.card J * Fintype.card (ChiefSize n)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ nout
    have hcardAB : 2 * Nat.card X_ab ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) :=
      Nat.le_of_mul_le_mul_right hmul_ab (Nat.two_pow_pos _)
    have hcardRF2 : 2 * Nat.card X_rf ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
      calc
        2 * Nat.card X_rf ≤ 2 * 2^(K*(r+1)^2) := Nat.mul_le_mul_left 2 hcardRF
        _ = 2^(K*(r+1)^2 + 1) := (pow_succ' 2 (K*(r+1)^2)).symm
        _ ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 : 1 ≤ r * Nat.log 2 n := Nat.mul_pos hr hlogn
          nlinarith only [h1]
    let eSplit : X ≃ X_rf ⊕ X_ab :=
      { toFun := fun x => if h : isRadicalFreeClass x then Sum.inl ⟨x, h⟩ else Sum.inr ⟨x, h⟩
        invFun := fun s => s.elim Subtype.val Subtype.val
        left_inv := fun x => by dsimp; split <;> rfl
        right_inv := by
          rintro (⟨x, h⟩ | ⟨x, h⟩)
          · simp [h]
          · simp [h] }
    let _ : Finite X_rf := hfinRF
    let _ : Finite X_ab := total.1
    refine ⟨Finite.of_equiv _ eSplit.symm, ?_⟩
    have hcardSplit : Nat.card X = Nat.card X_rf + Nat.card X_ab :=
      (Nat.card_congr eSplit).trans Nat.card_sum
    have h2 : 2 * Nat.card X ≤ 2 * 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
      rw [hcardSplit, Nat.mul_add]
      nlinarith only [hcardRF2, hcardAB]
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)

private theorem prime_indices_bound {q r : ℕ} (hq : 0 < q) (hqr : q < 2^r) :
    Fintype.card q.primeFactors ≤ r := by
  have h : 2^q.primeFactors.card ≤ q := by
    calc
      _ = ∏ p ∈ q.primeFactors, (2:ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p^q.factorization p := by
        apply Finset.prod_le_prod'
        intro p hp
        have pp := Nat.prime_of_mem_primeFactors hp
        have v := pp.factorization_pos_of_dvd hq.ne' (Nat.dvd_of_mem_primeFactors hp)
        exact pp.two_le.trans (by simpa using Nat.pow_le_pow_right pp.pos v)
      _ = q := Nat.prod_factorization_pow_eq_self hq.ne'
  simpa only [Fintype.card_coe] using
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans hqr.le)

private theorem g_one : g 1 = 1 := by
  let G0 : FiniteGrp.{0} := FiniteGrp.of PUnit.{1}
  have hmem : cls G0 ∈ orderClasses 1 := ⟨G0, by change Nat.card PUnit.{1} = 1; simp, rfl⟩
  have hsub : (orderClasses 1).Subsingleton := by
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
    let _ : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hA).1
    let _ : Subsingleton B := (Nat.card_eq_one_iff_unique.mp hB).1
    let e : A ≃* B := MulEquiv.ofBijective (1 : A →* B)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨1, Subsingleton.elim _ z⟩⟩
    exact cls_eq_of_mulEquiv e
  have heq : orderClasses 1 = {cls G0} := Set.Subsingleton.eq_singleton_of_mem hsub hmem
  change (orderClasses 1).ncard = 1
  rw [heq, Set.ncard_singleton]

private theorem split_sylow_product (f : ℕ → ℕ) (f1 : f 1 = 1) {a q : ℕ} (hq : Odd q) :
    (∏ p ∈ (2 ^ a * q).primeFactors, f (p ^ (2 ^ a * q).factorization p)) =
      f (2 ^ a) * (∏ p ∈ q.primeFactors, f (p ^ q.factorization p)) := by
  by_cases ha : a = 0
  · simp [ha, f1]
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp hq
  have hq0 : q ≠ 0 := by omega
  have h2q : ¬ 2 ∣ q := by omega
  have hpow : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have h2qMem : 2 ∉ q.primeFactors := fun h => h2q (Nat.dvd_of_mem_primeFactors h)
  have h2 : (2 ^ a * q).factorization 2 = a := by
    simp [Nat.factorization_mul hpow hq0,
      Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd h2q]
  have hp (p : ℕ) (hpq : p ∈ q.primeFactors) :
      (2 ^ a * q).factorization p = q.factorization p := by
    have hp2 : p ≠ 2 := by rintro rfl; exact h2qMem hpq
    simp [Nat.factorization_mul hpow hq0, Nat.prime_two.factorization_pow, hp2]
  rw [Nat.primeFactors_mul hpow hq0, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2qMem, h2]
  congr 1
  exact Finset.prod_congr rfl fun p hpq => by rw [hp p hpq]

end Erdos1160ChiefSeries


open scoped commutatorElement
namespace Erdos1160ChiefSeries

/-- A class of marked groups lies in `S n P` (used to restrict the chief-series recursion to a family
of groups closed under quotients). -/
def QSet (Qg : FiniteGrp.{0} → Prop)
    (hiso : ∀ G H : FiniteGrp.{0}, (G ≃* H) → (Qg G ↔ Qg H)) (n : ℕ) {J : Type}
    (P : J → FiniteGrp.{0}) : Set (MarkedClass n P) :=
  {x | Quotient.lift (fun M : Marked n P => Qg M.group)
    (fun a b (h : (markedSetoid n P).r a b) => propext (hiso _ _ (Classical.choose h))) x}

theorem mem_QSet_mk (Qg : FiniteGrp.{0} → Prop)
    (hiso : ∀ G H : FiniteGrp.{0}, (G ≃* H) → (Qg G ↔ Qg H)) {n : ℕ} {J : Type}
    {P : J → FiniteGrp.{0}} (M : Marked n P) :
    Quotient.mk (markedSetoid n P) M ∈ QSet Qg hiso n P ↔ Qg M.group := Iff.rfl

theorem QSet_closed (Qg : FiniteGrp.{0} → Prop)
    (hiso : ∀ G H : FiniteGrp.{0}, (G ≃* H) → (Qg G ↔ Qg H))
    (hquot : ∀ (G H : FiniteGrp.{0}) (π : G →* H), Function.Surjective π → Qg G → Qg H)
    {J : Type} (prime : J → ℕ) {n : ℕ} {P : J → FiniteGrp.{0}} (x : MarkedClass n P)
    (hx : x ∈ QSet Qg hiso n P) (D : ChiefLabel n P) (pk : ChiefPacket prime x D) :
    Quotient.mk (markedSetoid (n / D.k) D.models) pk.target ∈ QSet Qg hiso (n / D.k) D.models := by
  have hs : Quotient.mk (markedSetoid n P) pk.source ∈ QSet Qg hiso n P := by
    rw [pk.source_class]; exact hx
  exact (mem_QSet_mk Qg hiso pk.target).mpr
    (hquot _ _ pk.π pk.surj ((mem_QSet_mk Qg hiso pk.source).mp hs))



theorem marked_class_count_small {J : Type} [Fintype J] {P : J → FiniteGrp.{0}} {n r : ℕ}
    (hn : 0 < n) (hP : ∀ j, Nat.card (P j) ≤ n) (hnn : n * n ≤ r + 1)
    (number : Fintype.card J ≤ r) :
    Finite (MarkedClass n P) ∧ Nat.card (MarkedClass n P) ≤ 2 ^ (2 * (r + 1) ^ 2) := by
  classical
  let eq (x : MarkedClass n P) : (Quotient.out x : Marked n P).group ≃ Fin n :=
    (Finite.equivFin _).trans (finCongr (Quotient.out x : Marked n P).size)
  let code (x : MarkedClass n P) : (Fin n → Fin n → Fin n) × ((j : J) → P j → Fin n) :=
    (fun a b => eq x ((eq x).symm a * (eq x).symm b),
     fun j y => eq x ((Quotient.out x : Marked n P).mark j y))
  have hinj : Function.Injective code := by
    intro x y hxy
    have h1 : (fun a b => eq x ((eq x).symm a * (eq x).symm b)) =
        (fun a b => eq y ((eq y).symm a * (eq y).symm b)) := congrArg Prod.fst hxy
    have h2 : (fun j y' => eq x ((Quotient.out x : Marked n P).mark j y')) =
        (fun j y' => eq y ((Quotient.out y : Marked n P).mark j y')) := congrArg Prod.snd hxy
    let f : (Quotient.out x : Marked n P).group ≃* (Quotient.out y : Marked n P).group :=
      { toEquiv := (eq x).trans (eq y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun h1 (eq x a)) (eq x b)
          simp only [Equiv.symm_apply_apply] at h
          show (eq y).symm (eq x (a * b)) = (eq y).symm (eq x a) * (eq y).symm (eq x b)
          rw [h, Equiv.symm_apply_apply] }
    have hmark : ∀ j (a : P j), f ((Quotient.out x : Marked n P).mark j a) =
        (Quotient.out y : Marked n P).mark j a := by
      intro j a
      have h := congrFun (congrFun h2 j) a
      show (eq y).symm (eq x _) = _
      rw [h, Equiv.symm_apply_apply]
    calc x = Quotient.mk _ (Quotient.out x) := (Quotient.out_eq' x).symm
      _ = Quotient.mk _ (Quotient.out y) := Quotient.sound ⟨f, hmark⟩
      _ = y := Quotient.out_eq' y
  have hfin : Finite (MarkedClass n P) := Finite.of_injective code hinj
  refine ⟨hfin, ?_⟩
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_prod] at hc
  have e1 : Nat.card (Fin n → Fin n → Fin n) = (n ^ n) ^ n := by
    simp [Nat.card_fun]
  have e2 : Nat.card ((j : J) → P j → Fin n) = ∏ j, n ^ Nat.card (P j) := by
    rw [Nat.card_pi]
    apply Finset.prod_congr rfl
    intro j _
    simp [Nat.card_fun]
  have hnn' : n ≤ r + 1 := (Nat.le_mul_self n).trans hnn
  have hpow : n ^ n ≤ 2 ^ (r + 1) := by
    calc n ^ n ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
      _ = 2 ^ (n * n) := (pow_mul 2 n n).symm
      _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by decide) hnn
  have hT : (n ^ n) ^ n ≤ 2 ^ ((r + 1) * (r + 1)) := by
    calc (n ^ n) ^ n ≤ (2 ^ (r + 1)) ^ n := Nat.pow_le_pow_left hpow n
      _ = 2 ^ ((r + 1) * n) := (pow_mul 2 (r + 1) n).symm
      _ ≤ 2 ^ ((r + 1) * (r + 1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hnn')
  have hM : ∏ j : J, n ^ Nat.card (P j) ≤ 2 ^ ((r + 1) * r) := by
    calc ∏ j : J, n ^ Nat.card (P j) ≤ ∏ _j : J, n ^ n :=
          Finset.prod_le_prod' (fun j _ => Nat.pow_le_pow_right hn (hP j))
      _ = (n ^ n) ^ Fintype.card J := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ (2 ^ (r + 1)) ^ Fintype.card J := Nat.pow_le_pow_left hpow _
      _ ≤ (2 ^ (r + 1)) ^ r := Nat.pow_le_pow_right (Nat.two_pow_pos _) number
      _ = 2 ^ ((r + 1) * r) := (pow_mul 2 (r + 1) r).symm
  calc Nat.card (MarkedClass n P)
      ≤ Nat.card (Fin n → Fin n → Fin n) * Nat.card ((j : J) → P j → Fin n) := hc
    _ = (n ^ n) ^ n * ∏ j : J, n ^ Nat.card (P j) := by rw [e1, e2]
    _ ≤ 2 ^ ((r + 1) * (r + 1)) * 2 ^ ((r + 1) * r) := Nat.mul_le_mul hT hM
    _ = 2 ^ ((r + 1) * (r + 1) + (r + 1) * r) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 * (r + 1) ^ 2) := Nat.pow_le_pow_right (by decide) (by nlinarith)



set_option maxHeartbeats 2000000 in
/-- Strong induction on the marked group order for all finite groups, peeling
minimal elementary abelian normal subgroups down to the radical-free base case. -/
theorem marked_profile_recursive_bound_S (K : ℕ)
    {J : Type} [Fintype J] [DecidableEq J]
    (prime : J → ℕ) (pr : ∀ j, (prime j).Prime) (different : Function.Injective prime)
    (r : ℕ) (number : Fintype.card J ≤ r)
    (S : ∀ (n : ℕ) (P : J → FiniteGrp.{0}), Set (MarkedClass n P))
    (hclosed : ∀ (n : ℕ) (P : J → FiniteGrp.{0}) (x : MarkedClass n P), x ∈ S n P →
      ∀ (D : ChiefLabel n P) (pk : ChiefPacket prime x D),
        Quotient.mk (markedSetoid (n / D.k) D.models) pk.target ∈ S (n / D.k) D.models)
    (hRF : ∀ (n : ℕ) (P : J → FiniteGrp.{0}), PrescribedSylowSizes prime n P → n < 2 ^ r →
      Finite {x : MarkedClass n P // x ∈ S n P ∧ isRadicalFreeClass x} ∧
        Nat.card {x : MarkedClass n P // x ∈ S n P ∧ isRadicalFreeClass x} ≤ 2 ^ (K * (r + 1) ^ 2)) :
    ∀ n (P : J → FiniteGrp.{0}), PrescribedSylowSizes prime n P → n < 2^r →
      Finite {x : MarkedClass n P // x ∈ S n P} ∧
        Nat.card {x : MarkedClass n P // x ∈ S n P} ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P valid lt
    by_cases h1 : n=1
    · subst n
      obtain ⟨hf, hc⟩ := marked_classes_one P
      haveI := hf
      exact ⟨Subtype.finite, (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
        (hc.trans Nat.one_le_two_pow)⟩
    have big : 1 < n := by have := valid.positive; omega
    have hr : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      simp at lt
      omega
    have hlogn : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
    let X := MarkedClass n P
    let X_rf := {x : X // x ∈ S n P ∧ isRadicalFreeClass x}
    let X_ab := {x : X // x ∈ S n P ∧ ¬ isRadicalFreeClass x}
    obtain ⟨hfinRF, hcardRF⟩ := hRF n P valid lt
    let C := LabelCode n P
    let e := labelCodeEquiv n P
    have packets (x : X_ab) := exists_chief_packet prime pr different valid x.val x.property.2
    choose lab labPacket using packets
    let tag (x : X_ab) : C := e (lab x)
    let B (c : C) := {x : X_ab // tag x = c}
    let D (c : C) := e.symm c
    have data (c : C) (x : B c) : ChiefPacket prime x.val.val (D c) := by
      have eq : lab x.val = D c := by
        have h := congrArg e.symm x.property
        change e.symm (e (lab x.val)) = D c at h
        simpa only [Equiv.symm_apply_apply] using h
      exact eq ▸ (labPacket x.val).some
    have fibers (c : C) : Finite (B c) ∧ Nat.card (B c) ≤
        (n/(D c).k) * (D c).k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/(D c).k)) := by
      by_cases inhabited : Nonempty (B c)
      swap
      · let empty : IsEmpty (B c) := ⟨fun x => inhabited ⟨x⟩⟩
        exact ⟨inferInstance, by rw [Nat.card_eq_zero.mpr (.inl empty)]; exact Nat.zero_le _⟩
      let sample := Classical.choice inhabited
      have smaller : n/(D c).k < n := Nat.div_lt_self valid.positive (D c).k_gt
      have sub := ih _ smaller _ (data c sample).target_valid (smaller.trans lt)
      let Y := {y : MarkedClass (n/(D c).k) (D c).models // y ∈ S (n/(D c).k) (D c).models}
      let _ : Finite Y := sub.1
      let _ : Fintype Y := Fintype.ofFinite Y
      let qtag (x : B c) : Y := ⟨Quotient.mk _ (data c x).target,
        hclosed n P x.val.val x.val.property.1 (D c) (data c x)⟩
      have qfib (y : Y) : Finite {x : B c // qtag x=y} ∧
          Nat.card {x : B c // qtag x=y} ≤ (n/(D c).k) * (D c).k^(3*r) := by
        exact marked_packet_fiber_bound prime pr different valid lt number (D c)
          (fun z : {x : B c // qtag x=y} => z.val.val.val)
          (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.ext h)))
          (fun z => data c z.val) y.val (fun z => congrArg Subtype.val z.property)
      have counts := count_by_fibers qtag (fun y => (qfib y).1)
      refine ⟨counts.1, ?_⟩
      calc
        _ = ∑ y : Y, Nat.card {x : B c // qtag x=y} := counts.2
        _ ≤ ∑ _y : Y, (n/(D c).k) * (D c).k^(3*r) := Finset.sum_le_sum (fun y _ => (qfib y).2)
        _ = ((n/(D c).k) * (D c).k^(3*r)) * Nat.card Y := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
          simp [mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ sub.2
    let _ (j : J) (k : ChiefSize n) : Finite (KernelLabel P j k.val.val) :=
      (kernelLabel_finite_card P j k.val.val).1
    let _ (j : J) (k : ChiefSize n) : Fintype (KernelLabel P j k.val.val) := Fintype.ofFinite _
    let _ : Fintype C := inferInstanceAs (Fintype ((j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val)))
    have total := count_by_fibers tag (fun c => (fibers c).1)
    have block (j : J) (z : ChiefSize n) :
        2 * ((∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩)) * 2^(2*r)) ≤
          2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
      let k := z.val.val
      have k_gt : 1 < k := z.property
      have k_le : k ≤ n := Nat.le_of_lt_succ z.val.isLt
      have pcard : Nat.card (P j) ≤ 2^r := by
        rw [valid.size]
        exact (Nat.le_of_dvd valid.positive (Nat.ordProj_dvd n _)).trans lt.le
      have nK : Nat.card (KernelLabel P j k) ≤ 2^(Nat.log 2 k*r) := by
        calc
          _ ≤ Nat.card (P j)^Nat.log 2 k := (kernelLabel_finite_card P j k).2
          _ ≤ (2^r)^Nat.log 2 k := Nat.pow_le_pow_left pcard _
          _ = _ := by rw [← pow_mul, mul_comm r]
      have sumK : (∑ K : KernelLabel P j k, Nat.card (B ⟨j,z,K⟩)) ≤
          2^(Nat.log 2 k*r) * ((n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k))) := by
        calc
          _ ≤ ∑ _K : KernelLabel P j k, (n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k)) :=
            Finset.sum_le_sum (fun K _ => (fibers ⟨j,z,K⟩).2)
          _ = Nat.card (KernelLabel P j k) * ((n/k) * k^(3*r) * 2^(K*(r+1)^2 + 12*r*Nat.log 2 (n/k))) := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
            rfl
          _ ≤ _ := Nat.mul_le_mul_right _ nK
      exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ sumK)).trans
        (block_cost_exponent_rf K hr k_gt k_le lt.le)
    have hcodes : Nat.card X_ab = ∑ j : J, ∑ z : ChiefSize n,
        ∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩) := by
      rw [total.2]
      change (∑ c : (j : J) × ((k : ChiefSize n) × KernelLabel P j k.val.val), Nat.card (B c)) = _
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_sigma]
    have hsz : Fintype.card (ChiefSize n) ≤ 2^r := by
      have h := Fintype.card_subtype_le (fun k : Fin (n+1) => 1 < k.val)
      exact h.trans (by simpa using lt)
    have nout : Fintype.card J * Fintype.card (ChiefSize n) ≤ 2^(2*r) := by
      calc
        _ ≤ 2^r * 2^r := Nat.mul_le_mul (number.trans r.lt_two_pow_self.le) hsz
        _ = _ := by rw [← pow_add, two_mul]
    have hmul_ab : 2 * Nat.card X_ab * 2^(2*r) ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) * 2^(2*r) := by
      rw [hcodes, Finset.mul_sum, Finset.sum_mul]
      calc
        _ = ∑ j : J, ∑ z : ChiefSize n,
              2 * ((∑ K : KernelLabel P j z.val.val, Nat.card (B ⟨j,z,K⟩)) * 2^(2*r)) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z _
          ring
        _ ≤ ∑ _j : J, ∑ _z : ChiefSize n, 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro z _
          exact block j z
        _ = 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) * (Fintype.card J * Fintype.card (ChiefSize n)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
          ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ nout
    have hcardAB : 2 * Nat.card X_ab ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) :=
      Nat.le_of_mul_le_mul_right hmul_ab (Nat.two_pow_pos _)
    have hcardRF2 : 2 * Nat.card X_rf ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
      calc
        2 * Nat.card X_rf ≤ 2 * 2^(K*(r+1)^2) := Nat.mul_le_mul_left 2 hcardRF
        _ = 2^(K*(r+1)^2 + 1) := (pow_succ' 2 (K*(r+1)^2)).symm
        _ ≤ 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
          apply Nat.pow_le_pow_right (by decide)
          have h1 : 1 ≤ r * Nat.log 2 n := Nat.mul_pos hr hlogn
          nlinarith only [h1]
    let XS := {x : X // x ∈ S n P}
    let eSplit : XS ≃ X_rf ⊕ X_ab :=
      { toFun := fun x => if h : isRadicalFreeClass x.val then Sum.inl ⟨x.val, x.property, h⟩
          else Sum.inr ⟨x.val, x.property, h⟩
        invFun := fun s => s.elim (fun u => ⟨u.val, u.property.1⟩) (fun u => ⟨u.val, u.property.1⟩)
        left_inv := fun x => by dsimp; split <;> rfl
        right_inv := by
          rintro (⟨x, hS, h⟩ | ⟨x, hS, h⟩)
          · simp [h]
          · simp [h] }
    let _ : Finite X_rf := hfinRF
    let _ : Finite X_ab := total.1
    refine ⟨Finite.of_equiv _ eSplit.symm, ?_⟩
    have hcardSplit : Nat.card XS = Nat.card X_rf + Nat.card X_ab :=
      (Nat.card_congr eSplit).trans Nat.card_sum
    have h2 : 2 * Nat.card XS ≤ 2 * 2^(K*(r+1)^2 + 12*r*Nat.log 2 n) := by
      rw [hcardSplit, Nat.mul_add]
      nlinarith only [hcardRF2, hcardAB]
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)




theorem commutator_lt_of_isSolvable_sub {G : Type*} [Group G] (R : Subgroup G)
    [Group.IsSolvable R] (hR : R ≠ ⊥) : ⁅R, R⁆ < R := by
  rw [← Subgroup.nontrivial_iff_ne_bot] at hR
  rw [← R.range_subtype, MonoidHom.range_eq_map, ← Subgroup.map_commutator,
    Subgroup.map_subtype_lt_map_subtype]
  exact Group.IsSolvable.commutator_lt_top_of_nontrivial R

theorem eq_bot_of_radicalFree_solvable_normal {G : Type*} [Group G] [Finite G]
    (hRF : RadicalFree G) : ∀ R : Subgroup G, R.Normal → Group.IsSolvable R → R = ⊥ := by
  intro R
  induction R using WellFoundedLT.induction with
  | _ R ih =>
    intro hRn hRs
    by_contra hne
    have hlt : ⁅R, R⁆ < R := commutator_lt_of_isSolvable_sub R hne
    haveI : (⁅R, R⁆).Normal := Subgroup.commutator_normal R R
    haveI : Group.IsSolvable (⁅R, R⁆ : Subgroup G) :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hlt.le : Function.Injective
        (Subgroup.inclusion hlt.le))
    have hbot : ⁅R, R⁆ = ⊥ := ih _ hlt inferInstance inferInstance
    have habel : IsMulCommutative R := by
      refine ⟨⟨fun a b => ?_⟩⟩
      have hmem : ⁅(a : G), (b : G)⁆ ∈ ⁅R, R⁆ := Subgroup.commutator_mem_commutator a.2 b.2
      rw [hbot, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hmem
      exact Subtype.ext hmem
    exact hne (hRF R hRn habel)

/-- The family of groups with a solvable normal subgroup of index at most `√(m+1)`. -/
def QgSolv (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧ R.index * R.index ≤ m + 1

theorem QgSolv_map (m : ℕ) (G H : FiniteGrp.{0}) (π : G →* H) (hs : Function.Surjective π) :
    QgSolv m G → QgSolv m H := by
  rintro ⟨R, hRn, hRs, hidx⟩
  refine ⟨R.map π, hRn.map π hs, ?_, ?_⟩
  · exact Group.isSolvable_of_surjective (f := π.subgroupMap R) (π.subgroupMap_surjective R)
  · have hd : (R.map π).index ∣ R.index := Subgroup.index_map_dvd R hs
    have hpos : 0 < R.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hle : (R.map π).index ≤ R.index := Nat.le_of_dvd hpos hd
    exact (Nat.mul_le_mul hle hle).trans hidx

theorem QgSolv_iso (m : ℕ) (G H : FiniteGrp.{0}) (e : G ≃* H) : QgSolv m G ↔ QgSolv m H :=
  ⟨QgSolv_map m G H e.toMonoidHom e.surjective,
    QgSolv_map m H G e.symm.toMonoidHom e.symm.surjective⟩


end Erdos1160ChiefSeries

namespace Erdos1160ChiefSeries

theorem radicalFree_Q_count {J : Type} [Fintype J] (prime : J → ℕ) (m : ℕ)
    (number : Fintype.card J ≤ m) (n : ℕ) (P : J → FiniteGrp.{0})
    (valid : PrescribedSylowSizes prime n P) :
    Finite {x : MarkedClass n P // x ∈ QSet (QgSolv m) (QgSolv_iso m) n P ∧ isRadicalFreeClass x} ∧
      Nat.card {x : MarkedClass n P // x ∈ QSet (QgSolv m) (QgSolv_iso m) n P ∧
        isRadicalFreeClass x} ≤ 2 ^ (2 * (m + 1) ^ 2) := by
  classical
  have hP : ∀ j, Nat.card (P j) ≤ n := by
    intro j
    rw [valid.size j]
    exact Nat.ordProj_le _ valid.positive.ne'
  by_cases hnn : n * n ≤ m + 1
  · obtain ⟨hf, hc⟩ := marked_class_count_small (P := P) (r := m) valid.positive hP hnn number
    haveI := hf
    exact ⟨Subtype.finite, (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc⟩
  · have hemp : IsEmpty {x : MarkedClass n P // x ∈ QSet (QgSolv m) (QgSolv_iso m) n P ∧
        isRadicalFreeClass x} := by
      refine ⟨fun ⟨x, hxQ, hxr⟩ => ?_⟩
      have hRF : RadicalFree (Quotient.out x : Marked n P).group := by
        have hx := hxr
        rw [← Quotient.out_eq' x] at hx
        exact hx
      have hQ : QgSolv m (Quotient.out x : Marked n P).group := by
        have hx := hxQ
        rw [← Quotient.out_eq' x] at hx
        exact hx
      obtain ⟨R, hRn, hRs, hidx⟩ := hQ
      have hR : R = ⊥ := eq_bot_of_radicalFree_solvable_normal hRF R hRn hRs
      rw [hR, Subgroup.index_bot, (Quotient.out x : Marked n P).size] at hidx
      exact hnn hidx
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    exact ⟨inferInstance, Nat.zero_le _⟩

theorem family_bound_of_marked_fibers (E : ℕ) {n r : ℕ} (F : Set IsoClass)
    (Qm : ∀ p : Profile n, Set (MarkedClass n (fun i => representative (p i))))
    (cover : F ⊆ Set.range
      (fun z : (p : Profile n) × {x // x ∈ Qm p} => forgetMarked z.2.val))
    (bound : ∀ p : Profile n, Finite {x // x ∈ Qm p} ∧
      Nat.card {x // x ∈ Qm p} ≤ 2^(E*(r+1)^2)) :
    F.ncard ≤ (∏ p ∈ n.primeFactors, g (p^n.factorization p)) * 2^(E*(r+1)^2) := by
  classical
  let _ (p : n.primeFactors) : Finite (orderClasses ((p : ℕ)^n.factorization p)) :=
    (orderClasses_finite _).to_subtype
  let _ : Finite (Profile n) := inferInstanceAs (Finite (∀ p : n.primeFactors, orderClasses _))
  let _ := Fintype.ofFinite (Profile n)
  let _ (p : Profile n) : Finite {x // x ∈ Qm p} := (bound p).1
  let T := (p : Profile n) × {x // x ∈ Qm p}
  let realize (z : T) := forgetMarked z.2.val
  calc
    F.ncard ≤ (Set.range realize).ncard := Set.ncard_le_ncard cover (Set.finite_range _)
    _ ≤ Nat.card T := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ p : Profile n, Nat.card {x // x ∈ Qm p} := Nat.card_sigma
    _ ≤ ∑ _p : Profile n, 2^(E*(r+1)^2) := Finset.sum_le_sum fun p _ => (bound p).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card,
        profile_card]

end Erdos1160ChiefSeries

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R2.H1 := by
  classical
  refine ⟨2 + 12, fun n m hnpos hlt => ?_⟩
  let F : Set Erdos1160ChiefSeries.IsoClass := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧ R.index * R.index ≤ m + 1}
  have hbound : F.ncard ≤ (∏ p ∈ n.primeFactors, g (p ^ n.factorization p)) *
      2 ^ ((2 + 12) * (m + 1) ^ 2) := by
    refine Erdos1160ChiefSeries.family_bound_of_marked_fibers (2 + 12) (r := m) F
      (fun p => Erdos1160ChiefSeries.QSet (Erdos1160ChiefSeries.QgSolv m)
        (Erdos1160ChiefSeries.QgSolv_iso m) n (fun i => Erdos1160ChiefSeries.representative (p i)))
      ?_ ?_
    · -- cover
      rintro c ⟨G, ⟨hG, _, hQG⟩, rfl⟩
      obtain ⟨⟨p, x⟩, hx⟩ := Erdos1160ChiefSeries.profile_cover n ⟨G, hG, rfl⟩
      have hxm : Quotient.mk _ (Quotient.out x) = x := Quotient.out_eq' x
      have hcls : Erdos1160ChiefSeries.cls
          (Quotient.out x : Erdos1160ChiefSeries.Marked n _).group =
          Erdos1160ChiefSeries.cls G := by
        have h := hx
        rw [← hxm] at h
        exact h
      have key : Erdos1160ChiefSeries.QgSolv m
          (Quotient.out x : Erdos1160ChiefSeries.Marked n _).group :=
        (Erdos1160ChiefSeries.QgSolv_iso m _ _ (Erdos1160ChiefSeries.classMulEquiv hcls)).mpr hQG
      refine ⟨⟨p, ⟨x, ?_⟩⟩, hx⟩
      exact hxm ▸ (Erdos1160ChiefSeries.mem_QSet_mk (Erdos1160ChiefSeries.QgSolv m)
        (Erdos1160ChiefSeries.QgSolv_iso m) (Quotient.out x)).mpr key
    · intro profile
      let P (j : n.primeFactors) := Erdos1160ChiefSeries.representative (profile j)
      have valid : Erdos1160ChiefSeries.PrescribedSylowSizes (Subtype.val : n.primeFactors → ℕ) n P :=
        { positive := hnpos
          size := fun j => Erdos1160ChiefSeries.representative_card (profile j)
          cover := fun p hp dv => ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hp, dv, hnpos.ne'⟩⟩, rfl⟩ }
      have number : Fintype.card n.primeFactors ≤ m :=
        Erdos1160ChiefSeries.prime_indices_bound hnpos hlt
      obtain ⟨fin, h⟩ := Erdos1160ChiefSeries.marked_profile_recursive_bound_S 2
        (Subtype.val : n.primeFactors → ℕ) (fun j => Nat.prime_of_mem_primeFactors j.property)
        Subtype.val_injective m number
        (fun n' P' => Erdos1160ChiefSeries.QSet (Erdos1160ChiefSeries.QgSolv m)
          (Erdos1160ChiefSeries.QgSolv_iso m) n' P')
        (fun n' P' x hx D pk => Erdos1160ChiefSeries.QSet_closed (Erdos1160ChiefSeries.QgSolv m)
          (Erdos1160ChiefSeries.QgSolv_iso m) (Erdos1160ChiefSeries.QgSolv_map m)
          (Subtype.val : n.primeFactors → ℕ) x hx D pk)
        (fun n' P' valid' _ => Erdos1160ChiefSeries.radicalFree_Q_count
          (Subtype.val : n.primeFactors → ℕ) m number n' P' valid')
        n P valid hlt
      refine ⟨fin, h.trans (Nat.pow_le_pow_right (by decide) ?_)⟩
      have lm : Nat.log 2 n ≤ m := (Nat.log_lt_of_lt_pow hnpos.ne' hlt).le
      have hmul : 12 * m * Nat.log 2 n ≤ 12 * m * m := Nat.mul_le_mul_left (12 * m) lm
      nlinarith only [hmul]
  exact hbound.trans_eq (Nat.mul_comm _ _)
