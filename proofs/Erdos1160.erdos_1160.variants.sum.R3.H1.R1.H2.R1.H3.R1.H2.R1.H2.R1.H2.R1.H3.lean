import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H3`:
Assuming the `p`-group automorphism tuple bound (`H2`), we prove Pyber's prescribed-Sylow
enumeration bound for `(μ(n) + 1)`-generated finite solvable groups of order `n` admitting a
self-centralizing normal nilpotent subgroup `F`.
-/

open scoped BigOperators Pointwise
open Finset Erdos1160 CategoryTheory

namespace OMA.SolvableNilpotentAssembly

section Cohomology

variable {Q M : Type*} [Group Q] [AddCommGroup M] [DistribMulAction Q M]

private def d₁ (b : Q → Q → M) (x y z : Q) : M := b y z - b x z + b x y

private def d₂ (c : Q → Q → Q → M) (w x y z : Q) : M :=
  c x y z - c w y z + c w x z - c w x y

private theorem extend_primitive (P : Subgroup Q) (c : Q → Q → Q → M)
    (equiv_c : ∀ g x y z, c (g * x) (g * y) (g * z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g * x) (g * y) = (g : Q) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : Q → Q → M,
      (∀ (g : P) (x y : Q), B (g * x) (g * y) = (g : Q) • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let r (x : Q) : P := ⟨x * (QuotientGroup.mk x⁻¹ : Q ⧸ P).out, by
    have h := (QuotientGroup.out_eq' (QuotientGroup.mk x⁻¹ : Q ⧸ P)).symm
    simpa only [inv_inv] using QuotientGroup.eq.mp h⟩
  have equiv_r (g : P) (x : Q) : r ((g : Q) * x) = g * r x := by
    apply Subtype.ext
    have hq : (QuotientGroup.mk ((g : Q) * x)⁻¹ : Q ⧸ P) = QuotientGroup.mk x⁻¹ := by
      apply QuotientGroup.eq.mpr
      simp [mul_assoc, g.property]
    change ((g : Q) * x) * (QuotientGroup.mk ((g : Q) * x)⁻¹ : Q ⧸ P).out =
      (g : Q) * (x * (QuotientGroup.mk x⁻¹ : Q ⧸ P).out)
    rw [hq, mul_assoc]
  let B (x y : Q) := b (r x) (r y) + c (r x) x y - c (r x) (r y) y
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

private theorem average_primitive (P : Subgroup Q) [Fintype (Q ⧸ P)] (c : Q → Q → Q → M)
    (equiv_c : ∀ g x y z, c (g * x) (g * y) (g * z) = g • c x y z)
    (b : Q → Q → M)
    (equiv_b : ∀ (g : P) (x y : Q), b (g * x) (g * y) = (g : Q) • b x y)
    (primitive : ∀ x y z, d₁ b x y z = c x y z) :
    ∃ B : Q → Q → M,
      (∀ (g x y : Q), B (g * x) (g * y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = Fintype.card (Q ⧸ P) • c x y z) := by
  classical
  let t (g x y : Q) := g • b (g⁻¹ * x) (g⁻¹ * y)
  let f (q : Q ⧸ P) (x y : Q) := t q.out x y
  have ht (g h x y : Q) : t (g * h) (g * x) (g * y) = g • t h x y := by
    simp [t, mul_smul, mul_assoc]
  have hf (g x y : Q) : f (QuotientGroup.mk g) x y = t g x y := by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (s := P) g
    change t (QuotientGroup.mk g : Q ⧸ P).out x y = _
    rw [hh]
    simp only [t, mul_inv_rev, mul_assoc, mul_smul]
    exact congrArg (g • ·) (by
      have h' := equiv_b h⁻¹ (g⁻¹ * x) (g⁻¹ * y)
      change b ((h : Q)⁻¹ * (g⁻¹ * x)) ((h : Q)⁻¹ * (g⁻¹ * y)) =
        (h : Q)⁻¹ • b (g⁻¹ * x) (g⁻¹ * y) at h'
      rw [h']
      simp)
  let B (x y : Q) := ∑ q : Q ⧸ P, f q x y
  refine ⟨B, ?_, ?_⟩
  · intro g x y
    have transport (q : Q ⧸ P) : f (g • q) (g * x) (g * y) = g • f q x y := by
      induction q using Quotient.inductionOn' with
      | _ h =>
        change f (QuotientGroup.mk (g * h)) (g * x) (g * y) = g • f (QuotientGroup.mk h) x y
        rw [hf, hf, ht]
    calc
      B (g * x) (g * y) = ∑ q : Q ⧸ P, f (g • q) (g * x) (g * y) :=
        (Equiv.sum_comp (MulAction.toPerm g : (Q ⧸ P) ≃ (Q ⧸ P))
          (fun q => f q (g * x) (g * y))).symm
      _ = g • B x y := by simp only [transport, B, Finset.smul_sum]
  · intro x y z
    unfold d₁
    change (∑ q : Q ⧸ P, f q y z) - (∑ q : Q ⧸ P, f q x z) +
      (∑ q : Q ⧸ P, f q x y) = _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    have local_eq (q : Q ⧸ P) : f q y z - f q x z + f q x y = c x y z := by
      change t q.out y z - t q.out x z + t q.out x y = _
      simp only [t, ← smul_sub, ← smul_add]
      rw [← d₁, primitive, ← equiv_c]
      simp
    simp [local_eq]

private theorem primitive_of_restriction (P : Subgroup Q) [Fintype (Q ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (Q ⧸ P) • z))
    (c : Q → Q → Q → M)
    (equiv_c : ∀ g x y z, c (g * x) (g * y) (g * z) = g • c x y z)
    (closed : ∀ w x y z, d₂ c w x y z = 0)
    (b : P → P → M)
    (equiv_b : ∀ (g x y : P), b (g * x) (g * y) = (g : Q) • b x y)
    (primitive : ∀ x y z : P, d₁ b x y z = c x y z) :
    ∃ B : Q → Q → M,
      (∀ (g x y : Q), B (g * x) (g * y) = g • B x y) ∧
      (∀ x y z, d₁ B x y z = c x y z) := by
  classical
  let k := Fintype.card (Q ⧸ P)
  obtain ⟨B₀, eq₀, pr₀⟩ := extend_primitive P c equiv_c closed b equiv_b primitive
  obtain ⟨B, equiv_B, primitive_B⟩ := average_primitive P c equiv_c B₀ eq₀ pr₀
  have preimage (x y : Q) : ∃ m : M, k • m = B x y := index_invertible.2 (B x y)
  choose A hA using preimage
  refine ⟨A, ?_, ?_⟩
  · intro g x y
    apply index_invertible.1
    change k • A (g * x) (g * y) = k • (g • A x y)
    rw [hA, smul_comm k g, hA, equiv_B]
  · intro x y z
    apply index_invertible.1
    change k • (A y z - A x z + A x y) = k • c x y z
    rw [nsmul_add, nsmul_sub, hA, hA, hA]
    exact primitive_B x y z

theorem two_cocycles_equiv_of_restriction (P : Subgroup Q) [Fintype (Q ⧸ P)]
    (index_invertible : Function.Bijective (fun z : M => Fintype.card (Q ⧸ P) • z))
    (c₁ c₂ : Q → Q → M)
    (closed₁ : ∀ x y z, x • c₁ y z - c₁ (x * y) z + c₁ x (y * z) - c₁ x y = 0)
    (closed₂ : ∀ x y z, x • c₂ y z - c₂ (x * y) z + c₂ x (y * z) - c₂ x y = 0)
    (b : P → M)
    (same : ∀ x y : P, (x : Q) • b y - b (x * y) + b x = c₁ x y - c₂ x y) :
    ∃ B : Q → M, ∀ x y, x • B y - B (x * y) + B x = c₁ x y - c₂ x y := by
  let c (x y : Q) := c₁ x y - c₂ x y
  have cocycle : ∀ x y z, x • c y z - c (x * y) z + c x (y * z) - c x y = 0 := by
    intro x y z
    simp only [c, smul_sub]
    calc
      _ = (x • c₁ y z - c₁ (x * y) z + c₁ x (y * z) - c₁ x y) -
          (x • c₂ y z - c₂ (x * y) z + c₂ x (y * z) - c₂ x y) := by abel
      _ = 0 := by rw [closed₁, closed₂, sub_zero]
  let C (x y z : Q) := x • c (x⁻¹ * y) (y⁻¹ * z)
  let bP (x y : P) := (x : Q) • b (x⁻¹ * y)
  have equiv_C (g x y z : Q) : C (g * x) (g * y) (g * z) = g • C x y z := by
    simp [C, mul_assoc, mul_smul]
  have closed_C (w x y z : Q) : d₂ C w x y z = 0 := by
    have h := congrArg (w • ·) (cocycle (w⁻¹ * x) (x⁻¹ * y) (y⁻¹ * z))
    simpa [d₂, C, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  have equiv_bP (g x y : P) : bP (g * x) (g * y) = (g : Q) • bP x y := by
    simp [bP, Subgroup.coe_mul, mul_assoc, mul_smul]
  have primitive_bP (x y z : P) : d₁ bP x y z = C x y z := by
    have h := congrArg ((x : Q) • ·) (same (x⁻¹ * y) (y⁻¹ * z))
    simpa [d₁, C, c, bP, Subgroup.coe_mul, smul_sub, smul_add, ← mul_smul, mul_assoc] using h
  obtain ⟨B, equiv_B, hB⟩ := primitive_of_restriction P index_invertible C equiv_C closed_C
    bP equiv_bP primitive_bP
  refine ⟨B 1, fun x y => ?_⟩
  have h := hB 1 x (x * y)
  have hxy : B x (x * y) = x • B 1 y := by simpa using equiv_B x 1 y
  simpa [d₁, C, c, hxy] using h

omit [DistribMulAction Q M] in
def normalForm {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) (a : M × Q) : X :=
  S.inl (Multiplicative.ofAdd a.1) * σ a.2

omit [DistribMulAction Q M] in
theorem normalForm_bijective {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) : Function.Bijective (normalForm S σ) := by
  constructor
  · rintro ⟨a, g⟩ ⟨b, h⟩ eq
    have eq' := congrArg S.rightHom eq
    have hg : g = h := by simpa [normalForm] using eq'
    subst h
    have ab : S.inl (Multiplicative.ofAdd a) = S.inl (Multiplicative.ofAdd b) :=
      mul_right_cancel eq
    exact Prod.ext (congrArg Multiplicative.toAdd (S.inl_injective ab)) rfl
  · intro x
    have mem : x * (σ (S.rightHom x))⁻¹ ∈ S.inl.range := by
      simp [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    obtain ⟨a, ha⟩ := mem
    exact ⟨(a.toAdd, S.rightHom x), by simp [normalForm, ha]⟩

omit [DistribMulAction Q M] in
lemma exists_normalForm_eq_of_rightHom {X : Type*} [Group X]
    (S : GroupExtension (Multiplicative M) X Q) (σ : S.Section)
    (x : X) (q : Q) (hq : S.rightHom x = q) :
    ∃ d : M, x = normalForm S σ (d, q) := by
  obtain ⟨⟨d, q'⟩, hd⟩ := (normalForm_bijective S σ).2 x
  have hq' : q' = q := by
    have h := congrArg S.rightHom hd
    simpa [normalForm, hq] using h
  subst hq'
  exact ⟨d, hd.symm⟩

omit [DistribMulAction Q M] in
noncomputable def factorSet {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) (g h : Q) : M :=
  (Classical.choose (σ.mul_mul_mul_inv_mem_range_inl g h)).toAdd

omit [DistribMulAction Q M] in
theorem factorSet_spec {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section) (g h : Q) :
    S.inl (Multiplicative.ofAdd (factorSet S σ g h)) * σ (g * h) = σ g * σ h := by
  have h₀ := Classical.choose_spec (σ.mul_mul_mul_inv_mem_range_inl g h)
  change S.inl (Multiplicative.ofAdd (factorSet S σ g h)) = _ at h₀
  simp [h₀]

theorem normalForm_mul {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section)
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (a b : M) (g h : Q) :
    normalForm S σ (a, g) * normalForm S σ (b, h) =
      normalForm S σ (a + g • b + factorSet S σ g h, g * h) := by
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

theorem factorSet_cocycle {X : Type*} [Group X] (S : GroupExtension (Multiplicative M) X Q)
    (σ : S.Section)
    (action : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g) (x y z : Q) :
    x • factorSet S σ y z - factorSet S σ (x * y) z +
      factorSet S σ x (y * z) - factorSet S σ x y = 0 := by
  have eq := mul_assoc (normalForm S σ (0, x)) (normalForm S σ (0, y)) (normalForm S σ (0, z))
  simp only [normalForm_mul S σ action, smul_zero, zero_add, add_zero] at eq
  have h := congrArg Prod.fst ((normalForm_bijective S σ).1 eq)
  calc
    _ = (x • factorSet S σ y z + factorSet S σ x (y * z)) -
        (factorSet S σ x y + factorSet S σ (x * y) z) := by abel
    _ = 0 := sub_eq_zero.mpr h.symm

theorem mulEquiv_of_global_coboundary {X Y : Type*} [Group X] [Group Y]
    (S : GroupExtension (Multiplicative M) X Q) (σ : S.Section)
    (T : GroupExtension (Multiplicative M) Y Q) (τ : T.Section)
    (actionS : ∀ g a, σ g * S.inl (Multiplicative.ofAdd a) =
      S.inl (Multiplicative.ofAdd (g • a)) * σ g)
    (actionT : ∀ g a, τ g * T.inl (Multiplicative.ofAdd a) =
      T.inl (Multiplicative.ofAdd (g • a)) * τ g)
    (B : Q → M)
    (hB : ∀ g h, g • B h - B (g * h) + B g = factorSet S σ g h - factorSet T τ g h) :
    Nonempty (X ≃* Y) := by
  let coordX := (Equiv.ofBijective (normalForm S σ) (normalForm_bijective S σ)).symm
  let coordY := (Equiv.ofBijective (normalForm T τ) (normalForm_bijective T τ)).symm
  have mulX : ∀ x y : X, coordX (x * y) =
      ((coordX x).1 + (coordX x).2 • (coordX y).1 + factorSet S σ (coordX x).2 (coordX y).2,
        (coordX x).2 * (coordX y).2) := by
    intro x y
    apply coordX.symm.injective
    rw [Equiv.symm_apply_apply]
    change x * y = normalForm S σ _
    rw [← normalForm_mul S σ actionS]
    exact congrArg₂ (· * ·) (coordX.symm_apply_apply x).symm (coordX.symm_apply_apply y).symm
  have mulY : ∀ x y : Y, coordY (x * y) =
      ((coordY x).1 + (coordY x).2 • (coordY y).1 + factorSet T τ (coordY x).2 (coordY y).2,
        (coordY x).2 * (coordY y).2) := by
    intro x y
    apply coordY.symm.injective
    rw [Equiv.symm_apply_apply]
    change x * y = normalForm T τ _
    rw [← normalForm_mul T τ actionT]
    exact congrArg₂ (· * ·) (coordY.symm_apply_apply x).symm (coordY.symm_apply_apply y).symm
  let shift : (M × Q) ≃ (M × Q) :=
    { toFun := fun x => (x.1 + B x.2, x.2)
      invFun := fun x => (x.1 - B x.2, x.2)
      left_inv := fun ⟨_, _⟩ => by simp
      right_inv := fun ⟨_, _⟩ => by simp }
  let e := coordX.trans (shift.trans coordY.symm)
  refine ⟨{ toEquiv := e, map_mul' := ?_ }⟩
  intro x y
  apply coordY.injective
  change coordY (e (x * y)) = coordY (e x * e y)
  rw [mulY]
  simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply, mulX, shift, Equiv.coe_fn_mk]
  congr 1
  rw [smul_add]
  have h := hB (coordX x).2 (coordX y).2
  have hc : factorSet S σ (coordX x).2 (coordX y).2 =
      (coordX x).2 • B (coordX y).2 - B ((coordX x).2 * (coordX y).2) +
        B (coordX x).2 + factorSet T τ (coordX x).2 (coordX y).2 := by
    rw [h, sub_add_cancel]
  rw [hc]
  abel

end Cohomology

/-- Multiplication by `k` on a finite additive group `M` is bijective when `Coprime k |M|`. -/
lemma coprime_nsmul_bijective {M : Type*} [AddCommGroup M] [Finite M] {k : ℕ}
    (hcop : Nat.Coprime k (Nat.card M)) :
    Function.Bijective (fun z : M => k • z) := by
  let _ : Fintype M := Fintype.ofFinite M
  refine Finite.injective_iff_bijective.mp ?_
  intro z₁ z₂ heq
  have heq' : k • z₁ = k • z₂ := heq
  let d : M := z₁ - z₂
  have hd0 : k • d = 0 := by
    dsimp [d]
    rw [nsmul_sub, heq', sub_self]
  let u : Multiplicative M := Multiplicative.ofAdd d
  have hpow : u ^ k = 1 := by
    change Multiplicative.ofAdd (k • d) = Multiplicative.ofAdd 0
    rw [hd0]
  have hdvd_k : orderOf u ∣ k := orderOf_dvd_of_pow_eq_one hpow
  have hdvd_card : orderOf u ∣ Nat.card M := by
    have h := orderOf_dvd_natCard u
    rwa [Nat.card_congr Multiplicative.toAdd] at h
  have hdvd1 : orderOf u ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_k hdvd_card
  have hu1 : u = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd1)
  have hd_zero : d = 0 := congrArg Multiplicative.toAdd hu1
  exact sub_eq_zero.mp hd_zero

lemma subgroup_map_closure {G H : Type*} [Group G] [Group H] (f : G →* H) (s : Set G) :
    (Subgroup.closure s).map f = Subgroup.closure (f '' s) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure ⟨x, hx, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, Subgroup.subset_closure hx, rfl⟩

lemma subgroup_map_top {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (⊤ : Subgroup G).map f = f.range :=
  (MonoidHom.range_eq_map f).symm

lemma prod_pow_univ {ι : Type*} [Fintype ι] (f : ι → ℕ) (k : ℕ) :
    (∏ i : ι, f i ^ k) = (∏ i : ι, f i) ^ k :=
  Finset.prod_pow Finset.univ k f

lemma card_le_mul_of_fiber_le {α β : Type*} [Finite α] [Finite β] (f : α → β) (B : ℕ)
    (hf : ∀ b : β, Nat.card {a : α // f a = b} ≤ B) :
    Nat.card α ≤ Nat.card β * B := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let _ : ∀ b : β, Finite {a : α // f a = b} := fun _ =>
    Finite.of_injective Subtype.val Subtype.val_injective
  let iso : α ≃ Σ b : β, {a : α // f a = b} :=
    { toFun := fun a => ⟨f a, a, rfl⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, rfl⟩ => rfl }
  calc Nat.card α
      = ∑ b : β, Nat.card {a : α // f a = b} := (Nat.card_congr iso).trans Nat.card_sigma
    _ ≤ ∑ _b : β, B := Finset.sum_le_sum fun b _ => hf b
    _ = Nat.card β * B := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]

lemma exists_gen_prime_pow_aux {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime) :
    ∀ (b : ℕ) (K : Subgroup P), K.index ∣ p ^ b → ∀ m : ℕ, b ≤ m →
      ∃ gen : Fin m → P, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro b
  induction b with
  | zero =>
    intro K hK m _
    have hK1 : K.index = 1 := Nat.dvd_one.mp (by simpa using hK)
    have hKt : K = ⊤ := Subgroup.index_eq_one.mp hK1
    exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
  | succ b ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      set K' : Subgroup P := K ⊔ Subgroup.zpowers x
      have hmul : K.relIndex K' * K'.index = K.index := Subgroup.relIndex_mul_index le_sup_left
      have hrel_ne1 : K.relIndex K' ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro hle
        exact hx (hle (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      let q := (K.relIndex K').minFac
      have hq : q.Prime := Nat.minFac_prime hrel_ne1
      have hq_dvd_pb : q ∣ p ^ (b + 1) :=
        (Nat.minFac_dvd _).trans ((Dvd.intro K'.index hmul).trans hK)
      have hqp : q = p :=
        (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hq_dvd_pb) |>.resolve_left hq.ne_one
      obtain ⟨d, hd⟩ : p ∣ K.relIndex K' := hqp ▸ Nat.minFac_dvd _
      have hdvd' : K'.index ∣ p ^ b := by
        have h1 : p * (d * K'.index) ∣ p * p ^ b := by
          have heq1 : p * (d * K'.index) = K.index := by
            calc p * (d * K'.index) = (p * d) * K'.index := (mul_assoc p d _).symm
              _ = K.relIndex K' * K'.index := by rw [← hd]
              _ = K.index := hmul
          rw [heq1, ← pow_succ' p b]
          exact hK
        exact (Dvd.intro_left d rfl).trans (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih K' hdvd' m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.succ, rfl⟩

lemma exists_gen_prime_pow {P : Type*} [Group P] [Finite P] {p b m : ℕ} (hp : p.Prime)
    (hcard : Nat.card P = p ^ b) (hm : b ≤ m) :
    ∃ gen : Fin m → P, Subgroup.closure (Set.range gen) = ⊤ := by
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow_aux hp b (⊥ : Subgroup P)
    (by rw [Subgroup.index_bot, hcard]) m hm
  exact ⟨gen, by simpa using hgen⟩

/-- Every subgroup of `P` (where `|P| = p^e` and `e ≤ μ`) is generated by `μ` elements,
so `P` has at most `|P|^μ` normal subgroups. -/
lemma card_normal_subgroups_le {P : Type*} [Group P] [Finite P] {p e μ : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ^ e) (he : e ≤ μ) :
    Nat.card {K : Subgroup P // K.Normal} ≤ (Nat.card P) ^ μ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpP : IsPGroup p P := IsPGroup.of_card hP
  let T := {K : Subgroup P // K.Normal}
  have hex : ∀ K : T, ∃ v : Fin μ → P, Subgroup.closure (Set.range v) = K.1 := by
    intro K
    obtain ⟨f, hKf⟩ := (hpP.to_subgroup K.1).exists_card_eq
    have hfe : f ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hKf ▸ hP ▸ K.1.card_subgroup_dvd_card)
    obtain ⟨gen, hgen⟩ := exists_gen_prime_pow hp hKf (hfe.trans he)
    refine ⟨fun i => (gen i : P), ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (gen i).2
    · intro x hx
      have hx' : (⟨x, hx⟩ : K.1) ∈ (⊤ : Subgroup K.1) := Subgroup.mem_top _
      rw [← hgen] at hx'
      have hmap := Subgroup.mem_map_of_mem K.1.subtype hx'
      rw [subgroup_map_closure] at hmap
      refine Subgroup.closure_mono ?_ hmap
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
  choose code hcode using hex
  have hinj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    rw [← hcode A, ← hcode B, h]
  calc Nat.card T
      ≤ Nat.card (Fin μ → P) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card P) ^ μ := by simp [Nat.card_fun]

/-- Number of homomorphisms `H →* R` from a `p`-group `H` of order dividing `p^e` (`e ≤ μ`)
into a finite group `R` is at most `|R|^μ`. -/
lemma card_hom_from_pGroup_le {H R : Type*} [Group H] [Finite H] [Group R] [Finite R]
    {p e μ : ℕ} (hp : p.Prime) (hdvd : Nat.card H ∣ p ^ e) (he : e ≤ μ) :
    Nat.card (H →* R) ≤ (Nat.card R) ^ μ := by
  obtain ⟨f, hfe, hHf⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  obtain ⟨gen, hgen⟩ := exists_gen_prime_pow hp hHf (hfe.trans he)
  let code (φ : H →* R) (i : Fin μ) : R := φ (gen i)
  have hinj : Function.Injective code := by
    intro φ₁ φ₂ h
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  calc Nat.card (H →* R)
      ≤ Nat.card (Fin μ → R) := Nat.card_le_card_of_injective code hinj
    _ = (Nat.card R) ^ μ := by simp [Nat.card_fun]

/-- Surjective image of a subgroup of `p'`-index also has `p'`-index. -/
lemma not_dvd_index_map_of_surjective {G Q : Type*} [Group G] [Finite G] [Group Q] [Finite Q]
    {p : ℕ} (f : G →* Q) (hsurj : Function.Surjective f) (S : Subgroup G)
    (hidx : ¬ p ∣ S.index) :
    ¬ p ∣ (S.map f).index := by
  intro hdvd
  apply hidx
  have hle : S ≤ (S.map f).comap f := Subgroup.le_comap_map f S
  have hmul : S.relIndex ((S.map f).comap f) * ((S.map f).comap f).index = S.index :=
    Subgroup.relIndex_mul_index hle
  have hcomap_idx : ((S.map f).comap f).index = (S.map f).index :=
    Subgroup.index_comap_of_surjective (S.map f) hsurj
  rw [hcomap_idx] at hmul
  exact hdvd.trans ⟨S.relIndex ((S.map f).comap f), by rw [mul_comm]; exact hmul.symm⟩

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def cls (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def orderClasses (n : ℕ) : Set IsoClass := cls '' {G : FiniteGrp.{0} | Nat.card G = n}

lemma cls_eq_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) : cls X = cls Y :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

lemma orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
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
    exact
      { toEquiv := e
        map_mul' := fun a b =>
          (congrArg e (congrFun (congrFun t.property.choose_spec a) b)).trans
            (e.apply_symm_apply (e a * e b)) }
  exact (Set.finite_range c).subset cover

lemma g_one_eq_one : g 1 = 1 := by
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

/-- Transporting conjugation on a normal subgroup `N ≤ G` across an isomorphism `μ : K ≃* N`. -/
def conjViaIso {G K : Type*} [Group G] [Group K] (N : Subgroup G) [N.Normal]
    (μ : K ≃* N) : G →* MulAut K where
  toFun g := μ.trans (((@MulAut.conjNormal G _ N _) g).trans μ.symm)
  map_one' := by
    ext k
    change μ.symm ((@MulAut.conjNormal G _ N _) 1 (μ k)) = k
    rw [map_one]
    exact μ.symm_apply_apply k
  map_mul' g₁ g₂ := by
    ext k
    change μ.symm ((@MulAut.conjNormal G _ N _) (g₁ * g₂) (μ k)) =
      μ.symm ((@MulAut.conjNormal G _ N _) g₁
        (μ (μ.symm ((@MulAut.conjNormal G _ N _) g₂ (μ k)))))
    rw [μ.apply_symm_apply, map_mul]
    rfl

lemma conjViaIso_apply {G K : Type*} [Group G] [Group K] (N : Subgroup G) [N.Normal]
    (μ : K ≃* N) (g : G) (k : K) :
    (μ (conjViaIso N μ g k) : G) = g * (μ k : G) * g⁻¹ := by
  have h1 : conjViaIso N μ g k = μ.symm ((@MulAut.conjNormal G _ N _) g (μ k)) := rfl
  rw [h1, μ.apply_symm_apply]
  rfl

/-- Nilpotent normal Sylow decomposition inside a finite group `G` of order `n`. -/
lemma nilpotent_sylow_decomp {G : Type*} [Group G] [Finite G] {n : ℕ} (hG : Nat.card G = n)
    (F : Subgroup G) [_hFn : F.Normal] [hFnil : Group.IsNilpotent F] :
    ∃ N_G : ∀ _p : n.primeFactors, Subgroup G,
      (∀ p, N_G p ≤ F) ∧
      (∀ p, (N_G p).Normal) ∧
      (∀ p : n.primeFactors, IsPGroup (p : ℕ) (N_G p)) ∧
      (∀ (p : n.primeFactors) (Q : Subgroup F),
        IsPGroup (p : ℕ) Q → Q.map F.subtype ≤ N_G p) ∧
      (⨆ p : n.primeFactors, N_G p) = F ∧
      (∀ p q : n.primeFactors, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x) := by
  classical
  let J := n.primeFactors
  have hnorm_cond : NormalizerCondition F := Group.normalizerCondition_of_isNilpotent
  let sylF (p : J) : Sylow (p : ℕ) F := by
    haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact default
  have hsyl_norm : ∀ p : J, (sylF p : Subgroup F).Normal := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact Sylow.normal_of_normalizerCondition hnorm_cond (sylF p)
  have hsyl_char : ∀ p : J, (sylF p : Subgroup F).Characteristic := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact Sylow.characteristic_of_normal (sylF p) (hsyl_norm p)
  let N_G (p : J) : Subgroup G := (sylF p : Subgroup F).map F.subtype
  have hN_le : ∀ p : J, N_G p ≤ F := by
    rintro p _ ⟨x, _, rfl⟩
    exact x.2
  have hN_norm : ∀ p : J, (N_G p).Normal := by
    intro p
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let φ : MulAut F := MulAut.conjNormal g
    have hmap : (sylF p : Subgroup F).map φ.toMonoidHom = (sylF p : Subgroup F) :=
      Subgroup.characteristic_iff_map_eq.mp (hsyl_char p) φ
    have hφy : φ y ∈ (sylF p : Subgroup F) := by
      rw [← hmap]
      exact ⟨y, hy, rfl⟩
    exact ⟨φ y, hφy, rfl⟩
  have hN_pg : ∀ p : J, IsPGroup (p : ℕ) (N_G p) := by
    intro p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let f_sub : (sylF p : Subgroup F) →* N_G p :=
      { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hsurj : Function.Surjective f_sub := by
      rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨k, hk⟩ := (sylF p).isPGroup' x
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  have hN_max : ∀ (p : J) (Q : Subgroup F), IsPGroup (p : ℕ) Q → Q.map F.subtype ≤ N_G p := by
    intro p Q hpQ
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    obtain ⟨S_Q, hle_SQ⟩ := hpQ.exists_le_sylow
    let _ : Unique (Sylow (p : ℕ) F) := Sylow.unique_of_normal (sylF p) (hsyl_norm p)
    have hSQ_eq : S_Q = sylF p := Subsingleton.elim S_Q (sylF p)
    rw [hSQ_eq] at hle_SQ
    exact Subgroup.map_mono hle_SQ
  have hH_top : (⨆ p : J, (sylF p : Subgroup F)) = ⊤ := by
    let H_sup : Subgroup F := ⨆ p : J, (sylF p : Subgroup F)
    suffices hidx1 : H_sup.index = 1 from Subgroup.index_eq_one.mp hidx1
    by_contra hne1
    let q := H_sup.index.minFac
    have hq : q.Prime := Nat.minFac_prime hne1
    have hq_idx : q ∣ H_sup.index := Nat.minFac_dvd _
    have hq_F : q ∣ Nat.card F :=
      hq_idx.trans ⟨Nat.card H_sup, (Subgroup.index_mul_card H_sup).symm⟩
    have hq_n : q ∣ n := hG ▸ hq_F.trans F.card_subgroup_dvd_card
    have hn0 : n ≠ 0 := by
      rw [← hG]
      exact (Nat.card_pos (α := G)).ne'
    let j : J := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hq_n, hn0⟩⟩
    have : Fact (j : ℕ).Prime := ⟨hq⟩
    have hle_j : (sylF j : Subgroup F) ≤ H_sup := le_iSup (fun p : J => (sylF p : Subgroup F)) j
    have hmul_j : (sylF j : Subgroup F).relIndex H_sup * H_sup.index =
        (sylF j : Subgroup F).index := Subgroup.relIndex_mul_index hle_j
    have hq_syl : (j : ℕ) ∣ (sylF j : Subgroup F).index :=
      hq_idx.trans ⟨(sylF j : Subgroup F).relIndex H_sup, by rw [mul_comm]; exact hmul_j.symm⟩
    exact (sylF j).not_dvd_index hq_syl
  have hsup_F : (⨆ p : J, N_G p) = F := by
    apply le_antisymm (iSup_le hN_le)
    intro x hx
    have hx_top : (⟨x, hx⟩ : F) ∈ (⨆ p : J, (sylF p : Subgroup F)) :=
      hH_top.ge (Subgroup.mem_top _)
    have hmap_le : ((⨆ p : J, (sylF p : Subgroup F)).map F.subtype) ≤ (⨆ p : J, N_G p) := by
      rw [Subgroup.map_le_iff_le_comap]
      refine iSup_le fun p => ?_
      rw [← Subgroup.map_le_iff_le_comap]
      exact le_iSup N_G p
    exact hmap_le ⟨⟨x, hx⟩, hx_top, rfl⟩
  have hcomm_pq : ∀ p q : J, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x := by
    intro p q hpq x hx y hy
    let _ : (N_G p).Normal := hN_norm p
    let _ : (N_G q).Normal := hN_norm q
    have hne_val : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Subtype.ext h)
    have hp_pr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    have hq_pr : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
    have : Fact (p : ℕ).Prime := ⟨hp_pr⟩
    have : Fact (q : ℕ).Prime := ⟨hq_pr⟩
    have hdisj : N_G p ⊓ N_G q = ⊥ := by
      obtain ⟨a, ha⟩ := (hN_pg p).exists_card_eq
      obtain ⟨b, hb⟩ := (hN_pg q).exists_card_eq
      have hcop : Nat.Coprime (Nat.card (N_G p)) (Nat.card (N_G q)) := by
        rw [ha, hb]
        exact Nat.coprime_pow_primes a b hp_pr hq_pr hne_val
      have hd1 : Nat.card ↥(N_G p ⊓ N_G q) ∣ Nat.card (N_G p) :=
        Subgroup.card_dvd_of_le (inf_le_left : N_G p ⊓ N_G q ≤ N_G p)
      have hd2 : Nat.card ↥(N_G p ⊓ N_G q) ∣ Nat.card (N_G q) :=
        Subgroup.card_dvd_of_le (inf_le_right : N_G p ⊓ N_G q ≤ N_G q)
      have h1 : Nat.card ↥(N_G p ⊓ N_G q) ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2
      exact Subgroup.eq_bot_of_card_eq _ (Nat.dvd_one.mp h1)
    have hcomm_mem : x * y * x⁻¹ * y⁻¹ ∈ N_G p ⊓ N_G q := by
      refine ⟨?_, ?_⟩
      · have hyx : y * x⁻¹ * y⁻¹ ∈ N_G p := (hN_norm p).conj_mem x⁻¹ ((N_G p).inv_mem hx) y
        simpa [mul_assoc] using (N_G p).mul_mem hx hyx
      · have hxy : x * y * x⁻¹ ∈ N_G q := (hN_norm q).conj_mem y hy x
        exact (N_G q).mul_mem hxy ((N_G q).inv_mem hy)
    rw [hdisj, Subgroup.mem_bot] at hcomm_mem
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm_mem]
      _ = y * x := one_mul _
  exact ⟨N_G, hN_le, hN_norm, hN_pg, hN_max, hsup_F, hcomm_pq⟩

instance instCommGroupCenter {K : Type*} [Group K] : CommGroup ↥(Subgroup.center K) :=
  { (inferInstance : Group ↥(Subgroup.center K)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }

/-- Action of `MulAut K` on `Additive ↥(Subgroup.center K)`. -/
def autCenterDistribMulAction {K : Type*} [Group K] :
    DistribMulAction (MulAut K) (Additive ↥(Subgroup.center K)) where
  smul φ a := Additive.ofMul (⟨φ (Additive.toMul a).1, by
    rw [Subgroup.mem_center_iff]
    intro k
    calc k * φ (Additive.toMul a).1
        = φ (φ.symm k * (Additive.toMul a).1) := by simp
      _ = φ ((Additive.toMul a).1 * φ.symm k) := by
          rw [(Subgroup.mem_center_iff.mp (Additive.toMul a).2) (φ.symm k)]
      _ = φ (Additive.toMul a).1 * k := by simp⟩ : ↥(Subgroup.center K))
  one_smul a := Additive.toMul.injective (Subtype.ext rfl)
  mul_smul _ _ _ := Additive.toMul.injective (Subtype.ext rfl)
  smul_zero φ := Additive.toMul.injective (Subtype.ext (map_one φ))
  smul_add φ a b := Additive.toMul.injective (Subtype.ext (map_mul φ _ _))

/-- Coordinate `p` action of `Q ≤ ∀ p, MulAut (K_grp p)` on `Additive ↥(Subgroup.center (K_grp p))`. -/
def coordCenterAction {J : Type*} {K_grp : J → Type*} [∀ p, Group (K_grp p)]
    (Q : Subgroup (∀ p : J, MulAut (K_grp p))) (p : J) :
    DistribMulAction Q (Additive ↥(Subgroup.center (K_grp p))) where
  smul q a := @SMul.smul (MulAut (K_grp p)) _ autCenterDistribMulAction.toSMul (q.1 p) a
  one_smul a := autCenterDistribMulAction.one_smul a
  mul_smul q₁ q₂ a := autCenterDistribMulAction.mul_smul (q₁.1 p) (q₂.1 p) a
  smul_zero q := autCenterDistribMulAction.smul_zero (q.1 p)
  smul_add q a b := autCenterDistribMulAction.smul_add (q.1 p) a b

/-- Product action of `Q ≤ ∀ p, MulAut (K_grp p)` on `∀ p, Additive ↥(Subgroup.center (K_grp p))`. -/
def piCenterAction {J : Type*} {K_grp : J → Type*} [∀ p, Group (K_grp p)]
    (Q : Subgroup (∀ p : J, MulAut (K_grp p))) :
    DistribMulAction Q (∀ p : J, Additive ↥(Subgroup.center (K_grp p))) where
  smul q f p := @SMul.smul Q _ (coordCenterAction Q p).toSMul q (f p)
  one_smul f := funext fun p => (coordCenterAction Q p).one_smul (f p)
  mul_smul q₁ q₂ f := funext fun p => (coordCenterAction Q p).mul_smul q₁ q₂ (f p)
  smul_zero q := funext fun p => (coordCenterAction Q p).smul_zero q
  smul_add q f₁ f₂ := funext fun p => (coordCenterAction Q p).smul_add q (f₁ p) (f₂ p)

/-- Standalone construction of `1 → ∀ p, Z(K_p) → G → Q → 1` for a group `G` of order `n` with
self-centralizing normal nilpotent subgroup `F`. -/
lemma build_group_extension {n m : ℕ} (hn : 0 < n)
    (K_grp : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hK_pg : ∀ p : n.primeFactors, IsPGroup (p : ℕ) (K_grp p))
    (w_prod : Fin m → ∀ p : n.primeFactors, MulAut (K_grp p))
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = n)
    (v : Fin m → G) (hv : Subgroup.closure (Set.range v) = ⊤)
    (F : Subgroup G) (hCF : Subgroup.centralizer (F : Set G) ≤ F)
    (N_G : ∀ _p : n.primeFactors, Subgroup G)
    (hN_leF : ∀ p, N_G p ≤ F)
    (hN_norm : ∀ p, (N_G p).Normal)
    (hN_max : ∀ (p : n.primeFactors) (Q_sub : Subgroup F),
      IsPGroup (p : ℕ) Q_sub → Q_sub.map F.subtype ≤ N_G p)
    (hN_sup : (⨆ p : n.primeFactors, N_G p) = F)
    (hN_comm : ∀ p q : n.primeFactors, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x)
    (μ_iso : ∀ p : n.primeFactors, K_grp p ≃* N_G p)
    (hα_v : ∀ (i : Fin m) (p : n.primeFactors),
      @conjViaIso G (K_grp p) _ _ (N_G p) (hN_norm p) (μ_iso p) (v i) = w_prod i p) :
    let J := n.primeFactors
    let Q : Subgroup (∀ p : J, MulAut (K_grp p)) := Subgroup.closure (Set.range w_prod)
    let M := ∀ p : J, Additive ↥(Subgroup.center (K_grp p))
    ∃ ext : GroupExtension (Multiplicative M) G Q,
      (∀ g : G, (ext.rightHom g).1 =
        fun p => @conjViaIso G (K_grp p) _ _ (N_G p) (hN_norm p) (μ_iso p) g) ∧
      (∀ (σ : ext.Section) (q : Q) (a : M),
        σ q * ext.inl (Multiplicative.ofAdd a) =
          ext.inl (Multiplicative.ofAdd (@SMul.smul Q M (piCenterAction Q).toSMul q a)) * σ q) := by
  classical
  intro J Q M
  let C_F := Subgroup.centralizer (F : Set G)
  let _ : CommGroup C_F :=
    { (inferInstance : Group C_F) with
      mul_comm := fun a b => Subtype.ext (b.2 a.1 (hCF a.2)) }
  let α_p (p : J) : G →* MulAut (K_grp p) :=
    @conjViaIso G (K_grp p) _ _ (N_G p) (hN_norm p) (μ_iso p)
  let α_all : G →* (∀ p : J, MulAut (K_grp p)) := MonoidHom.pi α_p
  have hα_v_all : ∀ i : Fin m, α_all (v i) = w_prod i := fun i => funext fun p => hα_v i p
  have hα_range : α_all.range = Q := by
    have h := subgroup_map_closure α_all (Set.range v)
    rw [hv, subgroup_map_top] at h
    rw [h]
    congr 1
    ext x
    simp [hα_v_all]
  let rightH : G →* Q :=
    { toFun := fun g => ⟨α_all g, hα_range.le ⟨g, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp }
  have hright_surj : Function.Surjective rightH := by
    intro q
    obtain ⟨g, hg⟩ := hα_range.ge q.2
    exact ⟨g, Subtype.ext hg⟩
  have hker_eq : rightH.ker = C_F := by
    ext g
    constructor
    · intro hg
      rw [Subgroup.mem_centralizer_iff]
      intro f hf
      let Fix_g : Subgroup F :=
        { carrier := {y : F | y.1 * g = g * y.1}
          one_mem' := by simp
          mul_mem' := fun {a b} ha hb => by
            calc (a.1 * b.1) * g = a.1 * (b.1 * g) := mul_assoc _ _ _
              _ = a.1 * (g * b.1) := by rw [hb]
              _ = (a.1 * g) * b.1 := (mul_assoc _ _ _).symm
              _ = (g * a.1) * b.1 := by rw [ha]
              _ = g * (a.1 * b.1) := mul_assoc _ _ _
          inv_mem' := fun {a} ha => by
            calc a.1⁻¹ * g = a.1⁻¹ * (g * a.1) * a.1⁻¹ := by group
              _ = a.1⁻¹ * (a.1 * g) * a.1⁻¹ := by rw [ha]
              _ = g * a.1⁻¹ := by group }
      have hFix_top : Fix_g = ⊤ := by
        rw [eq_top_iff]
        intro y _
        have hyF : y.1 ∈ (⨆ p : J, N_G p) := hN_sup.ge y.2
        let Fix_G : Subgroup G := Fix_g.map F.subtype
        have hle_Fix : (⨆ p : J, N_G p) ≤ Fix_G := by
          refine iSup_le fun p x hx => ?_
          obtain ⟨k, hk⟩ := (μ_iso p).surjective ⟨x, hx⟩
          have hα1 : α_p p g = 1 := congrFun (congrArg Subtype.val hg) p
          have hgk : α_p p g k = k := by rw [hα1]; rfl
          letI : (N_G p).Normal := hN_norm p
          have hc := conjViaIso_apply (N_G p) (μ_iso p) g k
          change (μ_iso p (α_p p g k) : G) = g * (μ_iso p k : G) * g⁻¹ at hc
          rw [hgk, hk] at hc
          change x = g * x * g⁻¹ at hc
          refine ⟨⟨x, hN_leF p hx⟩, ?_, rfl⟩
          calc x * g = (g * x * g⁻¹) * g := by rw [← hc]
            _ = g * x := by group
        obtain ⟨y', hy', hy_eq⟩ := hle_Fix hyF
        have hyeq : y' = y := Subtype.ext hy_eq
        exact hyeq ▸ hy'
      have hf_mem : (⟨f, hf⟩ : F) ∈ Fix_g := hFix_top.ge (Subgroup.mem_top _)
      exact hf_mem
    · intro hg
      apply Subtype.ext
      funext p
      ext k
      letI : (N_G p).Normal := hN_norm p
      apply (μ_iso p).injective
      apply Subtype.ext
      change (μ_iso p (conjViaIso (N_G p) (μ_iso p) g k) : G) = (μ_iso p k : G)
      rw [conjViaIso_apply]
      have hmemF : (μ_iso p k : G) ∈ F := hN_leF p (μ_iso p k).2
      have hcomm := hg (μ_iso p k : G) hmemF
      calc g * (μ_iso p k : G) * g⁻¹
          = ((μ_iso p k : G) * g) * g⁻¹ := by rw [hcomm]
        _ = (μ_iso p k : G) := by group
  let A_p (p : J) := Subgroup.center (K_grp p)
  let A := ∀ p : J, ↥(A_p p)
  let ι_p (p : J) : ↥(A_p p) →* C_F :=
    { toFun := fun c => ⟨(μ_iso p c.1 : G), by
        rw [Subgroup.mem_centralizer_iff]
        intro f hf
        let cG : G := (μ_iso p c.1 : G)
        let Comm_c : Subgroup G :=
          { carrier := {x : G | x * cG = cG * x}
            one_mem' := by simp
            mul_mem' := fun {x y} hx hy => by
              calc (x * y) * cG = x * (y * cG) := mul_assoc _ _ _
                _ = x * (cG * y) := by rw [hy]
                _ = (x * cG) * y := (mul_assoc _ _ _).symm
                _ = (cG * x) * y := by rw [hx]
                _ = cG * (x * y) := mul_assoc _ _ _
            inv_mem' := fun {x} hx => by
              change x⁻¹ * cG = cG * x⁻¹
              have hx' : x * cG = cG * x := hx
              calc x⁻¹ * cG = x⁻¹ * (cG * x) * x⁻¹ := by group
                _ = x⁻¹ * (x * cG) * x⁻¹ := by rw [hx']
                _ = cG * x⁻¹ := by group }
        have hF_le : F ≤ Comm_c := by
          rw [← hN_sup]
          refine iSup_le fun q x hx => ?_
          by_cases hpq : p = q
          · subst hpq
            obtain ⟨k, hk⟩ := (μ_iso p).surjective ⟨x, hx⟩
            have hkc : k * c.1 = c.1 * k := (Subgroup.mem_center_iff.mp c.2) k
            have hm := congrArg (fun t => (μ_iso p t : G)) hkc
            simp only [map_mul, Subgroup.coe_mul] at hm
            have hkx : (μ_iso p k : G) = x := congrArg Subtype.val hk
            rwa [hkx] at hm
          · exact (hN_comm p q hpq _ (μ_iso p c.1).2 x hx).symm
        exact hF_le hf⟩
      map_one' := Subtype.ext (by
        change (μ_iso p 1 : G) = 1
        rw [map_one]
        rfl)
      map_mul' := fun a b => Subtype.ext (by
        change (μ_iso p (a.1 * b.1) : G) = (μ_iso p a.1 : G) * (μ_iso p b.1 : G)
        rw [map_mul]
        rfl) }
  let ι_CF : A →* C_F :=
    { toFun := fun a => ∏ p : J, ι_p p (a p)
      map_one' := Finset.prod_eq_one fun p _ => map_one (ι_p p)
      map_mul' := fun a b => by
        change (∏ p : J, ι_p p (a p * b p)) = _
        simp only [map_mul, Finset.prod_mul_distrib] }
  have hι_inj : Function.Injective ι_CF := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro a ha
    rw [Subgroup.mem_bot]
    funext p₀
    have hprod1 : (∏ p : J, ι_p p (a p)) = 1 := ha
    have hsplit := Finset.mul_prod_erase Finset.univ (fun p : J => ι_p p (a p))
      (Finset.mem_univ p₀)
    rw [hprod1] at hsplit
    let rest := ∏ p ∈ Finset.univ.erase p₀, ι_p p (a p)
    have heq_inv : ι_p p₀ (a p₀) = rest⁻¹ := eq_inv_of_mul_eq_one_left hsplit
    have hp₀_pr : (p₀ : ℕ).Prime := Nat.prime_of_mem_primeFactors p₀.2
    obtain ⟨k₀, hk₀⟩ := ((hK_pg p₀).to_subgroup (A_p p₀)) (a p₀)
    have hpow_p₀ : (ι_p p₀ (a p₀)) ^ ((p₀ : ℕ) ^ k₀) = 1 := by
      rw [← map_pow, hk₀, map_one]
    let M_cop : ℕ := ∏ p ∈ Finset.univ.erase p₀, Nat.card (K_grp p)
    have hcop_M : Nat.Coprime ((p₀ : ℕ) ^ k₀) M_cop := by
      apply Nat.Coprime.prod_right
      intro p hp_er
      have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hp_er).1
      have hp_pr : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
      have : Fact (p : ℕ).Prime := ⟨hp_pr⟩
      obtain ⟨f_p, hf_p⟩ := (hK_pg p).exists_card_eq
      rw [hf_p]
      exact Nat.coprime_pow_primes k₀ f_p hp₀_pr hp_pr
        (Ne.symm (fun h => hp_ne (Subtype.ext h)))
    have hrest_pow : rest ^ M_cop = 1 := by
      dsimp [rest, M_cop]
      have h_each : ∀ p ∈ Finset.univ.erase p₀,
          (ι_p p (a p)) ^ (∏ q ∈ Finset.univ.erase p₀, Nat.card (K_grp q)) = 1 := by
        intro p hp_er
        let _ : Fintype ↥(A_p p) := Fintype.ofFinite _
        obtain ⟨d_q, hd_q⟩ : Fintype.card ↥(A_p p) ∣
            ∏ q ∈ Finset.univ.erase p₀, Nat.card (K_grp q) := by
          rw [← Nat.card_eq_fintype_card]
          exact dvd_trans (A_p p).card_subgroup_dvd_card (Finset.dvd_prod_of_mem _ hp_er)
        rw [hd_q, pow_mul, ← map_pow, pow_card_eq_one, map_one, one_pow]
      rw [← Finset.prod_pow]
      exact Finset.prod_eq_one h_each
    have hinv_pow : (ι_p p₀ (a p₀)) ^ M_cop = 1 := by
      rw [heq_inv, inv_pow, hrest_pow, inv_one]
    have hd1 : orderOf (ι_p p₀ (a p₀)) ∣ (p₀ : ℕ) ^ k₀ := orderOf_dvd_of_pow_eq_one hpow_p₀
    have hd2 : orderOf (ι_p p₀ (a p₀)) ∣ M_cop := orderOf_dvd_of_pow_eq_one hinv_pow
    have hord1 : orderOf (ι_p p₀ (a p₀)) = 1 :=
      Nat.dvd_one.mp (hcop_M.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
    have h_one : ι_p p₀ (a p₀) = 1 := orderOf_eq_one_iff.mp hord1
    have hμ1 : μ_iso p₀ (a p₀).1 = 1 := Subtype.ext (congrArg (Subtype.val : C_F → G) h_one)
    exact Subtype.ext ((μ_iso p₀).injective (hμ1.trans (map_one _).symm))
  have hι_bij : Function.Bijective ι_CF := by
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype C_F := Fintype.ofFinite C_F
    refine (Fintype.bijective_iff_injective_and_card ι_CF).mpr ⟨hι_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    have hA_card : Nat.card A = ∏ p : J, Nat.card ↥(A_p p) := Nat.card_pi
    rw [hA_card]
    have hAp_syl : ∀ p : J,
        Nat.card ↥(A_p p) = (p : ℕ) ^ (Nat.card C_F).factorization (p : ℕ) := by
      intro p
      have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      let Z_p : Subgroup C_F := (N_G p).subgroupOf C_F
      have hZp_equiv : ↥(A_p p) ≃* Z_p :=
        { toFun := fun c => ⟨ι_p p c, (μ_iso p c.1).2⟩
          invFun := fun y => ⟨(μ_iso p).symm ⟨y.1.1, y.2⟩, by
            rw [Subgroup.mem_center_iff]
            intro k
            apply (μ_iso p).injective
            apply Subtype.ext
            simp only [map_mul, MulEquiv.apply_symm_apply]
            exact y.1.2 (μ_iso p k).1 (hN_leF p (μ_iso p k).2)⟩
          left_inv := fun c => Subtype.ext ((μ_iso p).symm_apply_apply c.1)
          right_inv := fun y => Subtype.ext (Subtype.ext (by
            change (μ_iso p ((μ_iso p).symm ⟨y.1.1, y.2⟩) : G) = y.1.1
            rw [MulEquiv.apply_symm_apply]))
          map_mul' := fun a b => Subtype.ext (map_mul (ι_p p) a b) }
      let sylCF : Sylow (p : ℕ) C_F := default
      have hZp_pg : IsPGroup (p : ℕ) Z_p :=
        ((hK_pg p).to_subgroup (A_p p)).of_equiv hZp_equiv
      have hsyl_le_Zp : (sylCF : Subgroup C_F) ≤ Z_p := by
        intro y hy
        let inc_CF_F : C_F →* F :=
          { toFun := fun w => ⟨w.1, hCF w.2⟩
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
        let Q_F : Subgroup F := (sylCF : Subgroup C_F).map inc_CF_F
        have hpQF : IsPGroup (p : ℕ) Q_F := by
          intro z
          obtain ⟨w, hw, hzw⟩ := z.2
          obtain ⟨r, hr⟩ := sylCF.isPGroup' ⟨w, hw⟩
          refine ⟨r, Subtype.ext ?_⟩
          change z.1 ^ (p : ℕ) ^ r = 1
          rw [← hzw, ← map_pow]
          have hw1 : w ^ (p : ℕ) ^ r = 1 := congrArg Subtype.val hr
          rw [hw1, map_one]
        have hle := hN_max p Q_F hpQF
        exact hle ⟨inc_CF_F y, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨Zp_syl, hZp_le⟩ := hZp_pg.exists_le_sylow
      have hcard_eq : Nat.card Z_p = Nat.card (sylCF : Subgroup C_F) := by
        apply le_antisymm
        · calc Nat.card Z_p ≤ Nat.card (Zp_syl : Subgroup C_F) := Subgroup.card_le_of_le hZp_le
            _ = (p : ℕ) ^ (Nat.card C_F).factorization (p : ℕ) := Sylow.card_eq_multiplicity Zp_syl
            _ = Nat.card (sylCF : Subgroup C_F) := (Sylow.card_eq_multiplicity sylCF).symm
        · exact Subgroup.card_le_of_le hsyl_le_Zp
      rw [Nat.card_congr hZp_equiv.toEquiv, hcard_eq, Sylow.card_eq_multiplicity]
    calc (∏ p : J, Nat.card ↥(A_p p))
        = ∏ p : J, (p : ℕ) ^ (Nat.card C_F).factorization (p : ℕ) :=
          Finset.prod_congr rfl fun p _ => hAp_syl p
      _ = ∏ p ∈ n.primeFactors, p ^ (Nat.card C_F).factorization p :=
          Finset.prod_coe_sort n.primeFactors (fun p => p ^ (Nat.card C_F).factorization p)
      _ = ∏ p ∈ (Nat.card C_F).primeFactors, p ^ (Nat.card C_F).factorization p := by
          symm
          refine Finset.prod_subset (fun p hp => ?_) (fun p _ hpnot => ?_)
          · have hp_pr := (Nat.mem_primeFactors.mp hp).1
            have hp_dvd := ((Nat.mem_primeFactors.mp hp).2.1).trans
              (hG ▸ C_F.card_subgroup_dvd_card)
            exact Nat.mem_primeFactors.mpr ⟨hp_pr, hp_dvd, hn.ne'⟩
          · have h0 : (Nat.card C_F).factorization p = 0 :=
              Finsupp.notMem_support_iff.mp hpnot
            rw [h0, pow_zero]
      _ = Nat.card C_F := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := C_F)).ne'
  let mulM_to_A : Multiplicative M ≃* A :=
    { toFun := fun x p => Additive.toMul ((Multiplicative.toAdd x) p)
      invFun := fun a => Multiplicative.ofAdd (fun p => Additive.ofMul (a p))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  let ι_M : Multiplicative M →* C_F := ι_CF.comp mulM_to_A.toMonoidHom
  have hιM_bij : Function.Bijective ι_M := hι_bij.comp mulM_to_A.bijective
  let inlG : Multiplicative M →* G := C_F.subtype.comp ι_M
  let ext : GroupExtension (Multiplicative M) G Q :=
    { inl := inlG
      rightHom := rightH
      inl_injective := Subtype.val_injective.comp hιM_bij.1
      rightHom_surjective := hright_surj
      range_inl_eq_ker_rightHom := by
        rw [hker_eq]
        ext x
        simp only [inlG, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
        exact ⟨fun ⟨m_el, hm⟩ => hm ▸ (ι_M m_el).2,
          fun hx => ⟨(Equiv.ofBijective ι_M hιM_bij).symm ⟨x, hx⟩,
            congrArg Subtype.val
              ((Equiv.ofBijective ι_M hιM_bij).apply_symm_apply ⟨x, hx⟩)⟩⟩ }
  refine ⟨ext, fun _ => rfl, ?_⟩
  intro σ q a
  let qa : M := @SMul.smul Q M (piCenterAction Q).toSMul q a
  have hsec_q : rightH (σ q) = q := σ.rightHom_section q
  have hα_σ : ∀ p : J, α_p p (σ q) = q.1 p :=
    fun p => congrFun (congrArg Subtype.val hsec_q) p
  have hCF_norm : C_F.Normal := hker_eq ▸ rightH.normal_ker
  let conj_CF : C_F →* C_F := (@MulAut.conjNormal G _ C_F hCF_norm (σ q)).toMonoidHom
  have hterm_CF : ∀ p : J,
      conj_CF (ι_p p (Additive.toMul (a p))) = ι_p p (Additive.toMul (qa p)) := by
    intro p
    apply Subtype.ext
    let _ : (N_G p).Normal := hN_norm p
    change σ q * (μ_iso p (Additive.toMul (a p)).1 : G) * (σ q)⁻¹ =
      (μ_iso p ((q.1 p) (Additive.toMul (a p)).1) : G)
    rw [← hα_σ p, ← conjViaIso_apply]
  have hconj_CF : conj_CF (∏ p : J, ι_p p (Additive.toMul (a p))) =
      ∏ p : J, ι_p p (Additive.toMul (qa p)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun p _ => hterm_CF p
  have hconj_prod : σ q * ext.inl (Multiplicative.ofAdd a) * (σ q)⁻¹ =
      ext.inl (Multiplicative.ofAdd qa) :=
    congrArg (Subtype.val : C_F → G) hconj_CF
  calc σ q * ext.inl (Multiplicative.ofAdd a)
      = (σ q * ext.inl (Multiplicative.ofAdd a) * (σ q)⁻¹) * σ q := by group
    _ = ext.inl (Multiplicative.ofAdd qa) * σ q := by rw [hconj_prod]

lemma sigma_ker_apply_eq {P R A : Type*} [Group P] [Group R] [Group A]
    {s₁ s₂ : Σ ψ : P →* R, (ψ.ker →* A)} (h : s₁ = s₂)
    (x : P) (hx₁ : x ∈ s₁.1.ker) (hx₂ : x ∈ s₂.1.ker) :
    s₁.2 ⟨x, hx₁⟩ = s₂.2 ⟨x, hx₂⟩ := by
  cases h
  rfl

lemma coboundary_sub_cancel {M₀ : Type*} [AddCommGroup M₀]
    (u d1_rs d2_rs d1_r d2_r rd1_s rd2_s c1 c2 : M₀)
    (h1 : u + d1_rs = d1_r + rd1_s + c1)
    (h2 : u + d2_rs = d2_r + rd2_s + c2) :
    (rd2_s - rd1_s) - (d2_rs - d1_rs) + (d2_r - d1_r) = c1 - c2 := by
  have hsub : (u + d1_rs) - (u + d2_rs) = (d1_r + rd1_s + c1) - (d2_r + rd2_s + c2) :=
    congrArg₂ (· - ·) h1 h2
  calc (rd2_s - rd1_s) - (d2_rs - d1_rs) + (d2_r - d1_r)
      = (c1 - c2) - (((d1_r + rd1_s + c1) - (d2_r + rd2_s + c2)) -
          ((u + d1_rs) - (u + d2_rs))) := by abel
    _ = c1 - c2 := by rw [hsub, sub_self, sub_zero]

/-- Two extensions `1 → ∀ p, Z(K_p) → G_i → Q → 1` with identical Sylow-restriction codes
`(ψ_p, inc_p)` are isomorphic as groups. -/
lemma iso_of_same_local_code {n : ℕ}
    (P : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (K_grp : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hK_pg : ∀ p : n.primeFactors, IsPGroup (p : ℕ) (K_grp p))
    (Q : Subgroup (∀ p : n.primeFactors, MulAut (K_grp p)))
    [Finite Q]
    (R_syl : ∀ p : n.primeFactors, Sylow (p : ℕ) Q)
    {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (ext₁ : GroupExtension
      (Multiplicative (∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p)))) G₁ Q)
    (ext₂ : GroupExtension
      (Multiplicative (∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p)))) G₂ Q)
    (hext₁ : ∀ (σ : ext₁.Section) (q : Q)
      (a : ∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))),
        σ q * ext₁.inl (Multiplicative.ofAdd a) =
          ext₁.inl (Multiplicative.ofAdd (@SMul.smul Q _ (piCenterAction Q).toSMul q a)) * σ q)
    (hext₂ : ∀ (σ : ext₂.Section) (q : Q)
      (a : ∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))),
        σ q * ext₂.inl (Multiplicative.ofAdd a) =
          ext₂.inl (Multiplicative.ofAdd (@SMul.smul Q _ (piCenterAction Q).toSMul q a)) * σ q)
    (m₁ : ∀ p : n.primeFactors, P p →* G₁)
    (m₂ : ∀ p : n.primeFactors, P p →* G₂)
    (ψ₁ : ∀ p : n.primeFactors, P p →* ↥(R_syl p : Subgroup Q))
    (ψ₂ : ∀ p : n.primeFactors, P p →* ↥(R_syl p : Subgroup Q))
    (hψ₁_surj : ∀ p, Function.Surjective (ψ₁ p))
    (hψ₁_val : ∀ p x, (ψ₁ p x).1 = ext₁.rightHom (m₁ p x))
    (hψ₂_val : ∀ p x, (ψ₂ p x).1 = ext₂.rightHom (m₂ p x))
    (inc₁ : ∀ p : n.primeFactors, (ψ₁ p).ker →* ↥(Subgroup.center (K_grp p)))
    (inc₂ : ∀ p : n.primeFactors, (ψ₂ p).ker →* ↥(Subgroup.center (K_grp p)))
    (hinc₁ : ∀ (p : n.primeFactors) (k : (ψ₁ p).ker),
      m₁ p k.1 = ext₁.inl (Multiplicative.ofAdd
        (Function.update (0 : ∀ q : n.primeFactors, Additive ↥(Subgroup.center (K_grp q)))
          p (Additive.ofMul (inc₁ p k)))))
    (hinc₂ : ∀ (p : n.primeFactors) (k : (ψ₂ p).ker),
      m₂ p k.1 = ext₂.inl (Multiplicative.ofAdd
        (Function.update (0 : ∀ q : n.primeFactors, Additive ↥(Subgroup.center (K_grp q)))
          p (Additive.ofMul (inc₂ p k)))))
    (hcode_eq : ∀ p : n.primeFactors,
      (⟨ψ₁ p, inc₁ p⟩ : Σ ψ : P p →* ↥(R_syl p : Subgroup Q),
        (ψ.ker →* ↥(Subgroup.center (K_grp p)))) = ⟨ψ₂ p, inc₂ p⟩) :
    Nonempty (G₁ ≃* G₂) := by
  classical
  let J := n.primeFactors
  let A_p (p : J) := Subgroup.center (K_grp p)
  let M_p (p : J) := Additive ↥(A_p p)
  let M := ∀ p : J, M_p p
  letI : DistribMulAction Q M := piCenterAction Q
  let σ₁ := ext₁.surjInvRightHom
  let σ₂ := ext₂.surjInvRightHom
  let c₁ := factorSet (M := M) ext₁ σ₁
  let c₂ := factorSet (M := M) ext₂ σ₂
  have hact₁ := hext₁ σ₁
  have hact₂ := hext₂ σ₂
  have hcoc₁ := factorSet_cocycle (M := M) ext₁ σ₁ hact₁
  have hcoc₂ := factorSet_cocycle (M := M) ext₂ σ₂ hact₂
  have hex_Bp : ∀ p : J, ∃ Bp : Q → M_p p, ∀ x y : Q,
      @SMul.smul Q (M_p p) (coordCenterAction Q p).toSMul x (Bp y) - Bp (x * y) + Bp x =
        c₁ x y p - c₂ x y p := by
    intro p
    letI : DistribMulAction Q (M_p p) := coordCenterAction Q p
    have hp_pr := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp_pr⟩
    let R_p : Subgroup Q := (R_syl p : Subgroup Q)
    let _ : Fintype (Q ⧸ R_p) := Fintype.ofFinite _
    have hinv_p : Function.Bijective (fun z : M_p p => Fintype.card (Q ⧸ R_p) • z) := by
      apply coprime_nsmul_bijective
      have hnot_dvd : ¬ (p : ℕ) ∣ Fintype.card (Q ⧸ R_p) := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
        exact (R_syl p).not_dvd_index
      obtain ⟨z_exp, hz_card⟩ := ((hK_pg p).to_subgroup (A_p p)).exists_card_eq
      have hM_card : Nat.card (M_p p) = (p : ℕ) ^ z_exp :=
        (Nat.card_congr Additive.toMul).trans hz_card
      rw [hM_card]
      exact ((hp_pr.coprime_iff_not_dvd.mpr hnot_dvd).symm).pow_right z_exp
    let c₁_p (x y : Q) : M_p p := c₁ x y p
    let c₂_p (x y : Q) : M_p p := c₂ x y p
    have hcl₁_p : ∀ x y z : Q, x • c₁_p y z - c₁_p (x * y) z + c₁_p x (y * z) - c₁_p x y = 0 :=
      fun x y z => congrFun (hcoc₁ x y z) p
    have hcl₂_p : ∀ x y z : Q, x • c₂_p y z - c₂_p (x * y) z + c₂_p x (y * z) - c₂_p x y = 0 :=
      fun x y z => congrFun (hcoc₂ x y z) p
    have hloc_p := hcode_eq p
    have hψ_eq : ψ₁ p = ψ₂ p := congrArg Sigma.fst hloc_p
    choose y_r hy_r using fun r : R_p => hψ₁_surj p r
    have hy_r2 : ∀ r : R_p, ψ₂ p (y_r r) = r := fun r => by
      rw [← hψ_eq]
      exact hy_r r
    choose d₁_r hnf₁ using fun r : R_p =>
      exists_normalForm_eq_of_rightHom (M := M) ext₁ σ₁ (m₁ p (y_r r)) r.1
        ((hψ₁_val p (y_r r)).symm.trans (congrArg Subtype.val (hy_r r)))
    choose d₂_r hnf₂ using fun r : R_p =>
      exists_normalForm_eq_of_rightHom (M := M) ext₂ σ₂ (m₂ p (y_r r)) r.1
        ((hψ₂_val p (y_r r)).symm.trans (congrArg Subtype.val (hy_r2 r)))
    have hk_mem₁ : ∀ r s : R_p, (y_r r * y_r s) * (y_r (r * s))⁻¹ ∈ (ψ₁ p).ker := by
      intro r s
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hy_r r, hy_r s, hy_r (r * s),
        mul_inv_cancel]
    have hk_mem₂ : ∀ r s : R_p, (y_r r * y_r s) * (y_r (r * s))⁻¹ ∈ (ψ₂ p).ker := by
      intro r s
      rw [← hψ_eq]
      exact hk_mem₁ r s
    have hinc_apply_eq : ∀ r s : R_p,
        inc₁ p ⟨_, hk_mem₁ r s⟩ = inc₂ p ⟨_, hk_mem₂ r s⟩ :=
      fun r s => sigma_ker_apply_eq hloc_p _ (hk_mem₁ r s) (hk_mem₂ r s)
    let b_p (r : R_p) : M_p p := d₂_r r p - d₁_r r p
    have hlocal : ∀ r s : R_p, (r : Q) • b_p s - b_p (r * s) + b_p r = c₁_p r s - c₂_p r s := by
      intro r s
      let k_elem := (y_r r * y_r s) * (y_r (r * s))⁻¹
      have hy_mul : y_r r * y_r s = k_elem * y_r (r * s) := by dsimp [k_elem]; group
      have eq₁ : normalForm (M := M) ext₁ σ₁
          (Function.update (0 : M) p (Additive.ofMul (inc₁ p ⟨k_elem, hk_mem₁ r s⟩)) +
            d₁_r (r * s), (r * s).1) =
          normalForm (M := M) ext₁ σ₁
            (d₁_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₁_r s) + c₁ r.1 s.1,
              r.1 * s.1) := by
        have lhs₁ : m₁ p (y_r r) * m₁ p (y_r s) =
            normalForm (M := M) ext₁ σ₁
              (Function.update (0 : M) p (Additive.ofMul (inc₁ p ⟨k_elem, hk_mem₁ r s⟩)) +
                d₁_r (r * s), (r * s).1) := by
          rw [← map_mul, hy_mul, map_mul, hinc₁ p ⟨k_elem, hk_mem₁ r s⟩, hnf₁ (r * s)]
          unfold normalForm
          rw [← mul_assoc, ← map_mul]
          rfl
        have rhs₁ : m₁ p (y_r r) * m₁ p (y_r s) =
            normalForm (M := M) ext₁ σ₁
              (d₁_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₁_r s) + c₁ r.1 s.1,
                r.1 * s.1) := by
          rw [hnf₁ r, hnf₁ s]
          exact normalForm_mul (M := M) ext₁ σ₁ hact₁ _ _ _ _
        exact lhs₁.symm.trans rhs₁
      have eq₂ : normalForm (M := M) ext₂ σ₂
          (Function.update (0 : M) p (Additive.ofMul (inc₂ p ⟨k_elem, hk_mem₂ r s⟩)) +
            d₂_r (r * s), (r * s).1) =
          normalForm (M := M) ext₂ σ₂
            (d₂_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₂_r s) + c₂ r.1 s.1,
              r.1 * s.1) := by
        have lhs₂ : m₂ p (y_r r) * m₂ p (y_r s) =
            normalForm (M := M) ext₂ σ₂
              (Function.update (0 : M) p (Additive.ofMul (inc₂ p ⟨k_elem, hk_mem₂ r s⟩)) +
                d₂_r (r * s), (r * s).1) := by
          rw [← map_mul, hy_mul, map_mul, hinc₂ p ⟨k_elem, hk_mem₂ r s⟩, hnf₂ (r * s)]
          unfold normalForm
          rw [← mul_assoc, ← map_mul]
          rfl
        have rhs₂ : m₂ p (y_r r) * m₂ p (y_r s) =
            normalForm (M := M) ext₂ σ₂
              (d₂_r r + @SMul.smul Q M (piCenterAction Q).toSMul r.1 (d₂_r s) + c₂ r.1 s.1,
                r.1 * s.1) := by
          rw [hnf₂ r, hnf₂ s]
          exact normalForm_mul (M := M) ext₂ σ₂ hact₂ _ _ _ _
        exact lhs₂.symm.trans rhs₂
      have hp₁ := congrFun (congrArg Prod.fst ((normalForm_bijective (M := M) ext₁ σ₁).1 eq₁)) p
      have hp₂ := congrFun (congrArg Prod.fst ((normalForm_bijective (M := M) ext₂ σ₂).1 eq₂)) p
      change Function.update (0 : M) p (Additive.ofMul (inc₁ p ⟨k_elem, hk_mem₁ r s⟩)) p +
          d₁_r (r * s) p =
        d₁_r r p + (r : Q) • d₁_r s p + c₁_p r s at hp₁
      change Function.update (0 : M) p (Additive.ofMul (inc₂ p ⟨k_elem, hk_mem₂ r s⟩)) p +
          d₂_r (r * s) p =
        d₂_r r p + (r : Q) • d₂_r s p + c₂_p r s at hp₂
      rw [Function.update_self] at hp₁ hp₂
      rw [hinc_apply_eq r s] at hp₁
      dsimp only [b_p]
      rw [smul_sub]
      exact coboundary_sub_cancel _ _ _ _ _ _ _ _ _ hp₁ hp₂
    exact two_cocycles_equiv_of_restriction R_p hinv_p c₁_p c₂_p hcl₁_p hcl₂_p b_p hlocal
  choose Bp hBp using hex_Bp
  let B_glob (q : Q) : M := fun p => Bp p q
  have hB_glob : ∀ x y : Q,
      @SMul.smul Q M (piCenterAction Q).toSMul x (B_glob y) - B_glob (x * y) + B_glob x =
        c₁ x y - c₂ x y :=
    fun x y => funext fun p => hBp p x y
  exact mulEquiv_of_global_coboundary (M := M) ext₁ σ₁ ext₂ σ₂ hact₁ hact₂ B_glob hB_glob

/-- Standalone Sylow-restriction cohomology coding bound: for fixed `(P_p, K_p, Q)`, at most
`n^(2 * μ)` pairwise non-isomorphic extensions `1 → ∀ p, Z(K_p) → G → Q → 1` of order `n`
can realize the Sylow profile `(P_p)`. -/
lemma local_sylow_code_bound {n μ : ℕ} (hn : 0 < n)
    (hμ_ge : ∀ p : n.primeFactors, n.factorization (p : ℕ) ≤ μ)
    (hprod_n : (∏ p : n.primeFactors, (p : ℕ) ^ n.factorization (p : ℕ)) = n)
    (P : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hP_card : ∀ p : n.primeFactors, Nat.card (P p) = (p : ℕ) ^ n.factorization (p : ℕ))
    (K_grp : ∀ _p : n.primeFactors, FiniteGrp.{0})
    (hK_pg : ∀ p : n.primeFactors, IsPGroup (p : ℕ) (K_grp p))
    (hK_le : ∀ p : n.primeFactors, Nat.card (K_grp p) ≤ (p : ℕ) ^ n.factorization (p : ℕ))
    (Q : Subgroup (∀ p : n.primeFactors, MulAut (K_grp p)))
    {ι : Type*} [Finite ι] [Nonempty ι]
    (G_i : ι → FiniteGrp.{0})
    (hG_card : ∀ i : ι, Nat.card (G_i i) = n)
    (syl_i : ∀ (i : ι) (p : n.primeFactors), Sylow (p : ℕ) (G_i i))
    (mark_i : ∀ (i : ι) (p : n.primeFactors), P p →* G_i i)
    (_hmark_inj : ∀ (i : ι) (p : n.primeFactors), Function.Injective (mark_i i p))
    (hmark_range : ∀ (i : ι) (p : n.primeFactors), (mark_i i p).range = (syl_i i p : Subgroup (G_i i)))
    (ext_i : ∀ i : ι,
      GroupExtension (Multiplicative (∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))))
        (G_i i) Q)
    (hext_act : ∀ (i : ι) (σ : (ext_i i).Section) (q : Q)
      (a : ∀ p : n.primeFactors, Additive ↥(Subgroup.center (K_grp p))),
        σ q * (ext_i i).inl (Multiplicative.ofAdd a) =
          (ext_i i).inl (Multiplicative.ofAdd (@SMul.smul Q _ (piCenterAction Q).toSMul q a)) * σ q) :
    ∃ (Code : Type) (_ : Finite Code) (encode : ι → Code),
      Nat.card Code ≤ n ^ (2 * μ) ∧
      ∀ i₁ i₂ : ι, encode i₁ = encode i₂ → Nonempty (G_i i₁ ≃* G_i i₂) := by
  classical
  let J := n.primeFactors
  let A_p (p : J) := Subgroup.center (K_grp p)
  let M_p (p : J) := Additive ↥(A_p p)
  let M := ∀ p : J, M_p p
  letI : ∀ p : J, Finite (MulAut (K_grp p)) := fun _ =>
    Finite.of_injective (fun φ => (φ : _ → _)) DFunLike.coe_injective
  letI : Finite (∀ p : J, MulAut (K_grp p)) := Pi.finite
  letI : Finite Q := Subtype.finite
  let R_syl (p : J) : Sylow (p : ℕ) Q := by
    haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact default
  let i_ref : ι := Classical.arbitrary ι
  have hQ_dvd_n : Nat.card Q ∣ n := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (ext_i i_ref).rightHom.ker
    have hquot : Nat.card (G_i i_ref ⧸ (ext_i i_ref).rightHom.ker) = Nat.card Q :=
      Nat.card_congr
        (QuotientGroup.quotientKerEquivOfSurjective (ext_i i_ref).rightHom
          (ext_i i_ref).rightHom_surjective).toEquiv
    rw [hG_card i_ref, hquot] at hmul
    exact ⟨Nat.card (ext_i i_ref).rightHom.ker, hmul⟩
  have hRsyl_card_le : ∀ p : J,
      Nat.card ↥(R_syl p : Subgroup Q) ≤ (p : ℕ) ^ n.factorization (p : ℕ) := by
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.2
    have : Fact (p : ℕ).Prime := ⟨hp⟩
    rw [Sylow.card_eq_multiplicity]
    apply Nat.pow_le_pow_right hp.pos
    exact (Nat.factorization_le_iff_dvd (Nat.card_pos (α := Q)).ne' hn.ne').mpr hQ_dvd_n _
  have hex_m' : ∀ (i : ι) (p : J),
      ∃ m' : P p →* G_i i,
        ((ext_i i).rightHom.comp m').range = (R_syl p : Subgroup Q) := by
    intro i p
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let S_img : Sylow (p : ℕ) Q := (syl_i i p).mapSurjective (ext_i i).rightHom_surjective
    obtain ⟨q_c, hq_c⟩ := MulAction.exists_smul_eq Q S_img (R_syl p)
    obtain ⟨g_c, hg_c⟩ := (ext_i i).rightHom_surjective q_c
    let m' : P p →* G_i i := (MulAut.conj g_c).toMonoidHom.comp (mark_i i p)
    refine ⟨m', ?_⟩
    have hS_range : (S_img : Subgroup Q) = ((ext_i i).rightHom.comp (mark_i i p)).range := by
      change (syl_i i p : Subgroup (G_i i)).map (ext_i i).rightHom = _
      rw [← hmark_range i p, MonoidHom.range_comp]
    have hsmul_def : (q_c • S_img : Sylow (p : ℕ) Q).toSubgroup =
        (S_img : Subgroup Q).map (MulAut.conj q_c).toMonoidHom := by
      ext x
      change x ∈ (MulAut.conj q_c • (S_img : Subgroup Q) : Subgroup Q) ↔ _
      rw [Subgroup.pointwise_smul_def]
      rfl
    rw [← hq_c, hsmul_def, hS_range]
    ext x
    simp only [m', MonoidHom.mem_range, Subgroup.mem_map, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hg_c, map_mul, map_inv]
    exact ⟨fun ⟨y, hy⟩ => ⟨(ext_i i).rightHom (mark_i i p y), ⟨y, rfl⟩, hy⟩,
      fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩⟩
  choose m'Of hm'_range using hex_m'
  let LocalCode := ∀ p : J, Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p))
  let _ : ∀ p : J, Finite (P p →* ↥(R_syl p : Subgroup Q)) := fun _ =>
    Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
  let _ : ∀ (p : J) (ψ : P p →* ↥(R_syl p : Subgroup Q)), Finite (ψ.ker →* ↥(A_p p)) :=
    fun _ _ => Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
  let _ : ∀ p : J, Finite (Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p))) :=
    fun _ => Finite.instSigma
  let finCode : Finite LocalCode := Pi.finite
  let ψOf (i : ι) (p : J) : P p →* ↥(R_syl p : Subgroup Q) :=
    { toFun := fun x => ⟨(ext_i i).rightHom (m'Of i p x), (hm'_range i p).le ⟨x, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp }
  have hψ_surj : ∀ (i : ι) (p : J), Function.Surjective (ψOf i p) := by
    intro i p r
    obtain ⟨x, hx⟩ := (hm'_range i p).ge r.2
    exact ⟨x, Subtype.ext hx⟩
  let proj_A (q : J) : Multiplicative M →* ↥(A_p q) :=
    { toFun := fun x => Additive.toMul ((Multiplicative.toAdd x) q)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hex_inc : ∀ (i : ι) (p : J),
      ∃ inc : (ψOf i p).ker →* ↥(A_p p),
        ∀ k : (ψOf i p).ker,
          m'Of i p k.1 =
            (ext_i i).inl (Multiplicative.ofAdd (Function.update (0 : M) p (Additive.ofMul (inc k)))) := by
    intro i p
    let inl_equiv : Multiplicative M ≃* (ext_i i).inl.range :=
      MonoidHom.ofInjective (ext_i i).inl_injective
    let liftM : (ψOf i p).ker →* Multiplicative M :=
      { toFun := fun k => inl_equiv.symm ⟨m'Of i p k.1, by
          rw [(ext_i i).range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
          exact congrArg Subtype.val k.2⟩
        map_one' := by
          apply inl_equiv.injective
          apply Subtype.ext
          simp
        map_mul' := fun x y => by
          apply inl_equiv.injective
          apply Subtype.ext
          simp }
    have hvanish : ∀ (k : (ψOf i p).ker) (q : J), q ≠ p → (Multiplicative.toAdd (liftM k)) q = 0 := by
      intro k q hqp
      have hp_pr := Nat.prime_of_mem_primeFactors p.2
      have hq_pr := Nat.prime_of_mem_primeFactors q.2
      have hp_ker : IsPGroup (p : ℕ) (ψOf i p).ker :=
        (IsPGroup.of_card (hP_card p)).to_subgroup _
      obtain ⟨r₁, hr₁⟩ := hp_ker k
      let c_q : ↥(A_p q) := proj_A q (liftM k)
      obtain ⟨r₂, hr₂⟩ := ((hK_pg q).to_subgroup (A_p q)) c_q
      have hpow1 : c_q ^ ((p : ℕ) ^ r₁) = 1 := by
        change (proj_A q (liftM k)) ^ ((p : ℕ) ^ r₁) = 1
        rw [← map_pow, ← map_pow, hr₁, map_one, map_one]
      have hcop : Nat.Coprime ((p : ℕ) ^ r₁) ((q : ℕ) ^ r₂) :=
        Nat.coprime_pow_primes r₁ r₂ hp_pr hq_pr (fun h => hqp (Subtype.ext h.symm))
      have hd1 : orderOf c_q ∣ (p : ℕ) ^ r₁ := orderOf_dvd_of_pow_eq_one hpow1
      have hd2 : orderOf c_q ∣ (q : ℕ) ^ r₂ := orderOf_dvd_of_pow_eq_one hr₂
      have hc1 : c_q = 1 :=
        orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2))
      exact congrArg Additive.ofMul hc1
    let inc : (ψOf i p).ker →* ↥(A_p p) := (proj_A p).comp liftM
    refine ⟨inc, fun k => ?_⟩
    have hupd : Multiplicative.ofAdd (Function.update (0 : M) p (Additive.ofMul (inc k))) = liftM k := by
      apply Multiplicative.toAdd.injective
      funext q
      by_cases hqp : q = p
      · subst hqp
        change Function.update (0 : M) q (Additive.ofMul (inc k)) q =
          (Multiplicative.toAdd (liftM k)) q
        rw [Function.update_self]
        rfl
      · change Function.update (0 : M) p (Additive.ofMul (inc k)) q =
          (Multiplicative.toAdd (liftM k)) q
        rw [Function.update_of_ne hqp, Pi.zero_apply, hvanish k q hqp]
    rw [hupd]
    have h := inl_equiv.apply_symm_apply ⟨m'Of i p k.1, by
      rw [(ext_i i).range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact congrArg Subtype.val k.2⟩
    exact (congrArg Subtype.val h).symm
  choose incOf hincOf using hex_inc
  let encode (i : ι) : LocalCode := fun p => ⟨ψOf i p, incOf i p⟩
  have hcard_code : Nat.card LocalCode ≤ n ^ (2 * μ) := by
    rw [Nat.card_pi]
    calc (∏ p : J, Nat.card (Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p))))
        ≤ ∏ p : J, (((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ *
            ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ) := by
          apply Finset.prod_le_prod'
          intro p _
          have hp_pr := Nat.prime_of_mem_primeFactors p.2
          have hfib_ψ : ∀ ψ : P p →* ↥(R_syl p : Subgroup Q),
              Nat.card (ψ.ker →* ↥(A_p p)) ≤ ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ := by
            intro ψ
            have hdvd_ker : Nat.card ψ.ker ∣ (p : ℕ) ^ n.factorization (p : ℕ) :=
              hP_card p ▸ ψ.ker.card_subgroup_dvd_card
            have hAp_le : Nat.card ↥(A_p p) ≤ (p : ℕ) ^ n.factorization (p : ℕ) :=
              (Subgroup.card_le_of_le le_top).trans
                (Subgroup.card_top.trans_le (hK_le p))
            exact (card_hom_from_pGroup_le hp_pr hdvd_ker (hμ_ge p)).trans
              (Nat.pow_le_pow_left hAp_le μ)
          have hψ_card : Nat.card (P p →* ↥(R_syl p : Subgroup Q)) ≤
              ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
            (card_hom_from_pGroup_le hp_pr (dvd_of_eq (hP_card p)) (hμ_ge p)).trans
              (Nat.pow_le_pow_left (hRsyl_card_le p) μ)
          calc Nat.card (Σ ψ : P p →* ↥(R_syl p : Subgroup Q), (ψ.ker →* ↥(A_p p)))
              ≤ Nat.card (P p →* ↥(R_syl p : Subgroup Q)) *
                  ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
                card_le_mul_of_fiber_le Sigma.fst _ (fun ψ => by
                  let eqv : {s : Σ ψ' : P p →* ↥(R_syl p : Subgroup Q), (ψ'.ker →* ↥(A_p p)) //
                      s.1 = ψ} ≃ (ψ.ker →* ↥(A_p p)) :=
                    { toFun := fun s => s.2 ▸ s.1.2
                      invFun := fun f => ⟨⟨ψ, f⟩, rfl⟩
                      left_inv := fun ⟨⟨_, _⟩, rfl⟩ => rfl
                      right_inv := fun _ => rfl }
                  exact (Nat.card_congr eqv).trans_le (hfib_ψ ψ))
            _ ≤ ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ *
                  ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
                Nat.mul_le_mul_right _ hψ_card
      _ = ∏ p : J, ((p : ℕ) ^ n.factorization (p : ℕ)) ^ (2 * μ) := by
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← pow_add, two_mul]
      _ = (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) ^ (2 * μ) := prod_pow_univ _ _
      _ = n ^ (2 * μ) := by rw [hprod_n]
  refine ⟨LocalCode, finCode, encode, hcard_code, fun i₁ i₂ hloc => ?_⟩
  exact iso_of_same_local_code P K_grp hK_pg Q R_syl (ext_i i₁) (ext_i i₂)
    (hext_act i₁) (hext_act i₂) (m'Of i₁) (m'Of i₂) (ψOf i₁) (ψOf i₂)
    (hψ_surj i₁) (fun _ _ => rfl) (fun _ _ => rfl) (incOf i₁) (incOf i₂)
    (hincOf i₁) (hincOf i₂) (fun p => congrFun hloc p)

end OMA.SolvableNilpotentAssembly

theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  rintro ⟨C₂, D₂, hAutBound⟩
  refine ⟨C₂ + D₂ + 3, C₂, fun n hn => ?_⟩
  let TargetSet : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G ∧
      (∃ v : Fin (n.primeFactors.sup n.factorization + 1) → G,
        Subgroup.closure (Set.range v) = ⊤) ∧
      ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
        Subgroup.centralizer (F : Set G) ≤ F}
  have hsub_order : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet ⊆
      OMA.SolvableNilpotentAssembly.orderClasses n := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, hG.1, rfl⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn_gt1
  · have hle1 : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).ncard ≤ 1 := by
      calc (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).ncard
          ≤ (OMA.SolvableNilpotentAssembly.orderClasses 1).ncard :=
            Set.ncard_le_ncard hsub_order (OMA.SolvableNilpotentAssembly.orderClasses_finite 1)
        _ = g 1 := rfl
        _ = 1 := OMA.SolvableNilpotentAssembly.g_one_eq_one
    have hrhs1 : 1 ≤ 1 ^ ((C₂ + D₂ + 3) * ((1 : ℕ).primeFactors.sup (1 : ℕ).factorization) + C₂) *
        ∏ p ∈ (1 : ℕ).primeFactors, g (p ^ (1 : ℕ).factorization p) := by simp
    exact hle1.trans hrhs1
  · let J := n.primeFactors
    let μ := n.primeFactors.sup n.factorization
    let m := μ + 1
    have hm1 : 1 ≤ m := Nat.le_add_left 1 μ
    have hμ_ge : ∀ p : J, n.factorization (p : ℕ) ≤ μ :=
      fun p => Finset.le_sup (f := n.factorization) p.2
    have hprod_n : (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) = n := by
      rw [Finset.prod_coe_sort n.primeFactors (fun p => p ^ n.factorization p)]
      exact Nat.prod_factorization_pow_eq_self hn.ne'
    let ClassesT := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet)
    have hfin_order : (OMA.SolvableNilpotentAssembly.orderClasses n).Finite :=
      OMA.SolvableNilpotentAssembly.orderClasses_finite n
    have hfin_T : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).Finite :=
      hfin_order.subset hsub_order
    let _ : Finite ClassesT := hfin_T.to_subtype
    let Profile := ∀ p : J,
      ↥(OMA.SolvableNilpotentAssembly.orderClasses ((p : ℕ) ^ n.factorization (p : ℕ)))
    let _ : ∀ p : J,
        Finite ↥(OMA.SolvableNilpotentAssembly.orderClasses ((p : ℕ) ^ n.factorization (p : ℕ))) :=
      fun _ => (OMA.SolvableNilpotentAssembly.orderClasses_finite _).to_subtype
    let _ : Finite Profile := Pi.finite
    have hProfile_card : Nat.card Profile = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
      rw [Nat.card_pi, Finset.prod_coe_sort n.primeFactors
        (fun p => Nat.card ↥(OMA.SolvableNilpotentAssembly.orderClasses (p ^ n.factorization p)))]
      exact Finset.prod_congr rfl fun _ _ => Nat.card_coe_set_eq _
    let repG (z : ClassesT) : FiniteGrp.{0} := z.2.choose
    have hrep_mem : ∀ z : ClassesT, repG z ∈ TargetSet := fun z => z.2.choose_spec.1
    have hrep_cls : ∀ z : ClassesT, OMA.SolvableNilpotentAssembly.cls (repG z) = z.1 :=
      fun z => z.2.choose_spec.2
    let sylRep (z : ClassesT) (p : J) : Sylow (p : ℕ) (repG z) := by
      haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
      exact default
    let profileOf (z : ClassesT) : Profile := fun p =>
      ⟨OMA.SolvableNilpotentAssembly.cls (FiniteGrp.of ↥(sylRep z p : Subgroup (repG z))), by
        have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        refine ⟨FiniteGrp.of ↥(sylRep z p : Subgroup (repG z)), ?_, rfl⟩
        change Nat.card ↥(sylRep z p : Subgroup (repG z)) = (p : ℕ) ^ n.factorization (p : ℕ)
        rw [Sylow.card_eq_multiplicity, (hrep_mem z).1]⟩
    have hProf_fiber : ∀ prof : Profile,
        Nat.card {z : ClassesT // profileOf z = prof} ≤
          n ^ ((C₂ + D₂ + 3) * μ + C₂) := by
      intro prof
      let P (p : J) : FiniteGrp.{0} := (prof p).2.choose
      have hP_card : ∀ p : J, Nat.card (P p) = (p : ℕ) ^ n.factorization (p : ℕ) :=
        fun p => (prof p).2.choose_spec.1
      have hP_cls : ∀ p : J, OMA.SolvableNilpotentAssembly.cls (P p) = (prof p).1 :=
        fun p => (prof p).2.choose_spec.2
      let ZProf := {z : ClassesT // profileOf z = prof}
      let _ : Finite ZProf := Finite.of_injective Subtype.val Subtype.val_injective
      have hex_mark : ∀ (z : ZProf) (p : J),
          ∃ mk_p : P p →* repG z.1, Function.Injective mk_p ∧
            mk_p.range = (sylRep z.1 p : Subgroup (repG z.1)) := by
        intro z p
        have hcls_eq : OMA.SolvableNilpotentAssembly.cls (P p) =
            OMA.SolvableNilpotentAssembly.cls (FiniteGrp.of ↥(sylRep z.1 p : Subgroup (repG z.1))) :=
          (hP_cls p).trans (congrArg Subtype.val (congrFun z.2 p)).symm
        let iso_p : P p ≃* ↥(sylRep z.1 p : Subgroup (repG z.1)) :=
          ((inducedFunctor FiniteGrp.toGrp).mapIso
            (Classical.choice (Quotient.exact hcls_eq))).groupIsoToMulEquiv
        let mk_p : P p →* repG z.1 :=
          (sylRep z.1 p : Subgroup (repG z.1)).subtype.comp iso_p.toMonoidHom
        refine ⟨mk_p, Subtype.val_injective.comp iso_p.injective, ?_⟩
        ext x
        simp only [mk_p, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype]
        exact ⟨fun ⟨y, hy⟩ => hy ▸ (iso_p y).2, fun hx => ⟨iso_p.symm ⟨x, hx⟩, by simp⟩⟩
      choose markZ hmarkZ_inj hmarkZ_range using hex_mark
      let vZ (z : ZProf) : Fin m → repG z.1 := (hrep_mem z.1).2.2.1.choose
      have hvZ_gen : ∀ z : ZProf, Subgroup.closure (Set.range (vZ z)) = ⊤ :=
        fun z => (hrep_mem z.1).2.2.1.choose_spec
      let FZ (z : ZProf) : Subgroup (repG z.1) := (hrep_mem z.1).2.2.2.choose
      have hFZ_spec : ∀ z : ZProf, (FZ z).Normal ∧ Group.IsNilpotent (FZ z) ∧
          Subgroup.centralizer (FZ z : Set (repG z.1)) ≤ FZ z :=
        fun z => (hrep_mem z.1).2.2.2.choose_spec
      have hdecompZ : ∀ z : ZProf,
          ∃ N_G : ∀ _p : J, Subgroup (repG z.1),
            (∀ p, N_G p ≤ FZ z) ∧ (∀ p, (N_G p).Normal) ∧
            (∀ p : J, IsPGroup (p : ℕ) (N_G p)) ∧
            (∀ (p : J) (Q : Subgroup (FZ z)),
              IsPGroup (p : ℕ) Q → Q.map (FZ z).subtype ≤ N_G p) ∧
            (⨆ p : J, N_G p) = FZ z ∧
            (∀ p q : J, p ≠ q → ∀ x ∈ N_G p, ∀ y ∈ N_G q, x * y = y * x) := by
        intro z
        let _ : (FZ z).Normal := (hFZ_spec z).1
        let _ : Group.IsNilpotent (FZ z) := (hFZ_spec z).2.1
        exact OMA.SolvableNilpotentAssembly.nilpotent_sylow_decomp (hrep_mem z.1).1 (FZ z)
      choose NZ hNZ_leF hNZ_norm hNZ_pg hNZ_max hNZ_sup hNZ_comm using hdecompZ
      have hNZ_le_mark : ∀ (z : ZProf) (p : J), NZ z p ≤ (markZ z p).range := by
        intro z p
        have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        let _ : (NZ z p).Normal := hNZ_norm z p
        rw [hmarkZ_range z p]
        exact (hNZ_pg z p).le_sylow_of_normal (sylRep z.1 p)
      let KType := ∀ p : J, {K : Subgroup (P p) // K.Normal}
      let _ : ∀ p : J, Finite (Subgroup (P p)) := fun p =>
        Finite.of_injective (fun K : Subgroup (P p) => (K : Set (P p))) SetLike.coe_injective
      let _ : ∀ p : J, Finite {K : Subgroup (P p) // K.Normal} := fun _ =>
        Finite.of_injective Subtype.val Subtype.val_injective
      let _ : Finite KType := Pi.finite
      let kOf (z : ZProf) : KType := fun p =>
        ⟨(NZ z p).comap (markZ z p), ⟨fun x hx g => by
          change markZ z p (g * x * g⁻¹) ∈ NZ z p
          rw [map_mul, map_mul, map_inv]
          exact (hNZ_norm z p).conj_mem _ hx _⟩⟩
      have hKType_card : Nat.card KType ≤ n ^ μ := by
        rw [Nat.card_pi]
        calc (∏ p : J, Nat.card {K : Subgroup (P p) // K.Normal})
            ≤ ∏ p : J, (Nat.card (P p)) ^ μ :=
              Finset.prod_le_prod' fun p _ =>
                OMA.SolvableNilpotentAssembly.card_normal_subgroups_le
                  (Nat.prime_of_mem_primeFactors p.2) (hP_card p) (hμ_ge p)
          _ = ∏ p : J, ((p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
              Finset.prod_congr rfl fun p _ => by rw [hP_card p]
          _ = (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) ^ μ :=
              OMA.SolvableNilpotentAssembly.prod_pow_univ _ _
          _ = n ^ μ := by rw [hprod_n]
      have hK_fiber : ∀ K : KType,
          Nat.card {z : ZProf // kOf z = K} ≤ n ^ ((C₂ + D₂ + 2) * μ + C₂) := by
        intro K
        let ZK := {z : ZProf // kOf z = K}
        let _ : Finite ZK := Finite.of_injective Subtype.val Subtype.val_injective
        let K_grp (p : J) : FiniteGrp.{0} := FiniteGrp.of ↥(K p).1
        let S_K (p : J) : Subgroup (MulAut (K_grp p)) :=
          (@MulAut.conjNormal (P p) _ (K p).1 (K p).2).range
        have hKgrp_pg : ∀ p : J, IsPGroup (p : ℕ) (K_grp p) :=
          fun p => (IsPGroup.of_card (hP_card p)).to_subgroup (K p).1
        have hKgrp_le : ∀ p : J, Nat.card (K_grp p) ≤ (p : ℕ) ^ n.factorization (p : ℕ) :=
          fun p => (Subgroup.card_le_of_le (le_top : (K p).1 ≤ ⊤)).trans_eq
            (Subgroup.card_top.trans (hP_card p))
        have hex_μ : ∀ (z : ZK) (p : J),
            ∃ μ_p : K_grp p ≃* NZ z.1 p,
              ∀ k : K_grp p, (μ_p k : repG z.1.1) = markZ z.1 p k.1 := by
          intro z p
          have hk_eq : (NZ z.1 p).comap (markZ z.1 p) = (K p).1 :=
            congrArg Subtype.val (congrFun z.2 p)
          let f_μ : K_grp p →* NZ z.1 p :=
            { toFun := fun k => ⟨markZ z.1 p k.1, hk_eq.ge k.2⟩
              map_one' := Subtype.ext (map_one _)
              map_mul' := fun a b => Subtype.ext (map_mul _ a.1 b.1) }
          have hbij : Function.Bijective f_μ := by
            constructor
            · intro a b h
              exact Subtype.ext (hmarkZ_inj z.1 p (congrArg Subtype.val h))
            · intro y
              obtain ⟨x, hx⟩ := hNZ_le_mark z.1 p y.2
              have hx_mem : x ∈ (K p).1 := by
                rw [← hk_eq]
                change markZ z.1 p x ∈ NZ z.1 p
                rw [hx]
                exact y.2
              exact ⟨⟨x, hx_mem⟩, Subtype.ext hx⟩
          exact ⟨MulEquiv.ofBijective f_μ hbij, fun _ => rfl⟩
        choose μZ hμZ using hex_μ
        let ValidAut (p : J) :=
          {u : Fin m → MulAut (K_grp p) //
            Group.IsSolvable (Subgroup.closure (Set.range u)) ∧
            S_K p ≤ Subgroup.closure (Set.range u) ∧
            ¬ (p : ℕ) ∣ ((S_K p).subgroupOf (Subgroup.closure (Set.range u))).index}
        let UType := ∀ p : J, ValidAut p
        let _ : ∀ p : J, Finite (MulAut (K_grp p)) := fun _ =>
          Finite.of_injective (fun φ => (φ : _ → _)) DFunLike.coe_injective
        let _ : ∀ p : J, Finite (ValidAut p) := fun _ =>
          Finite.of_injective Subtype.val Subtype.val_injective
        let _ : Finite UType := Pi.finite
        let αZ (z : ZK) (p : J) : repG z.1.1 →* MulAut (K_grp p) :=
          @OMA.SolvableNilpotentAssembly.conjViaIso (repG z.1.1) (K_grp p) _ _
            (NZ z.1 p) (hNZ_norm z.1 p) (μZ z p)
        have hα_mark : ∀ (z : ZK) (p : J),
            (αZ z p).comp (markZ z.1 p) = @MulAut.conjNormal (P p) _ (K p).1 (K p).2 := by
          intro z p
          let _ : (NZ z.1 p).Normal := hNZ_norm z.1 p
          ext x k
          apply Subtype.ext
          apply hmarkZ_inj z.1 p
          have h1 := OMA.SolvableNilpotentAssembly.conjViaIso_apply (NZ z.1 p) (μZ z p)
            (markZ z.1 p x) k
          rw [hμZ z p, hμZ z p] at h1
          exact h1.trans (by
            change _ = markZ z.1 p (x * k.1 * x⁻¹)
            simp [map_mul, map_inv])
        let uOf (z : ZK) : UType := fun p => by
          let u : Fin m → MulAut (K_grp p) := fun i => αZ z p (vZ z.1 i)
          have hcl_eq : Subgroup.closure (Set.range u) = (αZ z p).range := by
            have h := OMA.SolvableNilpotentAssembly.subgroup_map_closure (αZ z p) (Set.range (vZ z.1))
            rw [hvZ_gen z.1, OMA.SolvableNilpotentAssembly.subgroup_map_top] at h
            rw [h]
            congr 1
            ext φ
            simp [u]
          have hsol : Group.IsSolvable (Subgroup.closure (Set.range u)) := by
            rw [hcl_eq]
            let _ : Group.IsSolvable (repG z.1.1) := (hrep_mem z.1.1).2.1
            exact Group.isSolvable_of_surjective (f := (αZ z p).rangeRestrict)
              (αZ z p).rangeRestrict_surjective
          have hSK_eq : S_K p = ((markZ z.1 p).range).map (αZ z p) := by
            ext φ
            simp only [S_K, MonoidHom.mem_range, Subgroup.mem_map, ← hα_mark z p]
            exact ⟨fun ⟨x, hx⟩ => ⟨markZ z.1 p x, ⟨x, rfl⟩, hx⟩,
              fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, hx⟩⟩
          have hSK_le : S_K p ≤ Subgroup.closure (Set.range u) := by
            rw [hcl_eq, hSK_eq]
            rintro _ ⟨x, _, rfl⟩
            exact ⟨x, rfl⟩
          have hSK_idx : ¬ (p : ℕ) ∣ ((S_K p).subgroupOf (Subgroup.closure (Set.range u))).index := by
            have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
            let π_u : repG z.1.1 →* Subgroup.closure (Set.range u) :=
              { toFun := fun g => ⟨αZ z p g, hcl_eq.ge ⟨g, rfl⟩⟩
                map_one' := by ext; simp
                map_mul' := fun a b => by ext; simp }
            have hsurj_u : Function.Surjective π_u := by
              intro y
              obtain ⟨g, hgy⟩ := hcl_eq.le y.2
              exact ⟨g, Subtype.ext hgy⟩
            have hmap_syl : ((sylRep z.1.1 p : Subgroup (repG z.1.1)).map π_u) =
                (S_K p).subgroupOf (Subgroup.closure (Set.range u)) := by
              rw [← hmarkZ_range z.1 p, hSK_eq]
              ext y
              simp only [π_u, Subgroup.mem_map, Subgroup.mem_subgroupOf, MonoidHom.mem_range,
                Subtype.ext_iff]
              exact ⟨fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨markZ z.1 p x, ⟨x, rfl⟩, h⟩,
                fun ⟨_, ⟨x, rfl⟩, h⟩ => ⟨markZ z.1 p x, ⟨x, rfl⟩, h⟩⟩
            rw [← hmap_syl]
            exact OMA.SolvableNilpotentAssembly.not_dvd_index_map_of_surjective
              π_u hsurj_u _ (sylRep z.1.1 p).not_dvd_index
          exact ⟨u, hsol, hSK_le, hSK_idx⟩
        have hUType_card : Nat.card UType ≤ n ^ ((C₂ + D₂) * μ + C₂) := by
          rw [Nat.card_pi]
          calc (∏ p : J, Nat.card (ValidAut p))
              ≤ ∏ p : J, ((p : ℕ) ^ n.factorization (p : ℕ)) ^ ((C₂ + D₂) * μ + C₂) := by
                apply Finset.prod_le_prod'
                intro p _
                have hp := Nat.prime_of_mem_primeFactors p.2
                have : Fact (p : ℕ).Prime := ⟨hp⟩
                obtain ⟨f_p, hf_p⟩ := (hKgrp_pg p).exists_card_eq
                have hfe : f_p ≤ n.factorization (p : ℕ) :=
                  (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
                    (hf_p ▸ hP_card p ▸ (K p).1.card_subgroup_dvd_card)
                have hSdvd : Nat.card (S_K p) ∣ (p : ℕ) ^ n.factorization (p : ℕ) := by
                  rw [← hP_card p]
                  let f_conj := @MulAut.conjNormal (P p) _ (K p).1 (K p).2
                  have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup f_conj.ker
                  have hquot : Nat.card (P p ⧸ f_conj.ker) = Nat.card (S_K p) :=
                    Nat.card_congr (QuotientGroup.quotientKerEquivRange f_conj).toEquiv
                  rw [hquot] at hmul
                  exact ⟨Nat.card f_conj.ker, hmul⟩
                have hb := hAutBound (p : ℕ) f_p (n.factorization (p : ℕ)) m hp hfe hm1
                  (K_grp p) (S_K p) hf_p hSdvd
                refine hb.trans ?_
                rw [← pow_mul]
                apply Nat.pow_le_pow_right hp.pos
                have he_μ : n.factorization (p : ℕ) ≤ μ := hμ_ge p
                have h1 : D₂ * n.factorization (p : ℕ) ≤ D₂ * μ := Nat.mul_le_mul_left D₂ he_μ
                dsimp [m]
                nlinarith
            _ = (∏ p : J, (p : ℕ) ^ n.factorization (p : ℕ)) ^ ((C₂ + D₂) * μ + C₂) :=
                OMA.SolvableNilpotentAssembly.prod_pow_univ _ _
            _ = n ^ ((C₂ + D₂) * μ + C₂) := by rw [hprod_n]
        have hU_fiber : ∀ u : UType, Nat.card {z : ZK // uOf z = u} ≤ n ^ (2 * μ) := by
          intro u
          let ZU := {z : ZK // uOf z = u}
          let _ : Finite ZU := Finite.of_injective Subtype.val Subtype.val_injective
          by_cases hneU : Nonempty ZU
          swap
          · have hemp : IsEmpty ZU := ⟨fun x => hneU ⟨x⟩⟩
            rw [Nat.card_eq_zero.mpr (.inl hemp)]
            exact Nat.zero_le _
          let w_prod : Fin m → ∀ p : J, MulAut (K_grp p) := fun i p => (u p).1 i
          let Q : Subgroup (∀ p : J, MulAut (K_grp p)) := Subgroup.closure (Set.range w_prod)
          have hextZ : ∀ z : ZU,
              ∃ ext : GroupExtension
                  (Multiplicative (∀ p : J, Additive ↥(Subgroup.center (K_grp p))))
                  (repG z.1.1.1) Q,
                ∀ (σ : ext.Section) (q : Q)
                  (a : ∀ p : J, Additive ↥(Subgroup.center (K_grp p))),
                    σ q * ext.inl (Multiplicative.ofAdd a) =
                      ext.inl (Multiplicative.ofAdd
                        (@SMul.smul Q _ (OMA.SolvableNilpotentAssembly.piCenterAction Q).toSMul q a)) *
                        σ q := by
            intro z
            obtain ⟨ext, _, hact⟩ := OMA.SolvableNilpotentAssembly.build_group_extension
              hn K_grp hKgrp_pg w_prod (hrep_mem z.1.1.1).1 (vZ z.1.1) (hvZ_gen z.1.1)
              (FZ z.1.1) (hFZ_spec z.1.1).2.2 (NZ z.1.1) (hNZ_leF z.1.1) (hNZ_norm z.1.1)
              (hNZ_max z.1.1) (hNZ_sup z.1.1) (hNZ_comm z.1.1) (μZ z.1)
              (fun i p => congrFun (congrArg Subtype.val (congrFun z.2 p)) i)
            exact ⟨ext, hact⟩
          choose extZ hextZ_act using hextZ
          obtain ⟨Code, _, encode, hCode_card, hCode_iso⟩ :=
            @OMA.SolvableNilpotentAssembly.local_sylow_code_bound
              n μ hn hμ_ge hprod_n P hP_card K_grp hKgrp_pg hKgrp_le Q ZU _ hneU
              (fun z => repG z.1.1.1) (fun z => (hrep_mem z.1.1.1).1)
              (fun z p => sylRep z.1.1.1 p) (fun z p => markZ z.1.1 p)
              (fun z p => hmarkZ_inj z.1.1 p) (fun z p => hmarkZ_range z.1.1 p)
              extZ hextZ_act
          have henc_inj : Function.Injective encode := by
            intro z₁ z₂ heq
            obtain ⟨e_iso⟩ := hCode_iso z₁ z₂ heq
            have hcls12 : z₁.1.1.1 = z₂.1.1.1 := by
              apply Subtype.ext
              rw [← hrep_cls z₁.1.1.1, ← hrep_cls z₂.1.1.1]
              exact OMA.SolvableNilpotentAssembly.cls_eq_of_mulEquiv e_iso
            exact Subtype.ext (Subtype.ext (Subtype.ext hcls12))
          exact (Nat.card_le_card_of_injective encode henc_inj).trans hCode_card
        calc Nat.card ZK
            ≤ Nat.card UType * n ^ (2 * μ) :=
              OMA.SolvableNilpotentAssembly.card_le_mul_of_fiber_le uOf _ hU_fiber
          _ ≤ n ^ ((C₂ + D₂) * μ + C₂) * n ^ (2 * μ) :=
              Nat.mul_le_mul_right _ hUType_card
          _ = n ^ ((C₂ + D₂ + 2) * μ + C₂) := by
              rw [← pow_add]
              congr 1
              ring
      calc Nat.card ZProf
          ≤ Nat.card KType * n ^ ((C₂ + D₂ + 2) * μ + C₂) :=
            OMA.SolvableNilpotentAssembly.card_le_mul_of_fiber_le kOf _ hK_fiber
        _ ≤ n ^ μ * n ^ ((C₂ + D₂ + 2) * μ + C₂) :=
            Nat.mul_le_mul_right _ hKType_card
        _ = n ^ ((C₂ + D₂ + 3) * μ + C₂) := by
            rw [← pow_add]
            congr 1
            ring
    calc (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' TargetSet).ncard
        = Nat.card ClassesT := (Nat.card_coe_set_eq _).symm
      _ ≤ Nat.card Profile * n ^ ((C₂ + D₂ + 3) * μ + C₂) :=
          OMA.SolvableNilpotentAssembly.card_le_mul_of_fiber_le profileOf _ hProf_fiber
      _ = n ^ ((C₂ + D₂ + 3) * μ + C₂) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
          rw [hProfile_card, mul_comm]
