import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-!
# Galois descent of the quotient by doubling

The kernel of the map on quotients embeds into functions from the Galois group
to the extension's 2-torsion. A kernel representative admits a half over the
extension. Equal conjugate differences make the difference of two halves
rational, so the two representatives determine the same kernel class.
-/

private theorem finiteTwoQuotientOfFixed {A B G : Type*} [AddCommGroup A]
    [AddCommGroup B] [Finite G] (i : A →+ B) (hi : Function.Injective i)
    (action : G → B →+ B)
    (fixed : ∀ b : B, (∀ g, action g b = b) ↔ b ∈ i.range)
    (hB : Finite (B ⧸ (nsmulAddMonoidHom (α := B) 2).range))
    (hT : Finite {b : B // (2 : ℕ) • b = 0}) :
    Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) := by
  classical
  let A₂ := (nsmulAddMonoidHom (α := A) 2).range
  let B₂ := (nsmulAddMonoidHom (α := B) 2).range
  have hmap : A₂ ≤ B₂.comap i := by
    rintro _ ⟨a, rfl⟩
    exact ⟨i a, (map_nsmul i 2 a).symm⟩
  let j : (A ⧸ A₂) →+ (B ⧸ B₂) := QuotientAddGroup.map A₂ B₂ i hmap
  have lift (x : j.ker) :
      ∃ a : A, ∃ b : B, QuotientAddGroup.mk' A₂ a = x.val ∧ i a = (2 : ℕ) • b := by
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective A₂ x.val
    have hq : QuotientAddGroup.mk' B₂ (i a) = 0 := by
      change j (QuotientAddGroup.mk' A₂ a) = 0
      rw [ha]
      exact x.property
    obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff (i a)).mp hq
    exact ⟨a, b, ha, hb.symm⟩
  choose a b hqa hab using lift
  let d (x : j.ker) (g : G) : {b : B // (2 : ℕ) • b = 0} :=
    ⟨action g (b x) - b x, by
      have hf := (fixed (i (a x))).mpr ⟨a x, rfl⟩ g
      rw [nsmul_sub, ← map_nsmul, ← hab x, hf, sub_self]⟩
  have hd : Function.Injective d := by
    intro x y h
    have hfixed (g : G) : action g (b x - b y) = b x - b y := by
      have he := congrArg Subtype.val (congrFun h g)
      change action g (b x) - b x = action g (b y) - b y at he
      rw [map_sub]
      calc
        action g (b x) - action g (b y) =
            (action g (b x) - b x) - (action g (b y) - b y) + (b x - b y) := by abel
        _ = b x - b y := by rw [he, sub_self, zero_add]
    obtain ⟨c, hc⟩ := (fixed (b x - b y)).mp hfixed
    have hc' : (2 : ℕ) • c = a x - a y := by
      apply hi
      rw [map_nsmul, hc, nsmul_sub, ← hab x, ← hab y, map_sub]
    have hzero : QuotientAddGroup.mk' A₂ (a x - a y) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨c, hc'⟩
    rw [map_sub, hqa x, hqa y] at hzero
    exact Subtype.ext (sub_eq_zero.mp hzero)
  let : Finite j.ker := Finite.of_injective d hd
  let : Fintype j.ker := Fintype.ofFinite _
  let : Fintype (B ⧸ B₂) := Fintype.ofFinite _
  let : Fintype (A ⧸ A₂) := AddGroup.fintypeOfKerOfCodom j
  infer_instance

open WeierstrassCurve WeierstrassCurve.Affine

private theorem finiteTwoTorsion {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (W : WeierstrassCurve.Affine K) : Finite {P : W.Point // (2 : ℕ) • P = 0} := by
  classical
  let p : Polynomial K :=
    Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C W.b₂ * Polynomial.X ^ 2 +
      Polynomial.C (2 * W.b₄) * Polynomial.X + Polynomial.C W.b₆
  have hp : p ≠ 0 := by
    intro h
    have h4 : p.coeff 3 = 4 := by simp [p, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [h, Polynomial.coeff_zero] at h4
    exact (by norm_num : (0 : K) ≠ 4) h4
  let : Finite {x : K // Polynomial.IsRoot p x} :=
    (Polynomial.finite_setOfPred_isRoot hp).to_subtype
  have negFixed {P : W.Point} (h : (2 : ℕ) • P = 0) : -P = P := by
    have hz : P + P = 0 := by simpa only [two_nsmul] using h
    have he := congrArg (fun x : W.Point => -P + x) hz
    simpa [← add_assoc] using he.symm
  have rootOf {x y : K} {h : W.Nonsingular x y}
      (hP : (2 : ℕ) • Point.some x y h = 0) : Polynomial.IsRoot p x := by
    have hn := negFixed hP
    rw [Point.neg_some, Point.some.injEq] at hn
    have hy : 2 * y + W.a₁ * x + W.a₃ = 0 := by
      dsimp only [negY] at hn
      linear_combination -hn.2
    have he := h.1
    rw [Affine.equation_iff] at he
    change p.eval x = 0
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    linear_combination -4 * he + (2 * y + W.a₁ * x + W.a₃) * hy
  let encode : {P : W.Point // (2 : ℕ) • P = 0} → Option {x : K // Polynomial.IsRoot p x}
    | ⟨Point.zero, _⟩ => none
    | ⟨Point.some x y h, hP⟩ => some ⟨x, rootOf hP⟩
  apply Finite.of_injective encode
  rintro ⟨P, hP⟩ ⟨Q, hQ⟩ h
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y hQ' => cases h
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => cases h
    | some x₂ y₂ h₂ =>
      have hx : x₁ = x₂ := congrArg Subtype.val (Option.some.inj h)
      rcases (Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx with he | he
      · exact Subtype.ext he
      · exact Subtype.ext (he.trans (negFixed hQ))

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H1_R1.H3 := by
  intro E elliptic L field numberField eq galois hfinite
  let i : E.Point →+ (E.baseChange L).toAffine.Point := Point.baseChange (W' := E) ℚ L
  let action : (L ≃ₐ[ℚ] L) → (E.baseChange L).toAffine.Point →+
      (E.baseChange L).toAffine.Point := fun g => Point.map (W' := E) g.toAlgHom
  have fixed (b : (E.baseChange L).toAffine.Point) :
      (∀ g, action g b = b) ↔ b ∈ i.range := by
    constructor
    · intro hb
      cases b with
      | zero => exact ⟨0, map_zero i⟩
      | some x y hs =>
        have hxy (g : L ≃ₐ[ℚ] L) : g x = x ∧ g y = y := by
          simpa only [action, Point.map_some, Point.some.injEq, AlgEquiv.coe_toAlgHom] using hb g
        obtain ⟨x₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2
          (fun g => (hxy g).1)
        obtain ⟨y₀, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).2
          (fun g => (hxy g).2)
        let f := Algebra.ofId ℚ L
        have hs₀ := (Affine.baseChange_nonsingular (W := E) f.injective x₀ y₀).mp hs
        exact ⟨Point.some x₀ y₀ hs₀, rfl⟩
    · rintro ⟨a, rfl⟩ g
      exact Point.map_baseChange (W' := E) g.toAlgHom a
  exact finiteTwoQuotientOfFixed i (Point.map_injective _) action fixed hfinite (finiteTwoTorsion _)
