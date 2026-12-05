import OMAStatements.S_mo_369804
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Ring.Abs

namespace OMA.P_mo_369804

open OMA.S_mo_369804
open scoped Classical

/-! ### Section 1: Length-grading of `PathAlgebra` and characterization of `idealPow` -/

private lemma single_mul_single {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    (u v v' w : V) (p : Quiver.Path u v) (q : Quiver.Path v' w) (a b : K) :
    (Finsupp.single ⟨u, v, p⟩ a : PathAlgebra K V) * Finsupp.single ⟨v', w, q⟩ b =
      if h : v = v' then Finsupp.single ⟨u, w, p.comp (h ▸ q)⟩ (a * b) else 0 := by
  change pathMulLin (Finsupp.single ⟨u, v, p⟩ a) (Finsupp.single ⟨v', w, q⟩ b) = _
  simp only [pathMulLin, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply, pathConcat]
  split_ifs with h
  · simp [Finsupp.smul_single]
  · simp

private lemma path_split_left {V : Type} [Quiver V] {u v : V} (p : Quiver.Path u v)
    (hp : 1 ≤ p.length) :
    ∃ (w : V) (a : u ⟶ w) (q : Quiver.Path w v),
      p = a.toPath.comp q ∧ p.length = q.length + 1 := by
  induction p with
  | nil => simp at hp
  | @cons w₁ w₂ p' b ih =>
    cases p' with
    | nil =>
      exact ⟨w₂, b, Quiver.Path.nil, rfl, rfl⟩
    | cons p'' c =>
      have hlen : 1 ≤ (p''.cons c).length := by simp
      rcases ih hlen with ⟨w, a, q, hcomp, hqlen⟩
      refine ⟨w, a, q.cons b, ?_, ?_⟩
      · change (p''.cons c).cons b = (a.toPath.comp q).cons b
        rw [hcomp]
      · simp [hqlen]

private lemma path_split_at {V : Type} [Quiver V] :
    ∀ (k : ℕ) {u v : V} (p : Quiver.Path u v), k ≤ p.length →
      ∃ (w : V) (p₁ : Quiver.Path u w) (p₂ : Quiver.Path w v),
        p = p₁.comp p₂ ∧ p₁.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v p _
    exact ⟨u, Quiver.Path.nil, p, (Quiver.Path.nil_comp p).symm, rfl⟩
  | succ k ih =>
    intro u v p hp
    rcases path_split_left p (by omega) with ⟨w₁, a, q, rfl, hlen⟩
    rcases ih q (by omega) with ⟨w₂, q₁, q₂, rfl, hq₁⟩
    exact ⟨w₂, a.toPath.comp q₁, q₂, (Quiver.Path.comp_assoc _ _ _).symm, by simp [hq₁]; omega⟩

private noncomputable def lenGeIdeal (K V : Type) [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    (k : ℕ) : TwoSidedIdeal (PathAlgebra K V) :=
  TwoSidedIdeal.mk' { f : PathAlgebra K V | ∀ p, p.2.2.length < k → f p = 0 }
    (fun _ _ => rfl)
    (fun hx hy p hp => by simp [hx p hp, hy p hp])
    (fun hx p hp => by simp [hx p hp])
    (by
      intro x y hy p hp
      rw [← Finsupp.sum_single x, ← Finsupp.sum_single y]
      simp only [Finsupp.sum]
      rw [Finset.sum_mul, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.mul_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs_len : k ≤ s.2.2.length := by
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp hs) (hy s (by omega))
      rcases r with ⟨u₁, v₁, p₁⟩
      rcases s with ⟨u₂, v₂, p₂⟩
      dsimp only at hs_len
      rw [single_mul_single]
      split_ifs with heq
      · subst heq
        rw [Finsupp.single_apply]
        split_ifs with hpeq
        · subst hpeq
          simp only [Quiver.Path.length_comp] at hp
          omega
        · rfl
      · rfl)
    (by
      intro x y hx p hp
      rw [← Finsupp.sum_single x, ← Finsupp.sum_single y]
      simp only [Finsupp.sum]
      rw [Finset.sum_mul, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mul_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hr_len : k ≤ r.2.2.length := by
        by_contra hlt
        exact (Finsupp.mem_support_iff.mp hr) (hx r (by omega))
      rcases r with ⟨u₁, v₁, p₁⟩
      rcases s with ⟨u₂, v₂, p₂⟩
      dsimp only at hr_len
      rw [single_mul_single]
      split_ifs with heq
      · subst heq
        rw [Finsupp.single_apply]
        split_ifs with hpeq
        · subst hpeq
          simp only [Quiver.Path.length_comp] at hp
          omega
        · rfl
      · rfl)

private lemma mem_lenGeIdeal {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    {k : ℕ} {f : PathAlgebra K V} :
    f ∈ lenGeIdeal K V k ↔ ∀ p, p.2.2.length < k → f p = 0 := by
  change (∀ p, p.2.2.length < k → (f - 0) p = 0) ↔ _
  simp

private lemma mul_mem_lenGe {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    {a b : ℕ} {x y : PathAlgebra K V}
    (hx : x ∈ lenGeIdeal K V a) (hy : y ∈ lenGeIdeal K V b) :
    x * y ∈ lenGeIdeal K V (a + b) := by
  rw [mem_lenGeIdeal] at hx hy ⊢
  intro p hp
  rw [← Finsupp.sum_single x, ← Finsupp.sum_single y]
  simp only [Finsupp.sum]
  rw [Finset.sum_mul, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [Finset.mul_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hr_len : a ≤ r.2.2.length := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hr) (hx r (by omega))
  have hs_len : b ≤ s.2.2.length := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hs) (hy s (by omega))
  rcases r with ⟨u₁, v₁, p₁⟩
  rcases s with ⟨u₂, v₂, p₂⟩
  dsimp only at hr_len hs_len
  rw [single_mul_single]
  split_ifs with heq
  · subst heq
    rw [Finsupp.single_apply]
    split_ifs with hpeq
    · subst hpeq
      simp only [Quiver.Path.length_comp] at hp
      omega
    · rfl
  · rfl

private lemma idealPow_le_lenGe {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V] :
    ∀ k : ℕ, idealPow (arrowIdeal K V) k ≤ lenGeIdeal K V k := by
  have harrow : arrowIdeal K V ≤ lenGeIdeal K V 1 := by
    rw [arrowIdeal, TwoSidedIdeal.span_le]
    rintro x ⟨u, v, a, rfl⟩
    rw [SetLike.mem_coe, mem_lenGeIdeal]
    intro p hp
    rw [Finsupp.single_apply]
    split_ifs with heq
    · subst heq; simp at hp
    · rfl
  intro k
  induction k with
  | zero =>
    intro x _
    rw [mem_lenGeIdeal]
    intro p hp
    omega
  | succ k ih =>
    rw [idealPow, TwoSidedIdeal.span_le]
    rintro z ⟨x, hx, y, hy, rfl⟩
    have h1 : x ∈ lenGeIdeal K V 1 := harrow hx
    have hk : y ∈ lenGeIdeal K V k := ih hy
    have hmul := mul_mem_lenGe h1 hk
    simpa [Nat.add_comm] using hmul

private lemma single_mem_idealPow_of_length_ge {K V : Type} [Field K] [Fintype V] [DecidableEq V]
    [Quiver V] :
    ∀ (k : ℕ) {u v : V} (p : Quiver.Path u v), k ≤ p.length →
      (Finsupp.single ⟨u, v, p⟩ (1 : K) : PathAlgebra K V) ∈ idealPow (arrowIdeal K V) k := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _
    trivial
  | succ k ih =>
    intro u v p hp
    rcases path_split_left p (by omega) with ⟨w, a, q, rfl, hlen⟩
    have ha : (Finsupp.single ⟨u, w, a.toPath⟩ (1 : K) : PathAlgebra K V) ∈ arrowIdeal K V :=
      TwoSidedIdeal.subset_span ⟨u, w, a, rfl⟩
    have hq : (Finsupp.single ⟨w, v, q⟩ (1 : K) : PathAlgebra K V) ∈ idealPow (arrowIdeal K V) k :=
      ih q (by omega)
    have hmul : (Finsupp.single ⟨u, w, a.toPath⟩ (1 : K) : PathAlgebra K V) *
        Finsupp.single ⟨w, v, q⟩ (1 : K) = Finsupp.single ⟨u, v, a.toPath.comp q⟩ 1 := by
      rw [single_mul_single, dif_pos rfl, mul_one]
    rw [← hmul]
    exact TwoSidedIdeal.subset_span ⟨_, ha, _, hq, rfl⟩

private lemma lenGe_le_idealPow {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    (k : ℕ) : lenGeIdeal K V k ≤ idealPow (arrowIdeal K V) k := by
  intro f hf
  rw [mem_lenGeIdeal] at hf
  rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum]
  refine Finset.sum_induction (fun p => Finsupp.single p (f p))
    (fun x => x ∈ idealPow (arrowIdeal K V) k)
    (fun _ _ ha hb => TwoSidedIdeal.add_mem _ ha hb)
    (TwoSidedIdeal.zero_mem _) ?_
  intro p hp
  have hlen : k ≤ p.2.2.length := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hf p (by omega))
  have hsmul : (Finsupp.single p (f p) : PathAlgebra K V) =
      algebraMap K (PathAlgebra K V) (f p) * Finsupp.single p 1 := by
    rw [← Algebra.smul_def, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsmul]
  exact TwoSidedIdeal.mul_mem_left _ _ _ (single_mem_idealPow_of_length_ge k p.2.2 hlen)

private lemma idealPow_eq_lenGe {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    (k : ℕ) : idealPow (arrowIdeal K V) k = lenGeIdeal K V k :=
  le_antisymm (idealPow_le_lenGe k) (lenGe_le_idealPow k)

private lemma pow_mem_lenGe {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    {x : PathAlgebra K V} (hx : x ∈ lenGeIdeal K V 1) :
    ∀ n : ℕ, x ^ n ∈ lenGeIdeal K V n := by
  intro n
  induction n with
  | zero => intro _ hp; omega
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_lenGe ih hx

/-! ### Section 2: Counterexample quiver `Q0` on `Fin 2` over `ℚ` and ideal `I0` -/

private local instance instQuiverQ0 : Quiver (Fin 2) where
  Hom u v := Fin (if u = 0 then 2 else if v = 0 then 7 else 0)

private local instance instFiniteQ0Hom : ∀ u v : Fin 2, Finite (u ⟶ v) :=
  fun _ _ => inferInstanceAs (Finite (Fin _))

private abbrev Q0Path := Σ u v : Fin 2, Quiver.Path u v

private def ax : (0 : Fin 2) ⟶ (0 : Fin 2) := (0 : Fin 2)
private def ay : (0 : Fin 2) ⟶ (0 : Fin 2) := (1 : Fin 2)
private def ap1 : (0 : Fin 2) ⟶ (1 : Fin 2) := (0 : Fin 2)
private def ap2 : (0 : Fin 2) ⟶ (1 : Fin 2) := (1 : Fin 2)
private def aq (k : Fin 7) : (1 : Fin 2) ⟶ (0 : Fin 2) := k

private def e0Path : Q0Path := ⟨0, 0, Quiver.Path.nil⟩
private def xPath : Q0Path := ⟨0, 0, ax.toPath⟩
private def yPath : Q0Path := ⟨0, 0, ay.toPath⟩
private def xxPath : Q0Path := ⟨0, 0, ax.toPath.comp ax.toPath⟩
private def xyPath : Q0Path := ⟨0, 0, ax.toPath.comp ay.toPath⟩
private def yxPath : Q0Path := ⟨0, 0, ay.toPath.comp ax.toPath⟩
private def yyPath : Q0Path := ⟨0, 0, ay.toPath.comp ay.toPath⟩
private def uPath (k : Fin 7) : Q0Path := ⟨0, 0, ap1.toPath.comp (aq k).toPath⟩
private def vPath (k : Fin 7) : Q0Path := ⟨0, 0, ap2.toPath.comp (aq k).toPath⟩

private lemma sigma_path_eq {V : Type} [Quiver V] {u v : V} {p q : Quiver.Path u v}
    (h : (⟨u, v, p⟩ : Σ a b : V, Quiver.Path a b) = ⟨u, v, q⟩) : p = q := by
  cases h; rfl

private lemma path_cons_eq {V : Type} [Quiver V] {u w₁ w₂ v : V}
    {p₁ : Quiver.Path u w₁} {a₁ : w₁ ⟶ v} {p₂ : Quiver.Path u w₂} {a₂ : w₂ ⟶ v}
    (h : p₁.cons a₁ = p₂.cons a₂) : w₁ = w₂ ∧ HEq p₁ p₂ ∧ HEq a₁ a₂ := by
  cases h; exact ⟨rfl, HEq.rfl, HEq.rfl⟩

private lemma uPath_eq_iff (j k : Fin 7) : uPath j = uPath k ↔ j = k := by
  constructor
  · intro h
    exact eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2
  · intro h; subst h; rfl

private lemma vPath_eq_iff (j k : Fin 7) : vPath j = vPath k ↔ j = k := by
  constructor
  · intro h
    exact eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2
  · intro h; subst h; rfl

private lemma uPath_ne_vPath (j k : Fin 7) : uPath j ≠ vPath k := by
  intro h
  have hmid : Quiver.Path.nil.cons ap1 = Quiver.Path.nil.cons ap2 :=
    eq_of_heq (path_cons_eq (sigma_path_eq h)).2.1
  have hap : ap1 = ap2 := eq_of_heq (path_cons_eq hmid).2.2
  exact (by decide : (0 : Fin 2) ≠ 1) hap

private lemma loop2_ne_via1 (a b : (0 : Fin 2) ⟶ (0 : Fin 2)) (c : (0 : Fin 2) ⟶ (1 : Fin 2))
    (d : (1 : Fin 2) ⟶ (0 : Fin 2)) :
    (⟨0, 0, a.toPath.comp b.toPath⟩ : Q0Path) ≠ ⟨0, 0, c.toPath.comp d.toPath⟩ := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (path_cons_eq (sigma_path_eq h)).1

private lemma loop2_eq_iff (a₁ b₁ a₂ b₂ : (0 : Fin 2) ⟶ (0 : Fin 2)) :
    (⟨0, 0, a₁.toPath.comp b₁.toPath⟩ : Q0Path) = ⟨0, 0, a₂.toPath.comp b₂.toPath⟩ ↔
      a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have hcons := path_cons_eq (sigma_path_eq h)
    have hmid : Quiver.Path.nil.cons a₁ = Quiver.Path.nil.cons a₂ := eq_of_heq hcons.2.1
    exact ⟨eq_of_heq (path_cons_eq hmid).2.2, eq_of_heq hcons.2.2⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma single_coeff_in_01n1 {K V : Type} [Field K] [Quiver V]
    (p : Σ u v : V, Quiver.Path u v) (q : Σ u v : V, Quiver.Path u v) :
    (Finsupp.single p (1 : K) : PathAlgebra K V) q ∈ ({-1, 0, 1} : Set K) := by
  rw [Finsupp.single_apply]
  split_ifs <;> simp

private lemma sub_two_single_coeff_in_01n1 {K V : Type} [Field K] [Quiver V]
    {p₁ p₂ : Σ u v : V, Quiver.Path u v} (h12 : p₁ ≠ p₂) (q : Σ u v : V, Quiver.Path u v) :
    ((Finsupp.single p₁ (1 : K) - Finsupp.single p₂ 1 : PathAlgebra K V)) q ∈ ({-1, 0, 1} : Set K) := by
  simp only [Finsupp.sub_apply, Finsupp.single_apply]
  by_cases h1 : p₁ = q
  · subst h1
    simp [h12.symm]
  · by_cases h2 : p₂ = q
    · subst h2
      simp [h1]
    · simp [h1, h2]

private lemma sub_three_single_coeff_in_01n1 {K V : Type} [Field K] [Quiver V]
    {p₁ p₂ p₃ : Σ u v : V, Quiver.Path u v} (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃)
    (q : Σ u v : V, Quiver.Path u v) :
    ((Finsupp.single p₁ (1 : K) - Finsupp.single p₂ 1 - Finsupp.single p₃ 1 : PathAlgebra K V)) q ∈
      ({-1, 0, 1} : Set K) := by
  simp only [Finsupp.sub_apply, Finsupp.single_apply]
  by_cases h1 : p₁ = q
  · subst h1
    simp [h12.symm, h13.symm]
  · by_cases h2 : p₂ = q
    · subst h2
      simp [h1, h23.symm]
    · by_cases h3 : p₃ = q
      · subst h3
        simp [h1, h2]
      · simp [h1, h2, h3]

private noncomputable def S0 : Set (PathAlgebra ℚ (Fin 2)) :=
  { r | ∃ p : Q0Path, p.2.2.length = 3 ∧ r = Finsupp.single p 1 } ∪
  { r | ∃ p : Q0Path, p.2.2.length = 2 ∧ (p.1 ≠ 0 ∨ p.2.1 ≠ 0) ∧ r = Finsupp.single p 1 } ∪
  { Finsupp.single yxPath 1,
    Finsupp.single yyPath 1 - Finsupp.single xyPath 1,
    Finsupp.single (uPath 0) 1 - Finsupp.single xyPath 1,
    Finsupp.single (vPath 0) 1 - Finsupp.single (uPath 0) 1,
    Finsupp.single xxPath 1 - Finsupp.single (uPath 6) 1 - Finsupp.single (vPath 6) 1 } ∪
  { r | ∃ k : Fin 6,
      r = Finsupp.single (uPath ⟨k.1 + 1, by omega⟩) 1 -
          Finsupp.single (uPath ⟨k.1, by omega⟩) 1 -
          Finsupp.single (vPath ⟨k.1, by omega⟩) 1 } ∪
  { r | ∃ k : Fin 6,
      r = Finsupp.single (vPath ⟨k.1 + 1, by omega⟩) 1 -
          Finsupp.single (uPath ⟨k.1 + 1, by omega⟩) 1 }

private noncomputable def I0 : TwoSidedIdeal (PathAlgebra ℚ (Fin 2)) :=
  TwoSidedIdeal.span S0

private lemma I0_hasCoeff : HasCoeffIn01Neg1 I0 := by
  refine ⟨S0, rfl, ?_⟩
  intro r hr q
  rcases hr with (((⟨p, _, rfl⟩ | ⟨p, _, _, rfl⟩) | hr_fin) | ⟨k, rfl⟩) | ⟨k, rfl⟩
  · exact single_coeff_in_01n1 p q
  · exact single_coeff_in_01n1 p q
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_fin
    rcases hr_fin with rfl | rfl | rfl | rfl | rfl
    · exact single_coeff_in_01n1 yxPath q
    · exact sub_two_single_coeff_in_01n1
        (fun h => (by decide : (1 : Fin 2) ≠ 0) ((loop2_eq_iff ay ay ax ay).mp h).1) q
    · exact sub_two_single_coeff_in_01n1 (loop2_ne_via1 ax ay ap1 (aq 0)).symm q
    · exact sub_two_single_coeff_in_01n1 (uPath_ne_vPath 0 0).symm q
    · exact sub_three_single_coeff_in_01n1
        (loop2_ne_via1 ax ax ap1 (aq 6))
        (loop2_ne_via1 ax ax ap2 (aq 6))
        (uPath_ne_vPath 6 6) q
  · exact sub_three_single_coeff_in_01n1
      (fun h => by have := (uPath_eq_iff _ _).mp h; simp [Fin.ext_iff] at this)
      (uPath_ne_vPath _ _)
      (uPath_ne_vPath _ _) q
  · exact sub_two_single_coeff_in_01n1 (uPath_ne_vPath _ _).symm q

private lemma single_mem_lenGe_of_len {K V : Type} [Field K] [Fintype V] [DecidableEq V] [Quiver V]
    {k : ℕ} {p : Σ u v : V, Quiver.Path u v} (h : k ≤ p.2.2.length) :
    (Finsupp.single p (1 : K) : PathAlgebra K V) ∈ lenGeIdeal K V k := by
  rw [mem_lenGeIdeal]
  intro q hq
  rw [Finsupp.single_apply]
  split_ifs with heq
  · subst heq; omega
  · rfl

private lemma I0_isAdmissible : IsAdmissible I0 := by
  refine ⟨3, by omega, ?_, ?_⟩
  · rw [idealPow_eq_lenGe]
    intro f hf
    rw [mem_lenGeIdeal] at hf
    rw [← Finsupp.sum_single f]
    simp only [Finsupp.sum]
    refine Finset.sum_induction (fun p => Finsupp.single p (f p))
      (fun x => x ∈ I0)
      (fun _ _ ha hb => TwoSidedIdeal.add_mem _ ha hb)
      (TwoSidedIdeal.zero_mem _) ?_
    intro p hp
    have hlen : 3 ≤ p.2.2.length := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hf p (by omega))
    rcases p with ⟨u, v, path⟩
    dsimp only at hlen
    rcases path_split_at 3 path hlen with ⟨w, p₁, p₂, rfl, hp₁⟩
    have hmem3 : (Finsupp.single ⟨u, w, p₁⟩ (1 : ℚ) : PathAlgebra ℚ (Fin 2)) ∈ I0 :=
      TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨u, w, p₁⟩, hp₁, rfl⟩))))
    have hfac : (Finsupp.single ⟨u, v, p₁.comp p₂⟩ (f ⟨u, v, p₁.comp p₂⟩) : PathAlgebra ℚ (Fin 2)) =
        (Finsupp.single ⟨u, w, p₁⟩ (1 : ℚ)) * (Finsupp.single ⟨w, v, p₂⟩ (f ⟨u, v, p₁.comp p₂⟩)) := by
      rw [single_mul_single, dif_pos rfl, one_mul]
    rw [hfac]
    exact TwoSidedIdeal.mul_mem_right _ _ _ hmem3
  · rw [idealPow_eq_lenGe, I0, TwoSidedIdeal.span_le]
    intro r hr
    rcases hr with (((⟨p, hp, rfl⟩ | ⟨p, hp, _, rfl⟩) | hr_fin) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · exact single_mem_lenGe_of_len (by omega)
    · exact single_mem_lenGe_of_len (by omega)
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_fin
      rcases hr_fin with rfl | rfl | rfl | rfl | rfl
      · exact single_mem_lenGe_of_len (by rfl)
      · exact TwoSidedIdeal.sub_mem _ (single_mem_lenGe_of_len (by rfl)) (single_mem_lenGe_of_len (by rfl))
      · exact TwoSidedIdeal.sub_mem _ (single_mem_lenGe_of_len (by rfl)) (single_mem_lenGe_of_len (by rfl))
      · exact TwoSidedIdeal.sub_mem _ (single_mem_lenGe_of_len (by rfl)) (single_mem_lenGe_of_len (by rfl))
      · exact TwoSidedIdeal.sub_mem _
          (TwoSidedIdeal.sub_mem _ (single_mem_lenGe_of_len (by rfl)) (single_mem_lenGe_of_len (by rfl)))
          (single_mem_lenGe_of_len (by rfl))
    · exact TwoSidedIdeal.sub_mem _
        (TwoSidedIdeal.sub_mem _ (single_mem_lenGe_of_len (by rfl)) (single_mem_lenGe_of_len (by rfl)))
        (single_mem_lenGe_of_len (by rfl))
    · exact TwoSidedIdeal.sub_mem _ (single_mem_lenGe_of_len (by rfl)) (single_mem_lenGe_of_len (by rfl))

private noncomputable def ψ0Basis (p : Q0Path) : ℚ :=
  if p = xyPath then 1
  else if p = yyPath then 1
  else if p = xxPath then 128
  else if h : ∃ k : Fin 7, p = uPath k then (2 : ℚ) ^ (Classical.choose h).1
  else if h : ∃ k : Fin 7, p = vPath k then (2 : ℚ) ^ (Classical.choose h).1
  else 0

private lemma ψ0Basis_xy : ψ0Basis xyPath = 1 := by simp [ψ0Basis]
private lemma ψ0Basis_yy : ψ0Basis yyPath = 1 := by
  have h : yyPath ≠ xyPath := fun h => (by decide : (1 : Fin 2) ≠ 0) ((loop2_eq_iff ay ay ax ay).mp h).1
  simp [ψ0Basis, h]
private lemma ψ0Basis_xx : ψ0Basis xxPath = 128 := by
  have h1 : xxPath ≠ xyPath := fun h => (by decide : (0 : Fin 2) ≠ 1) ((loop2_eq_iff ax ax ax ay).mp h).2
  have h2 : xxPath ≠ yyPath := fun h => (by decide : (0 : Fin 2) ≠ 1) ((loop2_eq_iff ax ax ay ay).mp h).1
  simp [ψ0Basis, h1, h2]
private lemma ψ0Basis_yx : ψ0Basis yxPath = 0 := by
  have h1 : yxPath ≠ xyPath := fun h => (by decide : (1 : Fin 2) ≠ 0) ((loop2_eq_iff ay ax ax ay).mp h).1
  have h2 : yxPath ≠ yyPath := fun h => (by decide : (0 : Fin 2) ≠ 1) ((loop2_eq_iff ay ax ay ay).mp h).2
  have h3 : yxPath ≠ xxPath := fun h => (by decide : (1 : Fin 2) ≠ 0) ((loop2_eq_iff ay ax ax ax).mp h).1
  have h4 : ¬ ∃ k : Fin 7, yxPath = uPath k := fun ⟨k, hk⟩ => loop2_ne_via1 ay ax ap1 (aq k) hk
  have h5 : ¬ ∃ k : Fin 7, yxPath = vPath k := fun ⟨k, hk⟩ => loop2_ne_via1 ay ax ap2 (aq k) hk
  simp [ψ0Basis, h1, h2, h3, h4, h5]
private lemma ψ0Basis_u (k : Fin 7) : ψ0Basis (uPath k) = (2 : ℚ) ^ k.1 := by
  have h1 : uPath k ≠ xyPath := (loop2_ne_via1 ax ay ap1 (aq k)).symm
  have h2 : uPath k ≠ yyPath := (loop2_ne_via1 ay ay ap1 (aq k)).symm
  have h3 : uPath k ≠ xxPath := (loop2_ne_via1 ax ax ap1 (aq k)).symm
  have hex : ∃ j : Fin 7, uPath k = uPath j := ⟨k, rfl⟩
  simp only [ψ0Basis, if_neg h1, if_neg h2, if_neg h3, dif_pos hex]
  have hch : Classical.choose hex = k := ((uPath_eq_iff _ _).mp (Classical.choose_spec hex)).symm
  rw [hch]
private lemma ψ0Basis_v (k : Fin 7) : ψ0Basis (vPath k) = (2 : ℚ) ^ k.1 := by
  have h1 : vPath k ≠ xyPath := (loop2_ne_via1 ax ay ap2 (aq k)).symm
  have h2 : vPath k ≠ yyPath := (loop2_ne_via1 ay ay ap2 (aq k)).symm
  have h3 : vPath k ≠ xxPath := (loop2_ne_via1 ax ax ap2 (aq k)).symm
  have h4 : ¬ ∃ j : Fin 7, vPath k = uPath j := fun ⟨j, hj⟩ => (uPath_ne_vPath j k) hj.symm
  have hex : ∃ j : Fin 7, vPath k = vPath j := ⟨k, rfl⟩
  simp only [ψ0Basis, if_neg h1, if_neg h2, if_neg h3, dif_neg h4, dif_pos hex]
  have hch : Classical.choose hex = k := ((vPath_eq_iff _ _).mp (Classical.choose_spec hex)).symm
  rw [hch]

private lemma ψ0Basis_eq_zero_of_ne (p : Q0Path)
    (hp : p.2.2.length ≠ 2 ∨ p.1 ≠ 0 ∨ p.2.1 ≠ 0) : ψ0Basis p = 0 := by
  have hnot : ∀ q : Q0Path, q.2.2.length = 2 → q.1 = 0 → q.2.1 = 0 → p ≠ q := by
    intro q h1 h2 h3 heq
    subst heq
    rcases hp with h | h | h <;> exact h (by assumption)
  have h1 : p ≠ xyPath := hnot xyPath rfl rfl rfl
  have h2 : p ≠ yyPath := hnot yyPath rfl rfl rfl
  have h3 : p ≠ xxPath := hnot xxPath rfl rfl rfl
  have h4 : ¬ ∃ k : Fin 7, p = uPath k := fun ⟨k, hk⟩ => hnot (uPath k) rfl rfl rfl hk
  have h5 : ¬ ∃ k : Fin 7, p = vPath k := fun ⟨k, hk⟩ => hnot (vPath k) rfl rfl rfl hk
  simp [ψ0Basis, h1, h2, h3, h4, h5]

private noncomputable def ψ0 : PathAlgebra ℚ (Fin 2) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ ψ0Basis

private lemma ψ0_single (p : Q0Path) (a : ℚ) : ψ0 (Finsupp.single p a) = a * ψ0Basis p := by
  simp [ψ0, Finsupp.linearCombination_single]

private lemma ψ0_eq_zero_of_lenGe3 {f : PathAlgebra ℚ (Fin 2)}
    (hf : f ∈ lenGeIdeal ℚ (Fin 2) 3) : ψ0 f = 0 := by
  rw [mem_lenGeIdeal] at hf
  rw [← Finsupp.sum_single f]
  simp only [Finsupp.sum, map_sum, ψ0_single]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hlen : 3 ≤ p.2.2.length := by
    by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hf p (by omega))
  rw [ψ0Basis_eq_zero_of_ne p (Or.inl (by omega)), mul_zero]

private lemma ψ0_mul_single_left {u v : Fin 2} (p : Quiver.Path u v) (a : ℚ)
    {f : PathAlgebra ℚ (Fin 2)} (hf : f ∈ lenGeIdeal ℚ (Fin 2) 2) (hψ : ψ0 f = 0) :
    ψ0 (Finsupp.single ⟨u, v, p⟩ a * f) = 0 := by
  by_cases hplen : p.length = 0
  · cases p with
    | nil =>
      by_cases hu0 : u = 0
      · subst hu0
        have hcomp : ψ0 (Finsupp.single ⟨0, 0, Quiver.Path.nil⟩ a * f) = a * ψ0 f := by
          rw [← Finsupp.sum_single f]
          simp only [Finsupp.sum, Finset.mul_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rcases r with ⟨r1, r2, rp⟩
          rw [single_mul_single]
          split_ifs with h0
          · subst h0; simp [ψ0_single, mul_assoc]
          · rw [map_zero, ψ0_single, ψ0Basis_eq_zero_of_ne ⟨r1, r2, rp⟩ (Or.inr (Or.inl (Ne.symm h0))),
              mul_zero, mul_zero]
        rw [hcomp, hψ, mul_zero]
      · rw [← Finsupp.sum_single f]
        simp only [Finsupp.sum, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with ⟨r1, r2, rp⟩
        rw [single_mul_single]
        split_ifs with h0
        · subst h0; rw [ψ0_single, ψ0Basis_eq_zero_of_ne _ (Or.inr (Or.inl hu0)), mul_zero]
        · exact map_zero ψ0
    | cons _ _ => simp at hplen
  · have h1 : (Finsupp.single ⟨u, v, p⟩ a : PathAlgebra ℚ (Fin 2)) ∈ lenGeIdeal ℚ (Fin 2) 1 := by
      rw [mem_lenGeIdeal]
      intro q hq
      rw [Finsupp.single_apply]
      split_ifs with heq
      · subst heq; simp at hq; exact absurd hq hplen
      · rfl
    exact ψ0_eq_zero_of_lenGe3 (mul_mem_lenGe h1 hf)

private lemma ψ0_mul_single_right {u v : Fin 2} (p : Quiver.Path u v) (a : ℚ)
    {f : PathAlgebra ℚ (Fin 2)} (hf : f ∈ lenGeIdeal ℚ (Fin 2) 2) (hψ : ψ0 f = 0) :
    ψ0 (f * Finsupp.single ⟨u, v, p⟩ a) = 0 := by
  by_cases hplen : p.length = 0
  · cases p with
    | nil =>
      by_cases hu0 : u = 0
      · subst hu0
        have hcomp : ψ0 (f * Finsupp.single ⟨0, 0, Quiver.Path.nil⟩ a) = a * ψ0 f := by
          rw [← Finsupp.sum_single f]
          simp only [Finsupp.sum, Finset.sum_mul, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rcases r with ⟨r1, r2, rp⟩
          rw [single_mul_single]
          split_ifs with h0
          · subst h0; simp [ψ0_single]; ring
          · rw [map_zero, ψ0_single, ψ0Basis_eq_zero_of_ne ⟨r1, r2, rp⟩ (Or.inr (Or.inr h0)),
              mul_zero, mul_zero]
        rw [hcomp, hψ, mul_zero]
      · rw [← Finsupp.sum_single f]
        simp only [Finsupp.sum, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rcases r with ⟨r1, r2, rp⟩
        rw [single_mul_single]
        split_ifs with h0
        · subst h0; rw [ψ0_single, ψ0Basis_eq_zero_of_ne _ (Or.inr (Or.inr hu0)), mul_zero]
        · exact map_zero ψ0
    | cons _ _ => simp at hplen
  · have h1 : (Finsupp.single ⟨u, v, p⟩ a : PathAlgebra ℚ (Fin 2)) ∈ lenGeIdeal ℚ (Fin 2) 1 := by
      rw [mem_lenGeIdeal]
      intro q hq
      rw [Finsupp.single_apply]
      split_ifs with heq
      · subst heq; simp at hq; exact absurd hq hplen
      · rfl
    exact ψ0_eq_zero_of_lenGe3 (mul_mem_lenGe hf h1)

private lemma ψ0_eq_zero_of_mem_I0 {f : PathAlgebra ℚ (Fin 2)} (hf : f ∈ I0) : ψ0 f = 0 := by
  let J : TwoSidedIdeal (PathAlgebra ℚ (Fin 2)) :=
    TwoSidedIdeal.mk' { g : PathAlgebra ℚ (Fin 2) | g ∈ lenGeIdeal ℚ (Fin 2) 2 ∧ ψ0 g = 0 }
      ⟨TwoSidedIdeal.zero_mem _, map_zero ψ0⟩
      (fun ⟨h1, h1'⟩ ⟨h2, h2'⟩ => ⟨TwoSidedIdeal.add_mem _ h1 h2, by rw [map_add, h1', h2', add_zero]⟩)
      (fun ⟨h1, h1'⟩ => ⟨TwoSidedIdeal.neg_mem _ h1, by rw [map_neg, h1', neg_zero]⟩)
      (fun {x y} ⟨hy, hy'⟩ => by
        refine ⟨TwoSidedIdeal.mul_mem_left _ x y hy, ?_⟩
        rw [← Finsupp.sum_single x]
        simp only [Finsupp.sum, Finset.sum_mul, map_sum]
        exact Finset.sum_eq_zero fun r _ => ψ0_mul_single_left r.2.2 (x r) hy hy')
      (fun {x y} ⟨hx, hx'⟩ => by
        refine ⟨TwoSidedIdeal.mul_mem_right _ x y hx, ?_⟩
        rw [← Finsupp.sum_single y]
        simp only [Finsupp.sum, Finset.mul_sum, map_sum]
        exact Finset.sum_eq_zero fun r _ => ψ0_mul_single_right r.2.2 (y r) hx hx')
  have hmemJ : ∀ g : PathAlgebra ℚ (Fin 2), g ∈ J ↔ g ∈ lenGeIdeal ℚ (Fin 2) 2 ∧ ψ0 g = 0 := fun g => by
    change (g - 0 ∈ lenGeIdeal ℚ (Fin 2) 2 ∧ ψ0 (g - 0) = 0) ↔ _
    simp
  have hle : I0 ≤ J := by
    rw [I0, TwoSidedIdeal.span_le]
    intro r hr
    rw [SetLike.mem_coe, hmemJ]
    have hr2 : r ∈ lenGeIdeal ℚ (Fin 2) 2 := by
      have hsub := I0_isAdmissible.choose_spec.2.2
      rw [idealPow_eq_lenGe] at hsub
      exact hsub (TwoSidedIdeal.subset_span hr)
    refine ⟨hr2, ?_⟩
    rcases hr with (((⟨p, hp, rfl⟩ | ⟨p, _, hne, rfl⟩) | hr_fin) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · rw [ψ0_single, ψ0Basis_eq_zero_of_ne p (Or.inl (by omega)), mul_zero]
    · rw [ψ0_single, ψ0Basis_eq_zero_of_ne p (Or.inr hne), mul_zero]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr_fin
      rcases hr_fin with rfl | rfl | rfl | rfl | rfl
      · rw [ψ0_single, ψ0Basis_yx, mul_zero]
      · simp [map_sub, ψ0_single, ψ0Basis_yy, ψ0Basis_xy]
      · simp [map_sub, ψ0_single, ψ0Basis_u, ψ0Basis_xy]
      · simp [map_sub, ψ0_single, ψ0Basis_v, ψ0Basis_u]
      · simp only [map_sub, ψ0_single, ψ0Basis_xx, ψ0Basis_u, ψ0Basis_v]
        norm_num
    · simp only [map_sub, ψ0_single, ψ0Basis_u, ψ0Basis_v]
      ring
    · simp only [map_sub, ψ0_single, ψ0Basis_v, ψ0Basis_u]
      ring
  exact ((hmemJ f).mp (hle hf)).2

/-! ### Section 3: Explicit 4-dimensional coordinate model of `B0 = e0 * A0 * e0` -/

private noncomputable abbrev A0 := QuotAlg I0
private noncomputable def mk0 : PathAlgebra ℚ (Fin 2) →+* A0 := I0.ringCon.mk'
private noncomputable def e0 : A0 := mk0 (Finsupp.single e0Path 1)

private lemma e0_idem : e0 * e0 = e0 := by
  change mk0 (Finsupp.single e0Path 1) * mk0 (Finsupp.single e0Path 1) = mk0 (Finsupp.single e0Path 1)
  rw [← map_mul]
  congr 1
  rw [e0Path, single_mul_single, dif_pos rfl, mul_one]
  rfl

private noncomputable abbrev B0 := CornerAlg A0 e0 e0_idem

private lemma mk0_mem_zero {f : PathAlgebra ℚ (Fin 2)} (hf : f ∈ I0) : mk0 f = 0 := by
  change I0.ringCon.mk' f = I0.ringCon.mk' 0
  exact Quotient.sound' ((TwoSidedIdeal.rel_iff I0 f 0).mpr (by simpa using hf))

private lemma mk0_eq_iff {f g : PathAlgebra ℚ (Fin 2)} : mk0 f = mk0 g ↔ f - g ∈ I0 := by
  change (I0.ringCon.mk' f = I0.ringCon.mk' g) ↔ f - g ∈ I0
  exact (RingCon.eq I0.ringCon).trans (TwoSidedIdeal.rel_iff I0 f g)

private def cval {A : Type} [Ring A] {e : A} {he : e * e = e} (x : CornerAlg A e he) : A :=
  Subtype.val x

private lemma cext {A : Type} [Ring A] {e : A} {he : e * e = e} {x y : CornerAlg A e he}
    (h : cval x = cval y) : x = y :=
  Subtype.ext h

private lemma corner_smul_val {A : Type} [Ring A] [Algebra ℚ A] {e : A} {he : e * e = e}
    (k : ℚ) (x : CornerAlg A e he) : cval (k • x) = algebraMap ℚ A k * cval x := by
  rw [Algebra.smul_def]
  change e * algebraMap ℚ A k * cval x = algebraMap ℚ A k * cval x
  have hx : e * cval x * e = cval x := x.2
  have hxL : e * cval x = cval x := by
    calc e * cval x = e * (e * cval x * e) := by rw [hx]
      _ = (e * e) * cval x * e := by simp only [mul_assoc]
      _ = cval x := by rw [he, hx]
  calc e * algebraMap ℚ A k * cval x
      = e * (algebraMap ℚ A k * cval x) := by rw [mul_assoc]
    _ = e * (cval x * algebraMap ℚ A k) := by rw [Algebra.commutes]
    _ = (e * cval x) * algebraMap ℚ A k := by rw [← mul_assoc]
    _ = cval x * algebraMap ℚ A k := by rw [hxL]
    _ = algebraMap ℚ A k * cval x := by rw [Algebra.commutes]

private lemma mk_smul_eq_algMul {V : Type} [Fintype V] [DecidableEq V] [Quiver V]
    (I : TwoSidedIdeal (PathAlgebra ℚ V)) (k : ℚ) (f : PathAlgebra ℚ V) :
    I.ringCon.mk' (k • f) = algebraMap ℚ (QuotAlg I) k * I.ringCon.mk' f := by
  rw [Algebra.smul_def, map_mul]
  rfl

private lemma mk0_smul (k : ℚ) (f : PathAlgebra ℚ (Fin 2)) :
    mk0 (k • f) = algebraMap ℚ A0 k * mk0 f :=
  mk_smul_eq_algMul I0 k f

private lemma I0_le_lenGe2 : I0 ≤ lenGeIdeal ℚ (Fin 2) 2 := by
  have h := I0_isAdmissible.choose_spec.2.2
  rwa [idealPow_eq_lenGe] at h

private noncomputable def c1A : A0 → ℚ :=
  Quotient.lift (fun f : PathAlgebra ℚ (Fin 2) => f e0Path) (by
    intro f g hrel
    have hmem : f - g ∈ lenGeIdeal ℚ (Fin 2) 2 := I0_le_lenGe2 ((TwoSidedIdeal.rel_iff I0 f g).mp hrel)
    have h0 := (mem_lenGeIdeal.mp hmem) e0Path (by decide)
    simp only [Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0)

private noncomputable def cxA : A0 → ℚ :=
  Quotient.lift (fun f : PathAlgebra ℚ (Fin 2) => f xPath) (by
    intro f g hrel
    have hmem : f - g ∈ lenGeIdeal ℚ (Fin 2) 2 := I0_le_lenGe2 ((TwoSidedIdeal.rel_iff I0 f g).mp hrel)
    have h0 := (mem_lenGeIdeal.mp hmem) xPath (by decide)
    simp only [Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0)

private noncomputable def cyA : A0 → ℚ :=
  Quotient.lift (fun f : PathAlgebra ℚ (Fin 2) => f yPath) (by
    intro f g hrel
    have hmem : f - g ∈ lenGeIdeal ℚ (Fin 2) 2 := I0_le_lenGe2 ((TwoSidedIdeal.rel_iff I0 f g).mp hrel)
    have h0 := (mem_lenGeIdeal.mp hmem) yPath (by decide)
    simp only [Finsupp.sub_apply, sub_eq_zero] at h0
    exact h0)

private noncomputable def cωA : A0 → ℚ :=
  Quotient.lift (fun f : PathAlgebra ℚ (Fin 2) => ψ0 f) (by
    intro f g hrel
    have h0 := ψ0_eq_zero_of_mem_I0 ((TwoSidedIdeal.rel_iff I0 f g).mp hrel)
    rw [map_sub, sub_eq_zero] at h0
    exact h0)

private noncomputable def c1 (b : B0) : ℚ := c1A (cval b)
private noncomputable def cx (b : B0) : ℚ := cxA (cval b)
private noncomputable def cy (b : B0) : ℚ := cyA (cval b)
private noncomputable def cω (b : B0) : ℚ := cωA (cval b)

private lemma mk0_e0_mul_single (p : Q0Path) :
    e0 * mk0 (Finsupp.single p 1) * e0 =
      if p.1 = 0 ∧ p.2.1 = 0 then mk0 (Finsupp.single p 1) else 0 := by
  rcases p with ⟨u, v, path⟩
  change mk0 (Finsupp.single e0Path 1) * mk0 (Finsupp.single ⟨u, v, path⟩ 1) *
      mk0 (Finsupp.single e0Path 1) = _
  rw [← map_mul, ← map_mul]
  rw [e0Path, single_mul_single]
  by_cases hu : u = 0
  · subst hu
    rw [dif_pos rfl, one_mul, Quiver.Path.nil_comp, single_mul_single]
    by_cases hv : v = 0
    · subst hv
      rw [dif_pos rfl, one_mul, Quiver.Path.comp_nil, if_pos ⟨rfl, rfl⟩]
    · rw [dif_neg hv, if_neg (fun h => hv h.2), map_zero]
  · rw [dif_neg (Ne.symm hu), zero_mul, map_zero, if_neg (fun h => hu h.1)]

private noncomputable def X0 : B0 :=
  ⟨mk0 (Finsupp.single xPath 1), by simpa [xPath] using mk0_e0_mul_single xPath⟩
private noncomputable def Y0 : B0 :=
  ⟨mk0 (Finsupp.single yPath 1), by simpa [yPath] using mk0_e0_mul_single yPath⟩
private noncomputable def Ω0 : B0 :=
  ⟨mk0 (Finsupp.single xyPath 1), by simpa [xyPath] using mk0_e0_mul_single xyPath⟩

private lemma mk0_rel_yx : mk0 (Finsupp.single yxPath 1) = 0 :=
  mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inr (by simp)))))

private lemma mk0_rel_yy : mk0 (Finsupp.single yyPath 1) = cval Ω0 :=
  mk0_eq_iff.mpr (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inr (by simp)))))

private lemma mk0_rel_u_v : ∀ k : Fin 7,
    mk0 (Finsupp.single (uPath k) 1) = algebraMap ℚ A0 ((2 : ℚ) ^ k.1) * cval Ω0 ∧
    mk0 (Finsupp.single (vPath k) 1) = algebraMap ℚ A0 ((2 : ℚ) ^ k.1) * cval Ω0 := by
  suffices h : ∀ n (hn : n < 7),
      mk0 (Finsupp.single (uPath ⟨n, hn⟩) 1) = algebraMap ℚ A0 ((2 : ℚ) ^ n) * cval Ω0 ∧
      mk0 (Finsupp.single (vPath ⟨n, hn⟩) 1) = algebraMap ℚ A0 ((2 : ℚ) ^ n) * cval Ω0 by
    intro ⟨n, hn⟩; exact h n hn
  intro n
  induction n with
  | zero =>
    intro _
    have hu0 : mk0 (Finsupp.single (uPath 0) 1) = cval Ω0 :=
      mk0_eq_iff.mpr (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inr (by simp)))))
    have hv0 : mk0 (Finsupp.single (vPath 0) 1) = mk0 (Finsupp.single (uPath 0) 1) :=
      mk0_eq_iff.mpr (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inr (by simp)))))
    exact ⟨by rw [pow_zero, map_one, one_mul]; exact hu0,
      by rw [pow_zero, map_one, one_mul]; exact hv0.trans hu0⟩
  | succ n ih =>
    intro hn
    rcases ih (by omega) with ⟨hu_prev, hv_prev⟩
    have hstep_u : mk0 (Finsupp.single (uPath ⟨n + 1, hn⟩) 1 -
        Finsupp.single (uPath ⟨n, by omega⟩) 1 -
        Finsupp.single (vPath ⟨n, by omega⟩) 1) = 0 :=
      mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inr ⟨⟨n, by omega⟩, rfl⟩)))
    have hstep_v : mk0 (Finsupp.single (vPath ⟨n + 1, hn⟩) 1) =
        mk0 (Finsupp.single (uPath ⟨n + 1, hn⟩) 1) :=
      mk0_eq_iff.mpr (TwoSidedIdeal.subset_span (Or.inr ⟨⟨n, by omega⟩, rfl⟩))
    simp only [map_sub, sub_eq_zero] at hstep_u
    have hu_next : mk0 (Finsupp.single (uPath ⟨n + 1, hn⟩) 1) =
        algebraMap ℚ A0 ((2 : ℚ) ^ (n + 1)) * cval Ω0 := by
      have h1 : mk0 (Finsupp.single (uPath ⟨n + 1, hn⟩) 1) =
          mk0 (Finsupp.single (uPath ⟨n, by omega⟩) 1) +
            mk0 (Finsupp.single (vPath ⟨n, by omega⟩) 1) := by
        have := sub_eq_iff_eq_add.mp hstep_u
        rw [this, add_comm]
      rw [h1, hu_prev, hv_prev, ← add_mul, ← map_add]
      congr 2
      ring
    exact ⟨hu_next, hstep_v.trans hu_next⟩

private lemma mk0_rel_xx : mk0 (Finsupp.single xxPath 1) = algebraMap ℚ A0 (128 : ℚ) * cval Ω0 := by
  have hstep : mk0 (Finsupp.single xxPath 1 - Finsupp.single (uPath 6) 1 - Finsupp.single (vPath 6) 1) = 0 :=
    mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inr (by simp)))))
  simp only [map_sub, sub_eq_zero] at hstep
  have h1 : mk0 (Finsupp.single xxPath 1) =
      mk0 (Finsupp.single (uPath 6) 1) + mk0 (Finsupp.single (vPath 6) 1) := by
    have := sub_eq_iff_eq_add.mp hstep
    rw [this, add_comm]
  rcases mk0_rel_u_v 6 with ⟨hu6, hv6⟩
  rw [h1, hu6, hv6, ← add_mul, ← map_add]
  congr 2
  norm_num

private lemma B0_mul_rules :
    X0 * X0 = (128 : ℚ) • Ω0 ∧ X0 * Y0 = Ω0 ∧ Y0 * X0 = 0 ∧ Y0 * Y0 = Ω0 ∧
    X0 * Ω0 = 0 ∧ Ω0 * X0 = 0 ∧ Y0 * Ω0 = 0 ∧ Ω0 * Y0 = 0 ∧ Ω0 * Ω0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply cext
    rw [corner_smul_val]
    change mk0 (Finsupp.single xPath 1) * mk0 (Finsupp.single xPath 1) = algebraMap ℚ A0 128 * cval Ω0
    rw [← map_mul, xPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_rel_xx
  · apply cext
    change mk0 (Finsupp.single xPath 1) * mk0 (Finsupp.single yPath 1) = cval Ω0
    rw [← map_mul, xPath, yPath, single_mul_single, dif_pos rfl, mul_one]
    rfl
  · apply cext
    change mk0 (Finsupp.single yPath 1) * mk0 (Finsupp.single xPath 1) = 0
    rw [← map_mul, yPath, xPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_rel_yx
  · apply cext
    change mk0 (Finsupp.single yPath 1) * mk0 (Finsupp.single yPath 1) = cval Ω0
    rw [← map_mul, yPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_rel_yy
  · apply cext
    change mk0 (Finsupp.single xPath 1) * mk0 (Finsupp.single xyPath 1) = 0
    rw [← map_mul, xPath, xyPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, rfl⟩)))))
  · apply cext
    change mk0 (Finsupp.single xyPath 1) * mk0 (Finsupp.single xPath 1) = 0
    rw [← map_mul, xyPath, xPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, rfl⟩)))))
  · apply cext
    change mk0 (Finsupp.single yPath 1) * mk0 (Finsupp.single xyPath 1) = 0
    rw [← map_mul, yPath, xyPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, rfl⟩)))))
  · apply cext
    change mk0 (Finsupp.single xyPath 1) * mk0 (Finsupp.single yPath 1) = 0
    rw [← map_mul, xyPath, yPath, single_mul_single, dif_pos rfl, mul_one]
    exact mk0_mem_zero (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, rfl⟩)))))
  · apply cext
    change mk0 (Finsupp.single xyPath 1) * mk0 (Finsupp.single xyPath 1) = 0
    rw [← map_mul, xyPath, single_mul_single, dif_pos rfl, mul_one]
    have h4 : (Finsupp.single ⟨0, 0, (ax.toPath.comp ay.toPath).comp (ax.toPath.comp ay.toPath)⟩ (1 : ℚ) :
        PathAlgebra ℚ (Fin 2)) =
        Finsupp.single ⟨0, 0, (ax.toPath.comp ay.toPath).comp ax.toPath⟩ 1 *
          Finsupp.single ⟨0, 0, ay.toPath⟩ 1 := by
      rw [single_mul_single, dif_pos rfl, one_mul]
      rfl
    rw [h4]
    exact mk0_mem_zero (TwoSidedIdeal.mul_mem_right _ _ _
      (TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl, rfl⟩))))))

private lemma B0_decomp (b : B0) :
    b = c1 b • (1 : B0) + cx b • X0 + cy b • Y0 + cω b • Ω0 := by
  apply cext
  change cval b = cval (c1 b • (1 : B0)) + cval (cx b • X0) +
    cval (cy b • Y0) + cval (cω b • Ω0)
  rw [corner_smul_val, corner_smul_val, corner_smul_val, corner_smul_val]
  rcases b with ⟨a, ha⟩
  induction a using Quotient.inductionOn' with
  | _ f =>
    have hfe : mk0 f = e0 * mk0 f * e0 := ha.symm
    change mk0 f = algebraMap ℚ A0 (c1A (mk0 f)) * e0 + algebraMap ℚ A0 (cxA (mk0 f)) * cval X0 +
      algebraMap ℚ A0 (cyA (mk0 f)) * cval Y0 + algebraMap ℚ A0 (cωA (mk0 f)) * cval Ω0
    have h1 : c1A (mk0 f) = f e0Path := rfl
    have hx : cxA (mk0 f) = f xPath := rfl
    have hy : cyA (mk0 f) = f yPath := rfl
    have hω : cωA (mk0 f) = ψ0 f := rfl
    rw [h1, hx, hy, hω]
    conv_lhs => rw [hfe]
    rw [← Finsupp.sum_single f]
    simp only [Finsupp.sum, map_sum, Finset.mul_sum, Finset.sum_mul, Finsupp.finsetSum_apply]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsm : Finsupp.single p (f p) = (f p) • Finsupp.single p (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hcomm : e0 * (algebraMap ℚ A0 (f p) * mk0 (Finsupp.single p 1)) * e0 =
        algebraMap ℚ A0 (f p) * (e0 * mk0 (Finsupp.single p 1) * e0) := by
      calc e0 * (algebraMap ℚ A0 (f p) * mk0 (Finsupp.single p 1)) * e0
          = (e0 * algebraMap ℚ A0 (f p)) * mk0 (Finsupp.single p 1) * e0 := by simp only [mul_assoc]
        _ = (algebraMap ℚ A0 (f p) * e0) * mk0 (Finsupp.single p 1) * e0 := by rw [Algebra.commutes]
        _ = algebraMap ℚ A0 (f p) * (e0 * mk0 (Finsupp.single p 1) * e0) := by simp only [mul_assoc]
    rw [hsm, mk0_smul, hcomm, mk0_e0_mul_single]
    simp only [Finsupp.smul_apply, smul_eq_mul, map_smul, ψ0_single, one_mul]
    rcases p with ⟨u, v, path⟩
    by_cases huv : u = 0 ∧ v = 0
    · rcases huv with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      cases path with
      | nil =>
        have hne1 : e0Path ≠ xPath := by intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path, xPath] at this
        have hne2 : e0Path ≠ yPath := by intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path, yPath] at this
        have hψ0 : ψ0Basis e0Path = 0 := ψ0Basis_eq_zero_of_ne e0Path (Or.inl (by decide))
        change algebraMap ℚ A0 (f e0Path) * e0 =
          algebraMap ℚ A0 (f e0Path * (Finsupp.single e0Path 1) e0Path) * e0 +
          algebraMap ℚ A0 (f e0Path * (Finsupp.single e0Path 1) xPath) * cval X0 +
          algebraMap ℚ A0 (f e0Path * (Finsupp.single e0Path 1) yPath) * cval Y0 +
          algebraMap ℚ A0 (f e0Path * ψ0Basis e0Path) * cval Ω0
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne1, Finsupp.single_eq_of_ne' hne2, hψ0]
        simp
      | @cons w₁ _ p₁ a₁ =>
        cases p₁ with
        | nil =>
          have hne0 : (⟨0, 0, Quiver.Path.nil.cons a₁⟩ : Q0Path) ≠ e0Path := by
            intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path] at this
          have hψ0 : ψ0Basis ⟨0, 0, Quiver.Path.nil.cons a₁⟩ = 0 :=
            ψ0Basis_eq_zero_of_ne _ (Or.inl (by simp))
          rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) a₁ with rfl | rfl
          · have hne : xPath ≠ yPath := fun h =>
              (by decide : (0 : Fin 2) ≠ 1) (eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2)
            change xPath ≠ e0Path at hne0
            change ψ0Basis xPath = 0 at hψ0
            change algebraMap ℚ A0 (f xPath) * cval X0 =
              algebraMap ℚ A0 (f xPath * (Finsupp.single xPath 1) e0Path) * e0 +
              algebraMap ℚ A0 (f xPath * (Finsupp.single xPath 1) xPath) * cval X0 +
              algebraMap ℚ A0 (f xPath * (Finsupp.single xPath 1) yPath) * cval Y0 +
              algebraMap ℚ A0 (f xPath * ψ0Basis xPath) * cval Ω0
            rw [Finsupp.single_eq_of_ne' hne0, Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hne, hψ0]
            simp
          · have hne : yPath ≠ xPath := fun h =>
              (by decide : (1 : Fin 2) ≠ 0) (eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2)
            change yPath ≠ e0Path at hne0
            change ψ0Basis yPath = 0 at hψ0
            change algebraMap ℚ A0 (f yPath) * cval Y0 =
              algebraMap ℚ A0 (f yPath * (Finsupp.single yPath 1) e0Path) * e0 +
              algebraMap ℚ A0 (f yPath * (Finsupp.single yPath 1) xPath) * cval X0 +
              algebraMap ℚ A0 (f yPath * (Finsupp.single yPath 1) yPath) * cval Y0 +
              algebraMap ℚ A0 (f yPath * ψ0Basis yPath) * cval Ω0
            rw [Finsupp.single_eq_of_ne' hne0, Finsupp.single_eq_of_ne' hne, Finsupp.single_eq_same, hψ0]
            simp
        | @cons w₂ _ p₂ a₂ =>
          cases p₂ with
          | nil =>
            have hne0 : (⟨0, 0, (Quiver.Path.nil.cons a₂).cons a₁⟩ : Q0Path) ≠ e0Path := by
              intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path] at this
            have hnex : (⟨0, 0, (Quiver.Path.nil.cons a₂).cons a₁⟩ : Q0Path) ≠ xPath := by
              intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [xPath] at this
            have hney : (⟨0, 0, (Quiver.Path.nil.cons a₂).cons a₁⟩ : Q0Path) ≠ yPath := by
              intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [yPath] at this
            simp only [Finsupp.single_apply, if_neg hne0, if_neg hnex, if_neg hney, mul_zero,
              map_zero, zero_mul, zero_add]
            rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) w₁ with rfl | rfl
            · rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) a₂ with rfl | rfl <;>
                rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) a₁ with rfl | rfl
              · change algebraMap ℚ A0 (f xxPath) * mk0 (Finsupp.single xxPath 1) =
                  algebraMap ℚ A0 (f xxPath * ψ0Basis xxPath) * cval Ω0
                rw [mk0_rel_xx, ψ0Basis_xx, map_mul, mul_assoc]
              · change algebraMap ℚ A0 (f xyPath) * mk0 (Finsupp.single xyPath 1) =
                  algebraMap ℚ A0 (f xyPath * ψ0Basis xyPath) * cval Ω0
                rw [ψ0Basis_xy, mul_one]; rfl
              · change algebraMap ℚ A0 (f yxPath) * mk0 (Finsupp.single yxPath 1) =
                  algebraMap ℚ A0 (f yxPath * ψ0Basis yxPath) * cval Ω0
                simp [mk0_rel_yx, ψ0Basis_yx]
              · change algebraMap ℚ A0 (f yyPath) * mk0 (Finsupp.single yyPath 1) =
                  algebraMap ℚ A0 (f yyPath * ψ0Basis yyPath) * cval Ω0
                rw [mk0_rel_yy, ψ0Basis_yy, mul_one]
            · rcases (show ∀ k : Fin 2, k = 0 ∨ k = 1 by decide) a₂ with rfl | rfl
              · change algebraMap ℚ A0 (f (uPath a₁)) * mk0 (Finsupp.single (uPath a₁) 1) =
                  algebraMap ℚ A0 (f (uPath a₁) * ψ0Basis (uPath a₁)) * cval Ω0
                rw [(mk0_rel_u_v a₁).1, ψ0Basis_u, map_mul, mul_assoc]
              · change algebraMap ℚ A0 (f (vPath a₁)) * mk0 (Finsupp.single (vPath a₁) 1) =
                  algebraMap ℚ A0 (f (vPath a₁) * ψ0Basis (vPath a₁)) * cval Ω0
                rw [(mk0_rel_u_v a₁).2, ψ0Basis_v, map_mul, mul_assoc]
          | @cons w₃ _ p₃ a₃ =>
            set pfull : Q0Path := ⟨0, 0, ((p₃.cons a₃).cons a₂).cons a₁⟩
            have hlen3 : 3 ≤ pfull.2.2.length := by simp only [pfull, Quiver.Path.length_cons]; omega
            have hne0 : pfull ≠ e0Path := by
              intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path] at this; omega
            have hnex : pfull ≠ xPath := by
              intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [xPath] at this; omega
            have hney : pfull ≠ yPath := by
              intro h; have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [yPath] at this; omega
            have hψ0 : ψ0Basis pfull = 0 := ψ0Basis_eq_zero_of_ne pfull (Or.inl (by omega))
            have hzero : mk0 (Finsupp.single pfull 1) = 0 := by
              rcases path_split_at 3 pfull.2.2 hlen3 with ⟨w, q₁, q₂, hq, hq₁⟩
              have hmem3 : (Finsupp.single ⟨0, w, q₁⟩ (1 : ℚ) : PathAlgebra ℚ (Fin 2)) ∈ I0 :=
                TwoSidedIdeal.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨0, w, q₁⟩, hq₁, rfl⟩))))
              have hfac : (Finsupp.single pfull (1 : ℚ) : PathAlgebra ℚ (Fin 2)) =
                  Finsupp.single ⟨0, w, q₁⟩ 1 * Finsupp.single ⟨w, 0, q₂⟩ 1 := by
                rw [single_mul_single, dif_pos rfl, mul_one]
                exact congr_arg (fun t : Quiver.Path (0 : Fin 2) 0 =>
                  (Finsupp.single (⟨0, 0, t⟩ : Q0Path) (1 : ℚ) : PathAlgebra ℚ (Fin 2))) hq
              rw [hfac]
              exact mk0_mem_zero (TwoSidedIdeal.mul_mem_right _ _ _ hmem3)
            simp [pfull, hne0, hnex, hney, hψ0, hzero]
    · rw [if_neg huv, mul_zero]
      have hne0 : (⟨u, v, path⟩ : Q0Path) ≠ e0Path := fun h => huv ⟨by simpa [e0Path] using congr_arg Sigma.fst h,
        by cases h; rfl⟩
      have hnex : (⟨u, v, path⟩ : Q0Path) ≠ xPath := fun h => huv ⟨by simpa [xPath] using congr_arg Sigma.fst h,
        by cases h; rfl⟩
      have hney : (⟨u, v, path⟩ : Q0Path) ≠ yPath := fun h => huv ⟨by simpa [yPath] using congr_arg Sigma.fst h,
        by cases h; rfl⟩
      have hψ0 : ψ0Basis ⟨u, v, path⟩ = 0 :=
        ψ0Basis_eq_zero_of_ne ⟨u, v, path⟩ (Or.inr (by tauto))
      simp [hne0, hnex, hney, hψ0]

private lemma B0_coords_basis :
    (c1 (1 : B0) = 1 ∧ cx (1 : B0) = 0 ∧ cy (1 : B0) = 0 ∧ cω (1 : B0) = 0) ∧
    (c1 X0 = 0 ∧ cx X0 = 1 ∧ cy X0 = 0 ∧ cω X0 = 0) ∧
    (c1 Y0 = 0 ∧ cx Y0 = 0 ∧ cy Y0 = 1 ∧ cω Y0 = 0) ∧
    (c1 Ω0 = 0 ∧ cx Ω0 = 0 ∧ cy Ω0 = 0 ∧ cω Ω0 = 1) := by
  have h0x : e0Path ≠ xPath := fun h => by have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path, xPath] at this
  have h0y : e0Path ≠ yPath := fun h => by have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path, yPath] at this
  have h0xy : e0Path ≠ xyPath := fun h => by have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [e0Path, xyPath] at this
  have hxxy : xPath ≠ xyPath := fun h => by have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [xPath, xyPath] at this
  have hyxy : yPath ≠ xyPath := fun h => by have := congr_arg (fun q : Q0Path => q.2.2.length) h; simp [yPath, xyPath] at this
  have hxy : xPath ≠ yPath := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · change (Finsupp.single e0Path (1 : ℚ)) e0Path = 1; simp
  · change (Finsupp.single e0Path (1 : ℚ)) xPath = 0; simp [h0x]
  · change (Finsupp.single e0Path (1 : ℚ)) yPath = 0; simp [h0y]
  · change ψ0 (Finsupp.single e0Path 1) = 0
    rw [ψ0_single, ψ0Basis_eq_zero_of_ne e0Path (Or.inl (by decide)), mul_zero]
  · change (Finsupp.single xPath (1 : ℚ)) e0Path = 0; simp [h0x.symm]
  · change (Finsupp.single xPath (1 : ℚ)) xPath = 1; simp
  · change (Finsupp.single xPath (1 : ℚ)) yPath = 0; simp [hxy]
  · change ψ0 (Finsupp.single xPath 1) = 0
    rw [ψ0_single, ψ0Basis_eq_zero_of_ne xPath (Or.inl (by decide)), mul_zero]
  · change (Finsupp.single yPath (1 : ℚ)) e0Path = 0; simp [h0y.symm]
  · change (Finsupp.single yPath (1 : ℚ)) xPath = 0; simp [hxy.symm]
  · change (Finsupp.single yPath (1 : ℚ)) yPath = 1; simp
  · change ψ0 (Finsupp.single yPath 1) = 0
    rw [ψ0_single, ψ0Basis_eq_zero_of_ne yPath (Or.inl (by decide)), mul_zero]
  · change (Finsupp.single xyPath (1 : ℚ)) e0Path = 0; simp [h0xy.symm]
  · change (Finsupp.single xyPath (1 : ℚ)) xPath = 0; simp [hxxy.symm]
  · change (Finsupp.single xyPath (1 : ℚ)) yPath = 0; simp [hyxy.symm]
  · change ψ0 (Finsupp.single xyPath 1) = 1; rw [ψ0_single, ψ0Basis_xy, mul_one]

private lemma c1_add (a b : B0) : c1 (a + b) = c1 a + c1 b := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  induction b using Quotient.inductionOn' with | _ g => rfl

private lemma c1_smul (k : ℚ) (a : B0) : c1 (k • a) = k * c1 a := by
  unfold c1
  rw [corner_smul_val]
  rcases a with ⟨a, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  change c1A (algebraMap ℚ A0 k * mk0 f) = k * f e0Path
  rw [← mk0_smul]; rfl

private lemma cx_add (a b : B0) : cx (a + b) = cx a + cx b := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  induction b using Quotient.inductionOn' with | _ g => rfl

private lemma cx_smul (k : ℚ) (a : B0) : cx (k • a) = k * cx a := by
  unfold cx
  rw [corner_smul_val]
  rcases a with ⟨a, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  change cxA (algebraMap ℚ A0 k * mk0 f) = k * f xPath
  rw [← mk0_smul]; rfl

private lemma cy_add (a b : B0) : cy (a + b) = cy a + cy b := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  induction b using Quotient.inductionOn' with | _ g => rfl

private lemma cy_smul (k : ℚ) (a : B0) : cy (k • a) = k * cy a := by
  unfold cy
  rw [corner_smul_val]
  rcases a with ⟨a, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  change cyA (algebraMap ℚ A0 k * mk0 f) = k * f yPath
  rw [← mk0_smul]; rfl

private lemma cω_add (a b : B0) : cω (a + b) = cω a + cω b := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  induction b using Quotient.inductionOn' with | _ g =>
  exact map_add ψ0 f g

private lemma cω_smul (k : ℚ) (a : B0) : cω (k • a) = k * cω a := by
  unfold cω
  rw [corner_smul_val]
  rcases a with ⟨a, _⟩
  induction a using Quotient.inductionOn' with | _ f =>
  change cωA (algebraMap ℚ A0 k * mk0 f) = k * ψ0 f
  rw [← mk0_smul]; exact map_smul ψ0 k f

private lemma B0_mul_formula (a b : B0) :
    a * b = (c1 a * c1 b) • (1 : B0) +
      (c1 a * cx b + cx a * c1 b) • X0 +
      (c1 a * cy b + cy a * c1 b) • Y0 +
      (c1 a * cω b + cω a * c1 b + 128 * cx a * cx b + cx a * cy b + cy a * cy b) • Ω0 := by
  rcases B0_mul_rules with ⟨hxx, hxy, hyx, hyy, hxω, hωx, hyω, hωy, hωω⟩
  conv_lhs => rw [B0_decomp a, B0_decomp b]
  simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    one_mul, mul_one, hxx, hxy, hyx, hyy, hxω, hωx, hyω, hωy, hωω, smul_zero, add_zero,
    smul_smul]
  module

private lemma c1_mul (a b : B0) : c1 (a * b) = c1 a * c1 b := by
  rw [B0_mul_formula]
  simp [c1_add, c1_smul, B0_coords_basis]

private lemma cx_mul (a b : B0) : cx (a * b) = c1 a * cx b + cx a * c1 b := by
  rw [B0_mul_formula]
  simp [cx_add, cx_smul, B0_coords_basis]

private lemma cy_mul (a b : B0) : cy (a * b) = c1 a * cy b + cy a * c1 b := by
  rw [B0_mul_formula]
  simp [cy_add, cy_smul, B0_coords_basis]

private lemma cω_mul (a b : B0) :
    cω (a * b) = c1 a * cω b + cω a * c1 b + 128 * cx a * cx b + cx a * cy b + cy a * cy b := by
  rw [B0_mul_formula]
  simp [cω_add, cω_smul, B0_coords_basis]

private lemma B0_cube_eq_zero {b : B0} (hb : c1 b = 0) : b * b * b = 0 := by
  have h1 : b * b = (128 * cx b * cx b + cx b * cy b + cy b * cy b) • Ω0 := by
    rw [B0_mul_formula b b, hb]
    simp
  rw [h1, B0_mul_formula]
  have hc1 : c1 ((128 * cx b * cx b + cx b * cy b + cy b * cy b) • Ω0) = 0 := by
    simp [c1_smul, B0_coords_basis]
  have hcx : cx ((128 * cx b * cx b + cx b * cy b + cy b * cy b) • Ω0) = 0 := by
    simp [cx_smul, B0_coords_basis]
  have hcy : cy ((128 * cx b * cx b + cx b * cy b + cy b * cy b) • Ω0) = 0 := by
    simp [cy_smul, B0_coords_basis]
  simp [hc1, hcx, hcy, hb]

private lemma B0_c1_pow (b : B0) (n : ℕ) : c1 (b ^ n) = (c1 b) ^ n := by
  induction n with
  | zero => simp [B0_coords_basis]
  | succ n ih => rw [pow_succ, c1_mul, ih, pow_succ]

private lemma B0_no_orth_idem (b₁ b₂ : B0)
    (h1 : b₁ * b₁ = b₁) (h1ne : b₁ ≠ 0) (h2 : b₂ * b₂ = b₂) (h2ne : b₂ ≠ 0)
    (horth : b₁ * b₂ = 0) : False := by
  have hidem : ∀ b : B0, b * b = b → b ≠ 0 → c1 b = 1 := by
    intro b hb hne
    have hsq : c1 b * c1 b = c1 b := by rw [← c1_mul, hb]
    have h01 : c1 b = 0 ∨ c1 b = 1 := by
      have : c1 b * (c1 b - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    rcases h01 with h0 | h1
    · exfalso
      have h3 : b * b * b = 0 := B0_cube_eq_zero h0
      rw [hb, hb] at h3
      exact hne h3
    · exact h1
  have hc1 := hidem b₁ h1 h1ne
  have hc2 := hidem b₂ h2 h2ne
  have hprod : c1 (b₁ * b₂) = 0 := by
    rw [horth]; change c1A (mk0 0) = 0; rfl
  rw [c1_mul, hc1, hc2, mul_one] at hprod
  norm_num at hprod

private lemma e0_isBasic : IsBasicIdempotent A0 e0 := by
  refine ⟨e0_idem, ?_, ?_⟩
  · intro he0
    have h1 : c1 (1 : B0) = 1 := B0_coords_basis.1.1
    have h0 : c1 (1 : B0) = 0 := by
      change c1A e0 = 0
      rw [he0]
      change c1A (mk0 0) = 0
      rfl
    linarith
  · rintro ⟨e₁, e₂, h1, h1ne, h2, h2ne, h12, _, he1, he2, _⟩
    let b₁ : B0 := ⟨e₁, he1⟩
    let b₂ : B0 := ⟨e₂, he2⟩
    exact B0_no_orth_idem b₁ b₂ (Subtype.ext h1) (fun h => h1ne (congr_arg Subtype.val h))
      (Subtype.ext h2) (fun h => h2ne (congr_arg Subtype.val h)) (Subtype.ext h12)

/-! ### Section 4: Linear algebra obstruction over `{-1, 0, 1}` in `ℚ⁴` -/

private def dot4 (u v : Fin 4 → ℚ) : ℚ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

private def det3 (a b c : Fin 3 → ℚ) : ℚ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
  a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

private def cross4 (u₁ u₂ u₃ : Fin 4 → ℚ) : Fin 4 → ℚ
  | 0 =>  det3 ![u₁ 1, u₁ 2, u₁ 3] ![u₂ 1, u₂ 2, u₂ 3] ![u₃ 1, u₃ 2, u₃ 3]
  | 1 => -det3 ![u₁ 0, u₁ 2, u₁ 3] ![u₂ 0, u₂ 2, u₂ 3] ![u₃ 0, u₃ 2, u₃ 3]
  | 2 =>  det3 ![u₁ 0, u₁ 1, u₁ 3] ![u₂ 0, u₂ 1, u₂ 3] ![u₃ 0, u₃ 1, u₃ 3]
  | 3 => -det3 ![u₁ 0, u₁ 1, u₁ 2] ![u₂ 0, u₂ 1, u₂ 2] ![u₃ 0, u₃ 1, u₃ 2]

private lemma dot4_cross4_self (u₁ u₂ u₃ : Fin 4 → ℚ) :
    dot4 u₁ (cross4 u₁ u₂ u₃) = 0 ∧
    dot4 u₂ (cross4 u₁ u₂ u₃) = 0 ∧
    dot4 u₃ (cross4 u₁ u₂ u₃) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [dot4, cross4, det3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] <;> ring

private lemma dot4_cross4_eq_det (v u₁ u₂ u₃ : Fin 4 → ℚ) :
    dot4 v (cross4 u₁ u₂ u₃) = Matrix.det (Matrix.of ![v, u₁, u₂, u₃]) := by
  rw [Matrix.det_succ_row_zero (A := Matrix.of ![v, u₁, u₂, u₃])]
  simp only [dot4, cross4, det3, Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  change _ =
    (-1) ^ (0 : ℕ) * v 0 * (u₁ 1 * u₂ 2 * u₃ 3 - u₁ 1 * u₂ 3 * u₃ 2 - u₁ 2 * u₂ 1 * u₃ 3 + u₁ 2 * u₂ 3 * u₃ 1 + u₁ 3 * u₂ 1 * u₃ 2 - u₁ 3 * u₂ 2 * u₃ 1) +
    (-1) ^ (1 : ℕ) * v 1 * (u₁ 0 * u₂ 2 * u₃ 3 - u₁ 0 * u₂ 3 * u₃ 2 - u₁ 2 * u₂ 0 * u₃ 3 + u₁ 2 * u₂ 3 * u₃ 0 + u₁ 3 * u₂ 0 * u₃ 2 - u₁ 3 * u₂ 2 * u₃ 0) +
    (-1) ^ (2 : ℕ) * v 2 * (u₁ 0 * u₂ 1 * u₃ 3 - u₁ 0 * u₂ 3 * u₃ 1 - u₁ 1 * u₂ 0 * u₃ 3 + u₁ 1 * u₂ 3 * u₃ 0 + u₁ 3 * u₂ 0 * u₃ 1 - u₁ 3 * u₂ 1 * u₃ 0) +
    (-1) ^ (3 : ℕ) * v 3 * (u₁ 0 * u₂ 1 * u₃ 2 - u₁ 0 * u₂ 2 * u₃ 1 - u₁ 1 * u₂ 0 * u₃ 2 + u₁ 1 * u₂ 2 * u₃ 0 + u₁ 2 * u₂ 0 * u₃ 1 - u₁ 2 * u₂ 1 * u₃ 0)
  ring

private lemma det3_int_bound {a b c : Fin 3 → ℤ}
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) (hc : ∀ i, |c i| ≤ 1) :
    |a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0)| ≤ 6 := by
  have ha0 := abs_le.mp (ha 0); have ha1 := abs_le.mp (ha 1); have ha2 := abs_le.mp (ha 2)
  have hb0 := abs_le.mp (hb 0); have hb1 := abs_le.mp (hb 1); have hb2 := abs_le.mp (hb 2)
  have hc0 := abs_le.mp (hc 0); have hc1 := abs_le.mp (hc 1); have hc2 := abs_le.mp (hc 2)
  have hmul : ∀ x y z : ℤ, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 → -1 ≤ z → z ≤ 1 →
      -1 ≤ x * y * z ∧ x * y * z ≤ 1 := by
    intro x y z hx1 hx2 hy1 hy2 hz1 hz2
    have hxy : -1 ≤ x * y ∧ x * y ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have h1 := hmul (a 0) (b 1) (c 2) ha0.1 ha0.2 hb1.1 hb1.2 hc2.1 hc2.2
  have h2 := hmul (a 0) (b 2) (c 1) ha0.1 ha0.2 hb2.1 hb2.2 hc1.1 hc1.2
  have h3 := hmul (a 1) (b 0) (c 2) ha1.1 ha1.2 hb0.1 hb0.2 hc2.1 hc2.2
  have h4 := hmul (a 1) (b 2) (c 0) ha1.1 ha1.2 hb2.1 hb2.2 hc0.1 hc0.2
  have h5 := hmul (a 2) (b 0) (c 1) ha2.1 ha2.2 hb0.1 hb0.2 hc1.1 hc1.2
  have h6 := hmul (a 2) (b 1) (c 0) ha2.1 ha2.2 hb1.1 hb1.2 hc0.1 hc0.2
  rw [abs_le]
  constructor <;> linarith

private lemma exists_three_orth_span {v : Fin 4 → ℚ} {T : Set (Fin 4 → ℚ)}
    (hT_coeff : ∀ w ∈ T, ∀ i : Fin 4, w i ∈ ({-1, 0, 1} : Set ℚ))
    (hT_orth : ∀ w ∈ T, dot4 w v = 0)
    (hspan : ∀ x : Fin 4 → ℚ, dot4 x v = 0 → x ∈ Submodule.span ℚ T)
    (hvv_pos : 0 < dot4 v v) :
    ∃ u₁ u₂ u₃ : Fin 4 → ℚ, u₁ ∈ T ∧ u₂ ∈ T ∧ u₃ ∈ T ∧
      Submodule.span ℚ ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)) = Submodule.span ℚ T := by
  let W : Submodule ℚ (Fin 4 → ℚ) := Submodule.span ℚ T
  have hW_orth : ∀ w ∈ W, dot4 w v = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx => exact hT_orth x hx
    | zero => simp [dot4]
    | add x y _ _ hx hy =>
      change (x 0 + y 0) * v 0 + (x 1 + y 1) * v 1 + (x 2 + y 2) * v 2 + (x 3 + y 3) * v 3 = 0
      unfold dot4 at hx hy; linarith
    | smul a x _ hx =>
      change (a * x 0) * v 0 + (a * x 1) * v 1 + (a * x 2) * v 2 + (a * x 3) * v 3 = 0
      unfold dot4 at hx
      calc (a * x 0) * v 0 + (a * x 1) * v 1 + (a * x 2) * v 2 + (a * x 3) * v 3
          = a * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3) := by ring
        _ = 0 := by rw [hx, mul_zero]
  rcases exists_linearIndependent ℚ T with ⟨B, hBT, hspanB, hliB⟩
  have hB_fin : B.Finite := Set.Finite.subset (by
    have hsub : T ⊆ Set.pi Set.univ (fun _ : Fin 4 => ({-1, 0, 1} : Set ℚ)) := by
      intro w hw i _; exact hT_coeff w hw i
    exact (Set.Finite.pi (fun _ => (Set.toFinite ({-1, 0, 1} : Set ℚ)))).subset hsub) hBT
  have hfinW : Module.finrank ℚ W = 3 := by
    have hvv_ne : dot4 v v ≠ 0 := ne_of_gt hvv_pos
    have hproj_mem : ∀ x : Fin 4 → ℚ, x - (dot4 x v / dot4 v v) • v ∈ W := fun x => by
      apply hspan
      have h1 : dot4 (x - (dot4 x v / dot4 v v) • v) v = dot4 x v - (dot4 x v / dot4 v v) * dot4 v v := by
        simp [dot4]; ring
      rw [h1, div_mul_cancel₀ _ hvv_ne, sub_self]
    let eW : (Fin 4 → ℚ) ≃ₗ[ℚ] (W × ℚ) :=
      { toFun := fun x => (⟨x - (dot4 x v / dot4 v v) • v, hproj_mem x⟩, dot4 x v)
        invFun := fun p => p.1.1 + (p.2 / dot4 v v) • v
        map_add' := fun x y => by
          ext i
          · change (x + y) i - (dot4 (x + y) v / dot4 v v) * v i =
              (x i - (dot4 x v / dot4 v v) * v i) + (y i - (dot4 y v / dot4 v v) * v i)
            simp only [dot4, Pi.add_apply]; ring
          · change dot4 (x + y) v = dot4 x v + dot4 y v
            simp only [dot4, Pi.add_apply]; ring
        map_smul' := fun a x => by
          ext i
          · change (a • x) i - (dot4 (a • x) v / dot4 v v) * v i =
              a * (x i - (dot4 x v / dot4 v v) * v i)
            simp only [dot4, Pi.smul_apply, smul_eq_mul]; ring
          · change dot4 (a • x) v = a * dot4 x v
            simp only [dot4, Pi.smul_apply, smul_eq_mul]; ring
        left_inv := fun x => by
          ext i
          change x i - (dot4 x v / dot4 v v) * v i + (dot4 x v / dot4 v v) * v i = x i
          ring
        right_inv := fun ⟨⟨w, hw⟩, q⟩ => by
          have hwv : dot4 w v = 0 := hW_orth w hw
          have hdot : dot4 (w + (q / dot4 v v) • v) v = q := by
            have : dot4 (w + (q / dot4 v v) • v) v = dot4 w v + (q / dot4 v v) * dot4 v v := by
              simp [dot4]; ring
            rw [this, hwv, zero_add, div_mul_cancel₀ _ hvv_ne]
          ext i
          · change w i + (q / dot4 v v) * v i - (dot4 (w + (q / dot4 v v) • v) v / dot4 v v) * v i = w i
            rw [hdot]; ring
          · exact hdot }
    have hfr := LinearEquiv.finrank_eq eW
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_self] at hfr
    omega
  let _ : Fintype B := hB_fin.fintype
  let bW : Module.Basis B ℚ W :=
    Module.Basis.mk
      (v := fun x : B => (⟨x.1, Submodule.subset_span (hBT x.2)⟩ : W))
      (by
        rw [linearIndependent_iff']
        intro s g hg i hi
        have hg' : ∑ j ∈ s, g j • (j.1 : Fin 4 → ℚ) = 0 := by
          have := congr_arg Subtype.val hg
          simpa using this
        exact (linearIndependent_iff'.mp hliB) s g hg' i hi)
      (by
        rintro ⟨x, hx⟩ _
        have hxB : x ∈ Submodule.span ℚ B := by rwa [hspanB]
        rw [Finsupp.mem_span_iff_linearCombination] at hxB
        rcases hxB with ⟨c, hc⟩
        have hmem : (⟨x, hx⟩ : W) =
            ∑ i : B, c i • (⟨i.1, Submodule.subset_span (hBT i.2)⟩ : W) := by
          apply Subtype.ext
          change x = (∑ i : B, c i • (⟨i.1, Submodule.subset_span (hBT i.2)⟩ : W)).1
          rw [← hc]
          simp [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
        rw [hmem]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hcardB : hB_fin.toFinset.card = 3 := by
    have h1 : Fintype.card B = 3 := by
      rw [← Module.finrank_eq_card_basis bW, hfinW]
    simpa [Set.Finite.card_toFinset] using h1
  rcases Finset.card_eq_three.mp hcardB with ⟨u₁, u₂, u₃, _, _, _, hBset⟩
  have hB_eq : B = ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)) := by
    ext x; rw [← hB_fin.mem_toFinset, hBset]; simp
  have hu1 : u₁ ∈ T := hBT (by rw [hB_eq]; simp)
  have hu2 : u₂ ∈ T := hBT (by rw [hB_eq]; simp)
  have hu3 : u₃ ∈ T := hBT (by rw [hB_eq]; simp)
  exact ⟨u₁, u₂, u₃, hu1, hu2, hu3, by rw [← hB_eq, hspanB]⟩

private lemma cross4_dot_ne_zero {v u₁ u₂ u₃ : Fin 4 → ℚ}
    (hspan3 : ∀ x : Fin 4 → ℚ, dot4 x v = 0 →
      x ∈ Submodule.span ℚ ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)))
    (hvv_pos : 0 < dot4 v v) :
    dot4 v (cross4 u₁ u₂ u₃) ≠ 0 := by
  rw [dot4_cross4_eq_det]
  have hspan_all : ∀ x : Fin 4 → ℚ, ∃ g : Fin 4 → ℚ, ∑ i : Fin 4, g i • ![v, u₁, u₂, u₃] i = x := by
    intro x
    set c0 := dot4 x v / dot4 v v
    have hw : x - c0 • v ∈ Submodule.span ℚ ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)) := by
      apply hspan3
      have h1 : dot4 (x - c0 • v) v = dot4 x v - c0 * dot4 v v := by simp [dot4]; ring
      rw [h1, div_mul_cancel₀ _ (ne_of_gt hvv_pos), sub_self]
    have hspan3' : ∀ y ∈ Submodule.span ℚ ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)),
        ∃ c1 c2 c3 : ℚ, c1 • u₁ + c2 • u₂ + c3 • u₃ = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by simp⟩
        · exact ⟨0, 1, 0, by simp⟩
        · exact ⟨0, 0, 1, by simp⟩
      | zero => exact ⟨0, 0, 0, by simp⟩
      | add y₁ y₂ _ _ h1 h2 =>
        rcases h1 with ⟨a₁, a₂, a₃, ha⟩; rcases h2 with ⟨b₁, b₂, b₃, hb⟩
        exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, by rw [← ha, ← hb]; module⟩
      | smul k y _ h1 =>
        rcases h1 with ⟨a₁, a₂, a₃, ha⟩
        exact ⟨k * a₁, k * a₂, k * a₃, by rw [← ha]; module⟩
    rcases hspan3' _ hw with ⟨c1, c2, c3, hc⟩
    refine ⟨![c0, c1, c2, c3], ?_⟩
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsum : c0 • v + c1 • u₁ + c2 • u₂ + c3 • u₃ = c0 • v + (c1 • u₁ + c2 • u₂ + c3 • u₃) := by
      module
    rw [hsum, hc]
    abel
  let Bmat : Matrix (Fin 4) (Fin 4) ℚ :=
    Matrix.of fun i => Classical.choose (hspan_all (Pi.single i (1 : ℚ)))
  have hBM : Bmat * Matrix.of ![v, u₁, u₂, u₃] = 1 := by
    ext i j
    have hi := congr_fun (Classical.choose_spec (hspan_all (Pi.single i (1 : ℚ)))) j
    simp only [Matrix.mul_apply, Matrix.one_apply, Bmat, Matrix.of_apply]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm] using hi
  exact Matrix.det_ne_zero_of_left_inverse hBM

private lemma cross4_int_contradiction {u₁ u₂ u₃ : Fin 4 → ℚ}
    (hu₁ : ∀ i : Fin 4, u₁ i ∈ ({-1, 0, 1} : Set ℚ))
    (hu₂ : ∀ i : Fin 4, u₂ i ∈ ({-1, 0, 1} : Set ℚ))
    (hu₃ : ∀ i : Fin 4, u₃ i ∈ ({-1, 0, 1} : Set ℚ))
    (hC_ne : cross4 u₁ u₂ u₃ 1 - cross4 u₁ u₂ u₃ 2 ≠ 0)
    (hC_eq : cross4 u₁ u₂ u₃ 0 * cross4 u₁ u₂ u₃ 3 - cross4 u₁ u₂ u₃ 1 * cross4 u₁ u₂ u₃ 2 =
      128 * (cross4 u₁ u₂ u₃ 1 - cross4 u₁ u₂ u₃ 2) ^ 2) : False := by
  have pull_int : ∀ w : Fin 4 → ℚ, (∀ i, w i ∈ ({-1, 0, 1} : Set ℚ)) →
      ∃ z : Fin 4 → ℤ, (∀ i, (z i : ℚ) = w i) ∧ (∀ i, |z i| ≤ 1) := by
    intro w hw
    have hex : ∀ i : Fin 4, ∃ z : ℤ, (z : ℚ) = w i ∧ |z| ≤ 1 := fun i => by
      have hi := hw i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h | h
      · exact ⟨-1, by simp [h], by norm_num⟩
      · exact ⟨0, by simp [h], by norm_num⟩
      · exact ⟨1, by simp [h], by norm_num⟩
    exact ⟨fun i => Classical.choose (hex i), fun i => (Classical.choose_spec (hex i)).1,
      fun i => (Classical.choose_spec (hex i)).2⟩
  rcases pull_int u₁ hu₁ with ⟨z₁, hz₁_cast, hz₁_bd⟩
  rcases pull_int u₂ hu₂ with ⟨z₂, hz₂_cast, hz₂_bd⟩
  rcases pull_int u₃ hu₃ with ⟨z₃, hz₃_cast, hz₃_bd⟩
  let det3Z (a b c : Fin 3 → ℤ) : ℤ :=
    a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)
  let c0 : ℤ :=  det3Z ![z₁ 1, z₁ 2, z₁ 3] ![z₂ 1, z₂ 2, z₂ 3] ![z₃ 1, z₃ 2, z₃ 3]
  let c1Z : ℤ := -det3Z ![z₁ 0, z₁ 2, z₁ 3] ![z₂ 0, z₂ 2, z₂ 3] ![z₃ 0, z₃ 2, z₃ 3]
  let c2Z : ℤ :=  det3Z ![z₁ 0, z₁ 1, z₁ 3] ![z₂ 0, z₂ 1, z₂ 3] ![z₃ 0, z₃ 1, z₃ 3]
  let c3 : ℤ := -det3Z ![z₁ 0, z₁ 1, z₁ 2] ![z₂ 0, z₂ 1, z₂ 2] ![z₃ 0, z₃ 1, z₃ 2]
  have hc_cast : (c0 : ℚ) = cross4 u₁ u₂ u₃ 0 ∧ (c1Z : ℚ) = cross4 u₁ u₂ u₃ 1 ∧
      (c2Z : ℚ) = cross4 u₁ u₂ u₃ 2 ∧ (c3 : ℚ) = cross4 u₁ u₂ u₃ 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [c0, c1Z, c2Z, c3, det3Z, cross4, det3,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      simp [hz₁_cast, hz₂_cast, hz₃_cast]
  have hZ_eq : c0 * c3 - c1Z * c2Z = 128 * (c1Z - c2Z) ^ 2 := by
    have hq : ((c0 * c3 - c1Z * c2Z : ℤ) : ℚ) = ((128 * (c1Z - c2Z) ^ 2 : ℤ) : ℚ) := by
      push_cast
      rw [hc_cast.1, hc_cast.2.1, hc_cast.2.2.1, hc_cast.2.2.2]
      exact hC_eq
    exact_mod_cast hq
  have hZ_ne : c1Z - c2Z ≠ 0 := by
    intro h; apply hC_ne; rw [← hc_cast.2.1, ← hc_cast.2.2.1]; exact_mod_cast h
  have hc0_bd : |c0| ≤ 6 := det3_int_bound
    (fun i => by fin_cases i <;> simp [hz₁_bd])
    (fun i => by fin_cases i <;> simp [hz₂_bd])
    (fun i => by fin_cases i <;> simp [hz₃_bd])
  have hc1_bd : |c1Z| ≤ 6 := by
    rw [abs_neg]
    exact det3_int_bound
      (fun i => by fin_cases i <;> simp [hz₁_bd])
      (fun i => by fin_cases i <;> simp [hz₂_bd])
      (fun i => by fin_cases i <;> simp [hz₃_bd])
  have hc2_bd : |c2Z| ≤ 6 := det3_int_bound
    (fun i => by fin_cases i <;> simp [hz₁_bd])
    (fun i => by fin_cases i <;> simp [hz₂_bd])
    (fun i => by fin_cases i <;> simp [hz₃_bd])
  have hc3_bd : |c3| ≤ 6 := by
    rw [abs_neg]
    exact det3_int_bound
      (fun i => by fin_cases i <;> simp [hz₁_bd])
      (fun i => by fin_cases i <;> simp [hz₂_bd])
      (fun i => by fin_cases i <;> simp [hz₃_bd])
  have hsq1 : (1 : ℤ) ≤ (c1Z - c2Z) ^ 2 := by
    have : (0 : ℤ) < (c1Z - c2Z) ^ 2 := sq_pos_of_ne_zero hZ_ne
    omega
  have h03 : c0 * c3 ≤ 36 :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact mul_le_mul hc0_bd hc3_bd (abs_nonneg _) (by norm_num))
  have h12 : -(c1Z * c2Z) ≤ 36 :=
    le_trans (neg_le_abs _) (by rw [abs_mul]; exact mul_le_mul hc1_bd hc2_bd (abs_nonneg _) (by norm_num))
  omega

private lemma no_01n1_orth_span {v : Fin 4 → ℚ} {T : Set (Fin 4 → ℚ)}
    (hT_coeff : ∀ w ∈ T, ∀ i : Fin 4, w i ∈ ({-1, 0, 1} : Set ℚ))
    (hT_orth : ∀ w ∈ T, dot4 w v = 0)
    (hspan : ∀ x : Fin 4 → ℚ, dot4 x v = 0 → x ∈ Submodule.span ℚ T)
    (hΔ : v 1 - v 2 ≠ 0)
    (hdet : v 0 * v 3 - v 1 * v 2 = 128 * (v 1 - v 2) ^ 2) :
    False := by
  have hvv_pos : 0 < dot4 v v := by
    unfold dot4
    have hsq : 0 < (v 1 - v 2) ^ 2 := sq_pos_of_ne_zero hΔ
    have h12 : 0 < v 1 * v 1 + v 2 * v 2 := by nlinarith [sq_nonneg (v 1 + v 2)]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 3)]
  rcases exists_three_orth_span hT_coeff hT_orth hspan hvv_pos with
    ⟨u₁, u₂, u₃, hu1, hu2, hu3, hspan3_eq⟩
  set C := cross4 u₁ u₂ u₃
  have hvC_ne : dot4 v C ≠ 0 :=
    cross4_dot_ne_zero (fun x hx => by rw [hspan3_eq]; exact hspan x hx) hvv_pos
  -- Show (dot4 v v) • C = (dot4 v C) • v
  let y : Fin 4 → ℚ := (dot4 v v) • C - (dot4 v C) • v
  have hy_orth_v : dot4 y v = 0 := by
    simp only [y, dot4, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hy_in_W : y ∈ Submodule.span ℚ ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)) := by
    rw [hspan3_eq]
    exact hspan y hy_orth_v
  have hy_orth_u : dot4 u₁ y = 0 ∧ dot4 u₂ y = 0 ∧ dot4 u₃ y = 0 := by
    rcases dot4_cross4_self u₁ u₂ u₃ with ⟨hc1, hc2, hc3⟩
    have hv1 := hT_orth u₁ hu1
    have hv2 := hT_orth u₂ hu2
    have hv3 := hT_orth u₃ hu3
    refine ⟨?_, ?_, ?_⟩
    · have hlin : dot4 u₁ y = dot4 v v * dot4 u₁ C - dot4 v C * dot4 u₁ v := by
        simp [y, dot4]; ring
      rw [hlin, hc1, hv1]; ring
    · have hlin : dot4 u₂ y = dot4 v v * dot4 u₂ C - dot4 v C * dot4 u₂ v := by
        simp [y, dot4]; ring
      rw [hlin, hc2, hv2]; ring
    · have hlin : dot4 u₃ y = dot4 v v * dot4 u₃ C - dot4 v C * dot4 u₃ v := by
        simp [y, dot4]; ring
      rw [hlin, hc3, hv3]; ring
  have hyy0 : dot4 y y = 0 := by
    have hgen : ∀ w ∈ Submodule.span ℚ ({u₁, u₂, u₃} : Set (Fin 4 → ℚ)), dot4 w y = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem x hx =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl
        · exact hy_orth_u.1
        · exact hy_orth_u.2.1
        · exact hy_orth_u.2.2
      | zero => simp [dot4]
      | add x₁ x₂ _ _ h1 h2 =>
        have : dot4 (x₁ + x₂) y = dot4 x₁ y + dot4 x₂ y := by simp [dot4]; ring
        rw [this, h1, h2, add_zero]
      | smul a x _ hx =>
        have : dot4 (a • x) y = a * dot4 x y := by simp [dot4]; ring
        rw [this, hx, mul_zero]
    exact hgen y hy_in_W
  have hy_zero : ∀ i : Fin 4, y i = 0 := by
    unfold dot4 at hyy0
    have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    have h2 : y 2 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    have h3 : y 3 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]
    intro i; fin_cases i <;> assumption
  set t : ℚ := dot4 v v / dot4 v C
  have ht_ne : t ≠ 0 := div_ne_zero (ne_of_gt hvv_pos) hvC_ne
  have hv_eq : ∀ i : Fin 4, v i = t * C i := by
    intro i
    have hi : dot4 v v * C i - dot4 v C * v i = 0 := hy_zero i
    have h1 : dot4 v C * v i = dot4 v v * C i := sub_eq_zero.mp hi |>.symm
    calc v i = (dot4 v C * v i) / dot4 v C := (mul_div_cancel_left₀ _ hvC_ne).symm
      _ = (dot4 v v * C i) / dot4 v C := by rw [h1]
      _ = t * C i := by simp [t, mul_div_right_comm]
  have hC_ne : C 1 - C 2 ≠ 0 := by
    intro h
    apply hΔ
    rw [hv_eq 1, hv_eq 2, ← mul_sub, h, mul_zero]
  have hC_eq : C 0 * C 3 - C 1 * C 2 = 128 * (C 1 - C 2) ^ 2 := by
    rw [hv_eq 0, hv_eq 1, hv_eq 2, hv_eq 3] at hdet
    have hfac : t ^ 2 * (C 0 * C 3 - C 1 * C 2 - 128 * (C 1 - C 2) ^ 2) = 0 := by linarith
    have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht_ne
    linarith [(mul_eq_zero.mp hfac).resolve_left ht2]
  exact cross4_int_contradiction (hT_coeff u₁ hu1) (hT_coeff u₂ hu2) (hT_coeff u₃ hu3) hC_ne hC_eq

/-! ### Section 5: Ruling out any `{-1, 0, 1}` quiver presentation of `B0` and final disproof -/

private lemma unique_vertex_of_equiv
    (V' : Type) [Fintype V'] [DecidableEq V'] [Quiver V'] [∀ u v : V', Finite (u ⟶ v)]
    (I' : TwoSidedIdeal (PathAlgebra ℚ V'))
    (hI_le : I' ≤ lenGeIdeal ℚ V' 2)
    (φ : B0 ≃ₐ[ℚ] QuotAlg I') :
    ∃ v0 : V', ∀ v : V', v = v0 := by
  let mk' : PathAlgebra ℚ V' →+* QuotAlg I' := I'.ringCon.mk'
  have hmk'_eq_zero : ∀ f : PathAlgebra ℚ V', mk' f = 0 ↔ f ∈ I' := fun f => by
    change I'.ringCon.mk' f = I'.ringCon.mk' 0 ↔ f ∈ I'
    exact (RingCon.eq I'.ringCon).trans (by rw [TwoSidedIdeal.rel_iff, sub_zero])
  have hV'_nonempty : Nonempty V' := by
    by_contra hne
    have : IsEmpty V' := not_nonempty_iff.mp hne
    have h1zero : (1 : PathAlgebra ℚ V') = 0 := by
      change pathOne = 0
      simp [pathOne]
    have h1Q : (1 : QuotAlg I') = 0 := by
      change mk' (1 : PathAlgebra ℚ V') = 0
      rw [h1zero, map_zero]
    have h1B : (1 : B0) = 0 := φ.injective (by rw [map_one, map_zero, h1Q])
    have hc := congr_arg c1 h1B
    rw [B0_coords_basis.1.1] at hc
    have hc0 : c1 (0 : B0) = 0 := by change c1A (mk0 0) = 0; rfl
    linarith
  rcases hV'_nonempty with ⟨v0⟩
  refine ⟨v0, fun v => ?_⟩
  by_contra hvne
  let ev0 : QuotAlg I' := mk' (Finsupp.single ⟨v0, v0, Quiver.Path.nil⟩ 1)
  let ev : QuotAlg I' := mk' (Finsupp.single ⟨v, v, Quiver.Path.nil⟩ 1)
  have hidem : ∀ w : V', mk' (Finsupp.single ⟨w, w, Quiver.Path.nil⟩ 1) *
      mk' (Finsupp.single ⟨w, w, Quiver.Path.nil⟩ 1) =
      mk' (Finsupp.single ⟨w, w, Quiver.Path.nil⟩ 1) := fun w => by
    rw [← map_mul, single_mul_single, dif_pos rfl, mul_one]; rfl
  have hne0 : ∀ w : V', mk' (Finsupp.single ⟨w, w, Quiver.Path.nil⟩ 1) ≠ 0 := fun w h0 => by
    have hmem : (Finsupp.single ⟨w, w, Quiver.Path.nil⟩ (1 : ℚ) : PathAlgebra ℚ V') ∈
        lenGeIdeal ℚ V' 2 := hI_le ((hmk'_eq_zero _).mp h0)
    have hv0 := (mem_lenGeIdeal.mp hmem) ⟨w, w, Quiver.Path.nil⟩ (by simp)
    simp at hv0
  have horth : ev0 * ev = 0 := by
    change mk' (Finsupp.single ⟨v0, v0, Quiver.Path.nil⟩ 1) *
      mk' (Finsupp.single ⟨v, v, Quiver.Path.nil⟩ 1) = 0
    rw [← map_mul, single_mul_single, dif_neg (Ne.symm hvne), map_zero]
  exact B0_no_orth_idem (φ.symm ev0) (φ.symm ev)
    (by rw [← map_mul, hidem v0]) (fun h => hne0 v0 (φ.symm.injective (by rwa [map_zero])))
    (by rw [← map_mul, hidem v]) (fun h => hne0 v (φ.symm.injective (by rwa [map_zero])))
    (by rw [← map_mul, horth, map_zero])

private lemma len_coords_of_equiv
    (V' : Type) [Fintype V'] [DecidableEq V'] [Quiver V'] [∀ u v : V', Finite (u ⟶ v)]
    (I' : TwoSidedIdeal (PathAlgebra ℚ V'))
    {m : ℕ} (hm_le : lenGeIdeal ℚ V' m ≤ I')
    (φ : B0 ≃ₐ[ℚ] QuotAlg I')
    {v0 : V'} (hV'_sub : ∀ v : V', v = v0) :
    (∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 1 → c1 (φ.symm (I'.ringCon.mk' g)) = 0) ∧
    (∀ f : PathAlgebra ℚ V', c1 (φ.symm (I'.ringCon.mk' f)) = f ⟨v0, v0, Quiver.Path.nil⟩) ∧
    (∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 2 →
      c1 (φ.symm (I'.ringCon.mk' g)) = 0 ∧ cx (φ.symm (I'.ringCon.mk' g)) = 0 ∧
      cy (φ.symm (I'.ringCon.mk' g)) = 0) ∧
    (∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 3 → φ.symm (I'.ringCon.mk' g) = 0) := by
  let mk' : PathAlgebra ℚ V' →+* QuotAlg I' := I'.ringCon.mk'
  have hmk'_eq_zero : ∀ f : PathAlgebra ℚ V', mk' f = 0 ↔ f ∈ I' := fun f => by
    change I'.ringCon.mk' f = I'.ringCon.mk' 0 ↔ f ∈ I'
    exact (RingCon.eq I'.ringCon).trans (by rw [TwoSidedIdeal.rel_iff, sub_zero])
  have hmk'_smul : ∀ (k : ℚ) (f : PathAlgebra ℚ V'),
      mk' (k • f) = algebraMap ℚ (QuotAlg I') k * mk' f :=
    mk_smul_eq_algMul I'
  have hφ_smul : ∀ (k : ℚ) (x : QuotAlg I'),
      φ.symm (algebraMap ℚ (QuotAlg I') k * x) = k • φ.symm x := fun k x => by
    rw [map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  have hrat_pow_zero : ∀ {x : ℚ} {n : ℕ}, x ^ n = 0 → x = 0 := by
    intro x n
    induction n with
    | zero => intro h; norm_num at h
    | succ n ih => intro h; rw [pow_succ] at h; exact (mul_eq_zero.mp h).elim ih id
  have hlen1_c1 : ∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 1 → c1 (φ.symm (mk' g)) = 0 := by
    intro g hg
    have hpow_I : g ^ m ∈ I' := hm_le (pow_mem_lenGe hg m)
    have hpow_Q : (mk' g) ^ m = 0 := by
      rw [← map_pow]; exact (hmk'_eq_zero _).mpr hpow_I
    have hpow_B : (φ.symm (mk' g)) ^ m = 0 := by
      rw [← map_pow, hpow_Q, map_zero]
    have hpow_c1 : (c1 (φ.symm (mk' g))) ^ m = 0 := by
      rw [← B0_c1_pow, hpow_B]; change c1A (mk0 0) = 0; rfl
    exact hrat_pow_zero hpow_c1
  have h1_single : (1 : PathAlgebra ℚ V') = Finsupp.single ⟨v0, v0, Quiver.Path.nil⟩ 1 := by
    change pathOne = _
    unfold pathOne
    rw [Finset.sum_eq_single v0]
    · intro w _ hw; exact absurd (hV'_sub w) hw
    · intro h; exact absurd (Finset.mem_univ v0) h
  have hc1_mk' : ∀ f : PathAlgebra ℚ V', c1 (φ.symm (mk' f)) = f ⟨v0, v0, Quiver.Path.nil⟩ := by
    intro f
    set k := f ⟨v0, v0, Quiver.Path.nil⟩
    have hdiff : f - k • (1 : PathAlgebra ℚ V') ∈ lenGeIdeal ℚ V' 1 := by
      rw [mem_lenGeIdeal]
      intro p hp
      rcases p with ⟨u, v, path⟩
      rcases (hV'_sub u).symm with rfl
      rcases (hV'_sub v).symm with rfl
      cases path with
      | nil => simp [h1_single, k]
      | cons _ _ => simp at hp
    have hdecomp : f = k • (1 : PathAlgebra ℚ V') + (f - k • (1 : PathAlgebra ℚ V')) := by abel
    have h1 : φ.symm (mk' f) = k • (1 : B0) + φ.symm (mk' (f - k • 1)) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_add, hmk'_smul, hφ_smul, map_one, map_one]
    rw [h1, c1_add, c1_smul, B0_coords_basis.1.1, mul_one, hlen1_c1 _ hdiff, add_zero]
  have hlen2_cxy : ∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 2 →
      c1 (φ.symm (mk' g)) = 0 ∧ cx (φ.symm (mk' g)) = 0 ∧ cy (φ.symm (mk' g)) = 0 := by
    intro g hg
    have hg_raw := mem_lenGeIdeal.mp hg
    have hg1 : g ∈ lenGeIdeal ℚ V' 1 := mem_lenGeIdeal.mpr (fun p hp => hg_raw p (by omega))
    refine ⟨hlen1_c1 g hg1, ?_, ?_⟩
    · rw [← Finsupp.sum_single g]
      simp only [Finsupp.sum, map_sum]
      have hsum : ∀ (s : Finset (Σ u v : V', Quiver.Path u v)) (F : (Σ u v : V', Quiver.Path u v) → B0),
          cx (∑ p ∈ s, F p) = ∑ p ∈ s, cx (F p) := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => change cxA (mk0 0) = 0; rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, cx_add, ih]
      rw [hsum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hlen : 2 ≤ p.2.2.length := by
        by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hg_raw p (by omega))
      rcases p with ⟨u, v, path⟩
      dsimp only at hlen
      rcases path_split_left path (by omega) with ⟨w, a, q, rfl, hqlen⟩
      have hfac : (Finsupp.single ⟨u, v, a.toPath.comp q⟩ (g ⟨u, v, a.toPath.comp q⟩) : PathAlgebra ℚ V') =
          Finsupp.single ⟨u, w, a.toPath⟩ (g ⟨u, v, a.toPath.comp q⟩) * Finsupp.single ⟨w, v, q⟩ 1 := by
        rw [single_mul_single, dif_pos rfl, mul_one]
      rw [hfac, map_mul, map_mul, cx_mul]
      have h1 : c1 (φ.symm (mk' (Finsupp.single ⟨u, w, a.toPath⟩ (g ⟨u, v, a.toPath.comp q⟩)))) = 0 :=
        hlen1_c1 _ (mem_lenGeIdeal.mpr (fun r hr => by rw [Finsupp.single_apply]; split_ifs with h <;> [subst h; rfl]; simp at hr))
      have h2 : c1 (φ.symm (mk' (Finsupp.single ⟨w, v, q⟩ 1))) = 0 :=
        hlen1_c1 _ (single_mem_lenGe_of_len (by simp at hlen ⊢; omega))
      rw [h1, h2]; ring
    · rw [← Finsupp.sum_single g]
      simp only [Finsupp.sum, map_sum]
      have hsum : ∀ (s : Finset (Σ u v : V', Quiver.Path u v)) (F : (Σ u v : V', Quiver.Path u v) → B0),
          cy (∑ p ∈ s, F p) = ∑ p ∈ s, cy (F p) := by
        intro s F
        induction s using Finset.cons_induction with
        | empty => change cyA (mk0 0) = 0; rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, cy_add, ih]
      rw [hsum]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hlen : 2 ≤ p.2.2.length := by
        by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hg_raw p (by omega))
      rcases p with ⟨u, v, path⟩
      dsimp only at hlen
      rcases path_split_left path (by omega) with ⟨w, a, q, rfl, hqlen⟩
      have hfac : (Finsupp.single ⟨u, v, a.toPath.comp q⟩ (g ⟨u, v, a.toPath.comp q⟩) : PathAlgebra ℚ V') =
          Finsupp.single ⟨u, w, a.toPath⟩ (g ⟨u, v, a.toPath.comp q⟩) * Finsupp.single ⟨w, v, q⟩ 1 := by
        rw [single_mul_single, dif_pos rfl, mul_one]
      rw [hfac, map_mul, map_mul, cy_mul]
      have h1 : c1 (φ.symm (mk' (Finsupp.single ⟨u, w, a.toPath⟩ (g ⟨u, v, a.toPath.comp q⟩)))) = 0 :=
        hlen1_c1 _ (mem_lenGeIdeal.mpr (fun r hr => by rw [Finsupp.single_apply]; split_ifs with h <;> [subst h; rfl]; simp at hr))
      have h2 : c1 (φ.symm (mk' (Finsupp.single ⟨w, v, q⟩ 1))) = 0 :=
        hlen1_c1 _ (single_mem_lenGe_of_len (by simp at hlen ⊢; omega))
      rw [h1, h2]; ring
  have hlen3_zero : ∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 3 → φ.symm (mk' g) = 0 := by
    intro g hg
    have hg_raw := mem_lenGeIdeal.mp hg
    rw [← Finsupp.sum_single g]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hlen : 3 ≤ p.2.2.length := by
      by_contra hlt; exact (Finsupp.mem_support_iff.mp hp) (hg_raw p (by omega))
    rcases p with ⟨u, v, path⟩
    dsimp only at hlen
    rcases path_split_left path (by omega) with ⟨w₁, a₁, q₁, rfl, hq₁⟩
    rcases path_split_left q₁ (by omega) with ⟨w₂, a₂, q₂, rfl, hq₂⟩
    have hfac : (Finsupp.single ⟨u, v, a₁.toPath.comp (a₂.toPath.comp q₂)⟩
          (g ⟨u, v, a₁.toPath.comp (a₂.toPath.comp q₂)⟩) : PathAlgebra ℚ V') =
        Finsupp.single ⟨u, w₁, a₁.toPath⟩ (g ⟨u, v, a₁.toPath.comp (a₂.toPath.comp q₂)⟩) *
          (Finsupp.single ⟨w₁, w₂, a₂.toPath⟩ 1 * Finsupp.single ⟨w₂, v, q₂⟩ 1) := by
      rw [single_mul_single, dif_pos rfl, mul_one, single_mul_single, dif_pos rfl, mul_one]
    rw [hfac, map_mul, map_mul, map_mul, map_mul]
    set x1 := φ.symm (mk' (Finsupp.single ⟨u, w₁, a₁.toPath⟩ (g ⟨u, v, a₁.toPath.comp (a₂.toPath.comp q₂)⟩)))
    set x2 := φ.symm (mk' (Finsupp.single ⟨w₁, w₂, a₂.toPath⟩ 1))
    set x3 := φ.symm (mk' (Finsupp.single ⟨w₂, v, q₂⟩ 1))
    have hc1_1 : c1 x1 = 0 := hlen1_c1 _ (mem_lenGeIdeal.mpr (fun r hr => by rw [Finsupp.single_apply]; split_ifs with h <;> [subst h; rfl]; simp at hr))
    have hc1_2 : c1 x2 = 0 := hlen1_c1 _ (single_mem_lenGe_of_len (by simp))
    have hc1_3 : c1 x3 = 0 := hlen1_c1 _ (single_mem_lenGe_of_len (by simp at hlen ⊢; omega))
    have h23 : x2 * x3 = (128 * cx x2 * cx x3 + cx x2 * cy x3 + cy x2 * cy x3) • Ω0 := by
      rw [B0_mul_formula x2 x3, hc1_2, hc1_3]; simp
    rw [h23, Algebra.mul_smul_comm]
    have hx1Ω : x1 * Ω0 = 0 := by
      rw [B0_mul_formula x1 Ω0, hc1_1]
      simp [B0_coords_basis]
    rw [hx1Ω, smul_zero]
  exact ⟨hlen1_c1, hc1_mk', hlen2_cxy, hlen3_zero⟩

private lemma two_arrows_of_equiv
    (V' : Type) [Fintype V'] [DecidableEq V'] [Quiver V'] [∀ u v : V', Finite (u ⟶ v)]
    (I' : TwoSidedIdeal (PathAlgebra ℚ V'))
    (hI_le : I' ≤ lenGeIdeal ℚ V' 2)
    (φ : B0 ≃ₐ[ℚ] QuotAlg I')
    {v0 : V'} (hV'_sub : ∀ v : V', v = v0)
    (hlen1_c1 : ∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 1 → c1 (φ.symm (I'.ringCon.mk' g)) = 0)
    (hc1_mk' : ∀ f : PathAlgebra ℚ V', c1 (φ.symm (I'.ringCon.mk' f)) = f ⟨v0, v0, Quiver.Path.nil⟩)
    (hlen2_cxy : ∀ g : PathAlgebra ℚ V', g ∈ lenGeIdeal ℚ V' 2 →
      c1 (φ.symm (I'.ringCon.mk' g)) = 0 ∧ cx (φ.symm (I'.ringCon.mk' g)) = 0 ∧
      cy (φ.symm (I'.ringCon.mk' g)) = 0) :
    ∃ α β : v0 ⟶ v0, α ≠ β ∧ (∀ γ : v0 ⟶ v0, γ = α ∨ γ = β) ∧
      cx (φ.symm (I'.ringCon.mk' (Finsupp.single ⟨v0, v0, α.toPath⟩ 1))) *
        cy (φ.symm (I'.ringCon.mk' (Finsupp.single ⟨v0, v0, β.toPath⟩ 1))) -
      cy (φ.symm (I'.ringCon.mk' (Finsupp.single ⟨v0, v0, α.toPath⟩ 1))) *
        cx (φ.symm (I'.ringCon.mk' (Finsupp.single ⟨v0, v0, β.toPath⟩ 1))) ≠ 0 := by
  let mk' : PathAlgebra ℚ V' →+* QuotAlg I' := I'.ringCon.mk'
  have hmk'_eq_zero : ∀ f : PathAlgebra ℚ V', mk' f = 0 ↔ f ∈ I' := fun f => by
    change I'.ringCon.mk' f = I'.ringCon.mk' 0 ↔ f ∈ I'
    exact (RingCon.eq I'.ringCon).trans (by rw [TwoSidedIdeal.rel_iff, sub_zero])
  have hmk'_smul : ∀ (k : ℚ) (f : PathAlgebra ℚ V'),
      mk' (k • f) = algebraMap ℚ (QuotAlg I') k * mk' f :=
    mk_smul_eq_algMul I'
  have hφ_smul : ∀ (k : ℚ) (x : QuotAlg I'),
      φ.symm (algebraMap ℚ (QuotAlg I') k * x) = k • φ.symm x := fun k x => by
    rw [map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  have lift_mk' : ∀ q : QuotAlg I', ∃ f : PathAlgebra ℚ V', mk' f = q := fun q =>
    Quotient.inductionOn' q (fun f => ⟨f, rfl⟩)
  rcases lift_mk' (φ X0) with ⟨fX, hfX⟩
  rcases lift_mk' (φ Y0) with ⟨fY, hfY⟩
  have hfX_len1 : fX ∈ lenGeIdeal ℚ V' 1 := by
    rw [mem_lenGeIdeal]
    intro p hp
    rcases p with ⟨u, v, path⟩
    rcases (hV'_sub u).symm with rfl
    rcases (hV'_sub v).symm with rfl
    cases path with
    | nil =>
      rw [← hc1_mk' fX, hfX, φ.symm_apply_apply]
      exact B0_coords_basis.2.1.1
    | cons _ _ => simp at hp
  have hfY_len1 : fY ∈ lenGeIdeal ℚ V' 1 := by
    rw [mem_lenGeIdeal]
    intro p hp
    rcases p with ⟨u, v, path⟩
    rcases (hV'_sub u).symm with rfl
    rcases (hV'_sub v).symm with rfl
    cases path with
    | nil =>
      rw [← hc1_mk' fY, hfY, φ.symm_apply_apply]
      exact B0_coords_basis.2.2.1.1
    | cons _ _ => simp at hp
  have hΩ_lift : mk' (fX * fY) = φ Ω0 ∧ fX * fY ∈ lenGeIdeal ℚ V' 2 := by
    refine ⟨?_, mul_mem_lenGe hfX_len1 hfY_len1⟩
    rw [map_mul, hfX, hfY, ← map_mul, B0_mul_rules.2.1]
  let imgA (a : v0 ⟶ v0) : B0 := φ.symm (mk' (Finsupp.single ⟨v0, v0, a.toPath⟩ 1))
  let _ : Fintype (v0 ⟶ v0) := Fintype.ofFinite (v0 ⟶ v0)
  have hsum_cx : ∀ (s : Finset (v0 ⟶ v0)) (F : (v0 ⟶ v0) → B0),
      cx (∑ a ∈ s, F a) = ∑ a ∈ s, cx (F a) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => change cxA (mk0 0) = 0; rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, cx_add, ih]
  have hsum_cy : ∀ (s : Finset (v0 ⟶ v0)) (F : (v0 ⟶ v0) → B0),
      cy (∑ a ∈ s, F a) = ∑ a ∈ s, cy (F a) := by
    intro s F
    induction s using Finset.cons_induction with
    | empty => change cyA (mk0 0) = 0; rfl
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, cy_add, ih]
  have hcx_len1_expand : ∀ f : PathAlgebra ℚ V', f ∈ lenGeIdeal ℚ V' 1 →
      cx (φ.symm (mk' f)) = ∑ a : v0 ⟶ v0, f ⟨v0, v0, a.toPath⟩ * cx (imgA a) ∧
      cy (φ.symm (mk' f)) = ∑ a : v0 ⟶ v0, f ⟨v0, v0, a.toPath⟩ * cy (imgA a) := by
    intro f hf
    have hf_raw := mem_lenGeIdeal.mp hf
    let f1 : PathAlgebra ℚ V' := ∑ a : v0 ⟶ v0, f ⟨v0, v0, a.toPath⟩ • Finsupp.single ⟨v0, v0, a.toPath⟩ 1
    have hdiff2 : f - f1 ∈ lenGeIdeal ℚ V' 2 := by
      rw [mem_lenGeIdeal]
      intro p hp
      rcases p with ⟨u, v, path⟩
      rcases (hV'_sub u).symm with rfl
      rcases (hV'_sub v).symm with rfl
      cases path with
      | nil =>
        have hf0 : f ⟨v0, v0, Quiver.Path.nil⟩ = 0 := hf_raw ⟨v0, v0, Quiver.Path.nil⟩ (by simp)
        simp only [Finsupp.sub_apply, hf0, zero_sub, neg_eq_zero, f1, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [Finsupp.single_apply, if_neg (fun h => by
          have := congr_arg (fun q : Σ u v : V', Quiver.Path u v => q.2.2.length) h; simp at this),
          mul_zero]
      | @cons w _ p' a =>
        rcases (hV'_sub w).symm with rfl
        cases p' with
        | nil =>
          simp only [Finsupp.sub_apply, f1, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            smul_eq_mul]
          rw [Finset.sum_eq_single a]
          · change f (⟨v0, v0, a.toPath⟩ : Σ u v : V', Quiver.Path u v) -
              f (⟨v0, v0, a.toPath⟩ : Σ u v : V', Quiver.Path u v) *
              (Finsupp.single (⟨v0, v0, a.toPath⟩ : Σ u v : V', Quiver.Path u v) (1 : ℚ))
                (⟨v0, v0, a.toPath⟩ : Σ u v : V', Quiver.Path u v) = 0
            simp
          · intro b _ hba
            have hne : (⟨v0, v0, b.toPath⟩ : Σ u v : V', Quiver.Path u v) ≠ ⟨v0, v0, Quiver.Path.nil.cons a⟩ := fun h =>
              hba (eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2)
            rw [Finsupp.single_apply, if_neg hne, mul_zero]
          · intro ha; exact absurd (Finset.mem_univ a) ha
        | cons _ _ => simp at hp
    have hsplit : φ.symm (mk' f) = φ.symm (mk' f1) + φ.symm (mk' (f - f1)) := by
      have : f = f1 + (f - f1) := by abel
      conv_lhs => rw [this]
      rw [map_add, map_add]
    refine ⟨?_, ?_⟩
    · rw [hsplit, cx_add, (hlen2_cxy _ hdiff2).2.1, add_zero]
      simp only [f1, map_sum, hmk'_smul, hφ_smul, hsum_cx, cx_smul]
      rfl
    · rw [hsplit, cy_add, (hlen2_cxy _ hdiff2).2.2, add_zero]
      simp only [f1, map_sum, hmk'_smul, hφ_smul, hsum_cy, cy_smul]
      rfl
  have harrows_li : ∀ c : (v0 ⟶ v0) → ℚ,
      (∑ a : v0 ⟶ v0, c a * cx (imgA a) = 0) →
      (∑ a : v0 ⟶ v0, c a * cy (imgA a) = 0) →
      ∀ a : v0 ⟶ v0, c a = 0 := by
    intro c hcx0 hcy0
    let z : PathAlgebra ℚ V' := ∑ a : v0 ⟶ v0, c a • Finsupp.single ⟨v0, v0, a.toPath⟩ 1
    have hz_len1 : z ∈ lenGeIdeal ℚ V' 1 := by
      rw [mem_lenGeIdeal]
      intro p hp
      simp only [z, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finsupp.single_apply, if_neg (fun h => by subst h; simp at hp), mul_zero]
    have hz_c1 : c1 (φ.symm (mk' z)) = 0 := hlen1_c1 z hz_len1
    have hz_cx : cx (φ.symm (mk' z)) = 0 := by
      simp only [z, map_sum, hmk'_smul, hφ_smul, hsum_cx, cx_smul]
      exact hcx0
    have hz_cy : cy (φ.symm (mk' z)) = 0 := by
      simp only [z, map_sum, hmk'_smul, hφ_smul, hsum_cy, cy_smul]
      exact hcy0
    set r := cω (φ.symm (mk' z))
    have hz_eq_rΩ : φ.symm (mk' z) = r • Ω0 := by
      have hd := B0_decomp (φ.symm (mk' z))
      rw [hz_c1, hz_cx, hz_cy] at hd
      simpa using hd
    have hdiff_I : z - r • (fX * fY) ∈ I' := by
      rw [← hmk'_eq_zero, map_sub, hmk'_smul, hΩ_lift.1]
      apply φ.symm.injective
      rw [map_sub, hφ_smul, φ.symm_apply_apply, map_zero, hz_eq_rΩ, sub_self]
    have hz_len2 : z ∈ lenGeIdeal ℚ V' 2 := by
      have h1 : z - r • (fX * fY) ∈ lenGeIdeal ℚ V' 2 := hI_le hdiff_I
      have h2 : r • (fX * fY) ∈ lenGeIdeal ℚ V' 2 := by
        rw [Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ hΩ_lift.2
      have h3 := TwoSidedIdeal.add_mem _ h1 h2
      simpa using h3
    intro a
    have ha0 := (mem_lenGeIdeal.mp hz_len2) ⟨v0, v0, a.toPath⟩ (by simp)
    simp only [z, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] at ha0
    rw [Finset.sum_eq_single a] at ha0
    · simpa using ha0
    · intro b _ hba
      have hne : (⟨v0, v0, b.toPath⟩ : Σ u v : V', Quiver.Path u v) ≠ ⟨v0, v0, a.toPath⟩ := fun h =>
        hba (eq_of_heq (path_cons_eq (sigma_path_eq h)).2.2)
      rw [Finsupp.single_apply, if_neg hne, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hcard_arrows : Fintype.card (v0 ⟶ v0) = 2 := by
    let L : ((v0 ⟶ v0) → ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
      { toFun := fun c => (∑ a : v0 ⟶ v0, c a * cx (imgA a), ∑ a : v0 ⟶ v0, c a * cy (imgA a))
        map_add' := fun c₁ c₂ => by
          ext <;> simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun k c => by
          ext <;> simp [mul_assoc, Finset.mul_sum] }
    have hL_inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      ext a
      exact harrows_li c (congr_arg Prod.fst hc) (congr_arg Prod.snd hc) a
    have hL_surj : Function.Surjective L := by
      rintro ⟨s, t⟩
      have hX_exp := hcx_len1_expand fX hfX_len1
      have hY_exp := hcx_len1_expand fY hfY_len1
      rw [hfX, φ.symm_apply_apply, B0_coords_basis.2.1.2.1, B0_coords_basis.2.1.2.2.1] at hX_exp
      rw [hfY, φ.symm_apply_apply, B0_coords_basis.2.2.1.2.1, B0_coords_basis.2.2.1.2.2.1] at hY_exp
      refine ⟨fun a => s * fX ⟨v0, v0, a.toPath⟩ + t * fY ⟨v0, v0, a.toPath⟩, ?_⟩
      ext
      · change ∑ a : v0 ⟶ v0, (s * fX ⟨v0, v0, a.toPath⟩ + t * fY ⟨v0, v0, a.toPath⟩) * cx (imgA a) = s
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← hX_exp.1, ← hY_exp.1]; ring
      · change ∑ a : v0 ⟶ v0, (s * fX ⟨v0, v0, a.toPath⟩ + t * fY ⟨v0, v0, a.toPath⟩) * cy (imgA a) = t
        simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← hX_exp.2, ← hY_exp.2]; ring
    have heqv : ((v0 ⟶ v0) → ℚ) ≃ₗ[ℚ] (ℚ × ℚ) := LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩
    have hfr := LinearEquiv.finrank_eq heqv
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_prod, Module.finrank_self] at hfr
    omega
  rcases Finset.card_eq_two.mp (by simpa using hcard_arrows : (Finset.univ : Finset (v0 ⟶ v0)).card = 2)
    with ⟨α, β, hαβ, huniv_arr⟩
  have harr_cases : ∀ γ : v0 ⟶ v0, γ = α ∨ γ = β := fun γ => by
    have hm : γ ∈ ({α, β} : Finset (v0 ⟶ v0)) := by rw [← huniv_arr]; exact Finset.mem_univ γ
    simpa using hm
  refine ⟨α, β, hαβ, harr_cases, ?_⟩
  intro hΔ0
  have hX_exp := hcx_len1_expand fX hfX_len1
  have hY_exp := hcx_len1_expand fY hfY_len1
  rw [hfX, φ.symm_apply_apply, B0_coords_basis.2.1.2.1, B0_coords_basis.2.1.2.2.1] at hX_exp
  rw [hfY, φ.symm_apply_apply, B0_coords_basis.2.2.1.2.1, B0_coords_basis.2.2.1.2.2.1] at hY_exp
  simp only [huniv_arr, Finset.sum_pair hαβ] at hX_exp hY_exp
  have h1 : fX ⟨v0, v0, α.toPath⟩ * cx (imgA α) + fX ⟨v0, v0, β.toPath⟩ * cx (imgA β) = 1 := hX_exp.1.symm
  have h2 : fX ⟨v0, v0, α.toPath⟩ * cy (imgA α) + fX ⟨v0, v0, β.toPath⟩ * cy (imgA β) = 0 := hX_exp.2.symm
  have h3 : fY ⟨v0, v0, α.toPath⟩ * cx (imgA α) + fY ⟨v0, v0, β.toPath⟩ * cx (imgA β) = 0 := hY_exp.1.symm
  have h4 : fY ⟨v0, v0, α.toPath⟩ * cy (imgA α) + fY ⟨v0, v0, β.toPath⟩ * cy (imgA β) = 1 := hY_exp.2.symm
  have hdet1 : (fX ⟨v0, v0, α.toPath⟩ * fY ⟨v0, v0, β.toPath⟩ -
      fX ⟨v0, v0, β.toPath⟩ * fY ⟨v0, v0, α.toPath⟩) *
      (cx (imgA α) * cy (imgA β) - cy (imgA α) * cx (imgA β)) = 1 := by
    have : (fX ⟨v0, v0, α.toPath⟩ * fY ⟨v0, v0, β.toPath⟩ -
        fX ⟨v0, v0, β.toPath⟩ * fY ⟨v0, v0, α.toPath⟩) *
        (cx (imgA α) * cy (imgA β) - cy (imgA α) * cx (imgA β)) =
        (fX ⟨v0, v0, α.toPath⟩ * cx (imgA α) + fX ⟨v0, v0, β.toPath⟩ * cx (imgA β)) *
        (fY ⟨v0, v0, α.toPath⟩ * cy (imgA α) + fY ⟨v0, v0, β.toPath⟩ * cy (imgA β)) -
        (fX ⟨v0, v0, α.toPath⟩ * cy (imgA α) + fX ⟨v0, v0, β.toPath⟩ * cy (imgA β)) *
        (fY ⟨v0, v0, α.toPath⟩ * cx (imgA α) + fY ⟨v0, v0, β.toPath⟩ * cx (imgA β)) := by ring
    rw [this, h1, h2, h3, h4]; norm_num
  rw [hΔ0, mul_zero] at hdet1
  norm_num at hdet1

private lemma not_equiv_quotAlg_01n1
    (V' : Type) [Fintype V'] [DecidableEq V'] [Quiver V'] [∀ u v : V', Finite (u ⟶ v)]
    (I' : TwoSidedIdeal (PathAlgebra ℚ V'))
    (hadm : IsAdmissible I') (hcoeff : HasCoeffIn01Neg1 I')
    (φ : B0 ≃ₐ[ℚ] QuotAlg I') : False := by
  rcases hadm with ⟨m, _, hm_le, hI_le⟩
  rw [idealPow_eq_lenGe] at hm_le hI_le
  rcases hcoeff with ⟨S', hS'_span, hS'_coeff⟩
  let mk' : PathAlgebra ℚ V' →+* QuotAlg I' := I'.ringCon.mk'
  have hmk'_eq_zero : ∀ f : PathAlgebra ℚ V', mk' f = 0 ↔ f ∈ I' := fun f => by
    change I'.ringCon.mk' f = I'.ringCon.mk' 0 ↔ f ∈ I'
    exact (RingCon.eq I'.ringCon).trans (by rw [TwoSidedIdeal.rel_iff, sub_zero])
  have hmk'_smul : ∀ (k : ℚ) (f : PathAlgebra ℚ V'),
      mk' (k • f) = algebraMap ℚ (QuotAlg I') k * mk' f :=
    mk_smul_eq_algMul I'
  have hφ_smul : ∀ (k : ℚ) (x : QuotAlg I'),
      φ.symm (algebraMap ℚ (QuotAlg I') k * x) = k • φ.symm x := fun k x => by
    rw [map_mul, AlgEquiv.commutes, ← Algebra.smul_def]
  rcases unique_vertex_of_equiv V' I' hI_le φ with ⟨v0, hV'_sub⟩
  rcases len_coords_of_equiv V' I' hm_le φ hV'_sub with ⟨hlen1_c1, hc1_mk', hlen2_cxy, hlen3_zero⟩
  rcases two_arrows_of_equiv V' I' hI_le φ hV'_sub hlen1_c1 hc1_mk' hlen2_cxy with
    ⟨α, β, hαβ, harr_cases, hΔ_ne⟩
  have h1_single : (1 : PathAlgebra ℚ V') = Finsupp.single ⟨v0, v0, Quiver.Path.nil⟩ 1 := by
    change pathOne = _
    unfold pathOne
    rw [Finset.sum_eq_single v0]
    · intro w _ hw; exact absurd (hV'_sub w) hw
    · intro h; exact absurd (Finset.mem_univ v0) h
  let imgA (a : v0 ⟶ v0) : B0 := φ.symm (mk' (Finsupp.single ⟨v0, v0, a.toPath⟩ 1))
  have himgA_c1 : ∀ a : v0 ⟶ v0, c1 (imgA a) = 0 := fun a =>
    hlen1_c1 _ (single_mem_lenGe_of_len (by simp))
  set p11 := cx (imgA α)
  set p21 := cy (imgA α)
  set p12 := cx (imgA β)
  set p22 := cy (imgA β)
  set Δ := p11 * p22 - p21 * p12
  let p00 : Σ u v : V', Quiver.Path u v := ⟨v0, v0, α.toPath.comp α.toPath⟩
  let p01 : Σ u v : V', Quiver.Path u v := ⟨v0, v0, α.toPath.comp β.toPath⟩
  let p10 : Σ u v : V', Quiver.Path u v := ⟨v0, v0, β.toPath.comp α.toPath⟩
  let p11p : Σ u v : V', Quiver.Path u v := ⟨v0, v0, β.toPath.comp β.toPath⟩
  have hp2_eq_iff : ∀ a₁ b₁ a₂ b₂ : v0 ⟶ v0,
      (⟨v0, v0, a₁.toPath.comp b₁.toPath⟩ : Σ u v : V', Quiver.Path u v) =
        ⟨v0, v0, a₂.toPath.comp b₂.toPath⟩ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
    intro a₁ b₁ a₂ b₂
    constructor
    · intro h
      have hcons := path_cons_eq (sigma_path_eq h)
      have hmid : Quiver.Path.nil.cons a₁ = Quiver.Path.nil.cons a₂ := eq_of_heq hcons.2.1
      exact ⟨eq_of_heq (path_cons_eq hmid).2.2, eq_of_heq hcons.2.2⟩
    · rintro ⟨rfl, rfl⟩; rfl
  let a' : ℚ := 128 * p11 * p11 + p11 * p21 + p21 * p21
  let b' : ℚ := 128 * p11 * p12 + p11 * p22 + p21 * p22
  let c' : ℚ := 128 * p12 * p11 + p12 * p21 + p22 * p21
  let d' : ℚ := 128 * p12 * p12 + p12 * p22 + p22 * p22
  let v : Fin 4 → ℚ := ![a', b', c', d']
  have himg_len2 : ∀ g₁ g₂ : v0 ⟶ v0,
      φ.symm (mk' (Finsupp.single ⟨v0, v0, g₁.toPath.comp g₂.toPath⟩ 1)) =
        (128 * cx (imgA g₁) * cx (imgA g₂) + cx (imgA g₁) * cy (imgA g₂) + cy (imgA g₁) * cy (imgA g₂)) • Ω0 := by
    intro g₁ g₂
    have hfac : (Finsupp.single ⟨v0, v0, g₁.toPath.comp g₂.toPath⟩ (1 : ℚ) : PathAlgebra ℚ V') =
        Finsupp.single ⟨v0, v0, g₁.toPath⟩ 1 * Finsupp.single ⟨v0, v0, g₂.toPath⟩ 1 := by
      rw [single_mul_single, dif_pos rfl, mul_one]
    rw [hfac, map_mul, map_mul]
    change imgA g₁ * imgA g₂ = _
    rw [B0_mul_formula, himgA_c1 g₁, himgA_c1 g₂]
    simp
  let π₂ : PathAlgebra ℚ V' →ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun f => ![f p00, f p01, f p10, f p11p]
      map_add' := fun f g => by ext i; fin_cases i <;> simp
      map_smul' := fun k f => by ext i; fin_cases i <;> simp }
  have himg_of_lenGe2 : ∀ f : PathAlgebra ℚ V', f ∈ lenGeIdeal ℚ V' 2 →
      φ.symm (mk' f) = dot4 (π₂ f) v • Ω0 := by
    intro f hf
    have hf_raw := mem_lenGeIdeal.mp hf
    let f2 : PathAlgebra ℚ V' :=
      f p00 • Finsupp.single p00 1 + f p01 • Finsupp.single p01 1 +
      f p10 • Finsupp.single p10 1 + f p11p • Finsupp.single p11p 1
    have hdiff3 : f - f2 ∈ lenGeIdeal ℚ V' 3 := by
      rw [mem_lenGeIdeal]
      intro p hp
      rcases p with ⟨u, w, path⟩
      rcases (hV'_sub u).symm with rfl
      rcases (hV'_sub w).symm with rfl
      cases path with
      | nil =>
        have hf0 := hf_raw ⟨v0, v0, Quiver.Path.nil⟩ (by simp)
        simp [f2, p00, p01, p10, p11p, hf0]
      | @cons w₁ _ p₁ a₁ =>
        rcases (hV'_sub w₁).symm with rfl
        cases p₁ with
        | nil =>
          have hf1 := hf_raw ⟨v0, v0, Quiver.Path.nil.cons a₁⟩ (by simp)
          have hne : ∀ a b : v0 ⟶ v0, (⟨v0, v0, a.toPath.cons b⟩ : Σ u v : V', Quiver.Path u v) ≠
              ⟨v0, v0, Quiver.Path.nil.cons a₁⟩ := fun a b h => by
            have := congr_arg (fun q : Σ u v : V', Quiver.Path u v => q.2.2.length) h; simp at this
          simp [f2, p00, p01, p10, p11p, hf1, hne]
        | @cons w₂ _ p₂ a₂ =>
          rcases (hV'_sub w₂).symm with rfl
          cases p₂ with
          | nil =>
            have hp01 : p00 ≠ p01 := fun h => hαβ ((hp2_eq_iff α α α β).mp h).2
            have hp02 : p00 ≠ p10 := fun h => hαβ ((hp2_eq_iff α α β α).mp h).1
            have hp03 : p00 ≠ p11p := fun h => hαβ ((hp2_eq_iff α α β β).mp h).1
            have hp12 : p01 ≠ p10 := fun h => hαβ ((hp2_eq_iff α β β α).mp h).1
            have hp13 : p01 ≠ p11p := fun h => hαβ ((hp2_eq_iff α β β β).mp h).1
            have hp23 : p10 ≠ p11p := fun h => hαβ ((hp2_eq_iff β α β β).mp h).2
            rcases harr_cases a₂ with ha2 | ha2 <;> rcases harr_cases a₁ with ha1 | ha1
            · rw [ha2, ha1]
              change f p00 - (f p00 * (Finsupp.single p00 1) p00 + f p01 * (Finsupp.single p01 1) p00 +
                f p10 * (Finsupp.single p10 1) p00 + f p11p * (Finsupp.single p11p 1) p00) = 0
              rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hp01.symm,
                Finsupp.single_eq_of_ne' hp02.symm, Finsupp.single_eq_of_ne' hp03.symm]; ring
            · rw [ha2, ha1]
              change f p01 - (f p00 * (Finsupp.single p00 1) p01 + f p01 * (Finsupp.single p01 1) p01 +
                f p10 * (Finsupp.single p10 1) p01 + f p11p * (Finsupp.single p11p 1) p01) = 0
              rw [Finsupp.single_eq_of_ne' hp01, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne' hp12.symm, Finsupp.single_eq_of_ne' hp13.symm]; ring
            · rw [ha2, ha1]
              change f p10 - (f p00 * (Finsupp.single p00 1) p10 + f p01 * (Finsupp.single p01 1) p10 +
                f p10 * (Finsupp.single p10 1) p10 + f p11p * (Finsupp.single p11p 1) p10) = 0
              rw [Finsupp.single_eq_of_ne' hp02, Finsupp.single_eq_of_ne' hp12,
                Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hp23.symm]; ring
            · rw [ha2, ha1]
              change f p11p - (f p00 * (Finsupp.single p00 1) p11p + f p01 * (Finsupp.single p01 1) p11p +
                f p10 * (Finsupp.single p10 1) p11p + f p11p * (Finsupp.single p11p 1) p11p) = 0
              rw [Finsupp.single_eq_of_ne' hp03, Finsupp.single_eq_of_ne' hp13,
                Finsupp.single_eq_of_ne' hp23, Finsupp.single_eq_same]; ring
          | cons _ _ =>
            simp only [Quiver.Path.length_cons] at hp
            omega
    have hsplit : φ.symm (mk' f) = φ.symm (mk' f2) := by
      have : f = f2 + (f - f2) := by abel
      conv_lhs => rw [this]
      rw [map_add, map_add, hlen3_zero _ hdiff3, add_zero]
    rw [hsplit]
    simp only [f2, map_add, hmk'_smul, hφ_smul, p00, p01, p10, p11p, himg_len2, smul_smul]
    rw [← add_smul, ← add_smul, ← add_smul]
    congr 1
  -- Step 5.5: π₂(I') = span(π₂ '' S') = {w | dot4 w v = 0}, apply no_01n1_orth_span!
  let T : Set (Fin 4 → ℚ) := π₂ '' S'
  have hT_coeff : ∀ w ∈ T, ∀ i : Fin 4, w i ∈ ({-1, 0, 1} : Set ℚ) := by
    rintro w ⟨r, hr, rfl⟩ i
    fin_cases i <;> exact hS'_coeff r hr _
  have hT_orth : ∀ w ∈ T, dot4 w v = 0 := by
    rintro w ⟨r, hr, rfl⟩
    have hrI : r ∈ I' := by rw [← hS'_span]; exact TwoSidedIdeal.subset_span hr
    have h0 : φ.symm (mk' r) = 0 := by rw [(hmk'_eq_zero r).mpr hrI, map_zero]
    rw [himg_of_lenGe2 r (hI_le hrI)] at h0
    have hc := congr_arg cω h0
    rw [cω_smul, B0_coords_basis.2.2.2.2.2.2, mul_one] at hc
    have hc0 : cω (0 : B0) = 0 := by change cωA (mk0 0) = 0; rfl
    linarith
  have hπ₂_mul_left : ∀ (x y : PathAlgebra ℚ V'), y ∈ lenGeIdeal ℚ V' 2 →
      π₂ (x * y) = x ⟨v0, v0, Quiver.Path.nil⟩ • π₂ y := by
    intro x y hy
    set k := x ⟨v0, v0, Quiver.Path.nil⟩
    have hxdiff : x - k • (1 : PathAlgebra ℚ V') ∈ lenGeIdeal ℚ V' 1 := by
      rw [mem_lenGeIdeal]
      intro p hp
      rcases p with ⟨u, w, path⟩
      rcases (hV'_sub u).symm with rfl
      rcases (hV'_sub w).symm with rfl
      cases path with
      | nil => simp [h1_single, k]
      | cons _ _ => simp at hp
    have h3 : (x - k • 1) * y ∈ lenGeIdeal ℚ V' 3 := mul_mem_lenGe hxdiff hy
    have hmul : x * y = k • y + (x - k • 1) * y := by
      rw [sub_mul, Algebra.smul_mul_assoc, one_mul]; abel
    rw [hmul, map_add, map_smul]
    have hπ0 : π₂ ((x - k • 1) * y) = 0 := by
      ext i; fin_cases i <;> exact (mem_lenGeIdeal.mp h3) _ (by simp [p00, p01, p10, p11p])
    rw [hπ0, add_zero]
  have hπ₂_mul_right : ∀ (x y : PathAlgebra ℚ V'), x ∈ lenGeIdeal ℚ V' 2 →
      π₂ (x * y) = y ⟨v0, v0, Quiver.Path.nil⟩ • π₂ x := by
    intro x y hx
    set k := y ⟨v0, v0, Quiver.Path.nil⟩
    have hydiff : y - k • (1 : PathAlgebra ℚ V') ∈ lenGeIdeal ℚ V' 1 := by
      rw [mem_lenGeIdeal]
      intro p hp
      rcases p with ⟨u, w, path⟩
      rcases (hV'_sub u).symm with rfl
      rcases (hV'_sub w).symm with rfl
      cases path with
      | nil => simp [h1_single, k]
      | cons _ _ => simp at hp
    have h3 : x * (y - k • 1) ∈ lenGeIdeal ℚ V' 3 := mul_mem_lenGe hx hydiff
    have hmul : x * y = k • x + x * (y - k • 1) := by
      rw [mul_sub, Algebra.mul_smul_comm, mul_one]; abel
    rw [hmul, map_add, map_smul]
    have hπ0 : π₂ (x * (y - k • 1)) = 0 := by
      ext i; fin_cases i <;> exact (mem_lenGeIdeal.mp h3) _ (by simp [p00, p01, p10, p11p])
    rw [hπ0, add_zero]
  have hI'_π₂ : ∀ f ∈ I', π₂ f ∈ Submodule.span ℚ T := by
    let JW : TwoSidedIdeal (PathAlgebra ℚ V') :=
      TwoSidedIdeal.mk' { f : PathAlgebra ℚ V' | f ∈ lenGeIdeal ℚ V' 2 ∧ π₂ f ∈ Submodule.span ℚ T }
        ⟨TwoSidedIdeal.zero_mem _, by rw [map_zero]; exact Submodule.zero_mem _⟩
        (fun ⟨h1, h1'⟩ ⟨h2, h2'⟩ => ⟨TwoSidedIdeal.add_mem _ h1 h2, by rw [map_add]; exact Submodule.add_mem _ h1' h2'⟩)
        (fun ⟨h1, h1'⟩ => ⟨TwoSidedIdeal.neg_mem _ h1, by rw [map_neg]; exact Submodule.neg_mem _ h1'⟩)
        (fun {x y} ⟨hy, hy'⟩ => ⟨TwoSidedIdeal.mul_mem_left _ x y hy, by
          rw [hπ₂_mul_left x y hy]; exact Submodule.smul_mem _ _ hy'⟩)
        (fun {x y} ⟨hx, hx'⟩ => ⟨TwoSidedIdeal.mul_mem_right _ x y hx, by
          rw [hπ₂_mul_right x y hx]; exact Submodule.smul_mem _ _ hx'⟩)
    have hmemJW : ∀ f : PathAlgebra ℚ V', f ∈ JW ↔ f ∈ lenGeIdeal ℚ V' 2 ∧ π₂ f ∈ Submodule.span ℚ T := fun f => by
      change (f - 0 ∈ lenGeIdeal ℚ V' 2 ∧ π₂ (f - 0) ∈ Submodule.span ℚ T) ↔ _
      simp
    have hle : I' ≤ JW := by
      rw [← hS'_span, TwoSidedIdeal.span_le]
      intro r hr
      rw [SetLike.mem_coe, hmemJW]
      exact ⟨hI_le (by rw [← hS'_span]; exact TwoSidedIdeal.subset_span hr),
        Submodule.subset_span ⟨r, hr, rfl⟩⟩
    intro f hf
    exact ((hmemJW f).mp (hle hf)).2
  have hspan : ∀ x : Fin 4 → ℚ, dot4 x v = 0 → x ∈ Submodule.span ℚ T := by
    intro x hx
    let z : PathAlgebra ℚ V' :=
      x 0 • Finsupp.single p00 1 + x 1 • Finsupp.single p01 1 +
      x 2 • Finsupp.single p10 1 + x 3 • Finsupp.single p11p 1
    have hz_len2 : z ∈ lenGeIdeal ℚ V' 2 := by
      have hterm : ∀ (c : ℚ) (p : Σ u v : V', Quiver.Path u v), p.2.2.length = 2 →
          c • (Finsupp.single p (1 : ℚ) : PathAlgebra ℚ V') ∈ lenGeIdeal ℚ V' 2 := fun c p hp => by
        rw [Algebra.smul_def]
        exact TwoSidedIdeal.mul_mem_left _ _ _ (single_mem_lenGe_of_len (by omega))
      exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.add_mem _
        (TwoSidedIdeal.add_mem _ (hterm _ p00 rfl) (hterm _ p01 rfl))
        (hterm _ p10 rfl)) (hterm _ p11p rfl)
    have hπz : π₂ z = x := by
      have hp01 : p00 ≠ p01 := fun h => hαβ ((hp2_eq_iff α α α β).mp h).2
      have hp02 : p00 ≠ p10 := fun h => hαβ ((hp2_eq_iff α α β α).mp h).1
      have hp03 : p00 ≠ p11p := fun h => hαβ ((hp2_eq_iff α α β β).mp h).1
      have hp12 : p01 ≠ p10 := fun h => hαβ ((hp2_eq_iff α β β α).mp h).1
      have hp13 : p01 ≠ p11p := fun h => hαβ ((hp2_eq_iff α β β β).mp h).1
      have hp23 : p10 ≠ p11p := fun h => hαβ ((hp2_eq_iff β α β β).mp h).2
      ext i
      fin_cases i
      · change x 0 * (Finsupp.single p00 1) p00 + x 1 * (Finsupp.single p01 1) p00 +
          x 2 * (Finsupp.single p10 1) p00 + x 3 * (Finsupp.single p11p 1) p00 = x 0
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hp01.symm,
          Finsupp.single_eq_of_ne' hp02.symm, Finsupp.single_eq_of_ne' hp03.symm]; ring
      · change x 0 * (Finsupp.single p00 1) p01 + x 1 * (Finsupp.single p01 1) p01 +
          x 2 * (Finsupp.single p10 1) p01 + x 3 * (Finsupp.single p11p 1) p01 = x 1
        rw [Finsupp.single_eq_of_ne' hp01, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne' hp12.symm, Finsupp.single_eq_of_ne' hp13.symm]; ring
      · change x 0 * (Finsupp.single p00 1) p10 + x 1 * (Finsupp.single p01 1) p10 +
          x 2 * (Finsupp.single p10 1) p10 + x 3 * (Finsupp.single p11p 1) p10 = x 2
        rw [Finsupp.single_eq_of_ne' hp02, Finsupp.single_eq_of_ne' hp12,
          Finsupp.single_eq_same, Finsupp.single_eq_of_ne' hp23.symm]; ring
      · change x 0 * (Finsupp.single p00 1) p11p + x 1 * (Finsupp.single p01 1) p11p +
          x 2 * (Finsupp.single p10 1) p11p + x 3 * (Finsupp.single p11p 1) p11p = x 3
        rw [Finsupp.single_eq_of_ne' hp03, Finsupp.single_eq_of_ne' hp13,
          Finsupp.single_eq_of_ne' hp23, Finsupp.single_eq_same]; ring
    have hz_in_I' : z ∈ I' := by
      rw [← hmk'_eq_zero]
      apply φ.symm.injective
      rw [himg_of_lenGe2 z hz_len2, hπz, hx, zero_smul, map_zero]
    rw [← hπz]
    exact hI'_π₂ z hz_in_I'
  have hv_diff : v 1 - v 2 ≠ 0 := by
    have : v 1 - v 2 = Δ := by simp only [v, Matrix.cons_val_one, Matrix.cons_val, b', c', Δ]; ring
    rw [this]; exact hΔ_ne
  have hv_det : v 0 * v 3 - v 1 * v 2 = 128 * (v 1 - v 2) ^ 2 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, a', b', c', d']
    ring
  exact no_01n1_orth_span hT_coeff hT_orth hspan hv_diff hv_det

private theorem main_disproof :
    ¬ (∀ (K : Type) [Field K]
      (V : Type) [Fintype V] [DecidableEq V] [Quiver V]
      [∀ u v : V, Finite (u ⟶ v)]
      (I : TwoSidedIdeal (PathAlgebra K V)),
      IsAdmissible I →
      HasCoeffIn01Neg1 I →
      ∀ (e : QuotAlg I) (he : IsBasicIdempotent (QuotAlg I) e),
        ∃ (V' : Type) (_ : Fintype V') (_ : DecidableEq V') (_ : Quiver V')
          (_ : ∀ u v : V', Finite (u ⟶ v)) (I' : TwoSidedIdeal (PathAlgebra K V')),
          IsAdmissible I' ∧ HasCoeffIn01Neg1 I' ∧
            Nonempty (CornerAlg (QuotAlg I) e he.1 ≃ₐ[K] QuotAlg I')) := by
  intro hmain
  rcases hmain ℚ (Fin 2) I0 I0_isAdmissible I0_hasCoeff e0 e0_isBasic with
    ⟨V', hFV', hDecV', hQV', hFinH', I', hadm', hcoeff', ⟨φ⟩⟩
  let _ := hFV'; let _ := hDecV'; let _ := hQV'; let _ := hFinH'
  exact not_equiv_quotAlg_01n1 V' I' hadm' hcoeff' φ

end OMA.P_mo_369804

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369804.main) :=
  OMA.P_mo_369804.main_disproof
