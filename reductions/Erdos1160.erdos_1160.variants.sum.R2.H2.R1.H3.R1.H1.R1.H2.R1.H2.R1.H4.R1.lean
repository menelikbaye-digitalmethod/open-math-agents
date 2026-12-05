import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
Reduce the `s = 2, q = 3` non-nilpotent solvable group bound
`R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H4` (`Nat.card G = 2^a * 3`, `¬ Group.IsNilpotent G`) to:
* `H1`, `H2`, `H3`: the three Su-Xia strip automorphism moments (`9 * b^2` quadratic gain).
* `H4`: the sharp Higman lower bound (`12 * m^2`) paired with the `2^(3 * b)` bound on
  conjugacy classes of order-3 automorphisms of 2-groups of order `2^b`.
-/

open CategoryTheory Filter Erdos1160
open scoped commutatorElement Pointwise BigOperators

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1

def H1 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K=⊥}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H2 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    strip ∧ K≠⊥ ∧ 2^(192*((t+1)*1000)) * Nat.card K ≤ Nat.card F}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H3 : Prop := ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let U := (x : X) × (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))
  Nat.card {u : U //
    let G : FiniteGrp.{0} := u.1.property.choose
    let d := Nat.log 2 (frattini G).index
    let strip := 1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
    let F := Subgroup.closure (Set.range fun x : G => x*x)
    let K := Subgroup.closure (Set.range (fun x : F => x.val*x.val) ∪
      Set.range (fun z : F × G => ⁅z.1.val,z.2⁆))
    ¬strip ∨ Nat.card F < 2^(192*((t+1)*1000)) * Nat.card K}^27 * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1))

def H4 : Prop :=
  (∀ᶠ m : ℕ in atTop, 2 ^ (2 * m ^ 3) ≤ g (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) ∧
  (∀ (G : FiniteGrp.{0}) (b : ℕ), Nat.card G = 2 ^ b →
    Nat.card {c : ConjClasses (MulAut G) //
      ∃ α : MulAut G, ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ 3 = 1} ≤ 2 ^ (3 * b))

theorem nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) : Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

theorem card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  obtain ⟨i⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}
  let e : ∀ x : S, (Quotient.out x.1 : FiniteGrp.{0}) ≃ Fin n := fun x =>
    (Finite.equivFin _).trans (finCongr (card_out x.2))
  let tab : S → Fin n → Fin n → Fin n := fun x a b => e x ((e x).symm a * (e x).symm b)
  have hinj : Function.Injective tab := by
    intro x y hxy
    let f : (Quotient.out x.1 : FiniteGrp.{0}) ≃* (Quotient.out y.1 : FiniteGrp.{0}) :=
      { toEquiv := (e x).trans (e y).symm
        map_mul' := fun a b => by
          have h := congrFun (congrFun hxy (e x a)) (e x b)
          simp only [tab, Equiv.symm_apply_apply] at h
          show (e y).symm (e x (a * b)) = (e y).symm (e x a) * (e y).symm (e x b)
          rw [h, Equiv.symm_apply_apply] }
    apply Subtype.ext
    calc x.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1) :=
          (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out y.1) :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := (Quotient.out x.1).toGrp) (Y := (Quotient.out y.1).toGrp) f)⟩
      _ = y.1 := Quotient.out_eq _
  have : Finite S := Finite.of_injective tab hinj
  exact Set.toFinite S

theorem self_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]; omega

theorem card_le_three_subtypes {U : Type*} [Finite U] (A B D : U → Prop)
    (cover : ∀ u, A u ∨ B u ∨ D u) :
    Nat.card U ≤ Nat.card {u // A u} + Nat.card {u // B u} + Nat.card {u // D u} := by
  classical
  let label (u : U) : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} :=
    if ha : A u then .inl (.inl ⟨u, ha⟩) else if hb : B u then .inl (.inr ⟨u, hb⟩)
    else .inr ⟨u, (cover u).resolve_left ha |>.resolve_left hb⟩
  let forget : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} → U :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have hf : Function.LeftInverse forget label := by
    intro u; dsimp [label]; split_ifs <;> rfl
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective label hf.injective

theorem plain_moment_out (h1 : H1) (h2 : H2) (h3 : H3) : ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) ^ 27 * 2 ^ (9 * b ^ 2) ≤
      2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1)) := by
  classical
  intro t
  obtain ⟨C₁, h₁⟩ := h1 t
  obtain ⟨C₂, h₂⟩ := h2 t
  obtain ⟨C₃, h₃⟩ := h3 t
  let C := max (max C₁ C₂) C₃
  refine ⟨C + 54, fun b => ?_⟩
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}
  let Gx (x : X) : FiniteGrp.{0} := x.property.choose
  let U := (x : X) × (Fin t → MulAut (Gx x))
  let strip (u : U) := let d := Nat.log 2 (frattini (Gx u.1)).index
    1000 * (2 * b - 3 * d) ≤ 2 * d ∧ 1000 * (3 * d - 2 * b) ≤ 2 * d
  let F (x : X) := Subgroup.closure (Set.range fun v : Gx x => v * v)
  let K (x : X) := Subgroup.closure (Set.range (fun v : F x => v.val * v.val) ∪
    Set.range (fun z : F x × Gx x => ⁅z.1.val, z.2⁆))
  let w (u : U) := 2 ^ (192 * ((t + 1) * 1000)) * Nat.card (K u.1)
  let A (u : U) := strip u ∧ K u.1 = ⊥
  let B (u : U) := strip u ∧ K u.1 ≠ ⊥ ∧ w u ≤ Nat.card (F u.1)
  let D (u : U) := ¬strip u ∨ Nat.card (F u.1) < w u
  let W := 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1))
  let I₁ := Nat.card {u : U // A u}
  let I₂ := Nat.card {u : U // B u}
  let I₃ := Nat.card {u : U // D u}
  let M := max (max I₁ I₂) I₃
  letI : Finite X := classes_finite (2 ^ b) |>.to_subtype
  letI (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
    Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
  have cover : Nat.card U ≤ 4 * M := by
    have bound := card_le_three_subtypes A B D (by
      intro u; dsimp only [A, B, D]
      by_cases hs : strip u
      · by_cases hk : K u.1 = ⊥
        · exact .inl ⟨hs, hk⟩
        · by_cases hw : w u ≤ Nat.card (F u.1)
          · exact .inr (.inl ⟨hs, hk, hw⟩)
          · exact .inr (.inr (.inr (Nat.lt_of_not_ge hw)))
      · exact .inr (.inr (.inl hs)))
    change Nat.card U ≤ I₁ + I₂ + I₃ at bound
    dsimp only [M]; omega
  have raise (L : ℕ) (hl : L ≤ C) : 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + L * (b + 1)) ≤ W :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  have cap : M ^ 27 * 2 ^ (9 * b ^ 2) ≤ W := by
    have ha : I₁ ^ 27 * 2 ^ (9 * b ^ 2) ≤ W := (h₁ b).trans (raise _ ((le_max_left ..).trans (le_max_left ..)))
    have hb : I₂ ^ 27 * 2 ^ (9 * b ^ 2) ≤ W := (h₂ b).trans (raise _ ((le_max_right ..).trans (le_max_left ..)))
    have hd : I₃ ^ 27 * 2 ^ (9 * b ^ 2) ≤ W := (h₃ b).trans (raise _ (le_max_right ..))
    have hf : M = I₁ ∨ M = I₂ ∨ M = I₃ := by dsimp only [M]; omega
    rcases hf with e | e | e <;> rw [e] <;> assumption
  have heqU : Nat.card (Σ x : X, (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) = Nat.card U := by
    apply Nat.card_congr
    refine Equiv.sigmaCongrRight fun x => Equiv.arrowCongr (Equiv.refl _) ?_
    have hx : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1 : FiniteGrp.{0}) =
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (x.property.choose : FiniteGrp.{0}) :=
      (Quotient.out_eq _).trans x.property.choose_spec.2.symm
    exact (MulAut.congr (Classical.choice
      (nonempty_mulEquiv_of_iso (Classical.choice (Quotient.exact hx))))).toEquiv
  rw [heqU]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cover 27)).trans
  rw [mul_pow, show (4 : ℕ) ^ 27 = 2 ^ 54 by decide, Nat.mul_assoc]
  apply (Nat.mul_le_mul_left (2 ^ 54) cap).trans
  dsimp only [W]
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le b])

theorem conjAct_inl {N E G : Type*} [Group N] [Group E] [Group G]
    (S : GroupExtension N E G) (n : N) : S.conjAct (S.inl n) = MulAut.conj n := by
  refine MulEquiv.ext fun x => ?_
  apply S.inl_injective
  rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul S.inl, map_mul S.inl,
    map_inv S.inl]

theorem equiv_of_factor {N G E E' : Type*} [Group N] [Group G] [Group E] [Group E']
    (S : GroupExtension N E G) (S' : GroupExtension N E' G) (s : G → E) (s' : G → E')
    (hs : ∀ g, S.rightHom (s g) = g) (hs' : ∀ g, S'.rightHom (s' g) = g)
    (hc : ∀ g, S.conjAct (s g) = S'.conjAct (s' g)) (f : G → G → N)
    (hf : ∀ a b, S.inl (f a b) = s a * s b * (s (a * b))⁻¹)
    (hf' : ∀ a b, S'.inl (f a b) = s' a * s' b * (s' (a * b))⁻¹) :
    Nonempty (S.Equiv S') := by
  have hmem : ∀ x : E, ∃ n : N, S.inl n = x * (s (S.rightHom x))⁻¹ := by
    intro x
    have hx : x * (s (S.rightHom x))⁻¹ ∈ S.rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul S.rightHom, map_inv S.rightHom, hs, mul_inv_cancel]
    rw [← S.range_inl_eq_ker_rightHom] at hx
    exact MonoidHom.mem_range.mp hx
  choose ν hν using hmem
  have key : ∀ x y : E, ν (x * y) =
      ν x * S.conjAct (s (S.rightHom x)) (ν y) * f (S.rightHom x) (S.rightHom y) := by
    intro x y
    apply S.inl_injective
    rw [map_mul S.inl, map_mul S.inl, hν (x * y), hν x, hf, S.inl_conjAct_comm, hν y,
      map_mul S.rightHom]
    group
  have hψ : ∀ x y : E, S'.inl (ν (x * y)) * s' (S.rightHom (x * y)) =
      S'.inl (ν x) * s' (S.rightHom x) * (S'.inl (ν y) * s' (S.rightHom y)) := by
    intro x y
    rw [key x y, map_mul S.rightHom, map_mul S'.inl, map_mul S'.inl, hc, S'.inl_conjAct_comm, hf']
    group
  have e1 : S.inl (f 1 1) = s 1 := by rw [hf, mul_one (1 : G), mul_inv_cancel_right]
  have e1' : S'.inl (f 1 1) = s' 1 := by rw [hf', mul_one (1 : G), mul_inv_cancel_right]
  refine ⟨GroupExtension.Equiv.ofMonoidHom
    (MonoidHom.mk' (fun x => S'.inl (ν x) * s' (S.rightHom x)) hψ) ?_ ?_⟩
  · refine MonoidHom.ext fun n => ?_
    show S'.inl (ν (S.inl n)) * s' (S.rightHom (S.inl n)) = S'.inl n
    have e2 : ν (S.inl n) = n * (f 1 1)⁻¹ := by
      apply S.inl_injective
      rw [hν, S.rightHom_inl, map_mul S.inl, map_inv S.inl, e1]
    rw [e2, S.rightHom_inl, map_mul S'.inl, map_inv S'.inl, e1', inv_mul_cancel_right]
  · refine MonoidHom.ext fun x => ?_
    show S'.rightHom (S'.inl (ν x) * s' (S.rightHom x)) = S.rightHom x
    rw [map_mul S'.rightHom, S'.rightHom_inl, one_mul, hs']

theorem encode_ext : ∀ (N H : FiniteGrp.{0}) (I : Type 1) (D : I → FiniteGrp.{0})
    (S : ∀ i, GroupExtension N (D i) H) (action : H → MulAut N),
    (∀ i h, ∃ e : D i, ∃ n : N, (S i).rightHom e = h ∧
      MulAut.conj n * (S i).conjAct e = action h) →
    (∀ i j, Nonempty ((S i).Equiv (S j)) → i = j) →
    Nonempty (I ↪ (H × H → Subgroup.center N)) := by
  intro N H I D S action hact hinj
  classical
  obtain ⟨s, hs, hc⟩ : ∃ s : ∀ i, H → D i, (∀ i h, (S i).rightHom (s i h) = h) ∧
      (∀ i h, (S i).conjAct (s i h) = action h) := by
    choose e n he hn using hact
    refine ⟨fun i h => (S i).inl (n i h) * e i h, ?_, ?_⟩
    · intro i h
      show (S i).rightHom ((S i).inl (n i h) * e i h) = h
      rw [map_mul (S i).rightHom, GroupExtension.rightHom_inl, one_mul, he]
    · intro i h
      show (S i).conjAct ((S i).inl (n i h) * e i h) = action h
      rw [map_mul (S i).conjAct, conjAct_inl, hn]
  have hfac : ∀ i a b, ∃ m : N, (S i).inl m = s i a * s i b * (s i (a * b))⁻¹ := by
    intro i a b
    have hm : s i a * s i b * (s i (a * b))⁻¹ ∈ (S i).rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul (S i).rightHom, map_mul (S i).rightHom,
        map_inv (S i).rightHom, hs, hs, hs, mul_inv_cancel]
    rw [← (S i).range_inl_eq_ker_rightHom] at hm
    exact MonoidHom.mem_range.mp hm
  choose f hf using hfac
  have hconj : ∀ i a b, MulAut.conj (f i a b) =
      action a * action b * (action (a * b))⁻¹ := by
    intro i a b
    rw [← conjAct_inl (S i), hf, map_mul (S i).conjAct, map_mul (S i).conjAct,
      map_inv (S i).conjAct, hc, hc, hc]
  by_cases hI : IsEmpty I
  · exact ⟨Function.Embedding.ofIsEmpty⟩
  · obtain ⟨i₀⟩ := not_isEmpty_iff.mp hI
    have hcen : ∀ i a b, f i a b * (f i₀ a b)⁻¹ ∈ Subgroup.center N := by
      intro i a b
      rw [Subgroup.mem_center_iff]
      intro g
      have h1 : MulAut.conj (f i a b * (f i₀ a b)⁻¹) = 1 := by
        rw [map_mul MulAut.conj, map_inv MulAut.conj, hconj, hconj, mul_inv_cancel]
      have h2 := DFunLike.congr_fun h1 g
      rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at h2
      exact h2.symm
    refine ⟨⟨fun i p => ⟨f i p.1 p.2 * (f i₀ p.1 p.2)⁻¹, hcen i p.1 p.2⟩, ?_⟩⟩
    intro i j hij
    apply hinj
    have hfij : ∀ a b, f i a b = f j a b := by
      intro a b
      have h3 : (f i a b * (f i₀ a b)⁻¹ : N) = f j a b * (f i₀ a b)⁻¹ :=
        congrArg Subtype.val (congrFun hij (a, b))
      exact mul_right_cancel h3
    exact equiv_of_factor (S i) (S j) (s i) (s j) (hs i) (hs j)
      (fun g => (hc i g).trans (hc j g).symm) (f i) (hf i)
      (fun a b => by rw [hfij a b]; exact hf j a b)

theorem count_subset_by_templates {I : Type*} [Fintype I] (N H : I → FiniteGrp.{0})
    (action : ∀ i, H i → MulAut (N i)) (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (hcardP : ∀ G, P G → Nat.card G = n)
    (covered : ∀ G : FiniteGrp.{0}, P G → ∃ i, ∃ S : GroupExtension (N i) G (H i),
      ∀ h, ∃ e : G, ∃ m : N i, S.rightHom e = h ∧ MulAut.conj m * S.conjAct e = action i h) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | P G}).ncard ≤
      ∑ i, Nat.card (Subgroup.center (N i)) ^ (Nat.card (H i) ^ 2) := by
  classical
  let C := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | P G}
  have hfinC : C.Finite := (classes_finite n).subset
    (by rintro _ ⟨G, hPG, rfl⟩; exact ⟨G, hcardP G hPG, rfl⟩)
  let rep (x : C) : FiniteGrp.{0} := x.property.choose
  have spec (x : C) : P (rep x) ∧
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep x) = x.val := x.property.choose_spec
  have assign (x : C) := covered (rep x) (spec x).1
  let j (x : C) : I := (assign x).choose
  let F (i : I) := {x : C // j x = i}
  have encode (i : I) : Nonempty (F i ↪ (H i × H i → Subgroup.center (N i))) := by
    have data (x : F i) : ∃ S : GroupExtension (N i) (rep x.val) (H i),
        ∀ h, ∃ e : rep x.val, ∃ m : N i, S.rightHom e = h ∧
          MulAut.conj m * S.conjAct e = action i h := by
      obtain ⟨z, rfl⟩ := x
      exact (assign z).choose_spec
    choose seq hseq using data
    apply encode_ext (N i) (H i) (F i) (fun x => rep x.val) seq (action i) hseq
    intro x y hxy
    obtain ⟨e⟩ := hxy
    apply Subtype.ext
    apply Subtype.ext
    rw [← (spec x.val).2, ← (spec y.val).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
      (MulEquiv.toGrpIso (X := (rep x.val).toGrp) (Y := (rep y.val).toGrp) e.toMulEquiv)⟩
  letI : Finite C := hfinC.to_subtype
  calc
    C.ncard = Nat.card C := (Nat.card_coe_set_eq C).symm
    _ = Nat.card ((i : I) × F i) := (Nat.card_congr (Equiv.sigmaFiberEquiv j)).symm
    _ = ∑ i, Nat.card (F i) := Nat.card_sigma
    _ ≤ ∑ i, Nat.card (Subgroup.center (N i)) ^ (Nat.card (H i) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hb := Nat.card_le_card_of_injective _ (encode i).some.injective
      simpa only [Nat.card_fun, Nat.card_prod, pow_two] using hb

theorem action_cover' {N G H : Type*} [Group N] [Group G] [Group H] (S : GroupExtension N G H)
    {t : ℕ} (gen : Fin t → H) (lift : Fin t → G) (hl : ∀ i, S.rightHom (lift i) = gen i)
    (w : H → FreeGroup (Fin t)) (hw : ∀ h, FreeGroup.lift gen (w h) = h) :
    ∀ h, ∃ e : G, ∃ n : N, S.rightHom e = h ∧
      MulAut.conj n * S.conjAct e = FreeGroup.lift (fun i => S.conjAct (lift i)) (w h) := by
  intro h
  refine ⟨FreeGroup.lift lift (w h), 1, ?_, ?_⟩
  · have hc : S.rightHom.comp (FreeGroup.lift lift) = FreeGroup.lift gen :=
      FreeGroup.ext_hom _ _ fun i => by simp [hl]
    calc S.rightHom (FreeGroup.lift lift (w h))
        = (S.rightHom.comp (FreeGroup.lift lift)) (w h) := rfl
      _ = FreeGroup.lift gen (w h) := by rw [hc]
      _ = h := hw h
  · have hc : S.conjAct.comp (FreeGroup.lift lift) =
        FreeGroup.lift (fun i => S.conjAct (lift i)) :=
      FreeGroup.ext_hom _ _ fun i => by simp
    rw [map_one, one_mul]
    exact DFunLike.congr_fun hc (w h)

theorem exists_twist {N E G : Type*} [Group N] [Group E] [Group G] (S : GroupExtension N E G)
    (φ : MulAut N) : ∃ S' : GroupExtension N E G, S'.rightHom = S.rightHom ∧
      ∀ e, S'.conjAct e = φ * S.conjAct e * φ⁻¹ := by
  have hrange : (S.inl.comp (φ⁻¹ : MulAut N).toMonoidHom).range = S.inl.range := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨n, rfl⟩; refine ⟨φ n, ?_⟩; simp
  let S' : GroupExtension N E G :=
    { inl := S.inl.comp (φ⁻¹ : MulAut N).toMonoidHom
      rightHom := S.rightHom
      inl_injective := S.inl_injective.comp (φ⁻¹ : MulAut N).injective
      range_inl_eq_ker_rightHom := hrange.trans S.range_inl_eq_ker_rightHom
      rightHom_surjective := S.rightHom_surjective }
  refine ⟨S', rfl, fun e => ?_⟩
  refine MulEquiv.ext fun n => ?_
  apply S'.inl_injective
  rw [GroupExtension.inl_conjAct_comm]
  show e * S.inl ((φ⁻¹ : MulAut N) n) * e⁻¹ = S.inl ((φ⁻¹ : MulAut N) ((φ * S.conjAct e * φ⁻¹) n))
  rw [← GroupExtension.inl_conjAct_comm]
  congr 1
  simp only [MulAut.mul_apply, MulAut.inv_apply, MulEquiv.symm_apply_apply]

theorem exists_lift_pow_three {N E G : Type*} [Group N] [Group E] [Group G] [Finite N]
    (S : GroupExtension N E G) (B : ℕ) (hN : Nat.card N = 2 ^ B) (γ : G) (hγ : γ ^ 3 = 1) :
    ∃ e : E, e ^ 3 = 1 ∧ S.rightHom e = γ := by
  letI : Fintype N := Fintype.ofFinite N
  obtain ⟨e0, he0⟩ := S.rightHom_surjective γ
  have hk : e0 ^ 3 ∈ S.rightHom.ker := by rw [MonoidHom.mem_ker, map_pow, he0, hγ]
  rw [← S.range_inl_eq_ker_rightHom] at hk
  obtain ⟨m, hm⟩ := hk
  have hm1 : m ^ (2 ^ B) = 1 := by rw [← hN, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  have hmod : 4 ^ B = 3 * (4 ^ B / 3) + 1 := by
    have : 4 ^ B % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    omega
  have heq : 4 ^ B = 2 ^ B * 2 ^ B := by rw [← mul_pow]; norm_num
  refine ⟨e0 ^ (4 ^ B), ?_, ?_⟩
  · calc (e0 ^ (4 ^ B)) ^ 3 = (e0 ^ 3) ^ (4 ^ B) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = S.inl (m ^ (4 ^ B)) := by rw [← hm, map_pow]
      _ = 1 := by rw [heq, pow_mul, hm1, one_pow, map_one]
  · rw [map_pow, he0, hmod, pow_add, pow_mul, hγ, one_pow, one_mul, pow_one]

theorem card_sigma_prod_fst {α β : Type*} (F : α → Type*) :
    Nat.card (Σ x : α × β, F x.1) = Nat.card β * Nat.card (Σ a : α, F a) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p => (p.1.2, ⟨p.1.1, p.2⟩)
      invFun := fun p => ⟨(p.2.1, p.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem poly_ineq_sharp (b S P : ℕ) (hS : 1 ≤ S) (hb : P + 25 ≤ b) :
    P * b + 2 * b ^ 3 + 6 * (S - 1) * b ^ 2 + 12 * (b + S) ^ 2 ≤
      2 * (b + S) ^ 3 + 9 * b ^ 2 := by
  have hbb : (P + 25) * b ≤ b * b := Nat.mul_le_mul_right b hb
  have key : P * b + 24 * b + 20 ≤ b ^ 2 := by nlinarith
  obtain ⟨s', rfl⟩ : ∃ s', S = s' + 1 := ⟨S - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.lt_or_ge s' 6 with h6 | h6
  · interval_cases s' <;> nlinarith [key]
  · obtain ⟨u, rfl⟩ : ∃ u, s' = u + 6 := ⟨s' - 6, by omega⟩
    nlinarith [key, Nat.zero_le (b * (u + 7) * (u + 3)), Nat.zero_le ((u + 7) ^ 2 * (u + 1))]

/-- Template bound for groups of order `2^a * 3` admitting a normal subgroup `H` of order
`2^(a - r)` (`2 ≤ r`) whose quotient `G ⧸ H` of order `2^r * 3` is generated by one order-3
element and `r - 1` plain elements. -/
theorem bound_quot_two_pow_mul_three (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) (r : ℕ) (hr : 2 ≤ r) :
    ∀ᶠ a : ℕ in atTop,
      4 * (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
        {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧
          ∃ (H : Subgroup G) (_ : H.Normal), Nat.card H = 2 ^ (a - r) ∧
            Nat.card (G ⧸ H) = 2 ^ r * 3 ∧
            ∃ gen : Fin (r - 1 + 1) → G ⧸ H,
              Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1}).ncard ≤ g (2 ^ a) := by
  classical
  obtain ⟨hlow, haut3⟩ := h4
  obtain ⟨Cf, hCf⟩ := plain_moment_out h1 h2 h3 (r - 1)
  let QProp : FiniteGrp.{0} → Prop := fun Q => Nat.card Q = 2 ^ r * 3 ∧
    ∃ gen : Fin (r - 1 + 1) → Q, Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1
  let Y := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {Q : FiniteGrp.{0} | QProp Q})
  have hfinY : Finite Y := ((classes_finite (2 ^ r * 3)).subset
    (by rintro _ ⟨Q, hQ, rfl⟩; exact ⟨Q, hQ.1, rfl⟩)).to_subtype
  letI : Fintype Y := Fintype.ofFinite Y
  have hYgen : ∀ y : Y, Nat.card (Quotient.out y.1 : FiniteGrp.{0}) = 2 ^ r * 3 ∧
      ∃ gen : Fin (r - 1 + 1) → (Quotient.out y.1 : FiniteGrp.{0}),
        Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1 := by
    rintro ⟨_, Q, ⟨hQcard, genQ, hgenQ, h0Q⟩, rfl⟩
    obtain ⟨iso⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) Q
    obtain ⟨θ⟩ := nonempty_mulEquiv_of_iso iso
    refine ⟨(Nat.card_congr θ.toEquiv).trans hQcard, fun i => θ.symm (genQ i), ?_, ?_⟩
    · rw [eq_top_iff]
      intro z _
      have hz : θ z ∈ Subgroup.closure (Set.range genQ) := by rw [hgenQ]; trivial
      have hsub : Subgroup.closure (Set.range genQ) ≤
          (Subgroup.closure (Set.range fun i => θ.symm (genQ i))).comap θ.symm.toMonoidHom := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact Subgroup.subset_closure ⟨i, rfl⟩
      have hmem := hsub hz
      rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, θ.symm_apply_apply] at hmem
      exact hmem
    · calc (θ.symm (genQ 0)) ^ 3 = θ.symm (genQ 0 ^ 3) := (map_pow θ.symm (genQ 0) 3).symm
        _ = θ.symm 1 := congrArg θ.symm h0Q
        _ = 1 := map_one θ.symm
  let hYcard : ∀ y : Y, Nat.card (Quotient.out y.1 : FiniteGrp.{0}) = 2 ^ r * 3 := fun y => (hYgen y).1
  choose genY hgenY h0Y using fun y : Y => (hYgen y).2
  have hsurjY : ∀ y : Y, Function.Surjective (FreeGroup.lift (genY y)) := fun y =>
    FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr (hgenY y)
  let A := Nat.card Y
  let D := (2 ^ r * 3) ^ 2
  let Ctot := Cf + 81
  let P0 := 81 + 27 * A + 2 * Ctot + 27 * D + 27 * (r * D)
  filter_upwards [hlow, Filter.eventually_ge_atTop (2 * r + P0 + 25)] with a ha haK
  let b := a - r
  let X := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ b})
  have hfinX : Finite X := (classes_finite _).to_subtype
  letI : Fintype X := Fintype.ofFinite X
  letI (Z : FiniteGrp.{0}) : Finite (MulAut Z) :=
    Finite.of_injective (fun f : MulAut Z => (f : Z → Z)) DFunLike.coe_injective
  let E : X → Type := fun x =>
    Option {cl : ConjClasses (MulAut (Quotient.out x.1 : FiniteGrp.{0})) //
      ∃ α : MulAut (Quotient.out x.1 : FiniteGrp.{0}),
        ConjClasses.mk α = cl ∧ α ≠ 1 ∧ α ^ 3 = 1} ×
    (Fin (r - 1) → MulAut (Quotient.out x.1 : FiniteGrp.{0}))
  let Mm := Nat.card (Σ x : X, E x)
  let PSub : FiniteGrp.{0} → Prop := fun G => Nat.card G = 2 ^ a * 3 ∧
    ∃ (H : Subgroup G) (_ : H.Normal), Nat.card H = 2 ^ (a - r) ∧
      Nat.card (G ⧸ H) = 2 ^ r * 3 ∧
      ∃ gen : Fin (r - 1 + 1) → G ⧸ H, Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1
  have htemplate : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | PSub G}).ncard ≤ A * Mm * 2 ^ (a * D) := by
    let I := Σ p : X × Y, E p.1
    letI : Finite I := inferInstance
    letI : Fintype I := Fintype.ofFinite I
    let img : ∀ x : X, E x → Fin (r - 1 + 1) → MulAut (Quotient.out x.1 : FiniteGrp.{0}) :=
      fun _ e => Fin.cons (Option.elim e.1 1 (fun cl => Classical.choose cl.2)) e.2
    have key := count_subset_by_templates (I := I)
      (fun i => Quotient.out i.1.1.1) (fun i => Quotient.out i.1.2.1)
      (fun i h => FreeGroup.lift (img i.1.1 i.2) (Function.surjInv (hsurjY i.1.2) h))
      PSub (2 ^ a * 3) (fun _ hP => hP.1) (by
        intro G ⟨_, H, hHn, hHcard, hQcard, genQ, hgenQ, h0Q⟩
        haveI : H.Normal := hHn
        let xN : X := ⟨Quotient.mk _ (FiniteGrp.of H), ⟨FiniteGrp.of H, hHcard, rfl⟩⟩
        let yQ : Y := ⟨Quotient.mk _ (FiniteGrp.of (G ⧸ H)),
          ⟨FiniteGrp.of (G ⧸ H), ⟨hQcard, genQ, hgenQ, h0Q⟩, rfl⟩⟩
        obtain ⟨i1⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of H)
        obtain ⟨i2⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (G ⧸ H))
        obtain ⟨ι⟩ : Nonempty ((Quotient.out xN.1 : FiniteGrp.{0}) ≃* H) := nonempty_mulEquiv_of_iso i1
        obtain ⟨θ⟩ : Nonempty ((Quotient.out yQ.1 : FiniteGrp.{0}) ≃* (G ⧸ H)) := nonempty_mulEquiv_of_iso i2
        have hrange : (H.subtype.comp ι.toMonoidHom).range = H := by
          ext z
          exact ⟨by rintro ⟨n, rfl⟩; exact (ι n).2,
            fun hz => ⟨ι.symm ⟨z, hz⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨z, hz⟩)⟩⟩
        have hker : (θ.symm.toMonoidHom.comp (QuotientGroup.mk' H)).ker = H := by
          ext z
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
            MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        let S : GroupExtension (Quotient.out xN.1 : FiniteGrp.{0}) G (Quotient.out yQ.1 : FiniteGrp.{0}) :=
          { inl := H.subtype.comp ι.toMonoidHom
            rightHom := θ.symm.toMonoidHom.comp (QuotientGroup.mk' H)
            inl_injective := Subtype.val_injective.comp ι.injective
            range_inl_eq_ker_rightHom := hrange.trans hker.symm
            rightHom_surjective := θ.symm.surjective.comp (QuotientGroup.mk'_surjective H) }
        obtain ⟨e0, he0p, he0⟩ := exists_lift_pow_three S b (card_out xN.2) (genY yQ 0) (h0Y yQ)
        have hαp : S.conjAct e0 ^ 3 = 1 := by rw [← map_pow, he0p, map_one]
        by_cases hα : S.conjAct e0 = 1
        · let e : E xN := (none, fun j => S.conjAct (Function.surjInv S.rightHom_surjective (genY yQ j.succ)))
          let lift : Fin (r - 1 + 1) → G :=
            Fin.cons e0 (fun j => Function.surjInv S.rightHom_surjective (genY yQ j.succ))
          have hl : ∀ j, S.rightHom (lift j) = genY yQ j := fun j =>
            Fin.cases (by simpa [lift] using he0)
              (fun k => by simp only [lift, Fin.cons_succ]; exact Function.surjInv_eq _ _) j
          have hconj : ∀ j, S.conjAct (lift j) = img xN e j := fun j =>
            Fin.cases (by simpa [lift, img, e] using hα) (fun _ => by simp only [lift, img, e, Fin.cons_succ]) j
          refine ⟨⟨(xN, yQ), e⟩, S, ?_⟩
          have hcov := action_cover' S (genY yQ) lift hl (Function.surjInv (hsurjY yQ))
            (Function.surjInv_eq (hsurjY yQ))
          rwa [funext hconj] at hcov
        · have hex : ∃ α : MulAut (Quotient.out xN.1 : FiniteGrp.{0}),
              ConjClasses.mk α = ConjClasses.mk (S.conjAct e0) ∧ α ≠ 1 ∧ α ^ 3 = 1 :=
            ⟨S.conjAct e0, rfl, hα, hαp⟩
          obtain ⟨φ, hφ⟩ := isConj_iff.mp
            ((ConjClasses.mk_eq_mk_iff_isConj).mp (Classical.choose_spec hex).1).symm
          obtain ⟨S', hS'r, hS'c⟩ := exists_twist S φ
          have hsurj' : Function.Surjective S'.rightHom := S'.rightHom_surjective
          let e : E xN := (some ⟨ConjClasses.mk (S.conjAct e0), hex⟩,
            fun j => S'.conjAct (Function.surjInv hsurj' (genY yQ j.succ)))
          let lift : Fin (r - 1 + 1) → G :=
            Fin.cons e0 (fun j => Function.surjInv hsurj' (genY yQ j.succ))
          have hl : ∀ j, S'.rightHom (lift j) = genY yQ j := fun j =>
            Fin.cases (by simp only [lift, Fin.cons_zero]; rw [hS'r]; exact he0)
              (fun _ => by simp only [lift, Fin.cons_succ]; exact Function.surjInv_eq _ _) j
          have hconj : ∀ j, S'.conjAct (lift j) = img xN e j := fun j =>
            Fin.cases (by simp only [lift, img, e, Fin.cons_zero]; show S'.conjAct e0 = Classical.choose hex; rw [hS'c, hφ])
              (fun _ => by simp only [lift, img, e, Fin.cons_succ]) j
          refine ⟨⟨(xN, yQ), e⟩, S', ?_⟩
          have hcov := action_cover' S' (genY yQ) lift hl (Function.surjInv (hsurjY yQ))
            (Function.surjInv_eq (hsurjY yQ))
          rwa [funext hconj] at hcov)
    have hterm : ∀ i : I, Nat.card (Subgroup.center (Quotient.out i.1.1.1 : FiniteGrp.{0})) ^
        (Nat.card (Quotient.out i.1.2.1 : FiniteGrp.{0}) ^ 2) ≤ 2 ^ (a * D) := by
      intro i
      have hN := card_out i.1.1.2
      have hH := hYcard i.1.2
      calc _ ≤ (2 ^ a) ^ (Nat.card (Quotient.out i.1.2.1 : FiniteGrp.{0}) ^ 2) := by
            apply Nat.pow_le_pow_left
            calc Nat.card (Subgroup.center (Quotient.out i.1.1.1 : FiniteGrp.{0}))
                ≤ Nat.card (Quotient.out i.1.1.1 : FiniteGrp.{0}) := Subgroup.card_le_card_group _
              _ = 2 ^ b := hN
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
        _ = (2 ^ a) ^ D := by rw [hH]
        _ = 2 ^ (a * D) := by rw [← pow_mul]
    have hcardI : Nat.card I = A * Mm := card_sigma_prod_fst E
    calc _ ≤ _ := key
      _ ≤ ∑ _i : I, 2 ^ (a * D) := Finset.sum_le_sum fun i _ => hterm i
      _ = Nat.card I * 2 ^ (a * D) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
      _ = A * Mm * 2 ^ (a * D) := by rw [hcardI]
  let Pplain := Nat.card (Σ x : X, (Fin (r - 1) → MulAut (Quotient.out x.1 : FiniteGrp.{0})))
  have hle_mul : Mm ≤ 2 ^ (3 * b + 1) * Pplain := by
    dsimp only [Mm, Pplain, E]
    rw [Nat.card_sigma, Nat.card_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Nat.card_prod, Finite.card_option]
    apply Nat.mul_le_mul_right
    have hcl := haut3 (Quotient.out x.1) b (card_out x.2)
    have hpos : 1 ≤ 2 ^ (3 * b) := Nat.one_le_two_pow
    rw [pow_succ']; omega
  have hmom : Mm ^ 27 * 2 ^ (9 * b ^ 2) ≤
      2 ^ (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) := by
    calc Mm ^ 27 * 2 ^ (9 * b ^ 2)
        ≤ (2 ^ (3 * b + 1) * Pplain) ^ 27 * 2 ^ (9 * b ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hle_mul 27)
      _ = 2 ^ (27 * (3 * b + 1)) * (Pplain ^ 27 * 2 ^ (9 * b ^ 2)) := by
          rw [mul_pow, ← pow_mul', mul_assoc]
      _ ≤ 2 ^ (27 * (3 * b + 1)) * 2 ^ (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Cf * (b + 1)) :=
          Nat.mul_le_mul_left _ (hCf b)
      _ = 2 ^ (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + (Cf * (b + 1) + 27 * (3 * b + 1))) := by
          rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) := by
          apply Nat.pow_le_pow_right (by decide)
          dsimp only [Ctot]; nlinarith only [Nat.zero_le b]
  have ha_eq : a = b + r := by dsimp only [b]; omega
  have hbig : P0 + 25 ≤ b := by dsimp only [b]; omega
  have hb1 : 1 ≤ b := by omega
  have hlin : 54 + 27 * A + Ctot * (b + 1) + 27 * (a * D) ≤ P0 * b := by
    dsimp only [P0]
    rw [ha_eq]
    have e2 : A ≤ A * b := Nat.le_mul_of_pos_right _ hb1
    have e3 : Ctot ≤ Ctot * b := Nat.le_mul_of_pos_right _ hb1
    have e4 : r * D ≤ r * D * b := Nat.le_mul_of_pos_right _ hb1
    nlinarith only [hb1, e2, e3, e4]
  have hpoly := poly_ineq_sharp b r P0 (by omega) hbig
  have hY_ineq : 54 + 27 * A + (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) +
      27 * (a * D) + 12 * (b + r) ^ 2 ≤ 2 * (b + r) ^ 3 + 9 * b ^ 2 := by
    linarith only [hlin, hpoly]
  have hfac1 : A ^ 27 ≤ 2 ^ (27 * A) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left (self_le_two_pow _) 27
  have hX_ineq : (4 * (A * Mm * 2 ^ (a * D))) ^ 27 * 2 ^ (9 * b ^ 2) ≤
      2 ^ (54 + 27 * A + (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) + 27 * (a * D)) := by
    calc (4 * (A * Mm * 2 ^ (a * D))) ^ 27 * 2 ^ (9 * b ^ 2)
        = 2 ^ 54 * A ^ 27 * (Mm ^ 27 * 2 ^ (9 * b ^ 2)) * 2 ^ (27 * (a * D)) := by
          rw [mul_pow, mul_pow, mul_pow, show (4 : ℕ) ^ 27 = 2 ^ 54 by decide, ← pow_mul']; ring
      _ ≤ 2 ^ 54 * 2 ^ (27 * A) * 2 ^ (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) *
            2 ^ (27 * (a * D)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac1) hmom)
      _ = _ := by rw [← pow_add, ← pow_add, ← pow_add]
  rw [ha_eq] at ha
  have h27 : (4 * (A * Mm * 2 ^ (a * D))) ^ 27 ≤ g (2 ^ (b + r)) ^ 27 := by
    have hpos : 0 < 2 ^ (9 * b ^ 2) * 2 ^ (12 * (b + r) ^ 2) := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc (4 * (A * Mm * 2 ^ (a * D))) ^ 27 * (2 ^ (9 * b ^ 2) * 2 ^ (12 * (b + r) ^ 2))
        = (4 * (A * Mm * 2 ^ (a * D))) ^ 27 * 2 ^ (9 * b ^ 2) * 2 ^ (12 * (b + r) ^ 2) := by ring
      _ ≤ 2 ^ (54 + 27 * A + (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) + 27 * (a * D)) *
            2 ^ (12 * (b + r) ^ 2) := Nat.mul_le_mul_right _ hX_ineq
      _ = 2 ^ (54 + 27 * A + (2 * b ^ 3 + 6 * (r - 1) * b ^ 2 + Ctot * (b + 1)) + 27 * (a * D) +
            12 * (b + r) ^ 2) := by rw [← pow_add]
      _ ≤ 2 ^ (2 * (b + r) ^ 3 + 9 * b ^ 2) := Nat.pow_le_pow_right (by decide) hY_ineq
      _ = 2 ^ (2 * (b + r) ^ 3) * 2 ^ (9 * b ^ 2) := by rw [pow_add]
      _ ≤ g (2 ^ (b + r)) ^ 27 * 2 ^ (12 * (b + r) ^ 2) * 2 ^ (9 * b ^ 2) :=
          Nat.mul_le_mul_right _ ha
      _ = g (2 ^ (b + r)) ^ 27 * (2 ^ (9 * b ^ 2) * 2 ^ (12 * (b + r) ^ 2)) := by ring
  have hfinal : 4 * (A * Mm * 2 ^ (a * D)) ≤ g (2 ^ (b + r)) :=
    (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp h27
  rw [← ha_eq] at hfinal
  exact (Nat.mul_le_mul_left 4 htemplate).trans hfinal

/-- From Higman's lower bound, `4 * 2^a ≤ g (2^a)` eventually. -/
theorem higman_four_mul_two_pow_le (h4 : H4) :
    ∀ᶠ a : ℕ in atTop, 4 * 2 ^ a ≤ g (2 ^ a) := by
  filter_upwards [h4.1, Filter.eventually_ge_atTop 10] with a ha ha10
  have hexp : 27 * (a + 2) + 12 * a ^ 2 ≤ 2 * a ^ 3 := by
    obtain ⟨u, rfl⟩ : ∃ u, a = u + 10 := ⟨a - 10, by omega⟩
    nlinarith [Nat.zero_le (u ^ 3)]
  have h27 : (4 * 2 ^ a) ^ 27 ≤ g (2 ^ a) ^ 27 := by
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ (12 * a ^ 2) by positivity)
    calc (4 * 2 ^ a) ^ 27 * 2 ^ (12 * a ^ 2)
        = 2 ^ (27 * (a + 2) + 12 * a ^ 2) := by
          rw [show 4 * 2 ^ a = 2 ^ (a + 2) by ring, ← pow_mul', ← pow_add]
      _ ≤ 2 ^ (2 * a ^ 3) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ g (2 ^ a) ^ 27 * 2 ^ (12 * a ^ 2) := ha
  exact (Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp h27

theorem exists_gen_aux {H : Type*} [Group H] [Finite H] :
    ∀ (n : ℕ) (K : Subgroup H), K.index ≤ n → ∀ m : ℕ, Nat.log 2 K.index ≤ m →
      ∃ gen : Fin m → H, K ⊔ Subgroup.closure (Set.range gen) = ⊤ := by
  intro n
  induction n with
  | zero =>
    intro K hK
    exact absurd (Nat.le_zero.mp hK) Subgroup.index_ne_zero_of_finite
  | succ n ih =>
    intro K hK m hm
    by_cases hKt : K = ⊤
    · exact ⟨fun _ => 1, by rw [hKt]; exact top_sup_eq _⟩
    · obtain ⟨x, hx⟩ : ∃ x, x ∉ K := by
        by_contra h
        exact hKt (eq_top_iff.mpr fun y _ => by_contra fun hy => h ⟨y, hy⟩)
      have hle : K ≤ K ⊔ Subgroup.zpowers x := le_sup_left
      have hmul := Subgroup.relIndex_mul_index hle
      have hrel1 : K.relIndex (K ⊔ Subgroup.zpowers x) ≠ 1 := by
        rw [Ne, Subgroup.relIndex_eq_one]
        intro h; exact hx (h (le_sup_right (a := K) (Subgroup.mem_zpowers x)))
      have hK0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hrel0 : K.relIndex (K ⊔ Subgroup.zpowers x) ≠ 0 := by
        intro h; rw [h, zero_mul] at hmul; exact hK0 hmul.symm
      have hK'0 : (K ⊔ Subgroup.zpowers x).index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h2 : (K ⊔ Subgroup.zpowers x).index * 2 ≤ K.index := by
        rw [← hmul, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
      have hlog : Nat.log 2 (K ⊔ Subgroup.zpowers x).index + 1 ≤ Nat.log 2 K.index := by
        rw [← Nat.log_mul_base (by norm_num) hK'0]; exact Nat.log_mono_right h2
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨gen', hgen'⟩ := ih (K ⊔ Subgroup.zpowers x) (by omega) m' (by omega)
      refine ⟨Fin.cons x gen', ?_⟩
      rw [eq_top_iff, ← hgen']
      refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [Subgroup.zpowers_le]
        exact le_sup_right (a := K) (Subgroup.subset_closure ⟨0, rfl⟩)
      · refine le_sup_of_le_right (Subgroup.closure_mono ?_)
        rintro _ ⟨i, rfl⟩; exact ⟨i.succ, rfl⟩

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := by decide

lemma zmod3_pow_add {G : Type*} [Group G] {x : G} (hx3 : x ^ 3 = 1) (j₁ j₂ : ZMod 3) :
    x ^ (j₁ + j₂).val = x ^ j₁.val * x ^ j₂.val := by
  have hj1 : j₁.val < 3 := ZMod.val_lt j₁
  have hj2 : j₂.val < 3 := ZMod.val_lt j₂
  rw [ZMod.val_add, ← pow_add]
  by_cases hlt : j₁.val + j₂.val < 3
  · rw [Nat.mod_eq_of_lt hlt]
  · have hsub : j₁.val + j₂.val = 3 + (j₁.val + j₂.val - 3) := by omega
    have hrem : (j₁.val + j₂.val) % 3 = j₁.val + j₂.val - 3 := by omega
    conv_rhs => rw [hsub]
    rw [hrem, pow_add, hx3, one_mul]

lemma zmod3_pow_neg {G : Type*} [Group G] {x : G} (hx3 : x ^ 3 = 1) (j : ZMod 3) :
    (x ^ j.val)⁻¹ = x ^ (-j).val := by
  apply inv_eq_of_mul_eq_one_right
  rw [← zmod3_pow_add hx3, add_neg_cancel, ZMod.val_zero, pow_zero]

lemma zmod3_pow_conj_unit {G : Type*} [Group G] {x g : G} (hx3 : x ^ 3 = 1) (u : ℤˣ)
    (hconj : g * x * g⁻¹ = if u = 1 then x else x ^ 2) (k : ZMod 3) :
    g * x ^ k.val * g⁻¹ = x ^ (if u = 1 then k else -k).val := by
  have hsq : g * x ^ 2 * g⁻¹ = (g * x * g⁻¹) ^ 2 := by simp only [sq, mul_assoc, inv_mul_cancel_left]
  have hx4 : (x ^ 2) ^ 2 = x := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hx3, one_mul, pow_one]
  have hk_lt : k.val < 3 := ZMod.val_lt k
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [if_true] at hconj ⊢
    interval_cases hk : k.val
    · simp
    · simpa only [pow_one] using hconj
    · rw [hsq, hconj]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [if_neg hne] at hconj ⊢
    interval_cases hk : k.val
    · have hk0 : k = 0 := ZMod.val_injective _ (hk.trans ZMod.val_zero.symm)
      rw [hk0, neg_zero, ZMod.val_zero]; simp
    · have hk1 : k = 1 := ZMod.val_injective _ (hk.trans (by decide : (1 : ZMod 3).val = 1).symm)
      rw [hk1, show (-1 : ZMod 3).val = 2 by decide, pow_one]; exact hconj
    · have hk2 : k = 2 := ZMod.val_injective _ (hk.trans (by decide : (2 : ZMod 3).val = 2).symm)
      rw [hk2, show (-(2 : ZMod 3)).val = 1 by decide, pow_one, hsq, hconj, hx4]

lemma mem_prime_three_subgroup {G : Type*} [Group G] {N : Subgroup G} (hN : Nat.card N = 3)
    {n₀ : G} (hn₀ : n₀ ∈ N) (hord : orderOf n₀ = 3) (y : G) (hy : y ∈ N) :
    y = 1 ∨ y = n₀ ∨ y = n₀ ^ 2 := by
  classical
  haveI : Finite N := Nat.finite_of_card_ne_zero (by omega)
  letI : Fintype N := Fintype.ofFinite N
  have hcardN : Fintype.card N = 3 := by rw [← Nat.card_eq_fintype_card]; exact hN
  have hn₀_ne1 : n₀ ≠ 1 := by intro h; rw [h, orderOf_one] at hord; omega
  have hn₀2_ne1 : n₀ ^ 2 ≠ 1 := by
    intro h; have hd := orderOf_dvd_of_pow_eq_one h; rw [hord] at hd; omega
  have hn₀_ne_sq : n₀ ≠ n₀ ^ 2 := fun h =>
    hn₀_ne1 (mul_left_cancel (by simpa [sq] using h : n₀ * 1 = n₀ * n₀)).symm
  let u₀ : N := 1
  let u₁ : N := ⟨n₀, hn₀⟩
  let u₂ : N := ⟨n₀ ^ 2, N.pow_mem hn₀ 2⟩
  have h01 : u₀ ≠ u₁ := fun h => hn₀_ne1 (congrArg Subtype.val h).symm
  have h02 : u₀ ≠ u₂ := fun h => hn₀2_ne1 (congrArg Subtype.val h).symm
  have h12 : u₁ ≠ u₂ := fun h => hn₀_ne_sq (congrArg Subtype.val h)
  have hscard : ({u₀, u₁, u₂} : Finset N).card = Fintype.card N := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton, hcardN]
  have huniv : ({u₀, u₁, u₂} : Finset N) = Finset.univ := Finset.eq_univ_of_card _ hscard
  have hmem : (⟨y, hy⟩ : N) ∈ ({u₀, u₁, u₂} : Finset N) := by rw [huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
  exact hmem

lemma card_int_units : Nat.card ℤˣ = 2 := by
  have e : ℤˣ ≃ Bool :=
    { toFun := fun u => decide (u = 1)
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by cases b <;> decide }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide

/-- Count of Population 1: non-nilpotent groups of order `2^a * 3` admitting a normal subgroup
of order `3`. -/
theorem bound_normal_three (a : ℕ) (ha : 2 ≤ a) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧ ¬Group.IsNilpotent G ∧
        ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3}).ncard ≤
      (2 ^ (a - 1) - 1) * g (2 ^ a) + 2 ^ a := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let X := ↥(Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {P : FiniteGrp.{0} | Nat.card P = 2 ^ a})
  have hfinX : Finite X := (classes_finite (2 ^ a)).to_subtype
  letI : Fintype X := Fintype.ofFinite X
  let P1 : FiniteGrp.{0} → Prop := fun G => Nat.card G = 2 ^ a * 3 ∧ ¬Group.IsNilpotent G ∧
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3
  let C₁ := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | P1 G}
  have hfinC₁ : C₁.Finite := (classes_finite (2 ^ a * 3)).subset
    (by rintro _ ⟨G, hG, rfl⟩; exact ⟨G, hG.1, rfl⟩)
  letI : Finite C₁ := hfinC₁.to_subtype
  let HomNe1 (x : X) := {φ : (Quotient.out x.1 : FiniteGrp.{0}) →* ℤˣ // φ ≠ 1}
  have hmodel : ∀ y : C₁, ∃ (x : X) (φ : HomNe1 x),
      ∃ (Ψ : ZMod 3 × (Quotient.out x.1 : FiniteGrp.{0}) ≃ (y.2.choose : FiniteGrp.{0})),
        ∀ a₁ a₂ : ZMod 3 × (Quotient.out x.1 : FiniteGrp.{0}),
          Ψ (a₁.1 + (if φ.1 a₁.2 = 1 then a₂.1 else -a₂.1), a₁.2 * a₂.2) = Ψ a₁ * Ψ a₂ := by
    intro y
    let G : FiniteGrp.{0} := y.2.choose
    obtain ⟨⟨hG, hnnil, N, hNnorm, hN3⟩, _⟩ := y.2.choose_spec
    haveI : N.Normal := hNnorm
    let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
    have hfac2 : Nat.factorization (2 ^ a * 3) 2 = a := by
      rw [Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hPcard : Nat.card P.toSubgroup = 2 ^ a := by
      have := Sylow.card_eq_multiplicity P
      rwa [hG, hfac2] at this
    let xP : X := ⟨Quotient.mk _ (FiniteGrp.of P.toSubgroup),
      ⟨FiniteGrp.of P.toSubgroup, hPcard, rfl⟩⟩
    obtain ⟨isoP⟩ := Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of P.toSubgroup)
    obtain ⟨ι⟩ : Nonempty ((Quotient.out xP.1 : FiniteGrp.{0}) ≃* P.toSubgroup) :=
      nonempty_mulEquiv_of_iso isoP
    haveI : Finite N := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨g₀, hg₀_ord⟩ := exists_prime_orderOf_dvd_card' (G := N) 3 (by rw [hN3])
    let n₀ : G := g₀.1
    have hn₀N : n₀ ∈ N := g₀.2
    have hord : orderOf n₀ = 3 := (Subgroup.orderOf_coe g₀).trans hg₀_ord
    have hn₀3 : n₀ ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one n₀
    have hn₀_ne1 : n₀ ≠ 1 := by intro h; rw [h, orderOf_one] at hord; omega
    have hn₀_ne_sq : n₀ ≠ n₀ ^ 2 := by
      intro h
      have h1 : n₀ * 1 = n₀ * n₀ := by simpa [sq] using h
      exact hn₀_ne1 (mul_left_cancel h1).symm
    have hconj_cases : ∀ p : (Quotient.out xP.1 : FiniteGrp.{0}),
        (ι p : G) * n₀ * (ι p : G)⁻¹ = n₀ ∨ (ι p : G) * n₀ * (ι p : G)⁻¹ = n₀ ^ 2 := by
      intro p
      have hmem := hNnorm.conj_mem n₀ hn₀N (ι p : G)
      rcases mem_prime_three_subgroup hN3 hn₀N hord _ hmem with h1 | h2 | h3
      · exfalso
        have h1' := mul_inv_eq_iff_eq_mul.mp h1
        rw [one_mul] at h1'
        have : (ι p : G) * n₀ = (ι p : G) * 1 := by rw [mul_one]; exact h1'
        exact hn₀_ne1 (mul_left_cancel this)
      · exact Or.inl h2
      · exact Or.inr h3
    let φ_fun : (Quotient.out xP.1 : FiniteGrp.{0}) → ℤˣ :=
      fun p => if (ι p : G) * n₀ * (ι p : G)⁻¹ = n₀ then 1 else -1
    have hφ_spec : ∀ p, (ι p : G) * n₀ * (ι p : G)⁻¹ = if φ_fun p = 1 then n₀ else n₀ ^ 2 := by
      intro p
      dsimp only [φ_fun]
      rcases hconj_cases p with hp1 | hp2
      · simp [hp1]
      · have hne : (ι p : G) * n₀ * (ι p : G)⁻¹ ≠ n₀ := by rw [hp2]; exact hn₀_ne_sq.symm
        simp [hne, hp2, show (-1 : ℤˣ) ≠ 1 by decide]
    have hφ_mul : ∀ p₁ p₂, φ_fun (p₁ * p₂) = φ_fun p₁ * φ_fun p₂ := by
      intro p₁ p₂
      have h12 : (ι (p₁ * p₂) : G) * n₀ * (ι (p₁ * p₂) : G)⁻¹ =
          (ι p₁ : G) * ((ι p₂ : G) * n₀ * (ι p₂ : G)⁻¹) * (ι p₁ : G)⁻¹ := by
        rw [map_mul, Subgroup.coe_mul]; group
      have hlhs := hφ_spec (p₁ * p₂)
      rw [h12, hφ_spec p₂] at hlhs
      have hx4 : (n₀ ^ 2) ^ 2 = n₀ := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hn₀3, one_mul, pow_one]
      have hsq1 : (ι p₁ : G) * n₀ ^ 2 * (ι p₁ : G)⁻¹ = ((ι p₁ : G) * n₀ * (ι p₁ : G)⁻¹) ^ 2 := by
        simp only [sq, mul_assoc, inv_mul_cancel_left]
      rcases Int.units_eq_one_or (φ_fun p₁) with hu1 | hu1 <;>
        rcases Int.units_eq_one_or (φ_fun p₂) with hu2 | hu2
      · rw [hu2, if_pos rfl, hφ_spec p₁, hu1, if_pos rfl] at hlhs
        rcases Int.units_eq_one_or (φ_fun (p₁ * p₂)) with h | h
        · rw [h, hu1, hu2]; decide
        · rw [h, if_neg (by decide)] at hlhs; exact absurd hlhs hn₀_ne_sq
      · rw [hu2, if_neg (by decide), hsq1, hφ_spec p₁, hu1, if_pos rfl] at hlhs
        rcases Int.units_eq_one_or (φ_fun (p₁ * p₂)) with h | h
        · rw [h, if_pos rfl] at hlhs; exact absurd hlhs.symm hn₀_ne_sq
        · rw [h, hu1, hu2]; decide
      · rw [hu2, if_pos rfl, hφ_spec p₁, hu1, if_neg (by decide)] at hlhs
        rcases Int.units_eq_one_or (φ_fun (p₁ * p₂)) with h | h
        · rw [h, if_pos rfl] at hlhs; exact absurd hlhs.symm hn₀_ne_sq
        · rw [h, hu1, hu2]; decide
      · rw [hu2, if_neg (by decide), hsq1, hφ_spec p₁, hu1, if_neg (by decide), hx4] at hlhs
        rcases Int.units_eq_one_or (φ_fun (p₁ * p₂)) with h | h
        · rw [h, hu1, hu2]; decide
        · rw [h, if_neg (by decide)] at hlhs; exact absurd hlhs hn₀_ne_sq
    let φ : (Quotient.out xP.1 : FiniteGrp.{0}) →* ℤˣ := MonoidHom.mk' φ_fun hφ_mul
    let Ψ_fun : ZMod 3 × (Quotient.out xP.1 : FiniteGrp.{0}) → G :=
      fun kp => n₀ ^ kp.1.val * (ι kp.2 : G)
    have hΨ_mul : ∀ a₁ a₂ : ZMod 3 × (Quotient.out xP.1 : FiniteGrp.{0}),
        Ψ_fun (a₁.1 + (if φ a₁.2 = 1 then a₂.1 else -a₂.1), a₁.2 * a₂.2) = Ψ_fun a₁ * Ψ_fun a₂ := by
      intro a₁ a₂
      dsimp only [Ψ_fun]
      rw [zmod3_pow_add hn₀3, map_mul, Subgroup.coe_mul, ← zmod3_pow_conj_unit hn₀3 (φ a₁.2) (hφ_spec a₁.2) a₂.1]
      group
    have hΨ_inj : Function.Injective Ψ_fun := by
      intro ⟨k₁, p₁⟩ ⟨k₂, p₂⟩ heq
      dsimp only [Ψ_fun] at heq
      have hcomm_eq : (n₀ ^ k₂.val)⁻¹ * n₀ ^ k₁.val = (ι p₂ : G) * (ι p₁ : G)⁻¹ := by
        calc (n₀ ^ k₂.val)⁻¹ * n₀ ^ k₁.val
            = (n₀ ^ k₂.val)⁻¹ * (n₀ ^ k₁.val * (ι p₁ : G)) * (ι p₁ : G)⁻¹ := by group
          _ = (n₀ ^ k₂.val)⁻¹ * (n₀ ^ k₂.val * (ι p₂ : G)) * (ι p₁ : G)⁻¹ := by rw [heq]
          _ = (ι p₂ : G) * (ι p₁ : G)⁻¹ := by group
      let w : G := (ι p₂ : G) * (ι p₁ : G)⁻¹
      have hwN : w ∈ N := by
        dsimp only [w]; rw [← hcomm_eq]
        exact N.mul_mem (N.inv_mem (N.pow_mem hn₀N _)) (N.pow_mem hn₀N _)
      have hwP : w ∈ P.toSubgroup := P.toSubgroup.mul_mem (ι p₂).2 (P.toSubgroup.inv_mem (ι p₁).2)
      have hdvd3 : orderOf w ∣ 3 := by
        change orderOf ((⟨w, hwN⟩ : N) : G) ∣ 3
        rw [Subgroup.orderOf_coe, ← hN3]; exact orderOf_dvd_natCard _
      have hdvd2 : orderOf w ∣ 2 ^ a := by
        change orderOf ((⟨w, hwP⟩ : P.toSubgroup) : G) ∣ 2 ^ a
        rw [Subgroup.orderOf_coe, ← hPcard]; exact orderOf_dvd_natCard _
      have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
      have hw1 : w = 1 := by
        have hd1 : orderOf w ∣ Nat.gcd 3 (2 ^ a) := Nat.dvd_gcd hdvd3 hdvd2
        rw [hcop.gcd_eq_one] at hd1
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd1)
      have hp_eq : p₁ = p₂ := by
        apply ι.injective; apply Subtype.ext
        exact (mul_inv_eq_one.mp hw1).symm
      subst hp_eq
      have hnk : n₀ ^ k₁.val = n₀ ^ k₂.val := mul_right_cancel heq
      have hk_eq : k₁ = k₂ := by
        apply ZMod.val_injective
        have hk1_lt : k₁.val < 3 := ZMod.val_lt k₁
        have hk2_lt : k₂.val < 3 := ZMod.val_lt k₂
        have hn₀2_ne1 : n₀ ^ 2 ≠ 1 := by
          intro h; have hd := orderOf_dvd_of_pow_eq_one h; rw [hord] at hd; omega
        interval_cases h1 : k₁.val <;> interval_cases h2 : k₂.val <;>
          simp only [pow_zero, pow_one] at hnk
        all_goals first | rfl | exact absurd hnk hn₀_ne1 | exact absurd hnk hn₀_ne1.symm |
          exact absurd hnk hn₀2_ne1 | exact absurd hnk hn₀2_ne1.symm |
          exact absurd hnk hn₀_ne_sq | exact absurd hnk hn₀_ne_sq.symm
      rw [hk_eq]
    letI : Fintype (Quotient.out xP.1 : FiniteGrp.{0}) := Fintype.ofFinite _
    letI : Fintype G := Fintype.ofFinite _
    have hcard_dom : Fintype.card (ZMod 3 × (Quotient.out xP.1 : FiniteGrp.{0})) = Fintype.card G := by
      rw [Fintype.card_prod, ZMod.card, ← Nat.card_eq_fintype_card, card_out xP.2,
        ← Nat.card_eq_fintype_card, hG, mul_comm]
    have hΨ_bij : Function.Bijective Ψ_fun :=
      (Fintype.bijective_iff_injective_and_card Ψ_fun).mpr ⟨hΨ_inj, hcard_dom⟩
    have hφ_ne1 : φ ≠ 1 := by
      intro hφ1
      let eProd : Multiplicative (ZMod 3) × (Quotient.out xP.1 : FiniteGrp.{0}) ≃* G :=
        { toEquiv := (Equiv.prodCongr Multiplicative.toAdd (Equiv.refl _)).trans
            (Equiv.ofBijective Ψ_fun hΨ_bij)
          map_mul' := fun x₁ x₂ => by
            show Ψ_fun (Multiplicative.toAdd (x₁.1 * x₂.1), x₁.2 * x₂.2) =
              Ψ_fun (Multiplicative.toAdd x₁.1, x₁.2) * Ψ_fun (Multiplicative.toAdd x₂.1, x₂.2)
            have h1 : φ x₁.2 = 1 := by rw [hφ1]; rfl
            have hmul := hΨ_mul (Multiplicative.toAdd x₁.1, x₁.2) (Multiplicative.toAdd x₂.1, x₂.2)
            rw [h1, if_pos rfl] at hmul
            exact hmul }
      have hnil3 : Group.IsNilpotent (Multiplicative (ZMod 3)) :=
        (IsPGroup.of_card (p := 3) (n := 1) (by simp [Nat.card_zmod])).isNilpotent
      have hnil2 : Group.IsNilpotent (Quotient.out xP.1 : FiniteGrp.{0}) :=
        (IsPGroup.of_card (p := 2) (n := a) (card_out xP.2)).isNilpotent
      letI := hnil3
      letI := hnil2
      exact hnnil ((Group.isNilpotent_congr eProd).mp inferInstance)
    exact ⟨xP, ⟨φ, hφ_ne1⟩, Equiv.ofBijective Ψ_fun hΨ_bij, hΨ_mul⟩
  choose xOf φOf ΨOf hΨOf using hmodel
  have hsame_iso : ∀ {x₁ x₂ : X} {φ₁ : HomNe1 x₁} {φ₂ : HomNe1 x₂}
      {G₁ G₂ : FiniteGrp.{0}}
      (Ψ₁ : ZMod 3 × (Quotient.out x₁.1 : FiniteGrp.{0}) ≃ G₁)
      (h₁ : ∀ a₁ a₂, Ψ₁ (a₁.1 + (if φ₁.1 a₁.2 = 1 then a₂.1 else -a₂.1), a₁.2 * a₂.2) = Ψ₁ a₁ * Ψ₁ a₂)
      (Ψ₂ : ZMod 3 × (Quotient.out x₂.1 : FiniteGrp.{0}) ≃ G₂)
      (h₂ : ∀ a₁ a₂, Ψ₂ (a₁.1 + (if φ₂.1 a₁.2 = 1 then a₂.1 else -a₂.1), a₁.2 * a₂.2) = Ψ₂ a₁ * Ψ₂ a₂),
      (⟨x₁, φ₁⟩ : Σ x : X, HomNe1 x) = ⟨x₂, φ₂⟩ → Nonempty (G₁ ≃* G₂) := by
    rintro x₁ x₂ φ₁ φ₂ G₁ G₂ Ψ₁ h₁ Ψ₂ h₂ heq
    cases heq
    refine ⟨{ toEquiv := Ψ₁.symm.trans Ψ₂
              map_mul' := fun g₁ g₂ => ?_ }⟩
    let a₁ := Ψ₁.symm g₁
    let a₂ := Ψ₁.symm g₂
    have hg₁ : g₁ = Ψ₁ a₁ := (Ψ₁.apply_symm_apply g₁).symm
    have hg₂ : g₂ = Ψ₁ a₂ := (Ψ₁.apply_symm_apply g₂).symm
    show Ψ₂ (Ψ₁.symm (g₁ * g₂)) = Ψ₂ a₁ * Ψ₂ a₂
    rw [hg₁, hg₂, ← h₁ a₁ a₂, Ψ₁.symm_apply_apply, h₂ a₁ a₂]
  have hinj_code : Function.Injective (fun y : C₁ => (⟨xOf y, φOf y⟩ : Σ x : X, HomNe1 x)) := by
    intro y₁ y₂ heq
    obtain ⟨f⟩ := hsame_iso (ΨOf y₁) (hΨOf y₁) (ΨOf y₂) (hΨOf y₂) heq
    apply Subtype.ext
    rw [← y₁.2.choose_spec.2, ← y₂.2.choose_spec.2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
      (MulEquiv.toGrpIso (X := (y₁.2.choose).toGrp) (Y := (y₂.2.choose).toGrp) f)⟩
  let SqOf (P₀ : FiniteGrp.{0}) : Subgroup P₀ := Subgroup.closure (Set.range fun x : P₀ => x * x)
  have hfib_bound : ∀ x : X,
      (SqOf (Quotient.out x.1) = ⊥ → Nat.card (HomNe1 x) ≤ 2 ^ a) ∧
      (SqOf (Quotient.out x.1) ≠ ⊥ → Nat.card (HomNe1 x) ≤ 2 ^ (a - 1) - 1) := by
    intro x
    let P₀ : FiniteGrp.{0} := Quotient.out x.1
    have hP₀ : Nat.card P₀ = 2 ^ a := card_out x.2
    let Sq : Subgroup P₀ := SqOf P₀
    have hSq_norm : Sq.Normal := ⟨fun y hy g => by
      have hle : Sq ≤ Sq.comap (MulAut.conj g).toMonoidHom := by
        rw [Subgroup.closure_le]
        rintro _ ⟨z, rfl⟩
        show g * (z * z) * g⁻¹ ∈ Sq
        have heq : g * (z * z) * g⁻¹ = (g * z * g⁻¹) * (g * z * g⁻¹) := by group
        rw [heq]; exact Subgroup.subset_closure ⟨g * z * g⁻¹, rfl⟩
      exact hle hy⟩
    letI : Sq.Normal := hSq_norm
    let Q := P₀ ⧸ Sq
    have hQmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Sq
    have hQdvd : Nat.card Q ∣ 2 ^ a := ⟨Nat.card Sq, by rw [← hP₀, hQmul]⟩
    obtain ⟨d, hd_le, hQcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hQdvd
    have hlogQ : Nat.log 2 (⊥ : Subgroup Q).index ≤ d := by
      rw [Subgroup.index_bot, hQcard, Nat.log_pow (by decide : 1 < 2)]
    obtain ⟨genQ, hgenQ_sup⟩ := exists_gen_aux (2 ^ d) (⊥ : Subgroup Q)
      (by rw [Subgroup.index_bot, hQcard]) d hlogQ
    have hgenQ : Subgroup.closure (Set.range genQ) = ⊤ := by rwa [bot_sup_eq] at hgenQ_sup
    have hsq_ker : ∀ φ : P₀ →* ℤˣ, Sq ≤ φ.ker := by
      intro φ; rw [Subgroup.closure_le]
      rintro _ ⟨z, rfl⟩
      show φ (z * z) = 1
      rw [map_mul]
      rcases Int.units_eq_one_or (φ z) with h | h <;> rw [h] <;> decide
    let toGen : (P₀ →* ℤˣ) → (Fin d → ℤˣ) :=
      fun φ i => QuotientGroup.lift Sq φ (hsq_ker φ) (genQ i)
    have htoGen_inj : Function.Injective toGen := by
      intro φ₁ φ₂ h
      have hlift_eq : QuotientGroup.lift Sq φ₁ (hsq_ker φ₁) =
          QuotientGroup.lift Sq φ₂ (hsq_ker φ₂) :=
        MonoidHom.eq_of_eqOn_dense hgenQ (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
      apply DFunLike.ext
      intro z
      exact DFunLike.congr_fun hlift_eq (QuotientGroup.mk' Sq z)
    have hcard_hom : Nat.card (P₀ →* ℤˣ) ≤ 2 ^ d := by
      have h1 := Nat.card_le_card_of_injective toGen htoGen_inj
      simpa [Nat.card_fun, Nat.card_fin, card_int_units] using h1
    have hcard_plus1 : 1 + Nat.card (HomNe1 x) ≤ 2 ^ d := by
      let addOne : Unit ⊕ HomNe1 x → (P₀ →* ℤˣ) := Sum.elim (fun _ => 1) Subtype.val
      have hinj1 : Function.Injective addOne := by
        intro u v huv
        rcases u with _ | ⟨φ₁, h₁⟩ <;> rcases v with _ | ⟨φ₂, h₂⟩
        · rfl
        · exact absurd huv.symm h₂
        · exact absurd huv h₁
        · exact congrArg Sum.inr (Subtype.ext huv)
      have hle := Nat.card_le_card_of_injective addOne hinj1
      rw [Nat.card_sum, Nat.card_unique] at hle
      exact hle.trans hcard_hom
    refine ⟨fun _ => (Nat.le_add_left _ 1).trans (hcard_plus1.trans (Nat.pow_le_pow_right (by decide) hd_le)), ?_⟩
    intro hne_bot
    have hSq_gt1 : 1 < Nat.card Sq := (Subgroup.one_lt_card_iff_ne_bot Sq).mpr hne_bot
    have hd_lt : d < a := by
      by_contra hge
      have hda : d = a := by omega
      rw [hP₀, hQcard, hda] at hQmul
      have h1 : 2 ^ a * 1 = 2 ^ a * Nat.card Sq := by linarith
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a) h1
      omega
    have hd_le1 : 2 ^ d ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have huniq_elem : (Finset.univ.filter (fun x : X => SqOf (Quotient.out x.1) = ⊥)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    let P₁ : FiniteGrp.{0} := Quotient.out x₁.1
    let P₂ : FiniteGrp.{0} := Quotient.out x₂.1
    have hsq1 : ∀ p : P₁, p * p = 1 := fun p =>
      (Subgroup.mem_bot.mp (h1 ▸ Subgroup.subset_closure ⟨p, rfl⟩))
    have hsq2 : ∀ p : P₂, p * p = 1 := fun p =>
      (Subgroup.mem_bot.mp (h2 ▸ Subgroup.subset_closure ⟨p, rfl⟩))
    have hcomm1 : ∀ u v : P₁, u * v = v * u := fun u v => by
      have hi : ∀ z : P₁, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hsq1 z)
      rw [← hi (u * v), mul_inv_rev, hi, hi]
    have hcomm2 : ∀ u v : P₂, u * v = v * u := fun u v => by
      have hi : ∀ z : P₂, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hsq2 z)
      rw [← hi (u * v), mul_inv_rev, hi, hi]
    letI : CommGroup P₁ := { P₁.instGroupCarrierToGrp with mul_comm := hcomm1 }
    letI : CommGroup P₂ := { P₂.instGroupCarrierToGrp with mul_comm := hcomm2 }
    letI : Module (ZMod 2) (Additive P₁) :=
      { smul := fun c v => if c = 0 then 0 else v
        one_smul := fun v => by show (if (1 : ZMod 2) = 0 then 0 else v) = v; simp
        mul_smul := fun c₁ c₂ v => by
          show (if c₁ * c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else (if c₂ = 0 then 0 else v))
          by_cases hc₁ : c₁ = 0 <;> by_cases hc₂ : c₂ = 0 <;> simp [hc₁, hc₂]
        smul_zero := fun c => by
          show (if c = 0 then (0 : Additive P₁) else 0) = 0; by_cases hc : c = 0 <;> simp [hc]
        smul_add := fun c u v => by
          show (if c = 0 then 0 else u + v) = (if c = 0 then 0 else u) + (if c = 0 then 0 else v)
          by_cases hc : c = 0 <;> simp [hc]
        add_smul := fun c₁ c₂ v => by
          show (if c₁ + c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else v) + (if c₂ = 0 then 0 else v)
          rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
          · simp
          · simp
          · simp
          · rw [if_pos zmod2_one_add_one, if_neg zmod2_one_ne_zero]
            exact (hsq1 (Additive.toMul v)).symm
        zero_smul := fun v => by show (if (0 : ZMod 2) = 0 then 0 else v) = 0; simp }
    letI : Module (ZMod 2) (Additive P₂) :=
      { smul := fun c v => if c = 0 then 0 else v
        one_smul := fun v => by show (if (1 : ZMod 2) = 0 then 0 else v) = v; simp
        mul_smul := fun c₁ c₂ v => by
          show (if c₁ * c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else (if c₂ = 0 then 0 else v))
          by_cases hc₁ : c₁ = 0 <;> by_cases hc₂ : c₂ = 0 <;> simp [hc₁, hc₂]
        smul_zero := fun c => by
          show (if c = 0 then (0 : Additive P₂) else 0) = 0; by_cases hc : c = 0 <;> simp [hc]
        smul_add := fun c u v => by
          show (if c = 0 then 0 else u + v) = (if c = 0 then 0 else u) + (if c = 0 then 0 else v)
          by_cases hc : c = 0 <;> simp [hc]
        add_smul := fun c₁ c₂ v => by
          show (if c₁ + c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else v) + (if c₂ = 0 then 0 else v)
          rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
            rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
          · simp
          · simp
          · simp
          · rw [if_pos zmod2_one_add_one, if_neg zmod2_one_ne_zero]
            exact (hsq2 (Additive.toMul v)).symm
        zero_smul := fun v => by show (if (0 : ZMod 2) = 0 then 0 else v) = 0; simp }
    letI : Fintype (Additive P₁) := Fintype.ofFinite _
    letI : Fintype (Additive P₂) := Fintype.ofFinite _
    have hfr1 : Module.finrank (ZMod 2) (Additive P₁) = a := by
      apply Nat.pow_right_injective (by decide : 1 < 2); dsimp only
      have hc1 : Fintype.card (Additive P₁) = 2 ^ Module.finrank (ZMod 2) (Additive P₁) := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive P₁)
      rw [← hc1, ← Nat.card_eq_fintype_card, Nat.card_congr Additive.toMul, card_out x₁.2]
    have hfr2 : Module.finrank (ZMod 2) (Additive P₂) = a := by
      apply Nat.pow_right_injective (by decide : 1 < 2); dsimp only
      have hc2 : Fintype.card (Additive P₂) = 2 ^ Module.finrank (ZMod 2) (Additive P₂) := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive P₂)
      rw [← hc2, ← Nat.card_eq_fintype_card, Nat.card_congr Additive.toMul, card_out x₂.2]
    let b₁ := (Module.finBasis (ZMod 2) (Additive P₁)).reindex (finCongr hfr1)
    let b₂ := (Module.finBasis (ZMod 2) (Additive P₂)).reindex (finCongr hfr2)
    let L : Additive P₁ ≃ₗ[ZMod 2] Additive P₂ := b₁.equiv b₂ (Equiv.refl (Fin a))
    let f : P₁ ≃* P₂ :=
      { toFun := fun p => Additive.toMul (L (Additive.ofMul p))
        invFun := fun p => Additive.toMul (L.symm (Additive.ofMul p))
        left_inv := fun _ => by simp
        right_inv := fun _ => by simp
        map_mul' := fun u v => L.map_add (Additive.ofMul u) (Additive.ofMul v) }
    apply Subtype.ext
    calc x₁.1 = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) P₁ := (Quotient.out_eq _).symm
      _ = Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) P₂ :=
          Quotient.sound ⟨InducedCategory.isoMk (MulEquiv.toGrpIso
            (X := P₁.toGrp) (Y := P₂.toGrp) f)⟩
      _ = x₂.1 := Quotient.out_eq _
  have hle_sigma : C₁.ncard ≤ ∑ x : X, Nat.card (HomNe1 x) := by
    rw [← Nat.card_coe_set_eq C₁, ← Nat.card_sigma]
    exact Nat.card_le_card_of_injective _ hinj_code
  have hsum_split : ∑ x : X, Nat.card (HomNe1 x) ≤ (2 ^ (a - 1) - 1) * g (2 ^ a) + 2 ^ a := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : X => SqOf (Quotient.out x.1) = ⊥)]
    have hs1 : ∑ x ∈ Finset.univ.filter (fun x : X => SqOf (Quotient.out x.1) = ⊥),
        Nat.card (HomNe1 x) ≤ 2 ^ a := by
      calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : X => SqOf (Quotient.out x.1) = ⊥), 2 ^ a :=
            Finset.sum_le_sum fun x hx => (hfib_bound x).1 (Finset.mem_filter.mp hx).2
        _ = (Finset.univ.filter (fun x : X => SqOf (Quotient.out x.1) = ⊥)).card * 2 ^ a := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * 2 ^ a := Nat.mul_le_mul_right _ huniq_elem
        _ = 2 ^ a := one_mul _
    have hs2 : ∑ x ∈ Finset.univ.filter (fun x : X => ¬SqOf (Quotient.out x.1) = ⊥),
        Nat.card (HomNe1 x) ≤ (2 ^ (a - 1) - 1) * g (2 ^ a) := by
      calc _ ≤ ∑ _x ∈ Finset.univ.filter (fun x : X => ¬SqOf (Quotient.out x.1) = ⊥), (2 ^ (a - 1) - 1) :=
            Finset.sum_le_sum fun x hx => (hfib_bound x).2 (Finset.mem_filter.mp hx).2
        _ = (Finset.univ.filter (fun x : X => ¬SqOf (Quotient.out x.1) = ⊥)).card * (2 ^ (a - 1) - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Finset.univ.card * (2 ^ (a - 1) - 1) :=
            Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = (2 ^ (a - 1) - 1) * g (2 ^ a) := by
            rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, mul_comm]; rfl
    linarith
  exact hle_sigma.trans hsum_split

/-- Fixed-point lemma for an order-3 map on a set whose cardinality is not divisible by `3`. -/
lemma exists_fixed_of_iterate_three {X : Type*} [Finite X]
    (f : X → X) (hf : f^[3] = id) (hcard : ¬ 3 ∣ Nat.card X) :
    ∃ x : X, f x = x := by
  classical
  letI : Fintype X := Fintype.ofFinite X
  let invf : X → X := f^[2]
  have hleft : Function.LeftInverse invf f := fun x => by
    change f^[2] (f x) = x
    rw [← Function.iterate_succ_apply f 2 x, hf]; rfl
  have hright : Function.RightInverse invf f := fun x => by
    change f (f^[2] x) = x
    rw [← Function.iterate_succ_apply' f 2 x, hf]; rfl
  let σ : Equiv.Perm X := ⟨f, invf, hleft, hright⟩
  have hσ3 : σ ^ 3 = 1 := by
    ext x
    change (σ * (σ * σ)) x = x
    change f (f (f x)) = x
    exact congrFun hf x
  let H : Subgroup (Equiv.Perm X) := Subgroup.zpowers σ
  have hH_dvd : Nat.card H ∣ 3 := by rw [Nat.card_zpowers]; exact orderOf_dvd_of_pow_eq_one hσ3
  by_contra hno
  push_neg at hno
  have horb : ∀ q : MulAction.orbitRel.Quotient H X,
      Nat.card {x : X // Quotient.mk (MulAction.orbitRel H X) x = q} = 3 := by
    intro q
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    have hcard_eq : Nat.card {x : X // Quotient.mk (MulAction.orbitRel H X) x =
        Quotient.mk (MulAction.orbitRel H X) x₀} = Nat.card (MulAction.orbit H x₀) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => Quotient.eq)
    rw [hcard_eq]
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x₀
    have hdvd3 : Fintype.card (MulAction.orbit H x₀) ∣ 3 := by
      have hd1 : Fintype.card (MulAction.orbit H x₀) ∣ Fintype.card H := ⟨_, hmul.symm⟩
      rw [← Nat.card_eq_fintype_card (α := H)] at hd1
      exact hd1.trans hH_dvd
    rw [Nat.card_eq_fintype_card]
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd3 with h1 | h3_eq
    · exfalso
      have hsub : Subsingleton (MulAction.orbit H x₀) := Fintype.card_le_one_iff_subsingleton.mp h1.le
      have hm : (⟨x₀, MulAction.mem_orbit_self x₀⟩ : MulAction.orbit H x₀) =
          ⟨f x₀, ⟨⟨σ, Subgroup.mem_zpowers σ⟩, rfl⟩⟩ := Subsingleton.elim _ _
      exact hno x₀ (congrArg Subtype.val hm).symm
    · exact h3_eq
  letI : Fintype (MulAction.orbitRel.Quotient H X) := Fintype.ofFinite _
  have htot : Nat.card X = 3 * Nat.card (MulAction.orbitRel.Quotient H X) := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel H X))).symm, Nat.card_sigma]
    simp only [horb, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card, mul_comm]
  exact hcard ⟨_, htot⟩

/-- Hall's Frattini-faithfulness for an order-3 automorphism of a finite 2-group. -/
lemma frattini_aut_trivial_of_three {K : Type*} [Group K] [Finite K] {b : ℕ}
    (hK : Nat.card K = 2 ^ b) (α : MulAut K) (hα3 : α ^ 3 = 1)
    (hquot : ∀ k : K, (QuotientGroup.mk (α k) : K ⧸ frattini K) = QuotientGroup.mk k) :
    α = 1 := by
  have hchar : ∀ y ∈ frattini K, α y ∈ frattini K := by
    intro y hy
    have hmap : (frattini K).map α.toMonoidHom = frattini K :=
      (Subgroup.map_equiv_eq_comap_symm α (frattini K)).trans ((frattini_characteristic (G := K)).fixed α.symm)
    rw [← hmap]; exact ⟨y, hy, rfl⟩
  let H : Subgroup K :=
    { carrier := {x : K | α x = x}
      mul_mem' := fun hx hy => by simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [map_mul, hx, hy]
      one_mem' := by simp only [Set.mem_setOf_eq, map_one]
      inv_mem' := fun hx => by simp only [Set.mem_setOf_eq] at hx ⊢; rw [map_inv, hx] }
  have hsup : H ⊔ frattini K = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hcos : g⁻¹ * α g ∈ frattini K := by simpa using QuotientGroup.eq.mp (hquot g).symm
    let f : frattini K → frattini K := fun y =>
      ⟨g⁻¹ * α (g * y.1), by rw [map_mul, ← mul_assoc]; exact (frattini K).mul_mem hcos (hchar y.1 y.2)⟩
    have hiter : ∀ m (y : frattini K), g * (f^[m] y).1 = (α ^ m) (g * y.1) := by
      intro m; induction m with
      | zero => intro y; simp
      | succ m ih =>
        intro y; rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply]
        have hf1 : g * (f (f^[m] y)).1 = α (g * (f^[m] y).1) := by simp [f]
        rw [hf1, ih y]
    have hfp : f^[3] = id := by
      ext y; have h := hiter 3 y; rw [hα3, MulAut.one_apply] at h; exact mul_left_cancel h
    have hndvd : ¬ 3 ∣ Nat.card (frattini K) := by
      intro hdvd
      have hsub : Nat.card (frattini K) ∣ 2 ^ b := by rw [← hK]; exact Subgroup.card_subgroup_dvd_card _
      have hp3 : Nat.Prime 3 := by decide
      exact absurd ((Nat.dvd_prime Nat.prime_two).mp (hp3.dvd_of_dvd_pow (hdvd.trans hsub))
        |>.resolve_left (by decide)) (by decide)
    obtain ⟨y, hy⟩ := exists_fixed_of_iterate_three f hfp hndvd
    have hfix : α (g * y.1) = g * y.1 := inv_mul_eq_iff_eq_mul.mp (congrArg Subtype.val hy)
    have hg : g = (g * y.1) * y.1⁻¹ := by group
    rw [hg]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hfix) (Subgroup.mem_sup_right ((frattini K).inv_mem y.2))
  have hHtop : H = ⊤ := frattini_nongenerating hsup
  ext g
  have hgH : g ∈ H := by rw [hHtop]; trivial
  exact hgH

lemma coatom_normal_and_card_two {K : Type*} [Group K] [Finite K] {b : ℕ}
    (hK : Nat.card K = 2 ^ b) {M : Subgroup K} (hM : IsCoatom M) :
    M.Normal ∧ Nat.card (K ⧸ M) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : IsPGroup 2 K := IsPGroup.of_card hK
  have hnil : Group.IsNilpotent K := hP.isNilpotent
  have hnorm : M.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    exact hM.2 (Subgroup.normalizer (M : Set K))
      (Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1))
  refine ⟨hnorm, ?_⟩
  have hQp : IsPGroup 2 (K ⧸ M) := hP.to_quotient M
  have hQne1 : Nat.card (K ⧸ M) ≠ 1 := fun h1 =>
    hM.1 (by rw [← Subgroup.index_eq_one, Subgroup.index_eq_card]; exact h1)
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hQne1 (by simp [h0] at hk; exact hk)
  have hdvd2 : 2 ∣ Nat.card (K ⧸ M) := by rw [hk]; exact dvd_pow_self 2 (by omega)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd2
  have hz1 : z ≠ 1 := by intro h; rw [h, orderOf_one] at hz; omega
  let L : Subgroup K := (Subgroup.zpowers z).comap (QuotientGroup.mk' M)
  have hML : M < L := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx; change QuotientGroup.mk x ∈ Subgroup.zpowers z
      rw [(QuotientGroup.eq_one_iff x).mpr hx]; exact Subgroup.one_mem _
    · intro heq
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z
      have hgL : g ∈ L := by
        show QuotientGroup.mk' M g ∈ Subgroup.zpowers z
        rw [show QuotientGroup.mk' M g = QuotientGroup.mk g from rfl, hg]
        exact Subgroup.mem_zpowers z
      rw [← heq] at hgL
      exact hz1 (hg ▸ (QuotientGroup.eq_one_iff g).mpr hgL)
  have hLtop : L = ⊤ := hM.2 L hML
  have hztop : Subgroup.zpowers z = ⊤ := by
    rw [eq_top_iff]; intro q _; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgL : g ∈ L := by rw [hLtop]; trivial
    exact hgL
  calc Nat.card (K ⧸ M) = Nat.card (⊤ : Subgroup (K ⧸ M)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    _ = Nat.card (Subgroup.zpowers z) := by rw [hztop]
    _ = orderOf z := Nat.card_zpowers z
    _ = 2 := hz

lemma frattini_quot_sq_comm {K : Type*} [Group K] [Finite K] {b : ℕ} (hK : Nat.card K = 2 ^ b) :
    (∀ q : K ⧸ frattini K, q * q = 1) ∧
    (∀ q₁ q₂ : K ⧸ frattini K, q₁ * q₂ = q₂ * q₁) ∧
    (∀ x y : K, x * y * x⁻¹ * y⁻¹ ∈ frattini K) := by
  have hsq : ∀ x : K, x * x ∈ frattini K := by
    intro x; rw [frattini, Order.radical, Subgroup.mem_iInf]; intro M; rw [Subgroup.mem_iInf]; intro hM
    obtain ⟨hnorm, hcardM⟩ := coatom_normal_and_card_two hK hM
    letI : M.Normal := hnorm
    letI : Fintype (K ⧸ M) := Fintype.ofFinite _
    have hpow : (QuotientGroup.mk x : K ⧸ M) ^ 2 = 1 := by
      rw [← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    exact (QuotientGroup.eq_one_iff _).mp (by simpa [sq] using hpow)
  have hcomm : ∀ x y : K, x * y * x⁻¹ * y⁻¹ ∈ frattini K := by
    intro x y; rw [frattini, Order.radical, Subgroup.mem_iInf]; intro M; rw [Subgroup.mem_iInf]; intro hM
    obtain ⟨hnorm, hcardM⟩ := coatom_normal_and_card_two hK hM
    letI : M.Normal := hnorm
    letI : Fintype (K ⧸ M) := Fintype.ofFinite _
    have hsqM : ∀ z : K ⧸ M, z * z = 1 := fun z => by
      have hpow : z ^ 2 = 1 := by rw [← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      simpa [sq] using hpow
    have hinvM : ∀ z : K ⧸ M, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hsqM z)
    have hcommM : ∀ a₁ a₂ : K ⧸ M, a₁ * a₂ = a₂ * a₁ := fun a₁ a₂ => by
      rw [← hinvM (a₁ * a₂), mul_inv_rev, hinvM, hinvM]
    have hq : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : K ⧸ M) = 1 := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcommM (QuotientGroup.mk x) (QuotientGroup.mk y)]; group
    exact (QuotientGroup.eq_one_iff _).mp hq
  refine ⟨fun q => ?_, fun q₁ q₂ => ?_, hcomm⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff _).mpr (hsq x)
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    have h1 : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : K ⧸ frattini K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomm x y)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    exact mul_inv_eq_one.mp (by simpa [mul_assoc] using h1)

/-- Codimension-2 `α`-invariant normal subgroup of `K` when `α ∈ MulAut K` has order `3`. -/
lemma exists_klein_quotient_c0 {K : Type*} [Group K] [Finite K] {b : ℕ}
    (hK : Nat.card K = 2 ^ b) (hb : 2 ≤ b) (α : MulAut K) (hα1 : α ≠ 1) (hα3 : α ^ 3 = 1) :
    ∃ (H₀ : Subgroup K) (k₀ : K), H₀.Normal ∧ Nat.card H₀ = 2 ^ (b - 2) ∧
      (∀ k ∈ H₀, α k ∈ H₀) ∧ k₀ ∉ H₀ ∧ α k₀ ∉ H₀ ∧ k₀⁻¹ * α k₀ ∉ H₀ := by
  classical
  let Q := K ⧸ frattini K
  obtain ⟨hQsq, hQcomm, _⟩ := frattini_quot_sq_comm hK
  letI : CommGroup Q := { QuotientGroup.Quotient.group (frattini K) with mul_comm := hQcomm }
  letI : Module (ZMod 2) (Additive Q) :=
    { smul := fun c v => if c = 0 then 0 else v
      one_smul := fun v => by show (if (1 : ZMod 2) = 0 then 0 else v) = v; simp
      mul_smul := fun c₁ c₂ v => by
        show (if c₁ * c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else (if c₂ = 0 then 0 else v))
        by_cases hc₁ : c₁ = 0 <;> by_cases hc₂ : c₂ = 0 <;> simp [hc₁, hc₂]
      smul_zero := fun c => by
        show (if c = 0 then (0 : Additive Q) else 0) = 0; by_cases hc : c = 0 <;> simp [hc]
      smul_add := fun c u v => by
        show (if c = 0 then 0 else u + v) = (if c = 0 then 0 else u) + (if c = 0 then 0 else v)
        by_cases hc : c = 0 <;> simp [hc]
      add_smul := fun c₁ c₂ v => by
        show (if c₁ + c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else v) + (if c₂ = 0 then 0 else v)
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
        · simp
        · simp
        · simp
        · rw [if_pos zmod2_one_add_one, if_neg zmod2_one_ne_zero]
          exact (hQsq (Additive.toMul v)).symm
      zero_smul := fun v => by show (if (0 : ZMod 2) = 0 then 0 else v) = 0; simp }
  have htwo_zero : ∀ v : Additive Q, v + v = 0 := fun v => hQsq (Additive.toMul v)
  let toQuot : MulAut K →* MulAut Q :=
    { toFun := fun γ => QuotientGroup.congr (frattini K) (frattini K) γ
        ((Subgroup.map_equiv_eq_comap_symm γ (frattini K)).trans ((frattini_characteristic (G := K)).fixed γ.symm))
      map_one' := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      map_mul' := fun _ _ => by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl }
  let αQ : MulAut Q := toQuot α
  have hαQ_ne1 : αQ ≠ 1 := fun h1 => hα1 (frattini_aut_trivial_of_three hK α hα3
    (fun k => MulEquiv.congr_fun h1 (QuotientGroup.mk k)))
  have hαQ3 : αQ ^ 3 = 1 := by dsimp only [αQ]; rw [← map_pow, hα3, map_one]
  let L : Additive Q ≃ₗ[ZMod 2] Additive Q :=
    { toFun := fun v => Additive.ofMul (αQ (Additive.toMul v))
      invFun := fun v => Additive.ofMul (αQ.symm (Additive.toMul v))
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_add' := fun u v => map_mul αQ _ _
      map_smul' := fun c v => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · change Additive.ofMul (αQ (Additive.toMul (if (0 : ZMod 2) = 0 then 0 else v))) =
            (if (0 : ZMod 2) = 0 then 0 else Additive.ofMul (αQ (Additive.toMul v))); simp
        · change Additive.ofMul (αQ (Additive.toMul (if (1 : ZMod 2) = 0 then 0 else v))) =
            (if (1 : ZMod 2) = 0 then 0 else Additive.ofMul (αQ (Additive.toMul v))); simp }
  have hL3 : ∀ v : Additive Q, L (L (L v)) = v := fun v => by
    change Additive.ofMul ((αQ ^ 3) (Additive.toMul v)) = v
    rw [hαQ3]; rfl
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Additive Q, L v₀ ≠ v₀ := by
    by_contra hall; push_neg at hall
    apply hαQ_ne1; ext q
    exact hall (Additive.ofMul q)
  let π₁ : Additive Q →ₗ[ZMod 2] Additive Q := L.toLinearMap + L.toLinearMap.comp L.toLinearMap
  have hw₀_ne : π₁ v₀ ≠ 0 := by
    intro h0
    have heq : L v₀ + L (L v₀) = 0 := h0
    have hLL : L (L v₀) = L v₀ := by
      calc L (L v₀) = 0 + L (L v₀) := (zero_add _).symm
        _ = (L v₀ + L v₀) + L (L v₀) := by rw [htwo_zero]
        _ = L v₀ + (L v₀ + L (L v₀)) := add_assoc _ _ _
        _ = L v₀ := by rw [heq, add_zero]
    exact hv₀ (L.injective hLL)
  let bV := Module.finBasis (ZMod 2) (Additive Q)
  obtain ⟨i, hi⟩ : ∃ i, bV.coord i (π₁ v₀) ≠ 0 := by
    by_contra hall; push_neg at hall
    exact hw₀_ne (bV.forall_coord_eq_zero_iff.mp hall)
  let f : Additive Q →ₗ[ZMod 2] ZMod 2 := bV.coord i
  have hfw₀ : f (π₁ v₀) = 1 := by
    rcases zmod2_eq_zero_or_one (f (π₁ v₀)) with h0 | h1
    · exact absurd h0 hi
    · exact h1
  have hπ_idem : ∀ v, π₁ (π₁ v) = π₁ v := fun v => by
    show L (L v + L (L v)) + L (L (L v + L (L v))) = L v + L (L v)
    simp only [map_add, hL3]
    calc (L (L v) + v) + (v + L v) = L v + L (L v) + (v + v) := by abel
      _ = L v + L (L v) := by rw [htwo_zero, add_zero]
  have hπ_L_comm : ∀ v, π₁ (L v) = L (π₁ v) := fun v => by
    show L (L v) + L (L (L v)) = L (L v + L (L v))
    rw [map_add]
  have hsum3 : ∀ v, π₁ v + L (π₁ v) + L (L (π₁ v)) = 0 := fun v => by
    show (L v + L (L v)) + L (L v + L (L v)) + L (L (L v + L (L v))) = 0
    simp only [map_add, hL3]
    calc (L v + L (L v)) + (L (L v) + v) + (v + L v)
        = (v + v) + (L v + L v) + (L (L v) + L (L v)) := by abel
      _ = 0 := by simp only [htwo_zero, add_zero]
  let Φ_map : Additive Q →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    LinearMap.prod (f.comp π₁) (f.comp (L.toLinearMap.comp π₁))
  have hΦ_L : ∀ v, Φ_map (L v) = ((Φ_map v).2, (Φ_map v).1 + (Φ_map v).2) := fun v => by
    ext
    · show f (π₁ (L v)) = f (L (π₁ v)); rw [hπ_L_comm]
    · show f (L (π₁ (L v))) = f (π₁ v) + f (L (π₁ v))
      rw [hπ_L_comm]
      have hs : f (π₁ v) + f (L (π₁ v)) + f (L (L (π₁ v))) = 0 := by
        have h0 : f (π₁ v + L (π₁ v) + L (L (π₁ v))) = 0 := by rw [hsum3, map_zero]
        simpa only [map_add] using h0
      rcases zmod2_eq_zero_or_one (f (π₁ v)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (f (L (π₁ v))) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (f (L (L (π₁ v)))) with h3 | h3 <;>
        rw [h1, h2, h3] at hs ⊢ <;> first | decide | exact absurd hs (by decide)
  have hΦ_surj : Function.Surjective Φ_map := by
    let w₀ := π₁ v₀
    have he10_01 : (∃ u, Φ_map u = (1, 0)) ∧ (∃ u, Φ_map u = (0, 1)) := by
      have hw0_1 : (Φ_map w₀).1 = 1 := by
        show f (π₁ w₀) = 1; dsimp only [w₀]; rw [hπ_idem, hfw₀]
      rcases zmod2_eq_zero_or_one (Φ_map w₀).2 with hc | hc
      · have hw0_eq : Φ_map w₀ = (1, 0) := Prod.ext hw0_1 hc
        refine ⟨⟨w₀, hw0_eq⟩, ⟨L w₀, ?_⟩⟩
        rw [hΦ_L, hw0_eq]; decide
      · have hw0_eq : Φ_map w₀ = (1, 1) := Prod.ext hw0_1 hc
        refine ⟨⟨L w₀, ?_⟩, ⟨L (L w₀), ?_⟩⟩
        · rw [hΦ_L, hw0_eq]; decide
        · rw [hΦ_L, hΦ_L, hw0_eq]; decide
    obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := he10_01
    intro ⟨c₁, c₂⟩
    refine ⟨c₁ • u₁ + c₂ • u₂, ?_⟩
    rw [map_add, map_smul, map_smul, hu₁, hu₂]
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> decide
  let ψ : K →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun k => Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q)))
      map_one' := by simp
      map_mul' := fun x y => by simp [QuotientGroup.mk_mul, ← ofAdd_add] }
  have hψ_surj : Function.Surjective ψ := fun m => by
    obtain ⟨v, hv⟩ := hΦ_surj (Multiplicative.toAdd m)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    refine ⟨k, ?_⟩
    show Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))) = m
    rw [hk]
    change Multiplicative.ofAdd (Φ_map v) = m
    rw [hv]; rfl
  have hψ_α : ∀ k : K, ψ (α k) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (ψ k)).2,
        (Multiplicative.toAdd (ψ k)).1 + (Multiplicative.toAdd (ψ k)).2) := fun k => by
    show Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk (α k) : Q))) =
      Multiplicative.ofAdd ((Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).2,
        (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).1 +
          (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).2)
    have hmk : (QuotientGroup.mk (α k) : Q) = αQ (QuotientGroup.mk k) := rfl
    rw [hmk]
    exact congrArg Multiplicative.ofAdd (hΦ_L (Additive.ofMul (QuotientGroup.mk k : Q)))
  let H₀ : Subgroup K := ψ.ker
  haveI : H₀.Normal := ψ.normal_ker
  have hquot_card : Nat.card (K ⧸ H₀) = 4 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hH₀_card : Nat.card H₀ = 2 ^ (b - 2) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H₀
    rw [hK, hquot_card] at hmul
    have hb2 : b = (b - 2) + 2 := by omega
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      conv_lhs => rw [hb2]
      rw [pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (hmul.symm.trans hpow)
  obtain ⟨k₀, hk₀⟩ := hψ_surj (Multiplicative.ofAdd (1, 0))
  refine ⟨H₀, k₀, inferInstance, hH₀_card, fun k hk => ?_, ?_, ?_, ?_⟩
  · rw [MonoidHom.mem_ker] at hk ⊢
    rw [hψ_α, hk]; rfl
  · intro hm; rw [MonoidHom.mem_ker, hk₀] at hm
    exact absurd (Multiplicative.ofAdd.injective hm) (by decide)
  · intro hm; rw [MonoidHom.mem_ker, hψ_α, hk₀] at hm
    exact absurd (Multiplicative.ofAdd.injective hm) (by decide)
  · intro hm
    rw [MonoidHom.mem_ker, map_mul, map_inv, hψ_α, hk₀] at hm
    change Multiplicative.ofAdd (-(1, 0) + (0, 1 + 0) : ZMod 2 × ZMod 2) = Multiplicative.ofAdd (0, 0) at hm
    exact absurd (Multiplicative.ofAdd.injective hm) (by decide)

/-- Codimension-2 `(α, β)`-invariant normal subgroup of `K` when `α ≠ 1`, `α^3 = 1`, `β * α * β⁻¹ = α^2`,
and `β^2` acts trivially on `K ⧸ frattini K`. -/
lemma exists_klein_quotient_c1 {K : Type*} [Group K] [Finite K] {b : ℕ}
    (hK : Nat.card K = 2 ^ b) (hb : 2 ≤ b) (α β : MulAut K)
    (hα1 : α ≠ 1) (hα3 : α ^ 3 = 1) (hβα : β * α * β⁻¹ = α ^ 2)
    (hβ2 : ∀ k : K, (QuotientGroup.mk ((β ^ 2) k) : K ⧸ frattini K) = QuotientGroup.mk k) :
    ∃ (H₀ : Subgroup K) (k₀ : K), H₀.Normal ∧ Nat.card H₀ = 2 ^ (b - 2) ∧
      (∀ k ∈ H₀, α k ∈ H₀) ∧ (∀ k ∈ H₀, β k ∈ H₀) ∧
      k₀ ∉ H₀ ∧ α k₀ ∉ H₀ ∧ k₀⁻¹ * α k₀ ∉ H₀ := by
  classical
  let Q := K ⧸ frattini K
  obtain ⟨hQsq, hQcomm, _⟩ := frattini_quot_sq_comm hK
  letI : CommGroup Q := { QuotientGroup.Quotient.group (frattini K) with mul_comm := hQcomm }
  letI : Module (ZMod 2) (Additive Q) :=
    { smul := fun c v => if c = 0 then 0 else v
      one_smul := fun v => by show (if (1 : ZMod 2) = 0 then 0 else v) = v; simp
      mul_smul := fun c₁ c₂ v => by
        show (if c₁ * c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else (if c₂ = 0 then 0 else v))
        by_cases hc₁ : c₁ = 0 <;> by_cases hc₂ : c₂ = 0 <;> simp [hc₁, hc₂]
      smul_zero := fun c => by
        show (if c = 0 then (0 : Additive Q) else 0) = 0; by_cases hc : c = 0 <;> simp [hc]
      smul_add := fun c u v => by
        show (if c = 0 then 0 else u + v) = (if c = 0 then 0 else u) + (if c = 0 then 0 else v)
        by_cases hc : c = 0 <;> simp [hc]
      add_smul := fun c₁ c₂ v => by
        show (if c₁ + c₂ = 0 then 0 else v) = (if c₁ = 0 then 0 else v) + (if c₂ = 0 then 0 else v)
        rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
        · simp
        · simp
        · simp
        · rw [if_pos zmod2_one_add_one, if_neg zmod2_one_ne_zero]
          exact (hQsq (Additive.toMul v)).symm
      zero_smul := fun v => by show (if (0 : ZMod 2) = 0 then 0 else v) = 0; simp }
  have htwo_zero : ∀ v : Additive Q, v + v = 0 := fun v => hQsq (Additive.toMul v)
  let toQuot : MulAut K →* MulAut Q :=
    { toFun := fun γ => QuotientGroup.congr (frattini K) (frattini K) γ
        ((Subgroup.map_equiv_eq_comap_symm γ (frattini K)).trans ((frattini_characteristic (G := K)).fixed γ.symm))
      map_one' := by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl
      map_mul' := fun _ _ => by ext q; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; rfl }
  let αQ : MulAut Q := toQuot α
  let βQ : MulAut Q := toQuot β
  have hαQ_ne1 : αQ ≠ 1 := fun h1 => hα1 (frattini_aut_trivial_of_three hK α hα3
    (fun k => MulEquiv.congr_fun h1 (QuotientGroup.mk k)))
  have hαQ3 : αQ ^ 3 = 1 := by dsimp only [αQ]; rw [← map_pow, hα3, map_one]
  have hβQ2 : βQ ^ 2 = 1 := by
    ext q; obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    have hmap : βQ ^ 2 = toQuot (β ^ 2) := (map_pow toQuot β 2).symm
    rw [hmap]; exact hβ2 k
  have hβQ_αQ : βQ * αQ = αQ ^ 2 * βQ := by
    have h := congrArg toQuot hβα
    rw [map_mul, map_mul, map_inv, map_pow] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  let L : Additive Q ≃ₗ[ZMod 2] Additive Q :=
    { toFun := fun v => Additive.ofMul (αQ (Additive.toMul v))
      invFun := fun v => Additive.ofMul (αQ.symm (Additive.toMul v))
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_add' := fun u v => map_mul αQ _ _
      map_smul' := fun c v => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · change Additive.ofMul (αQ (Additive.toMul (if (0 : ZMod 2) = 0 then 0 else v))) =
            (if (0 : ZMod 2) = 0 then 0 else Additive.ofMul (αQ (Additive.toMul v))); simp
        · change Additive.ofMul (αQ (Additive.toMul (if (1 : ZMod 2) = 0 then 0 else v))) =
            (if (1 : ZMod 2) = 0 then 0 else Additive.ofMul (αQ (Additive.toMul v))); simp }
  let B : Additive Q ≃ₗ[ZMod 2] Additive Q :=
    { toFun := fun v => Additive.ofMul (βQ (Additive.toMul v))
      invFun := fun v => Additive.ofMul (βQ.symm (Additive.toMul v))
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp
      map_add' := fun u v => map_mul βQ _ _
      map_smul' := fun c v => by
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · change Additive.ofMul (βQ (Additive.toMul (if (0 : ZMod 2) = 0 then 0 else v))) =
            (if (0 : ZMod 2) = 0 then 0 else Additive.ofMul (βQ (Additive.toMul v))); simp
        · change Additive.ofMul (βQ (Additive.toMul (if (1 : ZMod 2) = 0 then 0 else v))) =
            (if (1 : ZMod 2) = 0 then 0 else Additive.ofMul (βQ (Additive.toMul v))); simp }
  have hL3 : ∀ v : Additive Q, L (L (L v)) = v := fun v => by
    change Additive.ofMul ((αQ ^ 3) (Additive.toMul v)) = v; rw [hαQ3]; rfl
  have hB2 : ∀ v : Additive Q, B (B v) = v := fun v => by
    change Additive.ofMul ((βQ ^ 2) (Additive.toMul v)) = v; rw [hβQ2]; rfl
  have hBL : ∀ v : Additive Q, B (L v) = L (L (B v)) := fun v => by
    change Additive.ofMul ((βQ * αQ) (Additive.toMul v)) = Additive.ofMul ((αQ ^ 2 * βQ) (Additive.toMul v))
    rw [hβQ_αQ]
  have hLB : ∀ v : Additive Q, L (B v) = B (L (L v)) := fun v => by
    rw [← hB2 (L (B v)), hBL (B v), hB2]
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Additive Q, L v₀ ≠ v₀ := by
    by_contra hall; push_neg at hall; apply hαQ_ne1; ext q; exact hall (Additive.ofMul q)
  let π₁ : Additive Q →ₗ[ZMod 2] Additive Q := L.toLinearMap + L.toLinearMap.comp L.toLinearMap
  have hw₀_ne : π₁ v₀ ≠ 0 := by
    intro h0; have heq : L v₀ + L (L v₀) = 0 := h0
    have hLL : L (L v₀) = L v₀ := by
      calc L (L v₀) = 0 + L (L v₀) := (zero_add _).symm
        _ = (L v₀ + L v₀) + L (L v₀) := by rw [htwo_zero]
        _ = L v₀ + (L v₀ + L (L v₀)) := add_assoc _ _ _
        _ = L v₀ := by rw [heq, add_zero]
    exact hv₀ (L.injective hLL)
  have hπ_idem : ∀ v, π₁ (π₁ v) = π₁ v := fun v => by
    show L (L v + L (L v)) + L (L (L v + L (L v))) = L v + L (L v)
    simp only [map_add, hL3]
    calc (L (L v) + v) + (v + L v) = L v + L (L v) + (v + v) := by abel
      _ = L v + L (L v) := by rw [htwo_zero, add_zero]
  have hπ_L_comm : ∀ v, π₁ (L v) = L (π₁ v) := fun v => by
    show L (L v) + L (L (L v)) = L (L v + L (L v))
    rw [map_add]
  have hπ_B_comm : ∀ v, π₁ (B v) = B (π₁ v) := fun v => by
    show L (B v) + L (L (B v)) = B (L v + L (L v))
    rw [map_add, hLB v, hBL v, hBL (L v), hL3, hBL v]
    abel
  have hsum3 : ∀ v, π₁ v + L (π₁ v) + L (L (π₁ v)) = 0 := fun v => by
    show (L v + L (L v)) + L (L v + L (L v)) + L (L (L v + L (L v))) = 0
    simp only [map_add, hL3]
    calc (L v + L (L v)) + (L (L v) + v) + (v + L v)
        = (v + v) + (L v + L v) + (L (L v) + L (L v)) := by abel
      _ = 0 := by simp only [htwo_zero, add_zero]
  let bV := Module.finBasis (ZMod 2) (Additive Q)
  obtain ⟨i, hi⟩ : ∃ i, bV.coord i (π₁ v₀) ≠ 0 := by
    by_contra hall; push_neg at hall; exact hw₀_ne (bV.forall_coord_eq_zero_iff.mp hall)
  let g₀ : Additive Q →ₗ[ZMod 2] ZMod 2 := bV.coord i
  obtain ⟨f, v₁, hfv₁, hfB⟩ : ∃ (f : Additive Q →ₗ[ZMod 2] ZMod 2) (v₁ : Additive Q),
      f (π₁ v₁) = 1 ∧ ∀ v, f (B (π₁ v)) = f (π₁ v) := by
    by_cases heqB : ∀ v, g₀ (B (π₁ v)) = g₀ (π₁ v)
    · have hg₀1 : g₀ (π₁ v₀) = 1 := by
        rcases zmod2_eq_zero_or_one (g₀ (π₁ v₀)) with h0 | h1
        · exact absurd h0 hi
        · exact h1
      exact ⟨g₀, v₀, hg₀1, heqB⟩
    · push_neg at heqB
      obtain ⟨v₁, hv₁⟩ := heqB
      let f : Additive Q →ₗ[ZMod 2] ZMod 2 := g₀ + g₀.comp B.toLinearMap
      have hfv₁_1 : f (π₁ v₁) = 1 := by
        show g₀ (π₁ v₁) + g₀ (B (π₁ v₁)) = 1
        rcases zmod2_eq_zero_or_one (g₀ (π₁ v₁)) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (g₀ (B (π₁ v₁))) with h2 | h2 <;>
          rw [h1, h2] at hv₁ ⊢ <;> first | decide | exact absurd rfl hv₁
      refine ⟨f, v₁, hfv₁_1, fun v => ?_⟩
      show g₀ (B (π₁ v)) + g₀ (B (B (π₁ v))) = g₀ (π₁ v) + g₀ (B (π₁ v))
      rw [hB2, add_comm]
  let Φ_map : Additive Q →ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    LinearMap.prod (f.comp π₁) (f.comp (L.toLinearMap.comp π₁))
  have hΦ_L : ∀ v, Φ_map (L v) = ((Φ_map v).2, (Φ_map v).1 + (Φ_map v).2) := fun v => by
    ext
    · show f (π₁ (L v)) = f (L (π₁ v)); rw [hπ_L_comm]
    · show f (L (π₁ (L v))) = f (π₁ v) + f (L (π₁ v))
      rw [hπ_L_comm]
      have hs : f (π₁ v) + f (L (π₁ v)) + f (L (L (π₁ v))) = 0 := by
        have h0 : f (π₁ v + L (π₁ v) + L (L (π₁ v))) = 0 := by rw [hsum3, map_zero]
        simpa only [map_add] using h0
      rcases zmod2_eq_zero_or_one (f (π₁ v)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (f (L (π₁ v))) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (f (L (L (π₁ v)))) with h3 | h3 <;>
        rw [h1, h2, h3] at hs ⊢ <;> first | decide | exact absurd hs (by decide)
  have hΦ_B : ∀ v, Φ_map (B v) = ((Φ_map v).1, (Φ_map v).1 + (Φ_map v).2) := fun v => by
    ext
    · show f (π₁ (B v)) = f (π₁ v); rw [hπ_B_comm, hfB]
    · show f (L (π₁ (B v))) = f (π₁ v) + f (L (π₁ v))
      rw [hπ_B_comm, hLB, ← hπ_L_comm, ← hπ_L_comm, hfB (L (L v)), hπ_L_comm, hπ_L_comm]
      have hs : f (π₁ v) + f (L (π₁ v)) + f (L (L (π₁ v))) = 0 := by
        have h0 : f (π₁ v + L (π₁ v) + L (L (π₁ v))) = 0 := by rw [hsum3, map_zero]
        simpa only [map_add] using h0
      rcases zmod2_eq_zero_or_one (f (π₁ v)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (f (L (π₁ v))) with h2 | h2 <;>
        rcases zmod2_eq_zero_or_one (f (L (L (π₁ v)))) with h3 | h3 <;>
        rw [h1, h2, h3] at hs ⊢ <;> first | decide | exact absurd hs (by decide)
  have hΦ_surj : Function.Surjective Φ_map := by
    let w₁ := π₁ v₁
    have he10_01 : (∃ u, Φ_map u = (1, 0)) ∧ (∃ u, Φ_map u = (0, 1)) := by
      have hw1_1 : (Φ_map w₁).1 = 1 := by
        show f (π₁ w₁) = 1; dsimp only [w₁]; rw [hπ_idem, hfv₁]
      rcases zmod2_eq_zero_or_one (Φ_map w₁).2 with hc | hc
      · have hw1_eq : Φ_map w₁ = (1, 0) := Prod.ext hw1_1 hc
        exact ⟨⟨w₁, hw1_eq⟩, ⟨L w₁, by rw [hΦ_L, hw1_eq]; decide⟩⟩
      · have hw1_eq : Φ_map w₁ = (1, 1) := Prod.ext hw1_1 hc
        exact ⟨⟨L w₁, by rw [hΦ_L, hw1_eq]; decide⟩, ⟨L (L w₁), by rw [hΦ_L, hΦ_L, hw1_eq]; decide⟩⟩
    obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := he10_01
    intro ⟨c₁, c₂⟩
    refine ⟨c₁ • u₁ + c₂ • u₂, ?_⟩
    rw [map_add, map_smul, map_smul, hu₁, hu₂]
    rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one c₂ with rfl | rfl <;> decide
  let ψ : K →* Multiplicative (ZMod 2 × ZMod 2) :=
    { toFun := fun k => Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q)))
      map_one' := by simp
      map_mul' := fun x y => by simp [QuotientGroup.mk_mul, ← ofAdd_add] }
  have hψ_surj : Function.Surjective ψ := fun m => by
    obtain ⟨v, hv⟩ := hΦ_surj (Multiplicative.toAdd m)
    obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (Additive.toMul v)
    refine ⟨k, ?_⟩
    show Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))) = m
    rw [hk]
    change Multiplicative.ofAdd (Φ_map v) = m
    rw [hv]; rfl
  have hψ_α : ∀ k : K, ψ (α k) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (ψ k)).2,
        (Multiplicative.toAdd (ψ k)).1 + (Multiplicative.toAdd (ψ k)).2) := fun k => by
    show Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk (α k) : Q))) =
      Multiplicative.ofAdd ((Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).2,
        (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).1 +
          (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).2)
    exact congrArg Multiplicative.ofAdd (hΦ_L (Additive.ofMul (QuotientGroup.mk k : Q)))
  have hψ_β : ∀ k : K, ψ (β k) =
      Multiplicative.ofAdd ((Multiplicative.toAdd (ψ k)).1,
        (Multiplicative.toAdd (ψ k)).1 + (Multiplicative.toAdd (ψ k)).2) := fun k => by
    show Multiplicative.ofAdd (Φ_map (Additive.ofMul (QuotientGroup.mk (β k) : Q))) =
      Multiplicative.ofAdd ((Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).1,
        (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).1 +
          (Φ_map (Additive.ofMul (QuotientGroup.mk k : Q))).2)
    exact congrArg Multiplicative.ofAdd (hΦ_B (Additive.ofMul (QuotientGroup.mk k : Q)))
  let H₀ : Subgroup K := ψ.ker
  haveI : H₀.Normal := ψ.normal_ker
  have hquot_card : Nat.card (K ⧸ H₀) = 4 := by
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hH₀_card : Nat.card H₀ = 2 ^ (b - 2) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H₀
    rw [hK, hquot_card] at hmul
    have hb2 : b = (b - 2) + 2 := by omega
    have hpow : 2 ^ b = 4 * 2 ^ (b - 2) := by
      conv_lhs => rw [hb2]
      rw [pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (hmul.symm.trans hpow)
  obtain ⟨k₀, hk₀⟩ := hψ_surj (Multiplicative.ofAdd (1, 0))
  refine ⟨H₀, k₀, inferInstance, hH₀_card, fun k hk => ?_, fun k hk => ?_, ?_, ?_, ?_⟩
  · rw [MonoidHom.mem_ker] at hk ⊢; rw [hψ_α, hk]; rfl
  · rw [MonoidHom.mem_ker] at hk ⊢; rw [hψ_β, hk]; rfl
  · intro hm; rw [MonoidHom.mem_ker, hk₀] at hm
    exact absurd (Multiplicative.ofAdd.injective hm) (by decide)
  · intro hm; rw [MonoidHom.mem_ker, hψ_α, hk₀] at hm
    exact absurd (Multiplicative.ofAdd.injective hm) (by decide)
  · intro hm
    rw [MonoidHom.mem_ker, map_mul, map_inv, hψ_α, hk₀] at hm
    change Multiplicative.ofAdd (-(1, 0) + (0, 1 + 0) : ZMod 2 × ZMod 2) = Multiplicative.ofAdd (0, 0) at hm
    exact absurd (Multiplicative.ofAdd.injective hm) (by decide)

lemma normal_of_index_two_aux {G : Type*} [Group G] (M : Subgroup G) (hidx : M.index = 2) :
    M.Normal := by
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.mp hidx
  have ha_not : a ∉ M := by
    have h1 := ha 1
    rw [one_mul] at h1
    rcases h1 with ⟨_, h1not⟩ | ⟨_, _⟩
    · exact absurd M.one_mem h1not
    · assumption
  refine ⟨fun m hm g => ?_⟩
  by_cases hg : g ∈ M
  · exact M.mul_mem (M.mul_mem hg hm) (M.inv_mem hg)
  · have hga : g * a ∈ M := by
      rcases ha g with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hg
    have hgm_not : g * m ∉ M := fun hgm => hg (by simpa using M.mul_mem hgm (M.inv_mem hm))
    have hgma : g * m * a ∈ M := by
      rcases ha (g * m) with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hgm_not
    have heq : g * m * g⁻¹ = (g * m * a) * (g * a)⁻¹ := by group
    rw [heq]
    exact M.mul_mem hgma (M.inv_mem hga)

/-- Covering lemma for Population 2: if `G` of order `2^a * 3` (`4 ≤ a`) has no normal subgroup
of order `3`, then `G` falls into `Set2 2` (`|G ⧸ H| = 12`) or `Set2 3` (`|G ⧸ H| = 24`). -/
theorem cover_no_normal_three {a : ℕ} (ha : 4 ≤ a) (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ a * 3) (hno3 : ¬∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3) :
    (∃ (H : Subgroup G) (_ : H.Normal), Nat.card H = 2 ^ (a - 2) ∧ Nat.card (G ⧸ H) = 2 ^ 2 * 3 ∧
      ∃ gen : Fin (2 - 1 + 1) → G ⧸ H, Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1) ∨
    (∃ (H : Subgroup G) (_ : H.Normal), Nat.card H = 2 ^ (a - 3) ∧ Nat.card (G ⧸ H) = 2 ^ 3 * 3 ∧
      ∃ gen : Fin (3 - 1 + 1) → G ⧸ H, Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  let Q₃ : Sylow 3 G := Classical.arbitrary (Sylow 3 G)
  have hfac2 : Nat.factorization (2 ^ a * 3) 2 = a := by
    rw [Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), add_zero,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have hfac3 : Nat.factorization (2 ^ a * 3) 3 = 1 := by
    rw [Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by intro hd; have := (Nat.Prime.dvd_of_dvd_pow (by decide) hd); omega),
      zero_add, Nat.Prime.factorization_self (by decide)]
  have hP : Nat.card P.toSubgroup = 2 ^ a := by
    have := Sylow.card_eq_multiplicity P; rwa [hG, hfac2] at this
  have hQ3 : Nat.card Q₃.toSubgroup = 3 := by
    have := Sylow.card_eq_multiplicity Q₃; rwa [hG, hfac3, pow_one] at this
  obtain ⟨g₃, hg₃_ord⟩ := exists_prime_orderOf_dvd_card' (G := Q₃.toSubgroup) 3 (by rw [hQ3])
  let x : G := g₃.1
  have hxQ3 : x ∈ Q₃.toSubgroup := g₃.2
  have hx_ord : orderOf x = 3 := (Subgroup.orderOf_coe g₃).trans hg₃_ord
  have hx3 : x ^ 3 = 1 := by rw [← hx_ord]; exact pow_orderOf_eq_one x
  have hQ3_eq : Q₃.toSubgroup = Subgroup.zpowers x := by
    symm
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxQ3)
    rw [Nat.card_zpowers, hx_ord, hQ3]
  set K : Subgroup G := P.toSubgroup.normalCore
  haveI hKn : K.Normal := Subgroup.normalCore_normal _
  have hKdvd : Nat.card K ∣ 2 ^ a := by
    rw [← hP]; exact Subgroup.card_dvd_of_le (Subgroup.normalCore_le P.toSubgroup)
  obtain ⟨e, he, hKe⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hKdvd
  have hGK := Subgroup.card_eq_card_quotient_mul_card_subgroup K
  have hGP := Subgroup.card_eq_card_quotient_mul_card_subgroup P.toSubgroup
  rw [hG, hKe] at hGK; rw [hG, hP] at hGP
  have hQ_card : Nat.card (G ⧸ K) = 2 ^ (a - e) * 3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ e by positivity)
    rw [← hGK, show 2 ^ (a - e) * 3 * 2 ^ e = (2 ^ (a - e) * 2 ^ e) * 3 by ring,
      ← pow_add, Nat.sub_add_cancel he]
  have hQP_card : Nat.card (G ⧸ P.toSubgroup) = 3 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ a by positivity)
    rw [← hGP]; ring
  have hdvd6 : Nat.card (G ⧸ K) ∣ 6 := by
    letI : Fintype (G ⧸ P.toSubgroup) := Fintype.ofFinite _
    have hker : K = (MulAction.toPermHom G (G ⧸ P.toSubgroup)).ker := Subgroup.normalCore_eq_ker _
    have h1 := Subgroup.card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (MulAction.toPermHom G (G ⧸ P.toSubgroup)))
    rw [← hker, Nat.card_eq_fintype_card (α := Equiv.Perm (G ⧸ P.toSubgroup)),
      Fintype.card_perm, ← Nat.card_eq_fintype_card, hQP_card] at h1
    exact h1
  have hc01 : a - e = 0 ∨ a - e = 1 := by
    rw [hQ_card] at hdvd6
    have hle6 : 2 ^ (a - e) * 3 ≤ 6 := Nat.le_of_dvd (by decide) hdvd6
    have hle2 : 2 ^ (a - e) ≤ 2 := by omega
    by_contra hgt; have hge2 : 2 ≤ a - e := by omega
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hge2; omega
  let conjK : G →* MulAut K :=
    { toFun := fun g =>
        { toFun := fun k => ⟨g * k.1 * g⁻¹, hKn.conj_mem k.1 k.2 g⟩
          invFun := fun k => ⟨g⁻¹ * k.1 * g, by simpa using hKn.conj_mem k.1 k.2 g⁻¹⟩
          left_inv := fun k => by ext; group
          right_inv := fun k => by ext; group
          map_mul' := fun k₁ k₂ => by ext; simp only [Subgroup.coe_mul]; group }
      map_one' := by ext k; simp
      map_mul' := fun g₁ g₂ => by
        ext k
        show g₁ * g₂ * k.1 * (g₁ * g₂)⁻¹ = g₁ * (g₂ * k.1 * g₂⁻¹) * g₁⁻¹
        simp only [mul_inv_rev, mul_assoc] }
  let α : MulAut K := conjK x
  have hα3 : α ^ 3 = 1 := by dsimp only [α]; rw [← map_pow, hx3, map_one]
  have build_M : ∀ (b : ℕ), Nat.card K = 2 ^ b →
      ∃ M : Subgroup G, K ≤ M ∧ x ∈ M ∧ Nat.card M = 2 ^ b * 3 ∧
        ∀ m ∈ M, ∃ j : ZMod 3, ∃ k : K, m = x ^ j.val * k.1 := by
    intro b hKb
    let M : Subgroup G :=
      { carrier := {m : G | ∃ j : ZMod 3, ∃ k : K, m = x ^ j.val * k.1}
        one_mem' := ⟨0, 1, by simp [ZMod.val_zero]⟩
        mul_mem' := by
          rintro _ _ ⟨j₁, k₁, rfl⟩ ⟨j₂, k₂, rfl⟩
          have hk' : (x ^ j₂.val)⁻¹ * k₁.1 * x ^ j₂.val ∈ K := by
            simpa using hKn.conj_mem k₁.1 k₁.2 (x ^ j₂.val)⁻¹
          refine ⟨j₁ + j₂, ⟨((x ^ j₂.val)⁻¹ * k₁.1 * x ^ j₂.val) * k₂.1, K.mul_mem hk' k₂.2⟩, ?_⟩
          rw [zmod3_pow_add hx3]; dsimp only; group
        inv_mem' := by
          rintro _ ⟨j, k, rfl⟩
          have hk' : (x ^ (-j).val)⁻¹ * k.1⁻¹ * x ^ (-j).val ∈ K := by
            simpa using hKn.conj_mem k.1⁻¹ (K.inv_mem k.2) (x ^ (-j).val)⁻¹
          refine ⟨-j, ⟨(x ^ (-j).val)⁻¹ * k.1⁻¹ * x ^ (-j).val, hk'⟩, ?_⟩
          rw [mul_inv_rev, zmod3_pow_neg hx3]; dsimp only; group }
    let fM : ZMod 3 × K → M := fun jk => ⟨x ^ jk.1.val * jk.2.1, ⟨jk.1, jk.2, rfl⟩⟩
    have hfM_surj : Function.Surjective fM := by rintro ⟨m, j, k, rfl⟩; exact ⟨(j, k), rfl⟩
    have hfM_inj : Function.Injective fM := by
      intro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ heq
      have hval : x ^ j₁.val * k₁.1 = x ^ j₂.val * k₂.1 := congrArg Subtype.val heq
      let w : G := k₂.1 * k₁.1⁻¹
      have hw_eq : (x ^ j₂.val)⁻¹ * x ^ j₁.val = w := by
        dsimp only [w]
        calc (x ^ j₂.val)⁻¹ * x ^ j₁.val = (x ^ j₂.val)⁻¹ * (x ^ j₁.val * k₁.1) * k₁.1⁻¹ := by group
          _ = (x ^ j₂.val)⁻¹ * (x ^ j₂.val * k₂.1) * k₁.1⁻¹ := by rw [hval]
          _ = k₂.1 * k₁.1⁻¹ := by group
      have hwQ : w ∈ Q₃.toSubgroup := by
        rw [← hw_eq]
        exact Q₃.toSubgroup.mul_mem (Q₃.toSubgroup.inv_mem (Q₃.toSubgroup.pow_mem hxQ3 _))
          (Q₃.toSubgroup.pow_mem hxQ3 _)
      have hwK : w ∈ K := K.mul_mem k₂.2 (K.inv_mem k₁.2)
      have hd3 : orderOf w ∣ 3 := by
        change orderOf ((⟨w, hwQ⟩ : Q₃.toSubgroup) : G) ∣ 3
        rw [Subgroup.orderOf_coe]
        have hd := orderOf_dvd_natCard (⟨w, hwQ⟩ : Q₃.toSubgroup)
        rwa [hQ3] at hd
      have hd2 : orderOf w ∣ 2 ^ b := by
        change orderOf ((⟨w, hwK⟩ : K) : G) ∣ 2 ^ b
        rw [Subgroup.orderOf_coe]
        have hd := orderOf_dvd_natCard (⟨w, hwK⟩ : K)
        rwa [hKb] at hd
      have hcop : Nat.Coprime 3 (2 ^ b) := (by decide : Nat.Coprime 3 2).pow_right b
      have hw1 : w = 1 := by
        have hd1 : orderOf w ∣ Nat.gcd 3 (2 ^ b) := Nat.dvd_gcd hd3 hd2
        rw [hcop.gcd_eq_one] at hd1
        exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd1)
      have hk_eq : k₁ = k₂ := Subtype.ext (mul_inv_eq_one.mp hw1).symm
      subst hk_eq
      have hxj : x ^ j₁.val = x ^ j₂.val := mul_right_cancel hval
      have hj_eq : j₁ = j₂ := by
        apply ZMod.val_injective
        have hj1_lt : j₁.val < 3 := ZMod.val_lt j₁
        have hj2_lt : j₂.val < 3 := ZMod.val_lt j₂
        have hx_ne1 : x ≠ 1 := by intro h; rw [h, orderOf_one] at hx_ord; omega
        have hx2_ne1 : x ^ 2 ≠ 1 := by
          intro h; have hd := orderOf_dvd_of_pow_eq_one h; rw [hx_ord] at hd; omega
        have hx_ne_sq : x ≠ x ^ 2 :=
          fun h => hx_ne1 (mul_left_cancel (by simpa [sq] using h : x * 1 = x * x)).symm
        interval_cases h1 : j₁.val <;> interval_cases h2 : j₂.val <;>
          simp only [pow_zero, pow_one] at hxj
        all_goals first | rfl | exact absurd hxj hx_ne1 | exact absurd hxj hx_ne1.symm |
          exact absurd hxj hx2_ne1 | exact absurd hxj hx2_ne1.symm |
          exact absurd hxj hx_ne_sq | exact absurd hxj hx_ne_sq.symm
      rw [hj_eq]
    have hM_card : Nat.card M = 2 ^ b * 3 := by
      rw [← Nat.card_congr (Equiv.ofBijective fM ⟨hfM_inj, hfM_surj⟩), Nat.card_prod,
        Nat.card_zmod, hKb, mul_comm]
    refine ⟨M, ?_, ⟨1, 1, by simp [ZMod.val_one]⟩, hM_card, fun m hm => hm⟩
    intro k hk; exact ⟨0, ⟨k, hk⟩, by simp [ZMod.val_zero]⟩
  rcases hc01 with hc0 | hc1
  · -- Subcase 2A: c = 0, Nat.card K = 2^a
    left
    have hea : e = a := by omega
    rw [hea] at hKe
    obtain ⟨M, _, _, hM_card, hM_decomp⟩ := build_M a hKe
    have hM_top : M = ⊤ := by
      letI : Finite G := inferInstance
      exact Subgroup.eq_top_of_card_eq M (hM_card.trans hG.symm)
    have hα_ne1 : α ≠ 1 := by
      intro h1
      have hcomm_x : ∀ k : K, x * k.1 * x⁻¹ = k.1 := fun k =>
        congrArg Subtype.val (MulEquiv.congr_fun h1 k)
      apply hno3
      refine ⟨Q₃.toSubgroup, ⟨fun q hq g => ?_⟩, hQ3⟩
      rw [hQ3_eq] at hq ⊢
      obtain ⟨j, k, rfl⟩ := hM_decomp g (by rw [hM_top]; trivial)
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
      have hkx : k.1 * x * k.1⁻¹ = x := by
        rw [← mul_inv_eq_iff_eq_mul.mp (hcomm_x k), mul_assoc, mul_inv_cancel, mul_one]
      have hconj_m : (x ^ j.val * k.1) * x ^ m * (x ^ j.val * k.1)⁻¹ = x ^ m := by
        calc (x ^ j.val * k.1) * x ^ m * (x ^ j.val * k.1)⁻¹
            = x ^ j.val * (MulAut.conj k.1 (x ^ m)) * (x ^ j.val)⁻¹ := by
              simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]
          _ = x ^ j.val * (MulAut.conj k.1 x) ^ m * (x ^ j.val)⁻¹ := by rw [map_zpow]
          _ = x ^ j.val * x ^ m * (x ^ j.val)⁻¹ := by
              rw [show MulAut.conj k.1 x = x from hkx]
          _ = (MulAut.conj (x ^ j.val) x) ^ m := by rw [← map_zpow]; rfl
          _ = x ^ m := by
              rw [show MulAut.conj (x ^ j.val) x = x by
                rw [MulAut.conj_apply, ← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]]
      rw [hconj_m]; exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩
    obtain ⟨H₀, k₀, hH₀_norm, hH₀_card, hH₀_α, hk₀_not, hαk₀_not, hdiff_not⟩ :=
      exists_klein_quotient_c0 hKe (by omega) α hα_ne1 hα3
    let H : Subgroup G := H₀.map K.subtype
    have hH_norm : H.Normal := ⟨fun h hh g => by
      obtain ⟨h_k, hh_k, rfl⟩ := hh
      obtain ⟨j, k, rfl⟩ := hM_decomp g (by rw [hM_top]; trivial)
      have h1 : k * h_k * k⁻¹ ∈ H₀ := hH₀_norm.conj_mem h_k hh_k k
      have h2 : ∀ n : ℕ, (α ^ n) (k * h_k * k⁻¹) ∈ H₀ := by
        intro n; induction n with
        | zero => simpa using h1
        | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact hH₀_α _ ih
      refine ⟨(α ^ j.val) (k * h_k * k⁻¹), h2 j.val, ?_⟩
      have hcoe : ∀ (n : ℕ) (u : K), ((α ^ n) u).1 = x ^ n * u.1 * (x ^ n)⁻¹ := by
        intro n; induction n with
        | zero => intro u; simp
        | succ n ih =>
          intro u; rw [pow_succ', MulAut.mul_apply]
          change x * ((α ^ n) u).1 * x⁻¹ = x ^ (n + 1) * u.1 * (x ^ (n + 1))⁻¹
          rw [ih u, pow_succ']
          simp only [mul_inv_rev, mul_assoc]
      change ((α ^ j.val) (k * h_k * k⁻¹)).1 = (x ^ j.val * k.1) * h_k.1 * (x ^ j.val * k.1)⁻¹
      rw [hcoe]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]⟩
    letI : H.Normal := hH_norm
    have hH_card : Nat.card H = 2 ^ (a - 2) := by
      have heq_card : Nat.card H = Nat.card H₀ :=
        Nat.card_congr (H₀.equivMapOfInjective K.subtype Subtype.val_injective).symm.toEquiv
      rw [heq_card, hH₀_card]
    have hQH_card : Nat.card (G ⧸ H) = 2 ^ 2 * 3 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hG, hH_card] at hmul
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (a - 2) by positivity)
      rw [← hmul, show 2 ^ 2 * 3 * 2 ^ (a - 2) = (2 ^ 2 * 2 ^ (a - 2)) * 3 by ring,
        ← pow_add, show 2 + (a - 2) = a by omega]
    let u : G ⧸ H := QuotientGroup.mk x
    let v : G ⧸ H := QuotientGroup.mk k₀.1
    let gen : Fin 2 → G ⧸ H := ![u, v]
    refine ⟨H, hH_norm, hH_card, hQH_card, gen, ?_, ?_⟩
    · let W := Subgroup.closure (Set.range gen)
      have huW : u ∈ W := Subgroup.subset_closure ⟨0, rfl⟩
      have hvW : v ∈ W := Subgroup.subset_closure ⟨1, rfl⟩
      have hu_ne1 : u ≠ 1 := by
        intro hu1
        have hxH : x ∈ H := (QuotientGroup.eq_one_iff x).mp hu1
        obtain ⟨hx_k, _, hx_eq⟩ := hxH
        have hd2 : orderOf x ∣ 2 ^ a := by
          rw [← hx_eq]
          change orderOf (hx_k : G) ∣ 2 ^ a
          rw [Subgroup.orderOf_coe, ← hKe]; exact orderOf_dvd_natCard hx_k
        rw [hx_ord] at hd2
        exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hd2) (by decide)
      have hu3 : u ^ 3 = 1 := by dsimp only [u]; rw [← QuotientGroup.mk_pow, hx3, QuotientGroup.mk_one]
      have hu_ord : orderOf u = 3 :=
        (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (orderOf_dvd_of_pow_eq_one hu3)
          |>.resolve_left (fun h => hu_ne1 (orderOf_eq_one_iff.mp h))
      have hdvd3 : 3 ∣ Nat.card W := by
        rw [← hu_ord]
        change orderOf ((⟨u, huW⟩ : W) : G ⧸ H) ∣ Nat.card W
        rw [Subgroup.orderOf_coe]; exact orderOf_dvd_natCard _
      let KH : Subgroup (G ⧸ H) := ((QuotientGroup.mk' H).comp K.subtype).range
      have hKH_card : Nat.card KH = 4 := by
        let fKH : K →* KH := ((QuotientGroup.mk' H).comp K.subtype).rangeRestrict
        have hfKH_ker : fKH.ker = H₀ := by
          ext k
          change fKH k = 1 ↔ k ∈ H₀
          rw [Subtype.ext_iff]
          change (QuotientGroup.mk k.1 : G ⧸ H) = 1 ↔ k ∈ H₀
          rw [QuotientGroup.eq_one_iff]
          exact ⟨fun ⟨h_k, hh_k, heq⟩ => by rwa [← Subtype.ext heq], fun hk => ⟨k, hk, rfl⟩⟩
        have hfKH_surj : Function.Surjective fKH := ((QuotientGroup.mk' H).comp K.subtype).rangeRestrict_surjective
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fKH hfKH_surj).toEquiv, hfKH_ker]
        have hmulK := Subgroup.card_eq_card_quotient_mul_card_subgroup H₀
        rw [hKe, hH₀_card] at hmulK
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (a - 2) by positivity)
        rw [← hmulK, show 4 * 2 ^ (a - 2) = 2 ^ 2 * 2 ^ (a - 2) by ring, ← pow_add,
          show 2 + (a - 2) = a by omega]
      let WK : Subgroup KH := (W ⊓ KH).subgroupOf KH
      have hv_KH : v ∈ KH := ⟨k₀, rfl⟩
      have huv_KH : u * v * u⁻¹ ∈ KH := ⟨α k₀, by
        show QuotientGroup.mk (x * k₀.1 * x⁻¹) = u * v * u⁻¹; simp [u, v]⟩
      have hv_ne1 : v ≠ 1 := fun h1 => by
        obtain ⟨h_k, hh_k, heq⟩ := (QuotientGroup.eq_one_iff k₀.1).mp h1
        have hkeq : h_k = k₀ := Subtype.ext heq
        rw [hkeq] at hh_k; exact hk₀_not hh_k
      have huv_ne1 : u * v * u⁻¹ ≠ 1 := fun h1 => by
        have hmk : (QuotientGroup.mk (α k₀).1 : G ⧸ H) = 1 := by
          show QuotientGroup.mk (x * k₀.1 * x⁻¹) = 1
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          exact h1
        obtain ⟨h_k, hh_k, heq⟩ := (QuotientGroup.eq_one_iff (α k₀).1).mp hmk
        have hkeq : h_k = α k₀ := Subtype.ext heq
        rw [hkeq] at hh_k; exact hαk₀_not hh_k
      have hv_ne_uv : v ≠ u * v * u⁻¹ := fun heq => by
        have hmk : (QuotientGroup.mk (k₀⁻¹ * α k₀).1 : G ⧸ H) = 1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          show v⁻¹ * (u * v * u⁻¹) = 1
          rw [← heq, inv_mul_cancel]
        obtain ⟨h_k, hh_k, heq'⟩ := (QuotientGroup.eq_one_iff (k₀⁻¹ * α k₀).1).mp hmk
        have hkeq : h_k = k₀⁻¹ * α k₀ := Subtype.ext heq'
        rw [hkeq] at hh_k; exact hdiff_not hh_k
      have hWK_gt2 : 2 < Nat.card WK := by
        let w₀ : WK := 1
        let w₁ : WK := ⟨⟨v, hv_KH⟩, ⟨hvW, hv_KH⟩⟩
        let w₂ : WK := ⟨⟨u * v * u⁻¹, huv_KH⟩, ⟨W.mul_mem (W.mul_mem huW hvW) (W.inv_mem huW), huv_KH⟩⟩
        have h01 : w₀ ≠ w₁ := fun h => hv_ne1 (congrArg (fun z : WK => z.1.1) h).symm
        have h02 : w₀ ≠ w₂ := fun h => huv_ne1 (congrArg (fun z : WK => z.1.1) h).symm
        have h12 : w₁ ≠ w₂ := fun h => hv_ne_uv (congrArg (fun z : WK => z.1.1) h)
        letI : Fintype WK := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hle : ({w₀, w₁, w₂} : Finset WK).card ≤ Fintype.card WK := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton] at hle
        omega
      have hWK_dvd4 : Nat.card WK ∣ 4 := by
        rw [← hKH_card]; exact Subgroup.card_subgroup_dvd_card WK
      have hWK_eq4 : Nat.card WK = 4 := by
        have hle4 := Nat.le_of_dvd (by decide) hWK_dvd4
        interval_cases h : Nat.card WK
        · exact absurd hWK_dvd4 (by decide)
        · rfl
      have hdvd4 : 4 ∣ Nat.card W := by
        have heq_inf : Nat.card (W ⊓ KH : Subgroup (G ⧸ H)) = Nat.card WK :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : W ⊓ KH ≤ KH)).toEquiv).symm
        rw [← hWK_eq4, ← heq_inf]
        exact Subgroup.card_dvd_of_le inf_le_left
      have hdvd12 : 12 ∣ Nat.card W := by
        have := (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd hdvd3 hdvd4
        simpa using this
      have hW_card12 : Nat.card W = 12 := by
        have hle12 : Nat.card W ≤ 12 := by
          have hd := Subgroup.card_subgroup_dvd_card W
          rw [hQH_card] at hd
          exact Nat.le_of_dvd (by decide) hd
        have hge12 : 12 ≤ Nat.card W := Nat.le_of_dvd (Nat.card_pos) hdvd12
        omega
      exact Subgroup.eq_top_of_card_eq W (hW_card12.trans hQH_card.symm)
    · show u ^ 3 = 1
      dsimp only [u]; rw [← QuotientGroup.mk_pow, hx3, QuotientGroup.mk_one]
  · -- Subcase 2B: c = 1, Nat.card K = 2^(a - 1)
    right
    have hea : e = a - 1 := by omega
    rw [hea] at hKe
    obtain ⟨M, hKM, hxM, hM_card, hM_decomp⟩ := build_M (a - 1) hKe
    have hM_idx : M.index = 2 := by
      have hmul := Subgroup.index_mul_card M
      rw [hG, hM_card] at hmul
      apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (a - 1) * 3)
      rw [hmul, show 2 * (2 ^ (a - 1) * 3) = (2 * 2 ^ (a - 1)) * 3 by ring,
        ← pow_succ', show a - 1 + 1 = a by omega]
    have hMn : M.Normal := normal_of_index_two_aux M hM_idx
    letI : M.Normal := hMn
    -- Pick g₀ ∉ M and apply Sylow conjugacy in M to find z' ∈ N_G(Q₃) \ M with z'^2 ∈ K
    obtain ⟨g₀, hg₀_not⟩ : ∃ g₀ : G, g₀ ∉ M := by
      by_contra hall; push_neg at hall
      have htop : M = ⊤ := eq_top_iff.mpr fun g _ => hall g
      rw [htop, Subgroup.index_top] at hM_idx; omega
    have hQ3_le_M : Q₃.toSubgroup ≤ M := by rw [hQ3_eq, Subgroup.zpowers_le]; exact hxM
    have hfac3_M : Nat.factorization (Nat.card M) 3 = 1 := by
      rw [hM_card, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (by intro hd; have := Nat.Prime.dvd_of_dvd_pow (by decide) hd; omega),
        zero_add, Nat.Prime.factorization_self (by decide)]
    let S₁_sub : Subgroup M := Q₃.toSubgroup.subgroupOf M
    have hS₁_card : Nat.card S₁_sub = 3 ^ (Nat.card M).factorization 3 := by
      rw [hfac3_M, pow_one, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ3_le_M).toEquiv, hQ3]
    let S₁ : Sylow 3 M := Sylow.ofCard S₁_sub hS₁_card
    let Q₃_conj : Subgroup G := Q₃.toSubgroup.map (MulAut.conj g₀).toMonoidHom
    have hQ₃_conj_le_M : Q₃_conj ≤ M := by
      rintro _ ⟨q, hq, rfl⟩; exact hMn.conj_mem q (hQ3_le_M hq) g₀
    have hQ₃_conj_card : Nat.card (Q₃_conj.subgroupOf M) = 3 ^ (Nat.card M).factorization 3 := by
      rw [hfac3_M, pow_one, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ₃_conj_le_M).toEquiv,
        Nat.card_congr (Q₃.toSubgroup.equivMapOfInjective _ (MulAut.conj g₀).injective).symm.toEquiv, hQ3]
    let S₂ : Sylow 3 M := Sylow.ofCard (Q₃_conj.subgroupOf M) hQ₃_conj_card
    obtain ⟨m₀, hm₀_smul⟩ := MulAction.exists_smul_eq M S₁ S₂
    let z₀ : G := m₀.1⁻¹ * g₀
    have hz₀_not : z₀ ∉ M := fun hz => hg₀_not (by
      have := M.mul_mem m₀.2 hz; simpa [z₀] using this)
    have hz₀_norm_Q3 : ∀ q ∈ Q₃.toSubgroup, z₀ * q * z₀⁻¹ ∈ Q₃.toSubgroup := by
      intro q hq
      have h1 : (⟨g₀ * q * g₀⁻¹, hQ₃_conj_le_M ⟨q, hq, rfl⟩⟩ : M) ∈ (S₂ : Subgroup M) :=
        ⟨q, hq, rfl⟩
      rw [← hm₀_smul] at h1
      obtain ⟨u, hu, hu_eq⟩ := h1
      have hval : m₀.1 * u.1 * m₀.1⁻¹ = g₀ * q * g₀⁻¹ := congrArg Subtype.val hu_eq
      have hzu : z₀ * q * z₀⁻¹ = u.1 := by
        dsimp only [z₀]
        calc (m₀.1⁻¹ * g₀) * q * (m₀.1⁻¹ * g₀)⁻¹ = m₀.1⁻¹ * (g₀ * q * g₀⁻¹) * m₀.1 := by group
          _ = m₀.1⁻¹ * (m₀.1 * u.1 * m₀.1⁻¹) * m₀.1 := by rw [← hval]
          _ = u.1 := by group
      rw [hzu]; exact hu
    let z' : G := z₀ ^ 3
    have hz'_not : z' ∉ M := by
      intro hz'
      letI : Fintype (G ⧸ M) := Fintype.ofFinite _
      have hcardQM : Fintype.card (G ⧸ M) = 2 := by
        rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hM_idx
      have h2 : (QuotientGroup.mk z₀ : G ⧸ M) ^ 2 = 1 := by rw [← hcardQM]; exact pow_card_eq_one
      have h3 : (QuotientGroup.mk z₀ : G ⧸ M) ^ 3 = 1 :=
        (QuotientGroup.eq_one_iff z').mpr hz'
      have h1 : (QuotientGroup.mk z₀ : G ⧸ M) = 1 := by
        calc (QuotientGroup.mk z₀ : G ⧸ M) = (QuotientGroup.mk z₀) ^ 2 * QuotientGroup.mk z₀ := by
              rw [h2, one_mul]
          _ = (QuotientGroup.mk z₀) ^ 3 := by rw [← pow_succ]
          _ = 1 := h3
      exact hz₀_not ((QuotientGroup.eq_one_iff z₀).mp h1)
    have hz'_norm_Q3 : ∀ q ∈ Q₃.toSubgroup, z' * q * z'⁻¹ ∈ Q₃.toSubgroup := by
      intro q hq
      have hstep : ∀ n : ℕ, z₀ ^ n * q * (z₀ ^ n)⁻¹ ∈ Q₃.toSubgroup := by
        intro n; induction n with
        | zero => simpa using hq
        | succ n ih =>
          have heq : z₀ ^ (n + 1) * q * (z₀ ^ (n + 1))⁻¹ = z₀ * (z₀ ^ n * q * (z₀ ^ n)⁻¹) * z₀⁻¹ := by
            rw [pow_succ']; group
          rw [heq]; exact hz₀_norm_Q3 _ ih
      exact hstep 3
    have hz'_sq_K : z' ^ 2 ∈ K := by
      have hz0_sq_M : z₀ ^ 2 ∈ M := by
        letI : Fintype (G ⧸ M) := Fintype.ofFinite _
        have hcardQM : Fintype.card (G ⧸ M) = 2 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]; exact hM_idx
        have h2 : (QuotientGroup.mk (z₀ ^ 2) : G ⧸ M) = 1 := by
          rw [QuotientGroup.mk_pow, ← hcardQM]; exact pow_card_eq_one
        exact (QuotientGroup.eq_one_iff _).mp h2
      let KM : Subgroup M := K.subgroupOf M
      have hKM_norm : KM.Normal := Subgroup.normal_subgroupOf
      letI : KM.Normal := hKM_norm
      letI : Fintype (M ⧸ KM) := Fintype.ofFinite _
      have hcardMK : Fintype.card (M ⧸ KM) = 3 := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup KM
        rw [hM_card, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv, hKe, Nat.card_eq_fintype_card] at hmul
        exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ (a - 1))
          (hmul.symm.trans (by ring))
      have hm0 : z' ^ 2 = (z₀ ^ 2) ^ 3 := by dsimp only [z']; group
      have hmk1 : (QuotientGroup.mk (⟨z₀ ^ 2, hz0_sq_M⟩ ^ 3 : M) : M ⧸ KM) = 1 := by
        rw [QuotientGroup.mk_pow, ← hcardMK]; exact pow_card_eq_one
      have hmemKM : (⟨z₀ ^ 2, hz0_sq_M⟩ ^ 3 : M) ∈ KM := (QuotientGroup.eq_one_iff _).mp hmk1
      rw [hm0]; exact hmemKM
    -- Prove z' * x * z'⁻¹ = x^2 (cannot equal x, else P' = K ⊔ ⟨z'⟩ is normal Sylow 2-subgroup)
    have hzx : z' * x * z'⁻¹ = x ^ 2 := by
      have hmem := hz'_norm_Q3 x hxQ3
      have hx_ne1 : x ≠ 1 := by intro h; rw [h, orderOf_one] at hx_ord; omega
      rcases mem_prime_three_subgroup hQ3 hxQ3 hx_ord _ hmem with h1 | h_fix | h_sq
      · exfalso
        have h1' := mul_inv_eq_iff_eq_mul.mp h1
        rw [one_mul] at h1'
        have : z' * x = z' * 1 := by rw [mul_one]; exact h1'
        exact hx_ne1 (mul_left_cancel this)
      · exfalso
        -- If z' * x * z'⁻¹ = x, then P' = K ∪ z' K is a normal subgroup of G of order 2^a
        let P' : Subgroup G :=
          { carrier := {g : G | g ∈ K ∨ z'⁻¹ * g ∈ K}
            one_mem' := Or.inl K.one_mem
            mul_mem' := by
              rintro g₁ g₂ (h1 | h1) (h2 | h2)
              · exact Or.inl (K.mul_mem h1 h2)
              · right
                have heq : z'⁻¹ * (g₁ * g₂) = (z'⁻¹ * g₁ * z') * (z'⁻¹ * g₂) := by group
                rw [heq]; exact K.mul_mem (by simpa using hKn.conj_mem g₁ h1 z'⁻¹) h2
              · right
                have heq : z'⁻¹ * (g₁ * g₂) = (z'⁻¹ * g₁) * g₂ := by group
                rw [heq]; exact K.mul_mem h1 h2
              · left
                have heq : g₁ * g₂ = z' ^ 2 * (z'⁻¹ * (z'⁻¹ * g₁) * z') * (z'⁻¹ * g₂) := by
                  rw [sq]; group
                rw [heq]
                exact K.mul_mem (K.mul_mem hz'_sq_K (by simpa using hKn.conj_mem _ h1 z'⁻¹)) h2
            inv_mem' := by
              rintro g₁ (h1 | h1)
              · exact Or.inl (K.inv_mem h1)
              · right
                have heq : z'⁻¹ * g₁⁻¹ = (z' ^ 2)⁻¹ * (z' * (z'⁻¹ * g₁)⁻¹ * z'⁻¹) := by
                  rw [sq]; group
                rw [heq]
                exact K.mul_mem (K.inv_mem hz'_sq_K) (hKn.conj_mem _ (K.inv_mem h1) z') }
        have hG_decomp : ∀ g : G, g ∈ M ∨ z'⁻¹ * g ∈ M := by
          intro g
          obtain ⟨a₀, ha₀⟩ := Subgroup.index_eq_two_iff.mp hM_idx
          by_cases hg : g ∈ M
          · exact Or.inl hg
          · right
            have hza : z' * a₀ ∈ M := by
              rcases ha₀ z' with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hz'_not
            have hga : g * a₀ ∈ M := by
              rcases ha₀ g with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h hg
            have hgz : g * z'⁻¹ ∈ M := by
              have heq : g * z'⁻¹ = (g * a₀) * (z' * a₀)⁻¹ := by
                simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
              rw [heq]; exact M.mul_mem hga (M.inv_mem hza)
            have heq2 : z'⁻¹ * g = z'⁻¹ * (g * z'⁻¹) * (z'⁻¹)⁻¹ := by
              simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
            rw [heq2]; exact hMn.conj_mem _ hgz z'⁻¹
        have hP'_norm : P'.Normal := ⟨fun p hp g => by
          have hx_norm_P' : ∀ n : ℕ, ∀ u ∈ P', x ^ n * u * (x ^ n)⁻¹ ∈ P' := by
            intro n; induction n with
            | zero => intro u hu; simpa using hu
            | succ n ih =>
              intro u hu
              have heq : x ^ (n + 1) * u * (x ^ (n + 1))⁻¹ = x * (x ^ n * u * (x ^ n)⁻¹) * x⁻¹ := by
                rw [pow_succ']; group
              rw [heq]
              rcases ih u hu with hk | hzk
              · exact Or.inl (hKn.conj_mem _ hk x)
              · right
                have hcomm_zx : z'⁻¹ * x = x * z'⁻¹ := by
                  have h1 : z' * x = x * z' := mul_inv_eq_iff_eq_mul.mp h_fix
                  calc z'⁻¹ * x = z'⁻¹ * (x * z') * z'⁻¹ := by group
                    _ = z'⁻¹ * (z' * x) * z'⁻¹ := by rw [← h1]
                    _ = x * z'⁻¹ := by group
                have heq2 : z'⁻¹ * (x * (x ^ n * u * (x ^ n)⁻¹) * x⁻¹) =
                    x * (z'⁻¹ * (x ^ n * u * (x ^ n)⁻¹)) * x⁻¹ := by
                  calc z'⁻¹ * (x * (x ^ n * u * (x ^ n)⁻¹) * x⁻¹)
                      = (z'⁻¹ * x) * (x ^ n * u * (x ^ n)⁻¹) * x⁻¹ := by group
                    _ = (x * z'⁻¹) * (x ^ n * u * (x ^ n)⁻¹) * x⁻¹ := by rw [hcomm_zx]
                    _ = x * (z'⁻¹ * (x ^ n * u * (x ^ n)⁻¹)) * x⁻¹ := by group
                rw [heq2]; exact hKn.conj_mem _ hzk x
          have hM_norm_P' : ∀ m ∈ M, ∀ u ∈ P', m * u * m⁻¹ ∈ P' := by
            intro m hm u hu
            obtain ⟨j, k, rfl⟩ := hM_decomp m hm
            have hkP' : k.1 ∈ P' := Or.inl k.2
            have hku : k.1 * u * k.1⁻¹ ∈ P' :=
              P'.mul_mem (P'.mul_mem hkP' hu) (P'.inv_mem hkP')
            have heq : (x ^ j.val * k.1) * u * (x ^ j.val * k.1)⁻¹ =
                x ^ j.val * (k.1 * u * k.1⁻¹) * (x ^ j.val)⁻¹ := by group
            rw [heq]; exact hx_norm_P' j.val _ hku
          have hz'_mem_P' : z' ∈ P' := Or.inr (by simp [K.one_mem])
          rcases hG_decomp g with hgM | hzgM
          · exact hM_norm_P' g hgM p hp
          · have h1 := hM_norm_P' (z'⁻¹ * g) hzgM p hp
            have heq : g * p * g⁻¹ = z' * ((z'⁻¹ * g) * p * (z'⁻¹ * g)⁻¹) * z'⁻¹ := by group
            rw [heq]
            exact P'.mul_mem (P'.mul_mem hz'_mem_P' h1) (P'.inv_mem hz'_mem_P')⟩
        have hP'_card : Nat.card P' = 2 ^ a := by
          let fP' : Bool × K → P' := fun bk =>
            if bk.1 then ⟨bk.2.1, Or.inl bk.2.2⟩
            else ⟨z' * bk.2.1, Or.inr (by simpa using bk.2.2)⟩
          have hz'_not_K : z' ∉ K := fun hzK => hz'_not (hKM hzK)
          have hfP'_inj : Function.Injective fP' := by
            intro ⟨b₁, k₁⟩ ⟨b₂, k₂⟩ heq
            have hval := congrArg Subtype.val heq
            cases b₁ <;> cases b₂ <;> dsimp only [fP', ite_true, Bool.false_eq_true, ite_false] at hval
            · exact Prod.ext rfl (Subtype.ext (mul_left_cancel hval))
            · exfalso; apply hz'_not_K
              have : z' = k₂.1 * k₁.1⁻¹ := eq_mul_inv_of_mul_eq hval
              rw [this]; exact K.mul_mem k₂.2 (K.inv_mem k₁.2)
            · exfalso; apply hz'_not_K
              have : z' = k₁.1 * k₂.1⁻¹ := eq_mul_inv_of_mul_eq hval.symm
              rw [this]; exact K.mul_mem k₁.2 (K.inv_mem k₂.2)
            · exact Prod.ext rfl (Subtype.ext hval)
          have hfP'_surj : Function.Surjective fP' := by
            rintro ⟨g, hgK | hzgK⟩
            · exact ⟨(true, ⟨g, hgK⟩), rfl⟩
            · refine ⟨(false, ⟨z'⁻¹ * g, hzgK⟩), ?_⟩
              apply Subtype.ext; dsimp only [fP']; simp
          have hcard_bool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; decide
          rw [← Nat.card_congr (Equiv.ofBijective fP' ⟨hfP'_inj, hfP'_surj⟩),
            Nat.card_prod, hcard_bool, hKe, ← pow_succ', show a - 1 + 1 = a by omega]
        letI : P'.Normal := hP'_norm
        have hP'_le_K : P' ≤ K :=
          Subgroup.normal_le_normalCore.mpr ((IsPGroup.of_card hP'_card).le_sylow_of_normal P)
        have hdvd_card : Nat.card P' ∣ Nat.card K := Subgroup.card_dvd_of_le hP'_le_K
        rw [hP'_card, hKe] at hdvd_card
        have hle_pow := Nat.le_of_dvd (by positivity) hdvd_card
        have hlt_pow : 2 ^ (a - 1) < 2 ^ a := Nat.pow_lt_pow_right (by decide) (by omega)
        omega
      · exact h_sq
    let β : MulAut K := conjK z'
    have hβα : β * α * β⁻¹ = α ^ 2 := by
      dsimp only [α, β]
      rw [← map_inv, ← map_mul, ← map_mul, hzx, map_pow]
    have hβ2_quot : ∀ k : K, (QuotientGroup.mk ((β ^ 2) k) : K ⧸ frattini K) = QuotientGroup.mk k := by
      intro k
      obtain ⟨_, _, hKcomm⟩ := frattini_quot_sq_comm hKe
      have hsq_eq : ((β ^ 2) k : K) = (⟨z' ^ 2, hz'_sq_K⟩ : K) * k * (⟨z' ^ 2, hz'_sq_K⟩ : K)⁻¹ := by
        dsimp only [β]; rw [← map_pow]; rfl
      apply Eq.symm; apply QuotientGroup.eq.mpr
      have hmem := hKcomm k⁻¹ ⟨z' ^ 2, hz'_sq_K⟩
      have heq : k⁻¹ * (β ^ 2) k = k⁻¹ * ⟨z' ^ 2, hz'_sq_K⟩ * (k⁻¹)⁻¹ * (⟨z' ^ 2, hz'_sq_K⟩)⁻¹ := by
        rw [hsq_eq]; simp only [inv_inv, mul_assoc]
      rwa [heq]
    have hα_ne1 : α ≠ 1 := by
      intro h1
      have hcomm_x : ∀ k : K, x * k.1 * x⁻¹ = k.1 := fun k =>
        congrArg Subtype.val (MulEquiv.congr_fun h1 k)
      have hG_decomp : ∀ g : G, g ∈ M ∨ z'⁻¹ * g ∈ M := by
        intro g
        obtain ⟨a₀, ha₀⟩ := Subgroup.index_eq_two_iff.mp hM_idx
        by_cases hg : g ∈ M
        · exact Or.inl hg
        · right
          have hza : z' * a₀ ∈ M := (ha₀ z').elim And.left (fun h => absurd h.1 hz'_not)
          have hga : g * a₀ ∈ M := (ha₀ g).elim And.left (fun h => absurd h.1 hg)
          have hgz : g * z'⁻¹ ∈ M := by
            have heq : g * z'⁻¹ = (g * a₀) * (z' * a₀)⁻¹ := by
              simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
            rw [heq]; exact M.mul_mem hga (M.inv_mem hza)
          have heq2 : z'⁻¹ * g = z'⁻¹ * (g * z'⁻¹) * (z'⁻¹)⁻¹ := by
            simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
          rw [heq2]; exact hMn.conj_mem _ hgz z'⁻¹
      have hM_norm_Q3 : ∀ m ∈ M, ∀ q ∈ Q₃.toSubgroup, m * q * m⁻¹ ∈ Q₃.toSubgroup := by
        intro m hm q hq
        rw [hQ3_eq] at hq ⊢
        obtain ⟨j, k, rfl⟩ := hM_decomp m hm
        obtain ⟨n_z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hq
        have hkx : k.1 * x * k.1⁻¹ = x := by
          rw [← mul_inv_eq_iff_eq_mul.mp (hcomm_x k), mul_assoc, mul_inv_cancel, mul_one]
        have hconj_m : (x ^ j.val * k.1) * x ^ n_z * (x ^ j.val * k.1)⁻¹ = x ^ n_z := by
          calc (x ^ j.val * k.1) * x ^ n_z * (x ^ j.val * k.1)⁻¹
              = x ^ j.val * (MulAut.conj k.1 (x ^ n_z)) * (x ^ j.val)⁻¹ := by
                simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]
            _ = x ^ j.val * (MulAut.conj k.1 x) ^ n_z * (x ^ j.val)⁻¹ := by rw [map_zpow]
            _ = x ^ j.val * x ^ n_z * (x ^ j.val)⁻¹ := by rw [show MulAut.conj k.1 x = x from hkx]
            _ = (MulAut.conj (x ^ j.val) x) ^ n_z := by rw [← map_zpow]; rfl
            _ = x ^ n_z := by
                rw [show MulAut.conj (x ^ j.val) x = x by
                  rw [MulAut.conj_apply, ← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]]
        rw [hconj_m]; exact Subgroup.mem_zpowers_iff.mpr ⟨n_z, rfl⟩
      apply hno3
      refine ⟨Q₃.toSubgroup, ⟨fun q hq g => ?_⟩, hQ3⟩
      rcases hG_decomp g with hgM | hzgM
      · exact hM_norm_Q3 g hgM q hq
      · have h1 := hM_norm_Q3 (z'⁻¹ * g) hzgM q hq
        have heq : g * q * g⁻¹ = z' * ((z'⁻¹ * g) * q * (z'⁻¹ * g)⁻¹) * z'⁻¹ := by
          simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
        rw [heq]; exact hz'_norm_Q3 _ h1
    obtain ⟨H₀, k₀, hH₀_norm, hH₀_card, hH₀_α, hH₀_β, hk₀_not, hαk₀_not, hdiff_not⟩ :=
      exists_klein_quotient_c1 hKe (by omega) α β hα_ne1 hα3 hβα hβ2_quot
    let H : Subgroup G := H₀.map K.subtype
    have hM_norm_H : ∀ m ∈ M, ∀ h ∈ H, m * h * m⁻¹ ∈ H := by
      intro m hm h hh
      obtain ⟨h_k, hh_k, rfl⟩ := hh
      obtain ⟨j, k, rfl⟩ := hM_decomp m hm
      have h1 : k * h_k * k⁻¹ ∈ H₀ := hH₀_norm.conj_mem h_k hh_k k
      have h2 : ∀ n : ℕ, (α ^ n) (k * h_k * k⁻¹) ∈ H₀ := by
        intro n; induction n with
        | zero => simpa using h1
        | succ n ih => rw [pow_succ', MulAut.mul_apply]; exact hH₀_α _ ih
      refine ⟨(α ^ j.val) (k * h_k * k⁻¹), h2 j.val, ?_⟩
      have hcoe : ∀ (n : ℕ) (u : K), ((α ^ n) u).1 = x ^ n * u.1 * (x ^ n)⁻¹ := by
        intro n; induction n with
        | zero => intro u; simp
        | succ n ih =>
          intro u; rw [pow_succ', MulAut.mul_apply]
          change x * ((α ^ n) u).1 * x⁻¹ = x ^ (n + 1) * u.1 * (x ^ (n + 1))⁻¹
          rw [ih u, pow_succ']
          simp only [mul_inv_rev, mul_assoc]
      change ((α ^ j.val) (k * h_k * k⁻¹)).1 = (x ^ j.val * k.1) * h_k.1 * (x ^ j.val * k.1)⁻¹
      rw [hcoe]; simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, mul_assoc]
    have hH_norm : H.Normal := ⟨fun h hh g => by
      obtain ⟨a₀, ha₀⟩ := Subgroup.index_eq_two_iff.mp hM_idx
      by_cases hg : g ∈ M
      · exact hM_norm_H g hg h hh
      · have hza : z' * a₀ ∈ M := (ha₀ z').elim And.left (fun h => absurd h.1 hz'_not)
        have hga : g * a₀ ∈ M := (ha₀ g).elim And.left (fun h => absurd h.1 hg)
        have hzgM : z'⁻¹ * g ∈ M := by
          have hgz : g * z'⁻¹ ∈ M := by
            have heq : g * z'⁻¹ = (g * a₀) * (z' * a₀)⁻¹ := by
              simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
            rw [heq]; exact M.mul_mem hga (M.inv_mem hza)
          have heq2 : z'⁻¹ * g = z'⁻¹ * (g * z'⁻¹) * (z'⁻¹)⁻¹ := by
            simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
          rw [heq2]; exact hMn.conj_mem _ hgz z'⁻¹
        obtain ⟨h_m, hh_m, heq_m⟩ := hM_norm_H (z'⁻¹ * g) hzgM h hh
        refine ⟨β h_m, hH₀_β h_m hh_m, ?_⟩
        have heq_m' : h_m.1 = z'⁻¹ * g * h * (z'⁻¹ * g)⁻¹ := heq_m
        change z' * h_m.1 * z'⁻¹ = g * h * g⁻¹
        rw [heq_m']
        simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]⟩
    letI : H.Normal := hH_norm
    have hH_card : Nat.card H = 2 ^ (a - 3) := by
      have heq_card : Nat.card H = Nat.card H₀ :=
        Nat.card_congr (H₀.equivMapOfInjective K.subtype Subtype.val_injective).symm.toEquiv
      rw [heq_card, hH₀_card, show a - 1 - 2 = a - 3 by omega]
    have hQH_card : Nat.card (G ⧸ H) = 2 ^ 3 * 3 := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup H
      rw [hG, hH_card] at hmul
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (a - 3) by positivity)
      rw [← hmul, show 2 ^ 3 * 3 * 2 ^ (a - 3) = (2 ^ 3 * 2 ^ (a - 3)) * 3 by ring,
        ← pow_add, show 3 + (a - 3) = a by omega]
    let u : G ⧸ H := QuotientGroup.mk x
    let v : G ⧸ H := QuotientGroup.mk k₀.1
    let w : G ⧸ H := QuotientGroup.mk z'
    let gen : Fin 3 → G ⧸ H := ![u, v, w]
    refine ⟨H, hH_norm, hH_card, hQH_card, gen, ?_, ?_⟩
    · let W := Subgroup.closure (Set.range gen)
      have huW : u ∈ W := Subgroup.subset_closure ⟨0, rfl⟩
      have hvW : v ∈ W := Subgroup.subset_closure ⟨1, rfl⟩
      have hwW : w ∈ W := Subgroup.subset_closure ⟨2, rfl⟩
      let KH : Subgroup (G ⧸ H) := ((QuotientGroup.mk' H).comp K.subtype).range
      have hKH_card : Nat.card KH = 4 := by
        let fKH : K →* KH := ((QuotientGroup.mk' H).comp K.subtype).rangeRestrict
        have hfKH_ker : fKH.ker = H₀ := by
          ext k
          change fKH k = 1 ↔ k ∈ H₀
          rw [Subtype.ext_iff]
          change (QuotientGroup.mk k.1 : G ⧸ H) = 1 ↔ k ∈ H₀
          rw [QuotientGroup.eq_one_iff]
          exact ⟨fun ⟨h_k, hh_k, heq⟩ => by rwa [← Subtype.ext heq], fun hk => ⟨k, hk, rfl⟩⟩
        have hfKH_surj : Function.Surjective fKH := ((QuotientGroup.mk' H).comp K.subtype).rangeRestrict_surjective
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fKH hfKH_surj).toEquiv, hfKH_ker]
        have hmulK := Subgroup.card_eq_card_quotient_mul_card_subgroup H₀
        rw [hKe, hH₀_card] at hmulK
        apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (a - 1 - 2) by positivity)
        rw [← hmulK, show 4 * 2 ^ (a - 1 - 2) = 2 ^ 2 * 2 ^ (a - 1 - 2) by ring, ← pow_add,
          show 2 + (a - 1 - 2) = a - 1 by omega]
      let WK : Subgroup KH := (W ⊓ KH).subgroupOf KH
      have hv_KH : v ∈ KH := ⟨k₀, rfl⟩
      have huv_KH : u * v * u⁻¹ ∈ KH := ⟨α k₀, by
        show QuotientGroup.mk (x * k₀.1 * x⁻¹) = u * v * u⁻¹; simp [u, v]⟩
      have hv_ne1 : v ≠ 1 := fun h1 => by
        obtain ⟨h_k, hh_k, heq⟩ := (QuotientGroup.eq_one_iff k₀.1).mp h1
        have hkeq : h_k = k₀ := Subtype.ext heq
        rw [hkeq] at hh_k; exact hk₀_not hh_k
      have huv_ne1 : u * v * u⁻¹ ≠ 1 := fun h1 => by
        have hmk : (QuotientGroup.mk (α k₀).1 : G ⧸ H) = 1 := by
          show QuotientGroup.mk (x * k₀.1 * x⁻¹) = 1
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          exact h1
        obtain ⟨h_k, hh_k, heq⟩ := (QuotientGroup.eq_one_iff (α k₀).1).mp hmk
        have hkeq : h_k = α k₀ := Subtype.ext heq
        rw [hkeq] at hh_k; exact hαk₀_not hh_k
      have hv_ne_uv : v ≠ u * v * u⁻¹ := fun heq => by
        have hmk : (QuotientGroup.mk (k₀⁻¹ * α k₀).1 : G ⧸ H) = 1 := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          show v⁻¹ * (u * v * u⁻¹) = 1; rw [← heq, inv_mul_cancel]
        obtain ⟨h_k, hh_k, heq'⟩ := (QuotientGroup.eq_one_iff (k₀⁻¹ * α k₀).1).mp hmk
        have hkeq : h_k = k₀⁻¹ * α k₀ := Subtype.ext heq'
        rw [hkeq] at hh_k; exact hdiff_not hh_k
      have hWK_gt2 : 2 < Nat.card WK := by
        let w₀ : WK := 1
        let w₁ : WK := ⟨⟨v, hv_KH⟩, ⟨hvW, hv_KH⟩⟩
        let w₂ : WK := ⟨⟨u * v * u⁻¹, huv_KH⟩, ⟨W.mul_mem (W.mul_mem huW hvW) (W.inv_mem huW), huv_KH⟩⟩
        have h01 : w₀ ≠ w₁ := fun h => hv_ne1 (congrArg (fun z : WK => z.1.1) h).symm
        have h02 : w₀ ≠ w₂ := fun h => huv_ne1 (congrArg (fun z : WK => z.1.1) h).symm
        have h12 : w₁ ≠ w₂ := fun h => hv_ne_uv (congrArg (fun z : WK => z.1.1) h)
        letI : Fintype WK := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        have hle : ({w₀, w₁, w₂} : Finset WK).card ≤ Fintype.card WK := Finset.card_le_univ _
        rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton] at hle
        omega
      have hWK_dvd4 : Nat.card WK ∣ 4 := by
        rw [← hKH_card]; exact Subgroup.card_subgroup_dvd_card WK
      have hWK_eq4 : Nat.card WK = 4 := by
        have hle4 := Nat.le_of_dvd (by decide) hWK_dvd4
        interval_cases h : Nat.card WK
        · exact absurd hWK_dvd4 (by decide)
        · rfl
      have hKH_le_W : KH ≤ W := by
        letI : Finite KH := Nat.finite_of_card_ne_zero (by omega)
        have htop_WK : WK = ⊤ := Subgroup.eq_top_of_card_eq WK (hWK_eq4.trans hKH_card.symm)
        intro q hq
        have hmem : (⟨q, hq⟩ : KH) ∈ WK := by rw [htop_WK]; trivial
        exact hmem.1
      have hM_sub_W : ∀ m ∈ M, (QuotientGroup.mk m : G ⧸ H) ∈ W := by
        intro m hm
        obtain ⟨j, k, rfl⟩ := hM_decomp m hm
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_pow]
        exact W.mul_mem (W.pow_mem huW j.val) (hKH_le_W ⟨k, rfl⟩)
      rw [eq_top_iff]
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨a₀, ha₀⟩ := Subgroup.index_eq_two_iff.mp hM_idx
      by_cases hg : g ∈ M
      · exact hM_sub_W g hg
      · have hza : z' * a₀ ∈ M := (ha₀ z').elim And.left (fun h => absurd h.1 hz'_not)
        have hga : g * a₀ ∈ M := (ha₀ g).elim And.left (fun h => absurd h.1 hg)
        have hzgM : z'⁻¹ * g ∈ M := by
          have hgz : g * z'⁻¹ ∈ M := by
            have heq : g * z'⁻¹ = (g * a₀) * (z' * a₀)⁻¹ := by
              simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
            rw [heq]; exact M.mul_mem hga (M.inv_mem hza)
          have heq2 : z'⁻¹ * g = z'⁻¹ * (g * z'⁻¹) * (z'⁻¹)⁻¹ := by
            simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one]
          rw [heq2]; exact hMn.conj_mem _ hgz z'⁻¹
        have hg_eq : g = z' * (z'⁻¹ * g) := by simp only [mul_inv_cancel_left]
        rw [hg_eq, QuotientGroup.mk_mul]
        exact W.mul_mem hwW (hM_sub_W (z'⁻¹ * g) hzgM)
    · show u ^ 3 = 1
      dsimp only [u]; rw [← QuotientGroup.mk_pow, hx3, QuotientGroup.mk_one]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4
  classical
  filter_upwards [bound_quot_two_pow_mul_three h1 h2 h3 h4 2 (by decide),
    bound_quot_two_pow_mul_three h1 h2 h3 h4 3 (by decide),
    higman_four_mul_two_pow_le h4,
    Filter.eventually_ge_atTop 4] with a hb2 hb3 hhig ha4
  let Target := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧ ¬Group.IsNilpotent G ∧ Group.IsSolvable G}
  let S1 := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧ ¬Group.IsNilpotent G ∧
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3}
  let S2 := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧
      ∃ (H : Subgroup G) (_ : H.Normal), Nat.card H = 2 ^ (a - 2) ∧ Nat.card (G ⧸ H) = 2 ^ 2 * 3 ∧
        ∃ gen : Fin (2 - 1 + 1) → G ⧸ H, Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1}
  let S3 := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3 ∧
      ∃ (H : Subgroup G) (_ : H.Normal), Nat.card H = 2 ^ (a - 3) ∧ Nat.card (G ⧸ H) = 2 ^ 3 * 3 ∧
        ∃ gen : Fin (3 - 1 + 1) → G ⧸ H, Subgroup.closure (Set.range gen) = ⊤ ∧ gen 0 ^ 3 = 1}
  have hfin_all : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * 3}).Finite := classes_finite (2 ^ a * 3)
  have hfin123 : (S1 ∪ S2 ∪ S3).Finite := hfin_all.subset (by
    rintro _ ((⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩) | ⟨G, hG, rfl⟩) <;> exact ⟨G, hG.1, rfl⟩)
  have hsub : Target ⊆ S1 ∪ S2 ∪ S3 := by
    rintro _ ⟨G, ⟨hG, hnnil, _⟩, rfl⟩
    by_cases hN3 : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hnnil, hN3⟩, rfl⟩)
    · rcases cover_no_normal_three ha4 G hG hN3 with h2a | h2b
      · exact Or.inl (Or.inr ⟨G, ⟨hG, h2a⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, h2b⟩, rfl⟩
  have hle_union : Target.ncard ≤ S1.ncard + S2.ncard + S3.ncard :=
    (Set.ncard_le_ncard hsub hfin123).trans
      ((Set.ncard_union_le (S1 ∪ S2) S3).trans (Nat.add_le_add_right (Set.ncard_union_le S1 S2) _))
  have hb1 : S1.ncard ≤ (2 ^ (a - 1) - 1) * g (2 ^ a) + 2 ^ a := bound_normal_three a (by omega)
  have hb2' : 4 * S2.ncard ≤ g (2 ^ a) := hb2
  have hb3' : 4 * S3.ncard ≤ g (2 ^ a) := hb3
  have hpow_pos : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
  have h4_mul : 4 * Target.ncard ≤ 4 * (2 ^ (a - 1) * g (2 ^ a)) := by
    calc 4 * Target.ncard
        ≤ 4 * S1.ncard + 4 * S2.ncard + 4 * S3.ncard := by linarith
      _ ≤ 4 * ((2 ^ (a - 1) - 1) * g (2 ^ a) + 2 ^ a) + g (2 ^ a) + g (2 ^ a) := by
          linarith [hb1, hb2', hb3']
      _ = 4 * (2 ^ (a - 1) - 1) * g (2 ^ a) + 4 * 2 ^ a + 2 * g (2 ^ a) := by ring
      _ ≤ 4 * (2 ^ (a - 1) - 1) * g (2 ^ a) + g (2 ^ a) + 2 * g (2 ^ a) := by linarith [hhig]
      _ ≤ 4 * (2 ^ (a - 1) - 1) * g (2 ^ a) + 4 * g (2 ^ a) := by linarith
      _ = 4 * ((2 ^ (a - 1) - 1 + 1) * g (2 ^ a)) := by ring
      _ = 4 * (2 ^ (a - 1) * g (2 ^ a)) := by rw [Nat.sub_add_cancel hpow_pos]
  exact Nat.le_of_mul_le_mul_left h4_mul (by decide : 0 < 4)

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
