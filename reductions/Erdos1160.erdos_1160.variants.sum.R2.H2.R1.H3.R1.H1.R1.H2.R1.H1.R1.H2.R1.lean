import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction Erdos1160.erdos_1160.variants.sum.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Reduces the order-three automorphism moment H2 to the three plain-moment
-- pieces H1, H2, H3 (identical to R1.H1.R1.H2.R1.H2.R1.H1.R1) by proving
-- that every finite 2-group G of order 2^b has at most 2^(2*b) conjugacy
-- classes of order-3 automorphisms (via Sylow 3-subgroups, Hall's Frattini
-- faithfulness theorem, and the 3-adic valuation of |GL_d(F_2)|).

open CategoryTheory Filter Erdos1160
open scoped commutatorElement Pointwise

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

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

theorem nonempty_mulEquiv_of_iso {X Y : FiniteGrp.{0}} (i : X ≅ Y) : Nonempty (X ≃* Y) :=
  ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso i)⟩

theorem card_out {n : ℕ} {x : Quotient (isIsomorphicSetoid FiniteGrp.{0})}
    (hx : x ∈ Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}) :
    Nat.card (Quotient.out x : FiniteGrp.{0}) = n := by
  obtain ⟨G, hG, rfl⟩ := hx
  have h : Nonempty (Quotient.out (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) G) ≅ G) :=
    Quotient.mk_out (s := isIsomorphicSetoid FiniteGrp.{0}) G
  obtain ⟨i⟩ := h
  obtain ⟨e⟩ := nonempty_mulEquiv_of_iso i
  rw [Nat.card_congr e.toEquiv]
  exact hG

theorem classes_finite (n : ℕ) :
    (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n}).Finite := by
  classical
  set S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n} with hS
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

theorem card_le_three_subtypes {U : Type*} [Finite U] (A B D : U → Prop)
    (cover : ∀ u, A u ∨ B u ∨ D u) :
    Nat.card U ≤ Nat.card {u // A u} + Nat.card {u // B u} + Nat.card {u // D u} := by
  classical
  let label (u : U) : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} :=
    if ha : A u then .inl (.inl ⟨u,ha⟩) else if hb : B u then .inl (.inr ⟨u,hb⟩)
    else .inr ⟨u,(cover u).resolve_left ha |>.resolve_left hb⟩
  let forget : ({u // A u} ⊕ {u // B u}) ⊕ {u // D u} → U :=
    Sum.elim (Sum.elim Subtype.val Subtype.val) Subtype.val
  have hf : Function.LeftInverse forget label := by
    intro u
    dsimp [label]
    split_ifs <;> rfl
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective label hf.injective

theorem total_moment (h1 : H1) (h2 : H2) (h3 : H3) : ∀ t : ℕ, ∃ C : ℕ, ∀ b : ℕ,
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^b}), (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) ^ 27
      * 2^(9*b^2) ≤ 2^(2*b^3+6*t*b^2+C*(b+1)) := by
  classical
  intro t
  obtain ⟨C₁,h₁⟩ := h1 t
  obtain ⟨C₂,h₂⟩ := h2 t
  obtain ⟨C₃,h₃⟩ := h3 t
  let C := max (max C₁ C₂) C₃
  refine ⟨C+54, fun b => ?_⟩
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2^b}
  let G (x : X) : FiniteGrp.{0} := x.property.choose
  let U := (x : X) × (Fin t → MulAut (G x))
  let strip (u : U) := let d := Nat.log 2 (frattini (G u.1)).index
    1000*(2*b-3*d) ≤ 2*d ∧ 1000*(3*d-2*b) ≤ 2*d
  let F (x : X) := Subgroup.closure (Set.range fun v : G x => v*v)
  let K (x : X) := Subgroup.closure (Set.range (fun v : F x => v.val*v.val) ∪
    Set.range (fun z : F x × G x => ⁅z.1.val,z.2⁆))
  let w (u : U) := 2^(192*((t+1)*1000)) * Nat.card (K u.1)
  let A (u : U) := strip u ∧ K u.1 = ⊥
  let B (u : U) := strip u ∧ K u.1 ≠ ⊥ ∧ w u ≤ Nat.card (F u.1)
  let D (u : U) := ¬strip u ∨ Nat.card (F u.1) < w u
  let W := 2^(2*b^3+6*t*b^2+C*(b+1))
  let I₁ := Nat.card {u : U // A u}
  let I₂ := Nat.card {u : U // B u}
  let I₃ := Nat.card {u : U // D u}
  let M := max (max I₁ I₂) I₃
  letI : Finite X := classes_finite (2^b) |>.to_subtype
  letI (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
    Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
  have cover : Nat.card U ≤ 4*M := by
    have bound := card_le_three_subtypes A B D (by
      intro u
      dsimp only [A,B,D]
      by_cases hs : strip u
      · by_cases hk : K u.1 = ⊥
        · exact .inl ⟨hs,hk⟩
        · by_cases hw : w u ≤ Nat.card (F u.1)
          · exact .inr (.inl ⟨hs,hk,hw⟩)
          · exact .inr (.inr (.inr (Nat.lt_of_not_ge hw)))
      · exact .inr (.inr (.inl hs)))
    change Nat.card U ≤ I₁ + I₂ + I₃ at bound
    dsimp only [M]; omega
  have raise (L : ℕ) (hl : L ≤ C) : 2^(2*b^3+6*t*b^2+L*(b+1)) ≤ W :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  have cap : M^27 * 2^(9*b^2) ≤ W := by
    have ha : I₁^27 * 2^(9*b^2) ≤ W := (h₁ b).trans (raise _ ((le_max_left ..).trans (le_max_left ..)))
    have hb : I₂^27 * 2^(9*b^2) ≤ W := (h₂ b).trans (raise _ ((le_max_right ..).trans (le_max_left ..)))
    have hd : I₃^27 * 2^(9*b^2) ≤ W := (h₃ b).trans (raise _ (le_max_right ..))
    have hf : M=I₁ ∨ M=I₂ ∨ M=I₃ := by dsimp only [M]; omega
    rcases hf with e|e|e <;> rw [e] <;> assumption
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left cover 27)).trans
  rw [mul_pow,show (4:ℕ)^27=2^54 by decide, Nat.mul_assoc]
  apply (Nat.mul_le_mul_left (2^54) cap).trans
  dsimp only [W]
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le b])

theorem moment_out_eq (t b : ℕ) :
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}),
      (Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0}))) =
    Nat.card (Σ x : (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = 2^b}), (Fin t → MulAut (x.property.choose : FiniteGrp.{0}))) := by
  apply Nat.card_congr
  refine Equiv.sigmaCongrRight fun x => Equiv.arrowCongr (Equiv.refl _) ?_
  have hx : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (Quotient.out x.1 : FiniteGrp.{0}) =
      Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (x.property.choose : FiniteGrp.{0}) :=
    (Quotient.out_eq _).trans x.property.choose_spec.2.symm
  exact (MulAut.congr (Classical.choice
    (nonempty_mulEquiv_of_iso (Classical.choice (Quotient.exact hx))))).toEquiv

/-! ## Sylow-Frattini bound on conjugacy classes of order-3 automorphisms -/

/-- A map of order dividing 3 on a finite set of cardinality not divisible by 3 has a fixed point. -/
lemma exists_fixed_of_iterate_three {S : Type*} [Finite S] (f : S → S)
    (hf : ∀ x, f (f (f x)) = x) (hcard : ¬ 3 ∣ Nat.card S) :
    ∃ x, f x = x := by
  classical
  by_contra hno
  push_neg at hno
  have hne2 : ∀ x, f (f x) ≠ x := by
    intro x h
    have := congrArg f h
    rw [hf x] at this
    exact hno x this.symm
  have hne12 : ∀ x, f (f x) ≠ f x := by
    intro x h
    have := congrArg f h
    rw [hf x] at this
    exact hne2 x this.symm
  let r : Setoid S :=
    { r := fun x y => y = x ∨ y = f x ∨ y = f (f x)
      iseqv :=
        { refl := fun x => Or.inl rfl
          symm := by
            intro x y h
            rcases h with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (hf x).symm)
            · exact Or.inr (Or.inl (hf x).symm)
          trans := by
            intro x y z h1 h2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (hf x)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (hf x)
            · exact Or.inr (Or.inl (congrArg f (hf x))) } }
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype (Quotient r) := Quotient.fintype r
  have hfiber : ∀ q : Quotient r, Nat.card {x : S // Quotient.mk r x = q} = 3 := by
    intro q
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    let g : Fin 3 → {x : S // Quotient.mk r x = Quotient.mk r x₀} := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨x₀, rfl⟩
      | ⟨1, _⟩ => ⟨f x₀, Quotient.sound (Or.inr (Or.inr (hf x₀).symm))⟩
      | ⟨2, _⟩ => ⟨f (f x₀), Quotient.sound (Or.inr (Or.inl (hf x₀).symm))⟩
    have hbij : Function.Bijective g := by
      constructor
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp only [g, Subtype.mk.injEq] at hij ⊢
        · exact absurd hij.symm (hno x₀)
        · exact absurd hij.symm (hne2 x₀)
        · exact absurd hij (hno x₀)
        · exact absurd hij.symm (hne12 x₀)
        · exact absurd hij (hne2 x₀)
        · exact absurd hij (hne12 x₀)
      · rintro ⟨y, hy⟩
        have hrel : r.r x₀ y := Quotient.exact hy.symm
        rcases hrel with rfl | rfl | rfl
        · exact ⟨⟨0, by decide⟩, rfl⟩
        · exact ⟨⟨1, by decide⟩, rfl⟩
        · exact ⟨⟨2, by decide⟩, rfl⟩
    rw [← Nat.card_fin 3]
    exact (Nat.card_congr (Equiv.ofBijective g hbij)).symm
  have htot : Nat.card S = 3 * Nat.card (Quotient r) := by
    have heq : S ≃ Σ q : Quotient r, {x : S // Quotient.mk r x = q} :=
      (Equiv.sigmaFiberEquiv (Quotient.mk r)).symm
    rw [Nat.card_congr heq, Nat.card_sigma]
    simp only [hfiber, Finset.sum_const, smul_eq_mul, Finset.card_univ,
      Nat.card_eq_fintype_card, mul_comm]
  exact hcard ⟨Nat.card (Quotient r), htot⟩

/-- Every automorphism of a finite 2-group of order dividing 3 that acts trivially on the
Frattini quotient is the identity (Hall's theorem, elementary case). -/
lemma frattini_aut_trivial_of_order_three {G : Type*} [Group G] [Finite G] {b : ℕ}
    (hG : Nat.card G = 2 ^ b) (α : MulAut G) (hα3 : α ^ 3 = 1)
    (hquot : ∀ g : G, (QuotientGroup.mk (α g) : G ⧸ frattini G) = QuotientGroup.mk g) :
    α = 1 := by
  have hchar : ∀ y ∈ frattini G, α y ∈ frattini G := by
    intro y hy
    have hmap : (frattini G).map α.toMonoidHom = frattini G :=
      (Subgroup.map_equiv_eq_comap_symm α (frattini G)).trans
        ((frattini_characteristic (G := G)).fixed α.symm)
    rw [← hmap]
    exact ⟨y, hy, rfl⟩
  let H : Subgroup G :=
    { carrier := {x : G | α x = x}
      mul_mem' := fun {x y} hx hy => by simp only [Set.mem_setOf_eq] at hx hy ⊢; rw [map_mul, hx, hy]
      one_mem' := by simp only [Set.mem_setOf_eq, map_one]
      inv_mem' := fun {x} hx => by simp only [Set.mem_setOf_eq] at hx ⊢; rw [map_inv, hx] }
  have hsup : H ⊔ frattini G = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hcos : g⁻¹ * α g ∈ frattini G := by
      have h := QuotientGroup.eq.mp (hquot g).symm
      simpa using h
    let f : frattini G → frattini G := fun y =>
      ⟨g⁻¹ * α (g * y.1), by
        rw [map_mul, ← mul_assoc]
        exact (frattini G).mul_mem hcos (hchar y.1 y.2)⟩
    have hf3 : ∀ y : frattini G, f (f (f y)) = y := by
      intro y
      apply Subtype.ext
      have h1 : g * (f y).1 = α (g * y.1) := by simp [f]
      have h2 : g * (f (f y)).1 = α (α (g * y.1)) := by simp [f]
      have h3 : g * (f (f (f y))).1 = α (α (α (g * y.1))) := by simp [f]
      have hpow : α (α (α (g * y.1))) = (α ^ 3) (g * y.1) := by
        simp [pow_succ, MulAut.mul_apply]
      rw [hpow, hα3, MulAut.one_apply] at h3
      exact mul_left_cancel h3
    have hndvd : ¬ 3 ∣ Nat.card (frattini G) := by
      intro hdvd
      have hsub : Nat.card (frattini G) ∣ 2 ^ b := by
        rw [← hG]; exact Subgroup.card_subgroup_dvd_card (frattini G)
      have h32 : 3 ∣ 2 ^ b := hdvd.trans hsub
      have h3p : Nat.Prime 3 := by decide
      have : 3 ∣ 2 := h3p.dvd_of_dvd_pow h32
      omega
    obtain ⟨y, hy⟩ := exists_fixed_of_iterate_three f hf3 hndvd
    have hfix : α (g * y.1) = g * y.1 := by
      have := congrArg Subtype.val hy
      dsimp only [f] at this
      exact (inv_mul_eq_iff_eq_mul.mp this)
    have hg : g = (g * y.1) * y.1⁻¹ := by group
    rw [hg]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hfix)
      (Subgroup.mem_sup_right ((frattini G).inv_mem y.2))
  have hHtop : H = ⊤ := frattini_nongenerating hsup
  ext g
  have : g ∈ H := hHtop ▸ Subgroup.mem_top g
  exact this

/-- Exact 3-adic valuation of `4^j - 1` for `j ≥ 1`. -/
lemma padicValNat_four_pow_sub_one : ∀ j : ℕ, 1 ≤ j →
    padicValNat 3 (4 ^ j - 1) = 1 + padicValNat 3 j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have h4mod3 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k hk => rw [pow_succ, Nat.mul_mod, hk]
    have h4mod9 : ∀ k : ℕ, 4 ^ k % 9 = 1 ∨ 4 ^ k % 9 = 4 ∨ 4 ^ k % 9 = 7 := by
      intro k; induction k with
      | zero => left; rfl
      | succ k hk =>
        rw [pow_succ, Nat.mul_mod]
        rcases hk with h | h | h <;> rw [h] <;> decide
    have h4pos : ∀ k : ℕ, 1 ≤ 4 ^ k := fun k => Nat.one_le_pow k 4 (by decide)
    by_cases h3j : 3 ∣ j
    · obtain ⟨m, rfl⟩ := h3j
      have hm1 : 1 ≤ m := by omega
      have hmlt : m < 3 * m := by omega
      have hfac : 4 ^ (3 * m) - 1 = (4 ^ m - 1) * (4 ^ (2 * m) + 4 ^ m + 1) := by
        have h1 : 4 ^ (3 * m) = (4 ^ m) ^ 3 := by rw [← pow_mul, Nat.mul_comm]
        have h2 : 4 ^ (2 * m) = (4 ^ m) ^ 2 := by rw [← pow_mul, Nat.mul_comm]
        rw [h1, h2]
        zify [h4pos m, Nat.one_le_pow 3 (4 ^ m) (h4pos m)]
        ring
      have hne1 : 4 ^ m - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) hm1
        omega
      have hne2 : 4 ^ (2 * m) + 4 ^ m + 1 ≠ 0 := by positivity
      have hval2 : padicValNat 3 (4 ^ (2 * m) + 4 ^ m + 1) = 1 := by
        have hmod9 : (4 ^ (2 * m) + 4 ^ m + 1) % 9 = 3 := by
          have hsq : 4 ^ (2 * m) = 4 ^ m * 4 ^ m := by rw [two_mul, pow_add]
          have hmul : (4 ^ m * 4 ^ m) % 9 = ((4 ^ m % 9) * (4 ^ m % 9)) % 9 := Nat.mul_mod _ _ 9
          rcases h4mod9 m with h | h | h
          · rw [h] at hmul; rw [hsq]; omega
          · rw [h] at hmul; rw [hsq]; omega
          · rw [h] at hmul; rw [hsq]; omega
        have hd3 : 3 ∣ 4 ^ (2 * m) + 4 ^ m + 1 := by omega
        have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ (2 * m) + 4 ^ m + 1 := by omega
        have hge : 1 ≤ padicValNat 3 (4 ^ (2 * m) + 4 ^ m + 1) :=
          one_le_padicValNat_of_dvd hne2 hd3
        have hlt : padicValNat 3 (4 ^ (2 * m) + 4 ^ m + 1) < 2 := by
          by_contra h
          push Not at h
          exact hnd9 ((Nat.pow_dvd_pow 3 h).trans pow_padicValNat_dvd)
        omega
      rw [hfac, padicValNat.mul hne1 hne2, hval2, ih m hmlt hm1,
        padicValNat.mul (by decide : (3 : ℕ) ≠ 0) (by omega : m ≠ 0),
        padicValNat.self (by decide : 1 < 3)]
      omega
    · have hvj : padicValNat 3 j = 0 := padicValNat.eq_zero_of_not_dvd h3j
      have h4j_ne : 4 ^ j - 1 ≠ 0 := by
        have : 4 ^ 1 ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hj
        omega
      have hd3 : 3 ∣ 4 ^ j - 1 := by
        have := h4mod3 j
        have := h4pos j
        omega
      have h4per : ∀ k : ℕ, 4 ^ (k + 3) % 9 = 4 ^ k % 9 := by
        intro k
        rw [pow_add, Nat.mul_mod]
        have : 4 ^ 3 % 9 = 1 := by decide
        rw [this, mul_one, Nat.mod_mod]
      have h4mod9_step : ∀ k : ℕ, 4 ^ k % 9 = 4 ^ (k % 3) % 9 := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          by_cases hk : k < 3
          · rw [Nat.mod_eq_of_lt hk]
          · have hsub : k = (k - 3) + 3 := by omega
            have hmod : (k - 3) % 3 = k % 3 := by omega
            calc 4 ^ k % 9 = 4 ^ ((k - 3) + 3) % 9 := by rw [← hsub]
              _ = 4 ^ (k - 3) % 9 := h4per (k - 3)
              _ = 4 ^ ((k - 3) % 3) % 9 := ihk (k - 3) (by omega)
              _ = 4 ^ (k % 3) % 9 := by rw [hmod]
      have hnd9 : ¬ 3 ^ 2 ∣ 4 ^ j - 1 := by
        have hm := h4mod9_step j
        have hjm : j % 3 = 1 ∨ j % 3 = 2 := by omega
        have h4ge : 1 ≤ 4 ^ j := h4pos j
        rcases hjm with h1 | h2
        · rw [h1] at hm; norm_num at hm; omega
        · rw [h2] at hm; norm_num at hm; omega
      have hge : 1 ≤ padicValNat 3 (4 ^ j - 1) := one_le_padicValNat_of_dvd h4j_ne hd3
      have hlt : padicValNat 3 (4 ^ j - 1) < 2 := by
        by_contra h
        push Not at h
        exact hnd9 ((Nat.pow_dvd_pow 3 h).trans pow_padicValNat_dvd)
      omega

/-- The 3-adic valuation of a finite product of positive naturals is the sum of valuations. -/
lemma padicValNat_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat 3 (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat 3 (f i) := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- The 3-adic valuation of `n!` is at most `n`. -/
lemma padicValNat_factorial_le (n : ℕ) : padicValNat 3 (n.factorial) ≤ n := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h2 : ∀ k : ℕ, 2 * padicValNat 3 (k.factorial) ≤ k := by
    intro k
    have hlt : Nat.log 3 k < k + 1 := (Nat.log_le_self 3 k).trans_lt (Nat.lt_succ_self k)
    have hleg := padicValNat_factorial (p := 3) (n := k) (b := k + 1) hlt
    have hsum : 2 * ∑ i ∈ Finset.Ico 1 (k + 1), k / 3 ^ i ≤ k := by
      have hgeo : ∀ m : ℕ, 2 * ∑ i ∈ Finset.Ico 1 (m + 1), k / 3 ^ i ≤
          k - k / 3 ^ m := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
          have hdiv : 3 * (k / 3 ^ (m + 1)) ≤ k / 3 ^ m := by
            rw [pow_succ, ← Nat.div_div_eq_div_mul]
            exact Nat.mul_div_le _ 3
          have hle1 : k / 3 ^ m ≤ k := Nat.div_le_self k _
          have hle2 : k / 3 ^ (m + 1) ≤ k := Nat.div_le_self k _
          omega
      exact (hgeo k).trans (Nat.sub_le k _)
    rw [hleg]
    exact hsum
  have := h2 n
  omega

/-- The 3-adic valuation of `|GL_d(ZMod 2)| = ∏ i : Fin d, (2^d - 2^i)` is at most `d`. -/
lemma padicValNat_gl_card_le (d : ℕ) :
    padicValNat 3 (∏ i : Fin d, (2 ^ d - 2 ^ (i : ℕ))) ≤ d := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : ∀ i : Fin d, 2 ^ d - 2 ^ (i : ℕ) ≠ 0 := by
    intro i
    have : 2 ^ (i : ℕ) < 2 ^ d := Nat.pow_lt_pow_right (by decide) i.2
    omega
  rw [padicValNat_prod _ _ (fun i _ => hne i)]
  have hterm : ∀ i : Fin d,
      padicValNat 3 (2 ^ d - 2 ^ (i : ℕ)) = padicValNat 3 (2 ^ (d - (i : ℕ)) - 1) := by
    intro i
    have hfac : 2 ^ d - 2 ^ (i : ℕ) = 2 ^ (i : ℕ) * (2 ^ (d - (i : ℕ)) - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le i.2.le]
    have hpos : 2 ^ (d - (i : ℕ)) - 1 ≠ 0 := by
      have : 1 < 2 ^ (d - (i : ℕ)) := Nat.one_lt_pow (by omega) (by decide)
      omega
    rw [hfac, padicValNat.mul (Nat.two_pow_pos _).ne' hpos]
    have hnd : ¬ 3 ∣ 2 ^ (i : ℕ) := by
      intro hd
      have : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hd
      omega
    rw [padicValNat.eq_zero_of_not_dvd hnd, zero_add]
  simp_rw [hterm]
  have hbij : ∑ i : Fin d, padicValNat 3 (2 ^ (d - (i : ℕ)) - 1) =
      ∑ k ∈ Finset.Icc 1 d, padicValNat 3 (2 ^ k - 1) := by
    refine Finset.sum_bij (fun i _ => d - (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i _ j _ hij; exact Fin.ext (by omega)
    · intro k hk
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp hk
      exact ⟨⟨d - k, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro i _; rfl
  rw [hbij]
  have hmod_odd : ∀ r : ℕ, 2 ^ (2 * r + 1) % 3 = 2 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ihr =>
      rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega, pow_add, Nat.mul_mod, ihr]
      decide
  have hodd : ∀ k : ℕ, Odd k → padicValNat 3 (2 ^ k - 1) = 0 := by
    intro k ⟨r, hr⟩
    apply padicValNat.eq_zero_of_not_dvd
    rw [hr]
    intro hdvd
    have h1 : (2 ^ (2 * r + 1) - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hpos : 1 ≤ 2 ^ (2 * r + 1) := Nat.one_le_pow _ 2 (by decide)
    have h2 : (2 ^ (2 * r + 1) - 1) + 1 = 2 ^ (2 * r + 1) := Nat.sub_add_cancel hpos
    have hm := hmod_odd r
    omega
  have heven_sum : ∑ k ∈ Finset.Icc 1 d, padicValNat 3 (2 ^ k - 1) =
      ∑ j ∈ Finset.Icc 1 (d / 2), padicValNat 3 (4 ^ j - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d) Even]
    have hzero : ∑ k ∈ (Finset.Icc 1 d).filter (fun k => ¬ Even k), padicValNat 3 (2 ^ k - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact hodd k (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2)
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkd⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k1 hk1 k2 hk2 hdiv
      obtain ⟨r1, hr1⟩ := (Finset.mem_filter.mp hk1).2
      obtain ⟨r2, hr2⟩ := (Finset.mem_filter.mp hk2).2
      omega
    · intro j hj
      obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.mp hj
      exact ⟨2 * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩,
        by omega⟩
    · intro k hk
      obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hk).2
      have hk2 : 2 * (k / 2) = k := by omega
      rw [show (4 : ℕ) ^ (k / 2) = 2 ^ (2 * (k / 2)) by rw [pow_mul]; rfl, hk2]
  rw [heven_sum]
  have hval : ∑ j ∈ Finset.Icc 1 (d / 2), padicValNat 3 (4 ^ j - 1) =
      ∑ j ∈ Finset.Icc 1 (d / 2), (1 + padicValNat 3 j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact padicValNat_four_pow_sub_one j (Finset.mem_Icc.mp hj).1
  rw [hval, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  have hprod_fac : ∑ j ∈ Finset.Icc 1 (d / 2), padicValNat 3 j = padicValNat 3 ((d / 2).factorial) := by
    have hfac_eq : (d / 2).factorial = ∏ j ∈ Finset.Icc 1 (d / 2), j := by
      clear hval heven_sum hbij hterm hne
      induction (d / 2) with
      | zero => simp
      | succ n ih =>
        rw [Nat.factorial_succ, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), mul_comm]
    rw [hfac_eq, padicValNat_prod _ _ (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)]
  rw [hprod_fac]
  have hle := padicValNat_factorial_le (d / 2)
  omega

/-- Every maximal subgroup of a finite 2-group is normal of index 2. -/
lemma coatom_normal_and_card_two {G : Type*} [Group G] [Finite G] {b : ℕ}
    (hG : Nat.card G = 2 ^ b) {M : Subgroup G} (hM : IsCoatom M) :
    M.Normal ∧ Nat.card (G ⧸ M) = 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hP : IsPGroup 2 G := IsPGroup.of_card hG
  have hnil : Group.IsNilpotent G := hP.isNilpotent
  have hnorm : M.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    exact hM.2 (Subgroup.normalizer (M : Set G))
      (Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1))
  refine ⟨hnorm, ?_⟩
  have hQp : IsPGroup 2 (G ⧸ M) := hP.to_quotient M
  have hQne1 : Nat.card (G ⧸ M) ≠ 1 := by
    intro h1
    have hsub : M = ⊤ := by
      rw [← Subgroup.index_eq_one, Subgroup.index_eq_card]
      exact h1
    exact hM.1 hsub
  obtain ⟨k, hk⟩ := hQp.exists_card_eq
  have hk1 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, pow_zero] at hk
    exact hQne1 hk
  have hdvd2 : 2 ∣ Nat.card (G ⧸ M) := by
    rw [hk]; exact dvd_pow_self 2 (by omega)
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd2
  have hz1 : z ≠ 1 := by
    intro h; rw [h, orderOf_one] at hz; omega
  let K : Subgroup G := (Subgroup.zpowers z).comap (QuotientGroup.mk' M)
  have hMK : M < K := by
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      change QuotientGroup.mk x ∈ Subgroup.zpowers z
      rw [(QuotientGroup.eq_one_iff x).mpr hx]
      exact Subgroup.one_mem _
    · intro heq
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective z
      have hgK : g ∈ K := by
        show QuotientGroup.mk' M g ∈ Subgroup.zpowers z
        rw [show QuotientGroup.mk' M g = QuotientGroup.mk g from rfl, hg]
        exact Subgroup.mem_zpowers z
      rw [← heq] at hgK
      have : z = 1 := hg ▸ (QuotientGroup.eq_one_iff g).mpr hgK
      exact hz1 this
  have hKtop : K = ⊤ := hM.2 K hMK
  have hztop : Subgroup.zpowers z = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have : g ∈ K := hKtop ▸ Subgroup.mem_top g
    exact this
  calc Nat.card (G ⧸ M) = Nat.card (⊤ : Subgroup (G ⧸ M)) := (Nat.card_congr Subgroup.topEquiv.toEquiv).symm
    _ = Nat.card (Subgroup.zpowers z) := by rw [hztop]
    _ = orderOf z := Nat.card_zpowers z
    _ = 2 := hz

/-- The order of the automorphism group of the Frattini quotient of a finite 2-group of order `2^b`
is the order of `GL_d(F_2)` for some `d ≤ b`. -/
lemma card_mulAut_frattini_quot {G : Type*} [Group G] [Finite G] {b : ℕ}
    (hG : Nat.card G = 2 ^ b) :
    ∃ d ≤ b, Nat.card (MulAut (G ⧸ frattini G)) = ∏ i : Fin d, (2 ^ d - 2 ^ (i : ℕ)) := by
  classical
  let Q := G ⧸ frattini G
  have hQdvd : Nat.card Q ∣ 2 ^ b := by
    rw [← hG]
    exact ⟨Nat.card (frattini G), by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (frattini G)
      exact h⟩
  obtain ⟨d, hdle, hQcard⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hQdvd
  refine ⟨d, hdle, ?_⟩
  have hsq : ∀ x : G, x * x ∈ frattini G := by
    intro x
    rw [frattini, Order.radical, Subgroup.mem_iInf]
    intro M
    rw [Subgroup.mem_iInf]
    intro hM
    obtain ⟨hnorm, hcardM⟩ := coatom_normal_and_card_two hG hM
    haveI : M.Normal := hnorm
    letI : Fintype (G ⧸ M) := Fintype.ofFinite _
    have hpow : (QuotientGroup.mk x : G ⧸ M) ^ 2 = 1 := by
      rw [← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have : QuotientGroup.mk (x * x) = (1 : G ⧸ M) := by
      simpa [sq] using hpow
    exact (QuotientGroup.eq_one_iff _).mp this
  have hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ frattini G := by
    intro x y
    rw [frattini, Order.radical, Subgroup.mem_iInf]
    intro M
    rw [Subgroup.mem_iInf]
    intro hM
    obtain ⟨hnorm, hcardM⟩ := coatom_normal_and_card_two hG hM
    haveI : M.Normal := hnorm
    letI : Fintype (G ⧸ M) := Fintype.ofFinite _
    have hsqM : ∀ z : G ⧸ M, z * z = 1 := fun z => by
      have hpow : z ^ 2 = 1 := by
        rw [← hcardM, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      simpa [sq] using hpow
    have hinvM : ∀ z : G ⧸ M, z⁻¹ = z := fun z =>
      inv_eq_of_mul_eq_one_right (hsqM z)
    have hcommM : ∀ a b : G ⧸ M, a * b = b * a := fun a b => by
      rw [← hinvM (a * b), mul_inv_rev, hinvM, hinvM]
    have hq : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : G ⧸ M) = 1 := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hcommM (QuotientGroup.mk x) (QuotientGroup.mk y)]
      group
    exact (QuotientGroup.eq_one_iff _).mp hq
  have hQsq : ∀ q : Q, q * q = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (QuotientGroup.eq_one_iff _).mpr (hsq x)
  have hQcomm : ∀ q₁ q₂ : Q, q₁ * q₂ = q₂ * q₁ := by
    intro q₁ q₂
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    have h1 : (QuotientGroup.mk (x * y * x⁻¹ * y⁻¹) : Q) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomm x y)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h1
    exact mul_inv_eq_one.mp (by simpa [mul_assoc] using h1)
  -- Put CommGroup and ZMod 2 vector space structure on Additive Q
  letI : CommGroup Q := { QuotientGroup.Quotient.group (frattini G) with mul_comm := hQcomm }
  letI : Module (ZMod 2) (Additive Q) :=
    { smul := fun c v => if c = 0 then 0 else v
      one_smul := fun v => by
        show (if (1 : ZMod 2) = 0 then 0 else v) = v
        simp
      mul_smul := fun a b v => by
        show (if a * b = 0 then 0 else v) =
          (if a = 0 then 0 else (if b = 0 then 0 else v))
        by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
      smul_zero := fun a => by
        show (if a = 0 then (0 : Additive Q) else 0) = 0
        by_cases ha : a = 0 <;> simp [ha]
      smul_add := fun a u v => by
        show (if a = 0 then 0 else u + v) = (if a = 0 then 0 else u) + (if a = 0 then 0 else v)
        by_cases ha : a = 0 <;> simp [ha]
      add_smul := fun a b v => by
        show (if a + b = 0 then 0 else v) = (if a = 0 then 0 else v) + (if b = 0 then 0 else v)
        by_cases ha : a = 0
        · subst ha; simp
        · by_cases hb : b = 0
          · subst hb; simp
          · have ha1 : a = 1 := by revert a ha; decide
            have hb1 : b = 1 := by revert b hb; decide
            subst ha1; subst hb1
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [if_pos h11, if_neg (by decide : (1 : ZMod 2) ≠ 0)]
            exact (hQsq (Additive.toMul v)).symm
      zero_smul := fun v => by
        show (if (0 : ZMod 2) = 0 then 0 else v) = 0
        simp }
  letI : Fintype (Additive Q) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (Additive Q) = 2 ^ Module.finrank (ZMod 2) (Additive Q) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := Additive Q)
  have hfinrank : Module.finrank (ZMod 2) (Additive Q) = d := by
    have h1 : 2 ^ Module.finrank (ZMod 2) (Additive Q) = 2 ^ d := by
      rw [← hcard_eq, ← Nat.card_eq_fintype_card, Nat.card_congr Additive.toMul, hQcard]
    exact Nat.pow_right_injective (by decide : 1 < 2) h1
  let eGL : MulAut Q ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod 2) :=
    let eLin : MulAut Q ≃ (Additive Q ≃ₗ[ZMod 2] Additive Q) :=
      { toFun := fun f =>
          { toFun := fun v => Additive.ofMul (f (Additive.toMul v))
            invFun := fun v => Additive.ofMul (f.symm (Additive.toMul v))
            left_inv := fun v => by simp
            right_inv := fun v => by simp
            map_add' := fun u v => map_mul f _ _
            map_smul' := fun c v => by
              fin_cases c
              · change Additive.ofMul (f (Additive.toMul (if (0 : ZMod 2) = 0 then 0 else v))) =
                  (if (0 : ZMod 2) = 0 then 0 else Additive.ofMul (f (Additive.toMul v)))
                simp
              · change Additive.ofMul (f (Additive.toMul (if (1 : ZMod 2) = 0 then 0 else v))) =
                  (if (1 : ZMod 2) = 0 then 0 else Additive.ofMul (f (Additive.toMul v)))
                simp }
        invFun := fun L =>
          { toFun := fun x => Additive.toMul (L (Additive.ofMul x))
            invFun := fun x => Additive.toMul (L.symm (Additive.ofMul x))
            left_inv := fun x => by simp
            right_inv := fun x => by simp
            map_mul' := fun x y => L.map_add (Additive.ofMul x) (Additive.ofMul y) }
        left_inv := fun f => by ext x; rfl
        right_inv := fun L => by ext v; rfl }
    let bQ : Module.Basis (Fin d) (ZMod 2) (Additive Q) :=
      (Module.finBasis (ZMod 2) (Additive Q)).reindex (finCongr hfinrank)
    let eEnd : (Additive Q ≃ₗ[ZMod 2] Additive Q) ≃ (Module.End (ZMod 2) (Additive Q))ˣ :=
      LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod 2) (Additive Q) |>.toEquiv.symm
    let eMat : (Module.End (ZMod 2) (Additive Q))ˣ ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod 2) :=
      (Units.mapEquiv (LinearMap.toMatrixAlgEquiv bQ).toMulEquiv).toEquiv
    eLin.trans (eEnd.trans eMat)
  rw [Nat.card_congr eGL, Matrix.card_GL_field]
  simp [ZMod.card]

/-- Every finite 2-group of order `2^b` has at most `2^(2*b)` conjugacy classes of
order-3 automorphisms. -/
lemma card_conjClasses_order_three_le (G : FiniteGrp.{0}) (b : ℕ) (hG : Nat.card G = 2 ^ b) :
    Nat.card {c : ConjClasses (MulAut G) //
      ∃ α : MulAut G, ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ 3 = 1} ≤ 2 ^ (2 * b) := by
  classical
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : Finite (MulAut G) :=
    Finite.of_injective (fun f : MulAut G => (f : G → G)) DFunLike.coe_injective
  let S : Sylow 3 (MulAut G) := Classical.arbitrary _
  -- Step 1: Every conjugacy class of an order-3 element meets the Sylow 3-subgroup S.
  let T := {c : ConjClasses (MulAut G) //
    ∃ α : MulAut G, ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ 3 = 1}
  have hcover : ∀ c : T, ∃ s : S, ConjClasses.mk (s : MulAut G) = c.1 := by
    rintro ⟨c, α, rfl, hne, h3⟩
    have hord : orderOf α = 3 := by
      have hdvd : orderOf α ∣ 3 := orderOf_dvd_of_pow_eq_one h3
      have hne1 : orderOf α ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3'
      · exact absurd h1 hne1
      · exact h3'
    have hP3 : IsPGroup 3 (Subgroup.zpowers α) :=
      IsPGroup.of_card (by rw [Nat.card_zpowers, hord, pow_one])
    obtain ⟨P, hle⟩ := hP3.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut G) P S
    have hmem : g * α * g⁻¹ ∈ (S : Subgroup (MulAut G)) := by
      have hαP : α ∈ (P : Set (MulAut G)) := hle (Subgroup.mem_zpowers α)
      have h1 : MulAut.conj g α ∈ MulAut.conj g • (P : Set (MulAut G)) :=
        Set.smul_mem_smul_set hαP
      rw [← Sylow.coe_smul, hg] at h1
      exact h1
    refine ⟨⟨g * α * g⁻¹, hmem⟩, ?_⟩
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by group⟩)
  let pick : T → S := fun c => (hcover c).choose
  have hpick_inj : Function.Injective pick := by
    intro c₁ c₂ h
    apply Subtype.ext
    rw [← (hcover c₁).choose_spec, ← (hcover c₂).choose_spec]
    exact congrArg (fun s : S => ConjClasses.mk (s : MulAut G)) h
  have hleS : Nat.card T ≤ Nat.card S := Nat.card_le_card_of_injective pick hpick_inj
  -- Step 2: The induced map S → MulAut (G ⧸ frattini G) is injective.
  let Q := G ⧸ frattini G
  let toQuot : MulAut G →* MulAut Q :=
    { toFun := fun α =>
        QuotientGroup.congr (frattini G) (frattini G) α
          ((Subgroup.map_equiv_eq_comap_symm α (frattini G)).trans
            ((frattini_characteristic (G := G)).fixed α.symm))
      map_one' := by
        ext q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rfl
      map_mul' := fun α β => by
        ext q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rfl }
  have hinjS : Function.Injective (toQuot.comp S.toSubgroup.subtype) := by
    rw [injective_iff_map_eq_one]
    intro ⟨α, hαS⟩ hmap
    apply Subtype.ext
    by_contra hne
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp S.isPGroup') ⟨α, hαS⟩
    have hkpos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      exact hne (congrArg Subtype.val (orderOf_eq_one_iff.mp hk))
    let β : MulAut G := α ^ (3 ^ (k - 1))
    have hβ3 : β ^ 3 = 1 := by
      dsimp only [β]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hkpos]
      have := pow_orderOf_eq_one (⟨α, hαS⟩ : S)
      rw [hk] at this
      exact congrArg Subtype.val this
    have hβne : β ≠ 1 := by
      intro h1
      have hdvd : orderOf (⟨α, hαS⟩ : S) ∣ 3 ^ (k - 1) :=
        orderOf_dvd_of_pow_eq_one (Subtype.ext h1)
      rw [hk] at hdvd
      have hle : 3 ^ k ≤ 3 ^ (k - 1) := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd
      have := (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hle
      omega
    exact hβne (frattini_aut_trivial_of_order_three hG β hβ3 (fun g => by
      have h1 : toQuot β = 1 := by
        dsimp only [β]
        rw [map_pow]
        have hmap' : toQuot α = 1 := hmap
        rw [hmap', one_pow]
      have h2 := MulEquiv.congr_fun h1 (QuotientGroup.mk g)
      exact h2))
  -- Step 3: |S| divides |MulAut Q| = |GL_d(F_2)|, so |S| ≤ 3^d ≤ 2^(2*b).
  obtain ⟨d, hdb, hQaut⟩ := card_mulAut_frattini_quot hG
  have hSdvd : Nat.card S ∣ Nat.card (MulAut Q) := by
    let φ := toQuot.comp S.toSubgroup.subtype
    have hcard_range : Nat.card φ.range = Nat.card S :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun a b h => hinjS (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card _
  obtain ⟨e, he⟩ := S.isPGroup'.exists_card_eq
  have hQne : Nat.card (MulAut Q) ≠ 0 := Nat.card_pos.ne'
  have he_le : e ≤ padicValNat 3 (Nat.card (MulAut Q)) := by
    rw [← padicValNat_dvd_iff_le hQne]
    rwa [← he]
  have hval_le : padicValNat 3 (Nat.card (MulAut Q)) ≤ d := by
    rw [hQaut]
    exact padicValNat_gl_card_le d
  calc Nat.card T ≤ Nat.card S := hleS
    _ = 3 ^ e := he
    _ ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (he_le.trans (hval_le.trans hdb))
    _ ≤ (2 ^ 2) ^ b := Nat.pow_le_pow_left (by decide) b
    _ = 2 ^ (2 * b) := by rw [← pow_mul]

theorem main : H1 → H2 → H3 → OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 t
  obtain ⟨C, hC⟩ := total_moment h1 h2 h3 t
  refine ⟨C + 54, fun b => ?_⟩
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = 2 ^ b}
  letI : Finite X := classes_finite (2 ^ b) |>.to_subtype
  letI : Fintype X := Fintype.ofFinite X
  letI (Y : FiniteGrp.{0}) : Finite (MulAut Y) :=
    Finite.of_injective (fun f : MulAut Y => (f : Y → Y)) DFunLike.coe_injective
  let C3 (x : X) := {c : ConjClasses (MulAut (Quotient.out x.1 : FiniteGrp.{0})) //
    ∃ α : MulAut (Quotient.out x.1 : FiniteGrp.{0}),
      ConjClasses.mk α = c ∧ α ≠ 1 ∧ α ^ 3 = 1}
  let A (x : X) := Fin t → MulAut (Quotient.out x.1 : FiniteGrp.{0})
  have hstep : Nat.card (Σ x : X, C3 x × A x) ≤ 2 ^ (2 * b) * Nat.card (Σ x : X, A x) := by
    rw [Nat.card_sigma, Nat.card_sigma]
    simp only [Finsupp.sum_fintype, Nat.card_prod]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    exact Nat.mul_le_mul_right _ (card_conjClasses_order_three_le (Quotient.out x.1) b (card_out x.2))
  have hmom := hC b
  rw [← moment_out_eq t b] at hmom
  calc
    Nat.card (Σ x : X, C3 x × A x) ^ 27 * 2 ^ (8 * b ^ 2)
      ≤ (2 ^ (2 * b) * Nat.card (Σ x : X, A x)) ^ 27 * 2 ^ (9 * b ^ 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hstep 27)
          (Nat.pow_le_pow_right (by decide) (by nlinarith only [sq_nonneg b]))
    _ = 2 ^ (54 * b) * (Nat.card (Σ x : X, A x) ^ 27 * 2 ^ (9 * b ^ 2)) := by
        rw [mul_pow, ← pow_mul, mul_assoc]; congr 2; ring
    _ ≤ 2 ^ (54 * b) * 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1)) :=
        Nat.mul_le_mul_left _ hmom
    _ = 2 ^ (54 * b + (2 * b ^ 3 + 6 * t * b ^ 2 + C * (b + 1))) := (pow_add ..).symm
    _ ≤ 2 ^ (2 * b ^ 3 + 6 * t * b ^ 2 + (C + 54) * (b + 1)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le b])

end OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
