import OMAStatements.S_mo_359397
import Mathlib

namespace OMA.W250_359397

theorem fr (w : ℝ) (n : ℤ) (h1 : (n : ℝ) ≤ w) (h2 : w < n + 1) : Int.fract w = w - n := by
  rw [Int.fract, Int.floor_eq_iff.mpr ⟨h1, h2⟩]

/-- positive small step -/
theorem stepPos (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) (y : ℝ) :
    (∃ j : ℕ, j < Nat.ceil (1 / δ) + 2 ∧ 1 / 2 ≤ Int.fract (y + j * δ)) ∧
    (∃ j : ℕ, j < Nat.ceil (1 / δ) + 2 ∧ Int.fract (y + j * δ) < 1 / 2) := by
  have hc : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
  have hy0 := Int.fract_nonneg y
  have hy1 := Int.fract_lt_one y
  have key : ∀ j : ℕ, Int.fract (y + j * δ) = Int.fract (Int.fract y + j * δ) := by
    intro j
    have : y + j * δ = (Int.fract y + j * δ) + ((Int.floor y : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]; ring
    rw [this, Int.fract_add_intCast]
  have hδinv : δ * (1 / δ) = 1 := by field_simp
  constructor
  · by_cases hy : 1 / 2 ≤ Int.fract y
    · exact ⟨0, by omega, by simpa using hy⟩
    · push Not at hy
      set c := (1 / 2 - Int.fract y) / δ
      have hc0 : 0 ≤ c := div_nonneg (by linarith) h0.le
      refine ⟨Nat.ceil c, ?_, ?_⟩
      · have : c ≤ 1 / δ := by
          apply div_le_div_of_nonneg_right (by linarith) h0.le
        have := Nat.ceil_le_ceil this
        omega
      · have e1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
        have e2 : (Nat.ceil c : ℝ) < c + 1 := Nat.ceil_lt_add_one hc0
        have e3 : c * δ = 1 / 2 - Int.fract y := by simp only [c]; field_simp
        have f1 : 1 / 2 ≤ Int.fract y + (Nat.ceil c : ℝ) * δ := by nlinarith
        have f2 : Int.fract y + (Nat.ceil c : ℝ) * δ < 1 := by nlinarith
        rw [key, fr _ 0 (by simp; linarith) (by simp; linarith)]
        simp; linarith
  · by_cases hy : Int.fract y < 1 / 2
    · exact ⟨0, by omega, by simpa using hy⟩
    · push Not at hy
      set c := (1 - Int.fract y) / δ
      have hc0 : 0 ≤ c := div_nonneg (by linarith) h0.le
      refine ⟨Nat.ceil c, ?_, ?_⟩
      · have : c ≤ 1 / δ := by
          apply div_le_div_of_nonneg_right (by linarith) h0.le
        have := Nat.ceil_le_ceil this
        omega
      · have e1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
        have e2 : (Nat.ceil c : ℝ) < c + 1 := Nat.ceil_lt_add_one hc0
        have e3 : c * δ = 1 - Int.fract y := by simp only [c]; field_simp
        have f1 : 1 ≤ Int.fract y + (Nat.ceil c : ℝ) * δ := by nlinarith
        have f2 : Int.fract y + (Nat.ceil c : ℝ) * δ < 3 / 2 := by nlinarith
        rw [key, fr _ 1 (by simp; linarith) (by simp; linarith)]
        simp; linarith

/-- negative small step -/
theorem stepNeg (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) (y : ℝ) :
    (∃ j : ℕ, j < Nat.ceil (1 / δ) + 2 ∧ 1 / 2 ≤ Int.fract (y - j * δ)) ∧
    (∃ j : ℕ, j < Nat.ceil (1 / δ) + 2 ∧ Int.fract (y - j * δ) < 1 / 2) := by
  have hy0 := Int.fract_nonneg y
  have hy1 := Int.fract_lt_one y
  have key : ∀ j : ℕ, Int.fract (y - j * δ) = Int.fract (Int.fract y - j * δ) := by
    intro j
    have : y - j * δ = (Int.fract y - j * δ) + ((Int.floor y : ℤ) : ℝ) := by
      rw [← Int.self_sub_floor]; ring
    rw [this, Int.fract_add_intCast]
  constructor
  · by_cases hy : 1 / 2 ≤ Int.fract y
    · exact ⟨0, by omega, by simpa using hy⟩
    · push Not at hy
      set c := Int.fract y / δ
      have hc0 : 0 ≤ c := div_nonneg hy0 h0.le
      refine ⟨Nat.floor c + 1, ?_, ?_⟩
      · have : c ≤ 1 / δ := by
          apply div_le_div_of_nonneg_right (by linarith) h0.le
        have := Nat.floor_le_floor this
        have := Nat.floor_le_ceil (1 / δ)
        omega
      · have e1 : (Nat.floor c : ℝ) ≤ c := Nat.floor_le hc0
        have e2 : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
        have e3 : c * δ = Int.fract y := by simp only [c]; field_simp
        have f1 : -1 ≤ Int.fract y - ((Nat.floor c + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
        have f2 : Int.fract y - ((Nat.floor c + 1 : ℕ) : ℝ) * δ < 0 := by push_cast; nlinarith
        rw [key, fr _ (-1) (by push_cast at f1 f2 ⊢; linarith) (by push_cast at f1 f2 ⊢; linarith)]
        have f3 : -δ ≤ Int.fract y - ((Nat.floor c + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
        simp only [Int.cast_neg, Int.cast_one]; linarith
  · by_cases hy : Int.fract y < 1 / 2
    · exact ⟨0, by omega, by simpa using hy⟩
    · push Not at hy
      set c := (Int.fract y - 1 / 2) / δ
      have hc0 : 0 ≤ c := div_nonneg (by linarith) h0.le
      refine ⟨Nat.floor c + 1, ?_, ?_⟩
      · have : c ≤ 1 / δ := by
          apply div_le_div_of_nonneg_right (by linarith) h0.le
        have := Nat.floor_le_floor this
        have := Nat.floor_le_ceil (1 / δ)
        omega
      · have e1 : (Nat.floor c : ℝ) ≤ c := Nat.floor_le hc0
        have e2 : c < (Nat.floor c : ℝ) + 1 := Nat.lt_floor_add_one c
        have e3 : c * δ = Int.fract y - 1 / 2 := by simp only [c]; field_simp
        have f1 : 0 ≤ Int.fract y - ((Nat.floor c + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
        have f2 : Int.fract y - ((Nat.floor c + 1 : ℕ) : ℝ) * δ < 1 / 2 := by push_cast; nlinarith
        rw [key, fr _ 0 (by push_cast at f1 f2 ⊢; linarith) (by push_cast at f1 f2 ⊢; linarith)]
        simp only [Int.cast_zero, sub_zero]; exact f2

def SA : Set ℕ := {p | Int.fract ((p : ℝ) * Real.sqrt 2) < 1 / 2}

theorem sturm (k : ℕ) (hk : 1 ≤ k) : ∃ L : ℕ, ∀ q : ℕ,
    (∃ j < L, q + j * k ∉ SA) ∧ (∃ j < L, q + j * k ∈ SA) := by
  set β := (k : ℝ) * Real.sqrt 2
  have hirr : Irrational β := irrational_sqrt_two.natCast_mul (by omega)
  have hirr2 : Irrational ((2 * k : ℕ) * Real.sqrt 2) :=
    irrational_sqrt_two.natCast_mul (by omega)
  set γ := Int.fract β
  have hγ0 : γ ≠ 0 := by
    intro h
    rw [Int.fract_eq_iff] at h
    obtain ⟨_, _, z, hz⟩ := h
    exact hirr.ne_int z (by linarith)
  have hγh : γ ≠ 1 / 2 := by
    intro h
    have : (((2 * k : ℕ) : ℝ) * Real.sqrt 2) = ((2 * Int.floor β + 1 : ℤ) : ℝ) := by
      have := Int.floor_add_fract β
      push_cast
      simp only [γ] at h
      rw [h] at this
      simp only [β] at this
      linarith
    exact hirr2.ne_int _ this
  have hγpos : 0 < γ := lt_of_le_of_ne (Int.fract_nonneg β) (Ne.symm hγ0)
  have hγ1 : γ < 1 := Int.fract_lt_one β
  have hexp : ∀ (q j : ℕ), (((q + j * k : ℕ) : ℝ) * Real.sqrt 2) =
      (q : ℝ) * Real.sqrt 2 + j * γ + ((j * Int.floor β : ℤ) : ℝ) := by
    intro q j
    have := Int.floor_add_fract β
    push_cast
    simp only [γ, β] at this ⊢
    linear_combination (j : ℝ) * this.symm
  rcases lt_or_gt_of_ne hγh with hlt | hgt
  · refine ⟨Nat.ceil (1 / γ) + 2, fun q => ?_⟩
    obtain ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, h2⟩⟩ := stepPos γ hγpos hlt ((q : ℝ) * Real.sqrt 2)
    refine ⟨⟨j1, hj1, ?_⟩, ⟨j2, hj2, ?_⟩⟩
    · simp only [SA, Set.mem_ofPred_eq, not_lt]
      rw [hexp, Int.fract_add_intCast]; exact h1
    · simp only [SA, Set.mem_ofPred_eq]
      rw [hexp, Int.fract_add_intCast]; exact h2
  · have hd0 : 0 < 1 - γ := by linarith
    have hd1 : 1 - γ < 1 / 2 := by linarith
    refine ⟨Nat.ceil (1 / (1 - γ)) + 2, fun q => ?_⟩
    obtain ⟨⟨j1, hj1, h1⟩, ⟨j2, hj2, h2⟩⟩ := stepNeg (1 - γ) hd0 hd1 ((q : ℝ) * Real.sqrt 2)
    have hre : ∀ j : ℕ, Int.fract ((((q + j * k : ℕ) : ℝ) * Real.sqrt 2)) =
        Int.fract ((q : ℝ) * Real.sqrt 2 - j * (1 - γ)) := by
      intro j
      rw [hexp]
      have : (q : ℝ) * Real.sqrt 2 + j * γ + ((j * Int.floor β : ℤ) : ℝ) =
          ((q : ℝ) * Real.sqrt 2 - j * (1 - γ)) + ((j * Int.floor β + j : ℤ) : ℝ) := by
        push_cast; ring
      rw [this, Int.fract_add_intCast]
    refine ⟨⟨j1, hj1, ?_⟩, ⟨j2, hj2, ?_⟩⟩
    · simp only [SA, Set.mem_ofPred_eq, not_lt]
      rw [hre]; exact h1
    · simp only [SA, Set.mem_ofPred_eq]
      rw [hre]; exact h2

end OMA.W250_359397
namespace OMA.W250_359397

structure Mo : Type where
  d : ℕ
  S : Set ℕ

theorem Mo.eq {x y : Mo} (h1 : x.d = y.d) (h2 : x.S = y.S) : x = y := by
  cases x; cases y; simp_all

instance : Add Mo := ⟨fun x y => ⟨x.d + y.d, {p | p ∈ x.S ∧ p + x.d ∈ y.S}⟩⟩
instance : Zero Mo := ⟨⟨0, Set.univ⟩⟩

theorem Mo.add_d (x y : Mo) : (x + y).d = x.d + y.d := rfl
theorem Mo.zero_d : (0 : Mo).d = 0 := rfl
theorem Mo.zero_S : (0 : Mo).S = Set.univ := rfl
theorem Mo.add_S (x y : Mo) : (x + y).S = {p | p ∈ x.S ∧ p + x.d ∈ y.S} := rfl

instance : AddMonoid Mo where
  add_assoc x y z := by
    apply Mo.eq
    · simp [Mo.add_d, add_assoc]
    · ext p; simp [Mo.add_S, Mo.add_d, add_assoc, and_assoc]
  zero_add x := by
    apply Mo.eq
    · simp [Mo.add_d, Mo.zero_d]
    · ext p; simp [Mo.add_S, Mo.zero_S, Mo.zero_d]
  add_zero x := by
    apply Mo.eq
    · simp [Mo.add_d, Mo.zero_d]
    · ext p; simp [Mo.add_S, Mo.zero_S]
  nsmul := nsmulRec

def deg : Mo →+ ℕ where
  toFun x := x.d
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Rg : Type := AddMonoidAlgebra ℤ Mo

noncomputable abbrev Gr (i : ℕ) : AddSubgroup Rg := (AddMonoidAlgebra.gradeBy ℤ (⇑deg) i).toAddSubgroup

noncomputable instance grInst : GradedRing Gr where
  one_mem := (AddMonoidAlgebra.gradeBy.gradedMonoid (R := ℤ) deg).one_mem
  mul_mem := (AddMonoidAlgebra.gradeBy.gradedMonoid (R := ℤ) deg).mul_mem
  decompose' := DirectSum.decompose (AddMonoidAlgebra.gradeBy ℤ (⇑deg))
  left_inv := by
    intro x
    exact (DirectSum.Decomposition.left_inv (ℳ := AddMonoidAlgebra.gradeBy ℤ (⇑deg)) x)
  right_inv := by
    intro x
    exact (DirectSum.Decomposition.right_inv (ℳ := AddMonoidAlgebra.gradeBy ℤ (⇑deg)) x)

end OMA.W250_359397
namespace OMA.W250_359397

open AddMonoidAlgebra

noncomputable def gen (C : Set ℕ) : Rg := single (⟨1, C⟩ : Mo) 1 - single (⟨1, ∅⟩ : Mo) 1

noncomputable def eps : Rg →ₐ[ℤ] ℤ := AddMonoidAlgebra.lift ℤ ℤ Mo 1

theorem eps_single (m : Mo) (r : ℤ) : eps (single m r) = r := by
  simp [eps]

theorem eps_gen (C : Set ℕ) : eps (gen C) = 0 := by
  simp [gen, eps_single]

def Good (C : Set ℕ) (m : Mo) : Prop := 1 ≤ m.d ∧ ∀ p ∈ m.S, p + (m.d - 1) ∈ C

theorem good_add (C : Set ℕ) (g h : Mo) (hh : Good C h) : Good C (g + h) := by
  refine ⟨by rw [Mo.add_d]; have := hh.1; omega, ?_⟩
  intro p hp
  rw [Mo.add_S] at hp
  have := hh.2 _ hp.2
  rw [Mo.add_d]
  have e : p + g.d + (h.d - 1) = p + (g.d + h.d - 1) := by have := hh.1; omega
  rwa [e] at this

theorem gen_mem (C : Set ℕ) : gen C ∈ Gr 1 := by
  apply sub_mem
  · exact single_mem_gradeBy (R := ℤ) (⇑deg) (⟨1, C⟩ : Mo) 1
  · exact single_mem_gradeBy (R := ℤ) (⇑deg) (⟨1, ∅⟩ : Mo) 1

theorem span_prop (C : Set ℕ) (x : Rg) (hx : x ∈ Ideal.span {gen C}) :
    (∀ m ∈ x.coeff.support, Good C m) ∧ eps x = 0 := by
  classical
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  refine ⟨?_, by rw [map_mul, eps_gen, mul_zero]⟩
  intro m hm
  obtain ⟨g, _, h, hh, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset r (gen C) hm)
  apply good_add
  have hs : (gen C).coeff.support ⊆ {(⟨1, C⟩ : Mo), (⟨1, ∅⟩ : Mo)} := by
    intro y hy
    simp only [gen, coeff_sub, coeff_single] at hy
    have := Finsupp.support_sub hy
    rcases Finset.mem_union.mp this with h1 | h1
    · have := Finsupp.support_single_subset h1
      simp at this; simp [this]
    · have := Finsupp.support_single_subset h1
      simp at this; simp [this]
  rcases Finset.mem_insert.mp (hs hh) with h1 | h1
  · rw [h1]; exact ⟨le_refl _, fun p hp => by simpa using hp⟩
  · rw [Finset.mem_singleton.mp h1]; exact ⟨le_refl _, fun p hp => by simp at hp⟩

theorem nil (C : Set ℕ) (hC : ∀ k : ℕ, 1 ≤ k → ∃ L : ℕ, ∀ q : ℕ, ∃ j < L, q + j * k ∉ C)
    (x : Rg) (k : ℕ) (hk : x ∈ Gr k) (hg : ∀ m ∈ x.coeff.support, Good C m) (he : eps x = 0) :
    IsNilpotent x := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0]; exact IsNilpotent.zero
  have hdeg : ∀ m ∈ x.coeff.support, m.d = k := fun m hm => hk m hm
  have hsupp : x.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h; apply hx0; rw [← coeff_inj, h]; rfl
  obtain ⟨m0, hm0⟩ := hsupp
  have hk1 : 1 ≤ k := by rw [← hdeg m0 hm0]; exact (hg m0 hm0).1
  have claim : ∀ n : ℕ, ∀ y ∈ (x ^ n).coeff.support, y.d = k * n ∧
      ∀ p ∈ y.S, ∀ j < n, p + (k - 1) + j * k ∈ C := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [pow_zero, one_def, coeff_single] at hy
      have := Finsupp.support_single_subset hy
      simp at this
      subst this
      exact ⟨rfl, fun _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro y hy
      rw [pow_succ] at hy
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset _ _ hy)
      obtain ⟨hud, huS⟩ := ih u hu
      have hvd := hdeg v hv
      refine ⟨by rw [Mo.add_d, hud, hvd]; ring, ?_⟩
      intro p hp j hj
      rw [Mo.add_S] at hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
      · exact huS p hp.1 j hj'
      · have := (hg v hv).2 _ hp.2
        rw [hud, hvd] at this
        have e : p + k * n + (k - 1) = p + (k - 1) + j * k := by rw [hj', Nat.mul_comm]; ring
        rwa [e] at this
  obtain ⟨L, hL⟩ := hC k hk1
  have hL1 : 1 ≤ L := by
    obtain ⟨j, hj, _⟩ := hL 0
    omega
  refine ⟨L, ?_⟩
  have hsub : (x ^ L).coeff.support ⊆ {(⟨k * L, ∅⟩ : Mo)} := by
    intro y hy
    obtain ⟨hyd, hyS⟩ := claim L y hy
    have hS : y.S = ∅ := by
      ext p
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hp
      obtain ⟨j, hj, hjC⟩ := hL (p + (k - 1))
      exact hjC (hyS p hp j hj)
    rw [Finset.mem_singleton]
    exact Mo.eq hyd hS
  obtain ⟨b, hb⟩ := Finsupp.support_subset_singleton'.mp hsub
  have hxL : x ^ L = single (⟨k * L, ∅⟩ : Mo) b := by
    rw [← coeff_inj, hb, coeff_single]
  have : b = 0 := by
    have h1 : eps (x ^ L) = 0 := by rw [map_pow, he, zero_pow (by omega)]
    rwa [hxL, eps_single] at h1
  rw [hxL, this, single_zero]

open Classical in
noncomputable def op (m : Mo) : Module.End ℤ (ℕ → ℤ) where
  toFun f p := if p ∈ m.S then f (p + m.d) else 0
  map_add' f g := by ext p; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c f := by ext p; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem op_apply (m : Mo) (f : ℕ → ℤ) (p : ℕ) [Decidable (p ∈ m.S)] :
    op m f p = if p ∈ m.S then f (p + m.d) else 0 := by
  simp only [op, LinearMap.coe_mk, AddHom.coe_mk]
  congr

noncomputable def F : Multiplicative Mo →* Module.End ℤ (ℕ → ℤ) where
  toFun m := op (Multiplicative.toAdd m)
  map_one' := by
    ext f p
    classical
    rw [op_apply]
    simp [Mo.zero_S, Mo.zero_d]
  map_mul' a b := by
    ext f p
    classical
    simp only [Module.End.mul_apply, toAdd_mul]
    rw [op_apply, op_apply, Mo.add_S, Mo.add_d]
    by_cases h1 : p ∈ (Multiplicative.toAdd a).S
    · by_cases h2 : p + (Multiplicative.toAdd a).d ∈ (Multiplicative.toAdd b).S
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, op_apply, if_pos h2, add_assoc]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, op_apply, if_neg h2]
    · rw [if_neg (fun h => h1 h.1), if_neg h1]

noncomputable def rho : Rg →ₐ[ℤ] Module.End ℤ (ℕ → ℤ) := AddMonoidAlgebra.lift ℤ _ Mo F

theorem rho_single (m : Mo) : rho (single m 1) = op m := by
  simp [rho, F]

theorem rho_sum (C : Set ℕ) (f : ℕ → ℤ) : rho (gen C + gen Cᶜ) f = fun p => f (p + 1) := by
  classical
  ext p
  simp only [gen, map_add, map_sub, rho_single, LinearMap.add_apply, LinearMap.sub_apply,
    Pi.add_apply, Pi.sub_apply]
  rw [op_apply, op_apply, op_apply]
  by_cases h : p ∈ C <;> simp [h]

theorem shift_pow (C : Set ℕ) (n : ℕ) :
    ((rho (gen C + gen Cᶜ)) ^ n) (fun _ => (1 : ℤ)) = fun _ => 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, rho_sum]
    exact ih

end OMA.W250_359397

theorem OMA.solution : type_of% @OMA.S_mo_359397.main := by
  intro h
  have hA : ∀ k : ℕ, 1 ≤ k → ∃ L : ℕ, ∀ q : ℕ, ∃ j < L, q + j * k ∉ OMA.W250_359397.SA := by
    intro k hk
    obtain ⟨L, hL⟩ := OMA.W250_359397.sturm k hk
    exact ⟨L, fun q => (hL q).1⟩
  have hB : ∀ k : ℕ, 1 ≤ k → ∃ L : ℕ, ∀ q : ℕ, ∃ j < L, q + j * k ∉ OMA.W250_359397.SAᶜ := by
    intro k hk
    obtain ⟨L, hL⟩ := OMA.W250_359397.sturm k hk
    refine ⟨L, fun q => ?_⟩
    obtain ⟨j, hj, hj2⟩ := (hL q).2
    exact ⟨j, hj, fun h' => h' hj2⟩
  have hom : ∀ C : Set ℕ, (Ideal.span {OMA.W250_359397.gen C}).IsHomogeneous
      OMA.W250_359397.Gr := by
    intro C
    apply Ideal.homogeneous_span
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, OMA.W250_359397.gen_mem C⟩
  have nilI : ∀ C : Set ℕ, (∀ k : ℕ, 1 ≤ k → ∃ L : ℕ, ∀ q : ℕ, ∃ j < L, q + j * k ∉ C) →
      ∀ x ∈ Ideal.span {OMA.W250_359397.gen C},
        SetLike.IsHomogeneousElem OMA.W250_359397.Gr x → IsNilpotent x := by
    intro C hC x hx ⟨k, hk⟩
    obtain ⟨hg, he⟩ := OMA.W250_359397.span_prop C x hx
    exact OMA.W250_359397.nil C hC x k hk hg he
  have key := h OMA.W250_359397.Rg OMA.W250_359397.Gr
    (Ideal.span {OMA.W250_359397.gen OMA.W250_359397.SA})
    (Ideal.span {OMA.W250_359397.gen OMA.W250_359397.SAᶜ})
    (hom _) (hom _) (nilI _ hA) (nilI _ hB)
    (OMA.W250_359397.gen OMA.W250_359397.SA + OMA.W250_359397.gen OMA.W250_359397.SAᶜ)
    (Submodule.add_mem_sup (Ideal.subset_span rfl) (Ideal.subset_span rfl))
    ⟨1, add_mem (OMA.W250_359397.gen_mem _) (OMA.W250_359397.gen_mem _)⟩
  obtain ⟨n, hn⟩ := key
  have h1 := congrArg OMA.W250_359397.rho hn
  rw [map_pow, map_zero] at h1
  have h2 := OMA.W250_359397.shift_pow OMA.W250_359397.SA n
  rw [h1] at h2
  have h3 := congrFun h2 0
  simp at h3
