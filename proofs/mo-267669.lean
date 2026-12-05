import OMAStatements.S_mo_267669
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.PartialHomeomorph.Basic
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-!
# Finite-dimensional CW type of product factors

If the opposite factor has a point, a factor is a retract of the product and
hence is homotopy dominated by the given CW complex. We construct a CW model
for the factor using the telescope of a cellular approximation to the induced
self-map of the complex. The telescope introduces cells at most one dimension
higher than the cells of the original complex.

This formalizes the argument in the MathOverflow comments by Tom Goodwillie
and Allen Hatcher on question 267669. The telescope argument also appears in
Hatcher, Algebraic Topology, Proposition A.11.
-/

/-! ## Mapping telescopes and homotopy domination -/

section

open Set Topology unitInterval
open scoped ContinuousMap

namespace OMA.Mo267669

universe u v w

variable {X : Type u} {Y : Type v} {Z : Type w}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Stages (X : Type u) := ℕ × I × X

def telescopeRel (f : C(X, X)) (p q : Stages X) : Prop :=
  ∃ n x, p = (n, 1, x) ∧ q = (n + 1, 0, f x)

abbrev Telescope (f : C(X, X)) := Quot (telescopeRel f)

def chart (f : C(X, X)) (n : ℕ) : C(I × X, Telescope f) :=
  ⟨fun q => Quot.mk (telescopeRel f) (n, q.1, q.2),
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩

theorem chart_end (f : C(X, X)) (n : ℕ) (x : X) :
    chart f n (1, x) = chart f (n + 1) (0, f x) :=
  Quot.sound ⟨n, x, rfl, rfl⟩

def desc (f : C(X, X)) (g : ℕ → C(I × X, Z))
    (glue : ∀ n x, g n (1, x) = g (n + 1) (0, f x)) : C(Telescope f, Z) where
  toFun := Quot.lift (fun p : Stages X => g p.1 p.2) (by
    rintro _ _ ⟨n, x, rfl, rfl⟩
    exact glue n x)
  continuous_toFun := continuous_quot_lift _ <|
    continuous_prod_of_discrete_left.mpr fun n => (g n).continuous

@[simp] theorem desc_chart (f : C(X, X)) (g : ℕ → C(I × X, Z))
    (glue : ∀ n x, g n (1, x) = g (n + 1) (0, f x)) (n : ℕ) (t : I) (x : X) :
    desc f g glue (chart f n (t, x)) = g n (t, x) := rfl

def descParam (f : C(X, X)) (g : ℕ → C(I × (I × X), Z))
    (glue : ∀ s n x, g n (s, 1, x) = g (n + 1) (s, 0, f x)) :
    C(I × Telescope f, Z) where
  toFun := fun p => Quot.lift (fun q : Stages X => g q.1 (p.1, q.2)) (by
    rintro _ _ ⟨n, x, rfl, rfl⟩
    exact glue p.1 n x) p.2
  continuous_toFun := by
    apply (isQuotientMap_quot_mk (r := telescopeRel f)).continuous_lift_prod_right
    change Continuous (fun p : I × Stages X => g p.2.1 (p.1, p.2.2))
    have h : Continuous (fun p : ℕ × (I × (I × X)) => g p.1 p.2) :=
      continuous_prod_of_discrete_left.mpr fun n => (g n).continuous
    exact h.comp (show Continuous (fun p : I × Stages X => (p.2.1, p.1, p.2.2)) by fun_prop)

@[simp] theorem descParam_chart (f : C(X, X)) (g : ℕ → C(I × (I × X), Z))
    (glue : ∀ s n x, g n (s, 1, x) = g (n + 1) (s, 0, f x)) (n : ℕ) (s t : I) (x : X) :
    descParam f g glue (s, chart f n (t, x)) = g n (s, t, x) := rfl

def telMap (f : C(X, X)) (g : C(Y, Y)) (h : C(X, Y))
    (comm : ∀ x, h (f x) = g (h x)) (k : ℕ) : C(Telescope f, Telescope g) :=
  desc f (fun n => (chart g (n + k)).comp (ContinuousMap.fst.prodMk (h.comp .snd))) (by
    intro n x
    change chart g (n + k) (1, h x) = chart g (n + 1 + k) (0, h (f x))
    rw [chart_end, comm, show n + k + 1 = n + 1 + k by omega])

@[simp] theorem telMap_chart (f : C(X, X)) (g : C(Y, Y)) (h : C(X, Y))
    (comm : ∀ x, h (f x) = g (h x)) (k n : ℕ) (t : I) (x : X) :
    telMap f g h comm k (chart f n (t, x)) = chart g (n + k) (t, h x) := rfl

noncomputable def clamp (a : ℝ) : I := Set.projIcc 0 1 zero_le_one a

@[simp] theorem clamp_coe (t : I) : clamp (t : ℝ) = t :=
  Set.projIcc_of_mem _ t.property

theorem continuous_clamp : Continuous clamp :=
  continuous_projIcc (h := zero_le_one)

noncomputable def advanceChart (f : C(X, X)) (n : ℕ) : C(I × (I × X), Telescope f) where
  toFun := fun p =>
    let h := (p.1 : ℝ) + (p.2.1 : ℝ)
    if h ≤ 1 then chart f n (clamp h, p.2.2)
    else chart f (n + 1) (clamp (h - 1), f p.2.2)
  continuous_toFun := by
    have hh : Continuous (fun p : I × (I × X) => (p.1 : ℝ) + (p.2.1 : ℝ)) := by fun_prop
    change Continuous (fun p : I × (I × X) => if (p.1 : ℝ) + (p.2.1 : ℝ) ≤ 1
      then chart f n (clamp ((p.1 : ℝ) + (p.2.1 : ℝ)), p.2.2)
      else chart f (n + 1) (clamp ((p.1 : ℝ) + (p.2.1 : ℝ) - 1), f p.2.2))
    apply continuous_if_le hh continuous_const
    · exact ((chart f n).continuous.comp <|
        (continuous_clamp.comp hh).prodMk (by fun_prop)).continuousOn
    · exact ((chart f (n + 1)).continuous.comp <|
        (continuous_clamp.comp (hh.sub continuous_const)).prodMk (by fun_prop)).continuousOn
    · intro p he
      simp only [he, sub_self]
      rw [show clamp 1 = 1 from clamp_coe 1, show clamp 0 = 0 from clamp_coe 0]
      exact chart_end _ _ _

theorem advanceChart_bottom (f : C(X, X)) (n : ℕ) (s : I) (x : X) :
    advanceChart f n (s, 0, x) = chart f n (s, x) := by
  change (if (s : ℝ) + 0 ≤ 1 then chart f n (clamp ((s : ℝ) + 0), x)
    else chart f (n + 1) (clamp ((s : ℝ) + 0 - 1), f x)) = _
  simp [unitInterval.le_one]

theorem advanceChart_top (f : C(X, X)) (n : ℕ) (s : I) (x : X) :
    advanceChart f n (s, 1, x) = chart f (n + 1) (s, f x) := by
  change (if (s : ℝ) + 1 ≤ 1 then chart f n (clamp ((s : ℝ) + 1), x)
    else chart f (n + 1) (clamp ((s : ℝ) + 1 - 1), f x)) = _
  by_cases h : s = 0
  · subst s
    simp only [show ((0 : I) : ℝ) = 0 from rfl, zero_add, le_refl, if_true]
    rw [show clamp 1 = 1 from clamp_coe 1, chart_end]
  · have hpos : 0 < (s : ℝ) :=
      lt_of_le_of_ne s.property.1 (fun he => h (Subtype.ext he.symm))
    simp [show ¬ (s : ℝ) + 1 ≤ 1 by linarith]

noncomputable def advanceHomotopy (f : C(X, X)) :
    (ContinuousMap.id (Telescope f)).Homotopy (telMap f f f (fun _ => rfl) 1) where
  toContinuousMap := descParam f (advanceChart f) (by
    intro s n x
    rw [advanceChart_top, advanceChart_bottom])
  map_zero_left := by
    intro p
    obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
    change advanceChart f n (0, t, x) = chart f n (t, x)
    change (if 0 + (t : ℝ) ≤ 1 then chart f n (clamp (0 + (t : ℝ)), x)
      else chart f (n + 1) (clamp (0 + (t : ℝ) - 1), f x)) = _
    simp [unitInterval.le_one]
  map_one_left := by
    intro p
    obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
    change advanceChart f n (1, t, x) = chart f (n + 1) (t, f x)
    change (if 1 + (t : ℝ) ≤ 1 then chart f n (clamp (1 + (t : ℝ)), x)
      else chart f (n + 1) (clamp (1 + (t : ℝ) - 1), f x)) = _
    by_cases ht : t = 0
    · subst t
      simp only [show ((0 : I) : ℝ) = 0 from rfl, add_zero, le_refl, if_true]
      rw [show clamp 1 = 1 from clamp_coe 1, chart_end]
    · have hpos : 0 < (t : ℝ) :=
        lt_of_le_of_ne t.property.1 (fun he => ht (Subtype.ext he.symm))
      simp [show ¬ 1 + (t : ℝ) ≤ 1 by linarith]

noncomputable def factorTelescope (s : C(X, Y)) (r : C(Y, X)) :
    Telescope (r.comp s) ≃ₕ Telescope (s.comp r) where
  toFun := telMap (r.comp s) (s.comp r) s (fun _ => rfl) 0
  invFun := telMap (s.comp r) (r.comp s) r (fun _ => rfl) 1
  left_inv := by
    have he :
        (telMap (s.comp r) (r.comp s) r (fun _ => rfl) 1).comp
          (telMap (r.comp s) (s.comp r) s (fun _ => rfl) 0) =
          telMap (r.comp s) (r.comp s) (r.comp s) (fun _ => rfl) 1 := by
      ext p
      obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
      rfl
    rw [he]
    exact ⟨(advanceHomotopy (r.comp s)).symm⟩
  right_inv := by
    have he :
        (telMap (r.comp s) (s.comp r) s (fun _ => rfl) 0).comp
          (telMap (s.comp r) (r.comp s) r (fun _ => rfl) 1) =
          telMap (s.comp r) (s.comp r) (s.comp r) (fun _ => rfl) 1 := by
      ext p
      obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
      change chart (s.comp r) (n + 1 + 0) (t, s (r x)) =
        chart (s.comp r) (n + 1) (t, s (r x))
      rfl
    rw [he]
    exact ⟨(advanceHomotopy (s.comp r)).symm⟩

theorem clamp_val (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : (clamp t : ℝ) = t := by
  change ((Set.projIcc 0 1 zero_le_one t : I) : ℝ) = t
  rw [Set.projIcc_of_mem _ ⟨h₀, h₁⟩]

@[simp] theorem clamp_zero : clamp 0 = 0 := clamp_coe 0
@[simp] theorem clamp_one : clamp 1 = 1 := clamp_coe 1

theorem clamp_ge_one {t : ℝ} (h : 1 ≤ t) : clamp t = 1 :=
  Set.projIcc_of_right_le _ h

noncomputable def transportChart {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) :
    C(I × X, Telescope g) where
  toFun := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then chart g n (clamp (2 * (p.1 : ℝ)), p.2)
    else chart g (n + 1) (0, F (clamp (2 - 2 * (p.1 : ℝ)), p.2))
  continuous_toFun := by
    have ht : Continuous (fun p : I × X => (p.1 : ℝ)) := by fun_prop
    apply continuous_if_le ht continuous_const
    · exact ((chart g n).continuous.comp <|
        (continuous_clamp.comp (continuous_const.mul ht)).prodMk continuous_snd).continuousOn
    · exact ((chart g (n + 1)).continuous.comp <|
        continuous_const.prodMk (F.continuous.comp <|
          (continuous_clamp.comp (continuous_const.sub (continuous_const.mul ht))).prodMk
            continuous_snd)).continuousOn
    · intro p hp
      norm_num [hp]
      exact chart_end _ _ _

theorem transportChart_zero {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (x : X) :
    transportChart F n (0, x) = chart g n (0, x) := by
  change (if (0 : ℝ) ≤ 1 / 2 then chart g n (clamp (2 * 0), x)
    else chart g (n + 1) (0, F (clamp (2 - 2 * 0), x))) = _
  norm_num

theorem transportChart_one {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (x : X) :
    transportChart F n (1, x) = chart g (n + 1) (0, f x) := by
  change (if (1 : ℝ) ≤ 1 / 2 then chart g n (clamp (2 * 1), x)
    else chart g (n + 1) (0, F (clamp (2 - 2 * 1), x))) = _
  norm_num

noncomputable def transport {f g : C(X, X)} (F : f.Homotopy g) :
    C(Telescope f, Telescope g) :=
  desc f (transportChart F) (by
    intro n x
    rw [transportChart_one, transportChart_zero])

theorem transport_apply {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (t : I) (x : X) :
    transport F (chart f n (t, x)) =
      if (t : ℝ) ≤ 1 / 2 then chart g n (clamp (2 * (t : ℝ)), x)
      else chart g (n + 1) (0, F (clamp (2 - 2 * (t : ℝ)), x)) := rfl

-- The backward height path of the two successive transports retraces
-- the same homotopy. Scale its parameter to contract the retracing.
noncomputable def cancelChart {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) :
    C(I × (I × X), Telescope f) where
  toFun := fun (s, t, x) =>
    if (t : ℝ) ≤ 1 / 4 then chart f n (clamp (4 * (t : ℝ)), x)
    else chart f (n + 1) (0, F (clamp ((s : ℝ) * min (4 * (t : ℝ) - 1) (2 - 2 * (t : ℝ))), x))
  continuous_toFun := by
    have ht : Continuous (fun p : I × (I × X) => (p.2.1 : ℝ)) := by fun_prop
    have hh : Continuous (fun p : I × (I × X) =>
        (p.1 : ℝ) * min (4 * (p.2.1 : ℝ) - 1) (2 - 2 * (p.2.1 : ℝ))) := by fun_prop
    apply continuous_if_le ht continuous_const
    · exact ((chart f n).continuous.comp <|
        (continuous_clamp.comp (continuous_const.mul ht)).prodMk (by fun_prop)).continuousOn
    · exact ((chart f (n + 1)).continuous.comp <|
        continuous_const.prodMk (F.continuous.comp <|
          (continuous_clamp.comp hh).prodMk (by fun_prop))).continuousOn
    · rintro ⟨s, t, x⟩ ht
      change (t : ℝ) = 1 / 4 at ht
      norm_num [ht]
      exact chart_end f n x

theorem cancel_bottom {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (s : I) (x : X) :
    cancelChart F n (s, 0, x) = chart f n (0, x) := by
  change (if (0 : ℝ) ≤ 1 / 4 then chart f n (clamp (4 * 0), x)
    else chart f (n + 1) (0, F (clamp ((s : ℝ) * min (4 * 0 - 1) (2 - 2 * 0)), x))) = _
  norm_num

theorem cancel_top {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (s : I) (x : X) :
    cancelChart F n (s, 1, x) = chart f (n + 1) (0, f x) := by
  change (if (1 : ℝ) ≤ 1 / 4 then chart f n (clamp (4 * 1), x)
    else chart f (n + 1) (0, F (clamp ((s : ℝ) * min (4 * 1 - 1) (2 - 2 * 1)), x))) = _
  norm_num

theorem cancel_one {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (t : I) (x : X) :
    cancelChart F n (1, t, x) =
      transport F.symm (transport F (chart f n (t, x))) := by
  change (if (t : ℝ) ≤ 1 / 4 then chart f n (clamp (4 * (t : ℝ)), x)
    else chart f (n + 1) (0, F (clamp (1 * min (4 * (t : ℝ) - 1) (2 - 2 * (t : ℝ))), x))) = _
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  rw [transport_apply]
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [if_pos h, transport_apply, clamp_val _ (by linarith) (by linarith)]
    by_cases h' : (t : ℝ) ≤ 1 / 4
    · rw [if_pos h', if_pos (by linarith : 2 * (t : ℝ) ≤ 1 / 2)]
      rw [show (2 : ℝ) * (2 * (t : ℝ)) = 4 * (t : ℝ) by ring]
    · rw [if_neg h', if_neg (by linarith : ¬2 * (t : ℝ) ≤ 1 / 2), one_mul,
        min_eq_left (by linarith)]
      rw [ContinuousMap.Homotopy.symm_apply]
      apply congrArg (fun u : I => chart f (n + 1) (0, F (u, x)))
      apply Subtype.ext
      simp only [unitInterval.coe_symm_eq]
      rw [clamp_val _ (by linarith) (by linarith),
        clamp_val _ (by linarith) (by linarith)]
      ring
  · rw [if_neg h, transport_apply]
    rw [if_neg (by linarith : ¬ (t : ℝ) ≤ 1 / 4), one_mul, min_eq_right (by linarith)]
    exact (transportChart_zero F.symm (n + 1) _).symm

noncomputable def compressChart (f : C(X, X)) (n : ℕ) :
    C(I × (I × X), Telescope f) :=
  ⟨fun (s, t, x) => chart f n (clamp (((1 - (s : ℝ)) + 4 * (s : ℝ)) * (t : ℝ)), x),
    (chart f n).continuous.comp ((continuous_clamp.comp (by fun_prop)).prodMk (by fun_prop))⟩

theorem cancel_zero {f g : C(X, X)} (F : f.Homotopy g) (n : ℕ) (t : I) (x : X) :
    cancelChart F n (0, t, x) = chart f n (clamp (4 * (t : ℝ)), x) := by
  change (if (t : ℝ) ≤ 1 / 4 then chart f n (clamp (4 * (t : ℝ)), x)
    else chart f (n + 1) (0, F (clamp (0 * min (4 * (t : ℝ) - 1) (2 - 2 * (t : ℝ))), x))) = _
  split_ifs with h
  · rfl
  · rw [clamp_ge_one (t := 4 * (t : ℝ)) (by linarith), chart_end]
    simp

noncomputable def compressHomotopy (f : C(X, X)) :
    C(I × Telescope f, Telescope f) :=
  descParam f (compressChart f) (by
    intro s n x
    change chart f n (clamp (((1 - (s : ℝ)) + 4 * (s : ℝ)) * 1), x) =
      chart f (n + 1) (clamp (((1 - (s : ℝ)) + 4 * (s : ℝ)) * 0), f x)
    have hs := s.property.1
    rw [mul_one, clamp_ge_one (by linarith), mul_zero, clamp_zero, chart_end])

theorem transport_inverse {f g : C(X, X)} (F : f.Homotopy g) :
    ((transport F.symm).comp (transport F)).Homotopic (ContinuousMap.id (Telescope f)) := by
  let aux : C(Telescope f, Telescope f) :=
    ⟨fun p => compressHomotopy f (1, p), (compressHomotopy f).continuous.comp (by fun_prop)⟩
  apply ContinuousMap.Homotopic.trans (g := aux)
  · have hc : aux.Homotopy ((transport F.symm).comp (transport F)) := {
      toContinuousMap := descParam f (cancelChart F) (by
        intro s n x
        rw [cancel_top, cancel_bottom])
      map_zero_left := by
        intro p
        obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
        change cancelChart F n (0, t, x) =
          compressHomotopy f (1, chart f n (t, x))
        rw [cancel_zero]
        change chart f n (clamp (4 * (t : ℝ)), x) =
          chart f n (clamp (((1 - (1 : ℝ)) + 4 * 1) * (t : ℝ)), x)
        norm_num
      map_one_left := by
        intro p
        obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
        exact cancel_one F n t x
    }
    exact ⟨hc.symm⟩
  · have hc : (ContinuousMap.id (Telescope f)).Homotopy aux := {
      toContinuousMap := compressHomotopy f
      map_zero_left := by
        intro p
        obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
        change chart f n (clamp (((1 - (0 : ℝ)) + 4 * 0) * (t : ℝ)), x) = chart f n (t, x)
        simp
      map_one_left := fun _ => rfl
    }
    exact ⟨hc.symm⟩

noncomputable def homotopicTelescope {f g : C(X, X)} (F : f.Homotopy g) :
    Telescope f ≃ₕ Telescope g where
  toFun := transport F
  invFun := transport F.symm
  left_inv := transport_inverse F
  right_inv := by simpa only [ContinuousMap.Homotopy.symm_symm] using transport_inverse F.symm

abbrev Ray := Set.Ici (0 : ℝ)

noncomputable def rayChart (n : ℕ) : C(I × X, Ray) :=
  ⟨fun p => ⟨(n : ℝ) + p.1.val, add_nonneg (Nat.cast_nonneg n) p.1.property.1⟩,
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩

noncomputable def toRay (f : C(X, X)) : C(Telescope f, Ray) :=
  desc f rayChart (by
    intro n x
    apply Subtype.ext
    change (n : ℝ) + 1 = (↑(n + 1) : ℝ) + 0
    push_cast
    ring)

def forgetIdentity : C(Telescope (ContinuousMap.id X), X) :=
  desc (ContinuousMap.id X) (fun _ => .snd) (fun _ _ => rfl)

noncomputable def fromRayFun (p : Ray × X) : Telescope (ContinuousMap.id X) :=
  let n := Nat.floor p.1.val
  chart (ContinuousMap.id X) n (clamp (p.1.val - n), p.2)

theorem fromRayFun_eq {p : Ray × X} {n : ℕ} (h₀ : (n : ℝ) ≤ p.1.val)
    (h₁ : p.1.val ≤ (n : ℝ) + 1) :
    fromRayFun p = chart (ContinuousMap.id X) n (clamp (p.1.val - n), p.2) := by
  unfold fromRayFun
  rcases h₁.lt_or_eq with h | h
  · rw [(Nat.floor_eq_iff p.1.property).2 ⟨h₀, h⟩]
  · have hf : Nat.floor p.1.val = n + 1 := by
      rw [h, ← Nat.cast_succ, Nat.floor_natCast]
    rw [hf]
    have hzero : p.1.val - (↑(n + 1) : ℝ) = 0 := by rw [h]; push_cast; ring
    have hone : p.1.val - (n : ℝ) = 1 := by rw [h]; ring
    dsimp only
    rw [hzero, hone, clamp_zero, clamp_one, chart_end]
    rfl

noncomputable def fromRay : C(Ray × X, Telescope (ContinuousMap.id X)) where
  toFun := fromRayFun
  continuous_toFun := by
    let strips (n : ℕ) : Set (Ray × X) :=
      {p | p.1.val ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1)}
    have hr : Continuous (fun p : Ray × X => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hfin : LocallyFinite strips := by
      intro p
      refine ⟨{q | q.1.val < p.1.val + 1}, (isOpen_lt hr continuous_const).mem_nhds ?_, ?_⟩
      · change p.1.val < p.1.val + 1
        linarith
      · refine (Set.finite_Iic (Nat.ceil (p.1.val + 1))).subset ?_
        intro n hn
        obtain ⟨q, hq₁, hq₂⟩ := hn
        have hq : (n : ℝ) ≤ q.1.val := (show q ∈ strips n from hq₁).1
        have hpq : q.1.val < p.1.val + 1 := hq₂
        exact Nat.cast_le.mp (hq.trans (hpq.le.trans (Nat.le_ceil _)))
    have hcover : (⋃ n, strips n) = univ := by
      apply eq_univ_of_forall
      intro p
      exact mem_iUnion.mpr ⟨Nat.floor p.1.val,
        Nat.floor_le p.1.property, (Nat.lt_floor_add_one p.1.val).le⟩
    have hclosed (n : ℕ) : IsClosed (strips n) := isClosed_Icc.preimage hr
    rw [continuous_iff_isClosed]
    intro s hs
    have hcs (n : ℕ) : ContinuousOn fromRayFun (strips n) :=
      ((chart (ContinuousMap.id X) n).continuous.comp
        ((continuous_clamp.comp (hr.sub continuous_const)).prodMk continuous_snd)).continuousOn.congr
        (fun _ hp => fromRayFun_eq hp.1 hp.2)
    have hpre : fromRayFun ⁻¹' s = ⋃ n, (strips n ∩ fromRayFun ⁻¹' s) := by
      rw [← iUnion_inter, hcover, univ_inter]
    rw [hpre]
    apply (hfin.subset (fun _ => inter_subset_left)).isClosed_iUnion
    intro n
    have hc := continuousOn_iff_continuous_domRestrict.mp (hcs n)
    convert (hclosed n).isClosedMap_subtype_val _ (hs.preimage hc) using 1
    ext p
    simp [and_comm]

theorem fromRay_toRay (n : ℕ) (t : I) (x : X) :
    fromRay (toRay (ContinuousMap.id X) (chart (ContinuousMap.id X) n (t, x)), x) =
      chart (ContinuousMap.id X) n (t, x) := by
  change fromRayFun (⟨(n : ℝ) + t.val, _⟩, x) = _
  have ht₀ := t.property.1
  have ht₁ := t.property.2
  rw [fromRayFun_eq (n := n) (by dsimp; linarith) (by dsimp; linarith)]
  change chart (ContinuousMap.id X) n (clamp ((n : ℝ) + t.val - n), x) = _
  rw [show (n : ℝ) + t.val - n = t.val by ring, clamp_coe]

noncomputable def telescopeIdentity : Telescope (ContinuousMap.id X) ≃ₕ X where
  toFun := forgetIdentity
  invFun := ⟨fun x => chart (ContinuousMap.id X) 0 (0, x),
    (chart (ContinuousMap.id X) 0).continuous.comp (continuous_const.prodMk continuous_id)⟩
  left_inv := by
    refine ⟨{
      toFun := fun (s, p) => fromRay (⟨s.val * (toRay (ContinuousMap.id X) p).val,
        mul_nonneg s.property.1 (toRay (ContinuousMap.id X) p).property⟩, forgetIdentity p)
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
    }⟩
    · have ht : Continuous (fun p : I × Telescope (ContinuousMap.id X) =>
          p.1.val * (toRay (ContinuousMap.id X) p.2).val) := by
        exact (continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp ((toRay _).continuous.comp continuous_snd))
      exact fromRay.continuous.comp ((ht.subtype_mk _).prodMk (forgetIdentity.continuous.comp continuous_snd))
    · intro p
      change fromRayFun (⟨(0 : ℝ) * (toRay (ContinuousMap.id X) p).val, _⟩, forgetIdentity p) = _
      simp [fromRayFun]
    · intro p
      obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
      change fromRayFun (⟨(1 : ℝ) * ((n : ℝ) + t.val), _⟩, x) = _
      simp only [one_mul]
      exact fromRay_toRay n t x
  right_inv := by
    exact ContinuousMap.Homotopic.refl _

noncomputable def retractTelescope (s : C(X, Y)) (r : C(Y, X)) (f : C(Y, Y))
    (H : (r.comp s).Homotopy (ContinuousMap.id X)) (F : (s.comp r).Homotopy f) :
    X ≃ₕ Telescope f :=
  ((telescopeIdentity.symm.trans (homotopicTelescope H).symm).trans
    (factorTelescope s r)).trans (homotopicTelescope F)

end OMA.Mo267669

end

/-! ## The product theorem from the two geometric constructions -/

section

open Set Topology unitInterval
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

def IsCellularSelfMap {K : Type u} [TopologicalSpace K] [T2Space K]
    [RelCWComplex (Set.univ : Set K) ∅] (f : C(K, K)) : Prop :=
  ∀ n : ℕ, Set.MapsTo f (RelCWComplex.skeletonLT (Set.univ : Set K) n)
    (RelCWComplex.skeletonLT (Set.univ : Set K) n)

-- The two geometric statements needed by the mapping telescope proof.
def CellularApproximation : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [T2Space K]
    [cw : RelCWComplex (Set.univ : Set K) ∅],
    @RelCWComplex.FiniteDimensional K _ Set.univ ∅ cw →
    ∀ f : C(K, K), ∃ g : C(K, K), IsCellularSelfMap g ∧ f.Homotopic g

def FiniteDimensionalTelescope : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [T2Space K]
    [cw : RelCWComplex (Set.univ : Set K) ∅],
    @RelCWComplex.FiniteDimensional K _ Set.univ ∅ cw →
    ∀ f : C(K, K), IsCellularSelfMap f →
      ∃ (_ : T2Space (Telescope f))
        (cw' : RelCWComplex (Set.univ : Set (Telescope f)) ∅),
        @RelCWComplex.FiniteDimensional (Telescope f) _ Set.univ ∅ cw'

theorem of_domination (cellular : CellularApproximation.{u})
    (telCW : FiniteDimensionalTelescope.{u})
    {U K : Type u} [TopologicalSpace U] [TopologicalSpace K] [T2Space K]
    [ck : RelCWComplex (Set.univ : Set K) ∅]
    (dim : @RelCWComplex.FiniteDimensional K _ Set.univ ∅ ck)
    (s : C(U, K)) (r : C(K, U)) (hr : (r.comp s).Homotopic (ContinuousMap.id U)) :
    OMA.S_mo_267669.HasFiniteDimensionalCWType U := by
  obtain ⟨f, hf, ⟨H⟩⟩ := cellular K dim (s.comp r)
  obtain ⟨ht, cw', hdim⟩ := telCW K dim f hf
  obtain ⟨R⟩ := hr
  exact ⟨Telescope f, inferInstance, ht, cw', hdim, ⟨retractTelescope s r f R H⟩⟩

theorem product_domination_left {X Y K : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    (e : (X × Y) ≃ₕ K) (y : Y) :
    ∃ (s : C(X, K)) (r : C(K, X)), (r.comp s).Homotopic (ContinuousMap.id X) := by
  let i : C(X, X × Y) := (ContinuousMap.id X).prodMk (.const X y)
  refine ⟨e.toFun.comp i, ContinuousMap.fst.comp e.invFun, ?_⟩
  exact
    (ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(X × Y, X))).comp
      (e.left_inv.comp (ContinuousMap.Homotopic.refl i))

theorem product_domination_right {X Y K : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace K]
    (e : (X × Y) ≃ₕ K) (x : X) :
    ∃ (s : C(Y, K)) (r : C(K, Y)), (r.comp s).Homotopic (ContinuousMap.id Y) := by
  let i : C(Y, X × Y) := (ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)
  refine ⟨e.toFun.comp i, ContinuousMap.snd.comp e.invFun, ?_⟩
  exact
    (ContinuousMap.Homotopic.refl (ContinuousMap.snd : C(X × Y, Y))).comp
      (e.left_inv.comp (ContinuousMap.Homotopic.refl i))

theorem product_finiteCWType_of_geometry (cellular : CellularApproximation.{u})
    (telCW : FiniteDimensionalTelescope.{u}) : type_of% @OMA.S_mo_267669.main.{u} := by
  intro X Y _ _ hp
  obtain ⟨K, tK, hK, cw, hdim, ⟨e⟩⟩ := hp
  constructor
  · rintro ⟨y⟩
    obtain ⟨s, r, hr⟩ := product_domination_left e y
    exact of_domination cellular telCW hdim s r hr
  · rintro ⟨x⟩
    obtain ⟨s, r, hr⟩ := product_domination_right e x
    exact of_domination cellular telCW hdim s r hr

end OMA.Mo267669

end

/-! ## Compact subsets meet finitely many open cells -/

section

open Set Topology
open Topology.RelCWComplex

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev AllCells (K : Type u) [TopologicalSpace K] [RelCWComplex (Set.univ : Set K) ∅] :=
  Σ n, cell (Set.univ : Set K) n

theorem eq_cell_of_mem {i j : AllCells K} {x : K}
    (hi : x ∈ openCell i.1 i.2) (hj : x ∈ openCell j.1 j.2) : i = j := by
  by_contra h
  exact (Set.disjoint_left.mp (disjoint_openCell_of_ne h)) hi hj

theorem closedCell_finite_openCells (n : ℕ) (i : cell (Set.univ : Set K) n) :
    ∃ F : Finset (AllCells K), closedCell n i ⊆ ⋃ j ∈ F, openCell j.1 j.2 := by
  classical
  obtain ⟨I, hI⟩ := cellFrontier_subset_finite_openCell n i
  let F : Finset (AllCells K) := insert ⟨n, i⟩ ((Finset.range n).sigma I)
  refine ⟨F, ?_⟩
  rw [← cellFrontier_union_openCell_eq_closedCell]
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨m, hm, j, hj, hxj⟩ := by
      simpa only [empty_union, mem_iUnion, exists_prop] using hI hx
    exact mem_iUnion.2 ⟨⟨m, j⟩, mem_iUnion.2 ⟨by
      simp [F, hm, hj], hxj⟩⟩
  · exact mem_iUnion.2 ⟨⟨n, i⟩, mem_iUnion.2 ⟨by simp [F], hx⟩⟩

theorem compact_meets_finite_cells [T2Space K] {S : Set K} (hS : IsCompact S) :
    {j : AllCells K | (S ∩ openCell j.1 j.2).Nonempty}.Finite := by
  classical
  let U : Set (AllCells K) := {j | (S ∩ openCell j.1 j.2).Nonempty}
  let pick (j : U) : K := j.property.choose
  have hp (j : U) : pick j ∈ S ∩ openCell j.val.1 j.val.2 := j.property.choose_spec
  have hinj : Function.Injective pick := by
    intro i j hij
    apply Subtype.ext
    exact eq_cell_of_mem (hp i).2 (hij.symm ▸ (hp j).2)
  have hclosed (A : Set U) : IsClosed (pick '' A) := by
    apply RelCWComplex.closed' _ (subset_univ _)
    refine ⟨?_, by simp⟩
    intro n i
    obtain ⟨F, hF⟩ := closedCell_finite_openCells n i
    have hsubset : pick '' A ∩ closedCell n i ⊆ pick '' (Subtype.val ⁻¹' (↑F : Set (AllCells K))) := by
      rintro x ⟨⟨j, hj, rfl⟩, hx⟩
      obtain ⟨k, hk, hxk⟩ := by
        simpa only [mem_iUnion, exists_prop] using hF hx
      have he := eq_cell_of_mem (hp j).2 hxk
      refine ⟨j, ?_, rfl⟩
      change j.val ∈ F
      rwa [he]
    exact (((F.finite_toSet.preimage (Set.injOn_of_injective Subtype.val_injective)).image pick).subset
      hsubset).isClosed
  have hrange : IsClosed (range pick) := by simpa only [image_univ] using hclosed univ
  have hcomp : IsCompact (range pick) := hS.of_isClosed_subset hrange (by
    rintro _ ⟨j, rfl⟩
    exact (hp j).1)
  have hdisc : IsDiscrete (range pick) := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    rintro x ⟨j, rfl⟩
    let A : Set U := {j}ᶜ
    refine ⟨(pick '' A)ᶜ, (hclosed A).isOpen_compl, ?_⟩
    ext a
    simp only [mem_inter_iff, mem_range, mem_compl_iff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨hk, ⟨k, rfl⟩⟩
      by_contra hne
      exact hk ⟨k, by
        simp only [A, mem_compl_iff, mem_singleton_iff]
        exact fun he => hne (congrArg pick he), rfl⟩
    · rintro rfl
      exact ⟨fun ⟨k, hk, hkj⟩ => hk (hinj hkj), ⟨j, rfl⟩⟩
  have hfin : (range pick).Finite := hcomp.finite hdisc
  haveI : Finite (range pick) := Set.finite_coe_iff.mpr hfin
  let embed (j : U) : range pick := ⟨pick j, ⟨j, rfl⟩⟩
  haveI : Finite U := Finite.of_injective embed (fun _ _ h => hinj (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp ‹Finite U›

end OMA.Mo267669

end

/-! ## The telescope is Hausdorff -/

section

open Set Topology Filter unitInterval
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {X : Type u} [TopologicalSpace X] (f : C(X, X))

noncomputable def canonicalStage : Stages X → Stages X
  | (n, t, x) => if t = 1 then (n + 1, 0, f x) else (n, t, x)

noncomputable def canonical : Telescope f → Stages X :=
  Quot.lift (canonicalStage f) (by
    rintro _ _ ⟨n, x, rfl, rfl⟩
    simp [canonicalStage, zero_ne_one])

theorem canonical_of_ne_top (n : ℕ) (t : I) (x : X) (ht : t ≠ 1) :
    canonical f (chart f n (t, x)) = (n, t, x) := by
  change canonicalStage f (n, t, x) = _
  simp [canonicalStage, ht]

theorem exists_canonical (p : Telescope f) :
    ∃ (n : ℕ) (t : I) (x : X), t ≠ 1 ∧ chart f n (t, x) = p := by
  obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
  by_cases h : t = 1
  · subst t
    exact ⟨n + 1, 0, f x, zero_ne_one, (chart_end _ _ _).symm⟩
  · exact ⟨n, t, x, h, rfl⟩

def gluedSet (U : ℕ → Set (I × X))
    (h : ∀ n x, (1, x) ∈ U n ↔ (0, f x) ∈ U (n + 1)) : Set (Telescope f) :=
  {q | Quot.lift (fun p : Stages X => p.2 ∈ U p.1) (by
    rintro _ _ ⟨n, x, rfl, rfl⟩
    exact propext (h n x)) q}

@[simp] theorem mem_gluedSet_chart (U : ℕ → Set (I × X))
    (h : ∀ n x, (1, x) ∈ U n ↔ (0, f x) ∈ U (n + 1)) (n : ℕ) (t : I) (x : X) :
    chart f n (t, x) ∈ gluedSet f U h ↔ (t, x) ∈ U n :=
  Iff.rfl

theorem isOpen_gluedSet (U : ℕ → Set (I × X))
    (h : ∀ n x, (1, x) ∈ U n ↔ (0, f x) ∈ U (n + 1))
    (hU : ∀ n, IsOpen (U n)) : IsOpen (gluedSet f U h) := by
  rw [← (isQuotientMap_quot_mk (r := telescopeRel f)).isCoinducing.isOpen_preimage]
  have he : Quot.mk (telescopeRel f) ⁻¹' gluedSet f U h =
      ⋃ n : ℕ, (Prod.fst ⁻¹' {n}) ∩ (Prod.snd ⁻¹' U n) := by
    ext p
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff]
    change p.2 ∈ U p.1 ↔ _
    simp
  rw [he]
  exact isOpen_iUnion fun n =>
    ((isOpen_discrete {n}).preimage continuous_fst).inter ((hU n).preimage continuous_snd)

def collarPred (n : ℕ) (U : Set X) (m : ℕ) : Set (I × X) :=
  {p | (m = n ∧ (p.1 : ℝ) < 1 / 2 ∧ p.2 ∈ U) ∨
    (m + 1 = n ∧ 1 / 2 < (p.1 : ℝ) ∧ f p.2 ∈ U)}

def collar (n : ℕ) (U : Set X) : Set (Telescope f) :=
  gluedSet f (collarPred f n U) (by
    intro m x
    change ((m = n ∧ (1 : ℝ) < 1 / 2 ∧ x ∈ U) ∨
      (m + 1 = n ∧ (1 : ℝ) / 2 < 1 ∧ f x ∈ U)) ↔
      ((m + 1 = n ∧ (0 : ℝ) < 1 / 2 ∧ f x ∈ U) ∨
      (m + 1 + 1 = n ∧ (1 : ℝ) / 2 < 0 ∧ f (f x) ∈ U))
    norm_num)

theorem isOpen_collar (n : ℕ) {U : Set X} (hU : IsOpen U) : IsOpen (collar f n U) := by
  apply isOpen_gluedSet
  intro m
  have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (isOpen_const.inter ((isOpen_lt ht continuous_const).inter
      (hU.preimage continuous_snd))).union
    (isOpen_const.inter ((isOpen_lt continuous_const ht).inter
      (hU.preimage (f.continuous.comp continuous_snd))))

theorem mem_collar_chart_zero (n : ℕ) (U : Set X) (x : X) :
    chart f n (0, x) ∈ collar f n U ↔ x ∈ U := by
  change ((n = n ∧ (0 : ℝ) < 1 / 2 ∧ x ∈ U) ∨
    (n + 1 = n ∧ (1 : ℝ) / 2 < 0 ∧ f x ∈ U)) ↔ x ∈ U
  norm_num

theorem collar_disjoint (n : ℕ) {U V : Set X} (hUV : Disjoint U V) :
    Disjoint (collar f n U) (collar f n V) := by
  rw [Set.disjoint_left] at hUV ⊢
  intro p hU hV
  obtain ⟨⟨m, t, x⟩, rfl⟩ := Quot.exists_rep p
  change (m = n ∧ (t : ℝ) < 1 / 2 ∧ x ∈ U) ∨
    (m + 1 = n ∧ 1 / 2 < (t : ℝ) ∧ f x ∈ U) at hU
  change (m = n ∧ (t : ℝ) < 1 / 2 ∧ x ∈ V) ∨
    (m + 1 = n ∧ 1 / 2 < (t : ℝ) ∧ f x ∈ V) at hV
  rcases hU with ⟨_, hu, hx⟩ | ⟨_, hu, hx⟩ <;>
    rcases hV with ⟨_, hv, hy⟩ | ⟨_, hv, hy⟩
  · exact hUV hx hy
  · exact lt_asymm hu hv
  · exact lt_asymm hv hu
  · exact hUV hx hy

abbrev Inner (X : Type u) := {p : I × X | (0 : ℝ) < p.1 ∧ (p.1 : ℝ) < 1}

def innerPred (n : ℕ) (U : Set (I × X)) (m : ℕ) : Set (I × X) :=
  {p | m = n ∧ (0 : ℝ) < p.1 ∧ (p.1 : ℝ) < 1 ∧ p ∈ U}

def innerSet (n : ℕ) (U : Set (I × X)) : Set (Telescope f) :=
  gluedSet f (innerPred n U) (by
    intro m x
    change (m = n ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < 1 ∧ (1, x) ∈ U) ↔
      (m + 1 = n ∧ (0 : ℝ) < 0 ∧ (0 : ℝ) < 1 ∧ (0, f x) ∈ U)
    norm_num)

theorem isOpen_innerSet (n : ℕ) {U : Set (I × X)} (hU : IsOpen U) :
    IsOpen (innerSet f n U) := by
  apply isOpen_gluedSet
  intro m
  have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact isOpen_const.inter ((isOpen_lt continuous_const ht).inter
    ((isOpen_lt ht continuous_const).inter hU))

theorem innerSet_disjoint (n : ℕ) {U V : Set (I × X)} (hUV : Disjoint U V) :
    Disjoint (innerSet f n U) (innerSet f n V) := by
  rw [Set.disjoint_left] at hUV ⊢
  intro p hU hV
  obtain ⟨⟨m, t, x⟩, rfl⟩ := Quot.exists_rep p
  exact hUV (show (t, x) ∈ U from hU.2.2.2) (show (t, x) ∈ V from hV.2.2.2)

theorem inner_embedding (n : ℕ) : IsOpenEmbedding (fun p : Inner X => chart f n p.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (chart f n).continuous.comp continuous_subtype_val
  · intro p q h
    have hp : p.val.1 ≠ 1 := by
      intro e
      have hlt := p.property.2
      rw [e] at hlt
      exact (lt_irrefl (1 : ℝ)) hlt
    have hq : q.val.1 ≠ 1 := by
      intro e
      have hlt := q.property.2
      rw [e] at hlt
      exact (lt_irrefl (1 : ℝ)) hlt
    apply Subtype.ext
    have he := congrArg (canonical f) h
    change canonical f (chart f n (p.val.1, p.val.2)) =
      canonical f (chart f n (q.val.1, q.val.2)) at he
    rw [canonical_of_ne_top f n _ _ hp, canonical_of_ne_top f n _ _ hq] at he
    exact congrArg Prod.snd he
  · intro U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have he : (fun p : Inner X => chart f n p.val) '' (Subtype.val ⁻¹' V) =
        innerSet f n V := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨rfl, q.property.1, q.property.2, hq⟩
      · intro hp
        obtain ⟨⟨m, t, x⟩, rfl⟩ := Quot.exists_rep p
        change m = n ∧ (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1 ∧ (t, x) ∈ V at hp
        obtain ⟨rfl, h₀, h₁, hV⟩ := hp
        exact ⟨⟨(t, x), h₀, h₁⟩, hV, rfl⟩
    rw [he]
    exact isOpen_innerSet f n hV

theorem level_embedding (n : ℕ) : IsEmbedding (fun x : X => chart f n (0, x)) := by
  have hc : Continuous (fun x : X => chart f n (0, x)) :=
    (chart f n).continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨⟨le_antisymm hc.le_induced ?_⟩, ?_⟩
  · intro U hU
    exact ⟨collar f n U, isOpen_collar f n hU,
      Set.ext fun x => mem_collar_chart_zero f n U x⟩
  · intro x y h
    have he := congrArg (canonical f) h
    rw [canonical_of_ne_top f n _ _ zero_ne_one, canonical_of_ne_top f n _ _ zero_ne_one] at he
    exact congrArg (fun p : Stages X => p.2.2) he

theorem telescope_t2 [T2Space X] : T2Space (Telescope f) := by
  constructor
  intro p q hpq
  by_cases h : toRay f p = toRay f q
  · obtain ⟨n, t, x, ht, rfl⟩ := exists_canonical f p
    obtain ⟨m, u, y, hu, rfl⟩ := exists_canonical f q
    have hnt : (n : ℝ) + (t : ℝ) = (m : ℝ) + (u : ℝ) := congrArg Subtype.val h
    have ht' : (t : ℝ) < 1 :=
      lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
    have hu' : (u : ℝ) < 1 :=
      lt_of_le_of_ne u.property.2 (fun e => hu (Subtype.ext e))
    have hnat : n = m := by
      have hn : Nat.floor ((n : ℝ) + (t : ℝ)) = n :=
        (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) t.property.1)).2
          ⟨by have := t.property.1; linarith, by linarith⟩
      have hm : Nat.floor ((m : ℝ) + (u : ℝ)) = m :=
        (Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) u.property.1)).2
          ⟨by have := u.property.1; linarith, by linarith⟩
      exact hn.symm.trans ((congrArg Nat.floor hnt).trans hm)
    subst m
    have htu : t = u := Subtype.ext (by linarith)
    subst u
    have hxy : x ≠ y := fun e => hpq (by rw [e])
    by_cases hz : t = 0
    · subst t
      obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hxy
      exact ⟨collar f n U, collar f n V, isOpen_collar f n hU, isOpen_collar f n hV,
        (mem_collar_chart_zero f n U x).2 hx, (mem_collar_chart_zero f n V y).2 hy,
        collar_disjoint f n hd⟩
    · have hpos : (0 : ℝ) < (t : ℝ) :=
        lt_of_le_of_ne t.property.1 (fun e => hz (Subtype.ext e.symm))
      obtain ⟨U, V, hU, hV, hx, hy, hd⟩ :=
        t2_separation (show (t, x) ≠ (t, y) from fun e => hxy (congrArg Prod.snd e))
      exact ⟨innerSet f n U, innerSet f n V, isOpen_innerSet f n hU,
        isOpen_innerSet f n hV, ⟨rfl, hpos, ht', hx⟩,
        ⟨rfl, hpos, ht', hy⟩, innerSet_disjoint f n hd⟩
  · obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := t2_separation h
    exact ⟨toRay f ⁻¹' U, toRay f ⁻¹' V, hU.preimage (toRay f).continuous,
      hV.preimage (toRay f).continuous, hp, hq, Set.disjoint_left.2 fun _ hy hz =>
        Set.disjoint_left.1 hd hy hz⟩

end OMA.Mo267669

end

/-! ## The weak CW topology after taking a product with the interval -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u v

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev Disk (n : ℕ) := closedBall (0 : Fin n → ℝ) 1

def cellCover : (Σ j : AllCells K, Disk j.1) → K :=
  fun ⟨⟨n, i⟩, x⟩ => map n i x.val

theorem quotient_cellCover : IsQuotientMap (cellCover (K := K)) := by
  have surj : Function.Surjective (cellCover (K := K)) := by
    intro x
    have hall := RelCWComplex.union (C := (Set.univ : Set K)) (D := ∅)
    rw [empty_union] at hall
    have hx : x ∈ ⋃ n, ⋃ i : cell (Set.univ : Set K) n, closedCell n i :=
      hall.symm ▸ mem_univ _
    obtain ⟨n, i, y, hy, rfl⟩ := by simpa only [mem_iUnion] using hx
    exact ⟨⟨⟨n, i⟩, ⟨y, hy⟩⟩, rfl⟩
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, surj⟩
  intro U
  constructor
  · intro hU
    rw [← isClosed_compl_iff]
    have hc : IsClosed (cellCover (K := K) ⁻¹' Uᶜ) := hU.isClosed_compl
    exact (RelCWComplex.closed (Set.univ : Set K) Uᶜ (subset_univ _)).2 ⟨by
      intro n i
      let inc : Disk n → Σ j : AllCells K, Disk j.1 := fun v => ⟨⟨n, i⟩, v⟩
      have hinc : Continuous inc :=
        @continuous_sigmaMk (AllCells K) (fun j => (Disk j.1 : Type)) _ ⟨n, i⟩
      have hc' : IsClosed (inc ⁻¹' (cellCover (K := K) ⁻¹' Uᶜ)) :=
        hc.preimage hinc
      let g : Disk n → K := fun x => map n i x.val
      have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn n i)
      have he : g '' (inc ⁻¹' (cellCover (K := K) ⁻¹' Uᶜ)) = Uᶜ ∩ closedCell n i := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨hy, ⟨y.val, y.property, rfl⟩⟩
        · rintro ⟨hx, y, hy, rfl⟩
          exact ⟨⟨y, hy⟩, hx, rfl⟩
      rw [← he]
      exact (hc'.isCompact.image hg).isClosed, by simp⟩
  · intro hU
    exact hU.preimage (continuous_sigma fun j =>
      continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn j.1 j.2))

-- Compact intervals can be multiplied into the CW quotient without changing
-- its final topology. This is used to test each entire prism by its disk.
theorem closed_of_cylinder_disks {A : Set (I × K)}
    (h : ∀ (n : ℕ) (i : cell (Set.univ : Set K) n),
      IsClosed {p : I × Disk n | (p.1, map n i p.2.val) ∈ A}) :
    IsClosed A := by
  rw [← isOpen_compl_iff]
  rw [isOpen_iff_continuous_mem]
  apply (quotient_cellCover (K := K)).continuous_lift_prod_right
  rw [continuous_Prop]
  have hS : IsClosed {p : I × (Σ j : AllCells K, Disk j.1) |
      (p.1, cellCover p.2) ∈ A} := by
    let sw : (I × (Σ j : AllCells K, Disk j.1)) →
        (Σ j : AllCells K, I × Disk j.1) := fun p => ⟨p.2.1, p.1, p.2.2⟩
    have hsw : Continuous sw := by
      have hrev : Continuous (fun p : Σ j : AllCells K, Disk j.1 × I => ⟨p.1, p.2.swap⟩ :
          (Σ j : AllCells K, Disk j.1 × I) → (Σ j : AllCells K, I × Disk j.1)) :=
        continuous_sigma fun _ => continuous_sigmaMk.comp continuous_swap
      let e : (Σ j : AllCells K, Disk j.1) × I ≃ₜ (Σ j : AllCells K, Disk j.1 × I) :=
        Homeomorph.sigmaProdDistrib
      exact hrev.comp (e.continuous.comp continuous_swap)
    have hs : IsClosed {p : Σ j : AllCells K, I × Disk j.1 |
        (p.2.1, map p.1.1 p.1.2 p.2.2.val) ∈ A} := by
      rw [← isOpen_compl_iff]
      rw [isOpen_iff_continuous_mem, continuous_sigma_iff]
      intro j
      rw [continuous_Prop]
      exact (h j.1 j.2).isOpen_compl
    exact hs.preimage hsw
  exact hS.isOpen_compl

end OMA.Mo267669

end

/-! ## Horizontal and vertical cells in the telescope -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev Cube (d : ℕ) := Fin d → ℝ

def OpenCube (d : ℕ) : Set (Cube d) := ball 0 1

def CubeTail (d : ℕ) (x : Cube (d + 1)) : Cube d := fun i => x i.succ

noncomputable def prismTime (d : ℕ) (x : Cube (d + 1)) : I :=
  clamp ((x 0 + 1) / 2)

theorem tail_openCube (d : ℕ) {x : Cube (d + 1)} (hx : x ∈ OpenCube (d + 1)) :
    CubeTail d x ∈ OpenCube d := by
  simp only [OpenCube, ball_pi _ zero_lt_one, mem_pi, mem_univ, forall_const] at hx ⊢
  exact fun i => hx i.succ

theorem tail_disk (d : ℕ) {x : Cube (d + 1)} (hx : x ∈ closedBall 0 1) :
    CubeTail d x ∈ closedBall 0 1 := by
  simp only [closedBall_pi _ zero_le_one, mem_pi, mem_univ, forall_const] at hx ⊢
  exact fun i => hx i.succ

theorem head_openCube (d : ℕ) {x : Cube (d + 1)} (hx : x ∈ OpenCube (d + 1)) :
    -1 < x 0 ∧ x 0 < 1 := by
  simp only [OpenCube, ball_pi _ zero_lt_one, mem_pi, mem_univ, forall_const] at hx
  simpa [Real.ball_eq_Ioo] using hx 0

theorem head_disk (d : ℕ) {x : Cube (d + 1)} (hx : x ∈ closedBall 0 1) :
    -1 ≤ x 0 ∧ x 0 ≤ 1 := by
  simp only [closedBall_pi _ zero_le_one, mem_pi, mem_univ, forall_const] at hx
  simpa [Real.closedBall_eq_Icc] using hx 0

theorem prismTime_val (d : ℕ) {x : Cube (d + 1)} (hx : x ∈ closedBall 0 1) :
    (prismTime d x : ℝ) = (x 0 + 1) / 2 := by
  have h := head_disk d hx
  exact clamp_val _ (by linarith [h.1]) (by linarith [h.2])

theorem cons_mem_disk (d : ℕ) (t : I) (v : Disk d) :
    (Fin.cons (2 * (t : ℝ) - 1) v.val : Cube (d + 1)) ∈ closedBall 0 1 := by
  have hv := v.property
  simp only [closedBall_pi _ zero_le_one, mem_pi, mem_univ, forall_const] at hv ⊢
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero, Pi.zero_apply, Real.closedBall_eq_Icc, zero_sub, zero_add, mem_Icc]
    exact ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
  · simpa only [Fin.cons_succ, Pi.zero_apply] using hv i

theorem cons_mem_openCube (d : ℕ) (t : I) (v : Cube d)
    (h₀ : (0 : ℝ) < t) (h₁ : (t : ℝ) < 1) (hv : v ∈ OpenCube d) :
    (Fin.cons (2 * (t : ℝ) - 1) v : Cube (d + 1)) ∈ OpenCube (d + 1) := by
  simp only [OpenCube, ball_pi _ zero_lt_one, mem_pi, mem_univ, forall_const] at hv ⊢
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero, Pi.zero_apply, Real.ball_eq_Ioo, zero_sub, zero_add, mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · simpa only [Fin.cons_succ, Pi.zero_apply] using hv i

theorem prismTime_cons (d : ℕ) (t : I) (v : Cube d) :
    prismTime d (Fin.cons (2 * (t : ℝ) - 1) v) = t := by
  change clamp ((((Fin.cons (2 * (t : ℝ) - 1) v : Cube (d + 1)) 0) + 1) / 2) = t
  rw [Fin.cons_zero, show (2 * (t : ℝ) - 1 + 1) / 2 = (t : ℝ) by ring, clamp_coe]

theorem tail_cons (d : ℕ) (a : ℝ) (v : Cube d) : CubeTail d (Fin.cons a v) = v := by
  funext i
  exact Fin.cons_succ _ _ _

theorem cell_open_embedding (j : AllCells K) :
    IsEmbedding (fun p : OpenCube j.1 => map j.1 j.2 p.val) := by
  let e : PartialHomeomorph (Cube j.1) K :=
    ⟨map j.1 j.2,
      by
        rw [source_eq]
        exact (RelCWComplex.continuousOn _ _).mono ball_subset_closedBall,
      RelCWComplex.continuousOn_symm _ _⟩
  have he : e.source = OpenCube j.1 := source_eq _ _
  exact e.isEmbedding_restrict.comp (Homeomorph.setCongr he.symm).isEmbedding

abbrev PrismTag (K : Type u) [TopologicalSpace K] [RelCWComplex (Set.univ : Set K) ∅] :=
  (ℕ × AllCells K) ⊕ (ℕ × AllCells K)

def prismDim : PrismTag K → ℕ
  | .inl (_, j) => j.1
  | .inr (_, j) => j.1 + 1

noncomputable def prismMap (f : C(K, K)) :
    (c : PrismTag K) → Cube (prismDim c) → Telescope f
  | .inl (n, j) => fun x => chart f n (0, map j.1 j.2 x)
  | .inr (n, j) => fun x =>
    chart f n (prismTime j.1 x, map j.1 j.2 (CubeTail j.1 x))

theorem prismMap_continuousOn (f : C(K, K)) (c : PrismTag K) :
    ContinuousOn (prismMap f c) (closedBall 0 1) := by
  rcases c with ⟨n, j⟩ | ⟨n, j⟩
  · exact (chart f n).continuous.comp_continuousOn
      (continuousOn_const.prodMk (RelCWComplex.continuousOn _ _))
  · have ht : Continuous (CubeTail j.1) := continuous_pi fun i => continuous_apply i.succ
    have hc : Continuous (prismTime j.1) :=
      continuous_clamp.comp (by fun_prop)
    exact (chart f n).continuous.comp_continuousOn <|
      hc.continuousOn.prodMk ((RelCWComplex.continuousOn _ _).comp ht.continuousOn
        (fun _ hx => tail_disk _ hx))

theorem prismMap_open_embedding (f : C(K, K)) (c : PrismTag K) :
    IsEmbedding (fun x : OpenCube (prismDim c) => prismMap f c x.val) := by
  rcases c with ⟨n, j⟩ | ⟨n, j⟩
  · exact (level_embedding f n).comp (cell_open_embedding j)
  · let split (x : OpenCube (j.1 + 1)) : I × (OpenCube j.1) :=
      (prismTime j.1 x.val, ⟨CubeTail j.1 x.val, tail_openCube _ x.property⟩)
    have hsplit : IsEmbedding split := by
      have hC : Continuous split := by
        apply Continuous.prodMk
        · exact continuous_clamp.comp
            ((((continuous_apply 0).comp continuous_subtype_val).add continuous_const).div_const 2)
        · exact (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val).subtype_mk _
      let assemble (p : I × OpenCube j.1) : Cube (j.1 + 1) :=
        Fin.cons (2 * (p.1 : ℝ) - 1) p.2.val
      have hA : Continuous assemble := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · change Continuous (fun p : I × OpenCube j.1 => 2 * (p.1 : ℝ) - 1)
          fun_prop
        · change Continuous (fun p : I × OpenCube j.1 => p.2.val k)
          exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_snd)
      have he : assemble ∘ split = (Subtype.val : OpenCube (j.1 + 1) → Cube (j.1 + 1)) := by
        funext p i
        refine Fin.cases ?_ (fun k => ?_) i
        · change 2 * (prismTime j.1 p.val : ℝ) - 1 = p.val 0
          rw [prismTime_val _ (ball_subset_closedBall p.property)]
          ring
        · rfl
      apply IsEmbedding.of_comp hC hA
      rw [he]
      exact IsEmbedding.subtypeVal
    let pair (p : I × OpenCube j.1) : I × K := (p.1, map j.1 j.2 p.2.val)
    have hpair : IsEmbedding pair := IsEmbedding.id.prodMap (cell_open_embedding j)
    let into (x : OpenCube (j.1 + 1)) : Inner K :=
      ⟨pair (split x), by
        have h := head_openCube j.1 x.property
        change (0 : ℝ) < (prismTime j.1 x.val : ℝ) ∧ (prismTime j.1 x.val : ℝ) < 1
        rw [prismTime_val _ (ball_subset_closedBall x.property)]
        exact ⟨by linarith [h.1], by linarith [h.2]⟩⟩
    have hinto : IsEmbedding into := IsEmbedding.subtypeVal.of_comp_iff.mp (hpair.comp hsplit)
    exact (inner_embedding f n).isEmbedding.comp hinto

end OMA.Mo267669

end

/-! ## The prism cells partition the telescope -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K]
variable (f : C(K, K))

theorem chart_injective_before_top {n m : ℕ} {t t' : I} {x x' : K}
    (h : t ≠ 1) (h' : t' ≠ 1)
    (he : chart f n (t, x) = chart f m (t', x')) : (n, t, x) = (m, t', x') := by
  have hc := congrArg (canonical f) he
  rwa [canonical_of_ne_top f _ _ _ h, canonical_of_ne_top f _ _ _ h'] at hc

variable [RelCWComplex (Set.univ : Set K) ∅]

def prismOpen (c : PrismTag K) := prismMap f c '' OpenCube (prismDim c)

def prismClosed (c : PrismTag K) := prismMap f c '' closedBall 0 1

def baseAt (n : ℕ) (x : K) := chart f n (0, x)

def innerTimes : Set I := {t | (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 1}

theorem prismOpen_horizontal (n : ℕ) (j : AllCells K) :
    prismOpen f (.inl (n, j)) = baseAt f n '' openCell j.1 j.2 := by
  rw [openCell, image_image]
  rfl

theorem prismClosed_horizontal (n : ℕ) (j : AllCells K) :
    prismClosed f (.inl (n, j)) = baseAt f n '' closedCell j.1 j.2 := by
  rw [closedCell, image_image]
  rfl

theorem prismOpen_vertical (n : ℕ) (j : AllCells K) :
    prismOpen f (.inr (n, j)) = chart f n '' (innerTimes ×ˢ openCell j.1 j.2) := by
  apply subset_antisymm
  · rintro p ⟨v, hv, rfl⟩
    refine ⟨(prismTime j.1 v, map j.1 j.2 (CubeTail j.1 v)), ⟨?_, ?_⟩, rfl⟩
    · have h := head_openCube j.1 hv
      change (0 : ℝ) < (prismTime j.1 v : ℝ) ∧ (prismTime j.1 v : ℝ) < 1
      rw [prismTime_val _ (ball_subset_closedBall hv)]
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · exact ⟨CubeTail j.1 v, tail_openCube _ hv, rfl⟩
  · rintro p ⟨⟨t, _⟩, ⟨ht, v, hv, rfl⟩, rfl⟩
    refine ⟨Fin.cons (2 * (t : ℝ) - 1) v, cons_mem_openCube _ t v ht.1 ht.2 hv, ?_⟩
    change chart f n
      (prismTime j.1 (Fin.cons (2 * (t : ℝ) - 1) v),
        map j.1 j.2 (CubeTail j.1 (Fin.cons (2 * (t : ℝ) - 1) v))) = _
    rw [prismTime_cons, tail_cons]

theorem prismClosed_vertical (n : ℕ) (j : AllCells K) :
    prismClosed f (.inr (n, j)) =
      chart f n '' (univ ×ˢ closedCell j.1 j.2) := by
  apply subset_antisymm
  · rintro p ⟨v, hv, rfl⟩
    exact ⟨(prismTime j.1 v, map j.1 j.2 (CubeTail j.1 v)), ⟨mem_univ _, ⟨_, tail_disk _ hv, rfl⟩⟩,
      rfl⟩
  · rintro p ⟨⟨t, _⟩, ⟨_, v, hv, rfl⟩, rfl⟩
    refine ⟨Fin.cons (2 * (t : ℝ) - 1) v, cons_mem_disk _ t ⟨v, hv⟩, ?_⟩
    change chart f n
      (prismTime j.1 (Fin.cons (2 * (t : ℝ) - 1) v),
        map j.1 j.2 (CubeTail j.1 (Fin.cons (2 * (t : ℝ) - 1) v))) = _
    rw [prismTime_cons, tail_cons]

theorem innerTime_ne_top {t : I} (ht : t ∈ innerTimes) : t ≠ 1 := by
  intro he
  exact (lt_irrefl (1 : ℝ)) (he ▸ ht).2

theorem prismOpen_pairwise :
    (univ : Set (PrismTag K)).PairwiseDisjoint (prismOpen f) := by
  intro c _ c' _ hne
  change Disjoint (prismOpen f c) (prismOpen f c')
  rw [Set.disjoint_left]
  rintro p hp hq
  rcases c with ⟨n, j⟩ | ⟨n, j⟩ <;> rcases c' with ⟨m, k⟩ | ⟨m, k⟩
  · rw [prismOpen_horizontal] at hp hq
    obtain ⟨x, hx, rfl⟩ := hp
    obtain ⟨y, hy, he⟩ := hq
    have hc := chart_injective_before_top f zero_ne_one zero_ne_one he
    obtain ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩ := Prod.mk.inj hc
    exact hne (congrArg (fun c => Sum.inl (n, c)) (eq_cell_of_mem hx hy))
  · rw [prismOpen_horizontal] at hp
    rw [prismOpen_vertical] at hq
    obtain ⟨x, _, rfl⟩ := hp
    obtain ⟨⟨t, y⟩, ⟨ht, _⟩, he⟩ := hq
    have hc := chart_injective_before_top f (innerTime_ne_top ht) zero_ne_one he
    have ht0 := congrArg (fun p : Stages K => p.2.1) hc
    exact (lt_irrefl (0 : ℝ)) (ht0 ▸ ht).1
  · rw [prismOpen_vertical] at hp
    rw [prismOpen_horizontal] at hq
    obtain ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩ := hp
    obtain ⟨y, _, he⟩ := hq
    have hc := chart_injective_before_top f (innerTime_ne_top ht) zero_ne_one he.symm
    have ht0 := congrArg (fun p : Stages K => p.2.1) hc
    exact (lt_irrefl (0 : ℝ)) (ht0 ▸ ht).1
  · rw [prismOpen_vertical] at hp hq
    obtain ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩ := hp
    obtain ⟨⟨t', y⟩, ⟨ht', hy⟩, he⟩ := hq
    have hc := chart_injective_before_top f (innerTime_ne_top ht') (innerTime_ne_top ht) he
    obtain ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩ := Prod.mk.inj hc
    exact hne (congrArg (fun c => Sum.inr (n, c)) (eq_cell_of_mem hx hy))

theorem prismClosed_covers (p : Telescope f) :
    ∃ c : PrismTag K, p ∈ prismClosed f c := by
  obtain ⟨⟨n, t, x⟩, rfl⟩ := Quot.exists_rep p
  have hu := RelCWComplex.union (C := (Set.univ : Set K)) (D := ∅)
  rw [empty_union] at hu
  have hx : x ∈ ⋃ d, ⋃ i : cell (Set.univ : Set K) d, closedCell d i :=
    hu.symm ▸ mem_univ _
  obtain ⟨d, i, hi⟩ := by simpa only [mem_iUnion] using hx
  exact ⟨.inr (n, ⟨d, i⟩), (prismClosed_vertical f _ _).symm ▸
    ⟨(t, x), ⟨mem_univ _, hi⟩, rfl⟩⟩

theorem prismClosed_detect [T2Space K] {A : Set (Telescope f)}
    (h : ∀ c : PrismTag K, IsClosed (A ∩ prismClosed f c)) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_continuous_mem, (isQuotientMap_quot_mk
    (r := telescopeRel f)).continuous_iff]
  apply continuous_prod_of_discrete_left.mpr
  intro n
  rw [continuous_Prop]
  have hc : IsClosed ((chart f n) ⁻¹' A) := by
    apply closed_of_cylinder_disks
    intro d i
    have he : Continuous (fun p : I × Disk d => chart f n (p.1, map d i p.2.val)) :=
      (chart f n).continuous.comp <| continuous_fst.prodMk
        ((continuousOn_iff_continuous_domRestrict.mp (RelCWComplex.continuousOn d i)).comp continuous_snd)
    have hsub (p : I × Disk d) : chart f n (p.1, map d i p.2.val) ∈ prismClosed f (.inr (n, ⟨d, i⟩)) := by
      rw [prismClosed_vertical]
      exact ⟨(p.1, map d i p.2.val), ⟨mem_univ _, ⟨_, p.2.property, rfl⟩⟩, rfl⟩
    convert (h (.inr (n, ⟨d, i⟩))).preimage he using 1
    ext p
    exact ⟨fun hp => ⟨hp, hsub p⟩, fun hp => hp.1⟩
  exact hc.isOpen_compl

end OMA.Mo267669

end

/-! ## The finite-dimensional CW structure of a cellular telescope -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u v

variable {K : Type u} [TopologicalSpace K]
variable [RelCWComplex (Set.univ : Set K) ∅]

theorem compact_skeletal_cover [T2Space K] {S : Set K} (hS : IsCompact S) {d : ℕ}
    (hsub : S ⊆ skeletonLT (Set.univ : Set K) d) :
    ∃ J : Set (AllCells K), J.Finite ∧
      ∀ x ∈ S, ∃ j ∈ J, j.1 < d ∧ x ∈ closedCell j.1 j.2 := by
  refine ⟨{j | (S ∩ openCell j.1 j.2).Nonempty}, compact_meets_finite_cells hS, ?_⟩
  intro x hx
  rcases RelCWComplex.mem_skeletonLT_iff.mp (hsub hx) with he | ⟨n, hn, i, hi⟩
  · exact he.elim
  · exact ⟨⟨n, i⟩, ⟨x, hx, hi⟩, by exact_mod_cast hn, openCell_subset_closedCell _ _ hi⟩

theorem tail_sphere_of_inner (d : ℕ) {v : Cube (d + 1)}
    (hv : v ∈ sphere 0 1) (ht : prismTime d v ∈ innerTimes) :
    CubeTail d v ∈ sphere 0 1 := by
  have hc := sphere_subset_closedBall hv
  have htail := tail_disk _ hc
  have htime : (prismTime d v : ℝ) = (v 0 + 1) / 2 := prismTime_val _ hc
  have hhead : -1 < v 0 ∧ v 0 < 1 := by
    have h₀ := ht.1
    have h₁ := ht.2
    rw [htime] at h₀ h₁
    exact ⟨by linarith, by linarith⟩
  have hnt : CubeTail d v ∉ OpenCube d := by
    intro hb
    have hinner : v ∈ OpenCube (d + 1) := by
      simp only [OpenCube, ball_pi _ zero_lt_one, mem_pi, mem_univ, forall_const] at hb ⊢
      intro j
      refine Fin.cases ?_ (fun i => hb i) j
      simpa [Real.ball_eq_Ioo] using hhead
    exact (ne_of_lt (mem_ball.mp hinner)) (mem_sphere.mp hv)
  exact mem_sphere.mpr (le_antisymm (mem_closedBall.mp htail)
    (le_of_not_gt (fun h => hnt (mem_ball.mpr h))))

variable (f : C(K, K))

theorem prism_frontier_finite [T2Space K] (hf : IsCellularSelfMap f) (c : PrismTag K) :
    ∃ L : Set (PrismTag K), L.Finite ∧
      ∀ v ∈ sphere 0 1, ∃ i ∈ L, prismDim i < prismDim c ∧ prismMap f c v ∈ prismClosed f i := by
  rcases c with ⟨n, j⟩ | ⟨n, j⟩
  · obtain ⟨J, hJ, hcover⟩ := compact_skeletal_cover
      (isCompact_cellFrontier (n := j.1) (i := j.2)) (cellFrontier_subset_skeletonLT j.1 j.2)
    let lift (i : AllCells K) : PrismTag K := .inl (n, i)
    refine ⟨lift '' J, hJ.image lift, ?_⟩
    intro v hv
    obtain ⟨i, hi, hd, hx⟩ := hcover _ ⟨v, hv, rfl⟩
    refine ⟨lift i, ⟨i, hi, rfl⟩, hd, ?_⟩
    change prismMap f (.inl (n, j)) v ∈ prismClosed f (.inl (n, i))
    rw [prismClosed_horizontal]
    exact ⟨map j.1 j.2 v, hx, rfl⟩
  · have ht : f '' closedCell j.1 j.2 ⊆ skeletonLT (Set.univ : Set K) (j.1 + 1 : ℕ) :=
      fun _ ⟨x, hx, he⟩ => he ▸ hf _ (closedCell_subset_skeletonLT _ _ hx)
    obtain ⟨J, hJ, htop⟩ := compact_skeletal_cover
      (isCompact_closedCell.image f.continuous) ht
    obtain ⟨F, hF, hfront⟩ := compact_skeletal_cover
      (isCompact_cellFrontier (n := j.1) (i := j.2)) (cellFrontier_subset_skeletonLT _ _)
    let top (i : AllCells K) : PrismTag K := .inl (n + 1, i)
    let bottom : PrismTag K := .inl (n, j)
    let side (i : AllCells K) : PrismTag K := .inr (n, i)
    refine ⟨{bottom} ∪ top '' J ∪ side '' F,
      ((Set.finite_singleton _).union (hJ.image top)).union (hF.image side), ?_⟩
    intro v hv
    let t := prismTime j.1 v
    let x := map j.1 j.2 (CubeTail j.1 v)
    have hx : x ∈ closedCell j.1 j.2 := ⟨_, tail_disk _ (sphere_subset_closedBall hv), rfl⟩
    change ∃ i ∈ _, prismDim i < j.1 + 1 ∧ chart f n (t, x) ∈ prismClosed f i
    by_cases hz : t = 0
    · refine ⟨bottom, Or.inl (Or.inl rfl), Nat.lt_succ_self _, ?_⟩
      change chart f n (t, x) ∈ prismClosed f (.inl (n, j))
      rw [hz, prismClosed_horizontal]
      exact ⟨x, hx, rfl⟩
    by_cases ho : t = 1
    · obtain ⟨i, hi, hd, h⟩ := htop (f x) ⟨x, hx, rfl⟩
      refine ⟨top i, Or.inl (Or.inr ⟨i, hi, rfl⟩), hd, ?_⟩
      change chart f n (t, x) ∈ prismClosed f (.inl (n + 1, i))
      rw [ho, chart_end, prismClosed_horizontal]
      exact ⟨f x, h, rfl⟩
    · have hi : t ∈ innerTimes :=
        ⟨lt_of_le_of_ne t.property.1 (fun e => hz (Subtype.ext e.symm)),
          lt_of_le_of_ne t.property.2 (fun e => ho (Subtype.ext e))⟩
      obtain ⟨i, hh, hd, hxi⟩ := hfront x ⟨_, tail_sphere_of_inner _ hv hi, rfl⟩
      refine ⟨side i, Or.inr ⟨i, hh, rfl⟩, Nat.succ_lt_succ hd, ?_⟩
      change chart f n (t, x) ∈ prismClosed f (.inr (n, i))
      rw [prismClosed_vertical]
      exact ⟨(t, x), ⟨mem_univ _, hxi⟩, rfl⟩

noncomputable def embeddedPartialEquiv {A : Type u} {B : Type v} [Inhabited A]
    [TopologicalSpace A] [TopologicalSpace B] (D : Set A) (g : A → B)
    (hg : IsEmbedding (D.domRestrict g)) : PartialEquiv A B := by
  classical
  let e := hg.toHomeomorph
  exact {
    toFun := g
    invFun := fun y => if h : y ∈ range (D.domRestrict g) then (e.symm ⟨y, h⟩).val else default
    source := D
    target := range (D.domRestrict g)
    map_source' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
    map_target' := by
      intro y hy
      rw [dif_pos hy]
      exact (e.symm ⟨y, hy⟩).property
    left_inv' := by
      intro x hx
      have h : g x ∈ range (D.domRestrict g) := ⟨⟨x, hx⟩, rfl⟩
      rw [dif_pos h]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    right_inv' := by
      intro y hy
      rw [dif_pos hy]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  }

theorem embeddedPartialEquiv_continuousOn_symm {A : Type u} {B : Type v} [Inhabited A]
    [TopologicalSpace A] [TopologicalSpace B] (D : Set A) (g : A → B)
    (hg : IsEmbedding (D.domRestrict g)) :
    ContinuousOn (embeddedPartialEquiv D g hg).symm (embeddedPartialEquiv D g hg).target := by
  classical
  rw [continuousOn_iff_continuous_domRestrict]
  have he : ((embeddedPartialEquiv D g hg).target.domRestrict
      ((embeddedPartialEquiv D g hg).symm : B → A)) =
        fun y => (hg.toHomeomorph.symm y).val := by
    funext y
    exact dif_pos y.property
  rw [he]
  exact continuous_subtype_val.comp hg.toHomeomorph.symm.continuous

abbrev PrismCell (K : Type u) [TopologicalSpace K] [RelCWComplex (Set.univ : Set K) ∅] (d : ℕ) :=
  {c : PrismTag K // prismDim c = d}

noncomputable def prismChar (d : ℕ) (c : PrismCell K d) :
    PartialEquiv (Cube d) (Telescope f) := by
  rcases c with ⟨c, rfl⟩
  exact embeddedPartialEquiv (OpenCube _) (prismMap f c) (prismMap_open_embedding f c)

theorem prismChar_closed (d : ℕ) (c : PrismCell K d) :
    prismChar f d c '' closedBall 0 1 = prismClosed f c.val := by
  rcases c with ⟨c, rfl⟩
  rfl

theorem prismChar_open (d : ℕ) (c : PrismCell K d) :
    prismChar f d c '' ball 0 1 = prismOpen f c.val := by
  rcases c with ⟨c, rfl⟩
  rfl

variable [T2Space K]

noncomputable abbrev telescopeCW (hf : IsCellularSelfMap f) :
    RelCWComplex (univ : Set (Telescope f)) ∅ where
  cell := PrismCell K
  map := prismChar f
  source_eq := by
    intro d c
    rcases c with ⟨c, rfl⟩
    rfl
  continuousOn := by
    intro d c
    rcases c with ⟨c, rfl⟩
    exact prismMap_continuousOn f c
  continuousOn_symm := by
    intro d c
    rcases c with ⟨c, rfl⟩
    exact embeddedPartialEquiv_continuousOn_symm
      (OpenCube (prismDim c)) (prismMap f c) (prismMap_open_embedding f c)
  pairwiseDisjoint' := by
    rintro ⟨d, c, rfl⟩ _ ⟨e, k, rfl⟩ _ hne
    change Disjoint (prismChar f (prismDim c) ⟨c, rfl⟩ '' ball 0 1)
      (prismChar f (prismDim k) ⟨k, rfl⟩ '' ball 0 1)
    rw [prismChar_open, prismChar_open]
    exact prismOpen_pairwise f (mem_univ _) (mem_univ _)
      (fun e => hne (by change c = k at e; subst k; rfl))
  disjointBase' := by simp
  mapsTo := by
    classical
    intro d c
    rcases c with ⟨c, rfl⟩
    obtain ⟨L, hL, hcov⟩ := prism_frontier_finite f hf c
    let cover (d : ℕ) : Finset (PrismCell K d) :=
      (hL.preimage (Set.injOn_of_injective Subtype.val_injective :
        Set.InjOn (Subtype.val : PrismCell K d → PrismTag K) _)).toFinset
    refine ⟨cover, ?_⟩
    intro v hv
    obtain ⟨k, hk, hdim, hpos⟩ := hcov v hv
    change prismMap f c v ∈ ∅ ∪ ⋃ (m < prismDim c) (j ∈ cover m),
      prismChar f m j '' closedBall 0 1
    rw [empty_union]
    apply mem_iUnion.2
    refine ⟨prismDim k, mem_iUnion.2 ⟨hdim, mem_iUnion.2 ⟨⟨k, rfl⟩, ?_⟩⟩⟩
    apply mem_iUnion.2
    refine ⟨?_, ?_⟩
    · exact (Set.Finite.mem_toFinset _).2 hk
    · rwa [prismChar_closed]
  closed' := by
    intro A _ hA
    apply prismClosed_detect
    intro c
    simpa only [prismChar_closed] using hA.1 (prismDim c) ⟨c, rfl⟩
  isClosedBase := isClosed_empty
  union' := by
    rw [empty_union]
    apply eq_univ_of_forall
    intro p
    obtain ⟨c, hc⟩ := prismClosed_covers f p
    exact mem_iUnion.2 ⟨prismDim c, mem_iUnion.2 ⟨⟨c, rfl⟩, by rwa [prismChar_closed]⟩⟩

theorem telescopeCW_finite_dimensional
    (hf : IsCellularSelfMap f) (hK : RelCWComplex.FiniteDimensional (univ : Set K) (D := ∅)) :
    @RelCWComplex.FiniteDimensional (Telescope f) _ univ ∅ (telescopeCW f hf) := by
  let hCW : RelCWComplex (univ : Set (Telescope f)) ∅ := telescopeCW f hf
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hK.eventually_isEmpty_cell
  refine ⟨Filter.eventually_atTop.mpr ⟨N + 1, ?_⟩⟩
  intro d hd
  refine ⟨?_⟩
  rintro ⟨c, hc⟩
  rcases c with ⟨n, j⟩ | ⟨n, j⟩
  · change j.1 = d at hc
    exact (hN j.1 (by omega)).false j.2
  · change j.1 + 1 = d at hc
    exact (hN j.1 (by omega)).false j.2

theorem finiteDimensionalTelescope : FiniteDimensionalTelescope.{u} := by
  intro K _ _ _ hK f hf
  exact ⟨telescope_t2 f, telescopeCW f hf, telescopeCW_finite_dimensional f hf hK⟩

theorem product_finiteCWType_of_cellular (cellular : CellularApproximation.{u}) :
    type_of% @OMA.S_mo_267669.main.{u} :=
  product_finiteCWType_of_geometry cellular finiteDimensionalTelescope

end OMA.Mo267669

end

/-! ## Extending a homotopy from the boundary of a disk -/

section

open Set Metric Topology unitInterval
open scoped ContinuousMap

namespace OMA.Mo267669

def bottomWall (d : ℕ) : Set (I × Disk d) :=
  {p | p.1 = 0 ∨ ‖p.2.val‖ = 1}

noncomputable def boxDenom {d : ℕ} (p : I × Disk d) : ℝ :=
  max ‖p.2.val‖ (1 - (p.1 : ℝ) / 2)

theorem boxDenom_pos {d : ℕ} (p : I × Disk d) : 0 < boxDenom p :=
  lt_of_lt_of_le (by linarith [p.1.property.2]) (le_max_right _ _)

theorem disk_norm {d : ℕ} (v : Disk d) : ‖v.val‖ ≤ 1 := by
  have h := mem_closedBall.mp v.property
  simpa only [dist_zero_right] using h

theorem boxDenom_le_one {d : ℕ} (p : I × Disk d) : boxDenom p ≤ 1 :=
  max_le (disk_norm p.2) (by linarith [p.1.property.1])

theorem continuous_boxDenom (d : ℕ) : Continuous (boxDenom (d := d)) := by
  unfold boxDenom
  have h := continuous_subtype_val.comp (continuous_fst :
    Continuous (Prod.fst : I × Disk d → I))
  exact ((continuous_subtype_val.comp continuous_snd).norm).max
    (continuous_const.sub (h.div_const 2))

noncomputable def boxRetractTime {d : ℕ} (p : I × Disk d) : I :=
  ⟨2 + ((p.1 : ℝ) - 2) / boxDenom p, by
    have hp := boxDenom_pos p
    have h₀ : -2 ≤ ((p.1 : ℝ) - 2) / boxDenom p := by
      apply (le_div_iff₀ hp).2
      have h := le_max_right ‖p.2.val‖ (1 - (p.1 : ℝ) / 2)
      change 1 - (p.1 : ℝ) / 2 ≤ boxDenom p at h
      linarith
    have h₁ : ((p.1 : ℝ) - 2) / boxDenom p ≤ -1 := by
      apply (div_le_iff₀ hp).2
      linarith [boxDenom_le_one p, p.1.property.2]
    exact ⟨by linarith, by linarith⟩⟩

noncomputable def boxRetractPosition {d : ℕ} (p : I × Disk d) : Disk d :=
  ⟨(boxDenom p)⁻¹ • p.2.val, by
    apply mem_closedBall.mpr
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (boxDenom_pos p)),
      ← div_eq_inv_mul]
    exact (div_le_one (boxDenom_pos p)).2 (le_max_left _ _)⟩

theorem continuous_boxRetractTime (d : ℕ) : Continuous (boxRetractTime (d := d)) := by
  apply Continuous.subtype_mk
  have h : Continuous (fun p : I × Disk d => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_const.add ((h.sub continuous_const).div (continuous_boxDenom _)
    (fun p => ne_of_gt (boxDenom_pos p)))

theorem continuous_boxRetractPosition (d : ℕ) : Continuous (boxRetractPosition (d := d)) := by
  apply Continuous.subtype_mk
  exact ((continuous_boxDenom _).inv₀ (fun p => ne_of_gt (boxDenom_pos p))).smul
    (continuous_subtype_val.comp continuous_snd)

theorem box_retraction_mem {d : ℕ} (p : I × Disk d) :
    (boxRetractTime p, boxRetractPosition p) ∈ bottomWall d := by
  by_cases h : ‖p.2.val‖ ≤ 1 - (p.1 : ℝ) / 2
  · left
    apply Subtype.ext
    change 2 + ((p.1 : ℝ) - 2) / boxDenom p = 0
    rw [boxDenom, max_eq_right h]
    have hpos : (0 : ℝ) < 1 - (p.1 : ℝ) / 2 := by linarith [p.1.property.2]
    rw [show (p.1 : ℝ) - 2 = -2 * (1 - (p.1 : ℝ) / 2) by ring,
      mul_div_cancel_right₀ _ (ne_of_gt hpos)]
    norm_num
  · right
    change ‖(boxDenom p)⁻¹ • p.2.val‖ = 1
    have hp : 0 < ‖p.2.val‖ := by linarith [p.1.property.2]
    rw [boxDenom, max_eq_left (le_of_not_ge h), norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ (ne_of_gt hp)]

noncomputable def boxRetraction (d : ℕ) : C(I × Disk d, bottomWall d) :=
  ⟨fun p => ⟨(boxRetractTime p, boxRetractPosition p), box_retraction_mem p⟩,
    ((continuous_boxRetractTime d).prodMk (continuous_boxRetractPosition d)).subtype_mk _⟩

theorem boxRetraction_fixes {d : ℕ} (p : bottomWall d) : boxRetraction d p.val = p := by
  have h : boxDenom p.val = 1 := by
    have hp : p.val.1 = 0 ∨ ‖p.val.2.val‖ = 1 := p.property
    obtain hp | hp := hp
    · change max ‖p.val.2.val‖ (1 - (p.val.1 : ℝ) / 2) = 1
      rw [hp]
      simpa using max_eq_right (disk_norm p.val.2)
    · unfold boxDenom
      rw [hp]
      exact max_eq_left (by linarith [p.val.1.property.1])
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change 2 + ((p.val.1 : ℝ) - 2) / boxDenom p.val = (p.val.1 : ℝ)
    rw [h]
    ring
  · apply Subtype.ext
    change (boxDenom p.val)⁻¹ • p.val.2.val = p.val.2.val
    rw [h, inv_one, one_smul]

abbrev DiskWall (d : ℕ) := {v : Disk d | ‖v.val‖ = 1}

variable {Y : Type*} [TopologicalSpace Y] {d : ℕ}

noncomputable def glueBottomWall (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) : C(bottomWall d, Y) := by
  classical
  let G (p : bottomWall d) : Y :=
    if h : p.val.1 = 0 then f p.val.2
    else H (p.val.1, ⟨p.val.2, p.property.resolve_left h⟩)
  refine ⟨G, ?_⟩
  let S₀ : Set (bottomWall d) := {p | p.val.1 = 0}
  let S₁ : Set (bottomWall d) := {p | ‖p.val.2.val‖ = 1}
  have hS₀ : IsClosed S₀ := isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hS₁ : IsClosed S₁ := isClosed_eq (show Continuous (fun p : bottomWall d =>
    ‖p.val.2.val‖) from
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm)
    continuous_const
  have hs : S₀ ∪ S₁ = univ := eq_univ_of_forall fun p => p.property
  have hG₀ : ContinuousOn G S₀ :=
    (f.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      (fun p hp => dif_pos hp)
  have hG₁ : ContinuousOn G S₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    let lift (p : S₁) : I × DiskWall d := (p.val.val.1, ⟨p.val.val.2, p.property⟩)
    have hl : Continuous lift := by
      apply Continuous.prodMk
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    convert (H.continuous.comp hl) using 1
    funext p
    change G p.val = H (lift p)
    by_cases he : p.val.val.1 = 0
    · change (if h : p.val.val.1 = 0 then f p.val.val.2
        else H (p.val.val.1, ⟨p.val.val.2, p.val.property.resolve_left h⟩)) = H (lift p)
      rw [dif_pos he]
      change f p.val.val.2 = H (p.val.val.1, ⟨p.val.val.2, p.property⟩)
      rw [he, h₀]
    · exact dif_neg he
  exact continuousOn_univ.mp (hs ▸ hG₀.union_of_isClosed hG₁ hS₀ hS₁)

noncomputable def extendDiskHomotopy (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) : C(I × Disk d, Y) :=
  (glueBottomWall f H h₀).comp (boxRetraction d)

theorem extendDiskHomotopy_zero (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) (x : Disk d) :
    extendDiskHomotopy f H h₀ (0, x) = f x := by
  have he := boxRetraction_fixes (⟨(0, x), Or.inl rfl⟩ : bottomWall d)
  change glueBottomWall f H h₀ (boxRetraction d (0, x)) = _
  rw [he]
  exact dif_pos rfl

theorem extendDiskHomotopy_wall (f : C(Disk d, Y)) (H : C(I × DiskWall d, Y))
    (h₀ : ∀ x, H (0, x) = f x.val) (t : I) (x : DiskWall d) :
    extendDiskHomotopy f H h₀ (t, x.val) = H (t, x) := by
  have he := boxRetraction_fixes (⟨(t, x.val), Or.inr x.property⟩ : bottomWall d)
  change glueBottomWall f H h₀ (boxRetraction d (t, x.val)) = _
  rw [he]
  by_cases ht : t = 0
  · subst t
    exact (dif_pos rfl).trans (h₀ x).symm
  · exact dif_neg ht

end OMA.Mo267669

end

/-! ## Perturbing a disk map to miss a point in a higher-dimensional cell -/

section

open Set Metric Topology unitInterval
open scoped ContinuousMap

namespace OMA.Mo267669

-- Extend the chart coordinates off the closed set before smoothing.
-- The strict dimension inequality then guarantees a missed point in
-- any prescribed ball of positive radius in the target coordinates.
theorem approximate_avoiding_point {n m : ℕ} (hnm : n < m)
    {S : Set (Cube n)} (hS : IsClosed S) (f : C(S, Cube m))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ (g : Cube n → Cube m), ContDiff ℝ 1 g ∧
      (∀ x : S, dist (g x.val) (f x) < ε) ∧
      ∃ p ∈ ball (0 : Cube m) r, p ∉ range g := by
  obtain ⟨F, hF⟩ := f.exists_restrict_eq hS
  obtain ⟨g, hg, hclose, _⟩ := F.continuous.exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hdim : Module.finrank ℝ (Cube n) < Module.finrank ℝ (Cube m) := by
    simpa [Cube, Module.finrank_fintype_fun_eq_card] using hnm
  obtain ⟨p, hp, hmiss⟩ :=
    (hg.dense_compl_range_of_finrank_lt_finrank hdim).inter_open_nonempty
      (ball (0 : Cube m) r) isOpen_ball ⟨0, mem_ball_self hr⟩
  refine ⟨g, hg, ?_, p, hp, hmiss⟩
  intro x
  have he : F x.val = f x := DFunLike.congr_fun hF x
  rw [← he]
  exact hclose x.val

theorem approximate_embedding_avoiding {n m : ℕ} (hnm : n < m)
    {W : Type*} [TopologicalSpace W] {e : W → Cube n} (he : IsClosedEmbedding e)
    (f : C(W, Cube m)) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ (g : Cube n → Cube m), ContDiff ℝ 1 g ∧
      (∀ x : W, dist (g (e x)) (f x) < ε) ∧
      ∃ p ∈ ball (0 : Cube m) r, p ∉ range g := by
  obtain ⟨F, hF⟩ := f.exists_extension he
  obtain ⟨g, hg, hclose, _⟩ := F.continuous.exists_contDiff_approx 1
    (ε := fun _ => ε) continuous_const (fun _ => hε)
  have hdim : Module.finrank ℝ (Cube n) < Module.finrank ℝ (Cube m) := by
    simpa [Cube, Module.finrank_fintype_fun_eq_card] using hnm
  obtain ⟨p, hp, hmiss⟩ :=
    (hg.dense_compl_range_of_finrank_lt_finrank hdim).inter_open_nonempty
      (ball (0 : Cube m) r) isOpen_ball ⟨0, mem_ball_self hr⟩
  refine ⟨g, hg, ?_, p, hp, hmiss⟩
  intro x
  have heq : F (e x) = f x := DFunLike.congr_fun hF x
  rw [← heq]
  exact hclose (e x)

set_option maxHeartbeats 1200000 in
theorem perturb_in_open_cell {n m : ℕ} (hnm : n < m)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (e : OpenPartialHomeomorph (Cube m) Y) (he : e.source = ball 0 1)
    (f : C(Disk n, Y)) :
    ∃ (g : C(Disk n, Y)) (H : f.Homotopy g) (p : Cube m),
      p ∈ ball 0 (1 / 8) ∧ e p ∉ range g ∧
      (∀ t x, f x ∉ e.target → H (t, x) = f x) ∧
      (∀ t x, H (t, x) = f x ∨ H (t, x) ∈ e.target) := by
  classical
  let A : Set (Disk n) := f ⁻¹' (e '' closedBall (0 : Cube m) (3 / 4))
  let B : Set (Disk n) := (f ⁻¹' (e '' ball (0 : Cube m) (3 / 4)))ᶜ
  have hd : closedBall (0 : Cube m) (3 / 4) ⊆ e.source := by
    rw [he]
    exact closedBall_subset_ball (by norm_num)
  have hA : IsClosed A := by
    refine ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn.mono hd)).isClosed.preimage
      f.continuous
  have hB : IsClosed B :=
    ((e.isOpen_image_of_subset_source isOpen_ball ((ball_subset_closedBall).trans hd)).preimage
      f.continuous).isClosed_compl
  have hab : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : f x ∈ e '' ball (0 : Cube m) (3 / 4)
    · exact Or.inl (image_mono ball_subset_closedBall hx)
    · exact Or.inr hx
  have htar (x : A) : f x.val ∈ e.target := by
    obtain ⟨v, hv, h⟩ := x.property
    rw [← h]
    exact e.map_source (hd hv)
  let coord : C(A, Cube m) :=
    ⟨fun x => e.symm (f x.val), e.continuousOn_symm.comp_continuous
      (f.continuous.comp continuous_subtype_val) htar⟩
  have hcoord (x : A) : coord x ∈ closedBall (0 : Cube m) (3 / 4) := by
    obtain ⟨v, hv, h⟩ := x.property
    change e.symm (f x.val) ∈ _
    rw [← h, e.left_inv (hd hv)]
    exact hv
  have hback (x : A) : e (coord x) = f x.val := e.right_inv (htar x)
  let emb (x : A) : Cube n := x.val.val
  have hemb : IsClosedEmbedding emb :=
    (isClosed_closedBall.isClosedEmbedding_subtypeVal).comp hA.isClosedEmbedding_subtypeVal
  obtain ⟨g, hg, hclose, p, hp, hmiss⟩ :=
    approximate_embedding_avoiding hnm hemb coord
      (ε := 1 / 16) (r := 1 / 8) (by norm_num) (by norm_num)
  let weight (x : A) : I := clamp (4 * (1 / 2 - ‖coord x‖))
  let mix (t : I) (x : A) : Cube m :=
    coord x + ((t : ℝ) * (weight x : ℝ)) • (g (emb x) - coord x)
  have hmove (t : I) (x : A) : ‖mix t x - coord x‖ < 1 / 16 := by
    change ‖coord x + ((t : ℝ) * (weight x : ℝ)) • (g (emb x) - coord x) - coord x‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg t.property.1 (weight x).property.1)]
    have hwt : (t : ℝ) * (weight x : ℝ) ≤ 1 :=
      mul_le_one₀ t.property.2 (weight x).property.1 (weight x).property.2
    have hdist := hclose x
    rw [dist_eq_norm] at hdist
    exact (mul_le_of_le_one_left (norm_nonneg _) hwt).trans_lt hdist
  have him (t : I) (x : A) : mix t x ∈ e.source := by
    rw [he, mem_ball, dist_zero_right]
    have hv := mem_closedBall.mp (hcoord x)
    rw [dist_zero_right] at hv
    have hd' := hmove t x
    have hh : ‖mix t x‖ ≤ ‖mix t x - coord x‖ + ‖coord x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (mix t x - coord x) (coord x)
    linarith
  let H (q : I × Disk n) : Y :=
    if h : q.2 ∈ A then e (mix q.1 ⟨q.2, h⟩) else f q.2
  have honB (q : I × Disk n) (hq : q.2 ∈ B) : H q = f q.2 := by
    dsimp only [H]
    split_ifs with h
    · have hnorm : 3 / 4 ≤ ‖coord ⟨q.2, h⟩‖ := by
        by_contra hn
        apply hq
        exact ⟨coord ⟨q.2, h⟩, mem_ball.mpr (by rw [dist_zero_right]; exact lt_of_not_ge hn),
          hback ⟨q.2, h⟩⟩
      have hwt : weight ⟨q.2, h⟩ = 0 := by
        exact Set.projIcc_of_le_left _ (by linarith)
      change e (coord ⟨q.2, h⟩ +
        ((q.1 : ℝ) * (weight ⟨q.2, h⟩ : ℝ)) • (g (emb ⟨q.2, h⟩) - coord ⟨q.2, h⟩)) = f q.2
      rw [hwt]
      simpa using hback ⟨q.2, h⟩
    · rfl
  have hcont : Continuous H := by
    let S₀ : Set (I × Disk n) := Prod.snd ⁻¹' A
    let S₁ : Set (I × Disk n) := Prod.snd ⁻¹' B
    have hS : S₀ ∪ S₁ = univ := by
      change Prod.snd ⁻¹' A ∪ Prod.snd ⁻¹' B = univ
      rw [← preimage_union, hab, preimage_univ]
    have hS₀ : IsClosed S₀ := hA.preimage continuous_snd
    have hS₁ : IsClosed S₁ := hB.preimage continuous_snd
    have h0 : ContinuousOn H S₀ := by
      rw [continuousOn_iff_continuous_domRestrict]
      let lift (q : S₀) : I × A := (q.val.1, ⟨q.val.2, q.property⟩)
      have hL : Continuous lift :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      have hh : Continuous (fun q : I × A => mix q.1 q.2) := by
        have hx := coord.continuous.comp (continuous_snd : Continuous (Prod.snd : I × A → A))
        have ht : Continuous (fun q : I × A => (q.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hw : Continuous (fun q : I × A => (weight q.2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_clamp.comp
            (continuous_const.mul (continuous_const.sub hx.norm)))
        exact hx.add ((ht.mul hw).smul
          ((hg.continuous.comp (hemb.continuous.comp continuous_snd)).sub hx))
      have hec : Continuous (fun q : S₀ => e (mix (lift q).1 (lift q).2)) :=
        e.continuousOn.comp_continuous (hh.comp hL) (fun q => him _ _)
      convert hec using 1
      funext q
      exact dif_pos q.property
    have h1 : ContinuousOn H S₁ :=
      (f.continuous.comp continuous_snd).continuousOn.congr honB
    exact continuousOn_univ.mp (hS ▸ h0.union_of_isClosed h1 hS₀ hS₁)
  let g' : C(Disk n, Y) := ⟨fun x => H (1, x), hcont.comp (continuous_const.prodMk continuous_id)⟩
  let hom : f.Homotopy g' :=
    { toFun := H
      continuous_toFun := hcont
      map_zero_left := by
        intro x
        change H (0, x) = f x
        dsimp only [H]
        split_ifs with h
        · change e (coord ⟨x, h⟩ +
            ((0 : ℝ) * (weight ⟨x, h⟩ : ℝ)) • (g (emb ⟨x, h⟩) - coord ⟨x, h⟩)) = f x
          simpa using hback ⟨x, h⟩
        · rfl
      map_one_left := fun _ => rfl }
  refine ⟨g', hom, p, hp, ?_, ?_, ?_⟩
  · intro heq
    obtain ⟨x, hx⟩ := heq
    change H (1, x) = e p at hx
    by_cases h : x ∈ A
    · have heq' : mix 1 ⟨x, h⟩ = p := by
        apply e.injOn (him _ _)
        · rw [he]
          exact ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) hp
        · exact (dif_pos h : H (1, x) = e (mix 1 ⟨x, h⟩)).symm.trans hx
      have hd' := hmove 1 ⟨x, h⟩
      rw [heq'] at hd'
      have hn := mem_ball.mp hp
      rw [dist_zero_right] at hn
      have hnorm : ‖coord ⟨x, h⟩‖ ≤ 1 / 4 := by
        have hs : ‖coord ⟨x, h⟩‖ ≤ ‖p - coord ⟨x, h⟩‖ + ‖p‖ := by
          have ha := norm_add_le (coord ⟨x, h⟩ - p) p
          rw [sub_add_cancel, norm_sub_rev] at ha
          exact ha
        linarith
      have hwt : weight ⟨x, h⟩ = 1 := clamp_ge_one (by linarith)
      have heq'' : mix 1 ⟨x, h⟩ = g (emb ⟨x, h⟩) := by
        change coord ⟨x, h⟩ + ((1 : ℝ) * (weight ⟨x, h⟩ : ℝ)) •
          (g (emb ⟨x, h⟩) - coord ⟨x, h⟩) = _
        rw [hwt, show ((1 : I) : ℝ) = 1 from rfl, mul_one, one_smul]
        abel
      exact hmiss ⟨emb ⟨x, h⟩, heq''.symm.trans heq'⟩
    · apply h
      have hx' : f x = e p := (dif_neg h : H (1, x) = f x).symm.trans hx
      exact ⟨p, ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)) hp, hx'.symm⟩
  · intro t x hx
    change H (t, x) = f x
    exact dif_neg (fun h : x ∈ A => hx (htar ⟨x, h⟩))
  · intro t x
    change H (t, x) = f x ∨ H (t, x) ∈ e.target
    by_cases h : x ∈ A
    · right
      rw [show H (t, x) = e (mix t ⟨x, h⟩) from dif_pos h]
      exact e.map_source (him _ _)
    · left
      exact dif_neg h

end OMA.Mo267669

end

/-! ## Radial deformation of a punctured disk -/

section

open Set Metric Topology Filter unitInterval
open scoped ContinuousMap

namespace OMA.Mo267669

abbrev PuncturedDisk {n : ℕ} (p : Cube n) := {x : Disk n | x.val ≠ p}

noncomputable def radialGauge {n : ℕ} (p x : Cube n) : ℝ :=
  gauge (closedBall (-p) 1) (x - p)

theorem translatedBall_nhds {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n) :
    closedBall (-p) 1 ∈ 𝓝 0 := by
  apply mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
  change p ∈ ball 0 1 at hp
  simpa only [mem_ball, dist_eq_norm, zero_sub, neg_neg, sub_zero] using hp

theorem radialGauge_pos {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n) (x : PuncturedDisk p) :
    0 < radialGauge p x.val.val := by
  apply (gauge_pos (absorbent_nhds_zero (translatedBall_nhds hp))
    (NormedSpace.isVonNBounded_of_isBounded ℝ Metric.isBounded_closedBall)).2
  exact sub_ne_zero.mpr x.property

theorem radialGauge_le_one {n : ℕ} {p : Cube n} (x : Disk n) :
    radialGauge p x.val ≤ 1 := by
  apply gauge_le_one_of_mem
  simpa only [mem_closedBall, dist_eq_norm, sub_neg_eq_add, sub_add_cancel, sub_zero] using x.property

theorem radialGauge_one {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    {x : Disk n} (hx : ‖x.val‖ = 1) : radialGauge p x.val = 1 := by
  apply (gauge_eq_one_iff_mem_frontier (convex_closedBall (-p) 1)
    (translatedBall_nhds hp)).2
  rw [frontier_closedBall _ one_ne_zero]
  simpa only [mem_sphere, dist_eq_norm, sub_neg_eq_add, sub_add_cancel] using hx

noncomputable def radialScale {n : ℕ} (p : Cube n) (t : I) (x : Cube n) : ℝ :=
  (1 - (t : ℝ)) + (t : ℝ) / radialGauge p x

theorem radialScale_nonneg {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n) (t : I)
    (x : PuncturedDisk p) : 0 ≤ radialScale p t x.val.val :=
  add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (radialGauge_pos hp x).le)

theorem radialEquation {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (t : I) (x : PuncturedDisk p) :
    gauge (closedBall (-p) 1) (radialScale p t x.val.val • (x.val.val - p)) =
      (1 - (t : ℝ)) * radialGauge p x.val.val + (t : ℝ) := by
  rw [gauge_smul_of_nonneg (radialScale_nonneg hp t x), smul_eq_mul]
  change ((1 - (t : ℝ)) + (t : ℝ) / radialGauge p x.val.val) * radialGauge p x.val.val = _
  rw [add_mul, div_mul_cancel₀ _ (ne_of_gt (radialGauge_pos hp x))]

noncomputable def radialHomotopy {n : ℕ} (p : Cube n) (hp : p ∈ OpenCube n) :
    C(I × PuncturedDisk p, Disk n) where
  toFun := fun (t, x) =>
    ⟨p + radialScale p t x.val.val • (x.val.val - p), by
      have hc : gauge (closedBall (-p) 1) (radialScale p t x.val.val • (x.val.val - p)) ≤ 1 := by
        rw [radialEquation hp]
        calc
          (1 - (t : ℝ)) * radialGauge p x.val.val + (t : ℝ) ≤
                (1 - (t : ℝ)) * 1 + (t : ℝ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (radialGauge_le_one x.val) (sub_nonneg.mpr t.property.2))
              le_rfl
          _ = 1 := by ring
      have hmem := (gauge_le_one_iff_mem_closure (convex_closedBall (-p) 1)
        (translatedBall_nhds hp)).1 hc
      rw [isClosed_closedBall.closure_eq, mem_closedBall, dist_eq_norm, sub_neg_eq_add,
        add_comm _ p] at hmem
      exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hmem)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hx : Continuous (fun q : I × PuncturedDisk p => q.2.val.val) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous (fun q : I × PuncturedDisk p => (q.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hG : Continuous (fun q : I × PuncturedDisk p => radialGauge p q.2.val.val) :=
      (continuous_gauge (convex_closedBall (-p) 1) (translatedBall_nhds hp)).comp
        (hx.sub continuous_const)
    have hS : Continuous (fun q : I × PuncturedDisk p => radialScale p q.1 q.2.val.val) :=
      (continuous_const.sub ht).add (ht.div hG fun q => ne_of_gt (radialGauge_pos hp q.2))
    exact continuous_const.add (hS.smul (hx.sub continuous_const))

theorem radialHomotopy_zero {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (x : PuncturedDisk p) : radialHomotopy p hp (0, x) = x.val := by
  apply Subtype.ext
  change p + ((1 - (0 : ℝ)) + 0 / radialGauge p x.val.val) • (x.val.val - p) = _
  simp

theorem radialHomotopy_one {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (x : PuncturedDisk p) : ‖(radialHomotopy p hp (1, x)).val‖ = 1 := by
  have h : gauge (closedBall (-p) 1)
      (radialScale p (1 : I) x.val.val • (x.val.val - p)) = 1 := by
    rw [radialEquation hp]
    change (1 - (1 : ℝ)) * radialGauge p x.val.val + 1 = 1
    ring
  have hm := (gauge_eq_one_iff_mem_frontier (convex_closedBall (-p) 1)
    (translatedBall_nhds hp)).1 h
  rw [frontier_closedBall _ one_ne_zero, mem_sphere, dist_eq_norm, sub_neg_eq_add,
    add_comm _ p] at hm
  exact hm

theorem radialHomotopy_fixes {n : ℕ} {p : Cube n} (hp : p ∈ OpenCube n)
    (t : I) (x : PuncturedDisk p) (hx : ‖x.val.val‖ = 1) :
    radialHomotopy p hp (t, x) = x.val := by
  apply Subtype.ext
  change p + ((1 - (t : ℝ)) + (t : ℝ) / radialGauge p x.val.val) •
    (x.val.val - p) = _
  rw [radialGauge_one hp hx, div_one, sub_add_cancel, one_smul]
  abel

end OMA.Mo267669

end

/-! ## The weak CW topology on a cylinder over a subcomplex -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u v w

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev SubCells (E : Subcomplex (Set.univ : Set K)) :=
  Σ d, cell (E : Set K) d

def subcomplexChart (E : Subcomplex (Set.univ : Set K)) (j : SubCells E) :
    C(Disk j.1, E) :=
  ⟨fun v => ⟨map j.1 j.2 v.val,
      closedCell_subset_complex j.1 j.2 ⟨v.val, v.property, rfl⟩⟩,
    (continuousOn_iff_continuous_domRestrict.mp
      (RelCWComplex.continuousOn j.1 j.2)).subtype_mk _⟩

def subcomplexCover (E : Subcomplex (Set.univ : Set K)) :
    (Σ j : SubCells E, Disk j.1) → E :=
  fun p => subcomplexChart E p.1 p.2

theorem subcomplexCover_quotient (E : Subcomplex (Set.univ : Set K)) :
    IsQuotientMap (subcomplexCover E) := by
  have hsurj : Function.Surjective (subcomplexCover E) := by
    intro x
    have hu := RelCWComplex.union (C := (E : Set K)) (D := ∅)
    rw [empty_union] at hu
    have hx : x.val ∈ ⋃ d, ⋃ j : cell (E : Set K) d, closedCell d j :=
      hu.symm ▸ x.property
    obtain ⟨d, j, v, hv, hvx⟩ := by simpa only [mem_iUnion] using hx
    exact ⟨⟨⟨d, j⟩, ⟨v, hv⟩⟩, Subtype.ext hvx⟩
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen ?_, hsurj⟩
  intro U
  constructor
  · intro hU
    rw [← isClosed_compl_iff]
    apply E.closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
    apply RelCWComplex.closed' (C := (E : Set K)) _ (by rintro _ ⟨x, _, rfl⟩; exact x.property)
    refine ⟨?_, by simp⟩
    intro d j
    let inc : Disk d → Σ j : SubCells E, Disk j.1 := fun v => ⟨⟨d, j⟩, v⟩
    have hinc : Continuous inc :=
      @continuous_sigmaMk (SubCells E) (fun j => (Disk j.1 : Type)) _ ⟨d, j⟩
    let V : Set (Disk d) := inc ⁻¹' (subcomplexCover E ⁻¹' Uᶜ)
    have hV : IsClosed V := hU.isClosed_compl.preimage hinc
    let g : Disk d → K := fun v => (subcomplexChart E ⟨d, j⟩ v).val
    have hg : Continuous g := continuous_subtype_val.comp (subcomplexChart E ⟨d, j⟩).continuous
    have he : g '' V = Subtype.val '' Uᶜ ∩ closedCell d j := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨subcomplexChart E ⟨d, j⟩ v, hv, rfl⟩, ⟨v.val, v.property, rfl⟩⟩
      · rintro ⟨⟨x, hx, rfl⟩, v, hv, h⟩
        let z : Disk d := ⟨v, hv⟩
        have heq : subcomplexChart E ⟨d, j⟩ z = x := Subtype.ext h
        refine ⟨z, ?_, h⟩
        change subcomplexChart E ⟨d, j⟩ z ∈ Uᶜ
        rwa [heq]
    change IsClosed (Subtype.val '' Uᶜ ∩ closedCell d j)
    rw [← he]
    exact (hV.isCompact.image hg).isClosed
  · intro hU
    exact hU.preimage (continuous_sigma fun j => (subcomplexChart E j).continuous)

theorem continuous_cylinder_from_sigma
    {ι : Type u} {D : ι → Type v} [∀ j, TopologicalSpace (D j)]
    {Y Z : Type w} [TopologicalSpace Y] [TopologicalSpace Z]
    {q : (Σ j, D j) → Y} (hq : IsQuotientMap q) {F : I × Y → Z}
    (hF : ∀ j, Continuous (fun p : I × D j => F (p.1, q ⟨j, p.2⟩))) :
    Continuous F := by
  apply hq.continuous_lift_prod_right
  let sw : (I × (Σ j, D j)) → (Σ j, I × D j) := fun p => ⟨p.2.1, p.1, p.2.2⟩
  have hsw : Continuous sw := by
    let e : (Σ j, D j) × I ≃ₜ (Σ j, D j × I) := Homeomorph.sigmaProdDistrib
    have hrev : Continuous (fun p : Σ j, D j × I => ⟨p.1, p.2.swap⟩ :
        (Σ j, D j × I) → (Σ j, I × D j)) :=
      continuous_sigma fun _ => continuous_sigmaMk.comp continuous_swap
    exact hrev.comp (e.continuous.comp continuous_swap)
  have h : Continuous (fun p : Σ j, I × D j => F (p.2.1, q ⟨p.1, p.2.2⟩)) :=
    continuous_sigma hF
  exact h.comp hsw

theorem continuous_cylinder_subcomplex (E : Subcomplex (Set.univ : Set K))
    {Y : Type u} [TopologicalSpace Y] {F : I × E → Y}
    (hF : ∀ j : SubCells E, Continuous
      (fun p : I × Disk j.1 => F (p.1, subcomplexChart E j p.2))) : Continuous F :=
  continuous_cylinder_from_sigma (subcomplexCover_quotient E) hF

end OMA.Mo267669

end

/-! ## Charts for top-dimensional open cells of a skeleton -/

section

open Set Metric Topology
open Topology.RelCWComplex

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

abbrev Skel (K : Type u) [TopologicalSpace K] [T2Space K]
    [RelCWComplex (Set.univ : Set K) ∅] (d : ℕ) :=
  skeletonLT (Set.univ : Set K) d

theorem closedCell_disjoint_top_openCell {d m : ℕ} (hd : d ≤ m)
    (i : cell (Set.univ : Set K) d) (j : cell (Set.univ : Set K) m)
    (hij : (⟨d, i⟩ : AllCells K) ≠ ⟨m, j⟩) :
    Disjoint (closedCell d i) (openCell m j) := by
  rw [← cellFrontier_union_openCell_eq_closedCell, disjoint_union_left]
  exact ⟨(disjoint_skeletonLT_openCell (by exact_mod_cast hd)).mono_left
    (cellFrontier_subset_skeletonLT d i), disjoint_openCell_of_ne hij⟩

theorem topCell_open {m : ℕ} (j : cell (Set.univ : Set K) m) :
    IsOpen (Subtype.val ⁻¹' openCell m j : Set (Skel K (m + 1))) := by
  let S : Set K := Skel K (m + 1)
  have hs : IsClosed S := (Skel K (m + 1)).closed
  have hclosed : IsClosed (S \ openCell m j) := by
    apply RelCWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
      (C := Set.univ) (D := ∅) (subset_univ _) (by simp)
    intro d _ i
    by_cases high : m < d
    · exact Or.inl ((disjoint_skeletonLT_openCell (by exact_mod_cast (Nat.succ_le_of_lt high))).mono_left
        sdiff_subset)
    · right
      have hd : d ≤ m := Nat.le_of_not_gt high
      have hiS : closedCell d i ⊆ S := by
        change closedCell d i ⊆ Skel K (m + 1)
        apply (closedCell_subset_skeletonLT d i).trans
        exact skeletonLT_mono (by exact_mod_cast (Nat.succ_le_succ hd))
      by_cases hij : (⟨d, i⟩ : AllCells K) = ⟨m, j⟩
      · have ed : d = m := congrArg Sigma.fst hij
        subst d
        have ei : i = j := by simpa using hij
        subst i
        have hx : (S \ openCell m j) ∩ closedCell m j = cellFrontier m j := by
          ext x
          have hdis : Disjoint (cellFrontier m j) (openCell m j) :=
            (disjoint_skeletonLT_openCell le_rfl).mono_left (cellFrontier_subset_skeletonLT _ _)
          constructor
          · rintro ⟨⟨_, hxo⟩, hxc⟩
            rw [← cellFrontier_union_openCell_eq_closedCell] at hxc
            exact hxc.resolve_right hxo
          · intro hx
            have hc := cellFrontier_subset_closedCell m j hx
            exact ⟨⟨hiS hc, fun h => Set.disjoint_left.mp hdis hx h⟩, hc⟩
        rw [hx]
        exact isClosed_cellFrontier
      · have hdis := closedCell_disjoint_top_openCell hd i j hij
        have he : (S \ openCell m j) ∩ closedCell d i = closedCell d i :=
          inter_eq_right.2 (fun x hx => ⟨hiS hx, fun h => Set.disjoint_left.mp hdis hx h⟩)
        rw [he]
        exact isClosed_closedCell
  rw [← isClosed_compl_iff]
  have hc : IsClosed (Subtype.val ⁻¹' (S \ openCell m j) : Set (Skel K (m + 1))) :=
    hclosed.preimage continuous_subtype_val
  convert hc using 1
  ext x
  exact ⟨fun hn => ⟨x.property, hn⟩, fun h => h.2⟩

noncomputable def topCellMap {m : ℕ}
    (j : cell (Set.univ : Set K) m) (x : Cube m) : Skel K (m + 1) := by
  classical
  let y : Disk m := if h : x ∈ closedBall 0 1 then ⟨x, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩
  exact ⟨map m j y.val, (closedCell_subset_skeletonLT m j) ⟨y.val, y.property, rfl⟩⟩

theorem topCellMap_on_disk {m : ℕ} (j : cell (Set.univ : Set K) m) (x : Cube m)
    (hx : x ∈ closedBall 0 1) : (topCellMap j x).val = map m j x := by
  classical
  simp [topCellMap, hx]

theorem topCellMap_continuousOn_disk {m : ℕ} (j : cell (Set.univ : Set K) m) :
    ContinuousOn (topCellMap j) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact ((continuousOn_iff_continuous_domRestrict.mp
    (RelCWComplex.continuousOn m j)).congr (fun x => (topCellMap_on_disk j _ x.property).symm))

theorem topCellMap_open_embedding {m : ℕ} (j : cell (Set.univ : Set K) m) :
    IsEmbedding ((OpenCube m).domRestrict (topCellMap j)) := by
  apply IsEmbedding.subtypeVal.of_comp_iff.mp
  have he : Subtype.val ∘ (OpenCube m).domRestrict (topCellMap j) =
      (OpenCube m).domRestrict (map m j) := by
    funext x
    exact topCellMap_on_disk j _ (ball_subset_closedBall x.property)
  rw [he]
  exact cell_open_embedding ⟨m, j⟩

noncomputable def topCellHomeomorph {m : ℕ} (j : cell (Set.univ : Set K) m) :
    OpenPartialHomeomorph (Cube m) (Skel K (m + 1)) where
  toPartialHomeomorph := {
    toPartialEquiv := embeddedPartialEquiv (OpenCube m) (topCellMap j) (topCellMap_open_embedding j)
    continuousOn_toFun := (topCellMap_continuousOn_disk j).mono ball_subset_closedBall
    continuousOn_invFun := embeddedPartialEquiv_continuousOn_symm
      (OpenCube m) (topCellMap j) (topCellMap_open_embedding j) }
  open_source := isOpen_ball
  open_target := by
    convert topCell_open j using 1
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, (topCellMap_on_disk j _ (ball_subset_closedBall x.property)).symm⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨⟨x, hx⟩, Subtype.ext ((topCellMap_on_disk j _ (ball_subset_closedBall hx)).trans he)⟩

theorem topCellHomeomorph_target {m : ℕ} (j : cell (Set.univ : Set K) m)
    (y : Skel K (m + 1)) : y ∈ (topCellHomeomorph j).target ↔ y.val ∈ openCell m j := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, x.property, (topCellMap_on_disk j _ (ball_subset_closedBall x.property)).symm⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, hx⟩, Subtype.ext ((topCellMap_on_disk j _ (ball_subset_closedBall hx)).trans he)⟩

end OMA.Mo267669

end

/-! ## Radial deformation inside a single top-dimensional cell -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

variable {m : ℕ} (j : cell (Set.univ : Set K) m)

theorem topCellMap_boundary {v : Disk m} (hv : ‖v.val‖ = 1) :
    (topCellMap j v.val).val ∈ Skel K m := by
  rw [topCellMap_on_disk j _ v.property]
  exact cellFrontier_subset_skeletonLT m j ⟨v.val, mem_sphere.mpr (by
    rw [dist_zero_right]; exact hv), rfl⟩

theorem topCellMap_boundary_not_open {v : Disk m} (hv : ‖v.val‖ = 1) :
    topCellMap j v.val ∉ (topCellHomeomorph j).target := by
  intro ht
  exact (Set.disjoint_left.mp (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl))
    (topCellMap_boundary j hv) ((topCellHomeomorph_target j _).mp ht)

theorem disk_outside_open_norm {v : Disk m} (h : v.val ∉ OpenCube m) :
    ‖v.val‖ = 1 := by
  apply le_antisymm
  · simpa only [mem_closedBall, dist_zero_right] using v.property
  · exact le_of_not_gt (fun h' => h (mem_ball.mpr (by rw [dist_zero_right]; exact h')))

noncomputable def cellDiskChart : C(Disk m, Skel K (m + 1)) :=
  ⟨fun v => topCellMap j v.val,
    continuousOn_iff_continuous_domRestrict.mp (topCellMap_continuousOn_disk j)⟩

abbrev CellPuncture (p : Cube m) :=
  {x : Skel K (m + 1) | x ≠ topCellMap j p}

theorem cellDiskChart_puncture {p : Cube m} (hp : p ∈ OpenCube m) (v : Disk m)
    (hv : v.val ≠ p) : cellDiskChart j v ≠ topCellMap j p := by
  intro he
  by_cases hvo : v.val ∈ OpenCube m
  · apply hv
    exact congrArg Subtype.val <| (topCellMap_open_embedding j).injective
      (show (OpenCube m).domRestrict (topCellMap j) ⟨v.val, hvo⟩ =
        (OpenCube m).domRestrict (topCellMap j) ⟨p, hp⟩ from he)
  · have ht : topCellMap j p ∈ (topCellHomeomorph j).target :=
      (topCellHomeomorph j).map_source hp
    change topCellMap j v.val = topCellMap j p at he
    exact topCellMap_boundary_not_open j (disk_outside_open_norm hvo) (he.symm ▸ ht)

noncomputable def openCellCoord {p : Cube m} (y : CellPuncture j p)
    (hy : y.val ∈ (topCellHomeomorph j).target) : PuncturedDisk p :=
  ⟨⟨(topCellHomeomorph j).symm y.val,
      ball_subset_closedBall ((topCellHomeomorph j).map_target hy)⟩, by
    intro h
    apply y.property
    change (topCellHomeomorph j).symm y.val = p at h
    have he := (topCellHomeomorph j).right_inv hy
    rw [h] at he
    exact he.symm⟩

noncomputable def removeCellFun (p : Cube m) (hp : p ∈ OpenCube m)
    (q : I × CellPuncture j p) : Skel K (m + 1) := by
  classical
  exact if h : q.2.val ∈ (topCellHomeomorph j).target
    then cellDiskChart j (radialHomotopy p hp (q.1, openCellCoord j q.2 h))
    else q.2.val

theorem removeCellFun_chart {p : Cube m} (hp : p ∈ OpenCube m) (t : I)
    (v : PuncturedDisk p) :
    removeCellFun j p hp
        (t, ⟨cellDiskChart j v.val, cellDiskChart_puncture j hp v.val v.property⟩) =
      cellDiskChart j (radialHomotopy p hp (t, v)) := by
  classical
  by_cases hv : v.val.val ∈ OpenCube m
  · have ht : cellDiskChart j v.val ∈ (topCellHomeomorph j).target :=
      (topCellHomeomorph j).map_source hv
    unfold removeCellFun
    rw [dif_pos ht]
    congr 1
    have he : openCellCoord j
        ⟨cellDiskChart j v.val, cellDiskChart_puncture j hp v.val v.property⟩ ht = v := by
      apply Subtype.ext
      apply Subtype.ext
      exact (topCellHomeomorph j).left_inv hv
    rw [he]
  · have hnorm := disk_outside_open_norm hv
    have hn : cellDiskChart j v.val ∉ (topCellHomeomorph j).target :=
      topCellMap_boundary_not_open j hnorm
    unfold removeCellFun
    rw [dif_neg hn, radialHomotopy_fixes hp t v hnorm]

set_option maxHeartbeats 1200000 in
theorem removeCellFun_continuous (p : Cube m) (hp : p ∈ OpenCube m) :
    Continuous (removeCellFun j p hp) := by
  classical
  let S : Set (Skel K (m + 1)) := range (cellDiskChart j)
  let A : Set (I × CellPuncture j p) := {q | q.2.val ∈ S}
  let B : Set (I × CellPuncture j p) := {q | q.2.val ∉ (topCellHomeomorph j).target}
  have hA : IsClosed A :=
    (isCompact_range (cellDiskChart j).continuous).isClosed.preimage
      (continuous_subtype_val.comp continuous_snd)
  have hB : IsClosed B :=
    (topCellHomeomorph j).open_target.isClosed_compl.preimage
      (continuous_subtype_val.comp continuous_snd)
  have hcov : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro q
    by_cases he : q.2.val ∈ (topCellHomeomorph j).target
    · left
      exact ⟨(openCellCoord j q.2 he).val, (topCellHomeomorph j).right_inv he⟩
    · exact Or.inr he
  have hcB : ContinuousOn (removeCellFun j p hp) B :=
    (continuous_subtype_val.comp continuous_snd).continuousOn.congr
      (fun q hq => dif_neg hq)
  have hcA : ContinuousOn (removeCellFun j p hp) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    let q (v : Disk m) : S := ⟨cellDiskChart j v, ⟨v, rfl⟩⟩
    have hq : Continuous q := (cellDiskChart j).continuous.subtype_mk _
    have hq' : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq (by
      rintro ⟨_, v, rfl⟩
      exact ⟨v, rfl⟩)
    let U : Set S := {y | y.val ≠ topCellMap j p}
    have hU : IsOpen U := isOpen_compl_singleton.preimage continuous_subtype_val
    let Q : I × U → Skel K (m + 1) := fun z =>
      removeCellFun j p hp (z.1, ⟨z.2.val.val, z.2.property⟩)
    have hQ : Continuous Q := by
      apply (hq'.restrictPreimage_isOpen hU).continuous_lift_prod_right
      let v (w : q ⁻¹' U) : PuncturedDisk p :=
        ⟨w.val, by
          intro he
          apply w.property
          change cellDiskChart j w.val = topCellMap j p
          change topCellMap j w.val.val = topCellMap j p
          rw [he]⟩
      have hv : Continuous v := continuous_subtype_val.subtype_mk _
      have hcomp : Continuous (fun z : I × (q ⁻¹' U) =>
        cellDiskChart j (radialHomotopy p hp (z.1, v z.2))) :=
        (cellDiskChart j).continuous.comp <|
          (radialHomotopy p hp).continuous.comp (continuous_fst.prodMk (hv.comp continuous_snd))
      convert hcomp using 1
      funext z
      exact removeCellFun_chart j hp z.1 (v z.2)
    let L (a : A) : I × U :=
      (a.val.1, ⟨⟨a.val.2.val, a.property⟩, a.val.2.property⟩)
    have hL : Continuous L :=
      (continuous_fst.comp continuous_subtype_val).prodMk <|
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
    exact hQ.comp hL
  exact continuousOn_univ.mp (hcov ▸ hcA.union_of_isClosed hcB hA hB)

theorem removeCellFun_zero {p : Cube m} (hp : p ∈ OpenCube m) (y : CellPuncture j p) :
    removeCellFun j p hp (0, y) = y.val := by
  classical
  unfold removeCellFun
  split_ifs with h
  · rw [radialHomotopy_zero]
    exact (topCellHomeomorph j).right_inv h
  · rfl

theorem removeCellFun_one {p : Cube m} (hp : p ∈ OpenCube m) (y : CellPuncture j p) :
    removeCellFun j p hp (1, y) ∉ (topCellHomeomorph j).target := by
  classical
  unfold removeCellFun
  split_ifs with h
  · exact topCellMap_boundary_not_open j (radialHomotopy_one hp _)
  · exact h

theorem removeCellFun_fixed {p : Cube m} (hp : p ∈ OpenCube m) (t : I) (y : CellPuncture j p)
    (hy : y.val ∉ (topCellHomeomorph j).target) :
    removeCellFun j p hp (t, y) = y.val :=
  dif_neg hy

theorem removeCellFun_support {p : Cube m} (hp : p ∈ OpenCube m) (t : I) (y : CellPuncture j p) :
    removeCellFun j p hp (t, y) = y.val ∨
      (removeCellFun j p hp (t, y)).val ∈ closedCell m j := by
  classical
  unfold removeCellFun
  split_ifs with h
  · let r := radialHomotopy p hp (t, openCellCoord j y h)
    right
    change (topCellMap j r.val).val ∈ closedCell m j
    rw [topCellMap_on_disk j _ r.property]
    exact ⟨r.val, r.property, rfl⟩
  · exact Or.inl rfl

end OMA.Mo267669

end

/-! ## Eliminating all top-dimensional cells from the image of a disk -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

theorem removeCellFun_one_lower {m : ℕ} (j : cell (Set.univ : Set K) m)
    {p : Cube m} (hp : p ∈ OpenCube m) (y : CellPuncture j p)
    (hy : y.val ∈ (topCellHomeomorph j).target) :
    (removeCellFun j p hp (1, y)).val ∈ Skel K m := by
  classical
  unfold removeCellFun
  rw [dif_pos hy]
  exact topCellMap_boundary j (radialHomotopy_one hp _)

theorem eliminate_one_cell {m n : ℕ} (hnm : n < m)
    (j : cell (Set.univ : Set K) m) (f : C(Disk n, Skel K (m + 1))) :
    ∃ g : C(Disk n, Skel K (m + 1)),
      (f.HomotopicRel g {x | (f x).val ∉ openCell m j}) ∧
      (∀ x, (g x).val ∉ openCell m j) ∧
      (∀ x, (f x).val ∈ openCell m j → (g x).val ∈ Skel K m) := by
  let e := topCellHomeomorph j
  obtain ⟨g₀, H, p, hp₀, hav, hfix, hsupp⟩ := perturb_in_open_cell hnm e rfl f
  have hp : p ∈ OpenCube m := ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1) hp₀
  let A : Set (Disk n) := {x | (f x).val ∉ openCell m j}
  have H₁ : f.HomotopyRel g₀ A :=
    ⟨H, fun t x hx => hfix t x (fun he => hx ((topCellHomeomorph_target j _).mp he))⟩
  let inP : C(Disk n, CellPuncture j p) :=
    ⟨fun x => ⟨g₀ x, fun he => hav ⟨x, he⟩⟩, g₀.continuous.subtype_mk _⟩
  let T : C(I × Disk n, Skel K (m + 1)) :=
    ⟨fun q => removeCellFun j p hp (q.1, inP q.2),
      (removeCellFun_continuous j p hp).comp
        (continuous_fst.prodMk (inP.continuous.comp continuous_snd))⟩
  let G : C(Disk n, Skel K (m + 1)) :=
    ⟨fun x => T (1, x), T.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have H₂ : g₀.HomotopyRel G A := by
    refine ⟨⟨T, fun x => removeCellFun_zero j hp (inP x), fun _ => rfl⟩, ?_⟩
    intro t x hx
    apply removeCellFun_fixed
    change g₀ x ∉ e.target
    rw [← H₁.fst_eq_snd hx]
    exact fun he => hx ((topCellHomeomorph_target j _).mp he)
  refine ⟨G, ⟨H₁.trans H₂⟩, ?_, ?_⟩
  · intro x hx
    apply removeCellFun_one j hp (inP x)
    exact (topCellHomeomorph_target j _).mpr hx
  · intro x hx
    apply removeCellFun_one_lower
    change g₀ x ∈ e.target
    rcases hsupp 1 x with he | he
    · rw [H.apply_one] at he
      rw [he]
      exact (topCellHomeomorph_target j _).mpr hx
    · rwa [H.apply_one] at he

set_option maxHeartbeats 1000000 in
theorem eliminate_top_cells {m n : ℕ} (hnm : n < m)
    (f : C(Disk n, Skel K (m + 1)))
    (hwall : ∀ x : DiskWall n, (f x.val).val ∈ Skel K m) :
    ∃ g : C(Disk n, Skel K (m + 1)),
      f.HomotopicRel g {x | ‖x.val‖ = 1} ∧
      ∀ x, (g x).val ∈ Skel K m := by
  classical
  let S : Set K := range (fun x : Disk n => (f x).val)
  have hS : IsCompact S := isCompact_range (continuous_subtype_val.comp f.continuous)
  let i (j : cell (Set.univ : Set K) m) : AllCells K := ⟨m, j⟩
  have hi : Function.Injective i := by
    intro a b h
    exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  let cells : Finset (cell (Set.univ : Set K) m) :=
    ((compact_meets_finite_cells hS).preimage (Set.injOn_of_injective hi)).toFinset
  have hmem : ∀ j x, (f x).val ∈ openCell m j → j ∈ cells := by
    intro j x hx
    apply (Set.Finite.mem_toFinset _).2
    exact ⟨(f x).val, ⟨x, rfl⟩, hx⟩
  clear_value cells
  clear hS S
  induction cells using Finset.induction_on generalizing f with
  | empty =>
      refine ⟨f, ⟨ContinuousMap.HomotopyRel.refl _ _⟩, ?_⟩
      intro x
      have hx := (f x).property
      rcases RelCWComplex.mem_skeletonLT_iff.mp hx with he | ⟨d, hd, j, h⟩
      · exact he.elim
      have hd' : d < m + 1 := by exact_mod_cast hd
      have hlt : d < m := by
        by_contra! hn
        have : d = m := by omega
        subst d
        exact Finset.notMem_empty j (hmem j x h)
      exact RelCWComplex.mem_skeletonLT_iff.mpr (.inr ⟨d, by exact_mod_cast hlt, j, h⟩)
  | @insert j F hj ih =>
      obtain ⟨g, ⟨H⟩, havoid, hlow⟩ := eliminate_one_cell hnm j f
      have hout (x : DiskWall n) : (f x.val).val ∉ openCell m j :=
        fun hx => (Set.disjoint_left.mp
          (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl)) (hwall x) hx
      have hwall' (x : DiskWall n) : (g x.val).val ∈ Skel K m := by
        rw [← H.fst_eq_snd (hout x)]
        exact hwall x
      have hmem' : ∀ k x, (g x).val ∈ openCell m k → k ∈ F := by
        intro k x hx
        have hkj : k ≠ j := by
          intro he
          subst k
          exact havoid x hx
        by_cases hfx : (f x).val ∈ openCell m j
        · exact ((Set.disjoint_left.mp
            (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl)) (hlow x hfx) hx).elim
        · have hfxk : (f x).val ∈ openCell m k := by
            rwa [H.fst_eq_snd hfx]
          exact (Finset.mem_insert.mp (hmem k x hfxk)).resolve_left hkj
      obtain ⟨g', ⟨H'⟩, hG⟩ := ih g hwall' hmem'
      let H₀ : f.HomotopyRel g {x | ‖x.val‖ = 1} :=
        ⟨H.toHomotopy, fun t x hx => H.eq_fst t (hout ⟨x, hx⟩)⟩
      exact ⟨g', ⟨H₀.trans H'⟩, hG⟩

end OMA.Mo267669

end

/-! ## Cellular approximation on a disk relative to its boundary -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

theorem skel_mono {a b : ℕ} (h : a ≤ b) :
    (Skel K a : Set K) ⊆ Skel K b :=
  skeletonLT_mono (by exact_mod_cast h)

theorem exists_full_skel (h : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅)) :
    ∃ N, ∀ x : K, x ∈ Skel K N := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h.eventually_isEmpty_cell
  refine ⟨N, fun x => ?_⟩
  have hx : x ∈ ⋃ n : ℕ, (Skel K n : Set K) := by
    rw [iUnion_skeletonLT_eq_complex]
    exact mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  rcases RelCWComplex.mem_skeletonLT_iff.mp hn with he | ⟨k, _, j, hj⟩
  · exact he.elim
  have hk : k < N := lt_of_not_ge fun hge => (hN k hge).false j
  exact RelCWComplex.mem_skeletonLT_iff.mpr (.inr ⟨k, by exact_mod_cast hk, j, hj⟩)

theorem disk_approximation_bounded {n : ℕ} (N : ℕ) (f : C(Disk n, K))
    (hf : ∀ x, f x ∈ Skel K N)
    (hwall : ∀ x : DiskWall n, f x.val ∈ Skel K (n + 1)) :
    ∃ g : C(Disk n, K), f.HomotopicRel g {x | ‖x.val‖ = 1} ∧
      ∀ x, g x ∈ Skel K (n + 1) := by
  induction N generalizing f with
  | zero =>
    exact ⟨f, ⟨ContinuousMap.HomotopyRel.refl _ _⟩, fun x => skel_mono (Nat.zero_le _) (hf x)⟩
  | succ m ih =>
    by_cases h : m ≤ n
    · exact ⟨f, ⟨ContinuousMap.HomotopyRel.refl _ _⟩,
        fun x => skel_mono (Nat.succ_le_succ h) (hf x)⟩
    · have hnm : n < m := Nat.lt_of_not_ge h
      let F : C(Disk n, Skel K (m + 1)) :=
        ⟨fun x => ⟨f x, hf x⟩, f.continuous.subtype_mk _⟩
      obtain ⟨G, ⟨HG⟩, hG⟩ := eliminate_top_cells hnm F
        (fun x => skel_mono hnm (hwall x))
      let val : C(Skel K (m + 1), K) := ⟨Subtype.val, continuous_subtype_val⟩
      let g : C(Disk n, K) := val.comp G
      let H : f.HomotopyRel g {x | ‖x.val‖ = 1} :=
        ⟨⟨val.comp HG.toHomotopy.toContinuousMap,
          fun x => congrArg Subtype.val (HG.toHomotopy.apply_zero x),
          fun x => congrArg Subtype.val (HG.toHomotopy.apply_one x)⟩,
          fun t x hx => congrArg Subtype.val (HG.eq_fst t hx)⟩
      have hgw (x : DiskWall n) : g x.val ∈ Skel K (n + 1) := by
        rw [← H.fst_eq_snd x.property]
        exact hwall x
      obtain ⟨g', ⟨H'⟩, hg'⟩ := ih g hG hgw
      exact ⟨g', ⟨H.trans H'⟩, hg'⟩

theorem disk_approximation
    (h : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅))
    {n : ℕ} (f : C(Disk n, K))
    (hwall : ∀ x : DiskWall n, f x.val ∈ Skel K (n + 1)) :
    ∃ g : C(Disk n, K), f.HomotopicRel g {x | ‖x.val‖ = 1} ∧
      ∀ x, g x ∈ Skel K (n + 1) := by
  obtain ⟨N, hN⟩ := exists_full_skel h
  exact disk_approximation_bounded N f (fun x => hN (f x)) hwall

end OMA.Mo267669

end

/-! ## Gluing compatible homotopies across a skeleton -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

noncomputable def cellWallChart {d : ℕ} (i : cell (Set.univ : Set K) d) :
    C(DiskWall d, Skel K d) :=
  ⟨fun x => ⟨(cellDiskChart i x.val).val, topCellMap_boundary i x.property⟩,
    (continuous_subtype_val.comp ((cellDiskChart i).continuous.comp
      continuous_subtype_val)).subtype_mk _⟩

theorem exists_top_cell {d : ℕ} (y : Skel K (d + 1)) (hy : y.val ∉ Skel K d) :
    ∃ i : cell (Set.univ : Set K) d, y.val ∈ openCell d i := by
  rcases RelCWComplex.mem_skeletonLT_iff.mp y.property with he | ⟨k, hk, i, hi⟩
  · exact he.elim
  have hk' : k < d + 1 := by exact_mod_cast hk
  have hk'' : ¬k < d := fun h =>
    hy (RelCWComplex.mem_skeletonLT_iff.mpr (.inr ⟨k, by exact_mod_cast h, i, hi⟩))
  have he : k = d := by omega
  subst k
  exact ⟨i, hi⟩

noncomputable def newCellIndex {d : ℕ} (y : Skel K (d + 1))
    (hy : y.val ∉ Skel K d) : cell (Set.univ : Set K) d :=
  Classical.choose (exists_top_cell y hy)

theorem newCellIndex_mem {d : ℕ} (y : Skel K (d + 1))
    (hy : y.val ∉ Skel K d) : y.val ∈ openCell d (newCellIndex y hy) :=
  Classical.choose_spec (exists_top_cell y hy)

noncomputable def topCellCoordinate {d : ℕ} (i : cell (Set.univ : Set K) d)
    (y : Skel K (d + 1)) (hy : y.val ∈ openCell d i) : Disk d :=
  ⟨(topCellHomeomorph i).symm y,
    ball_subset_closedBall ((topCellHomeomorph i).map_target ((topCellHomeomorph_target i y).mpr hy))⟩

theorem cellDiskChart_coordinate {d : ℕ} (i : cell (Set.univ : Set K) d)
    (y : Skel K (d + 1)) (hy : y.val ∈ openCell d i) :
    cellDiskChart i (topCellCoordinate i y hy) = y :=
  (topCellHomeomorph i).right_inv ((topCellHomeomorph_target i y).mpr hy)

theorem cellDiskChart_mem_open {d : ℕ} (i : cell (Set.univ : Set K) d)
    (v : Disk d) (hv : v.val ∈ OpenCube d) : (cellDiskChart i v).val ∈ openCell d i := by
  rw [show (cellDiskChart i v).val = map d i v.val from topCellMap_on_disk i _ v.property]
  exact ⟨v.val, hv, rfl⟩

theorem coordinate_cellDiskChart {d : ℕ} (i : cell (Set.univ : Set K) d)
    (v : Disk d) (hv : v.val ∈ OpenCube d) :
    topCellCoordinate i (cellDiskChart i v) (cellDiskChart_mem_open i v hv) = v := by
  apply Subtype.ext
  exact (topCellHomeomorph i).left_inv hv

variable {d : ℕ}
variable (A : C(I × Skel K d, K))
variable (B : (i : cell (Set.univ : Set K) d) → C(I × Disk d, K))

noncomputable def gluedSkeletonCylinder (p : I × Skel K (d + 1)) : K := by
  classical
  exact if h : p.2.val ∈ Skel K d then A (p.1, ⟨p.2.val, h⟩)
    else B (newCellIndex p.2 h) (p.1, topCellCoordinate _ p.2 (newCellIndex_mem p.2 h))

theorem gluedSkeletonCylinder_old (t : I) (x : Skel K (d + 1)) (hx : x.val ∈ Skel K d) :
    gluedSkeletonCylinder A B (t, x) = A (t, ⟨x.val, hx⟩) := by
  unfold gluedSkeletonCylinder
  exact dif_pos hx

theorem gluedSkeletonCylinder_chart
    (hB : ∀ i t (v : DiskWall d), B i (t, v.val) = A (t, cellWallChart i v))
    (i : cell (Set.univ : Set K) d) (t : I) (v : Disk d) :
    gluedSkeletonCylinder A B (t, cellDiskChart i v) = B i (t, v) := by
  classical
  by_cases hv : v.val ∈ OpenCube d
  · have hi := cellDiskChart_mem_open i v hv
    have hnot : (cellDiskChart i v).val ∉ Skel K d := fun h =>
      (Set.disjoint_left.mp (disjoint_skeletonLT_openCell (C := (univ : Set K)) le_rfl)) h hi
    have he : newCellIndex (cellDiskChart i v) hnot = i :=
      eq_of_heq (Sigma.mk.inj_iff.mp (eq_cell_of_mem (newCellIndex_mem _ hnot) hi)).2
    unfold gluedSkeletonCylinder
    rw [dif_neg hnot]
    have go (j : cell (Set.univ : Set K) d) (hj : (cellDiskChart i v).val ∈ openCell d j)
        (h : j = i) : B j (t, topCellCoordinate j (cellDiskChart i v) hj) = B i (t, v) := by
      subst j
      rw [coordinate_cellDiskChart i v hv]
    exact go _ (newCellIndex_mem _ hnot) he
  · have hwall : ‖v.val‖ = 1 := disk_outside_open_norm hv
    exact (gluedSkeletonCylinder_old A B t (cellDiskChart i v) (topCellMap_boundary i hwall)).trans
      (hB i t ⟨v, hwall⟩).symm

theorem continuous_gluedSkeletonCylinder
    (hB : ∀ i t (v : DiskWall d), B i (t, v.val) = A (t, cellWallChart i v)) :
    Continuous (gluedSkeletonCylinder A B) := by
  apply continuous_cylinder_subcomplex (Skel K (d + 1))
  rintro ⟨m, i⟩
  have index_lt (j : cell (Set.univ : Set K) m)
      (hj : j ∈ (Skel K (d + 1)).I m) : m < d + 1 := by
    rw [skeletonLT_I] at hj
    exact_mod_cast hj
  have hm := index_lt i.val i.property
  by_cases hlt : m < d
  · let q : C(Disk m, Skel K d) :=
      ⟨fun v => ⟨map m i.val v.val, skel_mono hlt
        (closedCell_subset_skeletonLT m i.val ⟨v.val, v.property, rfl⟩)⟩,
        (continuousOn_iff_continuous_domRestrict.mp
          (RelCWComplex.continuousOn m i.val)).subtype_mk _⟩
    apply (A.continuous.comp (continuous_fst.prodMk (q.continuous.comp continuous_snd))).congr
    intro p
    let y := subcomplexChart (Skel K (d + 1)) ⟨m, i⟩ p.2
    have hy : y.val ∈ Skel K d := (q p.2).property
    exact (gluedSkeletonCylinder_old A B p.1 y hy).symm
  · have hm' : m = d := by omega
    subst m
    apply (B i.val).continuous.congr
    intro p
    have he : subcomplexChart (Skel K (d + 1)) ⟨d, i⟩ p.2 = cellDiskChart i.val p.2 :=
      Subtype.ext (topCellMap_on_disk i.val _ p.2.property).symm
    rw [he, gluedSkeletonCylinder_chart A B hB]

end OMA.Mo267669

end

/-! ## Cellular approximation and the product theorem -/

section

open Set Metric Topology unitInterval
open Topology.RelCWComplex
open scoped ContinuousMap

namespace OMA.Mo267669

universe u

variable {K : Type u} [TopologicalSpace K] [T2Space K]
variable [RelCWComplex (Set.univ : Set K) ∅]

set_option maxHeartbeats 750000 in
theorem extend_cellular_approximation
    (dim : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅))
    (f : C(K, K)) {d : ℕ} (g : C(Skel K d, K))
    (H : (f.restrict (Skel K d)).Homotopy g)
    (hg : ∀ j ≤ d, ∀ y : Skel K d, y.val ∈ Skel K j → g y ∈ Skel K j) :
    ∃ g' : C(Skel K (d + 1), K),
      (f.restrict (Skel K (d + 1))).Homotopic g' ∧
      ∀ j ≤ d + 1, ∀ y : Skel K (d + 1), y.val ∈ Skel K j → g' y ∈ Skel K j := by
  classical
  let old := H.trans (ContinuousMap.Homotopy.refl g)
  have chart (i : cell (Set.univ : Set K) d) :
      ∃ B : C(I × Disk d, K),
        (∀ t (v : DiskWall d), B (t, v.val) = old (t, cellWallChart i v)) ∧
        (∀ v, B (0, v) = f (cellDiskChart i v).val) ∧
        (∀ v, B (1, v) ∈ Skel K (d + 1)) := by
    let start : C(Disk d, K) := (f.restrict (Skel K (d + 1))).comp (cellDiskChart i)
    let side : C(I × DiskWall d, K) :=
      H.toContinuousMap.comp ((ContinuousMap.fst : C(I × DiskWall d, I)).prodMk
        ((cellWallChart i).comp ContinuousMap.snd))
    have h₀ (v : DiskWall d) : side (0, v) = start v.val :=
      H.apply_zero (cellWallChart i v)
    let E := extendDiskHomotopy start side h₀
    let a : C(Disk d, K) :=
      ⟨fun v => E (1, v), E.continuous.comp (continuous_const.prodMk continuous_id)⟩
    let J : start.Homotopy a :=
      ⟨E, extendDiskHomotopy_zero start side h₀, fun _ => rfl⟩
    have J_wall (t : I) (v : DiskWall d) : J (t, v.val) = H (t, cellWallChart i v) :=
      extendDiskHomotopy_wall start side h₀ t v
    have a_wall (v : DiskWall d) : a v.val = g (cellWallChart i v) :=
      (J_wall 1 v).trans (H.apply_one _)
    have ha (v : DiskWall d) : a v.val ∈ Skel K (d + 1) := by
      rw [a_wall]
      exact skel_mono (Nat.le_succ d) (hg d le_rfl _ (cellWallChart i v).property)
    obtain ⟨b, ⟨P⟩, hb⟩ := disk_approximation dim a ha
    let Q := J.trans P.toHomotopy
    refine ⟨Q.toContinuousMap, ?_, Q.apply_zero, ?_⟩
    · intro t v
      change (J.trans P.toHomotopy) (t, v.val) =
        (H.trans (ContinuousMap.Homotopy.refl g)) (t, cellWallChart i v)
      rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact J_wall _ _
      · exact (P.eq_fst _ v.property).trans (a_wall v)
    · intro v
      change Q (1, v) ∈ Skel K (d + 1)
      rw [Q.apply_one]
      exact hb v
  choose B hside hzero hone using chart
  let G : C(I × Skel K (d + 1), K) :=
    ⟨gluedSkeletonCylinder old.toContinuousMap B,
      continuous_gluedSkeletonCylinder old.toContinuousMap B hside⟩
  let g' : C(Skel K (d + 1), K) :=
    ⟨fun x => G (1, x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have G_old (t : I) (x : Skel K (d + 1)) (hx : x.val ∈ Skel K d) :
      G (t, x) = old (t, ⟨x.val, hx⟩) :=
    gluedSkeletonCylinder_old old.toContinuousMap B t x hx
  have G_new (t : I) (x : Skel K (d + 1)) (hx : x.val ∉ Skel K d) :
      ∃ i v, cellDiskChart i v = x ∧ G (t, x) = B i (t, v) := by
    obtain ⟨i, hi⟩ := exists_top_cell x hx
    let v := topCellCoordinate i x hi
    have he : cellDiskChart i v = x := cellDiskChart_coordinate i x hi
    refine ⟨i, v, he, ?_⟩
    rw [← he]
    exact gluedSkeletonCylinder_chart old.toContinuousMap B hside i t v
  refine ⟨g', ⟨⟨G, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro x
    by_cases hx : x.val ∈ Skel K d
    · exact (G_old 0 x hx).trans (old.apply_zero _)
    · obtain ⟨i, v, he, hv⟩ := G_new 0 x hx
      change G (0, x) = f x.val
      rw [hv, hzero, he]
  · intro j hj x hx
    change G (1, x) ∈ Skel K j
    by_cases ho : x.val ∈ Skel K d
    · rw [G_old 1 x ho, old.apply_one]
      by_cases hle : j ≤ d
      · exact hg j hle ⟨x.val, ho⟩ hx
      · exact skel_mono (by omega : d ≤ j) (hg d le_rfl ⟨x.val, ho⟩ ho)
    · have he : j = d + 1 := by
        by_contra hne
        exact ho (skel_mono (by omega : j ≤ d) hx)
      subst j
      obtain ⟨i, v, _, hv⟩ := G_new 1 x ho
      rw [hv]
      exact hone i v

theorem finite_cellular_selfMap
    (dim : RelCWComplex.FiniteDimensional (Set.univ : Set K) (D := ∅)) (f : C(K, K)) :
    ∃ g : C(K, K), IsCellularSelfMap g ∧ f.Homotopic g := by
  have skel_approx (d : ℕ) : ∃ g : C(Skel K d, K),
      (f.restrict (Skel K d)).Homotopic g ∧
      ∀ j ≤ d, ∀ y : Skel K d, y.val ∈ Skel K j → g y ∈ Skel K j := by
    induction d with
    | zero =>
      refine ⟨f.restrict (Skel K 0), ContinuousMap.Homotopic.refl _, ?_⟩
      intro _ _ y _
      have hy := y.property
      change y.val ∈ skeletonLT (Set.univ : Set K) 0 at hy
      rw [← SetLike.mem_coe, skeletonLT_zero_eq_base] at hy
      exact hy.elim
    | succ d ih =>
      obtain ⟨g, ⟨H⟩, hg⟩ := ih
      exact extend_cellular_approximation dim f g H hg
  obtain ⟨N, hN⟩ := exists_full_skel dim
  obtain ⟨g, ⟨H⟩, hg⟩ := skel_approx N
  let ι : C(K, Skel K N) := ⟨fun x => ⟨x, hN x⟩, continuous_id.subtype_mk _⟩
  refine ⟨g.comp ι, ?_, ⟨H.compContinuousMap ι⟩⟩
  intro j x hx
  by_cases hj : j ≤ N
  · exact hg j hj (ι x) hx
  · exact skel_mono (le_of_not_ge hj) (hN (g (ι x)))

theorem cellularApproximation : CellularApproximation.{u} := by
  intro K _ _ _ dim f
  exact finite_cellular_selfMap dim f

end OMA.Mo267669

end

theorem OMA.solution : type_of% @OMA.S_mo_267669.main := by
  exact OMA.Mo267669.product_finiteCWType_of_cellular OMA.Mo267669.cellularApproximation
