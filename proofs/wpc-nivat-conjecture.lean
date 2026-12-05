import OMAStatements.S_wpc_nivat_conjecture
import Mathlib

-- Nivat's conjecture.
--
-- The ported part of this file is NOT the work of the submitter. Source:
--   https://github.com/boonsuan/nivat , commit 0d94547e934418c9d1b75fcbb7d6af493e86759d
--   Author: Boon Suan Ho (GitHub boonsuan)
--   Paper: boonsuan, A proof of Nivat's conjecture (Palomar PALOMAR-2026-09-14-000003),
--   https://github.com/boonsuan/nivat
-- Licence of the source (MIT), reproduced as the licence requires; double quotes of the
-- original text are written as single quotes because the site forbids that character:
--
--   MIT License
--
--   Copyright (c) 2026 Boon Suan Ho
--
--   Permission is hereby granted, free of charge, to any person obtaining a copy
--   of this software and associated documentation files (the 'Software'), to deal
--   in the Software without restriction, including without limitation the rights
--   to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
--   copies of the Software, and to permit persons to whom the Software is
--   furnished to do so, subject to the following conditions:
--
--   The above copyright notice and this permission notice shall be included in all
--   copies or substantial portions of the Software.
--
--   THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
--   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
--   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
--   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
--   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
--   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
--   SOFTWARE.
--
-- Changes made for this site (one file of at most 512 KiB, Lean 4.33.1 with its Mathlib,
-- restricted syntax): the modules reachable from the root were concatenated in import order,
-- each in its own section; comments and declarations the final theorem does not use were
-- removed; file-level options were attached to the declarations they covered; attributes the
-- site does not allow were removed and their call sites adjusted; names that differ in the
-- pinned Mathlib were adapted. Only those adaptations, the reindexing bridge OMA.NivatBridge
-- (Fin m x Fin n patterns to the source's rectangle [0,m) x [0,n)) and the final theorem are new.

section

namespace Nivat

abbrev Lattice := ℤ × ℤ

abbrev Configuration (A : Type*) := Lattice → A

def shift {A : Type*} (h : Lattice) (c : Configuration A) : Configuration A :=
  fun z => c (z + h)

def FiniteRange {A : Type*} (c : Configuration A) : Prop := (Set.range c).Finite

def IsPeriod {A : Type*} (c : Configuration A) (h : Lattice) : Prop :=
  ∀ z, c (z + h) = c z

def Periodic {A : Type*} (c : Configuration A) : Prop :=
  ∃ h : Lattice, h ≠ 0 ∧ IsPeriod c h

def difference {A : Type*} [AddCommGroup A] (h : Lattice)
    (c : Configuration A) : Configuration A := shift h c - c

@[simp] theorem shift_apply {A : Type*} (h : Lattice) (c : Configuration A) (z) :
    shift h c z = c (z + h) := rfl

@[simp] theorem shift_zero {A : Type*} (c : Configuration A) : shift 0 c = c := by
  funext z
  simp [shift]

theorem shift_add {A : Type*} (h t : Lattice) (c : Configuration A) :
    shift (h + t) c = shift h (shift t c) := by
  funext z
  simp [shift, add_assoc]

theorem shift_comm {A : Type*} (h t : Lattice) (c : Configuration A) :
    shift h (shift t c) = shift t (shift h c) := by
  rw [← shift_add, ← shift_add, add_comm h t]

theorem isPeriod_iff_shift_eq {A : Type*} (c : Configuration A) (h : Lattice) :
    IsPeriod c h ↔ shift h c = c := by
  exact ⟨fun hc => funext hc, fun hc => congrFun hc⟩

theorem IsPeriod.zero {A : Type*} (c : Configuration A) : IsPeriod c 0 := by
  intro z
  simp

theorem IsPeriod.add {A : Type*} {c : Configuration A} {h t : Lattice}
    (hh : IsPeriod c h) (ht : IsPeriod c t) : IsPeriod c (h + t) := by
  intro z
  rw [← add_assoc, ht, hh]

theorem IsPeriod.neg {A : Type*} {c : Configuration A} {h : Lattice}
    (hh : IsPeriod c h) : IsPeriod c (-h) := by
  intro z
  simpa using (hh (z + -h)).symm

theorem IsPeriod.nsmul {A : Type*} {c : Configuration A} {h : Lattice}
    (hh : IsPeriod c h) (n : ℕ) : IsPeriod c (n • h) := by
  induction n with
  | zero => simpa using IsPeriod.zero c
  | succ n ih =>
    rw [add_nsmul, one_nsmul]
    exact ih.add hh

theorem IsPeriod.zsmul {A : Type*} {c : Configuration A} {h : Lattice}
    (hh : IsPeriod c h) (n : ℤ) : IsPeriod c (n • h) := by
  cases n with
  | ofNat n =>
    change IsPeriod c ((n : ℤ) • h)
    rw [natCast_zsmul]
    exact hh.nsmul n
  | negSucc n =>
    change IsPeriod c (-((n + 1 : ℕ) : ℤ) • h)
    rw [neg_zsmul, natCast_zsmul]
    exact (hh.nsmul (n + 1)).neg

theorem isPeriod_shift_iff {A : Type*} (c : Configuration A) (h t : Lattice) :
    IsPeriod (shift t c) h ↔ IsPeriod c h := by
  constructor
  · intro hp z
    simpa [shift, add_assoc, add_left_comm, add_comm] using hp (z - t)
  · intro hp z
    simpa [shift, add_assoc, add_left_comm, add_comm] using hp (z + t)

theorem periodic_shift_iff {A : Type*} (c : Configuration A) (t : Lattice) :
    Periodic (shift t c) ↔ Periodic c := by
  simp only [Periodic, isPeriod_shift_iff]

theorem FiniteRange.map {A B : Type*} {c : Configuration A}
    (hc : FiniteRange c) (f : A → B) : FiniteRange (f ∘ c) := by
  simpa only [FiniteRange, Set.range_comp] using hc.image f

theorem FiniteRange.shift {A : Type*} {c : Configuration A}
    (hc : FiniteRange c) (h : Lattice) : FiniteRange (shift h c) := by
  apply hc.subset
  rintro _ ⟨z, rfl⟩
  exact ⟨z + h, rfl⟩

theorem finiteRange_of_finite {A : Type*} [Finite A] (c : Configuration A) :
    FiniteRange c := Set.toFinite _

theorem isPeriod_map_iff {A B : Type*} (c : Configuration A) {f : A → B}
    (hf : Function.Injective f) (h : Lattice) :
    IsPeriod (f ∘ c) h ↔ IsPeriod c h := by
  simp only [IsPeriod, Function.comp_apply, hf.eq_iff]

theorem periodic_map_iff {A B : Type*} (c : Configuration A) {f : A → B}
    (hf : Function.Injective f) : Periodic (f ∘ c) ↔ Periodic c := by
  simp only [Periodic, isPeriod_map_iff c hf]

@[simp] theorem difference_apply {A : Type*} [AddCommGroup A]
    (h : Lattice) (c : Configuration A) (z) :
    difference h c z = c (z + h) - c z := rfl

theorem difference_eq_zero_iff {A : Type*} [AddCommGroup A]
    (h : Lattice) (c : Configuration A) : difference h c = 0 ↔ IsPeriod c h := by
  simp only [funext_iff, difference_apply, Pi.zero_apply, sub_eq_zero, IsPeriod]

theorem difference_comm {A : Type*} [AddCommGroup A]
    (h t : Lattice) (c : Configuration A) :
    difference h (difference t c) = difference t (difference h c) := by
  funext z
  simp only [difference_apply]
  rw [show z + h + t = z + t + h by abel]
  abel

end Nivat

end

section

namespace Nivat

noncomputable def rectangle (m n : ℕ) : Finset Lattice :=
  (Finset.Ico (0 : ℤ) (m : ℤ)).product (Finset.Ico (0 : ℤ) (n : ℤ))

@[simp] theorem mem_rectangle (z : Lattice) (m n : ℕ) :
    z ∈ rectangle m n ↔ 0 ≤ z.1 ∧ z.1 < m ∧ 0 ≤ z.2 ∧ z.2 < n := by
  simp [rectangle, and_assoc]

@[simp] theorem card_rectangle (m n : ℕ) : (rectangle m n).card = m * n := by
  simp [rectangle, Int.card_Ico]

def patternAt {A : Type*} (c : Configuration A) (D : Finset Lattice) (u : Lattice) :
    D → A := fun z => c (z.1 + u)

def patterns {A : Type*} (c : Configuration A) (D : Finset Lattice) : Set (D → A) :=
  Set.range (patternAt c D)

noncomputable def complexity {A : Type*} (c : Configuration A) (D : Finset Lattice) : ℕ :=
  (patterns c D).ncard

noncomputable def discrepancy {A : Type*} (c : Configuration A) (D : Finset Lattice) : ℤ :=
  (complexity c D : ℤ) - (D.card : ℤ)

theorem patterns_nonempty {A : Type*} (c : Configuration A) (D : Finset Lattice) :
    (patterns c D).Nonempty := ⟨patternAt c D 0, 0, rfl⟩

theorem patterns_finite {A : Type*} {c : Configuration A} (hc : FiniteRange c)
    (D : Finset Lattice) : (patterns c D).Finite := by
  apply (Set.Finite.pi' (fun _ : D => hc)).subset
  rintro _ ⟨u, rfl⟩ z
  exact ⟨z.1 + u, rfl⟩

theorem complexity_pos {A : Type*} {c : Configuration A} (hc : FiniteRange c)
    (D : Finset Lattice) : 0 < complexity c D :=
  (Set.ncard_pos (patterns_finite hc D)).2 (patterns_nonempty c D)

@[simp] theorem complexity_empty {A : Type*} (c : Configuration A) :
    complexity c ∅ = 1 := by
  apply Set.ncard_eq_one.mpr
  refine ⟨patternAt c ∅ 0, ?_⟩
  ext p
  constructor
  · intro _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  · rintro rfl
    exact ⟨0, rfl⟩

theorem patterns_shift {A : Type*} (c : Configuration A) (D : Finset Lattice)
    (h : Lattice) : patterns (shift h c) D = patterns c D := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u + h, by ext z; simp [patternAt, shift, add_assoc]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u - h, by ext z; simp [patternAt, shift, sub_eq_add_neg, add_assoc]⟩

@[simp] theorem complexity_shift {A : Type*} (c : Configuration A) (D : Finset Lattice)
    (h : Lattice) : complexity (shift h c) D = complexity c D := by
  simp only [complexity, patterns_shift]

def restrictPattern {A : Type*} {C D : Finset Lattice} (hCD : C ⊆ D)
    (p : D → A) : C → A := fun z => p ⟨z.1, hCD z.2⟩

theorem restrict_patterns {A : Type*} (c : Configuration A) {C D : Finset Lattice}
    (hCD : C ⊆ D) : restrictPattern hCD '' patterns c D = patterns c C := by
  ext p
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨patternAt c D u, ⟨u, rfl⟩, rfl⟩

theorem complexity_mono {A : Type*} {c : Configuration A} (hc : FiniteRange c)
    {C D : Finset Lattice} (hCD : C ⊆ D) : complexity c C ≤ complexity c D := by
  unfold complexity
  rw [← restrict_patterns c hCD]
  exact Set.ncard_image_le (patterns_finite hc D)

theorem patterns_map {A B : Type*} (c : Configuration A) (f : A → B)
    (D : Finset Lattice) : patterns (f ∘ c) D = (fun p => f ∘ p) '' patterns c D := by
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨patternAt c D u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩

theorem complexity_map {A B : Type*} (c : Configuration A) {f : A → B}
    (hf : Function.Injective f) (D : Finset Lattice) :
    complexity (f ∘ c) D = complexity c D := by
  unfold complexity
  rw [patterns_map]
  apply Set.ncard_image_of_injective
  intro p q hpq
  funext z
  exact hf (congrFun hpq z)

theorem equal_complexity_unique_extension {A : Type*} {c : Configuration A}
    (hc : FiniteRange c) {C D : Finset Lattice} (hCD : C ⊆ D)
    (hcard : complexity c C = complexity c D) {u v : Lattice}
    (huv : patternAt c C u = patternAt c C v) : patternAt c D u = patternAt c D v := by
  have hi : Set.InjOn (restrictPattern hCD) (patterns c D) := by
    apply Set.injOn_of_ncard_image_eq _ (patterns_finite hc D)
    rw [restrict_patterns]
    exact hcard
  exact hi ⟨u, rfl⟩ ⟨v, rfl⟩ huv

theorem patternAt_mem_of_language {A : Type*} {x c : Configuration A}
    (hx : ∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D)
    (D : Finset Lattice) (u : Lattice) : patternAt x D u ∈ patterns c D := by
  classical
  let E := D.image (fun z => z + u)
  obtain ⟨v, hv⟩ := hx E
  refine ⟨u + v, ?_⟩
  funext z
  have hz : z.1 + u ∈ E := Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩
  have h := congrFun hv ⟨z.1 + u, hz⟩
  simpa only [patternAt, add_zero, add_assoc] using h

theorem complexity_translate_window {A : Type*} (c : Configuration A)
    (D : Finset Lattice) (u : Lattice) :
    complexity c (D.image (fun z => z + u)) = complexity c D := by
  classical
  apply Set.ncard_congr
    (fun p _ => fun z : D => p ⟨z.1 + u, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩)
  · rintro p ⟨v, rfl⟩
    exact ⟨u + v, by funext z; simp only [patternAt, add_assoc]⟩
  · intro p q _ _ hpq
    funext z
    obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp z.2
    have h := congrFun hpq ⟨w, hw⟩
    convert h using 1 <;> congr 1 <;> exact Subtype.ext heq.symm
  · rintro p ⟨v, rfl⟩
    refine ⟨patternAt c (D.image (fun z => z + u)) (v - u), ⟨v - u, rfl⟩, ?_⟩
    funext z
    simp [patternAt, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

end Nivat

end

section

namespace Nivat

noncomputable def rationalLabel (A : Type*) [Finite A] : A ↪ ℚ := by
  letI := Fintype.ofFinite A
  exact
    { toFun := fun a => ((Fintype.equivFin A a).val : ℚ)
      inj' := fun a b h => (Fintype.equivFin A).injective
        (Fin.ext (Nat.cast_injective h)) }

theorem exists_rational_model {A : Type*} [Finite A] (c : Configuration A) :
    ∃ d : Configuration ℚ, FiniteRange d ∧
      (∀ D : Finset Lattice, complexity d D = complexity c D) ∧
      (∀ h : Lattice, IsPeriod d h ↔ IsPeriod c h) := by
  refine ⟨rationalLabel A ∘ c, (finiteRange_of_finite c).map _, ?_, ?_⟩
  · intro D
    exact complexity_map c (rationalLabel A).injective D
  · intro h
    exact isPeriod_map_iff c (rationalLabel A).injective h

end Nivat

end

section

namespace Nivat

abbrev Laurent := AddMonoidAlgebra ℚ Lattice

namespace Algebra

def shiftLinear (h : Lattice) : Module.End ℚ (Configuration ℚ) where
  toFun := shift h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shiftLinear_apply (h : Lattice) (c : Configuration ℚ) :
    shiftLinear h c = shift h c := rfl

def shiftRepresentation : Multiplicative Lattice →* Module.End ℚ (Configuration ℚ) where
  toFun h := shiftLinear h.toAdd
  map_one' := by ext c z; simp [shiftLinear, shift]
  map_mul' h t := by
    ext c z
    change c (z + (h.toAdd + t.toAdd)) = c ((z + h.toAdd) + t.toAdd)
    rw [add_assoc]

noncomputable def actionHom : Laurent →ₐ[ℚ] Module.End ℚ (Configuration ℚ) :=
  AddMonoidAlgebra.lift ℚ (Module.End ℚ (Configuration ℚ)) Lattice shiftRepresentation

noncomputable def act (f : Laurent) (c : Configuration ℚ) : Configuration ℚ :=
  actionHom f c

theorem act_apply (f : Laurent) (c : Configuration ℚ) (z : Lattice) :
    act f c z = f.coeff.sum (fun h a => a * c (z + h)) := by
  classical
  simp [act, actionHom, AddMonoidAlgebra.lift_apply, Finsupp.sum,
    shiftRepresentation, shiftLinear, shift, Finset.sum_apply]

@[simp] theorem act_zero (c : Configuration ℚ) : act 0 c = 0 := by
  simp [act]

@[simp] theorem act_one (c : Configuration ℚ) : act 1 c = c := by
  simp [act]

theorem act_add (f g : Laurent) (c : Configuration ℚ) :
    act (f + g) c = act f c + act g c := by
  simp [act]

theorem act_mul (f g : Laurent) (c : Configuration ℚ) :
    act (f * g) c = act f (act g c) := by
  simp [act, Module.End.mul_apply]

theorem act_sub (f g : Laurent) (c : Configuration ℚ) :
    act (f - g) c = act f c - act g c := by
  simp [act]

theorem act_neg (f : Laurent) (c : Configuration ℚ) : act (-f) c = -act f c := by
  simp [act]

@[simp] theorem act_config_zero (f : Laurent) : act f 0 = 0 := by
  exact map_zero (actionHom f)

theorem act_config_add (f : Laurent) (c d : Configuration ℚ) :
    act f (c + d) = act f c + act f d := by
  exact map_add (actionHom f) c d

theorem act_config_sub (f : Laurent) (c d : Configuration ℚ) :
    act f (c - d) = act f c - act f d := by
  exact map_sub (actionHom f) c d

theorem act_config_smul (f : Laurent) (a : ℚ) (c : Configuration ℚ) :
    act f (a • c) = a • act f c := by
  exact map_smul (actionHom f) a c

theorem act_smul (a : ℚ) (f : Laurent) (c : Configuration ℚ) :
    act (a • f) c = a • act f c := by
  simp [act]

@[simp] theorem act_single (h : Lattice) (a : ℚ) (c : Configuration ℚ) :
    act (AddMonoidAlgebra.single h a) c = a • shift h c := by
  simp [act, actionHom, shiftRepresentation, shiftLinear]

noncomputable def monomial (h : Lattice) : Laurent := AddMonoidAlgebra.single h 1

@[simp] theorem monomial_zero : monomial 0 = 1 := rfl

@[simp] theorem monomial_mul (h t : Lattice) :
    monomial h * monomial t = monomial (h + t) := by
  simp [monomial]

@[simp] theorem monomial_pow (h : Lattice) (q : ℕ) :
    monomial h ^ q = monomial (q • h) := by
  simp [monomial, AddMonoidAlgebra.single_pow]

theorem monomial_isUnit (h : Lattice) : IsUnit (monomial h) := by
  exact ⟨⟨monomial h, monomial (-h), by simp, by simp⟩, rfl⟩

theorem monomial_ne_zero (h : Lattice) : monomial h ≠ 0 :=
  (monomial_isUnit h).ne_zero

theorem monomial_injective : Function.Injective monomial :=
  AddMonoidAlgebra.single_left_injective one_ne_zero

theorem monomial_sub_one_ne_zero {h : Lattice} (hh : h ≠ 0) :
    monomial h - 1 ≠ 0 := by
  intro heq
  have h : monomial h = monomial 0 := by simpa using sub_eq_zero.mp heq
  exact hh (monomial_injective h)

@[simp] theorem act_monomial (h : Lattice) (c : Configuration ℚ) :
    act (monomial h) c = shift h c := by simp [monomial]

theorem act_difference (h : Lattice) (c : Configuration ℚ) :
    act (monomial h - 1) c = difference h c := by
  simp [act_sub, difference]

theorem act_shift (f : Laurent) (h : Lattice) (c : Configuration ℚ) :
    act f (shift h c) = shift h (act f c) := by
  rw [← act_monomial, ← act_mul, mul_comm, act_mul, act_monomial]

theorem act_difference_comm (f : Laurent) (h : Lattice) (c : Configuration ℚ) :
    act f (difference h c) = difference h (act f c) := by
  simp [difference, act_config_sub, act_shift]

theorem finiteRange_const (a : ℚ) : FiniteRange (fun _ : Lattice => a) := by
  simp [FiniteRange]

theorem finiteRange_add {c d : Configuration ℚ} (hc : FiniteRange c)
    (hd : FiniteRange d) : FiniteRange (c + d) := by
  apply ((hc.prod hd).image (fun p : ℚ × ℚ => p.1 + p.2)).subset
  rintro _ ⟨z, rfl⟩
  exact ⟨(c z, d z), ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩, rfl⟩

theorem finiteRange_smul {c : Configuration ℚ} (hc : FiniteRange c) (a : ℚ) :
    FiniteRange (a • c) := by
  exact hc.map (fun x => a * x)

theorem finiteRange_act (f : Laurent) {c : Configuration ℚ} (hc : FiniteRange c) :
    FiniteRange (act f c) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [act_zero]
    change FiniteRange (fun _ : Lattice => (0 : ℚ))
    exact finiteRange_const 0
  | add f g hf hg => rw [act_add]; exact finiteRange_add hf hg
  | single h a => rw [act_single]; exact finiteRange_smul (hc.shift h) a

noncomputable def lineEval (v : Lattice) : Polynomial ℚ →+* Laurent :=
  Polynomial.eval₂RingHom (algebraMap ℚ Laurent) (monomial v)

@[simp] theorem lineEval_X (v : Lattice) : lineEval v Polynomial.X = monomial v := by
  simp [lineEval]

@[simp] theorem lineEval_C (v : Lattice) (a : ℚ) :
    lineEval v (Polynomial.C a) = AddMonoidAlgebra.single 0 a := by
  simp [lineEval]

theorem lineEval_dvd (v : Lattice) {f g : Polynomial ℚ} (h : f ∣ g) :
    lineEval v f ∣ lineEval v g := map_dvd (lineEval v) h

@[simp] theorem lineEval_X_pow (v : Lattice) (q : ℕ) :
    lineEval v (Polynomial.X ^ q) = monomial (q • v) := by simp

theorem lineEval_X_pow_sub_one (v : Lattice) (q : ℕ) :
    lineEval v (Polynomial.X ^ q - 1) = monomial (q • v) - 1 := by simp

theorem act_lineEval_X_pow_sub_one (v : Lattice) (q : ℕ) (c : Configuration ℚ) :
    act (lineEval v (Polynomial.X ^ q - 1)) c = difference (q • v) c := by
  rw [lineEval_X_pow_sub_one, act_difference]

end Algebra
end Nivat

end

section

namespace Nivat.Algebra

def horizontal : Lattice := (1, 0)

def RowZero (d : Configuration ℚ) (b : ℤ) : Prop := ∀ a : ℤ, d (a, b) = 0

private noncomputable def horizontalAnnihilator (d : Configuration ℚ) : Ideal (Polynomial ℚ) where
  carrier := {p | act (lineEval horizontal p) d = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq
    change act (lineEval horizontal (p + q)) d = 0
    rw [map_add, act_add, hp, hq, add_zero]
  smul_mem' := by
    intro a p hp
    change act (lineEval horizontal (a * p)) d = 0
    rw [map_mul, act_mul, hp, act_config_zero]

theorem exists_monic_horizontal_generator {d : Configuration ℚ}
    (hex : ∃ p : Polynomial ℚ, p ≠ 0 ∧ act (lineEval horizontal p) d = 0) :
    ∃ φ : Polynomial ℚ, φ.Monic ∧
      ∀ p : Polynomial ℚ, act (lineEval horizontal p) d = 0 ↔ φ ∣ p := by
  classical
  let I := horizontalAnnihilator d
  let g := Submodule.IsPrincipal.generator I
  have hgexact (p : Polynomial ℚ) : act (lineEval horizontal p) d = 0 ↔ g ∣ p :=
    Submodule.IsPrincipal.mem_iff_generator_dvd I
  have hg : g ≠ 0 := by
    obtain ⟨p, hp, hann⟩ := hex
    intro hz
    have hdiv := (hgexact p).mp hann
    rw [hz, zero_dvd_iff] at hdiv
    exact hp hdiv
  refine ⟨normalize g, Polynomial.monic_normalize hg, fun p => ?_⟩
  rw [normalize_dvd_iff]
  exact hgexact p

theorem exists_horizontal_period_generator {d : Configuration ℚ} (hd : d ≠ 0)
    {q : ℕ} (hq : 0 < q) (hperiod : IsPeriod d ((q : ℤ), 0)) :
    ∃ φ : Polynomial ℚ, φ.Monic ∧ 0 < φ.natDegree ∧
      φ ∣ Polynomial.X ^ q - 1 ∧
      ∀ p : Polynomial ℚ, act (lineEval horizontal p) d = 0 ↔ φ ∣ p := by
  have hpow : act (lineEval horizontal (Polynomial.X ^ q - 1)) d = 0 := by
    rw [act_lineEval_X_pow_sub_one, difference_eq_zero_iff]
    simpa [horizontal] using hperiod
  have hpne : (Polynomial.X : Polynomial ℚ) ^ q - 1 ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero hq (1 : ℚ)
  obtain ⟨φ, hmonic, hexact⟩ := exists_monic_horizontal_generator ⟨_, hpne, hpow⟩
  refine ⟨φ, hmonic, ?_, (hexact _).mp hpow, hexact⟩
  apply Nat.pos_of_ne_zero
  intro hdeg
  have hone := Polynomial.eq_one_of_monic_natDegree_zero hmonic hdeg
  have hz := (hexact 1).mpr (by rw [hone])
  simp only [map_one, act_one] at hz
  exact hd hz

theorem lineEval_monomial (v : Lattice) (n : ℕ) (a : ℚ) :
    lineEval v (Polynomial.monomial n a) = AddMonoidAlgebra.single (n • v) a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, lineEval_C, lineEval_X_pow]
  simp [monomial]

theorem rowZero_horizontal_act (p : Polynomial ℚ) {d : Configuration ℚ} {b : ℤ}
    (hd : RowZero d b) : RowZero (act (lineEval horizontal p) d) b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a
    simp only [map_add, act_add, Pi.add_apply]
    rw [hp a, hq a, zero_add]
  | monomial n r =>
    intro a
    rw [lineEval_monomial, act_single]
    change r * d ((a, b) + n • horizontal) = 0
    simpa [horizontal] using
      (show r * d (a + (n : ℤ), b) = 0 by rw [hd, mul_zero])

private theorem rowZero_of_isCoprime {p q : Polynomial ℚ} (hpq : IsCoprime p q)
    {d : Configuration ℚ} {b : ℤ}
    (hp : RowZero (act (lineEval horizontal p) d) b)
    (hq : RowZero (act (lineEval horizontal q) d) b) : RowZero d b := by
  obtain ⟨a, c, hac⟩ := hpq
  have hsum := congrArg (fun f : Polynomial ℚ => act (lineEval horizontal f) d) hac
  simp only [map_add, map_mul, act_add, act_mul, map_one, act_one] at hsum
  have ha := rowZero_horizontal_act a hp
  have hc := rowZero_horizontal_act c hq
  intro i
  have hi := congrFun hsum (i, b)
  change act (lineEval horizontal a) (act (lineEval horizontal p) d) (i, b) +
    act (lineEval horizontal c) (act (lineEval horizontal q) d) (i, b) = d (i, b) at hi
  rw [ha i, hc i, zero_add] at hi
  exact hi.symm

private theorem rowZero_of_irreducible {π p : Polynomial ℚ} (hπ : Irreducible π)
    (hdiv : ¬π ∣ p) {d : Configuration ℚ} {b : ℤ}
    (hker : act (lineEval horizontal π) d = 0)
    (hp : RowZero (act (lineEval horizontal p) d) b) : RowZero d b := by
  apply rowZero_of_isCoprime (hπ.coprime_iff_not_dvd.mpr hdiv) ?_ hp
  intro a
  rw [hker]
  rfl

private theorem exists_first_nonzero_row {d : Configuration ℚ} (hd : d ≠ 0)
    (hbelow : ∃ B : ℤ, ∀ b < B, RowZero d b) :
    ∃ b : ℤ, ¬RowZero d b ∧ ∀ j < b, RowZero d j := by
  classical
  obtain ⟨B, hB⟩ := hbelow
  have hex : ∃ b : ℤ, ¬RowZero d b := by
    by_contra h
    apply hd
    funext z
    have hall : ∀ b : ℤ, RowZero d b := by simpa using h
    exact hall z.2 z.1
  obtain ⟨b, hb, hleast⟩ := Int.exists_least_of_bdd
    (P := fun b => ¬RowZero d b) ⟨B, fun j hj => by
      by_contra hlt
      exact hj (hB j (lt_of_not_ge hlt))⟩ hex
  refine ⟨b, hb, fun j hj => ?_⟩
  by_contra hz
  exact (not_le_of_gt hj) (hleast j hz)

private theorem act_lineEval_eq_zero_of_dvd {π p : Polynomial ℚ} (hdiv : π ∣ p)
    {d : Configuration ℚ} (hker : act (lineEval horizontal π) d = 0) :
    act (lineEval horizontal p) d = 0 := by
  obtain ⟨r, rfl⟩ := hdiv
  rw [mul_comm π r, map_mul, act_mul, hker, act_config_zero]

theorem act_comm (f g : Laurent) (d : Configuration ℚ) :
    act f (act g d) = act g (act f d) := by
  rw [← act_mul, mul_comm, act_mul]

theorem act_config_finset_sum {ι : Type*} (f : Laurent) (S : Finset ι)
    (d : ι → Configuration ℚ) : act f (∑ j ∈ S, d j) = ∑ j ∈ S, act f (d j) :=
  map_sum (actionHom f) d S

private theorem act_transverse_sum (a : Laurent) (S : Finset ℤ) (p : ℤ → Polynomial ℚ)
    (d : Configuration ℚ) :
    act a (∑ j ∈ S, act (lineEval horizontal (p j)) (shift (0, j) d)) =
      ∑ j ∈ S, act (lineEval horizontal (p j)) (shift (0, j) (act a d)) := by
  rw [act_config_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [act_comm, act_shift]

theorem irreducible_dvd_coefficients_of_sum_eq_zero
    {π : Polynomial ℚ} (hπ : Irreducible π)
    {d : Configuration ℚ} (hd : d ≠ 0)
    (hbelow : ∃ B : ℤ, ∀ b < B, RowZero d b)
    (hker : act (lineEval horizontal π) d = 0)
    (S : Finset ℤ) (p : ℤ → Polynomial ℚ)
    (hsum : (∑ j ∈ S, act (lineEval horizontal (p j)) (shift (0, j) d)) = 0) :
    ∀ j ∈ S, π ∣ p j := by
  classical
  intro j hj
  by_contra hbad
  let bad := S.filter (fun l => ¬π ∣ p l)
  have hne : bad.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hbad⟩⟩
  let k := bad.max' hne
  have hkbad : k ∈ bad := Finset.max'_mem bad hne
  have hkS : k ∈ S := (Finset.mem_filter.mp hkbad).1
  have hkn : ¬π ∣ p k := (Finset.mem_filter.mp hkbad).2
  have hhigh : ∀ l ∈ S, k < l → π ∣ p l := by
    intro l hl hkl
    by_contra hn
    have hle : l ≤ k := Finset.le_max' bad l (Finset.mem_filter.mpr ⟨hl, hn⟩)
    exact (not_le_of_gt hkl) hle
  obtain ⟨b, hb, hfirst⟩ := exists_first_nonzero_row hd hbelow
  apply hb
  apply rowZero_of_irreducible hπ hkn hker
  intro i
  have hterm : ∀ l ∈ S, l ≠ k →
      act (lineEval horizontal (p l)) (shift (0, l) d) (i, b - k) = 0 := by
    intro l hl hlk
    rcases lt_or_gt_of_ne hlk with hlk | hkl
    · have hz := rowZero_horizontal_act (p l) (hfirst (b - k + l) (by omega)) i
      simpa only [act_shift, shift_apply, Prod.mk_add_mk, add_zero] using hz
    · have hz := act_lineEval_eq_zero_of_dvd (hhigh l hl hkl) hker
      rw [act_shift, hz]
      rfl
  have hi := congrFun hsum (i, b - k)
  simp only [Finset.sum_apply, Pi.zero_apply] at hi
  rw [Finset.sum_eq_single k hterm (fun hk => (hk hkS).elim)] at hi
  simpa only [act_shift, shift_apply, Prod.mk_add_mk, add_zero, sub_add_cancel] using hi

theorem horizontal_generator_dvd_coefficients
    (φ : Polynomial ℚ) (hφ : φ ≠ 0) (d : Configuration ℚ)
    (hexact : ∀ p : Polynomial ℚ, act (lineEval horizontal p) d = 0 ↔ φ ∣ p)
    (hbelow : ∃ B : ℤ, ∀ b < B, RowZero d b)
    (S : Finset ℤ) (p : ℤ → Polynomial ℚ)
    (hsum : (∑ j ∈ S, act (lineEval horizontal (p j)) (shift (0, j) d)) = 0) :
    ∀ j ∈ S, φ ∣ p j := by
  classical
  by_cases hunit : IsUnit φ
  · exact fun _ _ => hunit.dvd
  obtain ⟨π, hπ, ψ, hφeq⟩ := WfDvdMonoid.exists_irreducible_factor hunit hφ
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hφ
    rw [hφeq, hz, mul_zero]
  have hdeg : ψ.natDegree < φ.natDegree := by
    have hm := Polynomial.natDegree_mul hπ.ne_zero hψ
    have hp := hπ.natDegree_pos
    rw [← hφeq] at hm
    omega
  let e := act (lineEval horizontal ψ) d
  have he : e ≠ 0 := by
    intro hz
    have hdiv := (hexact ψ).mp hz
    have hle := Polynomial.natDegree_le_of_dvd hdiv hψ
    omega
  have heker : act (lineEval horizontal π) e = 0 := by
    change act (lineEval horizontal π) (act (lineEval horizontal ψ) d) = 0
    rw [← act_mul, ← map_mul, ← hφeq]
    exact (hexact φ).mpr dvd_rfl
  have hebelow : ∃ B : ℤ, ∀ b < B, RowZero e b := by
    obtain ⟨B, hB⟩ := hbelow
    exact ⟨B, fun b hb => rowZero_horizontal_act ψ (hB b hb)⟩
  have hesum : (∑ j ∈ S, act (lineEval horizontal (p j)) (shift (0, j) e)) = 0 := by
    rw [← act_transverse_sum, hsum, act_config_zero]
  have hdiv := irreducible_dvd_coefficients_of_sum_eq_zero hπ he hebelow heker S p hesum
  let d₁ := act (lineEval horizontal π) d
  have h₁exact : ∀ r : Polynomial ℚ,
      act (lineEval horizontal r) d₁ = 0 ↔ ψ ∣ r := by
    intro r
    change act (lineEval horizontal r) (act (lineEval horizontal π) d) = 0 ↔ ψ ∣ r
    rw [← act_mul, ← map_mul, hexact, hφeq, mul_comm r π,
      mul_dvd_mul_iff_left hπ.ne_zero]
  have h₁below : ∃ B : ℤ, ∀ b < B, RowZero d₁ b := by
    obtain ⟨B, hB⟩ := hbelow
    exact ⟨B, fun b hb => rowZero_horizontal_act π (hB b hb)⟩
  have h₁sum : (∑ j ∈ S, act (lineEval horizontal (p j / π)) (shift (0, j) d₁)) = 0 := by
    calc
      _ = ∑ j ∈ S, act (lineEval horizontal (p j)) (shift (0, j) d) := by
        apply Finset.sum_congr rfl
        intro j hj
        change act (lineEval horizontal (p j / π))
          (shift (0, j) (act (lineEval horizontal π) d)) = _
        rw [← act_shift, ← act_mul, ← map_mul, mul_comm (p j / π) π,
          EuclideanDomain.mul_div_cancel' hπ.ne_zero (hdiv j hj)]
      _ = 0 := hsum
  have ih := horizontal_generator_dvd_coefficients ψ hψ d₁ h₁exact h₁below S
    (fun j => p j / π) h₁sum
  intro j hj
  have h := mul_dvd_mul_left π (ih j hj)
  simpa only [← hφeq, EuclideanDomain.mul_div_cancel' hπ.ne_zero (hdiv j hj)] using h
termination_by φ.natDegree
decreasing_by exact hdeg

private abbrev TransversePolynomial := AddMonoidAlgebra (Polynomial ℚ) ℤ

private noncomputable def verticalRepresentation : Multiplicative ℤ →* Laurent where
  toFun j := monomial (0, j.toAdd)
  map_one' := monomial_zero
  map_mul' i j := by rw [monomial_mul]; rfl

private noncomputable def transverseEval : TransversePolynomial →+* Laurent :=
  AddMonoidAlgebra.liftNCRingHom (lineEval horizontal) verticalRepresentation
    (fun _ _ => Commute.all _ _)

@[simp] private theorem transverseEval_single (j : ℤ) (p : Polynomial ℚ) :
    transverseEval (AddMonoidAlgebra.single j p) =
      lineEval horizontal p * monomial (0, j) := by
  simp [transverseEval, verticalRepresentation, -LaurentPolynomial.single_eq_C_mul_T,
    AddMonoidAlgebra.liftNCRingHom_single]

private theorem transverseEval_eq_sum (F : TransversePolynomial) :
    transverseEval F = ∑ j ∈ F.coeff.support,
      lineEval horizontal (F.coeff j) * monomial (0, j) := by
  conv_lhs => rw [← F.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, transverseEval_single]

theorem act_filter_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Laurent)
    (d : Configuration ℚ) : act (∑ j ∈ S, f j) d = ∑ j ∈ S, act (f j) d := by
  change actionHom (∑ j ∈ S, f j) d = _
  rw [map_sum]
  exact LinearMap.sum_apply _ _ _

private theorem act_transverseEval (F : TransversePolynomial) (d : Configuration ℚ) :
    act (transverseEval F) d = ∑ j ∈ F.coeff.support,
      act (lineEval horizontal (F.coeff j)) (shift (0, j) d) := by
  rw [transverseEval_eq_sum, act_filter_finset_sum]
  simp only [act_mul, act_monomial]

private theorem lineEval_dvd_transverseEval (φ : Polynomial ℚ) (hφ : φ ≠ 0)
    (F : TransversePolynomial) (hdiv : ∀ j ∈ F.coeff.support, φ ∣ F.coeff j) :
    lineEval horizontal φ ∣ transverseEval F := by
  classical
  let G : TransversePolynomial := AddMonoidAlgebra.ofCoeff
    (F.coeff.mapRange (fun p => p / φ) (by simp))
  have hall (j : ℤ) : φ ∣ F.coeff j := by
    by_cases hj : j ∈ F.coeff.support
    · exact hdiv j hj
    · rw [Finsupp.notMem_support_iff.mp hj]
      exact dvd_zero φ
  have heq : F = AddMonoidAlgebra.single 0 φ * G := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    simp only [AddMonoidAlgebra.coeff_single_zero_mul]
    change F.coeff j = φ * (F.coeff j / φ)
    exact (EuclideanDomain.mul_div_cancel' hφ (hall j)).symm
  refine ⟨transverseEval G, ?_⟩
  rw [heq, map_mul, transverseEval_single]
  change (lineEval horizontal φ * monomial (0 : Lattice)) * transverseEval G = _
  rw [monomial_zero, mul_one]

private theorem transverseEval_annihilates_iff (φ : Polynomial ℚ) (hφ : φ ≠ 0)
    (d : Configuration ℚ)
    (hexact : ∀ p : Polynomial ℚ, act (lineEval horizontal p) d = 0 ↔ φ ∣ p)
    (hbelow : ∃ B : ℤ, ∀ b < B, RowZero d b) (F : TransversePolynomial) :
    act (transverseEval F) d = 0 ↔ lineEval horizontal φ ∣ transverseEval F := by
  constructor
  · intro hF
    apply lineEval_dvd_transverseEval φ hφ F
    apply horizontal_generator_dvd_coefficients φ hφ d hexact hbelow
    rwa [← act_transverseEval]
  · rintro ⟨g, hg⟩
    rw [hg, mul_comm, act_mul, (hexact φ).mpr dvd_rfl, act_config_zero]

@[simp] private theorem transverseEval_horizontal (n : ℕ) :
    transverseEval (AddMonoidAlgebra.single 0 ((Polynomial.X : Polynomial ℚ) ^ n)) =
      monomial ((n : ℤ), 0) := by
  rw [transverseEval_single, lineEval_X_pow]
  change monomial (n • horizontal) * monomial (0 : Lattice) = _
  simp [horizontal]

private theorem exists_horizontal_clear (f : Laurent) :
    ∃ n : ℕ, ∃ F : TransversePolynomial,
      monomial ((n : ℤ), 0) * f = transverseEval F := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add f g hf hg =>
    obtain ⟨a, F, hF⟩ := hf
    obtain ⟨b, G, hG⟩ := hg
    refine ⟨a + b, AddMonoidAlgebra.single 0 (Polynomial.X ^ b) * F +
      AddMonoidAlgebra.single 0 (Polynomial.X ^ a) * G, ?_⟩
    rw [map_add, map_mul, map_mul, transverseEval_horizontal, transverseEval_horizontal,
      ← hF, ← hG, mul_add]
    simp only [← mul_assoc, monomial_mul, Prod.mk_add_mk, add_zero, Nat.cast_add, add_comm]
  | single h r =>
    obtain ⟨x, y⟩ := h
    let n := (-x).toNat
    have hx : 0 ≤ x + (n : ℤ) := by dsimp [n]; omega
    refine ⟨n, AddMonoidAlgebra.single y (Polynomial.monomial (x + n).toNat r), ?_⟩
    rw [transverseEval_single, lineEval_monomial]
    simp [monomial, horizontal, Int.toNat_of_nonneg hx, add_comm]

theorem horizontal_annihilates_iff (φ : Polynomial ℚ) (hφ : φ ≠ 0)
    (d : Configuration ℚ)
    (hexact : ∀ p : Polynomial ℚ, act (lineEval horizontal p) d = 0 ↔ φ ∣ p)
    (hbelow : ∃ B : ℤ, ∀ b < B, RowZero d b) (f : Laurent) :
    act f d = 0 ↔ lineEval horizontal φ ∣ f := by
  constructor
  · intro hf
    obtain ⟨n, F, hF⟩ := exists_horizontal_clear f
    have hann : act (transverseEval F) d = 0 := by
      rw [← hF, act_mul, hf, act_config_zero]
    obtain ⟨g, hg⟩ := (transverseEval_annihilates_iff φ hφ d hexact hbelow F).mp hann
    let u := monomial ((n : ℤ), 0)
    let u' := monomial (-((n : ℤ), 0))
    have hinv : u' * u = 1 := by
      dsimp only [u', u]
      rw [monomial_mul, neg_add_cancel, monomial_zero]
    refine ⟨u' * g, ?_⟩
    calc
      f = u' * (u * f) := by rw [← mul_assoc, hinv, one_mul]
      _ = u' * (lineEval horizontal φ * g) := by rw [hF, hg]
      _ = lineEval horizontal φ * (u' * g) := by ac_rfl
  · rintro ⟨g, hg⟩
    rw [hg, mul_comm, act_mul, (hexact φ).mpr dvd_rfl, act_config_zero]

theorem exact_horizontal_line {d : Configuration ℚ} (hd : d ≠ 0)
    {q : ℕ} (hq : 0 < q) (hperiod : IsPeriod d ((q : ℤ), 0))
    (hbelow : ∀ b < 0, RowZero d b) :
    ∃ φ : Polynomial ℚ, φ.Monic ∧ 0 < φ.natDegree ∧
      φ ∣ Polynomial.X ^ q - 1 ∧
      ∀ f : Laurent, act f d = 0 ↔ lineEval (1, 0) φ ∣ f := by
  obtain ⟨φ, hmonic, hdeg, hdiv, hexact⟩ := exists_horizontal_period_generator hd hq hperiod
  exact ⟨φ, hmonic, hdeg, hdiv,
    horizontal_annihilates_iff φ hmonic.ne_zero d hexact ⟨0, hbelow⟩⟩

noncomputable def laurentReindex (e : Lattice ≃+ Lattice) : Laurent ≃ₐ[ℚ] Laurent :=
  AddMonoidAlgebra.domCongr ℚ ℚ e

theorem act_reindex_apply (e : Lattice ≃+ Lattice) (f : Laurent)
    (d : Configuration ℚ) (z : Lattice) :
    act (laurentReindex e f) d (e z) = act f (d ∘ e) z := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, act_add, Pi.add_apply, hf, hg]
  | single h r =>
    simp [laurentReindex, AddMonoidAlgebra.domCongr_single, act_single,
      shift, Function.comp_apply, map_add]

theorem act_reindex_eq_zero_iff (e : Lattice ≃+ Lattice) (f : Laurent)
    (d : Configuration ℚ) :
    act (laurentReindex e f) d = 0 ↔ act f (d ∘ e) = 0 := by
  constructor
  · intro h
    funext z
    rw [← act_reindex_apply, h]
    rfl
  · intro h
    funext z
    obtain ⟨w, rfl⟩ := e.surjective z
    rw [act_reindex_apply, h]
    rfl

theorem laurentReindex_lineEval (e : Lattice ≃+ Lattice) (v : Lattice)
    (p : Polynomial ℚ) :
    laurentReindex e (lineEval v p) = lineEval (e v) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n r =>
    rw [lineEval_monomial, lineEval_monomial]
    change AddMonoidAlgebra.domCongr ℚ ℚ e (AddMonoidAlgebra.single (n • v) r) = _
    rw [AddMonoidAlgebra.domCongr_single, map_nsmul]

theorem exact_line_in_basis (e : Lattice ≃+ Lattice) {d : Configuration ℚ}
    (hd : d ≠ 0) {q : ℕ} (hq : 0 < q)
    (hperiod : IsPeriod d (e ((q : ℤ), 0)))
    (hbelow : ∀ b < 0, ∀ a : ℤ, d (e (a, b)) = 0) :
    ∃ φ : Polynomial ℚ, φ.Monic ∧ 0 < φ.natDegree ∧
      φ ∣ Polynomial.X ^ q - 1 ∧
      ∀ f : Laurent, act f d = 0 ↔ lineEval (e (1, 0)) φ ∣ f := by
  have hd' : (d ∘ e) ≠ 0 := by
    intro hz
    apply hd
    funext z
    obtain ⟨w, rfl⟩ := e.surjective z
    exact congrFun hz w
  have hp' : IsPeriod (d ∘ e) ((q : ℤ), 0) := by
    intro z
    change d (e (z + ((q : ℤ), 0))) = d (e z)
    rw [map_add, hperiod]
  obtain ⟨φ, hm, hdeg, hdiv, hexact⟩ := exact_horizontal_line hd' hq hp' hbelow
  refine ⟨φ, hm, hdeg, hdiv, fun f => ?_⟩
  let g := (laurentReindex e).symm f
  calc
    act f d = 0 ↔ act g (d ∘ e) = 0 := by
      simpa only [g, AlgEquiv.apply_symm_apply] using act_reindex_eq_zero_iff e g d
    _ ↔ lineEval (1, 0) φ ∣ g := hexact g
    _ ↔ lineEval (e (1, 0)) φ ∣ f := by
      rw [← map_dvd_iff (laurentReindex e), laurentReindex_lineEval]
      simp only [g, AlgEquiv.apply_symm_apply]

end Nivat.Algebra

end

section

namespace Nivat.Algebra

noncomputable def windowPolynomial (D : Finset Lattice) (a : D → ℚ) : Laurent :=
  ∑ z : D, AddMonoidAlgebra.single z.1 (a z)

theorem windowPolynomial_coeff (D : Finset Lattice) (a : D → ℚ) (z : D) :
    (windowPolynomial D a).coeff z.1 = a z := by
  classical
  simp [windowPolynomial, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply]

theorem windowPolynomial_injective (D : Finset Lattice) :
    Function.Injective (windowPolynomial D) := by
  intro a b hab
  funext z
  simpa only [windowPolynomial_coeff] using congrArg (fun f : Laurent => f.coeff z.1) hab

theorem windowPolynomial_support (D : Finset Lattice) (a : D → ℚ) :
    (windowPolynomial D a).coeff.support ⊆ D := by
  classical
  intro z hz
  by_contra hzD
  have hzero : (windowPolynomial D a).coeff z = 0 := by
    simp [windowPolynomial, AddMonoidAlgebra.coeff_sum,
      show ∀ w : D, w.1 ≠ z from fun w hw => hzD (hw ▸ w.2)]
  exact (Finsupp.mem_support_iff.mp hz) hzero

theorem act_windowPolynomial (D : Finset Lattice) (a : D → ℚ)
    (c : Configuration ℚ) (u : Lattice) :
    act (windowPolynomial D a) c u = ∑ z : D, a z * c (u + z.1) := by
  simp [windowPolynomial, act, map_sum, actionHom, AddMonoidAlgebra.lift_single,
    shiftRepresentation, shiftLinear, shift, Finset.sum_apply]

theorem windowPolynomial_reconstruct (D : Finset Lattice) (f : Laurent)
    (hf : f.coeff.support ⊆ D) : windowPolynomial D (fun z => f.coeff z.1) = f := by
  classical
  ext z
  by_cases hz : z ∈ D
  · exact windowPolynomial_coeff D _ ⟨z, hz⟩
  · rw [Finsupp.notMem_support_iff.mp (fun h => hz (windowPolynomial_support D _ h)),
      Finsupp.notMem_support_iff.mp (fun h => hz (hf h))]

noncomputable def windowPolynomialLinear (D : Finset Lattice) : (D → ℚ) →ₗ[ℚ] Laurent where
  toFun := windowPolynomial D
  map_add' a b := by
    classical
    simp [windowPolynomial, AddMonoidAlgebra.single_add, Finset.sum_add_distrib]
  map_smul' a b := by
    classical
    simp [windowPolynomial, Finset.smul_sum, AddMonoidAlgebra.smul_single]

theorem exists_affine_annihilator (c : Configuration ℚ) (hc : FiniteRange c)
    (D : Finset Lattice) (hlow : complexity c D ≤ D.card) :
    ∃ g : Laurent, g ≠ 0 ∧ g.coeff.support ⊆ D ∧
      ∃ κ : ℚ, act g c = fun _ => κ := by
  classical
  let : Fintype (patterns c D) := (patterns_finite hc D).fintype
  let F : (Option D → ℚ) →ₗ[ℚ] (patterns c D → ℚ) :=
    { toFun := fun a p => a none + ∑ z : D, a (some z) * p.1 z
      map_add' := by
        intro a b
        funext p
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro a b
        funext p
        simp [Finset.mul_sum, mul_add, mul_assoc] }
  have hdim : Module.finrank ℚ (patterns c D → ℚ) < Module.finrank ℚ (Option D → ℚ) := by
    have hcard : Fintype.card (patterns c D) = complexity c D := by
      simp only [complexity, Set.ncard_eq_toFinset_card', Set.toFinset_card]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_coe, hcard]
    omega
  have hker : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨a, ha, hane⟩ := (LinearMap.ker F).ne_bot_iff.mp hker
  have hrel (u : Lattice) : a none + ∑ z : D, a (some z) * c (z.1 + u) = 0 := by
    exact congrFun (LinearMap.mem_ker.mp ha) ⟨patternAt c D u, ⟨u, rfl⟩⟩
  let b : D → ℚ := fun z => a (some z)
  have hb : b ≠ 0 := by
    intro hz
    have hnone : a none = 0 := by
      have h := hrel 0
      have hz' : ∀ z : D, a (some z) = 0 := congrFun hz
      simpa only [hz', zero_mul, Finset.sum_const_zero, add_zero] using h
    apply hane
    funext z
    cases z with
    | none => exact hnone
    | some z => exact congrFun hz z
  refine ⟨windowPolynomial D b, ?_, windowPolynomial_support D b, -a none, ?_⟩
  · intro hg
    apply hb
    apply windowPolynomial_injective D
    simpa [windowPolynomial] using hg
  · funext u
    rw [act_windowPolynomial]
    have h := hrel u
    change (∑ z : D, a (some z) * c (u + z.1)) = -a none
    have hsum : (∑ z : D, a (some z) * c (u + z.1)) =
        ∑ z : D, a (some z) * c (z.1 + u) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [add_comm u z.1]
    rw [hsum]
    exact eq_neg_of_add_eq_zero_right h

theorem exists_nonzero_annihilator (c : Configuration ℚ) (hc : FiniteRange c)
    (D : Finset Lattice) (hlow : complexity c D ≤ D.card) :
    ∃ f : Laurent, f ≠ 0 ∧ act f c = 0 := by
  obtain ⟨g, hg, _, κ, hconst⟩ := exists_affine_annihilator c hc D hlow
  let h : Lattice := (1, 0)
  have hh : h ≠ 0 := by decide
  refine ⟨(monomial h - 1) * g, mul_ne_zero (monomial_sub_one_ne_zero hh) hg, ?_⟩
  rw [act_mul, hconst, act_difference]
  funext z
  simp [difference_apply]

end Nivat.Algebra

end

section

namespace Nivat.Algebra

open scoped Pointwise

private theorem exists_mul_support_extreme (f g : Laurent) (hf : f ≠ 0) (hg : g ≠ 0)
    (e : Lattice →+ Lattice) (he : Function.Injective e) :
    ∃ a ∈ f.coeff.support, ∃ b ∈ g.coeff.support,
      a + b ∈ (f * g).coeff.support ∧
        (∀ z ∈ f.coeff.support, (e z).1 ≤ (e a).1) ∧
        (∀ z ∈ g.coeff.support, (e z).1 ≤ (e b).1) := by
  classical
  have hfS : f.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hf
  have hgS : g.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hg
  obtain ⟨a, ha, hmaxa⟩ := f.coeff.support.exists_max_image (fun z => toLex (e z)) hfS
  obtain ⟨b, hb, hmaxb⟩ := g.coeff.support.exists_max_image (fun z => toLex (e z)) hgS
  have huniq : UniqueAdd f.coeff.support g.coeff.support a b := by
    intro x y hx hy hxy
    have hxle := Prod.Lex.toLex_le_toLex.mp (hmaxa x hx)
    have hyle := Prod.Lex.toLex_le_toLex.mp (hmaxb y hy)
    have hsum : e x + e y = e a + e b := by rw [← map_add, ← map_add, hxy]
    have hs1 := congrArg Prod.fst hsum
    have hs2 := congrArg Prod.snd hsum
    simp only [Prod.fst_add] at hs1
    simp only [Prod.snd_add] at hs2
    constructor
    · apply he
      apply Prod.ext <;> omega
    · apply he
      apply Prod.ext <;> omega
  have hab : a + b ∈ (f * g).coeff.support := by
    apply Finsupp.mem_support_iff.mpr
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd huniq]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
  refine ⟨a, ha, b, hb, hab, ?_, ?_⟩
  · intro z hz
    exact Prod.Lex.monotone_fst _ _ (hmaxa z hz)
  · intro z hz
    exact Prod.Lex.monotone_fst _ _ (hmaxb z hz)

private theorem support_sum_coord_le (f g : Laurent) (hf : f ≠ 0) (hg : g ≠ 0)
    (e : Lattice →+ Lattice) (he : Function.Injective e) (K : ℤ)
    (hbound : ∀ w ∈ (f * g).coeff.support, (e w).1 ≤ K)
    (u : Lattice) (hu : u ∈ f.coeff.support) (v : Lattice) (hv : v ∈ g.coeff.support) :
    (e (u + v)).1 ≤ K := by
  obtain ⟨a, ha, b, hb, hab, hmaxa, hmaxb⟩ := exists_mul_support_extreme f g hf hg e he
  have h1 := hmaxa u hu
  have h2 := hmaxb v hv
  have h3 := hbound (a + b) hab
  simp only [map_add, Prod.fst_add] at h3 ⊢
  omega

def erosion (Φ : Laurent) (R : Finset Lattice) : Set Lattice :=
  {z | ∀ a ∈ Φ.coeff.support, z + a ∈ R}

private theorem erosion_finite (Φ : Laurent) (hΦ : Φ ≠ 0) (R : Finset Lattice) :
    (erosion Φ R).Finite := by
  have hS : Φ.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hΦ
  obtain ⟨a, ha⟩ := hS
  apply (R.finite_toSet.image (fun r => r - a)).subset
  intro z hz
  exact ⟨z + a, hz a ha, by simp⟩

noncomputable def erodedWindow (Φ : Laurent) (hΦ : Φ ≠ 0) (R : Finset Lattice) :
    Finset Lattice := (erosion_finite Φ hΦ R).toFinset

@[simp] theorem mem_erodedWindow (Φ : Laurent) (hΦ : Φ ≠ 0) (R : Finset Lattice)
    (z : Lattice) : z ∈ erodedWindow Φ hΦ R ↔ ∀ a ∈ Φ.coeff.support, z + a ∈ R := by
  simp [erodedWindow, erosion]

theorem support_mul_subset_rectangle_iff (Φ : Laurent) (hΦ : Φ ≠ 0) (g : Laurent)
    (m n : ℕ) : (Φ * g).coeff.support ⊆ rectangle m n ↔
      g.coeff.support ⊆ erodedWindow Φ hΦ (rectangle m n) := by
  classical
  constructor
  · intro hfit z hz
    rw [mem_erodedWindow]
    intro u hu
    have hg : g ≠ 0 := by intro heq; simp [heq] at hz
    have hrect : ∀ w ∈ (Φ * g).coeff.support,
        0 ≤ w.1 ∧ w.1 < m ∧ 0 ≤ w.2 ∧ w.2 < n := by
      intro w hw
      exact (mem_rectangle w m n).mp (hfit hw)
    have hfstHi := support_sum_coord_le Φ g hΦ hg (AddMonoidHom.id Lattice)
      Function.injective_id ((m : ℤ) - 1) (by
        intro w hw
        change w.1 ≤ (m : ℤ) - 1
        have := hrect w hw
        omega) u hu z hz
    have hfstLo := support_sum_coord_le Φ g hΦ hg
      (AddEquiv.neg Lattice).toAddMonoidHom (AddEquiv.neg Lattice).injective 0 (by
        intro w hw
        change -w.1 ≤ 0
        have := hrect w hw
        omega) u hu z hz
    have hsndHi := support_sum_coord_le Φ g hΦ hg
      (AddEquiv.prodComm : Lattice ≃+ Lattice).toAddMonoidHom AddEquiv.prodComm.injective
      ((n : ℤ) - 1) (by
        intro w hw
        change w.2 ≤ (n : ℤ) - 1
        have := hrect w hw
        omega) u hu z hz
    let revSwap : Lattice ≃+ Lattice := AddEquiv.prodComm.trans (AddEquiv.neg Lattice)
    have hsndLo := support_sum_coord_le Φ g hΦ hg
      revSwap.toAddMonoidHom revSwap.injective 0 (by
        intro w hw
        change -w.2 ≤ 0
        have := hrect w hw
        omega) u hu z hz
    change u.1 + z.1 ≤ (m : ℤ) - 1 at hfstHi
    change -(u.1 + z.1) ≤ 0 at hfstLo
    change u.2 + z.2 ≤ (n : ℤ) - 1 at hsndHi
    change -(u.2 + z.2) ≤ 0 at hsndLo
    rw [mem_rectangle]
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  · intro hfit w hw
    obtain ⟨u, hu, z, hz, rfl⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_coeff_mul_subset Φ g hw)
    have hzfit := (mem_erodedWindow Φ hΦ (rectangle m n) z).mp (hfit hz)
    simpa [add_comm] using hzfit u hu

end Nivat.Algebra

end

section

namespace Nivat.Algebra

private theorem mem_erodedWindow_iff_bounds (Φ : Laurent) (hΦ : Φ ≠ 0) (m n : ℕ)
    (loX hiX loY hiY : Lattice)
    (hloX : loX ∈ Φ.coeff.support) (hhiX : hiX ∈ Φ.coeff.support)
    (hloY : loY ∈ Φ.coeff.support) (hhiY : hiY ∈ Φ.coeff.support)
    (hminX : ∀ a ∈ Φ.coeff.support, loX.1 ≤ a.1)
    (hmaxX : ∀ a ∈ Φ.coeff.support, a.1 ≤ hiX.1)
    (hminY : ∀ a ∈ Φ.coeff.support, loY.2 ≤ a.2)
    (hmaxY : ∀ a ∈ Φ.coeff.support, a.2 ≤ hiY.2) (z : Lattice) :
    z ∈ erodedWindow Φ hΦ (rectangle m n) ↔
      -loX.1 ≤ z.1 ∧ z.1 < (m : ℤ) - hiX.1 ∧
        -loY.2 ≤ z.2 ∧ z.2 < (n : ℤ) - hiY.2 := by
  rw [mem_erodedWindow]
  constructor
  · intro hz
    have hloXBounds := (mem_rectangle _ m n).mp (hz loX hloX)
    have hhiXBounds := (mem_rectangle _ m n).mp (hz hiX hhiX)
    have hloYBounds := (mem_rectangle _ m n).mp (hz loY hloY)
    have hhiYBounds := (mem_rectangle _ m n).mp (hz hiY hhiY)
    simp only [Prod.fst_add, Prod.snd_add] at hloXBounds hhiXBounds hloYBounds hhiYBounds
    omega
  · intro hz a ha
    have hminXa := hminX a ha
    have hmaxXa := hmaxX a ha
    have hminYa := hminY a ha
    have hmaxYa := hmaxY a ha
    rw [mem_rectangle]
    simp only [Prod.fst_add, Prod.snd_add]
    omega

theorem exists_smaller_rectangle_of_erodedWindow_nonempty (Φ : Laurent) (hΦ : Φ ≠ 0)
    (m n : ℕ) (hS : (erodedWindow Φ hΦ (rectangle m n)).Nonempty)
    (htwo : ∃ u ∈ Φ.coeff.support, ∃ v ∈ Φ.coeff.support, u ≠ v) :
    ∃ m' n' : ℕ, ∃ o : Lattice, 0 < m' ∧ 0 < n' ∧ m' * n' < m * n ∧
      erodedWindow Φ hΦ (rectangle m n) = (rectangle m' n').image (fun z => z + o) := by
  classical
  have hne : Φ.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hΦ
  obtain ⟨loX, hloX, hminX⟩ := Φ.coeff.support.exists_min_image Prod.fst hne
  obtain ⟨hiX, hhiX, hmaxX⟩ := Φ.coeff.support.exists_max_image Prod.fst hne
  obtain ⟨loY, hloY, hminY⟩ := Φ.coeff.support.exists_min_image Prod.snd hne
  obtain ⟨hiY, hhiY, hmaxY⟩ := Φ.coeff.support.exists_max_image Prod.snd hne
  have hbounds := mem_erodedWindow_iff_bounds Φ hΦ m n loX hiX loY hiY
    hloX hhiX hloY hhiY hminX hmaxX hminY hmaxY
  let m' : ℕ := ((m : ℤ) - hiX.1 + loX.1).toNat
  let n' : ℕ := ((n : ℤ) - hiY.2 + loY.2).toNat
  let o : Lattice := (-loX.1, -loY.2)
  have hshape : erodedWindow Φ hΦ (rectangle m n) =
      (rectangle m' n').image (fun z => z + o) := by
    ext z
    rw [hbounds, Finset.mem_image]
    constructor
    · intro hz
      refine ⟨z - o, ?_, by simp⟩
      rw [mem_rectangle]
      dsimp [m', n', o]
      omega
    · rintro ⟨w, hw, rfl⟩
      rw [mem_rectangle] at hw
      dsimp [m', n', o] at *
      omega
  obtain ⟨z, hz⟩ := hS
  have hzbound := (hbounds z).mp hz
  have hmpos : 0 < m' := by dsimp [m']; omega
  have hnpos : 0 < n' := by dsimp [n']; omega
  have hmle : m' ≤ m := by
    have := hminX hiX hhiX
    dsimp [m']
    omega
  have hnle : n' ≤ n := by
    have := hminY hiY hhiY
    dsimp [n']
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := htwo
  have hspan : loX.1 < hiX.1 ∨ loY.2 < hiY.2 := by
    by_contra! h
    have hminXu := hminX u hu
    have hmaxXu := hmaxX u hu
    have hminXv := hminX v hv
    have hmaxXv := hmaxX v hv
    have hminYu := hminY u hu
    have hmaxYu := hmaxY u hu
    have hminYv := hminY v hv
    have hmaxYv := hmaxY v hv
    apply huv
    apply Prod.ext <;> omega
  have hsmall : m' < m ∨ n' < n := by
    dsimp [m', n']
    omega
  refine ⟨m', n', o, hmpos, hnpos, ?_, hshape⟩
  rcases hsmall with hm | hn
  · exact (Nat.mul_lt_mul_of_pos_right hm hnpos).trans_le (Nat.mul_le_mul_left m hnle)
  · exact (Nat.mul_lt_mul_of_pos_left hn hmpos).trans_le (Nat.mul_le_mul_right n hmle)

private theorem one_lt_support_card_of_annihilates (Φ : Laurent) (hΦ : Φ ≠ 0)
    (d : Configuration ℚ) (hd : d ≠ 0) (hann : act Φ d = 0) :
    1 < Φ.coeff.support.card := by
  classical
  by_contra hcard
  have hcard' : Φ.coeff.support.card ≤ 1 := by omega
  have hne : Φ.coeff.support.Nonempty := by simpa [Finsupp.support_nonempty_iff] using hΦ
  obtain ⟨a, ha⟩ := hne
  have hsingle : Φ = AddMonoidAlgebra.single a (Φ.coeff a) := by
    apply AddMonoidAlgebra.coeff_injective
    apply Finsupp.support_subset_singleton.mp
    intro z hz
    exact Finset.mem_singleton.mpr ((Finset.card_le_one.mp hcard') z hz a ha)
  have hk : Φ.coeff a ≠ 0 := Finsupp.mem_support_iff.mp ha
  rw [hsingle, act_single] at hann
  apply hd
  funext z
  have hv := congrFun hann (z - a)
  change Φ.coeff a * d ((z - a) + a) = 0 at hv
  rw [sub_add_cancel] at hv
  exact (mul_eq_zero.mp hv).resolve_left hk

theorem exists_smaller_rectangle_of_annihilator (Φ : Laurent) (hΦ : Φ ≠ 0)
    (d : Configuration ℚ) (hd : d ≠ 0) (hann : act Φ d = 0)
    (m n : ℕ) (hS : (erodedWindow Φ hΦ (rectangle m n)).Nonempty) :
    ∃ m' n' : ℕ, ∃ o : Lattice, 0 < m' ∧ 0 < n' ∧ m' * n' < m * n ∧
      erodedWindow Φ hΦ (rectangle m n) = (rectangle m' n').image (fun z => z + o) :=
  exists_smaller_rectangle_of_erodedWindow_nonempty Φ hΦ m n hS
    (Finset.one_lt_card.mp (one_lt_support_card_of_annihilates Φ hΦ d hd hann))

end Nivat.Algebra

end

section

namespace Nivat.Descent

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]

def fiberDifferences (F : V → W) (P : Set V) : Set V :=
  {d | ∃ x ∈ P, ∃ y ∈ P, F x = F y ∧ d = x - y}

private noncomputable def fiberRepresentatives (F : V → W) (P : Set V) : Set V :=
  Function.invFunOn F P '' (F '' P)

private noncomputable def representativeDifferences (F : V → W) (P : Set V) : Set V :=
  (fun x => x - Function.invFunOn F P (F x)) '' (P \ fiberRepresentatives F P)

private theorem fiberRepresentatives_subset (F : V → W) (P : Set V) :
    fiberRepresentatives F P ⊆ P :=
  Function.invFunOn_image_image_subset F P

private theorem fiberRepresentatives_ncard (F : V → W) (P : Set V) :
    (fiberRepresentatives F P).ncard = (F '' P).ncard :=
  (Function.invFunOn_injOn_image F P).ncard_image

private theorem representativeDifferences_subset (F : V → W) (P : Set V) :
    representativeDifferences F P ⊆ fiberDifferences F P := by
  rintro d ⟨x, hx, rfl⟩
  exact ⟨x, hx.1, Function.invFunOn F P (F x),
    Function.invFunOn_apply_mem hx.1,
    (Function.invFunOn_apply_eq hx.1).symm, rfl⟩

private theorem representativeDifference_mem_span (F : V → W) (P : Set V)
    {x : V} (hx : x ∈ P) :
    x - Function.invFunOn F P (F x) ∈
      Submodule.span K (representativeDifferences F P) := by
  by_cases hr : x ∈ fiberRepresentatives F P
  · obtain ⟨y, hy, hxy⟩ := hr
    have hFy : F (Function.invFunOn F P y) = y := Function.invFunOn_eq hy
    have hxrep : x = Function.invFunOn F P (F x) := by
      rw [← hxy, hFy]
    rw [← hxrep, sub_self]
    exact Submodule.zero_mem _
  · exact Submodule.subset_span ⟨x, ⟨hx, hr⟩, rfl⟩

private theorem span_fiberDifferences_eq (F : V → W) (P : Set V) :
    Submodule.span K (fiberDifferences F P) =
      Submodule.span K (representativeDifferences F P) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro d ⟨x, hx, y, hy, hF, rfl⟩
    have h := Submodule.sub_mem (Submodule.span K (representativeDifferences F P))
      (representativeDifference_mem_span F P hx)
      (representativeDifference_mem_span F P hy)
    rw [hF] at h
    change x - y ∈ Submodule.span K (representativeDifferences F P)
    simpa only [sub_sub_sub_cancel_right] using h
  · exact Submodule.span_mono (representativeDifferences_subset F P)

private theorem representative_index_budget (F : V → W) {P : Set V} (hP : P.Finite) :
    (P \ fiberRepresentatives F P).ncard + (F '' P).ncard = P.ncard := by
  rw [← fiberRepresentatives_ncard F P]
  exact Set.ncard_sdiff_add_ncard_of_subset (fiberRepresentatives_subset F P) hP

theorem finiteDimensional_fiberDifferences (F : V → W) {P : Set V} (hP : P.Finite) :
    FiniteDimensional K (Submodule.span K (fiberDifferences F P)) := by
  rw [span_fiberDifferences_eq]
  exact FiniteDimensional.span_of_finite K (hP.sdiff.image _)

theorem finite_fiber_budget (F : V → W) {P : Set V} (hP : P.Finite) :
    Module.finrank K (Submodule.span K (fiberDifferences F P)) +
      (F '' P).ncard ≤ P.ncard := by
  classical
  have hD : (representativeDifferences F P).Finite := hP.sdiff.image _
  let : Fintype (representativeDifferences F P) := hD.fintype
  have hdim : Module.finrank K (Submodule.span K (representativeDifferences F P)) ≤
      (representativeDifferences F P).ncard := by
    simpa only [Set.ncard_eq_toFinset_card'] using
      (finrank_span_le_card (R := K) (representativeDifferences F P))
  have hcard : (representativeDifferences F P).ncard ≤
      (P \ fiberRepresentatives F P).ncard := Set.ncard_image_le hP.sdiff
  rw [span_fiberDifferences_eq]
  exact (Nat.add_le_add_right (hdim.trans hcard) _).trans_eq
    (representative_index_budget F hP)

end Nivat.Descent

end

section

namespace Nivat.Descent

open Nivat.Algebra

noncomputable def translatedSpan (d : Configuration ℚ) (R : Finset Lattice) :
    Submodule ℚ (R → ℚ) := Submodule.span ℚ (patterns d R)

private theorem dotProduct_patternAt (R : Finset Lattice) (b : R → ℚ)
    (c : Configuration ℚ) (u : Lattice) :
    dotProductEquiv ℚ R b (patternAt c R u) = act (windowPolynomial R b) c u := by
  classical
  rw [act_windowPolynomial]
  change (∑ z : R, b z * c (z.1 + u)) = ∑ z : R, b z * c (u + z.1)
  simp only [add_comm u]

theorem dotProduct_mem_dualAnnihilator_iff (d : Configuration ℚ) (R : Finset Lattice)
    (b : R → ℚ) :
    dotProductEquiv ℚ R b ∈ (translatedSpan d R).dualAnnihilator ↔
      act (windowPolynomial R b) d = 0 := by
  classical
  constructor
  · intro hb
    funext u
    have h := (Submodule.mem_dualAnnihilator _).mp hb (patternAt d R u)
      (Submodule.subset_span ⟨u, rfl⟩)
    rw [act_windowPolynomial]
    change (∑ z : R, b z * d (u + z.1)) = 0
    change (∑ z : R, b z * d (z.1 + u)) = 0 at h
    simpa only [add_comm u] using h
  · intro hann
    apply (Submodule.mem_dualAnnihilator _).mpr
    have hle : translatedSpan d R ≤ LinearMap.ker (dotProductEquiv ℚ R b) := by
      apply Submodule.span_le.mpr
      rintro p ⟨u, rfl⟩
      have h := congrFun hann u
      rw [act_windowPolynomial] at h
      change (∑ z : R, b z * d (z.1 + u)) = 0
      simpa only [add_comm u, Pi.zero_apply] using h
    intro p hp
    exact hle hp

private def coefficientRestriction (R : Finset Lattice) : Laurent →ₗ[ℚ] (R → ℚ) where
  toFun f z := f.coeff z.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def multiplierMap (Φ : Laurent) (R S : Finset Lattice) :
    (S → ℚ) →ₗ[ℚ] (R → ℚ) :=
  (coefficientRestriction R).comp ((LinearMap.mulLeft ℚ Φ).comp (windowPolynomialLinear S))

theorem multiplierMap_apply (Φ : Laurent) (R S : Finset Lattice) (b : S → ℚ) (z : R) :
    multiplierMap Φ R S b z = (Φ * windowPolynomial S b).coeff z.1 := rfl

private theorem multiplierMap_reconstruct (Φ : Laurent) (R S : Finset Lattice)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S)
    (b : S → ℚ) : windowPolynomial R (multiplierMap Φ R S b) = Φ * windowPolynomial S b :=
  windowPolynomial_reconstruct R _ ((hfit _).mpr (windowPolynomial_support S b))

theorem multiplierMap_injective (Φ : Laurent) (hΦ : Φ ≠ 0) (R S : Finset Lattice)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S) :
    Function.Injective (multiplierMap Φ R S) := by
  intro a b hab
  apply windowPolynomial_injective S
  apply mul_left_cancel₀ hΦ
  simpa only [multiplierMap_reconstruct Φ R S hfit] using
    congrArg (windowPolynomial R) hab

theorem dualAnnihilator_eq_multiplier_range (d : Configuration ℚ) (Φ : Laurent)
    (R S : Finset Lattice)
    (hexact : ∀ f : Laurent, act f d = 0 ↔ Φ ∣ f)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S) :
    (translatedSpan d R).dualAnnihilator =
      LinearMap.range ((dotProductEquiv ℚ R).toLinearMap.comp (multiplierMap Φ R S)) := by
  classical
  ext ℓ
  constructor
  · intro hℓ
    let b := (dotProductEquiv ℚ R).symm ℓ
    have hb : dotProductEquiv ℚ R b = ℓ := (dotProductEquiv ℚ R).apply_symm_apply ℓ
    have hann : act (windowPolynomial R b) d = 0 :=
      (dotProduct_mem_dualAnnihilator_iff d R b).mp (hb.symm ▸ hℓ)
    obtain ⟨g, hg⟩ := (hexact _).mp hann
    have hgs : g.coeff.support ⊆ S := (hfit g).mp (by
      rw [← hg]
      exact windowPolynomial_support R b)
    refine ⟨fun z : S => g.coeff z.1, ?_⟩
    change dotProductEquiv ℚ R (multiplierMap Φ R S (fun z => g.coeff z.1)) = ℓ
    rw [← hb]
    congr 1
    apply windowPolynomial_injective R
    rw [multiplierMap_reconstruct Φ R S hfit, windowPolynomial_reconstruct S g hgs, ← hg]
  · rintro ⟨b, rfl⟩
    apply (dotProduct_mem_dualAnnihilator_iff d R _).mpr
    rw [multiplierMap_reconstruct Φ R S hfit]
    exact (hexact _).mpr ⟨windowPolynomial S b, rfl⟩

theorem translatedSpan_finrank_add (d : Configuration ℚ) (Φ : Laurent) (hΦ : Φ ≠ 0)
    (R S : Finset Lattice)
    (hexact : ∀ f : Laurent, act f d = 0 ↔ Φ ∣ f)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S) :
    Module.finrank ℚ (translatedSpan d R) + S.card = R.card := by
  classical
  have hinj : Function.Injective
      ((dotProductEquiv ℚ R).toLinearMap.comp (multiplierMap Φ R S)) := by
    intro a b hab
    apply multiplierMap_injective Φ hΦ R S hfit
    exact (dotProductEquiv ℚ R).injective hab
  have hrank : Module.finrank ℚ (translatedSpan d R).dualAnnihilator = S.card := by
    rw [dualAnnihilator_eq_multiplier_range d Φ R S hexact hfit,
      LinearMap.finrank_range_of_inj hinj]
    simp
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq (translatedSpan d R)
  simpa only [hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using hsum

noncomputable def localFilter (Φ : Laurent) (R S : Finset Lattice)
    (hS : ∀ z ∈ S, ∀ a ∈ Φ.coeff.support, z + a ∈ R) : (R → ℚ) →ₗ[ℚ] (S → ℚ) where
  toFun p z := ∑ a : Φ.coeff.support, Φ.coeff a * p ⟨z.1 + a.1, hS z.1 z.2 a.1 a.2⟩
  map_add' p q := by
    classical
    funext z
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a p := by
    classical
    funext z
    simp [Finset.mul_sum, mul_assoc, mul_comm]

theorem localFilter_patternAt (Φ : Laurent) (R S : Finset Lattice)
    (hS : ∀ z ∈ S, ∀ a ∈ Φ.coeff.support, z + a ∈ R)
    (c : Configuration ℚ) (u : Lattice) :
    localFilter Φ R S hS (patternAt c R u) = patternAt (act Φ c) S u := by
  classical
  funext z
  simp only [localFilter, LinearMap.coe_mk, AddHom.coe_mk, patternAt, act_apply, Finsupp.sum]
  rw [← Finset.sum_attach Φ.coeff.support (fun a => Φ.coeff a * c (z.1 + u + a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [show z.1 + a.1 + u = z.1 + u + a.1 by abel]

theorem localFilter_patterns_image (Φ : Laurent) (R S : Finset Lattice)
    (hS : ∀ z ∈ S, ∀ a ∈ Φ.coeff.support, z + a ∈ R) (c : Configuration ℚ) :
    localFilter Φ R S hS '' patterns c R = patterns (act Φ c) S := by
  ext p
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, (localFilter_patternAt Φ R S hS c u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨patternAt c R u, ⟨u, rfl⟩, localFilter_patternAt Φ R S hS c u⟩

theorem localFilter_transpose (Φ : Laurent) (R S : Finset Lattice)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S)
    (hS : ∀ z ∈ S, ∀ a ∈ Φ.coeff.support, z + a ∈ R) :
    (localFilter Φ R S hS).dualMap.comp (dotProductEquiv ℚ S).toLinearMap =
      (dotProductEquiv ℚ R).toLinearMap.comp (multiplierMap Φ R S) := by
  classical
  apply LinearMap.ext
  intro b
  apply LinearMap.ext
  intro p
  let c : Configuration ℚ := fun z => if hz : z ∈ R then p ⟨z, hz⟩ else 0
  have hp : patternAt c R 0 = p := by
    funext z
    simp [patternAt, c, z.2]
  change dotProductEquiv ℚ S b (localFilter Φ R S hS p) =
    dotProductEquiv ℚ R (multiplierMap Φ R S b) p
  rw [← hp, localFilter_patternAt, dotProduct_patternAt, dotProduct_patternAt,
    multiplierMap_reconstruct Φ R S hfit, mul_comm Φ, act_mul]

theorem translatedSpan_eq_ker (d : Configuration ℚ) (Φ : Laurent)
    (R S : Finset Lattice)
    (hexact : ∀ f : Laurent, act f d = 0 ↔ Φ ∣ f)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S)
    (hS : ∀ z ∈ S, ∀ a ∈ Φ.coeff.support, z + a ∈ R) :
    translatedSpan d R = LinearMap.ker (localFilter Φ R S hS) := by
  classical
  apply Subspace.dualAnnihilator_inj.mp
  rw [dualAnnihilator_eq_multiplier_range d Φ R S hexact hfit,
    ← localFilter_transpose Φ R S hfit hS,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]

private theorem complexity_descent_of_supported_multiples
    (c : Configuration ℚ) (hc : FiniteRange c) (x y : Configuration ℚ)
    (hx : ∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D)
    (hy : ∀ D : Finset Lattice, patternAt y D 0 ∈ patterns c D)
    (Φ : Laurent) (hΦ : Φ ≠ 0) (R S : Finset Lattice)
    (hexact : ∀ f : Laurent, act f (x - y) = 0 ↔ Φ ∣ f)
    (hfit : ∀ g : Laurent, (Φ * g).coeff.support ⊆ R ↔ g.coeff.support ⊆ S)
    (hS : ∀ z ∈ S, ∀ a ∈ Φ.coeff.support, z + a ∈ R) :
    complexity (act Φ c) S + R.card ≤ complexity c R + S.card := by
  let F := localFilter Φ R S hS
  have hd : act Φ (x - y) = 0 := (hexact Φ).mpr (dvd_refl Φ)
  have hle : translatedSpan (x - y) R ≤ Submodule.span ℚ (fiberDifferences F (patterns c R)) := by
    apply Submodule.span_le.mpr
    rintro p ⟨u, rfl⟩
    apply Submodule.subset_span
    refine ⟨patternAt x R u, patternAt_mem_of_language hx R u,
      patternAt y R u, patternAt_mem_of_language hy R u, ?_, rfl⟩
    have heq : act Φ x = act Φ y := sub_eq_zero.mp (by rwa [← act_config_sub])
    simp only [F, localFilter_patternAt, heq]
  have hkernel := translatedSpan_eq_ker (x - y) Φ R S hexact hfit hS
  rw [hkernel] at hle
  have hdim := Submodule.finrank_mono hle
  have hbudget := finite_fiber_budget (K := ℚ) F (patterns_finite hc R)
  have hrank := translatedSpan_finrank_add (x - y) Φ hΦ R S hexact hfit
  rw [hkernel] at hrank
  have himage : F '' patterns c R = patterns (act Φ c) S :=
    localFilter_patterns_image Φ R S hS c
  rw [himage] at hbudget
  change Module.finrank ℚ (Submodule.span ℚ (fiberDifferences F (patterns c R))) +
    complexity (act Φ c) S ≤ complexity c R at hbudget
  omega

theorem exact_complexity_descent
    (c : Configuration ℚ) (hc : FiniteRange c) (x y : Configuration ℚ)
    (hx : ∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D)
    (hy : ∀ D : Finset Lattice, patternAt y D 0 ∈ patterns c D)
    (Φ : Laurent) (hΦ : Φ ≠ 0)
    (hexact : ∀ f : Laurent, act f (x - y) = 0 ↔ Φ ∣ f) (m n : ℕ) :
    complexity (act Φ c) (erodedWindow Φ hΦ (rectangle m n)) + (rectangle m n).card ≤
      complexity c (rectangle m n) + (erodedWindow Φ hΦ (rectangle m n)).card := by
  exact complexity_descent_of_supported_multiples c hc x y hx hy Φ hΦ
    (rectangle m n) (erodedWindow Φ hΦ (rectangle m n)) hexact
    (fun g => support_mul_subset_rectangle_iff Φ hΦ g m n)
    (fun z hz => (mem_erodedWindow Φ hΦ (rectangle m n) z).mp hz)

theorem exists_smaller_low_complexity_rectangle
    (c : Configuration ℚ) (hc : FiniteRange c) (x y : Configuration ℚ)
    (hx : ∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D)
    (hy : ∀ D : Finset Lattice, patternAt y D 0 ∈ patterns c D)
    (hd : x - y ≠ 0) (Φ : Laurent) (hΦ : Φ ≠ 0)
    (hexact : ∀ f : Laurent, act f (x - y) = 0 ↔ Φ ∣ f)
    (m n : ℕ) (hlow : complexity c (rectangle m n) ≤ m * n) :
    ∃ m' n' : ℕ, 0 < m' ∧ 0 < n' ∧ m' * n' < m * n ∧
      complexity (act Φ c) (rectangle m' n') ≤ m' * n' := by
  classical
  let S := erodedWindow Φ hΦ (rectangle m n)
  have hdesc := exact_complexity_descent c hc x y hx hy Φ hΦ hexact m n
  have hfiltered : FiniteRange (act Φ c) := finiteRange_act Φ hc
  have hlowS : complexity (act Φ c) S ≤ S.card := by
    change complexity (act Φ c) S + (rectangle m n).card ≤
      complexity c (rectangle m n) + S.card at hdesc
    rw [card_rectangle] at hdesc
    omega
  have hSne : S.Nonempty :=
    Finset.card_pos.mp ((complexity_pos hfiltered S).trans_le hlowS)
  have hann : act Φ (x - y) = 0 := (hexact Φ).mpr dvd_rfl
  obtain ⟨m', n', o, hm', hn', hsmall, hshape⟩ :=
    exists_smaller_rectangle_of_annihilator Φ hΦ (x - y) hd hann m n hSne
  refine ⟨m', n', hm', hn', hsmall, ?_⟩
  change complexity (act Φ c) (erodedWindow Φ hΦ (rectangle m n)) ≤
    (erodedWindow Φ hΦ (rectangle m n)).card at hlowS
  rw [hshape, complexity_translate_window,
    Finset.card_image_of_injective _ (fun a b hab => add_right_cancel hab),
    card_rectangle] at hlowS
  exact hlowS

end Nivat.Descent

end

section

namespace Nivat.Dynamics

open Filter Set
open scoped Topology InnerProductSpace

abbrev RealPlane := EuclideanSpace ℝ (Fin 2)

def latticeReal (z : Lattice) : RealPlane := !₂[(z.1 : ℝ), (z.2 : ℝ)]

def latticeSqNorm (z : Lattice) : ℕ := (z.1 ^ 2 + z.2 ^ 2).toNat

@[simp] theorem latticeReal_add (z w : Lattice) :
    latticeReal (z + w) = latticeReal z + latticeReal w := by
  ext i
  fin_cases i <;> simp [latticeReal]

@[simp] theorem latticeReal_zero : latticeReal 0 = 0 := by
  ext i
  fin_cases i <;> simp [latticeReal]

@[simp] theorem latticeReal_norm_sq (z : Lattice) :
    ‖latticeReal z‖ ^ 2 = (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, latticeReal, Fin.sum_univ_two]

@[simp] theorem latticeSqNorm_cast (z : Lattice) :
    (latticeSqNorm z : ℝ) = ‖latticeReal z‖ ^ 2 := by
  rw [latticeReal_norm_sq]
  dsimp [latticeSqNorm]
  exact_mod_cast (Int.toNat_of_nonneg (add_nonneg (sq_nonneg z.1) (sq_nonneg z.2)))

theorem exists_ne_agree_on_finite {A : Type*} [Finite A]
    (X : Set (Configuration A)) (hX : X.Infinite) (D : Finset Lattice) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ ∀ z ∈ D, x z = y z := by
  classical
  let r : Configuration A → (D → A) := fun x z => x z.val
  obtain ⟨x, hx, y, hy, hxy, heq⟩ :=
    hX.exists_ne_map_eq_of_mapsTo (f := r) (t := Set.univ)
      (fun _ _ => Set.mem_univ _) (Set.toFinite _)
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  intro z hz
  exact congrFun heq ⟨z, hz⟩

theorem exists_nearest_disagreement {A : Type*} (x y : Configuration A) (hxy : x ≠ y) :
    ∃ p : Lattice, x p ≠ y p ∧
      ∀ z : Lattice, ‖latticeReal z‖ < ‖latticeReal p‖ → x z = y z := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, x p ≠ y p := by
    by_contra! heq
    exact hxy (funext heq)
  have hex : ∃ n : ℕ, ∃ p : Lattice, latticeSqNorm p = n ∧ x p ≠ y p :=
    ⟨latticeSqNorm p, p, rfl, hp⟩
  obtain ⟨p, hpn, hp⟩ := Nat.find_spec hex
  refine ⟨p, hp, ?_⟩
  intro z hz
  by_contra hdiff
  have hsq : ‖latticeReal z‖ ^ 2 < ‖latticeReal p‖ ^ 2 := by
    nlinarith [norm_nonneg (latticeReal z), norm_nonneg (latticeReal p)]
  rw [← latticeSqNorm_cast z, ← latticeSqNorm_cast p] at hsq
  have hn : latticeSqNorm z < latticeSqNorm p := by exact_mod_cast hsq
  rw [hpn] at hn
  exact Nat.find_min hex hn ⟨z, rfl, hdiff⟩

theorem exists_far_nearest_disagreement {A : Type*} [Finite A]
    (X : Set (Configuration A)) (hX : X.Infinite) (n : ℕ) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ p : Lattice,
      x p ≠ y p ∧ (n : ℝ) < ‖latticeReal p‖ ∧
        ∀ z : Lattice, ‖latticeReal z‖ < ‖latticeReal p‖ → x z = y z := by
  classical
  let D : Finset Lattice := (Finset.Icc (-(n : ℤ)) (n : ℤ)).product
    (Finset.Icc (-(n : ℤ)) (n : ℤ))
  obtain ⟨x, hx, y, hy, hxy, hagree⟩ := exists_ne_agree_on_finite X hX D
  obtain ⟨p, hp, hmin⟩ := exists_nearest_disagreement x y hxy
  refine ⟨x, hx, y, hy, p, hp, ?_, hmin⟩
  by_contra! hnorm
  have h0 := (PiLp.norm_apply_le (latticeReal p) (0 : Fin 2)).trans hnorm
  have h1 := (PiLp.norm_apply_le (latticeReal p) (1 : Fin 2)).trans hnorm
  have hp0 : -(n : ℤ) ≤ p.1 ∧ p.1 ≤ n := by
    have hr : -(n : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ n := by
      simpa [latticeReal, abs_le] using h0
    exact_mod_cast hr
  have hp1 : -(n : ℤ) ≤ p.2 ∧ p.2 ≤ n := by
    have hr : -(n : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ n := by
      simpa [latticeReal, abs_le] using h1
    exact_mod_cast hr
  apply hp
  apply hagree p
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hp0, Finset.mem_Icc.mpr hp1⟩

theorem eventually_norm_add_lt_of_normal_tendsto (p : ℕ → RealPlane) (ν z : RealPlane)
    (hp : ∀ n, p n ≠ 0) (hr : Tendsto (fun n => ‖p n‖) atTop atTop)
    (hν : Tendsto (fun n => ‖p n‖⁻¹ • p n) atTop (𝓝 ν))
    (hz : ⟪ν, z⟫_ℝ < 0) : ∀ᶠ n in atTop, ‖p n + z‖ < ‖p n‖ := by
  have hinv : Tendsto (fun n => ‖p n‖⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hr
  have hinner : Tendsto (fun n => ⟪‖p n‖⁻¹ • p n, z⟫_ℝ) atTop (𝓝 ⟪ν, z⟫_ℝ) :=
    hν.inner tendsto_const_nhds
  have hg : Tendsto
      (fun n => 2 * ⟪‖p n‖⁻¹ • p n, z⟫_ℝ + ‖z‖ ^ 2 * ‖p n‖⁻¹)
      atTop (𝓝 (2 * ⟪ν, z⟫_ℝ)) := by
    simpa using (tendsto_const_nhds.mul hinner).add (tendsto_const_nhds.mul hinv)
  have he := hg.eventually_lt_const (by linarith : 2 * ⟪ν, z⟫_ℝ < 0)
  filter_upwards [he] with n hn
  have hr0 : 0 < ‖p n‖ := norm_pos_iff.mpr (hp n)
  have hn' : (2 * ⟪p n, z⟫_ℝ + ‖z‖ ^ 2) / ‖p n‖ < 0 := by
    simpa [real_inner_smul_left, div_eq_mul_inv, add_mul, mul_assoc, mul_left_comm,
      mul_comm] using hn
  have hnum : 2 * ⟪p n, z⟫_ℝ + ‖z‖ ^ 2 < 0 := by simpa using (div_lt_iff₀ hr0).mp hn'
  have hs := norm_add_sq_real (p n) z
  nlinarith [norm_nonneg (p n + z), norm_nonneg (p n)]

theorem eventually_eq_at_of_tendsto {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {x : ℕ → Configuration A} {c : Configuration A}
    (h : Tendsto x atTop (𝓝 c)) (z : Lattice) : ∀ᶠ n in atTop, x n z = c z := by
  have hz := ((continuous_apply z).tendsto c).comp h
  simpa only [nhds_discrete, tendsto_pure, Function.comp_apply] using hz

theorem exists_halfPlane_pair {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] (X : Set (Configuration A)) (hX : X.Infinite) (hclosed : IsClosed X)
    (hshift : ∀ h : Lattice, ∀ c ∈ X, shift h c ∈ X) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ ν : RealPlane,
      ‖ν‖ = 1 ∧ x 0 ≠ y 0 ∧
        ∀ z : Lattice, ⟪ν, latticeReal z⟫_ℝ < 0 → x z = y z := by
  classical
  choose x hx y hy p hdis hfar hmin using
    (fun n : ℕ => exists_far_nearest_disagreement X hX n)
  have hp : ∀ n, latticeReal (p n) ≠ 0 := by
    intro n
    apply norm_pos_iff.mp
    exact lt_of_le_of_lt (Nat.cast_nonneg n) (hfar n)
  let normal : ℕ → RealPlane := fun n =>
    ‖latticeReal (p n)‖⁻¹ • latticeReal (p n)
  let state : ℕ → (Configuration A × Configuration A) × RealPlane := fun n =>
    ((shift (p n) (x n), shift (p n) (y n)), normal n)
  let K : Set ((Configuration A × Configuration A) × RealPlane) :=
    (X ×ˢ X) ×ˢ Metric.sphere 0 1
  have hcompact : IsCompact K :=
    (hclosed.isCompact.prod hclosed.isCompact).prod (isCompact_sphere 0 1)
  have hmem : ∀ n, state n ∈ K := by
    intro n
    refine ⟨⟨hshift (p n) (x n) (hx n), hshift (p n) (y n) (hy n)⟩, ?_⟩
    change normal n ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) (hp n)
  obtain ⟨s, hs, φ, hφ, hlim⟩ := hcompact.tendsto_subseq hmem
  obtain ⟨⟨x', y'⟩, ν⟩ := s
  have hxlim : Tendsto (fun n => shift (p (φ n)) (x (φ n))) atTop (𝓝 x') :=
    hlim.fst_nhds.fst_nhds
  have hylim : Tendsto (fun n => shift (p (φ n)) (y (φ n))) atTop (𝓝 y') :=
    hlim.fst_nhds.snd_nhds
  have hνlim : Tendsto (fun n => ‖latticeReal (p (φ n))‖⁻¹ • latticeReal (p (φ n)))
      atTop (𝓝 ν) := hlim.snd_nhds
  refine ⟨x', hs.1.1, y', hs.1.2, ν, mem_sphere_zero_iff_norm.mp hs.2, ?_, ?_⟩
  · intro heq
    obtain ⟨n, hxn, hyn⟩ :=
      ((eventually_eq_at_of_tendsto hxlim 0).and
        (eventually_eq_at_of_tendsto hylim 0)).exists
    apply hdis (φ n)
    simpa [shift] using hxn.trans (heq.trans hyn.symm)
  · intro z hz
    have hr : Tendsto (fun n => ‖latticeReal (p n)‖) atTop atTop :=
      tendsto_atTop_mono (fun n => le_of_lt (hfar n)) tendsto_natCast_atTop_atTop
    have hshort := eventually_norm_add_lt_of_normal_tendsto
      (fun n => latticeReal (p (φ n))) ν (latticeReal z) (fun n => hp (φ n))
      (hr.comp hφ.tendsto_atTop) hνlim hz
    obtain ⟨n, hn, hxn, hyn⟩ :=
      (hshort.and ((eventually_eq_at_of_tendsto hxlim z).and
        (eventually_eq_at_of_tendsto hylim z))).exists
    have heq := hmin (φ n) (z + p (φ n)) (by
      simpa [latticeReal_add, add_comm] using hn)
    exact hxn.symm.trans (heq.trans hyn)

@[simp] theorem inner_latticeReal (ν : RealPlane) (z : Lattice) :
    ⟪ν, latticeReal z⟫_ℝ = ν 0 * (z.1 : ℝ) + ν 1 * (z.2 : ℝ) := by
  simp [PiLp.inner_apply, latticeReal, Fin.sum_univ_two, mul_comm]

theorem exists_halfPlane_pair_coordinates {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] (X : Set (Configuration A)) (hX : X.Infinite)
    (hclosed : IsClosed X) (hshift : ∀ h : Lattice, ∀ c ∈ X, shift h c ∈ X) :
    ∃ x ∈ X, ∃ y ∈ X, ∃ ν : ℝ × ℝ,
      ν.1 ^ 2 + ν.2 ^ 2 = 1 ∧ x 0 ≠ y 0 ∧
        ∀ z : Lattice, ν.1 * (z.1 : ℝ) + ν.2 * (z.2 : ℝ) < 0 → x z = y z := by
  obtain ⟨x, hx, y, hy, ν, hν, hxy, hhalf⟩ := exists_halfPlane_pair X hX hclosed hshift
  refine ⟨x, hx, y, hy, (ν 0, ν 1), ?_, hxy, ?_⟩
  · have hsq := congrArg (fun t : ℝ => t ^ 2) hν
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using hsq
  · intro z hz
    exact hhalf z (by simpa using hz)

end Nivat.Dynamics

end

section

namespace Nivat.Dynamics

open Set
open scoped Topology

def orbit {A : Type*} (c : Configuration A) : Set (Configuration A) :=
  Set.range (fun h : Lattice => shift h c)

def orbitClosure {A : Type*} [TopologicalSpace A] (c : Configuration A) :
    Set (Configuration A) := closure (orbit c)

theorem continuous_shift {A : Type*} [TopologicalSpace A] (h : Lattice) :
    Continuous (shift h : Configuration A → Configuration A) := by
  exact continuous_pi (fun z => continuous_apply (z + h))

theorem isClosed_orbitClosure {A : Type*} [TopologicalSpace A] (c : Configuration A) :
    IsClosed (orbitClosure c) := isClosed_closure

theorem shift_mem_orbitClosure {A : Type*} [TopologicalSpace A] (c : Configuration A)
    (h : Lattice) : shift h c ∈ orbitClosure c := subset_closure ⟨h, rfl⟩

theorem mem_orbitClosure {A : Type*} [TopologicalSpace A] (c : Configuration A) :
    c ∈ orbitClosure c := by simpa using shift_mem_orbitClosure c 0

theorem shift_orbitClosure {A : Type*} [TopologicalSpace A] (c : Configuration A)
    (h : Lattice) {x : Configuration A} (hx : x ∈ orbitClosure c) :
    shift h x ∈ orbitClosure c := by
  apply closure_minimal (s := orbit c)
    (t := (shift h) ⁻¹' orbitClosure c) ?_
    ((isClosed_orbitClosure c).preimage (continuous_shift h)) hx
  rintro _ ⟨t, rfl⟩
  change shift h (shift t c) ∈ orbitClosure c
  rw [← shift_add]
  exact shift_mem_orbitClosure c (h + t)

theorem finite_pattern_occurs {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (c : Configuration A) {x : Configuration A} (hx : x ∈ orbitClosure c)
    (D : Finset Lattice) : ∃ h : Lattice, ∀ z ∈ D, x z = c (z + h) := by
  let U : Set (Configuration A) := (D : Set Lattice).pi (fun z => {x z})
  have hU : IsOpen U := isOpen_set_pi D.finite_toSet (fun _ _ => isOpen_discrete _)
  have hxU : x ∈ U := by intro z _; rfl
  obtain ⟨y, hyU, hyo⟩ := mem_closure_iff.mp hx U hU hxU
  obtain ⟨h, rfl⟩ := hyo
  refine ⟨h, ?_⟩
  intro z hz
  exact (hyU z hz).symm

theorem patternAt_mem_patterns_of_mem_orbitClosure {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] (c : Configuration A) {x : Configuration A}
    (hx : x ∈ orbitClosure c) (D : Finset Lattice) (u : Lattice) :
    patternAt x D u ∈ patterns c D := by
  obtain ⟨h, hh⟩ := finite_pattern_occurs c (shift_orbitClosure c u hx) D
  refine ⟨h, ?_⟩
  funext z
  exact (hh z.val z.property).symm

theorem infinite_orbitClosure_of_not_periodic {A : Type*} [TopologicalSpace A]
    (c : Configuration A) (hn : ¬ Periodic c) : (orbitClosure c).Infinite := by
  have hinj : Function.Injective (fun h : Lattice => shift h c) := by
    intro h t heq
    by_contra hne
    apply hn
    refine ⟨h - t, sub_ne_zero.mpr hne, ?_⟩
    intro z
    have hval := congrFun heq (z - t)
    simpa [shift, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hval
  exact (Set.infinite_range_of_injective hinj).mono subset_closure

theorem halfPlane_pair_of_finiteRange_not_periodic {A : Type*}
    (c : Configuration A) (hc : FiniteRange c) (hn : ¬ Periodic c) :
    ∃ x y : Configuration A, ∃ ν : ℝ × ℝ,
      FiniteRange x ∧ FiniteRange y ∧ ν.1 ^ 2 + ν.2 ^ 2 = 1 ∧ x 0 ≠ y 0 ∧
        (∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D) ∧
        (∀ D : Finset Lattice, patternAt y D 0 ∈ patterns c D) ∧
        ∀ z : Lattice, ν.1 * (z.1 : ℝ) + ν.2 * (z.2 : ℝ) < 0 → x z = y z := by
  classical
  let Alphabet := Set.range c
  let _ : TopologicalSpace Alphabet := ⊥
  let _ : DiscreteTopology Alphabet := ⟨rfl⟩
  let _ : Finite Alphabet := hc
  let c' : Configuration Alphabet := fun z => ⟨c z, z, rfl⟩
  have hn' : ¬ Periodic c' := by
    intro hp
    apply hn
    exact (periodic_map_iff c' Subtype.val_injective).mpr hp
  obtain ⟨x, hx, y, hy, ν, hν, hxy, hhalf⟩ :=
    exists_halfPlane_pair_coordinates (orbitClosure c')
      (infinite_orbitClosure_of_not_periodic c' hn') (isClosed_orbitClosure c')
      (fun h x hx => shift_orbitClosure c' h hx)
  refine ⟨fun z => (x z).val, fun z => (y z).val, ν, ?_, ?_, hν, ?_, ?_, ?_, ?_⟩
  · apply hc.subset
    rintro _ ⟨z, rfl⟩
    exact (x z).property
  · apply hc.subset
    rintro _ ⟨z, rfl⟩
    exact (y z).property
  · intro heq
    exact hxy (Subtype.ext heq)
  · intro D
    obtain ⟨h, hh⟩ := patternAt_mem_patterns_of_mem_orbitClosure c' hx D 0
    refine ⟨h, ?_⟩
    funext z
    simpa only [patternAt, add_zero] using congrArg Subtype.val (congrFun hh z)
  · intro D
    obtain ⟨h, hh⟩ := patternAt_mem_patterns_of_mem_orbitClosure c' hy D 0
    refine ⟨h, ?_⟩
    funext z
    simpa only [patternAt, add_zero] using congrArg Subtype.val (congrFun hh z)
  · intro z hz
    exact congrArg Subtype.val (hhalf z hz)

end Nivat.Dynamics

end

section

namespace Nivat

theorem lattice_addEquiv_coordinates (e : Lattice ≃+ Lattice) (z : Lattice) :
    e z = z.1 • e (1, 0) + z.2 • e (0, 1) := by
  have hz : z = z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ)) := by
    apply Prod.ext <;> simp [Prod.smul_mk]
  calc
    e z = e (z.1 • ((1 : ℤ), (0 : ℤ)) + z.2 • ((0 : ℤ), (1 : ℤ))) := congrArg e hz
    _ = _ := by rw [map_add, map_zsmul, map_zsmul]

def bezoutLatticeEquiv (x y a b : ℤ) (h : x * a + y * b = 1) : Lattice ≃+ Lattice where
  toFun z := (x * z.1 - b * z.2, y * z.1 + a * z.2)
  invFun z := (a * z.1 + b * z.2, -y * z.1 + x * z.2)
  left_inv z := by
    apply Prod.ext <;> dsimp
    · calc
        a * (x * z.1 - b * z.2) + b * (y * z.1 + a * z.2) =
          (x * a + y * b) * z.1 := by ring
        _ = z.1 := by rw [h, one_mul]
    · calc
        -y * (x * z.1 - b * z.2) + x * (y * z.1 + a * z.2) =
          (x * a + y * b) * z.2 := by ring
        _ = z.2 := by rw [h, one_mul]
  right_inv z := by
    apply Prod.ext <;> dsimp
    · calc
        x * (a * z.1 + b * z.2) - b * (-y * z.1 + x * z.2) =
          (x * a + y * b) * z.1 := by ring
        _ = z.1 := by rw [h, one_mul]
    · calc
        y * (a * z.1 + b * z.2) + a * (-y * z.1 + x * z.2) =
          (x * a + y * b) * z.2 := by ring
        _ = z.2 := by rw [h, one_mul]
  map_add' z w := by apply Prod.ext <;> dsimp <;> ring

theorem exists_lattice_basis_for_nonzero (h : Lattice) (hh : h ≠ 0) :
    ∃ q : ℕ, 0 < q ∧ ∃ e : Lattice ≃+ Lattice, e ((q : ℤ), 0) = h := by
  have hg : 0 < Int.gcd h.1 h.2 := by
    apply Int.gcd_pos_iff.mpr
    by_contra! hz
    exact hh (Prod.ext hz.1 hz.2)
  obtain ⟨x, y, hgcd, hx, hy⟩ := Int.exists_gcd_one hg
  have hbez : x * Int.gcdA x y + y * Int.gcdB x y = 1 := by
    simpa only [hgcd, Nat.cast_one] using (Int.gcd_eq_gcd_ab x y).symm
  refine ⟨Int.gcd h.1 h.2, hg, bezoutLatticeEquiv x y _ _ hbez, ?_⟩
  apply Prod.ext <;> simp only [bezoutLatticeEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    mul_zero, sub_zero, add_zero]
  · exact hx.symm
  · exact hy.symm

def latticeRatCast (z : Lattice) : ℚ × ℚ := (z.1, z.2)

def latticeEquivRatLinear (e : Lattice ≃+ Lattice) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun z :=
    (((e (1, 0)).1 : ℚ) * z.1 + ((e (0, 1)).1 : ℚ) * z.2,
     ((e (1, 0)).2 : ℚ) * z.1 + ((e (0, 1)).2 : ℚ) * z.2)
  map_add' z w := by apply Prod.ext <;> dsimp <;> ring
  map_smul' r z := by apply Prod.ext <;> dsimp <;> ring

theorem latticeEquivRatLinear_compatible (e : Lattice ≃+ Lattice) (z : Lattice) :
    latticeRatCast (e z) = latticeEquivRatLinear e (latticeRatCast z) := by
  rw [lattice_addEquiv_coordinates]
  apply Prod.ext <;> dsimp [latticeRatCast, latticeEquivRatLinear] <;>
    simp only [Int.cast_add, Int.cast_mul] <;> ring

theorem transverse_coordinate_ne_zero (e : Lattice ≃+ Lattice) (q : ℕ)
    {h t : Lattice} (he : e ((q : ℤ), 0) = h)
    (hnonparallel : h.1 * t.2 ≠ h.2 * t.1) : (e.symm t).2 ≠ 0 := by
  intro hz
  have hh : h = (q : ℤ) • e (1, 0) := by
    rw [← he, lattice_addEquiv_coordinates]
    simp
  have ht : t = (e.symm t).1 • e (1, 0) := by
    calc
      t = e (e.symm t) := (e.apply_symm_apply t).symm
      _ = _ := by rw [lattice_addEquiv_coordinates, hz]; simp
  apply hnonparallel
  rw [hh, ht]
  change ((q : ℤ) * (e (1, 0)).1) * ((e.symm t).1 * (e (1, 0)).2) =
    ((q : ℤ) * (e (1, 0)).2) * ((e.symm t).1 * (e (1, 0)).1)
  ring

end Nivat

end

section

namespace Nivat

theorem FiniteRange.sub {A : Type*} [Sub A] {c d : Configuration A}
    (hc : FiniteRange c) (hd : FiniteRange d) : FiniteRange (c - d) := by
  apply ((hc.prod hd).image (fun p : A × A => p.1 - p.2)).subset
  rintro y ⟨z, rfl⟩
  exact ⟨(c z, d z), ⟨⟨z, rfl⟩, ⟨z, rfl⟩⟩, rfl⟩

theorem FiniteRange.difference {A : Type*} [AddCommGroup A]
    {c : Configuration A} (hc : FiniteRange c) (h : Lattice) :
    FiniteRange (difference h c) := (hc.shift h).sub hc

theorem difference_eq_zero_of_second_of_bounded (c : Configuration ℚ) (B : ℚ)
    (hc : ∀ z, |c z| ≤ B)
    (h : Lattice) (h2 : difference h (difference h c) = 0) : difference h c = 0 := by
  have hp : IsPeriod (difference h c) h := (difference_eq_zero_iff h _).mp h2
  funext z
  change difference h c z = 0
  have hseq (n : ℕ) : c (z + n • h) = c z + (n : ℚ) * difference h c z := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hd := hp.nsmul n z
      rw [difference_apply] at hd
      simp only [succ_nsmul, Nat.cast_add, Nat.cast_one]
      rw [← add_assoc]
      linarith
  by_contra hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((B + |c z|) / |difference h c z|)
  have hgrow : B + |c z| < (n : ℚ) * |difference h c z| :=
    (div_lt_iff₀ (abs_pos.mpr hd)).mp hn
  have hbound : (n : ℚ) * |difference h c z| ≤ B + |c z| := by
    calc
      (n : ℚ) * |difference h c z| = |(n : ℚ) * difference h c z| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ (n : ℚ) from Nat.cast_nonneg n)]
      _ = |c (z + n • h) - c z| := by rw [hseq n, add_sub_cancel_left]
      _ ≤ |c (z + n • h)| + |c z| := abs_sub _ _
      _ ≤ B + |c z| := add_le_add (hc (z + n • h)) le_rfl
  exact (not_lt_of_ge hbound) hgrow

theorem FiniteRange.exists_abs_le {c : Configuration ℚ} (hc : FiniteRange c) :
    ∃ B : ℚ, ∀ z, |c z| ≤ B := by
  obtain ⟨B, hB⟩ := (hc.image abs).bddAbove
  exact ⟨B, fun z => hB ⟨c z, ⟨z, rfl⟩, rfl⟩⟩

theorem difference_eq_zero_of_second (c : Configuration ℚ) (hc : FiniteRange c)
    (h : Lattice) (h2 : difference h (difference h c) = 0) : difference h c = 0 := by
  obtain ⟨B, hB⟩ := hc.exists_abs_le
  exact difference_eq_zero_of_second_of_bounded c B hB h h2

theorem abs_difference_le (c : Configuration ℚ) (B : ℚ) (hc : ∀ z, |c z| ≤ B)
    (h z : Lattice) : |difference h c z| ≤ 2 * B := by
  rw [difference_apply]
  exact (abs_sub _ _).trans (by linarith [hc (z + h), hc z])

theorem difference_eq_zero_of_iterate_of_bounded (c : Configuration ℚ) (B : ℚ)
    (hc : ∀ z, |c z| ≤ B) (h : Lattice) (s : ℕ) (hs : 0 < s)
    (hpow : (difference h)^[s] c = 0) : difference h c = 0 := by
  induction s generalizing c B with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst s
      simpa using hpow
    · have h2 : difference h (difference h c) = 0 := by
        apply ih (difference h c) (2 * B) (abs_difference_le c B hc h) (by omega)
        simpa only [Function.iterate_succ_apply] using hpow
      exact difference_eq_zero_of_second_of_bounded c B hc h h2

theorem difference_eq_zero_of_iterate (c : Configuration ℚ) (hc : FiniteRange c)
    (h : Lattice) (s : ℕ) (hs : 0 < s) (hpow : (difference h)^[s] c = 0) :
    difference h c = 0 := by
  obtain ⟨B, hB⟩ := hc.exists_abs_le
  exact difference_eq_zero_of_iterate_of_bounded c B hB h s hs hpow

theorem difference_eq_zero_of_mixed_common_multiple (c : Configuration ℚ)
    (hc : FiniteRange c) (h t : Lattice)
    (hmix : difference h (difference t c) = 0) (a b : ℤ)
    (hab : a • h = b • t) : difference (a • h) c = 0 := by
  have hp1 : IsPeriod (difference t c) h := (difference_eq_zero_iff h _).mp hmix
  have hm1 : difference (a • h) (difference t c) = 0 :=
    (difference_eq_zero_iff (a • h) _).mpr (hp1.zsmul a)
  have hp2 : IsPeriod (difference (a • h) c) t := by
    apply (difference_eq_zero_iff t _).mp
    rw [← difference_comm (a • h) t c]
    exact hm1
  have hp3 : IsPeriod (difference (a • h) c) (a • h) := by
    simpa only [← hab] using hp2.zsmul b
  exact difference_eq_zero_of_second c hc (a • h)
    ((difference_eq_zero_iff (a • h) _).mpr hp3)

theorem periodic_of_parallel_mixed_difference (c : Configuration ℚ)
    (hc : FiniteRange c) (h t : Lattice) (hh : h ≠ 0) (ht : t ≠ 0)
    (hparallel : h.1 * t.2 = h.2 * t.1)
    (hmix : difference h (difference t c) = 0) : Periodic c := by
  by_cases hh1 : h.1 = 0
  · have hh2 : h.2 ≠ 0 := by
      intro h2
      exact hh (Prod.ext hh1 h2)
    have ht1 : t.1 = 0 := by
      have heq : h.2 * t.1 = 0 := by simpa [hh1] using hparallel.symm
      exact (mul_eq_zero.mp heq).resolve_left hh2
    have ht2 : t.2 ≠ 0 := by
      intro h2
      exact ht (Prod.ext ht1 h2)
    have hmul : t.2 • h = h.2 • t := by
      apply Prod.ext
      · change t.2 * h.1 = h.2 * t.1
        simp [hh1, ht1]
      · change t.2 * h.2 = h.2 * t.2
        exact mul_comm _ _
    refine ⟨t.2 • h, smul_ne_zero ht2 hh, ?_⟩
    apply (difference_eq_zero_iff (t.2 • h) c).mp
    exact difference_eq_zero_of_mixed_common_multiple c hc h t hmix t.2 h.2 hmul
  · have ht1 : t.1 ≠ 0 := by
      intro ht1
      apply ht
      apply Prod.ext ht1
      have heq : h.1 * t.2 = 0 := by simpa [ht1] using hparallel
      exact (mul_eq_zero.mp heq).resolve_left hh1
    have hmul : t.1 • h = h.1 • t := by
      apply Prod.ext
      · change t.1 * h.1 = h.1 * t.1
        exact mul_comm _ _
      · change t.1 * h.2 = h.1 * t.2
        exact (mul_comm t.1 h.2).trans hparallel.symm
    refine ⟨t.1 • h, smul_ne_zero ht1 hh, ?_⟩
    apply (difference_eq_zero_iff (t.1 • h) c).mp
    exact difference_eq_zero_of_mixed_common_multiple c hc h t hmix t.1 h.1 hmul

end Nivat

end

section

namespace Nivat.Algebra

abbrev IntegerLaurent := AddMonoidAlgebra ℤ Lattice

noncomputable def intLaurentCast : IntegerLaurent →+* Laurent :=
  AddMonoidAlgebra.mapRingHom Lattice (Int.castRingHom ℚ)

@[simp] theorem intLaurentCast_coeff (F : IntegerLaurent) (h : Lattice) :
    (intLaurentCast F).coeff h = (F.coeff h : ℚ) := by
  simp [intLaurentCast]

theorem finite_set_integer_scale (S : Set ℚ) (hS : S.Finite) :
    ∃ n : ℤ, n ≠ 0 ∧ ∀ x ∈ S, ∃ a : ℤ, (n : ℚ) * x = (a : ℚ) := by
  classical
  obtain ⟨n, hn⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors ℤ) hS.toFinset
  refine ⟨n, mem_nonZeroDivisors_iff_ne_zero.mp n.property, ?_⟩
  intro x hx
  obtain ⟨a, ha⟩ := hn x (hS.mem_toFinset.mpr hx)
  refine ⟨a, ?_⟩
  simpa using ha.symm

theorem finiteRange_integer_scale {c : Configuration ℚ} (hc : FiniteRange c) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ C : Configuration ℤ,
      FiniteRange C ∧ ∀ z, (n : ℚ) * c z = (C z : ℚ) := by
  classical
  obtain ⟨n, hn, hs⟩ := finite_set_integer_scale (Set.range c) hc
  choose C hC using fun z : Lattice => hs (c z) ⟨z, rfl⟩
  refine ⟨n, hn, C, ?_, hC⟩
  have hcast : FiniteRange (fun z => (C z : ℚ)) := by
    have heq : (fun z => (C z : ℚ)) = fun z => (n : ℚ) * c z := by
      funext z
      exact (hC z).symm
    rw [heq]
    exact hc.map (fun x => (n : ℚ) * x)
  apply Set.Finite.of_finite_image (f := fun a : ℤ => (a : ℚ)) ?_
    (Int.cast_injective.injOn)
  rw [← Set.range_comp]
  exact hcast

theorem integer_filter_scale (f : Laurent) :
    ∃ n : ℤ, n ≠ 0 ∧ ∃ F : IntegerLaurent, intLaurentCast F = (n : ℚ) • f := by
  classical
  obtain ⟨n, hn, C, _, hC⟩ := finiteRange_integer_scale (c := f.coeff) f.coeff.finite_range
  have hsupport : ∀ h : Lattice, C h ≠ 0 → h ∈ f.coeff.support := by
    intro h hh
    by_contra hnot
    have hz := hC h
    rw [Finsupp.notMem_support_iff.mp hnot, mul_zero] at hz
    exact hh (Int.cast_eq_zero.mp hz.symm)
  let F : IntegerLaurent := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset f.coeff.support C hsupport)
  refine ⟨n, hn, F, ?_⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro h
  rw [intLaurentCast_coeff]
  change (C h : ℚ) = (n : ℚ) * f.coeff h
  exact (hC h).symm

end Nivat.Algebra

end

section

namespace Nivat.Algebra

section CoefficientAction

variable {R S : Type*} [CommRing R] [CommRing S]

private def coefficientShift (h : Lattice) : Module.End R (Configuration R) where
  toFun := shift h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coefficientShiftRepresentation : Multiplicative Lattice →* Module.End R (Configuration R) where
  toFun h := coefficientShift h.toAdd
  map_one' := by
    ext c z
    change c (z + 0) = c z
    rw [add_zero]
  map_mul' h t := by
    ext c z
    change c (z + (h.toAdd + t.toAdd)) = c ((z + h.toAdd) + t.toAdd)
    rw [add_assoc]

private noncomputable def coefficientActionHom :
    AddMonoidAlgebra R Lattice →ₐ[R] Module.End R (Configuration R) :=
  AddMonoidAlgebra.lift R (Module.End R (Configuration R)) Lattice coefficientShiftRepresentation

noncomputable def coefficientAct (f : AddMonoidAlgebra R Lattice)
    (c : Configuration R) : Configuration R := coefficientActionHom f c

theorem coefficientAct_apply (f : AddMonoidAlgebra R Lattice) (c : Configuration R) (z : Lattice) :
    coefficientAct f c z = f.coeff.sum (fun h a => a * c (z + h)) := by
  classical
  simp [coefficientAct, coefficientActionHom, AddMonoidAlgebra.lift_apply, Finsupp.sum,
    coefficientShiftRepresentation, coefficientShift, shift, Finset.sum_apply]

@[simp] theorem coefficientAct_zero (c : Configuration R) : coefficientAct 0 c = 0 := by
  simp [coefficientAct]

@[simp] theorem coefficientAct_one (c : Configuration R) : coefficientAct 1 c = c := by
  simp [coefficientAct]

@[simp] theorem coefficientAct_config_zero (f : AddMonoidAlgebra R Lattice) :
    coefficientAct f 0 = 0 := map_zero (coefficientActionHom f)

theorem coefficientAct_add (f g : AddMonoidAlgebra R Lattice) (c : Configuration R) :
    coefficientAct (f + g) c = coefficientAct f c + coefficientAct g c := by
  simp [coefficientAct]

theorem coefficientAct_mul (f g : AddMonoidAlgebra R Lattice) (c : Configuration R) :
    coefficientAct (f * g) c = coefficientAct f (coefficientAct g c) := by
  simp [coefficientAct, Module.End.mul_apply]

theorem coefficientAct_finset_sum {ι : Type*} (S : Finset ι)
    (f : ι → AddMonoidAlgebra R Lattice) (c : Configuration R) :
    coefficientAct (∑ j ∈ S, f j) c = ∑ j ∈ S, coefficientAct (f j) c := by
  change coefficientActionHom (∑ j ∈ S, f j) c = _
  rw [map_sum]
  exact LinearMap.sum_apply _ _ _

@[simp] theorem coefficientAct_single (h : Lattice) (a : R) (c : Configuration R) :
    coefficientAct (AddMonoidAlgebra.single h a) c = a • shift h c := by
  simp [coefficientAct, coefficientActionHom, coefficientShiftRepresentation, coefficientShift]

theorem coefficientAct_rat (f : Laurent) (c : Configuration ℚ) : coefficientAct f c = act f c := by
  funext z
  rw [coefficientAct_apply, act_apply]

theorem coefficientAct_map (ρ : R →+* S) (f : AddMonoidAlgebra R Lattice)
    (c : Configuration R) :
    coefficientAct (AddMonoidAlgebra.mapRingHom Lattice ρ f) (ρ ∘ c) =
      ρ ∘ coefficientAct f c := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero =>
    funext z
    simp
  | add f g hf hg =>
    funext z
    simpa only [map_add, coefficientAct_add, Pi.add_apply, Function.comp_apply]
      using congrArg₂ (fun x y : S => x + y) (congrFun hf z) (congrFun hg z)
  | single h a =>
    funext z
    simp [coefficientAct_single, shift, Function.comp_apply, map_mul]

private def dilationLattice (n : ℕ) : Lattice →+ Lattice where
  toFun h := n • h
  map_zero' := nsmul_zero n
  map_add' h t := nsmul_add h t n

noncomputable def dilate (n : ℕ) : AddMonoidAlgebra R Lattice →+* AddMonoidAlgebra R Lattice :=
  AddMonoidAlgebra.mapDomainRingHom R (dilationLattice n)

@[simp] theorem dilate_single (n : ℕ) (h : Lattice) (a : R) :
    dilate n (AddMonoidAlgebra.single h a) = AddMonoidAlgebra.single (n • h) a := by
  simp [dilate, dilationLattice]

@[simp] theorem dilate_one (f : AddMonoidAlgebra R Lattice) : dilate 1 f = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single h a => simp

theorem dilate_dilate (m n : ℕ) (f : AddMonoidAlgebra R Lattice) :
    dilate m (dilate n f) = dilate (m * n) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single h a => simp only [dilate_single, smul_smul]

theorem map_dilate (ρ : R →+* S) (n : ℕ) (f : AddMonoidAlgebra R Lattice) :
    AddMonoidAlgebra.mapRingHom Lattice ρ (dilate n f) =
      dilate n (AddMonoidAlgebra.mapRingHom Lattice ρ f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single h a => simp

theorem coefficientAct_pow_eq_zero (f : AddMonoidAlgebra R Lattice) (c : Configuration R)
    (hf : coefficientAct f c = 0) {n : ℕ} (hn : 0 < n) :
    coefficientAct (f ^ n) c = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [pow_succ, coefficientAct_mul, hf, coefficientAct_config_zero]

theorem finite_dilate_values (f : AddMonoidAlgebra R Lattice) {c : Configuration R}
    (hc : FiniteRange c) :
    (Set.range (fun nz : ℕ × Lattice => coefficientAct (dilate nz.1 f) c nz.2)).Finite := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    apply ((hf.prod hg).image (fun x : R × R => x.1 + x.2)).subset
    rintro _ ⟨nz, rfl⟩
    refine ⟨(coefficientAct (dilate nz.1 f) c nz.2,
      coefficientAct (dilate nz.1 g) c nz.2), ⟨⟨nz, rfl⟩, ⟨nz, rfl⟩⟩, ?_⟩
    simp [coefficientAct_add]
  | single h a =>
    apply (hc.image (fun x : R => a * x)).subset
    rintro _ ⟨nz, rfl⟩
    refine ⟨c (nz.2 + nz.1 • h), ⟨_, rfl⟩, ?_⟩
    simp [shift]

end CoefficientAction

theorem zmod_pow_eq_dilate (p : ℕ) [Fact p.Prime]
    (f : AddMonoidAlgebra (ZMod p) Lattice) : f ^ p = dilate p f := by
  let : CharP (AddMonoidAlgebra (ZMod p) Lattice) p :=
    charP_of_injective_algebraMap' (ZMod p) p
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp [NeZero.ne p]
  | add f g hf hg =>
    rw [← frobenius_def, map_add, frobenius_def, frobenius_def, hf, hg, map_add]
  | single h a =>
    rw [AddMonoidAlgebra.single_pow, dilate_single, ZMod.pow_card]

theorem exists_uniform_dilate_bound (f : IntegerLaurent) {c : Configuration ℤ}
    (hc : FiniteRange c) :
    ∃ B : ℕ, ∀ n : ℕ, ∀ z : Lattice, (coefficientAct (dilate n f) c z).natAbs ≤ B := by
  classical
  have hv := finite_dilate_values f hc
  refine ⟨hv.toFinset.sup Int.natAbs, fun n z => ?_⟩
  exact Finset.le_sup (f := Int.natAbs) (hv.mem_toFinset.mpr ⟨(n, z), rfl⟩)

theorem prime_dilate_annihilates (f : IntegerLaurent) (c : Configuration ℤ)
    (B : ℕ)
    (hbound : ∀ n : ℕ, ∀ z : Lattice, (coefficientAct (dilate n f) c z).natAbs ≤ B)
    {m p : ℕ} (hp : p.Prime) (hBp : B < p)
    (hm : coefficientAct (dilate m f) c = 0) :
    coefficientAct (dilate (m * p) f) c = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let ρ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  let Fm := AddMonoidAlgebra.mapRingHom Lattice ρ (dilate m f)
  have hmod : coefficientAct Fm (ρ ∘ c) = 0 := by
    rw [coefficientAct_map, hm]
    funext z
    exact map_zero ρ
  have hpow := coefficientAct_pow_eq_zero Fm (ρ ∘ c) hmod hp.pos
  have heq : AddMonoidAlgebra.mapRingHom Lattice ρ (dilate (m * p) f) = Fm ^ p := by
    rw [zmod_pow_eq_dilate]
    dsimp only [Fm]
    rw [← map_dilate, dilate_dilate, mul_comm p m]
  have hnext : coefficientAct
      (AddMonoidAlgebra.mapRingHom Lattice ρ (dilate (m * p) f)) (ρ ∘ c) = 0 := by
    rw [heq]
    exact hpow
  rw [coefficientAct_map] at hnext
  funext z
  have hz := congrFun hnext z
  change ((coefficientAct (dilate (m * p) f) c z : ℤ) : ZMod p) = 0 at hz
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
  simpa only [Int.natAbs_natCast] using (hbound (m * p) z).trans_lt hBp

private theorem prime_gt_of_coprime_factorial {B n p : ℕ} (hp : p.Prime)
    (hpn : p ∣ n) (hn : n.Coprime B.factorial) : B < p := by
  by_contra hle
  have hcop : p.Coprime B.factorial := hn.of_dvd_left hpn
  exact (hp.coprime_iff_not_dvd.mp hcop)
    (Nat.dvd_factorial hp.pos (Nat.le_of_not_gt hle))

theorem coprime_dilate_annihilates (f : IntegerLaurent) (c : Configuration ℤ)
    (B : ℕ)
    (hbound : ∀ n : ℕ, ∀ z : Lattice, (coefficientAct (dilate n f) c z).natAbs ≤ B)
    (hf : coefficientAct f c = 0) {n : ℕ} (hn : 0 < n) (hcop : n.Coprime B.factorial) :
    coefficientAct (dilate n f) c = 0 := by
  have hall : ∀ k : ℕ, 0 < k → k.Coprime B.factorial → coefficientAct (dilate k f) c = 0 := by
    apply induction_on_primes
    · intro h
      exact (Nat.not_lt_zero _ h).elim
    · intro _ _
      simpa only [dilate_one] using hf
    · intro p k hp ih hpos hc
      have hkp : 0 < k := by
        by_contra hz
        have hk : k = 0 := Nat.eq_zero_of_not_pos hz
        simp [hk] at hpos
      have hkc : k.Coprime B.factorial := hc.of_dvd_left (Nat.dvd_mul_left k p)
      have hBp := prime_gt_of_coprime_factorial hp (Nat.dvd_mul_right p k) hc
      rw [Nat.mul_comm p k]
      exact prime_dilate_annihilates f c B hbound hp hBp (ih hkp hkc)
  exact hall n hn hcop

theorem progression_dilate_annihilates (f : IntegerLaurent) (c : Configuration ℤ)
    (B : ℕ)
    (hbound : ∀ n : ℕ, ∀ z : Lattice, (coefficientAct (dilate n f) c z).natAbs ≤ B)
    (hf : coefficientAct f c = 0) (j : ℕ) :
    coefficientAct (dilate (1 + j * B.factorial) f) c = 0 := by
  have hn : 0 < 1 + j * B.factorial :=
    Nat.zero_lt_one.trans_le (Nat.le_add_right 1 _)
  have hcop : (1 + j * B.factorial).Coprime B.factorial :=
    (Nat.coprime_add_mul_right_left 1 B.factorial j).mpr (Nat.coprime_one_left _)
  exact coprime_dilate_annihilates f c B hbound hf hn hcop

section Interpolation

variable {R : Type*} [CommRing R]

private theorem dilate_eq_sum (n : ℕ) (f : AddMonoidAlgebra R Lattice) :
    dilate n f = ∑ h ∈ f.coeff.support, AddMonoidAlgebra.single (n • h) (f.coeff h) := by
  conv_lhs => rw [← f.sum_coeff_single]
  simp only [Finsupp.sum, map_sum, dilate_single]

private theorem single_affine_dilate (j r : ℕ) (h : Lattice) (a : R) :
    AddMonoidAlgebra.single ((1 + j * r) • h) a =
      AddMonoidAlgebra.single h a *
        (AddMonoidAlgebra.single (r • h) (1 : R)) ^ j := by
  rw [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  simp only [add_nsmul, one_nsmul, smul_smul]

theorem dilation_interpolation_identity (r : ℕ) (f : AddMonoidAlgebra R Lattice)
    (H : Polynomial (AddMonoidAlgebra R Lattice)) :
    H.sum (fun j b => b * dilate (1 + j * r) f) =
      ∑ h ∈ f.coeff.support, AddMonoidAlgebra.single h (f.coeff h) *
        H.eval (AddMonoidAlgebra.single (r • h) 1) := by
  classical
  simp only [Polynomial.sum_def, dilate_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [single_affine_dilate]
  ac_rfl

end Interpolation

theorem integer_centered_product (f : IntegerLaurent) (hf0 : f.coeff 0 ≠ 0)
    (c : Configuration ℤ) (hc : FiniteRange c) (hf : coefficientAct f c = 0) :
    ∃ r : ℕ, 0 < r ∧ coefficientAct
      (∏ h ∈ f.coeff.support.erase 0,
        (AddMonoidAlgebra.single (r • h) (1 : ℤ) - 1)) c = 0 := by
  classical
  obtain ⟨B, hB⟩ := exists_uniform_dilate_bound f hc
  let r := B.factorial
  let S := f.coeff.support.erase 0
  let H : Polynomial IntegerLaurent :=
    ∏ h ∈ S, (Polynomial.C (AddMonoidAlgebra.single (r • h) 1) - Polynomial.X)
  let P : IntegerLaurent := ∏ h ∈ S, (AddMonoidAlgebra.single (r • h) 1 - 1)
  have hcomb : coefficientAct (H.sum (fun j b => b * dilate (1 + j * r) f)) c = 0 := by
    rw [Polynomial.sum_def, coefficientAct_finset_sum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [coefficientAct_mul, progression_dilate_annihilates f c B hB hf j,
      coefficientAct_config_zero]
  have hroot (h : Lattice) (hh : h ∈ S) :
      H.eval (AddMonoidAlgebra.single (r • h) 1) = 0 := by
    dsimp only [H]
    rw [Polynomial.eval_prod]
    apply Finset.prod_eq_zero hh
    simp
  have heval : H.eval (AddMonoidAlgebra.single (r • (0 : Lattice)) 1) = P := by
    rw [nsmul_zero]
    change H.eval (1 : IntegerLaurent) = P
    simp [H, P, Polynomial.eval_prod]
  have hident := dilation_interpolation_identity r f H
  rw [Finset.sum_eq_single 0] at hident
  · rw [heval] at hident
    rw [hident, coefficientAct_mul, coefficientAct_single] at hcomb
    refine ⟨r, Nat.factorial_pos B, ?_⟩
    change coefficientAct P c = 0
    funext z
    have hz := congrFun hcomb z
    change f.coeff 0 * coefficientAct P c (z + 0) = 0 at hz
    rw [add_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_left hf0
  · intro h hh hn
    rw [hroot h (Finset.mem_erase.mpr ⟨hn, hh⟩), mul_zero]
  · intro hnot
    exact (hnot (Finsupp.mem_support_iff.mpr hf0)).elim

theorem exists_integer_product_differences {c : Configuration ℤ} (hc : FiniteRange c)
    (hcne : c ≠ 0) {f : IntegerLaurent} (hfne : f ≠ 0) (hf : coefficientAct f c = 0) :
    ∃ hs : List Lattice, hs ≠ [] ∧ (∀ h ∈ hs, h ≠ 0) ∧
      coefficientAct ((hs.map (fun h => AddMonoidAlgebra.single h (1 : ℤ) - 1)).prod) c = 0 := by
  classical
  have hcoeff : f.coeff ≠ 0 := AddMonoidAlgebra.coeff_eq_zero.not.mpr hfne
  obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.mpr hcoeff
  let F := AddMonoidAlgebra.single (-u) (1 : ℤ) * f
  have hF0 : F.coeff 0 ≠ 0 := by
    simpa [F, AddMonoidAlgebra.coeff_single_mul_apply] using Finsupp.mem_support_iff.mp hu
  have hF : coefficientAct F c = 0 := by
    rw [coefficientAct_mul, hf, coefficientAct_config_zero]
  obtain ⟨r, hr, hprod⟩ := integer_centered_product F hF0 c hc hF
  let S := F.coeff.support.erase 0
  let hs := S.toList.map (fun h => r • h)
  have hhs : coefficientAct
      ((hs.map (fun h => AddMonoidAlgebra.single h (1 : ℤ) - 1)).prod) c = 0 := by
    simpa only [hs, List.map_map, Finset.prod_map_toList, Function.comp_apply] using hprod
  refine ⟨hs, ?_, ?_, hhs⟩
  · intro he
    rw [he, List.map_nil, List.prod_nil, coefficientAct_one] at hhs
    exact hcne hhs
  · intro h hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hh
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hx)).1
    exact smul_ne_zero (Nat.ne_of_gt hr) hx0

theorem exists_product_differences_of_annihilator {c : Configuration ℚ}
    (hc : FiniteRange c) (hcne : c ≠ 0) {f : Laurent} (hfne : f ≠ 0)
    (hf : act f c = 0) :
    ∃ hs : List Lattice, hs ≠ [] ∧ (∀ h ∈ hs, h ≠ 0) ∧
      act ((hs.map (fun h => monomial h - 1)).prod) c = 0 := by
  classical
  obtain ⟨a, ha, C, hCfinite, hC⟩ := finiteRange_integer_scale hc
  obtain ⟨b, hb, F, hF⟩ := integer_filter_scale f
  have haq : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hbq : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hCeq : (Int.castRingHom ℚ) ∘ C = (a : ℚ) • c := by
    funext z
    exact (hC z).symm
  have hCne : C ≠ 0 := by
    intro hz
    apply hcne
    funext z
    have he := hC z
    rw [hz] at he
    exact (mul_eq_zero.mp he).resolve_left haq
  have hFne : F ≠ 0 := by
    intro hz
    apply hfne
    have he := hF
    rw [hz, map_zero] at he
    exact (smul_eq_zero_iff_right hbq).mp he.symm
  have hFC : coefficientAct F C = 0 := by
    have he : coefficientAct (intLaurentCast F) ((Int.castRingHom ℚ) ∘ C) = 0 := by
      rw [coefficientAct_rat, hF, hCeq, act_smul, act_config_smul, hf, smul_zero, smul_zero]
    change coefficientAct (AddMonoidAlgebra.mapRingHom Lattice (Int.castRingHom ℚ) F)
      ((Int.castRingHom ℚ) ∘ C) = 0 at he
    rw [coefficientAct_map] at he
    funext z
    exact Int.cast_eq_zero.mp (congrFun he z)
  obtain ⟨hs, hnil, hnz, hann⟩ := exists_integer_product_differences hCfinite hCne hFne hFC
  refine ⟨hs, hnil, hnz, ?_⟩
  have he := coefficientAct_map (Int.castRingHom ℚ)
    ((hs.map (fun h => AddMonoidAlgebra.single h (1 : ℤ) - 1)).prod) C
  rw [hann] at he
  have hcastprod : AddMonoidAlgebra.mapRingHom Lattice (Int.castRingHom ℚ)
      ((hs.map (fun h => AddMonoidAlgebra.single h (1 : ℤ) - 1)).prod) =
      (hs.map (fun h => monomial h - 1)).prod := by
    rw [map_list_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro h hh
    simp [monomial]
  rw [hcastprod, coefficientAct_rat, hCeq, act_config_smul] at he
  apply (smul_eq_zero_iff_right haq).mp
  calc
    (a : ℚ) • act ((hs.map (fun h => monomial h - 1)).prod) c =
        (Int.castRingHom ℚ) ∘ (0 : Configuration ℤ) := he
    _ = 0 := by
      funext z
      rfl

end Nivat.Algebra

end

section

namespace Nivat.Dynamics

open Nivat.Algebra

def normalHom (ν : ℝ × ℝ) : Lattice →+ ℝ where
  toFun z := ν.1 * (z.1 : ℝ) + ν.2 * (z.2 : ℝ)
  map_zero' := by simp
  map_add' z u := by dsimp; push_cast; ring

def ZeroBelow (ν : ℝ × ℝ) (d : Configuration ℚ) : Prop :=
  ∃ B : ℝ, ∀ z : Lattice, normalHom ν z < B → d z = 0

theorem ZeroBelow.shift {ν : ℝ × ℝ} {d : Configuration ℚ} (hd : ZeroBelow ν d)
    (h : Lattice) : ZeroBelow ν (shift h d) := by
  obtain ⟨B, hB⟩ := hd
  refine ⟨B - normalHom ν h, ?_⟩
  intro z hz
  exact hB (z + h) (by rw [map_add]; linarith)

theorem ZeroBelow.sub {ν : ℝ × ℝ} {d e : Configuration ℚ}
    (hd : ZeroBelow ν d) (he : ZeroBelow ν e) : ZeroBelow ν (d - e) := by
  obtain ⟨B, hB⟩ := hd
  obtain ⟨C, hC⟩ := he
  refine ⟨min B C, ?_⟩
  intro z hz
  change d z - e z = 0
  rw [hB z (hz.trans_le (min_le_left _ _)), hC z (hz.trans_le (min_le_right _ _)), sub_self]

theorem ZeroBelow.difference {ν : ℝ × ℝ} {d : Configuration ℚ} (hd : ZeroBelow ν d)
    (h : Lattice) : ZeroBelow ν (difference h d) := (hd.shift h).sub hd

theorem zero_of_zeroBelow_periodic_pos {ν : ℝ × ℝ} {d : Configuration ℚ}
    (hd : ZeroBelow ν d) (h : Lattice) (hpos : 0 < normalHom ν h)
    (hp : IsPeriod d h) : d = 0 := by
  obtain ⟨B, hB⟩ := hd
  funext z
  obtain ⟨n, hn⟩ := exists_int_gt ((normalHom ν z - B) / normalHom ν h)
  have hineq : normalHom ν z - B < (n : ℝ) * normalHom ν h :=
    (div_lt_iff₀ hpos).mp hn
  have hzero : d (z + (-n) • h) = 0 := by
    apply hB
    rw [map_add, map_zsmul]
    simp only [zsmul_eq_mul, Int.cast_neg]
    linarith
  exact ((hp.zsmul (-n)) z).symm.trans hzero

theorem zero_of_zeroBelow_difference {ν : ℝ × ℝ} {d : Configuration ℚ}
    (hd : ZeroBelow ν d) (h : Lattice) (htrans : normalHom ν h ≠ 0)
    (hdiff : difference h d = 0) : d = 0 := by
  have hp := (difference_eq_zero_iff h d).mp hdiff
  rcases lt_or_gt_of_ne htrans with hneg | hpos
  · apply zero_of_zeroBelow_periodic_pos hd (-h) _ hp.neg
    simpa only [map_neg, neg_pos] using hneg
  · exact zero_of_zeroBelow_periodic_pos hd h hpos hp

theorem act_eq_zero_of_origin_language (c x : Configuration ℚ)
    (hx : ∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D)
    (f : Laurent) (hf : act f c = 0) : act f x = 0 := by
  classical
  funext z
  let D := f.coeff.support.image (fun h : Lattice => z + h)
  obtain ⟨u, hu⟩ := hx D
  have heq (h : Lattice) (hh : h ∈ f.coeff.support) : x (z + h) = c (z + h + u) := by
    have hp := congrFun hu (⟨z + h, Finset.mem_image.mpr ⟨h, hh, rfl⟩⟩ : D)
    simpa only [patternAt, add_zero] using hp.symm
  have hv := congrFun hf (z + u)
  rw [act_apply] at hv ⊢
  change f.coeff.sum (fun h r => r * x (z + h)) = 0
  calc
    _ = f.coeff.sum (fun h r => r * c (z + u + h)) := by
      apply Finset.sum_congr rfl
      intro h hh
      dsimp only
      rw [heq h hh, add_right_comm z h u]
    _ = 0 := hv

noncomputable def differenceProduct (hs : List Lattice) : Laurent :=
  (hs.map (fun h => monomial h - 1)).prod

@[simp] theorem differenceProduct_nil : differenceProduct [] = 1 := rfl

@[simp] theorem differenceProduct_cons (h : Lattice) (hs : List Lattice) :
    differenceProduct (h :: hs) = (monomial h - 1) * differenceProduct hs := rfl

@[simp] theorem act_differenceProduct_cons (h : Lattice) (hs : List Lattice)
    (d : Configuration ℚ) :
    act (differenceProduct (h :: hs)) d = difference h (act (differenceProduct hs) d) := by
  rw [differenceProduct_cons, act_mul, act_difference]

theorem ZeroBelow.act_differenceProduct {ν : ℝ × ℝ} {d : Configuration ℚ}
    (hd : ZeroBelow ν d) (hs : List Lattice) : ZeroBelow ν (act (differenceProduct hs) d) := by
  induction hs with
  | nil => simpa using hd
  | cons h hs ih => rw [act_differenceProduct_cons]; exact ih.difference h

theorem cancel_transverse_factors {ν : ℝ × ℝ} (hs : List Lattice)
    (d : Configuration ℚ) (hd : ZeroBelow ν d)
    (hprod : act (differenceProduct hs) d = 0) :
    act (differenceProduct (hs.filter (fun h => normalHom ν h = 0))) d = 0 := by
  classical
  induction hs generalizing d with
  | nil => simpa using hprod
  | cons h hs ih =>
    rw [act_differenceProduct_cons] at hprod
    by_cases htangent : normalHom ν h = 0
    · simp only [List.filter_cons, htangent, decide_true, ite_true, act_differenceProduct_cons]
      rw [← act_difference_comm]
      apply ih (difference h d) (hd.difference h)
      rwa [act_difference_comm]
    · simp only [List.filter_cons, htangent, decide_false]
      exact ih d hd (zero_of_zeroBelow_difference (hd.act_differenceProduct hs) h htangent hprod)

theorem normal_in_basis (ν : ℝ × ℝ) (e : Lattice ≃+ Lattice) (z : Lattice) :
    normalHom ν (e z) = (z.1 : ℝ) * normalHom ν (e (1, 0)) +
      (z.2 : ℝ) * normalHom ν (e (0, 1)) := by
  rw [lattice_addEquiv_coordinates, map_add, map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul]

theorem exists_oriented_tangent_basis (ν : ℝ × ℝ) (hν : ν ≠ 0)
    (h : Lattice) (hh : h ≠ 0) (htangent : normalHom ν h = 0) :
    ∃ e : Lattice ≃+ Lattice, normalHom ν (e (1, 0)) = 0 ∧
      0 < normalHom ν (e (0, 1)) := by
  obtain ⟨q, hq, e, he⟩ := exists_lattice_basis_for_nonzero h hh
  have hcol₁ : normalHom ν (e (1, 0)) = 0 := by
    have hnormal : normalHom ν (e ((q : ℤ), 0)) = 0 := he ▸ htangent
    rw [normal_in_basis] at hnormal
    simp only [Int.cast_natCast, Int.cast_zero, zero_mul, add_zero] at hnormal
    exact (mul_eq_zero.mp hnormal).resolve_left (by exact_mod_cast (Nat.ne_of_gt hq))
  have hcol₂ : normalHom ν (e (0, 1)) ≠ 0 := by
    intro hz
    have hall (z : Lattice) : normalHom ν z = 0 := by
      have h := normal_in_basis ν e (e.symm z)
      simpa only [e.apply_symm_apply, hcol₁, hz, mul_zero, add_zero] using h
    have hν₁ : ν.1 = 0 := by simpa [normalHom] using hall (1, 0)
    have hν₂ : ν.2 = 0 := by simpa [normalHom] using hall (0, 1)
    exact hν (Prod.ext hν₁ hν₂)
  rcases lt_or_gt_of_ne hcol₂ with hneg | hpos
  · let flip : Lattice ≃+ Lattice :=
      AddEquiv.prodCongr (AddEquiv.refl ℤ) (AddEquiv.neg ℤ)
    refine ⟨flip.trans e, ?_, ?_⟩
    · exact hcol₁
    · change 0 < normalHom ν (e (0, -1))
      rw [normal_in_basis]
      simpa only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, zero_add,
        neg_one_mul, neg_pos] using hneg
  · exact ⟨e, hcol₁, hpos⟩

theorem tangent_coordinate_zero (ν : ℝ × ℝ) (e : Lattice ≃+ Lattice)
    (hcol₁ : normalHom ν (e (1, 0)) = 0) (hcol₂ : 0 < normalHom ν (e (0, 1)))
    (h : Lattice) (htangent : normalHom ν h = 0) : (e.symm h).2 = 0 := by
  have hnormal := normal_in_basis ν e (e.symm h)
  rw [e.apply_symm_apply, htangent, hcol₁, mul_zero, zero_add] at hnormal
  have hz : ((e.symm h).2 : ℝ) = 0 :=
    (mul_eq_zero.mp hnormal.symm).resolve_right (ne_of_gt hcol₂)
  exact_mod_cast hz

theorem iterate_difference_eq_zero_of_common_multiple (hs : List Lattice) (H : Lattice)
    (hcommon : ∀ h ∈ hs, ∃ k : ℤ, H = k • h) (d : Configuration ℚ)
    (hprod : act (differenceProduct hs) d = 0) :
    (difference H)^[hs.length] d = 0 := by
  induction hs generalizing d with
  | nil => simpa using hprod
  | cons h hs ih =>
    have htail : act (differenceProduct hs) (difference H d) = 0 := by
      rw [act_difference_comm]
      apply (difference_eq_zero_iff H _).mpr
      obtain ⟨k, hk⟩ := hcommon h (by simp)
      rw [hk]
      apply IsPeriod.zsmul
      apply (difference_eq_zero_iff h _).mp
      simpa only [act_differenceProduct_cons] using hprod
    have hpow := ih (fun v hv => hcommon v (by simp [hv])) (difference H d) htail
    simpa only [List.length_cons, Function.iterate_succ_apply] using hpow

theorem exists_common_multiple_on_basis_line (e : Lattice ≃+ Lattice) (hs : List Lattice)
    (hnonzero : ∀ h ∈ hs, h ≠ 0) (hline : ∀ h ∈ hs, (e.symm h).2 = 0) :
    ∃ K : ℤ, K ≠ 0 ∧ ∀ h ∈ hs, ∃ k : ℤ, e (K, 0) = k • h := by
  let coord : Lattice → ℤ := fun h => (e.symm h).1
  have hcoord : ∀ h ∈ hs, coord h ≠ 0 := by
    intro h hh hz
    have hezero : e.symm h = 0 := Prod.ext hz (hline h hh)
    apply hnonzero h hh
    have heq := congrArg e hezero
    simpa only [e.apply_symm_apply, map_zero] using heq
  let K := (hs.map coord).prod
  have hK : K ≠ 0 := by
    dsimp [K]
    induction hs with
    | nil => simp
    | cons h hs ih =>
      simp only [List.map_cons, List.prod_cons]
      apply mul_ne_zero (hcoord h (by simp))
      exact ih (fun v hv => hnonzero v (by simp [hv]))
        (fun v hv => hline v (by simp [hv])) (fun v hv => hcoord v (by simp [hv]))
  refine ⟨K, hK, ?_⟩
  intro h hh
  have hdiv : coord h ∣ K := List.dvd_prod (List.mem_map.mpr ⟨h, hh, rfl⟩)
  obtain ⟨k, hk⟩ := hdiv
  refine ⟨k, ?_⟩
  calc
    e (K, 0) = e (k • e.symm h) := by
      congr 1
      apply Prod.ext
      · change K = k * (e.symm h).1
        simpa only [coord, mul_comm] using hk
      · change 0 = k * (e.symm h).2
        rw [hline h hh, mul_zero]
    _ = k • h := by rw [map_zsmul, e.apply_symm_apply]

theorem periodic_of_tangential_product (e : Lattice ≃+ Lattice) (hs : List Lattice)
    (hne : hs ≠ []) (hnonzero : ∀ h ∈ hs, h ≠ 0)
    (hline : ∀ h ∈ hs, (e.symm h).2 = 0) (d : Configuration ℚ) (hd : FiniteRange d)
    (hprod : act (differenceProduct hs) d = 0) :
    ∃ q : ℕ, 0 < q ∧ IsPeriod d (e ((q : ℤ), 0)) := by
  obtain ⟨K, hK, hcommon⟩ := exists_common_multiple_on_basis_line e hs hnonzero hline
  have hpower := iterate_difference_eq_zero_of_common_multiple hs (e (K, 0)) hcommon d hprod
  have hperiod : IsPeriod d (e (K, 0)) := (difference_eq_zero_iff _ _).mp
    (difference_eq_zero_of_iterate d hd (e (K, 0)) hs.length (List.length_pos_iff.mpr hne) hpower)
  refine ⟨K.natAbs, Int.natAbs_pos.mpr hK, ?_⟩
  rw [Int.natCast_natAbs]
  rcases lt_or_gt_of_ne hK with hneg | hpos
  · rw [abs_of_neg hneg]
    have he : e (-K, 0) = -(e (K, 0)) := by simpa using e.map_neg (K, 0)
    rw [he]
    exact hperiod.neg
  · rwa [abs_of_pos hpos]

theorem exists_tangent_period_of_nonzero_annihilator (d : Configuration ℚ)
    (hd : FiniteRange d) (hdne : d ≠ 0) (ν : ℝ × ℝ) (hν : ν ≠ 0)
    (hbelow : ∀ z : Lattice, normalHom ν z < 0 → d z = 0)
    (f : Laurent) (hf : f ≠ 0) (hann : act f d = 0) :
    ∃ e : Lattice ≃+ Lattice, ∃ q : ℕ, 0 < q ∧
      normalHom ν (e (1, 0)) = 0 ∧ 0 < normalHom ν (e (0, 1)) ∧
      IsPeriod d (e ((q : ℤ), 0)) := by
  classical
  obtain ⟨hs, _hhs, hdirs, hprod⟩ :=
    exists_product_differences_of_annihilator hd hdne hf hann
  have hdV : ZeroBelow ν d := ⟨0, hbelow⟩
  let tangents := hs.filter (fun h => normalHom ν h = 0)
  have htprod : act (differenceProduct tangents) d = 0 :=
    cancel_transverse_factors hs d hdV hprod
  have htne : tangents ≠ [] := by
    intro h
    rw [h, differenceProduct_nil, act_one] at htprod
    exact hdne htprod
  have htnonzero : ∀ h ∈ tangents, h ≠ 0 := by
    intro h hh
    exact hdirs h (List.mem_filter.mp hh).1
  have httangent : ∀ h ∈ tangents, normalHom ν h = 0 := by
    intro h hh
    exact of_decide_eq_true (List.mem_filter.mp hh).2
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil tangents htne
  obtain ⟨e, he₁, he₂⟩ := exists_oriented_tangent_basis ν hν h (htnonzero h hh) (httangent h hh)
  have hline : ∀ h ∈ tangents, (e.symm h).2 = 0 := by
    intro h hh
    exact tangent_coordinate_zero ν e he₁ he₂ h (httangent h hh)
  obtain ⟨q, hq, hperiod⟩ := periodic_of_tangential_product e tangents htne htnonzero hline
    d hd htprod
  exact ⟨e, q, hq, he₁, he₂, hperiod⟩

theorem periodic_difference_of_nonzero_annihilator (c : Configuration ℚ)
    (hc : FiniteRange c) (hn : ¬ Periodic c) (f : Laurent) (hf : f ≠ 0)
    (hann : act f c = 0) :
    ∃ x y : Configuration ℚ, ∃ e : Lattice ≃+ Lattice, ∃ q : ℕ,
      FiniteRange x ∧ FiniteRange y ∧
      (∀ D : Finset Lattice, patternAt x D 0 ∈ patterns c D) ∧
      (∀ D : Finset Lattice, patternAt y D 0 ∈ patterns c D) ∧
      x - y ≠ 0 ∧ 0 < q ∧ IsPeriod (x - y) (e ((q : ℤ), 0)) ∧
      ∀ b : ℤ, b < 0 → ∀ a : ℤ, (x - y) (e (a, b)) = 0 := by
  obtain ⟨x, y, ν, hxfin, hyfin, hν, hzero, hxlang, hylang, hhalf⟩ :=
    halfPlane_pair_of_finiteRange_not_periodic c hc hn
  have hdne : x - y ≠ 0 := by
    intro h
    exact hzero (sub_eq_zero.mp (congrFun h 0))
  have hdhalf : ∀ z : Lattice, normalHom ν z < 0 → (x - y) z = 0 := by
    intro z hz
    exact sub_eq_zero.mpr (hhalf z hz)
  have hνne : ν ≠ 0 := by
    intro hz
    simp [hz] at hν
  have hdann : act f (x - y) = 0 := by
    rw [act_config_sub, act_eq_zero_of_origin_language c x hxlang f hann,
      act_eq_zero_of_origin_language c y hylang f hann, sub_self]
  obtain ⟨e, q, hq, he₁, he₂, hperiod⟩ :=
    exists_tangent_period_of_nonzero_annihilator (x - y) (hxfin.sub hyfin)
      hdne ν hνne hdhalf f hf hdann
  refine ⟨x, y, e, q, hxfin, hyfin, hxlang, hylang, hdne, hq, hperiod, ?_⟩
  intro b hb a
  apply hdhalf
  rw [normal_in_basis, he₁, mul_zero, zero_add]
  exact mul_neg_of_neg_of_pos (by exact_mod_cast hb) he₂

end Nivat.Dynamics

end

section

namespace Nivat.TwoFactors

theorem periodic_of_deterministic_successor_bounded {A : Type*} (s : ℤ → A)
    (hs : (Set.range s).Finite)
    (hdet : ∀ i j : ℤ, s i = s j → s (i + 1) = s (j + 1)) :
    ∃ p : ℕ, 0 < p ∧ p ≤ (Set.range s).ncard ∧ Function.Periodic s (p : ℤ) := by
  classical
  let : Fintype (Set.range s) := hs.fintype
  let t : ℤ → Set.range s := fun i => ⟨s i, i, rfl⟩
  let next : Set.range s → Set.range s := fun a => t (a.property.choose + 1)
  have hnext (i : ℤ) : next (t i) = t (i + 1) := by
    apply Subtype.ext
    exact hdet _ _ (t i).property.choose_spec
  have hsurj : Function.Surjective next := by
    rintro ⟨a, i, rfl⟩
    refine ⟨t (i - 1), ?_⟩
    simpa only [sub_add_cancel] using hnext (i - 1)
  have hinj : Function.Injective next := Finite.injective_iff_surjective.mpr hsurj
  have hprev (i j : ℤ) (h : t i = t j) : t (i - 1) = t (j - 1) := by
    apply hinj
    simpa only [hnext, sub_add_cancel] using h
  have hiter (n : ℕ) (i : ℤ) : next^[n] (t i) = t (i + (n : ℤ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, hnext]
      congr 1
      push_cast
      ring
  let p := Function.minimalPeriod next (t 0)
  have hp : 0 < p :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts (t 0))
  have hzero : t (p : ℤ) = t 0 := by
    simpa only [hiter, zero_add] using
      (Function.isPeriodicPt_minimalPeriod next (t 0)).eq
  have hperiod (i : ℤ) : t (i + (p : ℤ)) = t i := by
    induction i using Int.induction_on with
    | zero => simpa using hzero
    | succ i hi =>
      simpa only [hnext, add_right_comm _ (1 : ℤ)] using congrArg next hi
    | pred i hi =>
      simpa only [sub_eq_add_neg, add_right_comm _ (-(1 : ℤ))] using hprev _ _ hi
  refine ⟨p, hp, ?_, fun i => congrArg Subtype.val (hperiod i)⟩
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using
    (Function.minimalPeriod_le_card (f := next) (x := t 0))

theorem periodic_of_deterministic_successor {A : Type*} (s : ℤ → A)
    (hs : (Set.range s).Finite)
    (hdet : ∀ i j : ℤ, s i = s j → s (i + 1) = s (j + 1)) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic s (p : ℤ) := by
  obtain ⟨p, hp, _, hper⟩ := periodic_of_deterministic_successor_bounded s hs hdet
  exact ⟨p, hp, hper⟩

theorem periodic_of_deterministic_predecessor_bounded {A : Type*} (s : ℤ → A)
    (hs : (Set.range s).Finite)
    (hdet : ∀ i j : ℤ, s i = s j → s (i - 1) = s (j - 1)) :
    ∃ p : ℕ, 0 < p ∧ p ≤ (Set.range s).ncard ∧ Function.Periodic s (p : ℤ) := by
  have hrange : Set.range (fun i : ℤ => s (-i)) = Set.range s := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨-i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨-i, by simp⟩
  have hrev : ∀ i j : ℤ, s (-i) = s (-j) → s (-(i + 1)) = s (-(j + 1)) := by
    intro i j h
    simpa only [neg_add, sub_eq_add_neg] using hdet (-i) (-j) h
  obtain ⟨p, hp, hb, hper⟩ := periodic_of_deterministic_successor_bounded
    (fun i : ℤ => s (-i)) (hrange ▸ hs) hrev
  refine ⟨p, hp, hrange ▸ hb, ?_⟩
  intro i
  convert (hper (-i - (p : ℤ))).symm using 1 <;> congr 1 <;> ring

theorem periodic_of_deterministic_predecessor {A : Type*} (s : ℤ → A)
    (hs : (Set.range s).Finite)
    (hdet : ∀ i j : ℤ, s i = s j → s (i - 1) = s (j - 1)) :
    ∃ p : ℕ, 0 < p ∧ Function.Periodic s (p : ℤ) := by
  obtain ⟨p, hp, _, hper⟩ := periodic_of_deterministic_predecessor_bounded s hs hdet
  exact ⟨p, hp, hper⟩

theorem periodic_eq_of_emod_eq {F : Type*} (f : ℤ → F) (p : ℤ)
    (hf : Function.Periodic f p) {i j : ℤ} (h : i % p = j % p) : f i = f j := by
  have hrem (z : ℤ) : f (z % p) = f z := by
    calc
      f (z % p) = f (z % p + z / p * p) := (hf.int_mul (z / p) (z % p)).symm
      _ = f z := congrArg f (Int.emod_add_ediv_mul z p)
  exact (hrem i).symm.trans ((congrArg f h).trans (hrem j))

theorem periodic_of_periodic_forcing {A F : Type*} (a : ℤ → A) (f : ℤ → F)
    (ha : (Set.range a).Finite) (p k : ℕ) (hp : 0 < p)
    (hf : Function.Periodic f (p : ℤ))
    (hrule : ∀ i j : ℤ, f i = f j →
      (∀ r : Fin k, a (i + (r : ℕ)) = a (j + (r : ℕ))) →
      a (i + k) = a (j + k)) :
    ∃ q : ℕ, 0 < q ∧ Function.Periodic a (q : ℤ) := by
  classical
  let : Fintype (Set.range a) := ha.fintype
  let : Fintype (Set.Ico (0 : ℤ) (p : ℤ)) := (Set.finite_Ico _ _).fintype
  have hpz : (0 : ℤ) < p := by exact_mod_cast hp
  let phase : ℤ → Set.Ico (0 : ℤ) (p : ℤ) := fun i =>
    ⟨i % (p : ℤ), Int.emod_nonneg i (by omega), Int.emod_lt_of_pos i hpz⟩
  let state : ℤ → (Set.Ico (0 : ℤ) (p : ℤ)) × (Fin (k + 1) → Set.range a) :=
    fun i => (phase i, fun r => ⟨a (i + (r : ℕ)), i + (r : ℕ), rfl⟩)
  have hdet : ∀ i j : ℤ, state i = state j → state (i + 1) = state (j + 1) := by
    intro i j hij
    have hmod : i % (p : ℤ) = j % (p : ℤ) :=
      congrArg (fun s => s.1.val) hij
    have hnextmod : (i + 1) % (p : ℤ) = (j + 1) % (p : ℤ) := by
      rw [Int.add_emod i 1, Int.add_emod j 1, hmod]
    have hletters (r : Fin (k + 1)) : a (i + (r : ℕ)) = a (j + (r : ℕ)) :=
      congrArg (fun s => (s.2 r).val) hij
    have hnextletters (r : Fin k) : a (i + 1 + (r : ℕ)) = a (j + 1 + (r : ℕ)) := by
      convert hletters ⟨(r : ℕ) + 1, by omega⟩ using 1 <;> push_cast <;> congr 1 <;> ring
    apply Prod.ext
    · exact Subtype.ext hnextmod
    · funext r
      apply Subtype.ext
      change a (i + 1 + (r : ℕ)) = a (j + 1 + (r : ℕ))
      by_cases hr : (r : ℕ) < k
      · exact hnextletters ⟨r, hr⟩
      · have heq : (r : ℕ) = k := by omega
        simpa only [heq] using hrule (i + 1) (j + 1)
          (periodic_eq_of_emod_eq f (p : ℤ) hf hnextmod) hnextletters
  obtain ⟨q, hq, hper⟩ := periodic_of_deterministic_successor state (Set.toFinite (Set.range state)) hdet
  refine ⟨q, hq, fun i => ?_⟩
  have h := congrArg (fun s => (s.2 (0 : Fin (k + 1))).val) (hper i)
  simpa only [state, Fin.val_zero, Nat.cast_zero, add_zero] using h

def word {A : Type*} (a : ℤ → A) (k : ℕ) (i : ℤ) : Fin k → A :=
  fun r => a (i + (r : ℕ))

noncomputable def wordComplexity {A : Type*} (a : ℤ → A) (k : ℕ) : ℕ :=
  (Set.range (word a k)).ncard

theorem finite_word_range {A : Type*} (a : ℤ → A) (ha : (Set.range a).Finite) (k : ℕ) :
    (Set.range (word a k)).Finite := by
  refine (Set.Finite.pi' (fun _ : Fin k => ha)).subset ?_
  rintro _ ⟨i, rfl⟩ r
  exact ⟨i + (r : ℕ), rfl⟩

@[simp] theorem wordComplexity_zero {A : Type*} (a : ℤ → A) : wordComplexity a 0 = 1 := by
  have hrange : Set.range (word a 0) = {word a 0 0} := by
    ext b
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      exact Subsingleton.elim _ _
    · rintro rfl
      exact ⟨0, rfl⟩
  simp only [wordComplexity, hrange, Set.ncard_singleton]

theorem word_restriction_image {A : Type*} (a : ℤ → A) {m n : ℕ} (hmn : m ≤ n) :
    (fun b : Fin n → A => fun r : Fin m => b ⟨r, lt_of_lt_of_le r.isLt hmn⟩) ''
      Set.range (word a n) = Set.range (word a m) := by
  ext b
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨word a n i, ⟨i, rfl⟩, rfl⟩

theorem wordComplexity_mono {A : Type*} (a : ℤ → A) (ha : (Set.range a).Finite) :
    Monotone (wordComplexity a) := by
  intro m n hmn
  unfold wordComplexity
  rw [← word_restriction_image a hmn]
  exact Set.ncard_image_le (finite_word_range a ha n)

theorem exists_wordComplexity_plateau {A : Type*} (a : ℤ → A)
    (ha : (Set.range a).Finite) (k : ℕ) (_hk : 0 < k) (hbound : wordComplexity a k ≤ k) :
    ∃ j < k, wordComplexity a (j + 1) = wordComplexity a j := by
  by_contra! hnone
  have hstrict (j : ℕ) (hj : j < k) : wordComplexity a j < wordComplexity a (j + 1) := by
    exact lt_of_le_of_ne (wordComplexity_mono a ha (by omega)) (Ne.symm (hnone j hj))
  have hlower : ∀ j ≤ k, j + 1 ≤ wordComplexity a j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hnext := hstrict j (by omega)
      omega
  have := hlower k le_rfl
  omega

theorem word_extension_unique_of_complexity_eq {A : Type*} (a : ℤ → A)
    (ha : (Set.range a).Finite) (k : ℕ)
    (heq : wordComplexity a (k + 1) = wordComplexity a k) :
    ∀ i j : ℤ, word a k i = word a k j → word a (k + 1) i = word a (k + 1) j := by
  let restrict : (Fin (k + 1) → A) → (Fin k → A) :=
    fun b r => b ⟨r, by omega⟩
  have himage : restrict '' Set.range (word a (k + 1)) = Set.range (word a k) :=
    word_restriction_image a (by omega)
  have hinj : Set.InjOn restrict (Set.range (word a (k + 1))) :=
    Set.injOn_of_ncard_image_eq (by rw [himage]; exact heq.symm)
      (finite_word_range a ha (k + 1))
  intro i j hij
  exact hinj ⟨i, rfl⟩ ⟨j, rfl⟩ hij

theorem morse_hedlund {A : Type*} (a : ℤ → A) (ha : (Set.range a).Finite)
    (k : ℕ) (hk : 0 < k) (hbound : wordComplexity a k ≤ k) :
    ∃ p : ℕ, 0 < p ∧ p ≤ k ∧ Function.Periodic a (p : ℤ) := by
  obtain ⟨j, hj, heq⟩ := exists_wordComplexity_plateau a ha k hk hbound
  have hdet : ∀ i l : ℤ, word a (j + 1) i = word a (j + 1) l →
      word a (j + 1) (i + 1) = word a (j + 1) (l + 1) := by
    intro i l hil
    apply word_extension_unique_of_complexity_eq a ha j heq
    funext r
    have h := congrFun hil (⟨(r : ℕ) + 1, by omega⟩ : Fin (j + 1))
    change a (i + 1 + (r : ℕ)) = a (l + 1 + (r : ℕ))
    dsimp only [word] at h
    convert h using 1 <;> push_cast <;> congr 1 <;> ring
  obtain ⟨p, hp, hb, hper⟩ := periodic_of_deterministic_successor_bounded
    (word a (j + 1)) (finite_word_range a ha (j + 1)) hdet
  refine ⟨p, hp, hb.trans ((wordComplexity_mono a ha (by omega)).trans hbound), ?_⟩
  intro i
  have h := congrFun (hper i) (0 : Fin (j + 1))
  simpa only [word, Fin.val_zero, Nat.cast_zero, add_zero] using h

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

def RowPeriodic {A : Type*} (x : ℤ × ℤ → A) (j : ℤ) : Prop :=
  ∃ p : ℕ, 0 < p ∧ Function.Periodic (fun i : ℤ => x (i, j)) (p : ℤ)

def BoundaryRule {A : Type*} (x : ℤ × ℤ → A) (C : Finset (ℤ × ℤ)) (k : ℕ) : Prop :=
  ∀ z z' : ℤ × ℤ,
    (∀ u ∈ C, x (u + z) = x (u + z')) →
    (∀ r : Fin k, x (z + (((r : ℕ) : ℤ), 0)) = x (z' + (((r : ℕ) : ℤ), 0))) →
    x (z + ((k : ℤ), 0)) = x (z' + ((k : ℤ), 0))

theorem common_period_of_finite {A ι : Type*} (s : Finset ι) (f : ι → ℤ → A)
    (h : ∀ i ∈ s, ∃ p : ℕ, 0 < p ∧ Function.Periodic (f i) (p : ℤ)) :
    ∃ p : ℕ, 0 < p ∧ ∀ i ∈ s, Function.Periodic (f i) (p : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by omega, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp, hpi⟩ := h i (by simp)
    obtain ⟨q, hq, hqs⟩ := ih (fun j hj => h j (by simp [hj]))
    refine ⟨p * q, Nat.mul_pos hp hq, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa [Nat.cast_mul, mul_comm] using hpi.nat_mul q
    · simpa [Nat.cast_mul] using (hqs j hj).nat_mul p

theorem eq_const_of_periodic_of_strip {A : Type*} (d : ℤ × ℤ → A)
    (a M b : ℤ) (hM : 0 < M) (ht : Function.Periodic d (a, M)) (s : A)
    (hz : ∀ i j : ℤ, b ≤ j → j < b + M → d (i, j) = s) :
    ∀ z, d z = s := by
  intro z
  let n : ℤ := (z.2 - b) / M
  let w : ℤ × ℤ := z - n • (a, M)
  have hw : w.2 = b + (z.2 - b) % M := by
    dsimp [w, n]
    have he := Int.emod_add_mul_ediv (z.2 - b) M
    nlinarith
  have hlo : b ≤ w.2 := by
    rw [hw]
    have := Int.emod_nonneg (z.2 - b) (ne_of_gt hM)
    omega
  have hhi : w.2 < b + M := by
    rw [hw]
    have := Int.emod_lt_of_pos (z.2 - b) hM
    omega
  calc
    d z = d w := (ht.sub_zsmul_eq n).symm
    _ = s := hz w.1 w.2 hlo hhi

theorem propagate_rows_downward (P : ℤ → Prop) (H : ℕ)
    (hinit : ∀ j : ℤ, 1 ≤ j → j ≤ H → P j)
    (hstep : ∀ j : ℤ, (∀ r : ℤ, 1 ≤ r → r ≤ H → P (j + r)) → P j) :
    ∀ n : ℕ, ∀ j : ℤ, -(n : ℤ) < j → j ≤ H → P j := by
  intro n
  induction n with
  | zero =>
    intro j hj hH
    apply hinit j (by omega) hH
  | succ n ih =>
    intro j hj hH
    by_cases hj' : -(n : ℤ) < j
    · exact ih j hj' hH
    · have heq : j = -(n : ℤ) := by omega
      apply hstep j
      intro r hr hrH
      apply ih (j + r) <;> omega

theorem interior_forcing_periodic {A : Type*} (x : ℤ × ℤ → A)
    (C : Finset (ℤ × ℤ)) (j : ℤ)
    (hrows : ∀ u ∈ C, RowPeriodic x (j + u.2)) :
    ∃ p : ℕ, 0 < p ∧
      Function.Periodic (fun i : ℤ => fun u : C => x (u.val + (i, j))) (p : ℤ) := by
  obtain ⟨p, hp, hper⟩ := common_period_of_finite C
    (fun u i => x (u + (i, j))) (by
      intro u hu
      obtain ⟨p, hp, hrow⟩ := hrows u hu
      refine ⟨p, hp, ?_⟩
      rcases u with ⟨a, b⟩
      simpa [Prod.mk_add_mk, add_comm] using hrow.add_const a)
  refine ⟨p, hp, ?_⟩
  intro i
  funext u
  exact hper u.val u.property i

theorem rowPeriodic_of_boundaryRule {A : Type*} (x : ℤ × ℤ → A)
    (hx : (Set.range x).Finite) (C : Finset (ℤ × ℤ)) (k : ℕ)
    (hrule : BoundaryRule x C k) (j : ℤ)
    (hrows : ∀ u ∈ C, RowPeriodic x (j + u.2)) : RowPeriodic x j := by
  obtain ⟨p, hp, hf⟩ := interior_forcing_periodic x C j hrows
  let a : ℤ → A := fun i => x (i, j)
  let f : ℤ → (C → A) := fun i u => x (u.val + (i, j))
  have ha : (Set.range a).Finite := hx.subset (by
    rintro v ⟨i, rfl⟩
    exact ⟨(i, j), rfl⟩)
  apply periodic_of_periodic_forcing a f ha p k hp hf
  intro i l heq hprev
  have hC : ∀ u ∈ C, x (u + (i, j)) = x (u + (l, j)) := by
    intro u hu
    exact congrFun heq ⟨u, hu⟩
  have hmem : ∀ r : Fin k,
      x ((i, j) + (((r : ℕ) : ℤ), 0)) =
        x ((l, j) + (((r : ℕ) : ℤ), 0)) := by
    intro r
    simpa [a, Prod.mk_add_mk] using hprev r
  simpa [a, Prod.mk_add_mk] using hrule (i, j) (l, j) hC hmem

theorem difference_multiple_period {A : Type*} [AddCommGroup A]
    (x : Configuration A) (h t : Lattice)
    (hmix : difference h (difference t x) = 0) (n : ℕ) :
    IsPeriod (difference (n • h) x) t := by
  apply (difference_eq_zero_iff t _).mp
  rw [← difference_comm (n • h) t x]
  apply (difference_eq_zero_iff (n • h) _).mpr
  exact ((difference_eq_zero_iff h _).mp hmix).nsmul n

theorem periodic_of_rows_boundaryRule (x : Configuration ℚ) (hx : FiniteRange x)
    (C : Finset Lattice) (k H : ℕ) (_hH : 0 < H)
    (hC : ∀ u ∈ C, 1 ≤ u.2 ∧ u.2 ≤ H) (hrule : BoundaryRule x C k)
    (q : ℕ) (_hq : 0 < q) (a M : ℤ) (hM : 0 < M)
    (hmix : difference ((q : ℤ), 0) (difference (a, M) x) = 0)
    (hrows : ∀ j : ℤ, 1 ≤ j → j ≤ H → RowPeriodic x j) :
    ∃ L : ℕ, 0 < L ∧ IsPeriod x (((L * q : ℕ) : ℤ), 0) := by
  have hall := propagate_rows_downward (RowPeriodic x) H hrows (by
    intro j hup
    apply rowPeriodic_of_boundaryRule x hx C k hrule j
    intro u hu
    exact hup u.2 (hC u hu).1 (hC u hu).2)
  let b : ℤ := (H : ℤ) - M + 1
  have hband : ∀ j ∈ Finset.Icc b (H : ℤ), RowPeriodic x j := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
    apply hall (M - (H : ℤ)).toNat j _ hhi
    dsimp [b] at hlo
    omega
  obtain ⟨p, hp, hper⟩ := common_period_of_finite (Finset.Icc b (H : ℤ))
    (fun j i => x (i, j)) hband
  refine ⟨p, hp, ?_⟩
  let d := difference (((p * q : ℕ) : ℤ), 0) x
  have ht : Function.Periodic d (a, M) := by
    change IsPeriod d (a, M)
    have h := difference_multiple_period x ((q : ℤ), 0) (a, M) hmix p
    simpa [d, Prod.smul_mk, nsmul_eq_mul, Nat.cast_mul] using h
  have hz : ∀ i j : ℤ, b ≤ j → j < b + M → d (i, j) = 0 := by
    intro i j hlo hhi
    have hj : j ∈ Finset.Icc b (H : ℤ) := by
      apply Finset.mem_Icc.mpr
      dsimp [b] at hhi
      constructor <;> omega
    have hpj := (hper j hj).nat_mul q i
    have heq : x (i + ((p * q : ℕ) : ℤ), j) = x (i, j) := by
      simpa [Nat.cast_mul, mul_comm] using hpj
    simpa [d, difference_apply, Prod.mk_add_mk] using sub_eq_zero.mpr heq
  apply (difference_eq_zero_iff (((p * q : ℕ) : ℤ), 0) x).mp
  funext z
  exact eq_const_of_periodic_of_strip d a M b hM ht 0 hz z

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

def rowPrefix (k : ℕ) : Finset Lattice :=
  (Finset.range k).image (fun i : ℕ => ((i : ℤ), (0 : ℤ)))

@[simp] theorem mem_rowPrefix (z : Lattice) (k : ℕ) :
    z ∈ rowPrefix k ↔ ∃ i < k, z = ((i : ℤ), 0) := by
  simp [rowPrefix, eq_comm]

@[simp] theorem rowPrefix_zero : rowPrefix 0 = ∅ := by simp [rowPrefix]

theorem rowPrefix_mono : Monotone rowPrefix := by
  intro i j hij
  exact Finset.image_subset_image (Finset.range_mono hij)

def prefixWindow (C : Finset Lattice) (k : ℕ) : Finset Lattice := C ∪ rowPrefix k

@[simp] theorem prefixWindow_zero (C : Finset Lattice) : prefixWindow C 0 = C := by
  simp [prefixWindow]

theorem prefixWindow_mono (C : Finset Lattice) : Monotone (prefixWindow C) := by
  intro i j hij
  exact Finset.union_subset_union (by rfl) (rowPrefix_mono hij)

theorem exists_plateau_of_small_increase (p : ℕ → ℕ) (hp : Monotone p)
    (e : ℕ) (hcost : p e < p 0 + e) : ∃ k < e, p (k + 1) = p k := by
  by_contra! hnone
  have hlower : ∀ i ≤ e, p 0 + i ≤ p i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hmono := hp (show i ≤ i + 1 by omega)
      have hne := hnone i (by omega)
      omega
  have := hlower e le_rfl
  omega

theorem boundaryRule_of_small_cost {A : Type*} (c : Configuration A)
    (hc : FiniteRange c) (C : Finset Lattice) (e : ℕ)
    (hcost : complexity c (prefixWindow C e) < complexity c C + e) :
    ∃ k < e, BoundaryRule c C k := by
  obtain ⟨k, hk, heq⟩ := exists_plateau_of_small_increase
    (fun k => complexity c (prefixWindow C k))
    (fun i j hij => complexity_mono hc (prefixWindow_mono C hij)) e
    (by simpa using hcost)
  refine ⟨k, hk, ?_⟩
  intro u v hC hmem
  have hsmall : patternAt c (prefixWindow C k) u = patternAt c (prefixWindow C k) v := by
    funext z
    rcases Finset.mem_union.mp z.2 with hz | hz
    · exact hC z.1 hz
    · obtain ⟨i, hi, hiz⟩ := (mem_rowPrefix z.1 k).mp hz
      simpa [patternAt, hiz, add_comm] using hmem ⟨i, hi⟩
  have hlarge := equal_complexity_unique_extension hc
    (prefixWindow_mono C (show k ≤ k + 1 by omega)) heq.symm hsmall
  have hkSite : ((k : ℤ), (0 : ℤ)) ∈ prefixWindow C (k + 1) := by
    apply Finset.mem_union_right
    exact (mem_rowPrefix _ _).mpr ⟨k, by omega, rfl⟩
  simpa [patternAt, add_comm] using congrFun hlarge ⟨_, hkSite⟩

theorem ambiguous_output_budget {A B : Type*} (f : A → B) {P : Set A}
    (hP : P.Finite) {Q : Set B}
    (hQ : ∀ b ∈ Q, ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ f x = b ∧ f y = b) :
    Q.ncard + (f '' P).ncard ≤ P.ncard := by
  classical
  by_cases hPn : P.Nonempty
  swap
  · have hPe : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hPn
    have hQe : Q = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro b hb
      obtain ⟨x, hx, _⟩ := hQ b hb
      simp [hPe] at hx
    simp [hPe, hQe]
  let : Nonempty A := ⟨hPn.choose⟩
  let R := Function.invFunOn f P '' (f '' P)
  have hR : R ⊆ P := Function.invFunOn_image_image_subset f P
  have hRcard : R.ncard = (f '' P).ncard :=
    (Function.invFunOn_injOn_image f P).ncard_image
  have hQsub : Q ⊆ f '' (P \ R) := by
    intro b hb
    obtain ⟨x, hx, y, hy, hne, hfx, hfy⟩ := hQ b hb
    have hrep : ∀ a ∈ R, f a = b → a = Function.invFunOn f P b := by
      rintro a ⟨d, hd, rfl⟩ heq
      rw [Function.invFunOn_eq hd] at heq
      exact congrArg (Function.invFunOn f P) heq
    by_cases hxR : x ∈ R
    · have hyR : y ∉ R := by
        intro hyR
        exact hne ((hrep x hxR hfx).trans (hrep y hyR hfy).symm)
      exact ⟨y, ⟨hy, hyR⟩, hfy⟩
    · exact ⟨x, ⟨hx, hxR⟩, hfx⟩
  have hcard : Q.ncard ≤ (P \ R).ncard :=
    (Set.ncard_le_ncard hQsub (hP.sdiff.image f)).trans (Set.ncard_image_le hP.sdiff)
  have hsum : (P \ R).ncard + (f '' P).ncard = P.ncard := by
    rw [← hRcard]
    exact Set.ncard_sdiff_add_ncard_of_subset hR hP
  exact (Nat.add_le_add_right hcard _).trans_eq hsum

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

def LatticeConvex (D : Finset Lattice) : Prop :=
  ∃ S : Set (ℚ × ℚ), Convex ℚ S ∧ ∀ z : Lattice, z ∈ D ↔ latticeRatCast z ∈ S

def RowBandSubset (D₀ D : Finset Lattice) : Prop :=
  D ⊆ D₀ ∧ ∀ z ∈ D₀, (∃ u ∈ D, u.2 ≤ z.2) → (∃ v ∈ D, z.2 ≤ v.2) → z ∈ D

theorem RowBandSubset.refl (D : Finset Lattice) : RowBandSubset D D := by
  exact ⟨Finset.Subset.refl _, fun z hz _ _ => hz⟩

theorem RowBandSubset.filter_gt {D₀ D : Finset Lattice} (hD : RowBandSubset D₀ D) (a : ℤ) :
    RowBandSubset D₀ (D.filter (fun z => a < z.2)) := by
  refine ⟨(Finset.filter_subset _ _).trans hD.1, ?_⟩
  intro z hz hu hv
  obtain ⟨u, hu, huz⟩ := hu
  obtain ⟨v, hv, hzv⟩ := hv
  obtain ⟨huD, hau⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvD, _⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hD.2 z hz ⟨u, huD, huz⟩ ⟨v, hvD, hzv⟩, hau.trans_le huz⟩

theorem RowBandSubset.filter_lt {D₀ D : Finset Lattice} (hD : RowBandSubset D₀ D) (b : ℤ) :
    RowBandSubset D₀ (D.filter (fun z => z.2 < b)) := by
  refine ⟨(Finset.filter_subset _ _).trans hD.1, ?_⟩
  intro z hz hu hv
  obtain ⟨u, hu, huz⟩ := hu
  obtain ⟨v, hv, hzv⟩ := hv
  obtain ⟨huD, _⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvD, hvb⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hD.2 z hz ⟨u, huD, huz⟩ ⟨v, hvD, hzv⟩, hzv.trans_lt hvb⟩

theorem exists_minimal_lowcomplex_rowBand {A : Type*} (c : Configuration A)
    (D₀ : Finset Lattice) (hlow : complexity c D₀ ≤ D₀.card) :
    ∃ D : Finset Lattice, RowBandSubset D₀ D ∧ complexity c D ≤ D.card ∧
      ∀ E : Finset Lattice, RowBandSubset D₀ E → complexity c E ≤ E.card → D.card ≤ E.card := by
  classical
  let F := D₀.powerset.filter (fun D => RowBandSubset D₀ D ∧ complexity c D ≤ D.card)
  have hF : F.Nonempty := by
    refine ⟨D₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), ?_⟩⟩
    exact ⟨RowBandSubset.refl D₀, hlow⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image F Finset.card hF
  obtain ⟨_, hband, hlowD⟩ := Finset.mem_filter.mp hD
  refine ⟨D, hband, hlowD, ?_⟩
  intro E hE hlE
  exact hmin E (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE.1, hE, hlE⟩)

theorem convex_horizontal_interval {S : Set (ℚ × ℚ)} (hS : Convex ℚ S)
    {l r t j : ℚ} (hl : (l, j) ∈ S) (hr : (r, j) ∈ S)
    (hlt : l ≤ t) (htr : t ≤ r) : (t, j) ∈ S := by
  have hline : Convex ℚ {v : ℚ | (v, j) ∈ S} := by
    intro x hx y hy a b ha hb hab
    have h := hS hx hy ha hb hab
    simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← add_mul, hab, one_mul, Set.mem_ofPred_eq] using h
  exact hline.ordConnected.out hl hr ⟨hlt, htr⟩

theorem LatticeConvex.row_interval {D : Finset Lattice} (hD : LatticeConvex D)
    {l r t j : ℤ} (hl : (l, j) ∈ D) (hr : (r, j) ∈ D)
    (hlt : l ≤ t) (htr : t ≤ r) : (t, j) ∈ D := by
  obtain ⟨S, hS, hmem⟩ := hD
  apply (hmem _).mpr
  exact convex_horizontal_interval (l := (l : ℚ)) (r := (r : ℚ)) (t := (t : ℚ))
    (j := (j : ℚ)) hS ((hmem (l, j)).mp hl) ((hmem (r, j)).mp hr)
    (by exact_mod_cast hlt) (by exact_mod_cast htr)

theorem LatticeConvex.row_interpolation {D : Finset Lattice} (hD : LatticeConvex D)
    (a b l₀ l₁ : ℤ) (e : ℕ) (he : 0 < e) (hab : a < b)
    (hbottom : ∀ r : ℕ, r < e → (l₀ + (r : ℤ), a) ∈ D)
    (htop : ∀ r : ℕ, r < e → (l₁ + (r : ℤ), b) ∈ D)
    (j : ℤ) (haj : a ≤ j) (hjb : j ≤ b) :
    ∃ l : ℤ, ∀ r : ℕ, r < e - 1 → (l + (r : ℤ), j) ∈ D := by
  obtain ⟨S, hS, hmem⟩ := hD
  let α : ℚ := ((b : ℚ) - j) / ((b : ℚ) - a)
  let β : ℚ := ((j : ℚ) - a) / ((b : ℚ) - a)
  have hden : (0 : ℚ) < (b : ℚ) - a := by exact_mod_cast sub_pos.mpr hab
  have hα : 0 ≤ α := div_nonneg (by exact_mod_cast sub_nonneg.mpr hjb) hden.le
  have hβ : 0 ≤ β := div_nonneg (by exact_mod_cast sub_nonneg.mpr haj) hden.le
  have hsum : α + β = 1 := by dsimp [α, β]; field_simp; ring
  have hheight : α * a + β * b = j := by dsimp [α, β]; field_simp; ring
  let L : ℚ := α * l₀ + β * l₁
  have hleft : (L, (j : ℚ)) ∈ S := by
    have h := hS ((hmem _).mp (hbottom 0 he)) ((hmem _).mp (htop 0 he)) hα hβ hsum
    simpa only [latticeRatCast, Nat.cast_zero, add_zero, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, hheight, L] using h
  have hright : (L + (e - 1 : ℕ), (j : ℚ)) ∈ S := by
    have h := hS ((hmem _).mp (hbottom (e - 1) (by omega)))
      ((hmem _).mp (htop (e - 1) (by omega))) hα hβ hsum
    have hw : α * ((l₀ : ℚ) + (e - 1 : ℕ)) + β * ((l₁ : ℚ) + (e - 1 : ℕ)) =
        L + (e - 1 : ℕ) := by dsimp [L]; nlinarith [hsum]
    simpa only [latticeRatCast, Int.cast_add, Int.cast_natCast, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, hheight, hw] using h
  refine ⟨⌈L⌉, ?_⟩
  intro r hr
  apply (hmem _).mpr
  have hlo := Int.le_ceil L
  have hhi := Int.ceil_lt_add_one L
  have hrq : (r : ℚ) + 1 ≤ (e - 1 : ℕ) := by exact_mod_cast hr
  apply convex_horizontal_interval hS hleft hright <;>
    dsimp only [latticeRatCast] <;> push_cast <;> linarith

theorem latticeConvex_rectangle (m n : ℕ) : LatticeConvex (rectangle m n) := by
  refine ⟨Set.Icc (0 : ℚ) ((m : ℚ) - 1) ×ˢ Set.Icc (0 : ℚ) ((n : ℚ) - 1),
    (convex_Icc _ _).prod (convex_Icc _ _), ?_⟩
  intro z
  simp only [mem_rectangle, latticeRatCast, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨hx0, hxm, hy0, hyn⟩
    have hx : z.1 ≤ (m : ℤ) - 1 := by omega
    have hy : z.2 ≤ (n : ℤ) - 1 := by omega
    exact ⟨⟨by exact_mod_cast hx0, by exact_mod_cast hx⟩,
      ⟨by exact_mod_cast hy0, by exact_mod_cast hy⟩⟩
  · rintro ⟨⟨hx0, hxm⟩, ⟨hy0, hyn⟩⟩
    have hx : z.1 ≤ (m : ℤ) - 1 := by exact_mod_cast hxm
    have hy : z.2 ≤ (n : ℤ) - 1 := by exact_mod_cast hyn
    refine ⟨by exact_mod_cast hx0, by omega, by exact_mod_cast hy0, by omega⟩

theorem LatticeConvex.linear_preimage {D₀ D : Finset Lattice} (hD₀ : LatticeConvex D₀)
    (φ : Lattice → Lattice) (L : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))
    (hcompat : ∀ z, latticeRatCast (φ z) = L (latticeRatCast z))
    (hmem : ∀ z, z ∈ D ↔ φ z ∈ D₀) : LatticeConvex D := by
  obtain ⟨S, hS, hSsites⟩ := hD₀
  refine ⟨L ⁻¹' S, hS.linear_preimage L, ?_⟩
  intro z
  rw [hmem, hSsites, hcompat]
  rfl

def rowSites (D : Finset Lattice) (j : ℤ) : Finset Lattice := D.filter (fun z => z.2 = j)

def rowCoordinates (D : Finset Lattice) (j : ℤ) : Finset ℤ := (rowSites D j).image Prod.fst

@[simp] theorem mem_rowCoordinates (D : Finset Lattice) (j i : ℤ) :
    i ∈ rowCoordinates D j ↔ (i, j) ∈ D := by
  simp only [rowCoordinates, rowSites, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hz, hy⟩, hx⟩
    dsimp at hy hx
    simpa only [hx, hy] using hz
  · intro h
    exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩

theorem card_rowCoordinates (D : Finset Lattice) (j : ℤ) :
    (rowCoordinates D j).card = (rowSites D j).card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy hxy
  apply Prod.ext hxy
  exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm

theorem RowBandSubset.row_interval {D₀ D : Finset Lattice} (hband : RowBandSubset D₀ D)
    (hD₀ : LatticeConvex D₀) {l r t j : ℤ}
    (hl : (l, j) ∈ D) (hr : (r, j) ∈ D) (hlt : l ≤ t) (htr : t ≤ r) :
    (t, j) ∈ D := by
  exact hband.2 (t, j) (hD₀.row_interval (hband.1 hl) (hband.1 hr) hlt htr)
    ⟨(l, j), hl, le_rfl⟩ ⟨(r, j), hr, le_rfl⟩

theorem row_exact_block {D : Finset Lattice} (j : ℤ)
    (hrow : ∀ l r t : ℤ, (l, j) ∈ D → (r, j) ∈ D → l ≤ t → t ≤ r → (t, j) ∈ D)
    (hne : (rowCoordinates D j).Nonempty) :
    ∃ l : ℤ, ∀ i : ℤ, (i, j) ∈ D ↔
      ∃ r : ℕ, r < (rowCoordinates D j).card ∧ i = l + (r : ℤ) := by
  let R := rowCoordinates D j
  let l := R.min' hne
  let u := R.max' hne
  have hl : l ∈ R := Finset.min'_mem _ _
  have hu : u ∈ R := Finset.max'_mem _ _
  have hlu : l ≤ u := Finset.min'_le _ _ hu
  have hR : R = Finset.Icc l u := by
    ext i
    rw [Finset.mem_Icc]
    constructor
    · intro hi
      exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
    · rintro ⟨hli, hiu⟩
      exact (mem_rowCoordinates D j i).mpr (hrow l u i
        ((mem_rowCoordinates D j l).mp hl) ((mem_rowCoordinates D j u).mp hu) hli hiu)
  have hcard : (R.card : ℤ) = u + 1 - l := by
    rw [hR, Int.card_Icc]
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨l, ?_⟩
  intro i
  rw [← mem_rowCoordinates]
  change i ∈ R ↔ _
  rw [hR, Finset.mem_Icc]
  constructor
  · rintro ⟨hli, hiu⟩
    have hir : ((i - l).toNat : ℤ) = i - l := Int.toNat_of_nonneg (by omega)
    refine ⟨(i - l).toNat, ?_, by omega⟩
    change (i - l).toNat < R.card
    omega
  · rintro ⟨r, hr, rfl⟩
    change r < R.card at hr
    constructor <;> omega

theorem small_cost_of_minimal_rowBand_endpoint {A : Type*} (c : Configuration A)
    {D₀ D : Finset Lattice} (hband : RowBandSubset D₀ D)
    (hlow : complexity c D ≤ D.card)
    (hmin : ∀ E : Finset Lattice, RowBandSubset D₀ E → complexity c E ≤ E.card → D.card ≤ E.card)
    (a : ℤ) (hend : (∀ z ∈ D, a ≤ z.2) ∨ (∀ z ∈ D, z.2 ≤ a))
    (hne : ∃ z ∈ D, z.2 = a) :
    complexity c D < complexity c (D.filter (fun z => z.2 ≠ a)) + (rowSites D a).card := by
  let C := D.filter (fun z => z.2 ≠ a)
  have hCband : RowBandSubset D₀ C := by
    rcases hend with hlo | hhi
    · have hC : C = D.filter (fun z => a < z.2) := by
        apply Finset.filter_congr
        intro z hz
        have := hlo z hz
        omega
      rw [hC]
      exact hband.filter_gt a
    · have hC : C = D.filter (fun z => z.2 < a) := by
        apply Finset.filter_congr
        intro z hz
        have := hhi z hz
        omega
      rw [hC]
      exact hband.filter_lt a
  have hlt : C.card < D.card := by
    apply Finset.card_lt_card
    apply Finset.filter_ssubset.mpr
    obtain ⟨z, hz, hza⟩ := hne
    exact ⟨z, hz, by simpa using hza⟩
  have hpositive : C.card < complexity c C := by
    by_contra! hc
    have := hmin C hCband hc
    omega
  have hcards : (rowSites D a).card + C.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (p := fun z => z.2 = a)
  change complexity c D < complexity c C + (rowSites D a).card
  omega

structure ShapeWindow {A : Type*} (c : Configuration A) (D₀ : Finset Lattice) where

  D : Finset Lattice

  C : Finset Lattice

  lo : ℤ

  hi : ℤ

  edge : ℤ

  start : ℤ

  e : ℕ

  band : RowBandSubset D₀ D

  ordered : lo ≤ hi

  bounds : ∀ z ∈ D, lo ≤ z.2 ∧ z.2 ≤ hi

  edge_side : edge = lo ∨ edge = hi

  positive : 0 < e

  edge_exact : ∀ i : ℤ, (i, edge) ∈ D ↔ ∃ r : ℕ, r < e ∧ i = start + (r : ℤ)

  edge_card : (rowSites D edge).card = e

  interior_eq : C = D.filter (fun z => z.2 ≠ edge)

  low_complexity : complexity c D ≤ D.card

  small_cost : complexity c D < complexity c C + e

  row_blocks : ∀ j : ℤ, lo ≤ j → j ≤ hi →
    ∃ l : ℤ, ∀ r : ℕ, r < e - 1 → (l + (r : ℤ), j) ∈ D

theorem exists_shapeWindow {A : Type*} (c : Configuration A) (hc : FiniteRange c)
    (D₀ : Finset Lattice) (hconv : LatticeConvex D₀)
    (hlow₀ : complexity c D₀ ≤ D₀.card) : Nonempty (ShapeWindow c D₀) := by
  obtain ⟨D, hband, hlow, hmin⟩ := exists_minimal_lowcomplex_rowBand c D₀ hlow₀
  have hD : D.Nonempty := Finset.card_pos.mp ((complexity_pos hc D).trans_le hlow)
  obtain ⟨z₀, hz₀, hlo⟩ := Finset.exists_min_image D Prod.snd hD
  obtain ⟨z₁, hz₁, hhi⟩ := Finset.exists_max_image D Prod.snd hD
  have hord : z₀.2 ≤ z₁.2 := hlo z₁ hz₁
  have hR₀ : (rowCoordinates D z₀.2).Nonempty :=
    ⟨z₀.1, (mem_rowCoordinates _ _ _).mpr hz₀⟩
  have hR₁ : (rowCoordinates D z₁.2).Nonempty :=
    ⟨z₁.1, (mem_rowCoordinates _ _ _).mpr hz₁⟩
  obtain ⟨l₀, hex₀⟩ := row_exact_block z₀.2
    (fun _ _ _ hl hr hlt htr => hband.row_interval hconv hl hr hlt htr) hR₀
  obtain ⟨l₁, hex₁⟩ := row_exact_block z₁.2
    (fun _ _ _ hl hr hlt htr => hband.row_interval hconv hl hr hlt htr) hR₁
  obtain ⟨edge, start, e, he, hside, he₀, he₁, hex, hcard⟩ :
      ∃ (edge start : ℤ) (e : ℕ), 0 < e ∧ (edge = z₀.2 ∨ edge = z₁.2) ∧
        e ≤ (rowCoordinates D z₀.2).card ∧ e ≤ (rowCoordinates D z₁.2).card ∧
        (∀ i : ℤ, (i, edge) ∈ D ↔ ∃ r : ℕ, r < e ∧ i = start + (r : ℤ)) ∧
        (rowSites D edge).card = e := by
    by_cases hn : (rowCoordinates D z₀.2).card ≤ (rowCoordinates D z₁.2).card
    · exact ⟨z₀.2, l₀, _, Finset.card_pos.mpr hR₀, Or.inl rfl, le_rfl, hn,
        hex₀, (card_rowCoordinates D z₀.2).symm⟩
    · exact ⟨z₁.2, l₁, _, Finset.card_pos.mpr hR₁, Or.inr rfl, by omega, le_rfl,
        hex₁, (card_rowCoordinates D z₁.2).symm⟩
  let C := D.filter (fun z => z.2 ≠ edge)
  have hend : (∀ z ∈ D, edge ≤ z.2) ∨ (∀ z ∈ D, z.2 ≤ edge) := by
    rcases hside with rfl | rfl
    · exact Or.inl hlo
    · exact Or.inr hhi
  have hne : ∃ z ∈ D, z.2 = edge := by
    refine ⟨(start, edge), (hex start).mpr ⟨0, he, by simp⟩, rfl⟩
  have hcost : complexity c D < complexity c C + e := by
    simpa only [C, hcard] using
      small_cost_of_minimal_rowBand_endpoint c hband hlow hmin edge hend hne
  refine ⟨⟨D, C, z₀.2, z₁.2, edge, start, e, hband, hord,
    fun z hz => ⟨hlo z hz, hhi z hz⟩, hside, he, hex, hcard, rfl, hlow, hcost, ?_⟩⟩
  intro j hjlo hjhi
  by_cases hlt : z₀.2 < z₁.2
  · obtain ⟨l, hl⟩ := hconv.row_interpolation z₀.2 z₁.2 l₀ l₁ e he hlt
      (fun r hr => hband.1 ((hex₀ _).mpr ⟨r, lt_of_lt_of_le hr he₀, rfl⟩))
      (fun r hr => hband.1 ((hex₁ _).mpr ⟨r, lt_of_lt_of_le hr he₁, rfl⟩))
      j hjlo hjhi
    refine ⟨l, fun r hr => hband.2 _ (hl r hr) ?_ ?_⟩
    · exact ⟨z₀, hz₀, hjlo⟩
    · exact ⟨z₁, hz₁, hjhi⟩
  · have hj : j = z₀.2 := by omega
    subst j
    exact ⟨l₀, fun r hr => (hex₀ _).mpr ⟨r, by omega, rfl⟩⟩

theorem ShapeWindow.interior_row_blocks {A : Type*} {c : Configuration A}
    {D₀ : Finset Lattice} (w : ShapeWindow c D₀) (j : ℤ)
    (hlo : w.lo ≤ j) (hhi : j ≤ w.hi) (hne : j ≠ w.edge) :
    ∃ l : ℤ, ∀ r : ℕ, r < w.e - 1 → (l + (r : ℤ), j) ∈ w.C := by
  obtain ⟨l, hl⟩ := w.row_blocks j hlo hhi
  refine ⟨l, fun r hr => ?_⟩
  rw [w.interior_eq]
  exact Finset.mem_filter.mpr ⟨hl r hr, hne⟩

end Nivat.TwoFactors

end

section

namespace Nivat

theorem FiniteRange.precomp {A : Type*} {c : Configuration A} (hc : FiniteRange c)
    (f : Lattice → Lattice) : FiniteRange (c ∘ f) := by
  apply hc.subset
  rintro a ⟨z, rfl⟩
  exact ⟨f z, rfl⟩

theorem complexity_affine_reindex {A : Type*} (c : Configuration A)
    (s : Lattice ≃ Lattice) (t : Lattice ≃+ Lattice)
    (hst : ∀ z u : Lattice, s (z + u) = s z + t u) (D : Finset Lattice) :
    complexity (c ∘ s) D = complexity c (D.map s.toEmbedding) := by
  symm
  apply Set.ncard_congr
    (fun p _ => fun z : D => p ⟨s z, Finset.mem_map.mpr ⟨z, z.2, rfl⟩⟩)
  · rintro p ⟨u, rfl⟩
    refine ⟨t.symm u, ?_⟩
    funext z
    simp [patternAt, hst]
  · intro p q _ _ hpq
    funext z
    obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp z.2
    have h := congrFun hpq ⟨w, hw⟩
    convert h using 1 <;> congr 1 <;> exact Subtype.ext heq.symm
  · rintro p ⟨u, rfl⟩
    refine ⟨patternAt c (D.map s.toEmbedding) (t u), ⟨t u, rfl⟩, ?_⟩
    funext z
    simp [patternAt, hst]

theorem isPeriod_affine_reindex_iff {A : Type*} (c : Configuration A)
    (s : Lattice ≃ Lattice) (t : Lattice ≃+ Lattice)
    (hst : ∀ z u : Lattice, s (z + u) = s z + t u) (h : Lattice) :
    IsPeriod (c ∘ s) h ↔ IsPeriod c (t h) := by
  constructor
  · intro hp z
    have hx := hp (s.symm z)
    simpa only [Function.comp_apply, hst, s.apply_symm_apply] using hx
  · intro hp z
    simpa only [Function.comp_apply, hst] using hp (s z)

theorem difference_affine_reindex {A : Type*} [AddCommGroup A] (c : Configuration A)
    (s : Lattice ≃ Lattice) (t : Lattice ≃+ Lattice)
    (hst : ∀ z u : Lattice, s (z + u) = s z + t u) (h : Lattice) :
    difference h (c ∘ s) = difference (t h) c ∘ s := by
  funext z
  simp only [difference_apply, Function.comp_apply, hst]

end Nivat

end

section

namespace Nivat.TwoFactors

def normalSignEquiv (ε : ℤ) (hε : ε = 1 ∨ ε = -1) : Lattice ≃+ Lattice where
  toFun z := (z.1, ε * z.2)
  invFun z := (z.1, ε * z.2)
  left_inv z := by rcases hε with rfl | rfl <;> simp
  right_inv z := by rcases hε with rfl | rfl <;> simp
  map_add' z u := by apply Prod.ext <;> dsimp; ring

def normalAffineEquiv (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (start edge : ℤ) :
    Lattice ≃ Lattice :=
  (normalSignEquiv ε hε).toEquiv.trans (Equiv.addRight (start, edge))

@[simp] theorem normalAffineEquiv_apply (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (start edge : ℤ) (z : Lattice) :
    normalAffineEquiv ε hε start edge z = (z.1 + start, ε * z.2 + edge) := rfl

theorem normalAffineEquiv_add (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (start edge : ℤ) (z u : Lattice) :
    normalAffineEquiv ε hε start edge (z + u) =
      normalAffineEquiv ε hε start edge z + normalSignEquiv ε hε u := by
  apply Prod.ext <;> dsimp [normalAffineEquiv, normalSignEquiv] <;> ring

structure NormalizedWindow {A : Type*} (c : Configuration A) where

  s : Lattice ≃ Lattice

  t : Lattice ≃+ Lattice

  affine : ∀ z u : Lattice, s (z + u) = s z + t u

  horizontal : ∀ q : ℤ, t (q, 0) = (q, 0)

  C : Finset Lattice

  e : ℕ

  H : ℕ

  positive : 0 < e

  interior : ∀ z ∈ C, 1 ≤ z.2 ∧ z.2 ≤ H

  blocks : ∀ j : Fin H, ∃ l : ℤ, ∀ r : ℕ, r < e - 1 →
    (l + (r : ℤ), ((j : ℕ) : ℤ) + 1) ∈ C

  cost : complexity (c ∘ s) (prefixWindow C e) < complexity (c ∘ s) C + e

theorem ShapeWindow.normalize {A : Type*} {c : Configuration A} {D₀ : Finset Lattice}
    (w : ShapeWindow c D₀) : Nonempty (NormalizedWindow c) := by
  classical
  obtain ⟨ε, hε, horient⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ((ε = 1 ∧ w.edge = w.lo) ∨ (ε = -1 ∧ w.edge = w.hi)) := by
    rcases w.edge_side with hl | hh
    · exact ⟨1, Or.inl rfl, Or.inl ⟨rfl, hl⟩⟩
    · exact ⟨-1, Or.inr rfl, Or.inr ⟨rfl, hh⟩⟩
  let t := normalSignEquiv ε hε
  let s := normalAffineEquiv ε hε w.start w.edge
  let C := w.C.map s.symm.toEmbedding
  let D := w.D.map s.symm.toEmbedding
  let H := (w.hi - w.lo).toNat
  have hH : (H : ℤ) = w.hi - w.lo := Int.toNat_of_nonneg (sub_nonneg.mpr w.ordered)
  have hs (z : Lattice) : s z = (z.1 + w.start, ε * z.2 + w.edge) := rfl
  have hD (z : Lattice) : z ∈ D ↔ s z ∈ w.D := by simp only [D, Finset.mem_map_equiv, Equiv.symm_symm]
  have hC (z : Lattice) : z ∈ C ↔ s z ∈ w.C := by simp only [C, Finset.mem_map_equiv, Equiv.symm_symm]
  have hnorm : D = prefixWindow C w.e := by
    ext z
    rw [hD, prefixWindow, Finset.mem_union, hC]
    constructor
    · intro hz
      by_cases hedge : (s z).2 = w.edge
      · right
        have hz2 : z.2 = 0 := by
          rw [hs] at hedge
          rcases hε with rfl | rfl <;> dsimp at hedge <;> omega
        have hrow : ((s z).1, w.edge) ∈ w.D := by simpa only [← hedge] using hz
        obtain ⟨r, hr, hxr⟩ := (w.edge_exact _).mp hrow
        have hz1 : z.1 = r := by rw [hs] at hxr; dsimp at hxr; omega
        exact (mem_rowPrefix z w.e).mpr ⟨r, hr, Prod.ext hz1 hz2⟩
      · left
        rw [w.interior_eq]
        exact Finset.mem_filter.mpr ⟨hz, hedge⟩
    · rintro (hz | hz)
      · rw [w.interior_eq] at hz
        exact (Finset.mem_filter.mp hz).1
      · obtain ⟨r, hr, rfl⟩ := (mem_rowPrefix z w.e).mp hz
        rw [hs]
        simp only [mul_zero, zero_add]
        exact (w.edge_exact _).mpr ⟨r, hr, by omega⟩
  have hinterior : ∀ z ∈ C, 1 ≤ z.2 ∧ z.2 ≤ H := by
    intro z hz
    have hzin := (hC z).mp hz
    rw [w.interior_eq] at hzin
    obtain ⟨hzD, hze⟩ := Finset.mem_filter.mp hzin
    obtain ⟨hzlo, hzhi⟩ := w.bounds _ hzD
    rw [hs] at hzlo hzhi hze
    rcases horient with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;>
      dsimp at hzlo hzhi hze <;> constructor <;> omega
  have hblocks : ∀ j : Fin H, ∃ l : ℤ, ∀ r : ℕ, r < w.e - 1 →
      (l + (r : ℤ), ((j : ℕ) : ℤ) + 1) ∈ C := by
    intro j
    let row : ℤ := ε * (((j : ℕ) : ℤ) + 1) + w.edge
    have hlo : w.lo ≤ row := by
      rcases horient with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> dsimp [row] <;> omega
    have hhi : row ≤ w.hi := by
      rcases horient with ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> dsimp [row] <;> omega
    have hne : row ≠ w.edge := by
      rcases hε with rfl | rfl <;> dsimp [row] <;> omega
    obtain ⟨l, hl⟩ := w.interior_row_blocks row hlo hhi hne
    refine ⟨l - w.start, ?_⟩
    intro r hr
    rw [hC, hs]
    convert hl r hr using 1; congr 1; dsimp [row]; ring
    all_goals try (first | with_reducible_and_instances rfl | exact (rfl : (_ : AddCommGroup ℝ) = _) | exact (rfl : (_ : AddCommMonoid ℝ) = _) | exact (rfl : (_ : MeasurableSpace ℝ) = _) | exact (rfl : (_ : Module ℝ ℝ) = _) | exact (rfl : (_ : NormedAddCommGroup ℝ) = _) | exact (rfl : (_ : Module ℝ ℂ) = _) | exact (rfl : (_ : AddCommGroup ℂ) = _))
  have hmapsD : D.map s.toEmbedding = w.D := by simp [D, Finset.map_map]
  have hmapsC : C.map s.toEmbedding = w.C := by simp [C, Finset.map_map]
  have hcost : complexity (c ∘ s) (prefixWindow C w.e) < complexity (c ∘ s) C + w.e := by
    rw [← hnorm, complexity_affine_reindex c s t (normalAffineEquiv_add ε hε w.start w.edge),
      complexity_affine_reindex c s t (normalAffineEquiv_add ε hε w.start w.edge), hmapsD, hmapsC]
    exact w.small_cost
  refine ⟨⟨s, t, normalAffineEquiv_add ε hε w.start w.edge, ?_, C, w.e, H,
    w.positive, hinterior, hblocks, hcost⟩⟩
  intro q
  simp [t, normalSignEquiv]

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

theorem agreement_extends_right {A : Type*} (a b : ℤ → A) (k e : ℕ) (hke : k < e)
    (hrule : ∀ i : ℤ, (∀ r : Fin k, a (i + (r : ℕ)) = b (i + (r : ℕ))) →
      a (i + k) = b (i + k)) (i : ℤ)
    (hinit : ∀ r : Fin e, a (i + (r : ℕ)) = b (i + (r : ℕ))) :
    ∀ n : ℕ, a (i + n) = b (i + n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hne : n < e
    · exact hinit ⟨n, hne⟩
    · have hkn : k ≤ n := by omega
      have hm := hrule (i + ((n - k : ℕ) : ℤ)) (by
        intro r
        have hr := r.isLt
        have hnr : n - k + (r : ℕ) < n := by omega
        convert ih (n - k + (r : ℕ)) hnr using 1 <;> push_cast <;> congr 1 <;> omega)
      convert hm using 1 <;> congr 1 <;> omega

theorem periodic_zero_of_right_ray {G : Type*} [AddGroup G]
    (d : ℤ → G) (q : ℕ) (hq : 0 < q) (hp : Function.Periodic d (q : ℤ))
    (i : ℤ) (hz : ∀ n : ℕ, d (i + n) = 0) : ∀ j, d j = 0 := by
  intro j
  let r : ℤ := (j - i) % q
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  have hj : d (i + r) = d j := by
    have ht := hp.int_mul ((j - i) / q) (i + r)
    have he : i + r + (j - i) / q * q = j := by
      dsimp [r]
      have h := Int.emod_add_ediv_mul (j - i) q
      omega
    simpa only [Int.cast_id, he] using ht.symm
  rw [← hj, ← hcast]
  exact hz r.toNat

theorem boundaryRule_shift {A : Type*} (c : Configuration A) (C : Finset Lattice)
    (k : ℕ) (hr : BoundaryRule c C k) (u : Lattice) : BoundaryRule (shift u c) C k := by
  intro z z' hC hmem
  have hc : ∀ v ∈ C, c (v + (z + u)) = c (v + (z' + u)) := by
    simpa [shift, add_assoc] using hC
  have hm : ∀ r : Fin k,
      c ((z + u) + (((r : ℕ) : ℤ), 0)) = c ((z' + u) + (((r : ℕ) : ℤ), 0)) := by
    simpa [shift, add_assoc, add_comm, add_left_comm] using hmem
  simpa [shift, add_assoc, add_comm, add_left_comm] using hr (z + u) (z' + u) hc hm

theorem every_edge_differs (c : Configuration ℚ) (C : Finset Lattice) (k e q : ℕ)
    (hke : k < e) (hq : 0 < q) (hrule : BoundaryRule c C k) (u v : Lattice)
    (hinner : ∀ i : ℤ, patternAt (shift u c) C (i, 0) =
      patternAt (shift v c) C (i, 0))
    (hperiod : IsPeriod (shift u c - shift v c) ((q : ℤ), 0))
    (hne : ∃ i : ℤ, shift u c (i, 0) ≠ shift v c (i, 0)) :
    ∀ i : ℤ, patternAt (shift u c) (rowPrefix e) (i, 0) ≠
      patternAt (shift v c) (rowPrefix e) (i, 0) := by
  intro i hi
  let a : ℤ → ℚ := fun j => shift u c (j, 0)
  let b : ℤ → ℚ := fun j => shift v c (j, 0)
  have hinit : ∀ r : Fin e, a (i + (r : ℕ)) = b (i + (r : ℕ)) := by
    intro r
    have hsite : (((r : ℕ) : ℤ), (0 : ℤ)) ∈ rowPrefix e :=
      (mem_rowPrefix _ _).mpr ⟨r, r.isLt, rfl⟩
    simpa [a, b, patternAt, add_comm] using congrFun hi ⟨_, hsite⟩
  have hstep : ∀ j : ℤ, (∀ r : Fin k, a (j + (r : ℕ)) = b (j + (r : ℕ))) →
      a (j + k) = b (j + k) := by
    intro j hj
    have hC : ∀ w ∈ C, c (w + ((j, 0) + u)) = c (w + ((j, 0) + v)) := by
      intro w hw
      simpa [patternAt, shift, add_assoc] using congrFun (hinner j) ⟨w, hw⟩
    have hm : ∀ r : Fin k, c (((j, 0) + u) + (((r : ℕ) : ℤ), 0)) =
        c (((j, 0) + v) + (((r : ℕ) : ℤ), 0)) := by
      simpa [a, b, shift, add_assoc, add_comm, add_left_comm] using hj
    simpa [a, b, shift, add_assoc, add_comm, add_left_comm] using
      hrule ((j, 0) + u) ((j, 0) + v) hC hm
  have hray := agreement_extends_right a b k e hke hstep i hinit
  have hdper : Function.Periodic (fun j => a j - b j) (q : ℤ) := by
    intro j
    simpa [a, b, Prod.mk_add_mk] using hperiod (j, 0)
  have hall := periodic_zero_of_right_ray (fun j => a j - b j) q hq hdper i
    (fun n => sub_eq_zero.mpr (hray n))
  obtain ⟨j, hj⟩ := hne
  exact hj (sub_eq_zero.mp (hall j))

def innerOrbit {A : Type*} (x : Configuration A) (C : Finset Lattice) : Set (C → A) :=
  Set.range (fun i : ℤ => patternAt x C (i, 0))

theorem innerOrbit_finite {A : Type*} {x : Configuration A} (hx : FiniteRange x)
    (C : Finset Lattice) : (innerOrbit x C).Finite := by
  apply (patterns_finite hx C).subset
  rintro p ⟨i, rfl⟩
  exact ⟨(i, 0), rfl⟩

theorem innerOrbit_budget {A : Type*} (c : Configuration A) (hc : FiniteRange c)
    (C : Finset Lattice) (e : ℕ) (u v : Lattice)
    (hinner : ∀ i : ℤ, patternAt (shift u c) C (i, 0) =
      patternAt (shift v c) C (i, 0))
    (hedge : ∀ i : ℤ, patternAt (shift u c) (rowPrefix e) (i, 0) ≠
      patternAt (shift v c) (rowPrefix e) (i, 0)) :
    (innerOrbit (shift u c) C).ncard + complexity c C ≤ complexity c (prefixWindow C e) := by
  let B := prefixWindow C e
  have hCB : C ⊆ B := Finset.subset_union_left
  have hb := ambiguous_output_budget (restrictPattern hCB) (patterns_finite hc B)
    (Q := innerOrbit (shift u c) C) (by
      rintro p ⟨i, rfl⟩
      refine ⟨patternAt c B ((i, 0) + u), ⟨_, rfl⟩,
        patternAt c B ((i, 0) + v), ⟨_, rfl⟩, ?_, ?_, ?_⟩
      · intro heq
        apply hedge i
        funext z
        have hz : z.1 ∈ B := Finset.mem_union_right C z.2
        simpa [patternAt, shift, add_assoc] using congrFun heq ⟨z.1, hz⟩
      · funext z
        simp [restrictPattern, patternAt, shift, add_assoc]
      · funext z
        have hz := congrFun (hinner i).symm z
        simpa [restrictPattern, patternAt, shift, add_assoc] using hz)
  rw [restrict_patterns] at hb
  exact hb

theorem common_inner_period {A : Type*} (x : Configuration A) (hx : FiniteRange x)
    (C : Finset Lattice) (H r : ℕ) (hr : 0 < r) (α : Fin H → ℤ)
    (hblocks : ∀ j : Fin H, ∀ t : Fin r,
      (α j + (t : ℕ), ((j : ℕ) : ℤ) + 1) ∈ C)
    (hcount : (innerOrbit x C).ncard ≤ r) :
    ∃ p : ℕ, 0 < p ∧ p ≤ r ∧ ∀ j : Fin H,
      Function.Periodic (fun i : ℤ => x (i, ((j : ℕ) : ℤ) + 1)) (p : ℤ) := by
  let a : ℤ → (Fin H → A) := fun i j => x (α j + i, ((j : ℕ) : ℤ) + 1)
  have ha : (Set.range a).Finite := by
    apply (Set.Finite.pi' (fun _ : Fin H => hx)).subset
    rintro b ⟨i, rfl⟩ j
    exact ⟨_, rfl⟩
  let F : (C → A) → (Fin r → Fin H → A) :=
    fun p t j => p ⟨(α j + (t : ℕ), ((j : ℕ) : ℤ) + 1), hblocks j t⟩
  have himage : F '' innerOrbit x C = Set.range (word a r) := by
    ext b
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      funext t j
      simp [F, word, a, patternAt, add_comm, add_left_comm]
    · rintro ⟨i, rfl⟩
      refine ⟨patternAt x C (i, 0), ⟨i, rfl⟩, ?_⟩
      funext t j
      simp [F, word, a, patternAt, add_comm, add_left_comm]
  have hword : wordComplexity a r ≤ r := by
    unfold wordComplexity
    rw [← himage]
    exact (Set.ncard_image_le (innerOrbit_finite hx C)).trans hcount
  obtain ⟨p, hp, hpr, hper⟩ := morse_hedlund a ha r hr hword
  refine ⟨p, hp, hpr, ?_⟩
  intro j i
  have h := congrFun (hper (i - α j)) j
  simpa [a, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

def Strip (W : ℕ) : Set Lattice := {z | 1 ≤ z.2 ∧ z.2 ≤ W}

def stripState {A : Type*} (c : Configuration A) (W : ℕ) (t : Lattice) (n : ℤ) :
    Strip W → A := fun z => shift (n • t) c z

theorem translate_difference_periodic {A : Type*} [AddCommGroup A]
    (c : Configuration A) (h t : Lattice)
    (hmix : difference h (difference t c) = 0) (m n : ℤ) :
    IsPeriod (shift (m • t) c - shift (n • t) c) h := by
  have hDt : IsPeriod (difference h c) t := by
    apply (difference_eq_zero_iff t _).mp
    rwa [difference_comm]
  intro z
  have hm := hDt.zsmul m z
  have hn := hDt.zsmul n z
  have hm' : shift (m • t) c (z + h) - shift (m • t) c z = difference h c z := by
    simpa only [difference_apply, shift_apply, add_right_comm _ h] using hm
  have hn' : shift (n • t) c (z + h) - shift (n • t) c z = difference h c z := by
    simpa only [difference_apply, shift_apply, add_right_comm _ h] using hn
  change shift (m • t) c (z + h) - shift (n • t) c (z + h) =
    shift (m • t) c z - shift (n • t) c z
  calc
    _ = ((shift (m • t) c (z + h) - shift (m • t) c z) -
      (shift (n • t) c (z + h) - shift (n • t) c z)) +
        (shift (m • t) c z - shift (n • t) c z) := by abel
    _ = _ := by rw [hm', hn', sub_self, zero_add]

theorem strip_eq_of_finite_test {A : Type*} [AddCommGroup A]
    (x y : Configuration A) (q W : ℕ) (hq : 0 < q)
    (hdiff : IsPeriod (x - y) ((q : ℤ), 0))
    (htest : ∀ i j : ℤ, 0 ≤ i → i < q → 1 ≤ j → j ≤ W → x (i, j) = y (i, j)) :
    ∀ z : Lattice, 1 ≤ z.2 → z.2 ≤ W → x z = y z := by
  rintro ⟨i, j⟩ hj hW
  let d : ℤ → A := fun r => x (r, j) - y (r, j)
  have hperiod : Function.Periodic d (q : ℤ) := by
    intro r
    simpa only [d, Pi.sub_apply, Prod.mk_add_mk, add_zero] using hdiff (r, j)
  have heq : d i = d (i % (q : ℤ)) :=
    periodic_eq_of_emod_eq d (q : ℤ) hperiod (by simp only [Int.emod_emod])
  apply sub_eq_zero.mp
  change d i = 0
  rw [heq]
  exact sub_eq_zero.mpr (htest _ j (Int.emod_nonneg _ (by omega))
    (Int.emod_lt_of_pos _ (by omega)) hj hW)

theorem finite_stripState_range {A : Type*} [AddCommGroup A]
    (c : Configuration A) (hc : FiniteRange c) (q W : ℕ) (hq : 0 < q) (t : Lattice)
    (hmix : difference ((q : ℤ), 0) (difference t c) = 0) :
    (Set.range (stripState c W t)).Finite := by
  let key : (Strip W → A) → ((Fin q × Fin W) → A) :=
    fun s r => s ⟨((r.1 : ℕ), (r.2 : ℕ) + 1), by
      constructor <;> push_cast <;> omega⟩
  have hfinite : (key '' Set.range (stripState c W t)).Finite := by
    refine (Set.Finite.pi' (fun _ : Fin q × Fin W => hc)).subset ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩ r
    exact ⟨(((r.1 : ℕ), (r.2 : ℕ) + 1) : Lattice) + n • t, rfl⟩
  apply hfinite.of_finite_image
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ heq
  funext z
  apply strip_eq_of_finite_test (shift (m • t) c) (shift (n • t) c) q W hq
    (translate_difference_periodic c ((q : ℤ), 0) t hmix m n) _ z z.property.1 z.property.2
  intro i j hi hiq hj hjW
  have hir : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
  have hjr : ((j - 1).toNat : ℤ) = j - 1 := Int.toNat_of_nonneg (by omega)
  let r : Fin q × Fin W := (⟨i.toNat, by omega⟩, ⟨(j - 1).toNat, by omega⟩)
  have h := congrFun heq r
  change shift (m • t) c ((i.toNat : ℤ), ((j - 1).toNat : ℤ) + 1) =
    shift (n • t) c ((i.toNat : ℤ), ((j - 1).toNat : ℤ) + 1) at h
  simpa only [hir, hjr, sub_add_cancel] using h

theorem exists_transverse_strip_representative (a M : ℤ) (hM : 0 < M) (z : Lattice) :
    ∃ n : ℤ, ∃ w : Lattice, 1 ≤ w.2 ∧ w.2 ≤ M ∧ z = w + n • (a, M) := by
  let n : ℤ := (z.2 - 1) / M
  let w : Lattice := z - n • (a, M)
  have hw : w.2 = 1 + (z.2 - 1) % M := by
    dsimp [w, n]
    have he := Int.emod_add_mul_ediv (z.2 - 1) M
    nlinarith
  refine ⟨n, w, ?_, ?_, by dsimp [w]; abel⟩
  · rw [hw]
    have := Int.emod_nonneg (z.2 - 1) (ne_of_gt hM)
    omega
  · rw [hw]
    have := Int.emod_lt_of_pos (z.2 - 1) hM
    omega

theorem global_period_of_stripState_period {A : Type*} (c : Configuration A)
    (W : ℕ) (a M : ℤ) (hM : 0 < M) (hMW : M ≤ W) (p : ℕ)
    (hper : Function.Periodic (stripState c W (a, M)) (p : ℤ)) :
    IsPeriod c (p • (a, M)) := by
  intro z
  obtain ⟨n, w, hwlo, hwhi, rfl⟩ := exists_transverse_strip_representative a M hM z
  have h := congrFun (hper n) (⟨w, hwlo, hwhi.trans hMW⟩ : Strip W)
  simpa only [stripState, shift_apply, add_zsmul, natCast_zsmul, add_assoc] using h

theorem shift_at_greatest_disagreement {A : Type*} (x y : Configuration A)
    (W : ℕ) (b : ℤ)
    (hagree : ∀ z : Lattice, 1 ≤ z.2 → z.2 ≤ W → x z = y z)
    (hne : ∃ i s : ℤ, b ≤ s ∧ s ≤ 0 ∧ x (i, s) ≠ y (i, s)) :
    ∃ s : ℤ, b ≤ s ∧ s ≤ 0 ∧
      (∀ z : Lattice, 1 ≤ z.2 → z.2 ≤ W → shift (0, s) x z = shift (0, s) y z) ∧
      ∃ i : ℤ, shift (0, s) x (i, 0) ≠ shift (0, s) y (i, 0) := by
  classical
  let D : Finset ℤ := (Finset.Icc b 0).filter (fun s => ∃ i : ℤ, x (i, s) ≠ y (i, s))
  have hD : D.Nonempty := by
    obtain ⟨i, s, hb, hs, hneq⟩ := hne
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb, hs⟩, i, hneq⟩⟩
  obtain ⟨s, hsD, hmax⟩ := Finset.exists_max_image D id hD
  obtain ⟨hsband, i, hi⟩ := Finset.mem_filter.mp hsD
  obtain ⟨hbs, hs0⟩ := Finset.mem_Icc.mp hsband
  refine ⟨s, hbs, hs0, ?_, i, ?_⟩
  · rintro ⟨r, j⟩ hj hjW
    change x (r + 0, j + s) = y (r + 0, j + s)
    by_cases hp : 1 ≤ j + s
    · exact hagree (r + 0, j + s) hp (by omega)
    · by_contra hbad
      have hjs : j + s ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, r + 0, hbad⟩
      have := hmax (j + s) hjs
      dsimp only [id] at this
      omega
  · simpa only [shift_apply, Prod.mk_add_mk, add_zero, zero_add] using hi

theorem finite_strip_dichotomy {A : Type*} [AddCommGroup A]
    (c : Configuration A) (hc : FiniteRange c) (q W : ℕ) (hq : 0 < q)
    (a M : ℤ) (hM : 0 < M) (hMW : M ≤ W)
    (hmix : difference ((q : ℤ), 0) (difference (a, M) c) = 0) :
    (∃ p : ℕ, 0 < p ∧ IsPeriod c (p • (a, M))) ∨
    ∃ u v : Lattice,
      (∀ z : Lattice, 1 ≤ z.2 → z.2 ≤ W → shift u c z = shift v c z) ∧
      (∃ i : ℤ, shift u c (i, 0) ≠ shift v c (i, 0)) ∧
      IsPeriod (shift u c - shift v c) ((q : ℤ), 0) ∧
      ∃ k : ℤ, v - u = k • (a, M) := by
  classical
  by_cases hpred : ∀ j k : ℤ,
      stripState c W (a, M) j = stripState c W (a, M) k →
      stripState c W (a, M) (j - 1) = stripState c W (a, M) (k - 1)
  · obtain ⟨p, hp, hper⟩ := periodic_of_deterministic_predecessor
      (stripState c W (a, M)) (finite_stripState_range c hc q W hq (a, M) hmix) hpred
    exact Or.inl ⟨p, hp, global_period_of_stripState_period c W a M hM hMW p hper⟩
  · push Not at hpred
    obtain ⟨j, k, hcurrent, hprevious⟩ := hpred
    let x := shift (j • (a, M)) c
    let y := shift (k • (a, M)) c
    have hagree : ∀ z : Lattice, 1 ≤ z.2 → z.2 ≤ W → x z = y z := by
      intro z hlo hhi
      exact congrFun hcurrent (⟨z, hlo, hhi⟩ : Strip W)
    obtain ⟨z, hz⟩ : ∃ z : Strip W,
        stripState c W (a, M) (j - 1) z ≠ stripState c W (a, M) (k - 1) z := by
      by_contra! h
      exact hprevious (funext h)
    let w : Lattice := z.val - (a, M)
    have hwne : x w ≠ y w := by
      simpa [x, y, w, stripState, shift_apply, sub_zsmul, sub_eq_add_neg,
        add_assoc, add_left_comm, add_comm, add_mul] using hz
    have hwlo : 1 - M ≤ w.2 := by
      have hzlo := z.property.1
      dsimp [w]
      omega
    have hwhi : w.2 ≤ W := by
      have hzhi := z.property.2
      dsimp [w]
      omega
    have hw0 : w.2 ≤ 0 := by
      by_contra! hpos
      exact hwne (hagree w (by omega) hwhi)
    obtain ⟨s, hslo, hs0, hstrip, i, hboundary⟩ :=
      shift_at_greatest_disagreement x y W (1 - M) hagree
        ⟨w.1, w.2, hwlo, hw0, hwne⟩
    let u : Lattice := (0, s) + j • (a, M)
    let v : Lattice := (0, s) + k • (a, M)
    refine Or.inr ⟨u, v, ?_, ?_, ?_, ?_⟩
    · simpa only [u, v, shift_add] using hstrip
    · exact ⟨i, by simpa only [u, v, shift_add] using hboundary⟩
    · have hd := (isPeriod_shift_iff (x - y) ((q : ℤ), 0) (0, s)).mpr
        (translate_difference_periodic c ((q : ℤ), 0) (a, M) hmix j k)
      intro z
      simpa only [u, v, x, y, shift_apply, Pi.sub_apply, add_assoc] using hd z
    · refine ⟨k - j, ?_⟩
      dsimp only [u, v]
      rw [sub_zsmul]
      abel

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

theorem directional_period_of_short_window (c : Configuration ℚ) (hc : FiniteRange c)
    (C : Finset Lattice) (e H : ℕ) (hH : 0 < H)
    (hC : ∀ z ∈ C, 1 ≤ z.2 ∧ z.2 ≤ H)
    (hblocks : ∀ j : Fin H, ∃ α : ℤ, ∀ s : ℕ, s < e - 1 →
      (α + s, ((j : ℕ) : ℤ) + 1) ∈ C)
    (hcost : complexity c (prefixWindow C e) < complexity c C + e)
    (q : ℕ) (hq : 0 < q) (a M : ℤ) (hM : 0 < M)
    (hmix : difference ((q : ℤ), 0) (difference (a, M) c) = 0) :
    ∃ k : ℤ, k ≠ 0 ∧
      (IsPeriod c (k • ((q : ℤ), 0)) ∨ IsPeriod c (k • (a, M))) := by
  obtain ⟨k, hke, hrule⟩ := boundaryRule_of_small_cost c hc C e hcost
  let W := max H M.toNat
  have hHW : (H : ℤ) ≤ W := by exact_mod_cast (le_max_left H M.toNat)
  have hMW : M ≤ W := by
    have h := le_max_right H M.toNat
    have hcast : (M.toNat : ℤ) = M := Int.toNat_of_nonneg (le_of_lt hM)
    have hh : (M.toNat : ℤ) ≤ W := by exact_mod_cast (show M.toNat ≤ W from h)
    rwa [hcast] at hh
  rcases finite_strip_dichotomy c hc q W hq a M hM hMW hmix with hperiod | hamb
  · obtain ⟨p, hp, hpc⟩ := hperiod
    exact ⟨p, by omega, Or.inr (by simpa only [natCast_zsmul] using hpc)⟩
  · obtain ⟨u, v, hagree, hne, hper, _⟩ := hamb
    have hinner : ∀ i : ℤ, patternAt (shift u c) C (i, 0) =
        patternAt (shift v c) C (i, 0) := by
      intro i
      funext z
      exact hagree (z.1 + (i, 0)) (by simpa using (hC z.1 z.2).1)
        (by simpa using (hC z.1 z.2).2.trans hHW)
    have hedge := every_edge_differs c C k e q hke hq hrule u v hinner hper hne
    have hbudget := innerOrbit_budget c hc C e u v hinner hedge
    let r := (innerOrbit (shift u c) C).ncard
    have hr : 0 < r := (Set.ncard_pos (innerOrbit_finite (hc.shift u) C)).2
      ⟨_, 0, rfl⟩
    have hre : r ≤ e - 1 := by dsimp [r]; omega
    choose α hα using hblocks
    have hblocks' : ∀ j : Fin H, ∀ s : Fin r,
        (α j + (s : ℕ), ((j : ℕ) : ℤ) + 1) ∈ C := by
      intro j s
      exact hα j s (lt_of_lt_of_le s.isLt hre)
    obtain ⟨p, hp, _, hrows⟩ := common_inner_period (shift u c) (hc.shift u) C H r hr
      α hblocks' le_rfl
    have hrows' : ∀ j : ℤ, 1 ≤ j → j ≤ H → RowPeriodic (shift u c) j := by
      intro j hj hjH
      let jj : Fin H := ⟨(j - 1).toNat, by omega⟩
      have heq : ((jj : ℕ) : ℤ) + 1 = j := by
        dsimp [jj]
        omega
      exact ⟨p, hp, by simpa only [heq] using hrows jj⟩
    have hmix' : difference ((q : ℤ), 0) (difference (a, M) (shift u c)) = 0 := by
      funext z
      have hz := congrFun hmix (z + u)
      simpa [difference_apply, shift, add_assoc, add_comm, add_left_comm] using hz
    obtain ⟨L, hL, hLc⟩ := periodic_of_rows_boundaryRule (shift u c) (hc.shift u)
      C k H hH hC (boundaryRule_shift c C k hrule u) q hq a M hM hmix' hrows'
    refine ⟨L, by omega, Or.inl ?_⟩
    simpa [Prod.smul_mk, zsmul_eq_mul, Nat.cast_mul] using
      (isPeriod_shift_iff c _ u).mp hLc

end Nivat.TwoFactors

end

section

namespace Nivat.TwoFactors

theorem wordComplexity_row_le {A : Type*} (c : Configuration A) (hc : FiniteRange c)
    (e : ℕ) (j : ℤ) :
    wordComplexity (fun i : ℤ => c (i, j)) e ≤ complexity c (rowPrefix e) := by
  let extract : (rowPrefix e → A) → (Fin e → A) := fun p r =>
    p ⟨((r : ℕ), 0), (mem_rowPrefix _ e).mpr ⟨r, r.isLt, rfl⟩⟩
  have hsubset : Set.range (word (fun i : ℤ => c (i, j)) e) ⊆
      extract '' patterns c (rowPrefix e) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨patternAt c (rowPrefix e) (i, j), ⟨(i, j), rfl⟩, ?_⟩
    funext r
    simp [extract, patternAt, word, add_comm]
  exact (Set.ncard_le_ncard hsubset ((patterns_finite hc _).image extract)).trans
    (Set.ncard_image_le (patterns_finite hc _))

theorem isPeriod_factorial_of_lowcomplex_rowPrefix {A : Type*} (c : Configuration A)
    (hc : FiniteRange c) (e : ℕ) (he : 0 < e)
    (hlow : complexity c (rowPrefix e) ≤ e) :
    IsPeriod c ((e.factorial : ℤ), 0) := by
  rintro ⟨i, j⟩
  have hrowfin : (Set.range (fun i : ℤ => c (i, j))).Finite := hc.subset (by
    rintro _ ⟨l, rfl⟩
    exact ⟨(l, j), rfl⟩)
  obtain ⟨p, hp, hpe, hper⟩ := morse_hedlund (fun i : ℤ => c (i, j)) hrowfin e he
    ((wordComplexity_row_le c hc e j).trans hlow)
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hp hpe
  have h := hper.nat_mul k i
  simpa only [Prod.mk_add_mk, add_zero, hk, Nat.cast_mul, mul_comm] using h

theorem mixed_difference_neg_right {A : Type*} [AddCommGroup A]
    (c : Configuration A) (h t : Lattice) (hmix : difference h (difference t c) = 0) :
    difference h (difference (-t) c) = 0 := by
  rw [difference_comm]
  apply (difference_eq_zero_iff (-t) _).mpr
  apply IsPeriod.neg
  apply (difference_eq_zero_iff t _).mp
  rwa [difference_comm]

private theorem directional_period_of_short_window_transverse (c : Configuration ℚ) (hc : FiniteRange c)
    (C : Finset Lattice) (e H : ℕ) (he : 0 < e)
    (hC : ∀ z ∈ C, 1 ≤ z.2 ∧ z.2 ≤ H)
    (hblocks : ∀ j : Fin H, ∃ α : ℤ, ∀ s : ℕ, s < e - 1 →
      (α + s, ((j : ℕ) : ℤ) + 1) ∈ C)
    (hcost : complexity c (prefixWindow C e) < complexity c C + e)
    (q : ℕ) (hq : 0 < q) (a M : ℤ) (hM : M ≠ 0)
    (hmix : difference ((q : ℤ), 0) (difference (a, M) c) = 0) :
    ∃ k : ℤ, k ≠ 0 ∧
      (IsPeriod c (k • ((q : ℤ), 0)) ∨ IsPeriod c (k • (a, M))) := by
  by_cases hH : H = 0
  · have hCe : C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      have := hC z hz
      omega
    have hlow : complexity c (rowPrefix e) ≤ e := by
      simpa only [hCe, prefixWindow, Finset.empty_union, complexity_empty,
        Nat.lt_add_one_iff, add_comm 1] using hcost
    refine ⟨e.factorial, by exact_mod_cast (Nat.factorial_pos e).ne', Or.inl ?_⟩
    simpa [Prod.smul_mk, nsmul_eq_mul, zsmul_eq_mul, mul_comm] using
      (isPeriod_factorial_of_lowcomplex_rowPrefix c hc e he hlow).nsmul q
  · have hHpos : 0 < H := Nat.pos_of_ne_zero hH
    rcases lt_or_gt_of_ne hM with hneg | hpos
    · have hmix' : difference ((q : ℤ), 0) (difference (-a, -M) c) = 0 := by
        simpa only [Prod.neg_mk] using mixed_difference_neg_right c ((q : ℤ), 0) (a, M) hmix
      obtain ⟨k, hk, hp⟩ := directional_period_of_short_window c hc C e H hHpos
        hC hblocks hcost q hq (-a) (-M) (by omega) hmix'
      rcases hp with hp | hp
      · exact ⟨k, hk, Or.inl hp⟩
      · refine ⟨-k, neg_ne_zero.mpr hk, Or.inr ?_⟩
        simpa only [← Prod.neg_mk, smul_neg, neg_smul] using hp
    · exact directional_period_of_short_window c hc C e H hHpos hC hblocks hcost q hq a M hpos hmix

private theorem directional_period_of_latticeConvex_mixed_difference (c : Configuration ℚ)
    (hc : FiniteRange c) (D : Finset Lattice) (hconv : LatticeConvex D)
    (hlow : complexity c D ≤ D.card) (q : ℕ) (hq : 0 < q) (v : Lattice)
    (hv : v.2 ≠ 0) (hmix : difference ((q : ℤ), 0) (difference v c) = 0) :
    ∃ k : ℤ, k ≠ 0 ∧
      (IsPeriod c (k • ((q : ℤ), 0)) ∨ IsPeriod c (k • v)) := by
  obtain ⟨w⟩ := exists_shapeWindow c hc D hconv hlow
  obtain ⟨N⟩ := w.normalize
  have hv' : (N.t.symm v).2 ≠ 0 :=
    transverse_coordinate_ne_zero N.t q (N.horizontal q) (by
      change (q : ℤ) * v.2 ≠ 0 * v.1
      simpa only [zero_mul] using mul_ne_zero (show (q : ℤ) ≠ 0 by omega) hv)
  have hmix' : difference ((q : ℤ), 0) (difference (N.t.symm v) (c ∘ N.s)) = 0 := by
    rw [difference_affine_reindex c N.s N.t N.affine, N.t.apply_symm_apply,
      difference_affine_reindex (difference v c) N.s N.t N.affine, N.horizontal, hmix]
    rfl
  obtain ⟨k, hk, hper⟩ := directional_period_of_short_window_transverse (c ∘ N.s) (hc.precomp N.s)
    N.C N.e N.H N.positive N.interior N.blocks N.cost q hq
    (N.t.symm v).1 (N.t.symm v).2 hv' hmix'
  refine ⟨k, hk, ?_⟩
  rcases hper with hper | hper
  · left
    simpa only [map_zsmul, N.horizontal] using
      (isPeriod_affine_reindex_iff c N.s N.t N.affine _).mp hper
  · right
    simpa only [map_zsmul, N.t.apply_symm_apply] using
      (isPeriod_affine_reindex_iff c N.s N.t N.affine _).mp hper

private theorem periodic_of_directional_period {A : Type*} (c : Configuration A)
    (h t : Lattice) (hh : h ≠ 0) (ht : t ≠ 0)
    (hp : ∃ k : ℤ, k ≠ 0 ∧ (IsPeriod c (k • h) ∨ IsPeriod c (k • t))) :
    Periodic c := by
  obtain ⟨k, hk, hp⟩ := hp
  rcases hp with hp | hp
  · exact ⟨k • h, smul_ne_zero hk hh, hp⟩
  · exact ⟨k • t, smul_ne_zero hk ht, hp⟩

end Nivat.TwoFactors

namespace Nivat

theorem two_factors_nonparallel (c : Configuration ℚ) (hc : FiniteRange c) (m n : ℕ)
    (_hm : 0 < m) (_hn : 0 < n) (h t : Lattice) (hh : h ≠ 0) (_ht : t ≠ 0)
    (hcomplexity : complexity c (rectangle m n) ≤ m * n)
    (hmix : difference h (difference t c) = 0)
    (hparallel : h.1 * t.2 ≠ h.2 * t.1) :
    ∃ k : ℤ, k ≠ 0 ∧ (IsPeriod c (k • h) ∨ IsPeriod c (k • t)) := by

  obtain ⟨q, hq, e, he⟩ := exists_lattice_basis_for_nonzero h hh
  let D := (rectangle m n).map e.symm.toEquiv.toEmbedding
  have hD : ∀ z : Lattice, z ∈ D ↔ e z ∈ rectangle m n := by
    intro z
    constructor
    · intro hz
      obtain ⟨u, hu, huz⟩ := Finset.mem_map.mp hz
      have heu : e z = u := by rw [← huz]; exact e.apply_symm_apply u
      simpa only [heu] using hu
    · intro hz
      exact Finset.mem_map.mpr ⟨e z, hz, e.symm_apply_apply z⟩
  have hconv : TwoFactors.LatticeConvex D :=
    (TwoFactors.latticeConvex_rectangle m n).linear_preimage e (latticeEquivRatLinear e)
      (latticeEquivRatLinear_compatible e) hD

  have hmap : D.map e.toEquiv.toEmbedding = rectangle m n := by simp [D, Finset.map_map]
  have hlow : complexity (c ∘ e) D ≤ D.card := by
    change complexity (c ∘ e.toEquiv) D ≤ D.card
    rw [complexity_affine_reindex c e.toEquiv e (map_add e), hmap]
    simpa only [D, Finset.card_map, card_rectangle] using hcomplexity
  have hv : (e.symm t).2 ≠ 0 := transverse_coordinate_ne_zero e q he hparallel
  have hmix' : difference ((q : ℤ), 0) (difference (e.symm t) (c ∘ e)) = 0 := by
    change difference ((q : ℤ), 0) (difference (e.symm t) (c ∘ e.toEquiv)) = 0
    rw [difference_affine_reindex c e.toEquiv e (map_add e), e.apply_symm_apply,
      difference_affine_reindex (difference t c) e.toEquiv e (map_add e), he, hmix]
    rfl

  obtain ⟨k, hk, hp⟩ := TwoFactors.directional_period_of_latticeConvex_mixed_difference (c ∘ e) (hc.precomp e)
    D hconv hlow q hq (e.symm t) hv hmix'
  refine ⟨k, hk, ?_⟩
  rcases hp with hp | hp
  · left
    simpa only [map_zsmul, he] using
      (isPeriod_affine_reindex_iff c e.toEquiv e (map_add e) _).mp hp
  · right
    simpa only [map_zsmul, e.apply_symm_apply] using
      (isPeriod_affine_reindex_iff c e.toEquiv e (map_add e) _).mp hp

theorem two_factors (c : Configuration ℚ) (hc : FiniteRange c) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) (h t : Lattice) (hh : h ≠ 0) (ht : t ≠ 0)
    (hcomplexity : complexity c (rectangle m n) ≤ m * n)
    (hmix : difference h (difference t c) = 0) : Periodic c := by
  by_cases hparallel : h.1 * t.2 = h.2 * t.1
  · exact periodic_of_parallel_mixed_difference c hc h t hh ht hparallel hmix
  · exact TwoFactors.periodic_of_directional_period c h t hh ht
      (two_factors_nonparallel c hc m n hm hn h t hh ht hcomplexity hmix hparallel)

theorem difference_add {A : Type*} [AddCommGroup A] (h : Lattice)
    (a b : Configuration A) : difference h (a + b) = difference h a + difference h b := by
  funext z
  simp only [difference_apply, Pi.add_apply]
  abel

theorem two_periodic_summands (c a b : Configuration ℚ) (hc : FiniteRange c)
    (hsum : c = a + b) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (h t : Lattice) (hh : h ≠ 0) (ht : t ≠ 0)
    (ha : IsPeriod a h) (hb : IsPeriod b t)
    (hlow : complexity c (rectangle m n) ≤ m * n) : Periodic c := by
  apply two_factors c hc m n hm hn h t hh ht hlow
  have haz := (difference_eq_zero_iff h a).mpr ha
  have hbz := (difference_eq_zero_iff t b).mpr hb
  rw [hsum, difference_add, difference_add, difference_comm h t a, haz, hbz]
  funext z
  simp [difference_apply]

end Nivat

end

section

namespace Nivat

open Nivat.Algebra

private theorem line_filter_ne_zero_of_period_divisor (v : Lattice) (hv : v ≠ 0)
    (q : ℕ) (hq : 0 < q) (φ : Polynomial ℚ) (hdiv : φ ∣ Polynomial.X ^ q - 1) :
    lineEval v φ ≠ 0 := by
  have hdiv' : lineEval v φ ∣ monomial (q • v) - 1 := by
    simpa only [lineEval_X_pow_sub_one] using lineEval_dvd v hdiv
  intro hz
  rw [hz, zero_dvd_iff] at hdiv'
  exact monomial_sub_one_ne_zero (smul_ne_zero (Nat.ne_of_gt hq) hv) hdiv'

theorem periodic_of_periodic_line_filter (c : Configuration ℚ) (hc : FiniteRange c)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hlow : complexity c (rectangle m n) ≤ m * n)
    (v : Lattice) (hv : v ≠ 0) (q : ℕ) (hq : 0 < q)
    (φ : Polynomial ℚ) (hdiv : φ ∣ Polynomial.X ^ q - 1)
    (hfiltered : Periodic (act (lineEval v φ) c)) : Periodic c := by
  obtain ⟨t, ht, hperiod⟩ := hfiltered
  obtain ⟨ψ, hψ⟩ := hdiv
  have hkill : difference t (act (lineEval v φ) c) = 0 :=
    (difference_eq_zero_iff t _).mpr hperiod
  have hmix : difference (q • v) (difference t c) = 0 := by
    rw [difference_comm]
    rw [← act_lineEval_X_pow_sub_one v q c, hψ, map_mul,
      mul_comm (lineEval v φ) (lineEval v ψ), act_mul,
      ← act_difference_comm, hkill, act_config_zero]
  exact two_factors c hc m n hm hn (q • v) t
    (smul_ne_zero (Nat.ne_of_gt hq) hv) ht hlow hmix

theorem nivat_rational (c : Configuration ℚ) (hc : FiniteRange c)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hlow : complexity c (rectangle m n) ≤ m * n) : Periodic c := by
  classical
  have hmain (N : ℕ) :
      ∀ (c : Configuration ℚ), FiniteRange c →
      ∀ (m n : ℕ), m * n = N → 0 < m → 0 < n →
        complexity c (rectangle m n) ≤ m * n → Periodic c := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro c hc m n harea hm hn hlow
      by_cases hp : Periodic c
      · exact hp

      obtain ⟨f, hf, hfann⟩ := exists_nonzero_annihilator c hc (rectangle m n)
        (by simpa only [card_rectangle] using hlow)
      obtain ⟨x, y, e, q, _hxfin, _hyfin, hx, hy, hd, hq, hperiod, hbelow⟩ :=
        Dynamics.periodic_difference_of_nonzero_annihilator c hc hp f hf hfann

      obtain ⟨φ, _hmonic, _hdegree, hdiv, hexact⟩ :=
        exact_line_in_basis e hd hq hperiod hbelow
      have hv : e (1, 0) ≠ 0 := by
        intro hz
        have h := e.injective (hz.trans e.map_zero.symm)
        exact (show ((1, 0) : Lattice) ≠ 0 by decide) h
      let Φ := lineEval (e (1, 0)) φ
      have hΦ : Φ ≠ 0 := line_filter_ne_zero_of_period_divisor (e (1, 0)) hv q hq φ hdiv
      obtain ⟨m', n', hm', hn', hsmall, hlow'⟩ :=
        Descent.exists_smaller_low_complexity_rectangle c hc x y hx hy hd Φ hΦ hexact m n hlow
      have hfiltered : Periodic (act Φ c) :=
        ih (m' * n') (by omega) (act Φ c) (finiteRange_act Φ hc) m' n' rfl hm' hn' hlow'
      exact periodic_of_periodic_line_filter c hc m n hm hn hlow
        (e (1, 0)) hv q hq φ hdiv hfiltered
  exact hmain (m * n) c hc m n rfl hm hn hlow

theorem nivat {A : Type*} [Finite A] (c : Configuration A)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hlow : complexity c (rectangle m n) ≤ m * n) :
    ∃ h : Lattice, h ≠ 0 ∧ ∀ z : Lattice, c (z + h) = c z := by
  obtain ⟨d, hd, hcomplexity, hperiod⟩ := exists_rational_model c
  obtain ⟨h, hh, hp⟩ := nivat_rational d hd m n hm hn
    (by rw [hcomplexity]; exact hlow)
  exact ⟨h, hh, (hperiod h).mp hp⟩

end Nivat

end

section

namespace NivatSubmission

universe u

theorem nivat {A : Type u} [Finite A] (c : (ℤ × ℤ) → A)
    (hlow : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      (Set.range (fun t : ℤ × ℤ =>
        fun z : (Finset.Ico (0 : ℤ) (m : ℤ)).product
          (Finset.Ico (0 : ℤ) (n : ℤ)) =>
            c (z.1 + t))).ncard ≤ m * n) :
    ∃ h : ℤ × ℤ, h ≠ (0, 0) ∧
      ∀ z : ℤ × ℤ, c (z + h) = c z := by
  obtain ⟨m, n, hm, hn, hcomplexity⟩ := hlow
  exact Nivat.nivat c m n hm hn hcomplexity

end NivatSubmission

end

namespace OMA.NivatBridge

open OMA.S_wpc_nivat_conjecture

/-- Reindex an `m × n` pattern on `Fin m × Fin n` to the source's rectangle `[0,m) × [0,n)`. -/
def reindex {α : Type} (m n : ℕ) (p : Fin m × Fin n → α) :
    ((Finset.Ico (0 : ℤ) (m : ℤ)).product (Finset.Ico (0 : ℤ) (n : ℤ))) → α :=
  fun z => p (⟨(z.1.1).toNat, by
      have h := (Finset.mem_product.mp z.2).1
      rw [Finset.mem_Ico] at h
      omega⟩,
    ⟨(z.1.2).toNat, by
      have h := (Finset.mem_product.mp z.2).2
      rw [Finset.mem_Ico] at h
      omega⟩)

theorem reindex_injective {α : Type} (m n : ℕ) : Function.Injective (reindex (α := α) m n) := by
  intro p q h
  funext a
  have hmem : (((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)) ∈
      (Finset.Ico (0 : ℤ) (m : ℤ)).product (Finset.Ico (0 : ℤ) (n : ℤ)) := by
    refine Finset.mem_product.mpr ⟨?_, ?_⟩ <;> rw [Finset.mem_Ico] <;> simp only <;> omega
  have := congrFun h ⟨_, hmem⟩
  simp only [reindex, Int.toNat_natCast] at this
  exact this

theorem reindex_pattern {α : Type} (c : ℤ × ℤ → α) (m n : ℕ) (t : ℤ × ℤ) :
    reindex m n (pattern c m n t) =
      fun z : ((Finset.Ico (0 : ℤ) (m : ℤ)).product (Finset.Ico (0 : ℤ) (n : ℤ))) =>
        c (z.1 + t) := by
  funext z
  have h := Finset.mem_product.mp z.2
  rw [Finset.mem_Ico, Finset.mem_Ico] at h
  simp only [reindex, pattern]
  congr 1
  rw [add_comm]
  ext <;> simp <;> omega

end OMA.NivatBridge

theorem OMA.solution : type_of% @OMA.S_wpc_nivat_conjecture.main := by
  intro α _ c m n hm hn hc
  obtain ⟨h, hne, hper⟩ := NivatSubmission.nivat c ⟨m, n, hm, hn, by
    have hfun : (fun t : ℤ × ℤ =>
        fun z : ((Finset.Ico (0 : ℤ) (m : ℤ)).product (Finset.Ico (0 : ℤ) (n : ℤ))) =>
          c (z.1 + t)) =
        OMA.NivatBridge.reindex m n ∘ OMA.S_wpc_nivat_conjecture.pattern c m n := by
      funext t
      exact (OMA.NivatBridge.reindex_pattern c m n t).symm
    rw [hfun, Set.range_comp, Set.ncard_image_of_injective _ (OMA.NivatBridge.reindex_injective m n)]
    exact hc⟩
  exact ⟨h, by rintro rfl; exact hne rfl, hper⟩
