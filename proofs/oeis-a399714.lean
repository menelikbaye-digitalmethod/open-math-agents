import OMAStatements.S_oeis_a399714
import Mathlib

/-!
The change of letters z=x+y identifies admissible words with nonempty
compositions. The derivation becomes insertion of a part in every position
minus merging that part with each existing part. Prefix deletion gives a
locally nilpotent operator with scalar commutators, proving regularity of
successive singleton operators. Computing their graded quotient dimensions
and removing the unique singleton from each positive degree yields the
stated Euler-product coefficients.

The harmonic-product setting goes back to Hoffman and Tanaka. All the
operator identities and dimension counts used here are proved below.
-/


namespace OMA.A399714Composition

abbrev V := List ℕ →₀ ℚ

noncomputable abbrev basis (w : List ℕ) : V := Finsupp.single w 1

noncomputable def extend (f : List ℕ → V) : V →ₗ[ℚ] V :=
  Finsupp.lsum ℚ (fun w => (LinearMap.id (R := ℚ) (M := ℚ)).smulRight (f w))

noncomputable def prepend (a : ℕ) : V →ₗ[ℚ] V :=
  Finsupp.lmapDomain ℚ ℚ (List.cons a)

noncomputable def gapBasis (r : ℕ) : List ℕ → V
  | [] => -basis [r]
  | a :: w => prepend a (gapBasis r w) + basis ((a + r + 1) :: w) - basis (r :: a :: w)

noncomputable def gapOp (r : ℕ) : V →ₗ[ℚ] V := extend (gapBasis r)

@[simp]
theorem extend_basis (f : List ℕ → V) (w : List ℕ) : extend f (basis w) = f w := by
  simp [extend]

@[simp]
theorem prepend_basis (a : ℕ) (w : List ℕ) : prepend a (basis w) = basis (a :: w) := by
  simp [prepend]

@[simp]
theorem gapOp_single (r : ℕ) (w : List ℕ) : gapOp r (Finsupp.single w 1) = gapBasis r w :=
  extend_basis _ _

theorem basis_ext {f g : V →ₗ[ℚ] V} (h : ∀ w, f (basis w) = g (basis w)) : f = g := by
  apply Finsupp.lhom_ext
  intro w c
  have he : Finsupp.single w c = c • basis w := by simp [Finsupp.smul_single]
  rw [he, map_smul, map_smul, h]

noncomputable def dropBasis (d : ℕ) : ℕ → List ℕ → V
  | 0, w => if d = 0 then basis w else 0
  | _ + 1, [] => 0
  | k + 1, a :: w => if a + 1 ≤ d then dropBasis (d - (a + 1)) k w else 0

noncomputable def cut (d k : ℕ) : V →ₗ[ℚ] V := extend (dropBasis d k)

theorem cut_single (d k : ℕ) (w : List ℕ) : cut d k (basis w) = dropBasis d k w :=
  extend_basis _ _

theorem cut_zero (d : ℕ) (x : V) : cut d 0 x = if d = 0 then x else 0 := by
  by_cases h : d = 0
  · have hc : cut d 0 = LinearMap.id := basis_ext (by simp [cut_single, dropBasis, h])
    rw [hc, if_pos h]
    rfl
  · have hc : cut d 0 = 0 := basis_ext (by simp [cut_single, dropBasis, h])
    simp [hc, h]

theorem cut_prepend (d k a : ℕ) (x : V) :
    cut d (k+1) (prepend a x) = if a + 1 ≤ d then cut (d - (a+1)) k x else 0 := by
  by_cases h : a+1 ≤ d
  · have hc : (cut d (k+1)).comp (prepend a) = cut (d - (a+1)) k :=
      basis_ext (by simp [cut_single, dropBasis, h])
    simpa [h] using LinearMap.congr_fun hc x
  · have hc : (cut d (k+1)).comp (prepend a) = 0 :=
      basis_ext (by simp [cut_single, dropBasis, h])
    simpa [h] using LinearMap.congr_fun hc x

@[simp] theorem cut_nil (d k : ℕ) : cut d (k+1) (basis []) = 0 := by
  rw [cut_single, dropBasis]

theorem cut_cons (d k a : ℕ) (w : List ℕ) :
    cut d (k+1) (basis (a :: w)) =
      if a+1 ≤ d then cut (d - (a+1)) k (basis w) else 0 := by
  rw [← prepend_basis, cut_prepend]

theorem cut_gap_basis (d k r : ℕ) (w : List ℕ) :
    cut d k (gapOp r (basis w)) - gapOp r (cut d k (basis w)) =
      (if r + 1 ≤ d then (k : ℚ) •
        (cut (d - (r + 1)) k (basis w) - cut (d - (r + 1)) (k - 1) (basis w)) else 0) := by
  induction k generalizing d w with
  | zero => by_cases hd : d = 0 <;> simp [cut_zero, hd]
  | succ k ih =>
    cases w with
    | nil =>
      rw [gapOp_single, gapBasis, map_neg, cut_cons, cut_nil, map_zero, sub_zero]
      cases k with
      | zero => by_cases h : r+1 ≤ d <;> simp [h]
      | succ k => by_cases h : r+1 ≤ d <;> simp [h]
    | cons a w =>
      have expand :
          cut d (k+1) (gapOp r (basis (a :: w))) - gapOp r (cut d (k+1) (basis (a :: w))) =
          (if a+1 ≤ d then
            cut (d-(a+1)) k (gapOp r (basis w)) - gapOp r (cut (d-(a+1)) k (basis w))
            else 0) +
          cut d (k+1) (basis ((a+r+1) :: w)) -
          cut d (k+1) (basis (r :: a :: w)) := by
        rw [gapOp_single, gapBasis, map_sub, map_add, cut_prepend, cut_cons d k a w, ← gapOp_single]
        by_cases h : a+1 ≤ d <;> simp only [h, if_true, if_false, map_zero, zero_sub, sub_zero] <;> abel
      rw [expand, ih, cut_cons d k (a+r+1), cut_cons d k r]
      by_cases hr : r+1 ≤ d
      · rw [if_pos hr, if_pos hr, cut_cons (d-(r+1)) k a w]
        by_cases hm : a+r+1+1 ≤ d
        · have ha : a+1 ≤ d := by omega
          have hr' : r+1 ≤ d-(a+1) := by omega
          have ha' : a+1 ≤ d-(r+1) := by omega
          have he : d-(a+r+1+1) = d-(r+1)-(a+1) := by omega
          have he' : d-(a+1)-(r+1) = d-(r+1)-(a+1) := by omega
          rw [if_pos ha, if_pos hr', if_pos hm, if_pos ha', he, he']
          cases k with
          | zero => simp
          | succ k =>
            simp only [cut_cons (d-(r+1)) k a w, if_pos ha', Nat.add_sub_cancel, Nat.cast_succ]
            module
        · have hr' : ¬r+1 ≤ d-(a+1) := by omega
          have ha' : ¬a+1 ≤ d-(r+1) := by omega
          rw [if_neg hr', if_neg hm, if_neg ha']
          simp only [ite_self, zero_add]
          cases k with
          | zero => simp
          | succ k => simp [cut_cons, ha']
      · have hr' : ¬r+1 ≤ d-(a+1) := by omega
        have hm : ¬a+r+1+1 ≤ d := by omega
        simp [hr, hr', hm]

theorem cut_gap (d k r : ℕ) (x : V) :
    cut d k (gapOp r x) - gapOp r (cut d k x) =
      (if r + 1 ≤ d then (k : ℚ) •
        (cut (d - (r + 1)) k x - cut (d - (r + 1)) (k - 1) x) else 0) := by
  have he : (cut d k).comp (gapOp r) - (gapOp r).comp (cut d k) =
      if r + 1 ≤ d then (k : ℚ) •
        (cut (d - (r + 1)) k - cut (d - (r + 1)) (k - 1)) else 0 := by
    apply basis_ext
    intro w
    by_cases h : r+1 ≤ d <;>
      simpa [h, LinearMap.sub_apply] using cut_gap_basis d k r w
  by_cases h : r+1 ≤ d <;>
    simpa [h, LinearMap.sub_apply] using LinearMap.congr_fun he x

theorem cut_eq_zero_of_lt {d k : ℕ} (h : d < k) (x : V) : cut d k x = 0 := by
  suffices cut d k = 0 by simp [this]
  apply basis_ext
  intro w
  induction k generalizing d w with
  | zero => omega
  | succ k ih =>
    cases w with
    | nil => simp
    | cons a w =>
      rw [cut_cons]
      by_cases ha : a+1 ≤ d
      · rw [if_pos ha, ih (by omega)] <;> simp
      · simp [ha]

noncomputable def delete (d : ℕ) : V →ₗ[ℚ] V :=
  -∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℚ)⁻¹ • cut d (k + 1)

theorem delete_gap (d r : ℕ) (x : V) :
    delete d (gapOp r x) - gapOp r (delete d x) = if d = r + 1 then x else 0 := by
  have hcalc :
      delete d (gapOp r x) - gapOp r (delete d x) =
        -∑ k ∈ Finset.range d, ((k+1 : ℕ) : ℚ)⁻¹ •
          (cut d (k+1) (gapOp r x) - gapOp r (cut d (k+1) x)) := by
    simp only [delete, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_neg, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hcalc]
  by_cases h : r+1 ≤ d
  · have he : d - (r+1) < d := by omega
    simp only [cut_gap, h, if_true, Nat.add_sub_cancel, ← mul_smul]
    have hh (k : ℕ) : (((k+1 : ℕ) : ℚ)⁻¹ * ((k+1 : ℕ) : ℚ)) = 1 := by
      exact inv_mul_cancel₀ (by positivity)
    simp only [hh, one_smul]
    rw [Finset.sum_range_sub (fun k => cut (d - (r + 1)) k x) d,
      cut_eq_zero_of_lt he, zero_sub, neg_neg, cut_zero]
    by_cases hEq : d = r + 1
    · simp [hEq]
    · have hNe : d - (r+1) ≠ 0 := by omega
      simp [hEq, hNe]
  · have hn : d ≠ r+1 := by omega
    simp [cut_gap, h, hn]

theorem gapOp_prepend (r a : ℕ) (x : V) :
    gapOp r (prepend a x) = prepend a (gapOp r x) + prepend (a+r+1) x - prepend r (prepend a x) := by
  have h : (gapOp r).comp (prepend a) =
      (prepend a).comp (gapOp r) + prepend (a+r+1) - (prepend r).comp (prepend a) := by
    apply basis_ext
    intro w
    simp [LinearMap.add_apply, LinearMap.sub_apply, gapBasis]
  exact LinearMap.congr_fun h x

theorem gap_commute (r s : ℕ) (x : V) : gapOp r (gapOp s x) = gapOp s (gapOp r x) := by
  have h : (gapOp r).comp (gapOp s) = (gapOp s).comp (gapOp r) := by
    apply basis_ext
    intro w
    change gapOp r (gapOp s (basis w)) = gapOp s (gapOp r (basis w))
    induction w with
    | nil =>
      simp only [gapOp_single, gapBasis, map_neg, map_sub, map_add, prepend_basis]
      rw [show s+r+1=r+s+1 by omega]
      abel
    | cons a w ih =>
      rw [← prepend_basis]
      simp only [gapOp_prepend, map_sub, map_add]
      rw [ih, show a+s+1+r+1 = a+r+1+s+1 by omega, show s+r+1=r+s+1 by omega]
      abel
  exact LinearMap.congr_fun h x

def weight : List ℕ → ℕ
  | [] => 0
  | a::w => a+1+weight w

noncomputable def grade (m : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ (basis '' {w | weight w = m})

theorem basis_mem_grade (w : List ℕ) : basis w ∈ grade (weight w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

theorem prepend_grade (a m : ℕ) (x : V) (hx : x ∈ grade m) :
    prepend a x ∈ grade (a+1+m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change weight w = m at hw
    rw [prepend_basis, ← hw, ← weight]
    exact basis_mem_grade _
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | smul c u hu ihu =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ihu

theorem gap_basis_grade (r : ℕ) (w : List ℕ) :
    gapBasis r w ∈ grade (weight w + (r+1)) := by
  induction w with
  | nil => simpa [gapBasis, weight] using (Submodule.neg_mem _ (basis_mem_grade [r]))
  | cons a w ih =>
    rw [gapBasis, weight]
    have h1 := prepend_grade a _ _ ih
    have h2 := basis_mem_grade ((a+r+1)::w)
    have h3 := basis_mem_grade (r::a::w)
    simp only [weight] at h2 h3
    rw [show a+1+(weight w+(r+1)) = a+1+weight w+(r+1) by omega] at h1
    rw [show a+r+1+1+weight w = a+1+weight w+(r+1) by omega] at h2
    rw [show r+1+(a+1+weight w) = a+1+weight w+(r+1) by omega] at h3
    exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3

theorem gap_grade (r m : ℕ) (x : V) (hx : x ∈ grade m) :
    gapOp r x ∈ grade (m+(r+1)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change weight w = m at hw
    rw [gapOp_single, ← hw]
    exact gap_basis_grade r w
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact Submodule.add_mem _ ihu ihv
  | smul c u hu ihu =>
    rw [map_smul]
    exact Submodule.smul_mem _ _ ihu

theorem cut_basis_grade (d k : ℕ) (w : List ℕ) :
    cut d k (basis w) ∈ grade (weight w - d) ∧
      (weight w < d → cut d k (basis w) = 0) := by
  induction k generalizing d w with
  | zero =>
    rw [cut_zero]
    by_cases h : d = 0
    · subst d
      simp [basis_mem_grade]
    · simp [h]
  | succ k ih =>
    cases w with
    | nil => simp
    | cons a w =>
      rw [cut_cons]
      by_cases ha : a+1 ≤ d
      · rw [if_pos ha]
        have hw : weight (a::w) - d = weight w - (d - (a+1)) := by simp [weight]; omega
        rw [hw]
        refine ⟨(ih _ _).1, fun h => (ih _ _).2 ?_⟩
        simp only [weight] at h
        omega
      · simp [ha]

theorem cut_grade (d k m : ℕ) (x : V) (hx : x ∈ grade m) :
    cut d k x ∈ grade (m - d) ∧ (m < d → cut d k x = 0) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change weight w = m at hw
    simpa [hw] using cut_basis_grade d k w
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ ihu.1 ihv.1, fun h => by rw [ihu.2 h, ihv.2 h, add_zero]⟩
  | smul c u hu ihu =>
    rw [map_smul]
    exact ⟨Submodule.smul_mem _ _ ihu.1, fun h => by rw [ihu.2 h, smul_zero]⟩

theorem delete_grade (d m : ℕ) (x : V) (hx : x ∈ grade m) :
    delete d x ∈ grade (m - d) ∧ (m < d → delete d x = 0) := by
  simp only [delete, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact ⟨(grade _).neg_mem ((grade _).sum_mem fun k _ =>
    (grade _).smul_mem _ (cut_grade d (k+1) m x hx).1), fun h => by
      simp [(cut_grade d _ m x hx).2 h]⟩

theorem delete_iterate_kills {d m : ℕ} (hd : 0 < d) {x : V} (hx : x ∈ grade m) :
    (delete d)^[m+1] x = 0 := by
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    cases m with
    | zero =>
      simpa using (delete_grade d 0 x hx).2 hd
    | succ m =>
      rw [Function.iterate_succ_apply]
      have hg := delete_grade d (m+1) x hx
      by_cases hh : m+1 < d
      · rw [hg.2 hh]
        simp
      · have H := ih ((m+1)-d) (by omega) hg.1
        have he : m+1 = (m+1-((m+1)-d+1))+((m+1)-d+1) := by omega
        rw [he, Function.iterate_add_apply, H]
        simp

theorem shift_iterate {D T : V →ₗ[ℚ] V} (h : ∀ x, D (T x) = T (D x) + x) (k : ℕ) (x : V) :
    D^[k+1] (T x) = T (D^[k+1] x) + ((k+1 : ℕ) : ℚ) • D^[k] x := by
  induction k with
  | zero => simpa using h x
  | succ k ih =>
    calc
      D^[k+1+1] (T x) = D (D^[k+1] (T x)) := Function.iterate_succ_apply' ..
      _ = D (T (D^[k+1] x) + ((k+1 : ℕ) : ℚ) • D^[k] x) := by rw [ih]
      _ = T (D^[k+1+1] x) + ((k+1+1 : ℕ) : ℚ) • D^[k+1] x := by
        rw [map_add, map_smul, h,
          Function.iterate_succ_apply' D (k+1) x,
          Function.iterate_succ_apply' D k x]
        push_cast
        module

theorem iterate_mem (W : Submodule ℚ V) (D : V →ₗ[ℚ] V)
    (hD : ∀ x ∈ W, D x ∈ W) (k : ℕ) {x : V} (hx : x ∈ W) : D^[k] x ∈ W := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hD _ ih

theorem injective_mod_slice (W : Submodule ℚ V) {D T : V →ₗ[ℚ] V}
    (hD : ∀ x ∈ W, D x ∈ W) (hT : ∀ x ∈ W, T x ∈ W)
    (h : ∀ x, D (T x) = T (D x) + x) {x : V} (hex : ∃ k, D^[k] x ∈ W)
    (hx : T x ∈ W) : x ∈ W := by
  classical
  match hk : Nat.find hex with
  | 0 =>
    have hm := Nat.find_spec hex
    simpa [hk] using hm
  | k+1 =>
    have hm : D^[k+1] x ∈ W := by simpa only [hk] using Nat.find_spec hex
    have ha : D^[k+1] (T x) ∈ W := iterate_mem W D hD _ hx
    have hb := W.sub_mem ha (hT _ hm)
    rw [shift_iterate h, add_sub_cancel_left] at hb
    have hne : ((k+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hc := W.smul_mem (((k+1 : ℕ) : ℚ)⁻¹) hb
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hc
    exact (Nat.find_min hex (by omega : k < Nat.find hex) hc).elim

noncomputable def earlier (j : ℕ) : Submodule ℚ V :=
  ⨆ r : Fin j, LinearMap.range (gapOp r)

theorem earlier_stable_gap (j s : ℕ) (x : V) (hx : x ∈ earlier j) : gapOp s x ∈ earlier j := by
  refine Submodule.iSup_induction (motive := fun u => gapOp s u ∈ earlier j) _ hx ?_ ?_ ?_
  · intro r y hy
    obtain ⟨z, rfl⟩ := hy
    rw [gap_commute]
    exact (le_iSup (fun r : Fin j => LinearMap.range (gapOp r)) r) ⟨gapOp s z, rfl⟩
  · simp
  · intro y z hy hz
    rw [map_add]
    exact (earlier j).add_mem hy hz

theorem earlier_stable_delete (j : ℕ) (x : V) (hx : x ∈ earlier j) : delete (j+1) x ∈ earlier j := by
  refine Submodule.iSup_induction (motive := fun u => delete (j+1) u ∈ earlier j) _ hx ?_ ?_ ?_
  · intro r y hy
    obtain ⟨z, rfl⟩ := hy
    have hne : j+1 ≠ (r : ℕ)+1 := by have := r.isLt; omega
    have he := delete_gap (j+1) r z
    rw [if_neg hne, sub_eq_zero] at he
    rw [he]
    exact (le_iSup (fun r : Fin j => LinearMap.range (gapOp r)) r) ⟨delete (j+1) z, rfl⟩
  · simp
  · intro y z hy hz
    rw [map_add]
    exact (earlier j).add_mem hy hz

theorem earlier_mem_of_gap {j m : ℕ} {x : V} (hw : x ∈ grade m)
    (hx : gapOp j x ∈ earlier j) : x ∈ earlier j := by
  apply injective_mod_slice (earlier j) (D := delete (j+1)) (T := gapOp j)
    (earlier_stable_delete j) (earlier_stable_gap j j) _ _ hx
  · intro y
    have h := delete_gap (j+1) j y
    rw [if_pos rfl, sub_eq_iff_eq_add] at h
    simpa only [add_comm] using h
  · use m+1
    rw [delete_iterate_kills (d := j+1) (Nat.succ_pos j) hw]
    exact (earlier j).zero_mem

theorem weight_eq_sum_add_one (w : List ℕ) :
    weight w = (w.map (·+1)).sum := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [weight, ih]

noncomputable def compositionEquiv (m : ℕ) : {w : List ℕ // weight w = m} ≃ Composition m where
  toFun w :=
    ⟨w.val.map (·+1),
     by
       intro a ha
       obtain ⟨b, _, hb⟩ := List.mem_map.mp ha
       omega,
     (weight_eq_sum_add_one w.val).symm.trans w.property⟩
  invFun c :=
    ⟨c.blocks.map (·-1), by
     have he : (c.blocks.map (·-1)).map (·+1) = c.blocks := by
       rw [List.map_map]
       conv_rhs => rw [← List.map_id (l := c.blocks)]
       apply List.map_congr_left
       intro a ha
       have hp := c.blocks_pos ha
       simp [Function.comp_def]
       omega
     rw [weight_eq_sum_add_one, he, c.blocks_sum]⟩
  left_inv w := by
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  right_inv c := by
    apply Composition.ext
    dsimp
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (l := c.blocks)]
    apply List.map_congr_left
    intro a ha
    have hp := c.blocks_pos ha
    simp [Function.comp_def]
    omega

noncomputable instance (m : ℕ) : Fintype {w : List ℕ // weight w = m} :=
  Fintype.ofEquiv (Composition m) (compositionEquiv m).symm

noncomputable def gradeEquiv (m : ℕ) : grade m ≃ₗ[ℚ] ({w : List ℕ // weight w = m} →₀ ℚ) := by
  rw [grade, ← Finsupp.supported_eq_span_single]
  exact Finsupp.supportedEquivFinsupp _

noncomputable instance (m : ℕ) : FiniteDimensional ℚ (grade m) :=
  FiniteDimensional.of_injective (gradeEquiv m).toLinearMap (gradeEquiv m).injective

theorem finrank_grade (m : ℕ) : Module.finrank ℚ (grade m) = 2^(m-1) := by
  rw [(gradeEquiv m).finrank_eq, Module.finrank_finsupp_self]
  exact (Fintype.card_congr (compositionEquiv m)).trans (composition_card m)

noncomputable def project (m : ℕ) : V →ₗ[ℚ] V :=
  extend (fun w => if weight w = m then basis w else 0)

theorem project_grade (m : ℕ) (x : V) : project m x ∈ grade m := by
  refine Finsupp.induction_linear x ?_ ?_ ?_
  · simp
  · intro u v hu hv
    rw [map_add]
    exact (grade m).add_mem hu hv
  · intro w c
    have he : Finsupp.single w c = c • basis w := by simp [Finsupp.smul_single]
    rw [he, map_smul, project, extend_basis]
    apply (grade m).smul_mem
    by_cases h : weight w = m
    · rw [if_pos h, ← h]
      exact basis_mem_grade w
    · simp [h]

theorem project_of_grade (n m : ℕ) (x : V) (hx : x ∈ grade n) :
    project m x = if n=m then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    change weight w = n at hw
    rw [project, extend_basis, hw]
  | zero => simp
  | add u v hu hv ihu ihv =>
    rw [map_add, ihu, ihv]
    by_cases h : n=m <;> simp [h]
  | smul c u hu ihu =>
    rw [map_smul, ihu]
    by_cases h : n=m <;> simp [h]

theorem project_gap (m r : ℕ) (x : V) :
    project m (gapOp r x) = if r+1 ≤ m then gapOp r (project (m-(r+1)) x) else 0 := by
  have hlin : (project m).comp (gapOp r) =
      if r+1 ≤ m then (gapOp r).comp (project (m-(r+1))) else 0 := by
    apply basis_ext
    intro w
    simp only [LinearMap.comp_apply]
    rw [project_of_grade _ _ _ (gap_grade r _ _ (basis_mem_grade w))]
    by_cases hr : r+1 ≤ m
    · have hiff : weight w+(r+1)=m ↔ weight w=m-(r+1) := by omega
      simp only [hr, if_true, LinearMap.comp_apply, project, extend_basis, hiff]
      by_cases h : weight w = m-(r+1) <;> simp [h]
    · have hne : weight w+(r+1) ≠ m := by omega
      simp [hr, hne]
  by_cases h : r+1 ≤ m <;> simpa [h] using LinearMap.congr_fun hlin x

theorem earlier_succ (j : ℕ) : earlier (j+1) = earlier j ⊔ LinearMap.range (gapOp j) := by
  apply le_antisymm
  · refine iSup_le fun r => ?_
    by_cases h : (r : ℕ) < j
    · exact (le_iSup (fun k : Fin j => LinearMap.range (gapOp k)) ⟨r, h⟩).trans le_sup_left
    · have hEq : (r : ℕ) = j := by have := r.isLt; omega
      simp [hEq]
  · apply sup_le
    · exact iSup_le fun r => le_iSup_of_le (⟨r, by have := r.isLt; omega⟩ : Fin (j+1)) le_rfl
    · exact le_iSup_of_le (⟨j, by omega⟩ : Fin (j+1)) le_rfl

noncomputable def piece (j m : ℕ) : Submodule ℚ V := grade m ⊓ earlier j

noncomputable def images (j m : ℕ) : Submodule ℚ V :=
  ⨆ r : Fin j, if (r : ℕ)+1 ≤ m then (grade (m-((r : ℕ)+1))).map (gapOp r) else ⊥

theorem piece_eq_images_cond (j m : ℕ) : piece j m = images j m := by
  apply le_antisymm
  · intro x hx
    change x ∈ grade m ∧ x ∈ earlier j at hx
    have hi : project m x ∈ images j m := by
      refine Submodule.iSup_induction (motive := fun u => project m u ∈ images j m) _ hx.2 ?_ ?_ ?_
      · intro r y hy
        obtain ⟨z, rfl⟩ := hy
        rw [project_gap]
        apply le_iSup (fun r : Fin j => if (r : ℕ)+1 ≤ m then (grade (m-((r : ℕ)+1))).map (gapOp r) else ⊥) r
        by_cases h : (r : ℕ)+1 ≤ m
        · rw [if_pos h, if_pos h]
          exact ⟨project _ z, project_grade _ z, rfl⟩
        · simp [h]
      · simp
      · intro y z hy hz
        rw [map_add]
        exact (images j m).add_mem hy hz
    simpa [project_of_grade _ _ _ hx.1] using hi
  · apply iSup_le
    intro r
    by_cases h : (r : ℕ)+1 ≤ m
    · rw [if_pos h]
      intro x hx
      obtain ⟨z, hz, rfl⟩ := hx
      have hgrade := gap_grade r _ _ hz
      rw [Nat.sub_add_cancel h] at hgrade
      exact ⟨hgrade, (le_iSup (fun r : Fin j => LinearMap.range (gapOp r)) r) ⟨z, rfl⟩⟩
    · simp [h]

theorem piece_eq_images {j m : ℕ} (h : j ≤ m) :
    piece j m = ⨆ r : Fin j, (grade (m-((r : ℕ)+1))).map (gapOp r) := by
  rw [piece_eq_images_cond, images]
  congr 1
  funext r
  rw [if_pos (by have := r.isLt; omega)]

theorem piece_succ (j m : ℕ) :
    piece (j+1) m = piece j m ⊔
      if j+1 ≤ m then (grade (m-(j+1))).map (gapOp j) else ⊥ := by
  simp only [piece_eq_images_cond, images]
  apply le_antisymm
  · refine iSup_le fun r => ?_
    by_cases h : (r : ℕ) < j
    · exact (le_iSup
        (fun k : Fin j => if (k : ℕ)+1 ≤ m then (grade (m-((k : ℕ)+1))).map (gapOp k) else ⊥)
        ⟨r, h⟩).trans le_sup_left
    · have hEq : (r : ℕ) = j := by have := r.isLt; omega
      simp only [hEq]
      exact le_sup_right
  · apply sup_le
    · exact iSup_le fun r => le_iSup_of_le (⟨r, by have := r.isLt; omega⟩ : Fin (j+1)) le_rfl
    · exact le_iSup_of_le (⟨j, by omega⟩ : Fin (j+1)) le_rfl

theorem piece_inf_map (j m : ℕ) (hm : j+1 ≤ m) :
    piece j m ⊓ (grade (m-(j+1))).map (gapOp j) =
      (piece j (m-(j+1))).map (gapOp j) := by
  ext x
  constructor
  · rintro ⟨hx, z, hz, rfl⟩
    exact ⟨z, ⟨hz, earlier_mem_of_gap hz hx.2⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hg := gap_grade j _ _ hz.1
    rw [Nat.sub_add_cancel hm] at hg
    exact ⟨⟨hg, earlier_stable_gap j j _ hz.2⟩, ⟨z, hz.1, rfl⟩⟩

theorem gap_kernel_on_grade {j m : ℕ} {x : V} (hw : x ∈ grade m) (hx : gapOp j x = 0) :
    x = 0 := by
  have h : x ∈ (⊥ : Submodule ℚ V) := by
    apply injective_mod_slice ⊥ (D := delete (j+1)) (T := gapOp j) _ _ _ _ (by simp [hx])
    · intro y hy
      have he : y = 0 := hy
      simp [he]
    · intro y hy
      have he : y = 0 := hy
      simp [he]
    · intro y
      have he := delete_gap (j+1) j y
      rw [if_pos rfl, sub_eq_iff_eq_add] at he
      simpa only [add_comm] using he
    · exact ⟨m+1, by simp [delete_iterate_kills (Nat.succ_pos j) hw]⟩
  exact h

theorem finrank_map_of_le_grade (j m : ℕ) (A : Submodule ℚ V) (hA : A ≤ grade m) :
    Module.finrank ℚ (A.map (gapOp j)) = Module.finrank ℚ A := by
  let f := (gapOp j).domRestrict A
  have hinj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    apply Subtype.ext
    change (x : V) = 0
    exact gap_kernel_on_grade (hA x.property) hx
  rw [← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective f hinj).finrank_eq.symm

noncomputable instance (j m : ℕ) : FiniteDimensional ℚ (piece j m) :=
  FiniteDimensional.of_injective (Submodule.inclusion (inf_le_left : piece j m ≤ grade m))
    (Submodule.inclusion_injective _)

noncomputable def qdim (j m : ℕ) : ℤ :=
  (Module.finrank ℚ (grade m) : ℤ) - Module.finrank ℚ (piece j m)

theorem qdim_zero_left (m : ℕ) : qdim 0 m = (2 : ℤ)^(m-1) := by
  have he : piece 0 m = ⊥ := by
    rw [piece_eq_images_cond]
    apply le_antisymm ?_ bot_le
    exact iSup_le fun r : Fin 0 => Fin.elim0 r
  have hf := congrArg (fun A : Submodule ℚ V => Module.finrank ℚ A) he
  simp [qdim, hf, finrank_grade]

theorem qdim_zero_right (j : ℕ) : qdim j 0 = 1 := by
  simp [qdim, piece_eq_images_cond, images, finrank_grade]

theorem qdim_succ (j m : ℕ) :
    qdim (j+1) m = qdim j m - (if j+1 ≤ m then qdim j (m-(j+1)) else 0) := by
  have he := piece_succ j m
  by_cases h : j+1 ≤ m
  · rw [if_pos h] at he
    have hp := congrArg (fun A : Submodule ℚ V => Module.finrank ℚ A) he
    simp only [qdim, h, if_true, hp]
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (piece j m)
      ((grade (m-(j+1))).map (gapOp j))
    rw [piece_inf_map j m h,
      finrank_map_of_le_grade j (m-(j+1)) (piece j (m-(j+1))) inf_le_left,
      finrank_map_of_le_grade j (m-(j+1)) (grade (m-(j+1))) le_rfl] at hr
    omega
  · rw [if_neg h, sup_bot_eq] at he
    have hp := congrArg (fun A : Submodule ℚ V => Module.finrank ℚ A) he
    simp [qdim, h, hp]

theorem qdim_singleton (m : ℕ) (hm : 0 < m) : qdim (m-1) m = qdim m m + 1 := by
  have hr := qdim_succ (m-1) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), if_pos le_rfl, Nat.sub_self, qdim_zero_right] at hr
  omega

end OMA.A399714Composition

namespace DerivationRanks
noncomputable section
open OMA.S_oeis_a399714

theorem word_append (u v : List Bool) : word (u ++ v) = word u * word v := by
  unfold word
  rw [← map_mul]
  rfl

theorem word_nil : word [] = 1 := by
  unfold word
  exact map_one _

def dx (r : ℕ) (b : Bool) : Words := if b then -imageOfX r else imageOfX r

theorem deriv_cons (r : ℕ) (b : Bool) (w : List Bool) :
    derivation r (b :: w) = dx r b * word w + word [b] * derivation r w := by
  unfold derivation
  rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
  simp only [List.take_zero, word_nil, one_mul, List.getElem!_cons_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [List.take_succ_cons, List.drop_succ_cons, List.getElem!_cons_succ]
  rw [show b :: w.take i = [b] ++ w.take i from rfl, word_append]
  simp [mul_assoc]

abbrev Xw : Words := word [false]
abbrev Yw : Words := word [true]
abbrev Zw : Words := Xw + Yw
abbrev Jet := TrivSqZeroExt Words Words

def subst {A : Type*} [Semiring A] [Algebra ℚ A] (f : Bool → A) : Words →ₐ[ℚ] A :=
  MonoidAlgebra.lift ℚ A (FreeMonoid Bool) (FreeMonoid.lift f)

theorem subst_word {A : Type*} [Semiring A] [Algebra ℚ A] (f : Bool → A) (w : List Bool) :
    subst f (word w) = (w.map f).prod := by
  unfold subst word
  rw [MonoidAlgebra.lift_of, FreeMonoid.lift_ofList]

def jetLetter (r : ℕ) (b : Bool) : Jet := TrivSqZeroExt.inl (word [b]) + TrivSqZeroExt.inr (dx r b)

def J (r : ℕ) : Words →ₐ[ℚ] Jet :=
  subst (jetLetter r)

theorem J_word (r : ℕ) (w : List Bool) :
    (J r (word w)).fst = word w ∧ (J r (word w)).snd = derivation r w := by
  induction w with
  | nil => simp [J, subst_word, word_nil, derivation]
  | cons b w ih =>
    rw [show b :: w = [b] ++ w from rfl, word_append, map_mul]
    have hb : J r (word [b]) = jetLetter r b := by unfold J; rw [subst_word]; simp
    simp only [hb, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ih.1, ih.2]
    constructor
    · simp [jetLetter]
    · change _ = derivation r (b :: w)
      rw [deriv_cons]
      simp [jetLetter, add_comm, MulOpposite.smul_eq_mul_unop, smul_eq_mul]

theorem J_fst (r : ℕ) (u : Words) : (J r u).fst = u := by
  refine MonoidAlgebra.induction_on (motive := fun t => (J r t).fst = t) u ?_ ?_ ?_
  · intro g
    exact (J_word r g.toList).1
  · intro a b ha hb
    simpa only [map_add, TrivSqZeroExt.fst_add, ha, hb]
  · intro a b hb
    simpa only [map_smul, TrivSqZeroExt.fst_smul, hb]

def D (r : ℕ) : Words →ₗ[ℚ] Words :=
  { toFun := fun u => (J r u).snd
    map_add' := by simp
    map_smul' := by simp }

theorem D_mul (r : ℕ) (u v : Words) :
    D r (u*v) = D r u * v + u * D r v := by
  change (J r (u * v)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, J_fst, J_fst]
  exact add_comm _ _

theorem D_X (r : ℕ) : D r Xw = imageOfX r := by
  change (J r (word [false])).snd = _
  unfold J
  rw [subst_word]
  simp [jetLetter, dx]

theorem D_Y (r : ℕ) : D r Yw = -imageOfX r := by
  change (J r (word [true])).snd = _
  unfold J
  rw [subst_word]
  simp [jetLetter, dx]

theorem D_Z (r : ℕ) : D r Zw = 0 := by rw [map_add,D_X,D_Y,add_neg_cancel]

theorem D_Zpow (r a : ℕ) : D r (Zw ^ a) = 0 := by
  induction a with
  | zero => change (J r (Zw ^ 0)).snd = 0; simp
  | succ a ih => rw [pow_succ,D_mul,ih,D_Z,zero_mul,mul_zero,zero_add]

open OMA.A399714Composition

def block (a : ℕ) : Words := Zw ^ a * Yw

def tailWord : List ℕ → Words
  | [] => 1
  | a :: w => block a * tailWord w

def evalTail : V →ₗ[ℚ] Words :=
  Finsupp.lsum ℚ (fun w => (LinearMap.id (R := ℚ) (M := ℚ)).smulRight (tailWord w))

@[simp] theorem evalTail_basis (w : List ℕ) : evalTail (basis w) = tailWord w := by simp [evalTail]

theorem evalTail_prepend (a : ℕ) (v : V) :
    evalTail (prepend a v) = block a * evalTail v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single w q =>
    rw [show Finsupp.single w q = q • basis w by simp [basis]]
    simp only [map_smul, prepend_basis, evalTail_basis, tailWord, mul_smul_comm]

theorem D_block (r a : ℕ) :
    D (r+1) (block a) = block a * block r - block (a+r+1) := by
  rw [block, D_mul, D_Zpow, D_Y]
  simp only [zero_mul, zero_add, imageOfX, Nat.add_one_sub_one]
  change Zw^a * -(Xw * Zw^r * Yw) = (Zw^a * Yw) * (Zw^r * Yw) - Zw^(a+r+1) * Yw
  rw [show a+r+1 = a+1+r by omega, pow_add, pow_succ]
  change _ = _ - (Zw ^ a * (Xw + Yw) * Zw ^ r) * Yw
  noncomm_ring

theorem tail_action (r : ℕ) (w : List ℕ) :
    D (r+1) (tailWord w) + block r * tailWord w = -evalTail (gapBasis r w) := by
  induction w with
  | nil =>
    have h : D (r+1) 1 = 0 := by change (J _ 1).snd = 0; simp
    simp [tailWord, gapBasis, h]
  | cons a w ih =>
    simp only [tailWord, D_mul, D_block, gapBasis, map_sub, map_add, evalTail_basis,
      evalTail_prepend, tailWord]
    rw [show evalTail (gapBasis r w) = -(D (r+1) (tailWord w) + block r * tailWord w) by rw [ih, neg_neg]]
    noncomm_ring

def encode : V →ₗ[ℚ] Words := (LinearMap.mulLeft ℚ Xw).comp evalTail

theorem encode_apply (v : V) : encode v = Xw * evalTail v := rfl

theorem conjugate (r : ℕ) (w : List ℕ) :
    D (r+1) (encode (basis w)) = -encode (gapBasis r w) := by
  rw [encode_apply, encode_apply, evalTail_basis, D_mul, D_X]
  have h := tail_action r w
  rw [show evalTail (gapBasis r w) = -(D (r+1) (tailWord w) + block r * tailWord w) by rw [h, neg_neg]]
  simp only [imageOfX, Nat.add_one_sub_one, block]
  noncomm_ring

def raw : List ℕ → List Bool
  | [] => []
  | a :: w => List.replicate a false ++ true :: raw w

def unpack : List Bool → ℕ → List ℕ
  | [], _ => []
  | false :: w, k => unpack w (k+1)
  | true :: w, k => k :: unpack w 0

theorem unpack_run (a k : ℕ) (w : List Bool) :
    unpack (List.replicate a false ++ true :: w) k = (k+a) :: unpack w 0 := by
  induction a generalizing k with
  | zero => simp [unpack]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append]
    change unpack (List.replicate a false ++ true :: w) (k+1) = _
    rw [ih]
    congr 1
    omega

theorem unpack_raw (w : List ℕ) : unpack (raw w) 0 = w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [raw,unpack_run,ih]

theorem raw_injective : Function.Injective raw := by
  intro u v h
  simpa only [unpack_raw] using congrArg (fun l => unpack l 0) h

def changeLetters (b : Bool) : Words := if b then Yw else Zw
def undoLetters (b : Bool) : Words := if b then Yw else Xw-Yw

theorem undo_change (u : Words) : subst undoLetters (subst changeLetters u) = u := by
  refine MonoidAlgebra.induction_on (motive := fun t => subst undoLetters (subst changeLetters t) = t) u ?_ ?_ ?_
  · intro g
    change subst undoLetters (subst changeLetters (word g.toList)) = word g.toList
    generalize g.toList = w
    induction w with
    | nil => simp [word_nil]
    | cons b w ih =>
      rw [show b::w = [b] ++ w from rfl, word_append, map_mul, map_mul, ih]
      congr 1
      rw [subst_word]
      cases b <;> simp [changeLetters, Zw, Xw, Yw, subst_word, undoLetters]
  · intro a b ha hb
    simp [map_add, ha, hb]
  · intro c b hb
    simp [map_smul, hb]

theorem change_raw (w : List ℕ) : subst changeLetters (word (raw w)) = tailWord w := by
  induction w with
  | nil => simp [raw, tailWord,word_nil]
  | cons a w ih =>
    simp only [raw, word_append, map_mul, tailWord]
    rw [show true :: raw w = [true] ++ raw w from rfl, word_append, map_mul, ih]
    simp [subst_word, changeLetters, block, mul_assoc, List.prod_replicate]

def rawLinear : V →ₗ[ℚ] Words :=
  (MonoidAlgebra.coeffLinearEquiv ℚ).symm.toLinearMap.comp
    (Finsupp.lmapDomain ℚ ℚ (fun w => FreeMonoid.ofList (raw w)))

@[simp] theorem rawLinear_basis (w : List ℕ) : rawLinear (basis w) = word (raw w) := by
  simp [rawLinear, basis, word, MonoidAlgebra.of]

theorem rawLinear_injective : Function.Injective rawLinear := by
  apply (MonoidAlgebra.coeffLinearEquiv ℚ).symm.injective.comp
  apply Finsupp.mapDomain_injective
  intro u v h
  exact raw_injective (congrArg FreeMonoid.toList h)

theorem tail_injective : Function.Injective evalTail := by
  have ht : evalTail = (subst changeLetters).toLinearMap.comp rawLinear := by
    apply Finsupp.lhom_ext
    intro w q
    change evalTail (Finsupp.single w q) = subst changeLetters (rawLinear (Finsupp.single w q))
    rw [show Finsupp.single w q = q • basis w by simp [basis]]
    simp only [map_smul, evalTail_basis, rawLinear_basis, change_raw]
  rw [ht]
  exact (Function.LeftInverse.injective undo_change).comp rawLinear_injective

theorem leftX_injective : Function.Injective (fun z : Words => Xw * z) := by
  let pref := fun g : FreeMonoid Bool => FreeMonoid.of false * g
  have hp : Function.Injective pref := by intro u v h; exact mul_left_cancel h
  have hf (z : Words) : MonoidAlgebra.mapDomainLinearMap ℚ ℚ pref z = Xw * z := by
    refine MonoidAlgebra.induction_on (motive := fun t => MonoidAlgebra.mapDomainLinearMap ℚ ℚ pref t = Xw * t) z ?_ ?_ ?_
    · intro g
      change _ = MonoidAlgebra.of ℚ (FreeMonoid Bool) (FreeMonoid.of false) * _
      rw [← map_mul]
      simp [pref, MonoidAlgebra.of, MonoidAlgebra.mapDomainLinearMap]
    · intro a b ha hb
      simp [map_add, mul_add, ha, hb]
    · intro c b hb
      simp [map_smul, mul_smul_comm, hb]
  intro u v h
  change Xw * u = Xw * v at h
  rw [← hf, ← hf] at h
  exact MonoidAlgebra.coeff_injective (Finsupp.mapDomain_injective hp (congrArg MonoidAlgebra.coeff h))

theorem encode_injective : Function.Injective encode := leftX_injective.comp tail_injective

def evaluate (letters : Bool → Words) (w : List Bool) : Words := (w.map letters).prod

theorem evaluate_transfer (f g : Bool → Words)
    (hg : ∀ b, g b ∈ Submodule.span ℚ (Set.range f))
    (T : Words →ₗ[ℚ] Words) (P : Submodule ℚ Words) (w : List Bool)
    (A : Words) (h : ∀ v : List Bool, v.length = w.length →
       T (A * evaluate f v * Yw) ∈ P) :
    T (A * evaluate g w * Yw) ∈ P := by
  induction w generalizing A with
  | nil => exact h [] rfl
  | cons b w ih =>
    have gen : ∀ v : List Bool, v.length = w.length →
        T ((A * g b) * evaluate f v * Yw) ∈ P := by
      intro v hv
      refine Submodule.span_induction (p := fun t _ => T ((A*t)*evaluate f v*Yw) ∈ P)
        ?_ ?_ ?_ ?_ (hg b)
      · rintro _ ⟨b', rfl⟩
        simpa [evaluate, mul_assoc] using h (b'::v) (by simp [hv])
      · simp
      · intro u v _ _ hu hv
        simpa only [mul_add, add_mul, map_add] using P.add_mem hu hv
      · intro q u _ hu
        simpa only [mul_smul_comm,smul_mul_assoc,map_smul] using P.smul_mem q hu
    simpa [evaluate,mul_assoc] using ih (A*g b) gen

theorem raw_unpack_final (w : List Bool) (k : ℕ) :
    raw (unpack (w ++ [true]) k) = List.replicate k false ++ w ++ [true] := by
  induction w generalizing k with
  | nil => simp [unpack, raw]
  | cons b w ih =>
    cases b with
    | false =>
      change raw (unpack (w ++ [true]) (k+1)) = _
      rw [ih, List.replicate_succ']
      simp [List.append_assoc]
    | true =>
      change List.replicate k false ++ true :: raw (unpack (w ++ [true]) 0) = _
      simp [ih, List.append_assoc]

theorem raw_last (w : List ℕ) (h : w ≠ []) : ∃ u, raw w = u ++ [true] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases he : w = []
    · subst w
      exact ⟨List.replicate a false,rfl⟩
    · obtain ⟨v,hv⟩ := ih he
      exact ⟨List.replicate a false ++ true :: v, by simp [raw,hv,List.append_assoc]⟩

def original (b : Bool) : Words := word [b]

theorem evaluate_original (w : List Bool) : evaluate original w = word w := by
  induction w with
  | nil => simp [evaluate,word_nil]
  | cons b w ih =>
    rw [show b::w = [b] ++ w from rfl, word_append, ← ih]
    simp [evaluate, original]

theorem gen_forward (b : Bool) :
    changeLetters b ∈ Submodule.span ℚ (Set.range original) := by
  have mem (i : Bool) : original i ∈ Submodule.span ℚ (Set.range original) :=
    Submodule.subset_span ⟨i,rfl⟩
  cases b
  · exact Submodule.add_mem _ (mem false) (mem true)
  · exact mem true

theorem gen_reverse (b : Bool) :
    original b ∈ Submodule.span ℚ (Set.range changeLetters) := by
  have mem (i : Bool) : changeLetters i ∈ Submodule.span ℚ (Set.range changeLetters) :=
    Submodule.subset_span ⟨i,rfl⟩
  cases b
  · have h := Submodule.sub_mem _ (mem false) (mem true)
    simpa [changeLetters,original,Zw] using h
  · exact mem true

def compRel (n : ℕ) : Submodule ℚ V := Submodule.span ℚ {v |
  ∃ (r : ℕ) (w : List ℕ), w ≠ [] ∧ r + 1 + (raw w).length + 1 = n ∧ v = gapBasis r w}

theorem changed_word_mem (n : ℕ) (P : Submodule ℚ Words) :
    relations n ≤ P ↔ ∀ (r : ℕ) (mid : List Bool), r+1+mid.length+2=n →
      D (r+1) (Xw * evaluate changeLetters mid * Yw) ∈ P := by
  rw [relations, Submodule.span_le]
  constructor
  · intro h r mid hr
    apply evaluate_transfer original changeLetters gen_forward
    intro v hv
    have hh := h (show derivation (r+1) ([false] ++ v ++ [true]) ∈ _ from
      ⟨r+1,v,by omega,by omega,rfl⟩)
    rw [← (J_word (r+1) _).2] at hh
    change D (r+1) (word ([false] ++ v ++ [true])) ∈ P at hh
    simpa only [word_append,evaluate_original] using hh
  · intro h _ hh
    obtain ⟨s,v,hs,hn,rfl⟩ := hh
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hx := evaluate_transfer changeLetters original gen_reverse (D (r+1)) P v Xw
      (fun u hu => h r u (by omega))
    rw [← (J_word (r+1) _).2]
    change D (r+1) (word ([false] ++ v ++ [true])) ∈ P
    simpa only [word_append,evaluate_original] using hx

theorem encode_mid (w : List ℕ) (mid : List Bool) (hm : raw w = mid ++ [true]) :
    encode (basis w) = Xw * evaluate changeLetters mid * Yw := by
  rw [encode_apply,evalTail_basis,←change_raw,hm,word_append,map_mul,subst_word,subst_word]
  simp [changeLetters,evaluate,mul_assoc]

theorem actual_relations (n : ℕ) : relations n = (compRel n).map encode := by
  have eqv (P : Submodule ℚ Words) : relations n ≤ P ↔ (compRel n).map encode ≤ P := by
    rw [changed_word_mem, Submodule.map_le_iff_le_comap, compRel, Submodule.span_le]
    constructor
    · rintro h _ ⟨r,w,hw,hn,rfl⟩
      obtain ⟨mid,hm⟩ := raw_last w hw
      have hl := congrArg List.length hm
      simp only [List.length_append,List.length_singleton] at hl
      have hm' := h r mid (by omega)
      rw [← encode_mid w mid hm, conjugate] at hm'
      exact P.neg_mem_iff.mp hm'
    · intro h r mid hn
      let w := unpack (mid ++ [true]) 0
      have hw : raw w = mid ++ [true] := by simpa [w] using raw_unpack_final mid 0
      have hne : w ≠ [] := by
        intro he
        rw [he] at hw
        simpa [raw] using hw
      have hl := congrArg List.length hw
      simp only [List.length_append,List.length_singleton] at hl
      have hy := h (show gapBasis r w ∈ _ from ⟨r,w,hne,by omega,rfl⟩)
      rw [← encode_mid w mid hw, conjugate]
      exact P.neg_mem hy
  exact le_antisymm ((eqv _).2 le_rfl) ((eqv _).1 le_rfl)

theorem same_rank (n : ℕ) : Module.finrank ℚ (relations n) = Module.finrank ℚ (compRel n) := by
  rw [actual_relations]
  exact (Submodule.equivMapOfInjective encode encode_injective (compRel n)).symm.finrank_eq

end
end DerivationRanks

namespace DerivationRanks
open OMA.S_oeis_a399714
open Finset

def initial : ℕ → ℤ
  | 0 => 1
  | k+1 => 2^k

def term (m : ℕ) (s : Finset ℕ) : ℤ :=
  if s.sum id ≤ m then (-1)^s.card * initial (m - s.sum id) else 0

def alternating (j m : ℕ) : ℤ := ∑ s ∈ (Icc 1 j).powerset, term m s

theorem alternating_zero (m : ℕ) : alternating 0 m = initial m := by
  simp [alternating,term]

theorem alternating_succ (j m : ℕ) :
    alternating (j+1) m = alternating j m - if j+1 ≤ m then alternating j (m-(j+1)) else 0 := by
  have hj : j+1 ∉ Icc 1 j := by simp
  have hset : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
    ext i
    simp
    omega
  simp only [alternating, hset, sum_powerset_insert hj]
  by_cases h : j+1 ≤ m
  · simp only [if_pos h]
    rw [sub_eq_add_neg,←sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro s hs
    have hx : j+1 ∉ s := fun hz => hj (mem_powerset.mp hs hz)
    simp only [term,sum_insert hx,id_eq,card_insert_of_notMem hx,pow_succ]
    rw [← Nat.sub_sub]
    split_ifs <;> first | omega | ring
  · simp only [if_neg h, sub_zero]
    apply add_eq_left.mpr
    apply sum_eq_zero
    intro s hs
    have hx : j+1 ∉ s := fun hz => hj (mem_powerset.mp hs hz)
    simp only [term, sum_insert hx,id_eq]
    rw [if_neg (by omega)]

theorem recurrence_unique (q : ℕ → ℕ → ℤ)
    (base : ∀ m, q 0 m = initial m)
    (next : ∀ j m, q (j+1) m = q j m - if j+1 ≤ m then q j (m-(j+1)) else 0) :
    ∀ j m, q j m = alternating j m := by
  intro j
  induction j with
  | zero => intro m; rw [base,alternating_zero]
  | succ j ih => intro m; simp only [next,alternating_succ,ih]

theorem same_subsets (m k : ℕ) (hk : k ≤ m) :
    ((Icc 1 m).powerset.filter fun s => s.sum id = k) =
      ((Icc 1 k).powerset.filter fun s => s.sum id = k) := by
  ext s
  simp only [mem_filter,mem_powerset]
  constructor
  · rintro ⟨h,hs⟩
    refine ⟨fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (h hi)).1,?_⟩,hs⟩
    have bound := single_le_sum (f := id) (fun t (_ : t ∈ s) => Nat.zero_le t) hi
    change i ≤ s.sum id at bound
    exact hs ▸ bound
  · rintro ⟨h,hs⟩
    exact ⟨fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp (h hi)).1,le_trans (mem_Icc.mp (h hi)).2 hk⟩,hs⟩

theorem alternating_main (m : ℕ) :
    alternating m m = ∑ k ∈ range (m+1), eulerCoeff k * initial (m-k) := by
  change (∑ s ∈ (Icc 1 m).powerset, term m s) = _
  calc
    _ = ∑ s ∈ (Icc 1 m).powerset, ∑ k ∈ range (m+1),
        if s.sum id = k then (-1 : ℤ)^s.card * initial (m-k) else 0 := by
          apply sum_congr rfl
          intro s _
          classical
          simp [term, Nat.lt_succ_iff]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter, same_subsets m k (by simpa using hk), eulerCoeff, sum_mul]

theorem euler_zero : eulerCoeff 0 = 1 := by decide

theorem alternating_final (m : ℕ) (hm : 0 < m) :
    initial m - alternating m m - 1 =
       -1 - eulerCoeff m - ∑ k ∈ Icc 1 (m-1), eulerCoeff k * (2 : ℤ)^(m-1-k) := by
  rw [alternating_main, sum_range_succ, Nat.sub_self]
  have hs : range m = insert 0 (Icc 1 (m-1)) := by
    ext i
    simp
    omega
  have hzero : 0 ∉ Icc 1 (m-1) := by simp
  rw [hs,sum_insert hzero,euler_zero, Nat.sub_zero]
  have hsum : ∀ k ∈ Icc 1 (m-1), initial (m-k) = (2 : ℤ)^(m-1-k) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    rw [show m-k=(m-1-k)+1 by omega,initial]
  simp_rw [sum_congr rfl (fun k hk => congrArg (fun v => eulerCoeff k * v) (hsum k hk))]
  simp only [initial,one_mul,mul_one]
  ring
end DerivationRanks

namespace DerivationRanks
open OMA.A399714Composition
open OMA.S_oeis_a399714

theorem raw_length (w : List ℕ) : (raw w).length = weight w := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [raw,weight,ih]; omega

theorem weight_positive (w : List ℕ) (hw : w ≠ []) : 0 < weight w := by
  cases w with
  | nil => contradiction
  | cons a w => simp [weight]

theorem comp_piece (m : ℕ) (hm : 2 ≤ m) : compRel (m+1) = piece (m-1) m := by
  rw [piece_eq_images (by omega : m-1 ≤ m)]
  apply le_antisymm
  · rw [compRel,Submodule.span_le]
    rintro _ ⟨r,w,hw,hn,rfl⟩
    rw [raw_length] at hn
    have hp := weight_positive w hw
    let i : Fin (m-1) := ⟨r,by omega⟩
    apply (le_iSup (fun t : Fin (m-1) => (grade (m-(t.val+1))).map (gapOp t.val)) i)
    refine ⟨basis w,?_,gapOp_single r w⟩
    change basis w ∈ grade (m-(r+1))
    rw [show m-(r+1)=weight w by omega]
    exact basis_mem_grade w
  · apply iSup_le
    intro i
    rw [Submodule.map_le_iff_le_comap,OMA.A399714Composition.grade,Submodule.span_le]
    rintro _ ⟨w,hw,rfl⟩
    change weight w = m-(i.val+1) at hw
    change gapOp i.val (basis w) ∈ compRel (m+1)
    rw [gapOp_single]
    apply Submodule.subset_span
    have hi := i.isLt
    refine ⟨i.val,w,?_,?_,rfl⟩
    · intro h
      subst w
      change 0 = m-(i.val+1) at hw
      omega
    · rw [raw_length,hw]
      omega

theorem target (n : ℕ) (hn : 3 ≤ n) :
    (Module.finrank ℚ (relations n) : ℤ) = -1 - eulerCoeff (n-1) -
      ∑ k ∈ Finset.Icc 1 (n-2), eulerCoeff k * (2 : ℤ)^(n-2-k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hb (a : ℕ) : qdim 0 a = initial a := by
    rw [qdim_zero_left]
    cases a <;> simp [initial]
  have hf := recurrence_unique qdim hb qdim_succ m m
  have he := alternating_final m (by omega)
  have hs := qdim_singleton m (by omega)
  have hg : (Module.finrank ℚ (grade m) : ℤ) = initial m := by
    rw [finrank_grade]
    cases m <;> simp [initial]
  have hp : (Module.finrank ℚ (piece (m-1) m) : ℤ) = initial m - alternating m m - 1 := by
    change (Module.finrank ℚ (grade m) : ℤ) - (Module.finrank ℚ (piece (m-1) m) : ℤ) = _ at hs
    rw [hg,hf] at hs
    omega
  rw [same_rank,comp_piece m (by omega),hp,he]
  congr 2

end DerivationRanks

theorem OMA.solution : type_of% @OMA.S_oeis_a399714.main := DerivationRanks.target
