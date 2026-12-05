import OMAStatements.S_mo_315383
import Mathlib

/-!
Proof idea. Fix `d` and write `F_d` for the polynomials of total degree at most `d`,
`F_{<d}` for those of total degree less than `d`, and `π_d` for the homogeneous component
of degree `d`.

1. For `p ∈ F_d`, `π_d p = 0` exactly when `p ∈ F_{<d}` (compare coefficients).
2. For every element `f ∈ I ∩ F_d`, `π_d f` lies in the initial ideal `I_1`: it is either the
   initial form of `f` (if `f` has total degree `d`) or zero.
3. Conversely every homogeneous `h ∈ I_1` of degree `d` is `π_d f` for some `f ∈ I ∩ F_d`.
   We show by induction on the span that every `p ∈ I_1` has, for every `e`, some
   `q ∈ I ∩ F_e` with `π_e q = π_e p`: the generators are initial forms, the property is
   additive, and multiplying by a monomial `c x^t` shifts degrees by `|t|`, because
   `π_e (c x^t p) = c x^t π_{e-|t|} p` when `|t| ≤ e` and is zero otherwise.
4. Hence, for `p ∈ F_d`: `π_d p ∈ I_1` iff `p - q ∈ I` for some `q ∈ F_{<d}`.
5. The map `F_d → gr_d(R/I)` (class of the image in `R/I`) and the map
   `F_d → (R/I_1)_d`, `p ↦ class of π_d p`, are both surjective, and by step 4 they have the
   same kernel. So the two graded pieces are isomorphic as `ℚ`-vector spaces and have the
   same dimension, for every `d`; the two Hilbert series are therefore equal.
The hypothesis that `I` is not homogeneous is not needed.
-/

namespace OMA.S_mo_315383

open MvPolynomial

variable {n : ℕ}

lemma mem_Fil {d : ℕ} {p : Poly n} : p ∈ Fil n d ↔ ∀ s, coeff s p ≠ 0 → s.degree ≤ d := by
  unfold Fil restrictTotalDegree
  rw [mem_restrictSupport_iff]
  constructor
  · intro h s hs
    exact h (mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (mem_support_iff.mp hs)

lemma mem_FilBelow {d : ℕ} {p : Poly n} :
    p ∈ FilBelow n d ↔ ∀ s, coeff s p ≠ 0 → s.degree < d := by
  cases d with
  | zero =>
    simp only [FilBelow, Submodule.mem_bot, Nat.not_lt_zero]
    constructor
    · rintro rfl s hs
      exact hs (coeff_zero s)
    · intro h
      ext s
      by_contra hs
      exact h s hs
  | succ d =>
    simp only [FilBelow, mem_Fil, Nat.lt_succ_iff]

lemma FilBelow_le_Fil (d : ℕ) : FilBelow n d ≤ Fil n d := by
  intro p hp
  rw [mem_FilBelow] at hp
  rw [mem_Fil]
  exact fun s hs => le_of_lt (hp s hs)

lemma degree_of_coeff_hc {d : ℕ} {p : Poly n} {s : Fin n →₀ ℕ}
    (hs : coeff s (homogeneousComponent d p) ≠ 0) : s.degree = d := by
  rw [coeff_homogeneousComponent] at hs
  by_contra h
  exact hs (if_neg h)

lemma hc_mem_Fil (d : ℕ) (p : Poly n) : homogeneousComponent d p ∈ Fil n d := by
  rw [mem_Fil]
  exact fun s hs => le_of_eq (degree_of_coeff_hc hs)

lemma hc_eq_zero_iff {d : ℕ} {p : Poly n} (hp : p ∈ Fil n d) :
    homogeneousComponent d p = 0 ↔ p ∈ FilBelow n d := by
  rw [mem_FilBelow]
  rw [mem_Fil] at hp
  constructor
  · intro h s hs
    rcases lt_or_eq_of_le (hp s hs) with h2 | h2
    · exact h2
    · exfalso
      have := congrArg (coeff s) h
      rw [coeff_homogeneousComponent, if_pos h2, coeff_zero] at this
      exact hs this
  · intro h
    ext s
    rw [coeff_homogeneousComponent, coeff_zero]
    split_ifs with h2
    · by_contra hs
      have := h s hs
      omega
    · rfl

lemma degree_split {s t : Fin n →₀ ℕ} (h : t ≤ s) : s.degree = t.degree + (s - t).degree := by
  rw [← map_add, add_tsub_cancel_of_le h]

lemma hc_monomial_mul {t : Fin n →₀ ℕ} (c : ℚ) {e : ℕ} (p : Poly n) (hle : t.degree ≤ e) :
    homogeneousComponent e (monomial t c * p) =
      monomial t c * homogeneousComponent (e - t.degree) p := by
  ext s
  rw [coeff_homogeneousComponent, coeff_monomial_mul', coeff_monomial_mul',
    coeff_homogeneousComponent]
  by_cases hts : t ≤ s
  · have hd := degree_split hts
    simp only [hts, if_true]
    by_cases hse : s.degree = e
    · rw [if_pos hse, if_pos (by omega)]
    · rw [if_neg hse, if_neg (by omega), mul_zero]
  · simp only [hts, if_false]
    split_ifs <;> rfl

lemma hc_monomial_mul_eq_zero {t : Fin n →₀ ℕ} (c : ℚ) {e : ℕ} (p : Poly n)
    (hlt : e < t.degree) : homogeneousComponent e (monomial t c * p) = 0 := by
  ext s
  rw [coeff_homogeneousComponent, coeff_monomial_mul', coeff_zero]
  by_cases hts : t ≤ s
  · have hd := degree_split hts
    rw [if_neg (by omega)]
  · simp only [hts, if_false]
    split_ifs <;> rfl

lemma monomial_mul_mem_Fil {t : Fin n →₀ ℕ} (c : ℚ) {e : ℕ} {q : Poly n} (hle : t.degree ≤ e)
    (hq : q ∈ Fil n (e - t.degree)) : monomial t c * q ∈ Fil n e := by
  rw [mem_Fil] at hq ⊢
  intro s hs
  rw [coeff_monomial_mul'] at hs
  by_cases hts : t ≤ s
  · rw [if_pos hts] at hs
    have h1 := hq (s - t) (right_ne_zero_of_mul hs)
    have hd := degree_split hts
    omega
  · rw [if_neg hts] at hs
    exact absurd rfl hs

/-- The property used to describe the initial ideal degree by degree. -/
def Good (I : Ideal (Poly n)) (p : Poly n) : Prop :=
  ∀ e, ∃ q ∈ I, q ∈ Fil n e ∧ homogeneousComponent e q = homogeneousComponent e p

lemma good_zero (I : Ideal (Poly n)) : Good I 0 := by
  intro e
  exact ⟨0, I.zero_mem, zero_mem _, by simp⟩

lemma good_add {I : Ideal (Poly n)} {x y : Poly n} (hx : Good I x) (hy : Good I y) :
    Good I (x + y) := by
  intro e
  obtain ⟨q1, h1I, h1F, h1⟩ := hx e
  obtain ⟨q2, h2I, h2F, h2⟩ := hy e
  exact ⟨q1 + q2, I.add_mem h1I h2I, add_mem h1F h2F, by rw [map_add, map_add, h1, h2]⟩

lemma good_mul {I : Ideal (Poly n)} {x : Poly n} (hx : Good I x) (r : Poly n) :
    Good I (r * x) := by
  induction r using MvPolynomial.induction_on' with
  | monomial t c =>
    intro e
    by_cases hle : t.degree ≤ e
    · obtain ⟨q, hqI, hqF, hq⟩ := hx (e - t.degree)
      refine ⟨monomial t c * q, I.mul_mem_left _ hqI, monomial_mul_mem_Fil c hle hqF, ?_⟩
      rw [hc_monomial_mul c q hle, hc_monomial_mul c x hle, hq]
    · refine ⟨0, I.zero_mem, zero_mem _, ?_⟩
      rw [hc_monomial_mul_eq_zero c x (by omega), map_zero]
  | add a b ha hb =>
    rw [add_mul]
    exact good_add ha hb

lemma good_of_mem_initialIdeal {I : Ideal (Poly n)} {p : Poly n} (hp : p ∈ initialIdeal I) :
    Good I p := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    intro e
    rw [initialForm, homogeneousComponent_of_mem (homogeneousComponent_mem _ _)]
    by_cases he : e = f.totalDegree
    · rw [if_pos he]
      subst he
      exact ⟨f, hf, (mem_restrictTotalDegree _ _ f).2 le_rfl, rfl⟩
    · rw [if_neg he]
      exact ⟨0, I.zero_mem, zero_mem _, map_zero _⟩
  | zero => exact good_zero I
  | add _ _ _ _ hx hy => exact good_add hx hy
  | smul r _ _ hx => exact good_mul hx r

lemma hc_mem_initialIdeal {I : Ideal (Poly n)} {d : ℕ} {f : Poly n} (hfI : f ∈ I)
    (hfF : f ∈ Fil n d) : homogeneousComponent d f ∈ initialIdeal I := by
  have hdeg : f.totalDegree ≤ d := (mem_restrictTotalDegree _ _ f).1 hfF
  rcases lt_or_eq_of_le hdeg with h | h
  · rw [homogeneousComponent_eq_zero d f h]
    exact zero_mem _
  · rw [← h]
    exact Ideal.subset_span ⟨f, hfI, rfl⟩

lemma key {I : Ideal (Poly n)} {d : ℕ} {p : Poly n} (hp : p ∈ Fil n d) :
    homogeneousComponent d p ∈ initialIdeal I ↔ ∃ q ∈ FilBelow n d, p - q ∈ I := by
  constructor
  · intro h
    obtain ⟨q', hq'I, hq'F, hq'⟩ := good_of_mem_initialIdeal h d
    rw [homogeneousComponent_of_mem (homogeneousComponent_mem d p), if_pos rfl] at hq'
    refine ⟨p - q', ?_, by simpa using hq'I⟩
    rw [← hc_eq_zero_iff (sub_mem hp hq'F), map_sub, hq', sub_self]
  · rintro ⟨q, hq, hpq⟩
    have hqF := FilBelow_le_Fil d hq
    have h0 : homogeneousComponent d q = 0 := (hc_eq_zero_iff hqF).2 hq
    have := hc_mem_initialIdeal hpq (sub_mem hp hqF)
    rwa [map_sub, h0, sub_zero] at this

/-- The map from `Fil n d` onto the graded piece of `gr(R/I)`. -/
noncomputable def phi (I : Ideal (Poly n)) (d : ℕ) : Fil n d →ₗ[ℚ] GrPiece I d :=
  (Submodule.mkQ _).comp (LinearMap.codRestrict (QFil I d)
    ((Ideal.Quotient.mkₐ ℚ I).toLinearMap.comp (Fil n d).subtype)
    (fun x => by unfold QFil; exact Submodule.mem_map_of_mem x.2))

lemma phi_surjective (I : Ideal (Poly n)) (d : ℕ) : Function.Surjective (phi I d) := by
  intro y
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨p, hp, hpz⟩ := Submodule.mem_map.1 z.2
  refine ⟨⟨p, hp⟩, ?_⟩
  simp only [phi, LinearMap.comp_apply]
  congr 1
  ext1
  exact hpz

lemma mem_ker_phi (I : Ideal (Poly n)) (d : ℕ) (x : Fil n d) :
    x ∈ LinearMap.ker (phi I d) ↔ ∃ q ∈ FilBelow n d, (x : Poly n) - q ∈ I := by
  rw [LinearMap.mem_ker, phi, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  change Ideal.Quotient.mk I (x : Poly n) ∈ QFilBelow I d ↔ _
  unfold QFilBelow
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨q, hq, hqx⟩
    refine ⟨q, hq, ?_⟩
    have : Ideal.Quotient.mk I q = Ideal.Quotient.mk I x := hqx
    rw [Ideal.Quotient.eq] at this
    simpa using I.neg_mem this
  · rintro ⟨q, hq, hqx⟩
    refine ⟨q, hq, ?_⟩
    show Ideal.Quotient.mk I q = Ideal.Quotient.mk I x
    rw [Ideal.Quotient.eq]
    simpa using I.neg_mem hqx

/-- The map from `Fil n d` onto the graded piece of `R/I_1`, through the degree-`d` component. -/
noncomputable def psi (I : Ideal (Poly n)) (d : ℕ) :
    Fil n d →ₗ[ℚ] GradedPiece (initialIdeal I) d :=
  (Submodule.mkQ _).comp (LinearMap.codRestrict (homogeneousSubmodule (Fin n) ℚ d)
    ((homogeneousComponent d).comp (Fil n d).subtype) (fun _ => homogeneousComponent_mem d _))

lemma psi_surjective (I : Ideal (Poly n)) (d : ℕ) : Function.Surjective (psi I d) := by
  intro y
  obtain ⟨h, rfl⟩ := Submodule.mkQ_surjective _ y
  have hh : (h : Poly n).IsHomogeneous d := h.2
  have hF : (h : Poly n) ∈ Fil n d := by
    have := hc_mem_Fil d (h : Poly n)
    rwa [homogeneousComponent_eq_self hh] at this
  refine ⟨⟨h, hF⟩, ?_⟩
  simp only [psi, LinearMap.comp_apply]
  congr 1
  ext1
  simp [homogeneousComponent_eq_self hh]

lemma mem_ker_psi (I : Ideal (Poly n)) (d : ℕ) (x : Fil n d) :
    x ∈ LinearMap.ker (psi I d) ↔ homogeneousComponent d (x : Poly n) ∈ initialIdeal I := by
  rw [LinearMap.mem_ker, psi, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
  simp

lemma ker_eq (I : Ideal (Poly n)) (d : ℕ) :
    LinearMap.ker (phi I d) = LinearMap.ker (psi I d) := by
  ext x
  rw [mem_ker_phi, mem_ker_psi, key x.2]

/-- The two graded pieces are isomorphic. -/
noncomputable def pieceEquiv (I : Ideal (Poly n)) (d : ℕ) :
    GrPiece I d ≃ₗ[ℚ] GradedPiece (initialIdeal I) d :=
  ((phi I d).quotKerEquivOfSurjective (phi_surjective I d)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ker_eq I d)).trans
      ((psi I d).quotKerEquivOfSurjective (psi_surjective I d)))

end OMA.S_mo_315383

theorem OMA.solution : type_of% @OMA.S_mo_315383.main := by
  intro n I _
  ext d
  simp only [OMA.S_mo_315383.hilbGr, OMA.S_mo_315383.hilbGraded, PowerSeries.coeff_mk]
  exact (OMA.S_mo_315383.pieceEquiv I d).finrank_eq
