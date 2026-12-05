import OMAStatements.S_mo_254168
import Mathlib

open OMA.S_mo_254168 Polynomial

namespace MO254168

noncomputable def A0 : Subring ℂ[X] where
  carrier := {p | p.coeff 1 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [coeff_mul, show (1:ℕ) = 0 + 1 from rfl, Finset.Nat.sum_antidiagonal_succ]
    simp [ha, hb]
  one_mem' := by simp [coeff_one]
  add_mem' := by intro a b ha hb; simp_all
  zero_mem' := by simp
  neg_mem' := by intro a ha; simp_all

lemma mem_A0 {p : ℂ[X]} : p ∈ A0 ↔ p.coeff 1 = 0 := Iff.rfl

noncomputable def R0 : Subring ℂ[X] := (expand ℂ 2).range.toSubring

noncomputable def RR : Subring A0 := R0.comap A0.subtype

lemma mem_RR {x : A0} : x ∈ RR ↔ ∃ q, expand ℂ 2 q = (x : ℂ[X]) := by
  simp [RR, R0]

lemma expand_mem (q : ℂ[X]) : expand ℂ 2 q ∈ A0 := by
  rw [mem_A0, coeff_expand (by norm_num)]; simp

lemma C_mem (c : ℂ) : C c ∈ A0 := by rw [mem_A0, coeff_C]; simp

noncomputable def eA (q : ℂ[X]) : A0 := ⟨expand ℂ 2 q, expand_mem q⟩

noncomputable def eR (q : ℂ[X]) : RR := ⟨eA q, mem_RR.2 ⟨q, rfl⟩⟩

lemma unit_A0 {x : A0} : IsUnit x ↔ ∃ c : ℂ, c ≠ 0 ∧ (x : ℂ[X]) = C c := by
  constructor
  · intro h
    obtain ⟨r, hr, hr'⟩ := Polynomial.isUnit_iff.1 (h.map A0.subtype)
    exact ⟨r, hr.ne_zero, hr'.symm⟩
  · rintro ⟨c, hc, hx⟩
    refine IsUnit.of_mul_eq_one (⟨C c⁻¹, C_mem _⟩ : A0) ?_
    apply Subtype.ext
    simp [hx, ← C_mul, mul_inv_cancel₀ hc]

lemma natDeg_ne_one {p : ℂ[X]} (hp : p ∈ A0) : p.natDegree ≠ 1 := by
  intro h
  have h1 : p.leadingCoeff = 0 := by rw [leadingCoeff, h]; exact hp
  rw [leadingCoeff_eq_zero] at h1
  simp [h1] at h

lemma coe_ne_zero {x : A0} (hx : x ≠ 0) : (x : ℂ[X]) ≠ 0 := by
  intro h; apply hx; exact Subtype.ext h

lemma nonunit_deg (x : A0) (hx : x ≠ 0) (hu : ¬ IsUnit x) : 2 ≤ (x : ℂ[X]).natDegree := by
  have h1 := natDeg_ne_one x.2
  by_contra hlt
  have h0 : (x : ℂ[X]).natDegree = 0 := by omega
  apply hu
  rw [unit_A0]
  refine ⟨(x : ℂ[X]).coeff 0, ?_, eq_C_of_natDegree_eq_zero h0⟩
  intro hc
  apply coe_ne_zero hx
  rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]

lemma deg_mul (b c : A0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((b * c : A0) : ℂ[X]).natDegree = (b : ℂ[X]).natDegree + (c : ℂ[X]).natDegree := by
  rw [Subring.coe_mul]; exact natDegree_mul (coe_ne_zero hb) (coe_ne_zero hc)

lemma irr_of_deg (x : A0) (h2 : 2 ≤ (x : ℂ[X]).natDegree) (h3 : (x : ℂ[X]).natDegree < 4) :
    Irreducible x := by
  have hx : x ≠ 0 := by rintro rfl; simp at h2
  refine irreducible_iff.2 ⟨?_, ?_⟩
  · intro hu
    obtain ⟨c, _, hc⟩ := unit_A0.1 hu
    rw [hc, natDegree_C] at h2; omega
  · intro b c hbc
    by_contra hn
    push Not at hn
    have hb0 : b ≠ 0 := by rintro rfl; simp at hbc; exact hx hbc
    have hc0 : c ≠ 0 := by rintro rfl; simp at hbc; exact hx hbc
    have := deg_mul b c hb0 hc0
    rw [← hbc] at this
    have := nonunit_deg b hb0 hn.1
    have := nonunit_deg c hc0 hn.2
    omega

lemma assoc_lift (b b' : A0) (h : Associated (b : ℂ[X]) (b' : ℂ[X])) : Associated b b' := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hv : IsUnit (⟨C c, C_mem c⟩ : A0) := unit_A0.2 ⟨c, hc.ne_zero, rfl⟩
  refine ⟨hv.unit, ?_⟩
  apply Subtype.ext
  simp [hcu, hu]

lemma isUnit_eR {c : ℂ} (hc : c ≠ 0) : IsUnit (eR (C c)) := by
  refine IsUnit.of_mul_eq_one (eR (C c⁻¹)) ?_
  apply Subtype.ext; apply Subtype.ext
  simp [eR, eA, ← C_mul, mul_inv_cancel₀ hc]

lemma unit_deg {y : RR} (h : IsUnit y) : ((y : A0) : ℂ[X]).natDegree = 0 :=
  natDegree_eq_zero_of_isUnit (h.map (A0.subtype.comp RR.subtype))

end MO254168

open MO254168

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254168.main) := by
  intro h
  let a : A0 := ⟨X ^ 3, by rw [mem_A0, coeff_X_pow]; norm_num⟩
  have hunits : ∀ x : A0, IsUnit x ↔ ∃ u : RRˣ, ((u : RR) : A0) = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := unit_A0.1 hx
      refine ⟨(isUnit_eR hc).unit, ?_⟩
      apply Subtype.ext
      simp [eR, eA, hxc]
    · rintro ⟨u, rfl⟩
      exact u.isUnit.map RR.subtype
  have hatom : IsAtomicDomain A0 := by
    intro x hx hnu
    induction hd : (x : ℂ[X]).natDegree using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases hirr : Irreducible x
      · exact ⟨{x}, by simpa using hirr, by simp⟩
      · rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨b, c, hbc, hb, hc⟩ := hirr hnu
        have hb0 : b ≠ 0 := by rintro rfl; simp at hbc; exact hx hbc
        have hc0 : c ≠ 0 := by rintro rfl; simp at hbc; exact hx hbc
        have db := nonunit_deg b hb0 hb
        have dc := nonunit_deg c hc0 hc
        have hdeg := deg_mul b c hb0 hc0
        rw [← hbc, hd] at hdeg
        obtain ⟨fb, hfb1, hfb2⟩ := ih _ (by omega) b hb0 hb rfl
        obtain ⟨fc, hfc1, hfc2⟩ := ih _ (by omega) c hc0 hc rfl
        refine ⟨fb + fc, ?_, by simp [hfb2, hfc2, hbc]⟩
        intro y hy
        rcases Multiset.mem_add.1 hy with h' | h'
        exacts [hfb1 y h', hfc1 y h']
  have hidf : FinitelyManyIrreducibleDivisors A0 := by
    intro x hx _
    have hx' : Associates.mk (x : ℂ[X]) ≠ 0 := by
      rw [Ne, Associates.mk_eq_zero]; exact coe_ne_zero hx
    let _ := UniqueFactorizationMonoid.fintypeSubtypeDvd (Associates.mk (x : ℂ[X])) hx'
    have hT : {y : Associates ℂ[X] | y ∣ Associates.mk (x : ℂ[X])}.Finite :=
      Finite.of_fintype {y // y ∣ Associates.mk (x : ℂ[X])}
    let f : Associates A0 → Associates ℂ[X] :=
      Quotient.lift (s := Associated.setoid A0) (fun b => Associates.mk (b : ℂ[X]))
        (fun b b' hbb => Associates.mk_eq_mk_iff_associated.2 (hbb.map A0.subtype))
    have hf : ∀ b : A0, f (Associates.mk b) = Associates.mk (b : ℂ[X]) := fun b => rfl
    apply Set.Finite.of_finite_image (f := f)
    · apply hT.subset
      rintro _ ⟨_, ⟨b, ⟨_, hb2⟩, rfl⟩, rfl⟩
      show f (Associates.mk b) ∣ Associates.mk (x : ℂ[X])
      rw [hf, Associates.mk_dvd_mk]
      exact map_dvd A0.subtype hb2
    · intro p _ q _ hpq
      obtain ⟨b, rfl⟩ := Associates.mk_surjective p
      obtain ⟨b', rfl⟩ := Associates.mk_surjective q
      rw [hf, hf, Associates.mk_eq_mk_iff_associated] at hpq
      exact Associates.mk_eq_mk_iff_associated.2 (assoc_lift b b' hpq)
  have hclos : Subring.closure (insert a (RR : Set A0)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨p, hp⟩ -
    let T : Subring ℂ[X] := (Subring.closure (insert a (RR : Set A0))).map A0.subtype
    suffices hT : p ∈ T by
      obtain ⟨y, hy, hyp⟩ := Subring.mem_map.1 hT
      have : y = ⟨p, hp⟩ := Subtype.ext hyp
      rwa [← this]
    have hC : ∀ c : ℂ, C c ∈ T := fun c => Subring.mem_map.2
      ⟨eA (C c), Subring.subset_closure (Set.mem_insert_of_mem _ (eR (C c)).2), by simp [eA]⟩
    have hX2 : X ^ 2 ∈ T := Subring.mem_map.2
      ⟨eA X, Subring.subset_closure (Set.mem_insert_of_mem _ (eR X).2), by simp [eA]⟩
    have hX3 : X ^ 3 ∈ T := Subring.mem_map.2
      ⟨a, Subring.subset_closure (Set.mem_insert _ _), rfl⟩
    have hXn : ∀ n : ℕ, n ≠ 1 → X ^ n ∈ T := by
      intro n hn
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [pow_mul]; exact T.pow_mem hX2 k
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [show 2 * (j + 1) + 1 = 3 + 2 * j by ring, pow_add, pow_mul]
        exact T.mul_mem hX3 (T.pow_mem hX2 j)
    rw [p.as_sum_support_C_mul_X_pow]
    refine T.sum_mem fun n hn => T.mul_mem (hC _) (hXn n ?_)
    rintro rfl
    exact (mem_support_iff.1 hn) hp
  have hint : ∃ q : Polynomial RR, q.Monic ∧ q.eval₂ RR.subtype a = 0 := by
    refine ⟨X ^ 2 - C (eR (X ^ 3)), monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C]
    apply Subtype.ext
    simp [eR, eA, a]
    ring
  have hirr : Irreducible a := irr_of_deg a (by simp [a]) (by simp [a])
  have hi : ∀ r : RR, Irreducible r → Irreducible (r : A0) := by
    intro r hr
    obtain ⟨q, hq⟩ := mem_RR.1 r.2
    have hq0 : q ≠ 0 := by
      rintro rfl
      apply hr.ne_zero
      apply Subtype.ext; apply Subtype.ext
      simp [← hq]
    have hdq : q.natDegree = 1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have h0 : q.natDegree = 0 := by omega
        apply hr.not_isUnit
        have hc : q.coeff 0 ≠ 0 := by
          intro hc; apply hq0; rw [eq_C_of_natDegree_eq_zero h0, hc, C_0]
        have : r = eR (C (q.coeff 0)) := by
          apply Subtype.ext; apply Subtype.ext
          simp [eR, eA, ← hq, ← eq_C_of_natDegree_eq_zero h0]
        rw [this]; exact isUnit_eR hc
      · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root q (by
          rw [degree_eq_natDegree hq0]; exact_mod_cast (by omega : q.natDegree ≠ 0))
        have hfac := mul_divByMonic_eq_iff_isRoot.2 hz
        have hr2 : r = eR (X - C z) * eR (q /ₘ (X - C z)) := by
          apply Subtype.ext; apply Subtype.ext
          simp only [eR, eA, Subring.coe_mul]
          rw [← map_mul, hfac, hq]
        rcases hr.isUnit_or_isUnit hr2 with hu | hu
        · have := unit_deg hu
          simp [eR, eA, natDegree_expand] at this
        · have := unit_deg hu
          simp only [eR, eA, natDegree_expand] at this
          have h1 := natDegree_divByMonic q (monic_X_sub_C z)
          simp at h1
          omega
    apply irr_of_deg
    · rw [← hq, natDegree_expand, hdq]
    · rw [← hq, natDegree_expand, hdq]; norm_num
  have hii : ¬ (∀ x y : A0, x * y ∈ RR → x * y ≠ 0 → x ∈ RR ∧ y ∈ RR) := by
    intro H
    have haa : a * a ∈ RR := mem_RR.2 ⟨X ^ 3, by simp [a]; ring⟩
    have haa0 : a * a ≠ 0 := mul_ne_zero hirr.ne_zero hirr.ne_zero
    obtain ⟨q, hq⟩ := mem_RR.1 (H a a haa haa0).1
    have := congrArg (fun p => p.coeff 3) hq
    simp [a, coeff_expand] at this
  exact hii ((h A0 RR hunits hatom hidf a hclos hint hirr).1 hi)
