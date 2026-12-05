import OMAStatements.S_mo_21355
import Mathlib

theorem OMA.S_mo_21355.memLine_iff (p : Polynomial (Polynomial ℤ)) :
    p ∈ OMA.S_mo_21355.lineRing ↔ ∃ c : ℤ, p.coeff 0 = Polynomial.C c := by
  simp only [OMA.S_mo_21355.lineRing, Subring.mem_comap, RingHom.mem_range,
    Polynomial.constantCoeff_apply]
  exact ⟨fun ⟨c, h⟩ => ⟨c, h.symm⟩, fun ⟨c, h⟩ => ⟨c, h.symm⟩⟩

theorem OMA.S_mo_21355.coeff_one_mul (p q : Polynomial (Polynomial ℤ)) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]

noncomputable def OMA.S_mo_21355.boundRing (D : ℕ) : Subring (Polynomial (Polynomial ℤ)) where
  carrier := {p | (∃ c : ℤ, p.coeff 0 = Polynomial.C c) ∧ (p.coeff 1).natDegree ≤ D}
  mul_mem' := by
    rintro p q ⟨⟨a, ha⟩, hp⟩ ⟨⟨b, hb⟩, hq⟩
    refine ⟨⟨a * b, by simp [ha, hb]⟩, ?_⟩
    rw [OMA.S_mo_21355.coeff_one_mul, ha, hb]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hq
    · exact (Polynomial.natDegree_mul_C_le _ _).trans hp
  one_mem' := ⟨⟨1, by simp⟩, by simp [Polynomial.coeff_one]⟩
  add_mem' := by
    rintro p q ⟨⟨a, ha⟩, hp⟩ ⟨⟨b, hb⟩, hq⟩
    refine ⟨⟨a + b, by simp [ha, hb]⟩, ?_⟩
    simp only [Polynomial.coeff_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp hq)
  zero_mem' := ⟨⟨0, by simp⟩, by simp⟩
  neg_mem' := by
    rintro p ⟨⟨a, ha⟩, hp⟩
    refine ⟨⟨-a, by simp [ha]⟩, ?_⟩
    simpa using hp

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_21355.main := by
  refine ⟨fun p => ?_, ?_⟩
  · rw [OMA.S_mo_21355.memLine_iff]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨|(c : ℝ)|, fun x => by simp [hc]⟩
    · rintro ⟨M, hM⟩
      set q := p.coeff 0
      have hdeg : (q.map (Int.castRingHom ℝ)).degree ≤ 0 := by
        by_contra hd
        rw [not_le] at hd
        have ht := Polynomial.abs_tendsto_atTop _ hd
        obtain ⟨x, hx⟩ := (ht.eventually_gt_atTop M).exists
        exact absurd (hM x) (not_le.mpr hx)
      rw [Polynomial.degree_map_eq_of_injective (RingHom.injective_int _)] at hdeg
      exact ⟨q.coeff 0, Polynomial.eq_C_of_degree_le_zero hdeg⟩
  · rintro ⟨t, ht⟩
    set D := t.sup (fun g => (g.coeff 1).natDegree)
    have hle : Subring.closure (t : Set (Polynomial (Polynomial ℤ))) ≤
        OMA.S_mo_21355.boundRing D := by
      rw [Subring.closure_le]
      intro g hg
      have hgl : g ∈ OMA.S_mo_21355.lineRing := ht ▸ Subring.subset_closure hg
      exact ⟨(OMA.S_mo_21355.memLine_iff g).mp hgl, Finset.le_sup (f := fun g => (g.coeff 1).natDegree) hg⟩
    have hw : (C (X ^ (D + 1)) * X : Polynomial (Polynomial ℤ)) ∈ OMA.S_mo_21355.lineRing := by
      rw [OMA.S_mo_21355.memLine_iff]
      exact ⟨0, by simp⟩
    rw [← ht] at hw
    have := (hle hw).2
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.natDegree_X_pow] at this
    omega
