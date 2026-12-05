import OMAStatements.S_mo_470889
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

open MvPolynomial UniqueFactorizationMonoid
open scoped BigOperators

/-- In the highest possible degree, only the highest components can contribute. -/
private theorem top_component_mul {σ : Type*} {p q : MvPolynomial σ ℂ} {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    homogeneousComponent (a + b) (p * q) =
      homogeneousComponent a p * homogeneousComponent b q := by
  classical
  apply MvPolynomial.ext
  intro d
  rw [coeff_homogeneousComponent, coeff_mul p q, coeff_mul]
  simp only [coeff_homogeneousComponent]
  by_cases hd : d.degree = a + b
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro e he
    have hs : e.1.degree + e.2.degree = d.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp he]
    by_cases ha : e.1.degree = a
    · have hb : e.2.degree = b := by omega
      simp [ha, hb]
    · simp only [if_neg ha, zero_mul]
      by_cases hpa : a < e.1.degree
      · have hz := coeff_eq_zero_of_totalDegree_lt (f := p) (d := e.1)
          (by simpa only [← Finsupp.degree_apply] using hp.trans_lt hpa)
        rw [hz, zero_mul]
      · have hqb : b < e.2.degree := by omega
        have hz := coeff_eq_zero_of_totalDegree_lt (f := q) (d := e.2)
          (by simpa only [← Finsupp.degree_apply] using hq.trans_lt hqb)
        rw [hz, mul_zero]
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro e he
    have hs : e.1.degree + e.2.degree = d.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp he]
    by_cases ha : e.1.degree = a
    · have hb : e.2.degree ≠ b := by omega
      simp [hb]
    · simp [ha]

private theorem top_component_list_prod {σ : Type*} (s : List (MvPolynomial σ ℂ))
    (h : ∀ q ∈ s, q ≠ 0 ∧ q.totalDegree = 1) :
    s.prod ≠ 0 ∧ s.prod.totalDegree = s.length ∧
      homogeneousComponent s.length s.prod = (s.map (homogeneousComponent 1)).prod := by
  induction s with
  | nil => exact ⟨one_ne_zero, totalDegree_one,
      homogeneousComponent_eq_self (isHomogeneous_one σ ℂ)⟩
  | cons q s ih =>
    obtain ⟨hs0, hsd, hsc⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    obtain ⟨hq0, hqd⟩ := h q (by simp)
    change q * s.prod ≠ 0 ∧ (q * s.prod).totalDegree = s.length + 1 ∧
      homogeneousComponent (s.length + 1) (q * s.prod) =
        homogeneousComponent 1 q * (s.map (homogeneousComponent 1)).prod
    refine ⟨mul_ne_zero hq0 hs0, ?_, ?_⟩
    · rw [totalDegree_mul_of_isDomain hq0 hs0, hqd, hsd, Nat.add_comm]
    · rw [Nat.add_comm, top_component_mul hqd.le hsd.le, hsc]

private theorem split_up_to_scalar {m n : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p ≠ 0) (hh : p.IsHomogeneous n) (h : ∀ q ∈ factors p, q.totalDegree = 1) :
    ∃ c : ℂ, ∃ L : Fin n → MvPolynomial (Fin m) ℂ,
      (∀ i, (L i).IsHomogeneous 1) ∧ p = C c * ∏ i, L i := by
  obtain ⟨u, hu⟩ := factors_prod hp
  obtain ⟨c, hc, huc⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  let s := (factors p).toList
  have hprod : p = C c * s.prod := by
    rw [show s.prod = (factors p).prod from Multiset.prod_toList _, mul_comm, ← huc, hu]
  have hs : ∀ q ∈ s, q ≠ 0 ∧ q.totalDegree = 1 := by
    intro q hq
    have hq' : q ∈ factors p := by simpa [s] using hq
    exact ⟨(prime_of_factor q hq').ne_zero, h q hq'⟩
  obtain ⟨hs0, hsd, hsc⟩ := top_component_list_prod s hs
  have hlen : s.length = n := by
    calc
      s.length = s.prod.totalDegree := hsd.symm
      _ = p.totalDegree := by
        rw [hprod, totalDegree_mul_of_isDomain (hc.map C).ne_zero hs0, totalDegree_C, zero_add]
      _ = n := hh.totalDegree hp
  let forms := s.map (homogeneousComponent 1)
  have hlen' : forms.length = n := by simpa [forms] using hlen
  have hforms : p = C c * forms.prod := by
    calc
      p = homogeneousComponent n p := (homogeneousComponent_eq_self hh).symm
      _ = C c * forms.prod := by rw [hprod, homogeneousComponent_C_mul, ← hlen, hsc]
  subst hlen'
  refine ⟨c, fun i => forms[i.1], ?_, ?_⟩
  · intro i
    change (forms[i.1]).IsHomogeneous 1
    obtain ⟨q, _, hq⟩ := List.mem_map.mp (List.getElem_mem (l := forms) i.isLt)
    rw [← hq]
    exact homogeneousComponent_isHomogeneous 1 q
  · simpa only [Fin.prod_univ_getElem] using hforms

theorem OMA.solution : type_of% @OMA.S_mo_470889.main := by
  intro m n p hp hh
  constructor
  · rintro ⟨L, hL, hprod⟩
    refine ⟨?_, ?_⟩
    · intro hn
      subst n
      simpa using hprod
    · intro q hq
      have hprime := prime_of_factor q hq
      have hdvd : q ∣ ∏ i, L i := hprod ▸ dvd_of_mem_factors hq
      obtain ⟨i, _, hi⟩ := (hprime.dvd_finsetProd_iff L).mp hdvd
      have hle := (totalDegree_le_of_dvd_of_isDomain hi (hL i).1).trans
        (hL i).2.totalDegree_le
      have hpos : q.totalDegree ≠ 0 := by
        intro hzero
        have hC := totalDegree_eq_zero_iff_eq_C.mp hzero
        have hc : coeff 0 q ≠ 0 := fun h => hprime.ne_zero (by simpa [h] using hC)
        exact hprime.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr
          ⟨isUnit_iff_ne_zero.mpr hc, hzero⟩)
      omega
  · rintro ⟨hzero, hfac⟩
    cases n with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, by simpa using hzero rfl⟩
    | succ n =>
      obtain ⟨c, L, hL, hprod⟩ := split_up_to_scalar hp hh hfac
      let L' : Fin (n + 1) → MvPolynomial (Fin m) ℂ :=
        Fin.cons (C c * L 0) (fun i : Fin n => L i.succ)
      have hprod' : p = ∏ i, L' i := by
        rw [hprod, Fin.prod_univ_succ L, Fin.prod_univ_succ L']
        simp [L', mul_assoc]
      refine ⟨L', fun i => ⟨?_, ?_⟩, hprod'⟩
      · intro h
        exact hp (hprod'.trans (Finset.prod_eq_zero (Finset.mem_univ i) h))
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact (hL 0).C_mul c
        · exact hL j.succ
