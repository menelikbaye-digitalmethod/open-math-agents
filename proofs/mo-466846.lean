import OMAStatements.S_mo_466846
import Mathlib

namespace OMA.P_mo_466846

open OMA.S_mo_466846 MvPolynomial

private noncomputable abbrev x : PlanePoly := X 0
private noncomputable abbrev y : PlanePoly := X 1

private theorem evalMax (p : Fin 2 → ℂ) : (RingHom.ker (eval p)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun z => ⟨C z, eval_C z⟩

private theorem pairNonmax (u v : PlanePoly) (p : Fin 2 → ℂ)
    (hu : eval 0 u = 0) (hv : eval 0 v = 0)
    (hup : eval p u = 0) (hvp : eval p v = 0) (hp : p 0 ≠ 0) :
    ¬ (Ideal.span {u, v}).IsMaximal := by
  intro h
  have h₀ : Ideal.span {u, v} = RingHom.ker (eval 0) :=
    h.eq_of_le (evalMax 0).ne_top (Ideal.span_le.mpr (by
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
          exact And.intro hu hv))
  have h₁ : Ideal.span {u, v} = RingHom.ker (eval p) :=
    h.eq_of_le (evalMax p).ne_top (Ideal.span_le.mpr (by
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
          exact And.intro hup hvp))
  have hx : x ∈ RingHom.ker (eval 0 : PlanePoly →+* ℂ) := by simp
  rw [← h₀, h₁] at hx
  exact hp (by simpa using hx)

private theorem origin_le {I : Ideal PlanePoly} (hx : x ∈ I) (hy : y ∈ I) :
    RingHom.ker (eval 0) ≤ I := by
  intro f hf
  have hzero : eval (0 : Fin 2 → ℂ) f = 0 := hf
  have heval : Ideal.Quotient.mkₐ ℂ I =
      (Algebra.ofId ℂ (PlanePoly ⧸ I)).comp (aeval (0 : Fin 2 → ℂ)) := by
    ext i
    fin_cases i
    · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    · simpa using (Ideal.Quotient.eq_zero_iff_mem.mpr hy)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Ideal.Quotient.mkₐ ℂ I f = 0
  rw [heval, AlgHom.comp_apply]
  change algebraMap ℂ (PlanePoly ⧸ I) (eval 0 f) = 0
  rw [hzero, map_zero]

end OMA.P_mo_466846

open OMA.S_mo_466846 MvPolynomial OMA.P_mo_466846 in
theorem OMA.solution : type_of% @OMA.S_mo_466846.main := by
  intro h
  let v : PlanePoly := y + x ^ 2 * (x - 1)
  let w : PlanePoly := x * (x + 1)
  have hy₀ : eval 0 y = 0 := by simp
  have hv₀ : eval 0 v = 0 := by simp [v]
  have hw₀ : eval 0 w = 0 := by simp [w]
  have huv := pairNonmax y v ![1, 0] hy₀ hv₀ (by simp) (by norm_num [v]) (by simp)
  have huw := pairNonmax y w ![-1, 0] hy₀ hw₀ (by simp) (by norm_num [w]) (by simp)
  have hvw := pairNonmax v w ![-1, 2] hv₀ hw₀ (by norm_num [v]) (by norm_num [w]) (by simp)
  let I : Ideal PlanePoly := Ideal.span {y, v, w}
  have hyI : y ∈ I := Ideal.subset_span (by simp)
  have hvI : v ∈ I := Ideal.subset_span (by simp)
  have hwI : w ∈ I := Ideal.subset_span (by simp)
  have hxI : x ∈ I := by
    have hdiff := I.sub_mem (I.sub_mem hvI hyI) (I.mul_mem_left (x - 2) hwI)
    have hid : C (1 / 2 : ℂ) * (v - y - (x - 2) * w) = x := by
      have hpoly : v - y - (x - 2) * w = 2 * x := by dsimp [v, w]; ring
      have hcoeff : C (1 / 2 : ℂ) * (2 : PlanePoly) = 1 := by
        rw [← map_ofNat (C : ℂ →+* PlanePoly) 2, ← map_mul]
        norm_num
      rw [hpoly, ← mul_assoc, hcoeff, one_mul]
    rw [← hid]
    exact I.mul_mem_left _ hdiff
  have hI : I = RingHom.ker (eval 0) :=
    (evalMax 0).eq_of_le
      (ne_top_of_le_ne_top (evalMax 0).ne_top
        (Ideal.span_le.mpr (by
          simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
          exact And.intro hy₀ (And.intro hv₀ hw₀))))
      (origin_le hxI hyI) |>.symm
  have hm : I.IsMaximal := hI ▸ evalMax 0
  obtain ⟨p, -, huniq, ht, -, -⟩ := (h y v w huv huw hvw).mp hm
  have hp : (0 : Fin 2 → ℂ) = p := huniq 0 ⟨hy₀, hv₀, hw₀⟩
  rw [← hp] at ht
  exact ht (by norm_num [Transverse, v, pderiv_mul, pderiv_pow, pderiv_one, Pi.single_apply])
