import OMAStatements.S_mo_433596
import Mathlib
open OMA.S_mo_433596 MvPolynomial
private abbrev K := ℚ
private abbrev A := P K (Fin 1)
private abbrev T := P K (Fin 2)
private noncomputable def f : T →ₐ[K] A := aeval (fun i => if i = 0 then X 0 else X 0 ^ 3)
private def wt (m : Fin 2 →₀ ℕ) := m 0 + 3 * m 1
private theorem injectLow (p : T) (hd : p.totalDegree ≤ 2) (hz : f p = 0) : p = 0 := by
  classical
  have bound (m) (hm : m ∈ p.support) : m 0 + m 1 ≤ 2 := by
    have := (le_totalDegree hm).trans hd
    rwa [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at this
  have mon (m : Fin 2 →₀ ℕ) (c : K) : f (monomial m c) = C c * X 0 ^ wt m := by
    rw [f, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, algebraMap_eq]
    simp [wt, pow_add, pow_mul]
  by_contra hn
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (show p.support ≠ ∅ by simpa using hn)
  have E := congrArg (coeff (Finsupp.single (0 : Fin 1) (wt m))) hz
  nth_rw 1 [p.as_sum] at E
  simp only [map_sum, coeff_sum, mon, coeff_C_mul, coeff_X_pow, coeff_zero] at E
  rw [Finset.sum_eq_single_of_mem m hm] at E
  · exact mem_support_iff.mp hm (by simpa using E)
  · intro b hb hbm
    have ne : wt b ≠ wt m := by
      intro he
      apply hbm
      have h1 := bound b hb
      have h2 := bound m hm
      unfold wt at he
      ext i
      fin_cases i <;> dsimp <;> omega
    simp [ne]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433596.main) := by
  intro h
  have qa : quadratic K A := by
    refine ⟨Fin 1, AlgHom.id K A, Function.surjective_id, ?_⟩
    have e : {p : A | (AlgHom.id K A) p = 0 ∧ p.totalDegree ≤ 2} = {0} := by ext; simp; aesop
    rw [e]; ext; simp
  have hf : Function.Surjective f := by
    intro p
    refine ⟨rename (fun _ => (0 : Fin 2)) p, ?_⟩
    induction p using MvPolynomial.induction_on with
    | C a => simp [f]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp => have hi : i = 0 := Subsingleton.elim _ _; simp [f] at hp ⊢; simp [hp,hi]
  have low : ∀ n ≤ 2, ∀ p, rel f n p → p = 0 := by
    intro n hn p hp
    obtain ⟨hom,q,hq,he⟩ := hp
    by_contra nz
    have hd := hom.totalDegree nz
    have dq : q.totalDegree ≤ 2 := by rcases hq with rfl | hq; simp; omega
    have ee := injectLow (p-q) ((totalDegree_sub _ _).trans (max_le (hd ▸ hn) dq)) (by simp [he])
    have eq := sub_eq_zero.mp ee
    rcases hq with rfl | hq
    · exact nz eq
    · rw [← eq,hd] at hq; omega
  have hh := h K A (Fin 2) qa f hf (low 1 (by decide)) 3 ((X 0 : T)^3)
  have hr : rel f 3 ((X 0 : T)^3) := by
    refine ⟨?_, X 1, Or.inr ?_, ?_⟩
    · simpa using (isHomogeneous_X (R := K) (0 : Fin 2)).pow 3
    · simp
    · simp [f]
  have he : {q | rel f 2 q} ⊆ ({0} : Set T) := fun q hq => low 2 (by decide) q hq
  have hz := Ideal.span_mono he (hh hr)
  simpa using hz
