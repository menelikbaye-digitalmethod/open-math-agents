import OMAStatements.S_mo_183158
import Mathlib

namespace OMA.P183158
open OMA.S_mo_183158

def K : Set Point := {q | q.1 = q.2.1 ∧ Real.sin (q.1 * Real.pi) = 0}

def S : Set Point := {q | q.2.2 = q.1 * q.2.1 ∧ q ∉ K}

def F (q : Point) : ℝ := q.2.2 - q.1 * q.2.1

lemma K_closed : IsClosed K := by
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) (by fun_prop)

lemma F_contDiff : ContDiff ℝ ⊤ F := by
  unfold F; fun_prop

lemma fderiv_ne (q : Point) : fderiv ℝ F q ≠ 0 := by
  intro h
  set e : Point := ((0:ℝ), (0:ℝ), (1:ℝ))
  have hd : HasFDerivAt F (fderiv ℝ F q) q :=
    (F_contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hin : HasDerivAt (fun t : ℝ => q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add q
  have h1 : HasDerivAt (F ∘ fun t : ℝ => q + t • e) (fderiv ℝ F q e) 0 := by
    apply HasFDerivAt.comp_hasDerivAt
    · simpa using hd
    · exact hin
  have h2 : HasDerivAt (F ∘ fun t : ℝ => q + t • e) 1 0 := by
    have : (F ∘ fun t : ℝ => q + t • e) = fun t => F q + t := by
      funext t; simp [F, e]; ring
    rw [this]
    simpa using (hasDerivAt_id (0:ℝ)).const_add (F q)
  have := h1.unique h2
  rw [h] at this
  simp at this

lemma surf : SmoothSurface S := by
  intro p hp
  refine ⟨Kᶜ, F, K_closed.isOpen_compl, hp.2, F_contDiff.contDiffOn, fun q _ => fderiv_ne q, ?_⟩
  ext q
  simp only [S, F, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff, sub_eq_zero]
  tauto

lemma line_comp (p v : Point) (t : ℝ) :
    (p + t • v).1 = p.1 + t * v.1 ∧ (p + t • v).2.1 = p.2.1 + t * v.2.1 ∧
      (p + t • v).2.2 = p.2.2 + t * v.2.2 := by
  simp

lemma line_v (p v : Point) (h : ∀ t : ℝ, p + t • v ∈ S) : v.1 * v.2.1 = 0 := by
  have h0 := (h 0).1
  have h1 := (h 1).1
  have h2 := (h (-1)).1
  simp only [line_comp] at h0 h1 h2
  nlinarith

lemma sin_int (x : ℝ) (h : Real.sin (x * Real.pi) = 0) : ∃ n : ℤ, x = n := by
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, (mul_right_cancel₀ Real.pi_ne_zero hn).symm⟩

lemma exc_sub : Exceptional S ⊆
    Set.range (fun mn : ℤ × ℤ => (((mn.1 : ℝ)), ((mn.2 : ℝ)), (mn.1 : ℝ) * mn.2)) := by
  rintro q ⟨hq, hnl⟩
  obtain ⟨s, t, z⟩ := q
  have hz : z = s * t := hq.1
  subst hz
  have hs : ∃ m : ℤ, s = m := by
    by_contra hc
    apply hnl
    refine ⟨((0:ℝ), (1:ℝ), s), by simp, fun y => ?_⟩
    simp only [S, K, Set.mem_setOf_eq, line_comp]
    refine ⟨by ring, ?_⟩
    rintro ⟨-, h2⟩
    exact hc (sin_int _ (by simpa using h2))
  have ht : ∃ m : ℤ, t = m := by
    by_contra hc
    apply hnl
    refine ⟨((1:ℝ), (0:ℝ), t), by simp, fun y => ?_⟩
    simp only [S, K, Set.mem_setOf_eq, line_comp]
    refine ⟨by ring, ?_⟩
    rintro ⟨h1, h2⟩
    apply hc
    obtain ⟨m, hm⟩ := sin_int _ h2
    exact ⟨m, by simp at h1; linarith⟩
  obtain ⟨m, rfl⟩ := hs
  obtain ⟨n, rfl⟩ := ht
  exact ⟨(m, n), rfl⟩

lemma exc_mem (n : ℕ) : (((n : ℝ) + 1), (0:ℝ), (0:ℝ)) ∈ Exceptional S := by
  have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨⟨by simp, ?_⟩, ?_⟩
  · rintro ⟨h1, -⟩
    simp at h1; linarith
  rintro ⟨v, hv, h⟩
  have hvv := line_v _ v h
  obtain ⟨a, b, c⟩ := v
  simp only at hvv
  rcases mul_eq_zero.1 hvv with ha | hb
  · subst ha
    by_cases hb : b = 0
    · subst hb
      have := (h 1).1
      simp only [line_comp] at this
      apply hv
      simp at this
      simp [this]
    · have := (h (((n:ℝ) + 1) / b)).2
      apply this
      simp only [K, Set.mem_setOf_eq, line_comp]
      refine ⟨by field_simp; ring, ?_⟩
      simp only [mul_zero, add_zero]
      have := Real.sin_nat_mul_pi (n + 1)
      push_cast at this
      exact this
  · subst hb
    by_cases ha : a = 0
    · subst ha
      have := (h 1).1
      simp only [line_comp] at this
      apply hv
      simp at this
      simp [this]
    · have := (h (-((n:ℝ) + 1) / a)).2
      apply this
      simp only [K, Set.mem_setOf_eq, line_comp]
      have e : (n:ℝ) + 1 + -((n:ℝ) + 1) / a * a = 0 := by field_simp; ring
      refine ⟨by rw [e]; ring, ?_⟩
      rw [e]; simp

end OMA.P183158

open OMA.P183158 in
theorem OMA.solution : type_of% @OMA.S_mo_183158.main := by
  refine ⟨S, surf, (Set.countable_range _).mono exc_sub, ?_⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (((n : ℝ) + 1), (0:ℝ), (0:ℝ)))
    ?_ exc_mem
  intro m n hmn
  simp only [Prod.mk.injEq] at hmn
  exact_mod_cast (add_right_cancel hmn.1)
