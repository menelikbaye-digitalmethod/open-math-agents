import OMAStatements.S_mo_25599
import Mathlib

open OMA.S_mo_25599

private theorem pt_ext {p q : X} (hx : x p = x q) (hy : y p = y q)
    (hz : z p = z q) : p = q := Subtype.ext (Prod.ext hx (Prod.ext hy hz))

private theorem sign_sq (i : Bool) : sign i ^ 2 = 1 := by cases i <;> norm_num [sign]
private theorem sign_ne (i : Bool) : sign i ≠ 0 := by cases i <;> norm_num [sign]
private theorem geom (p : X) : x p * y p = z p ^ 2 - 1 := p.property

private theorem eval_diagonal (f : MvPolynomial Bool ℂ) :
    ∃ g : Polynomial ℂ, ∀ a : ℂ, g.eval a = MvPolynomial.eval (fun _ => a) f := by
  refine ⟨MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X) f, ?_⟩
  intro a
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem OMA.solution : type_of% @OMA.S_mo_25599.main := by
  have hchart : ∀ (i : Bool) (a u t : ℂ), act t (chart i a u) = chart i a (u+t) := by
    intros
    apply pt_ext <;> simp only [x, y, z, act, chart] <;> ring
  have hmixed : mixedDiagonal = {q | q.1 = q.2 ∧ q.1 ≠ 0} := by
    ext q
    change (∃ t : ℂ, act t (chart false q.1 0) = chart true q.2 0) ↔ _
    constructor
    · rintro ⟨t, ht⟩
      have hx := congrArg x ht
      have hz := congrArg z ht
      simp [x, act, chart] at hx
      simp [z, x, act, chart, sign] at hz
      exact ⟨hx, fun h => by rw [h, mul_zero] at hz; norm_num at hz⟩
    · rintro ⟨h, h0⟩
      refine ⟨2 / q.1, ?_⟩
      rw [← h]
      apply pt_ext <;> simp [x, y, z, act, chart, sign] <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hmixed, ?_⟩
  · intro p
    apply pt_ext <;> simp [act, x, y, z]
  · intros
    apply pt_ext <;> simp only [act, x, y, z] <;> ring
  · intro t p hp
    have hz := congrArg z hp
    have hy := congrArg y hp
    change z p + t*x p = z p at hz
    change y p + 2*t*z p + t^2*x p = y p at hy
    have ht : t*x p = 0 := by linear_combination hz
    rcases mul_eq_zero.mp ht with h | h
    · exact h
    · have hzn : z p ≠ 0 := by
        intro hz0
        have hh := geom p
        simp [h, hz0] at hh
      simpa [h, hzn] using hy
  · intro p
    by_cases hp : x p = 0
    · have hh := geom p
      have hz : (z p - 1)*(z p + 1) = 0 := by
        rw [hp] at hh
        linear_combination -hh
      rcases mul_eq_zero.mp hz with h | h
      · exact Or.inr (Or.inr (by simpa [sign] using sub_eq_zero.mp h))
      · exact Or.inl (Or.inr (by simp [sign]; linear_combination h))
    · exact Or.inl (Or.inl hp)
  · intro i
    refine ⟨?_, ?_, hchart i, ?_, ?_⟩
    · rintro ⟨a,u⟩ ⟨b,v⟩ h
      have ha : a = b := congrArg x h
      subst b
      congr 1
      have hz := congrArg z h
      have hy := congrArg y h
      change sign i + a*u = sign i + a*v at hz
      change 2*sign i*u + a*u^2 = 2*sign i*v + a*v^2 at hy
      by_cases ha : a = 0
      · have hy' : 2 * sign i * u = 2 * sign i * v := by simpa [ha] using hy
        have h' : (2*sign i)*(u-v) = 0 := by linear_combination hy'
        exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) (sign_ne i)))
      · exact mul_left_cancel₀ ha (add_left_cancel hz)
    · ext p
      constructor
      · rintro ⟨⟨a,u⟩, rfl⟩
        change a ≠ 0 ∨ sign i + a*u = sign i
        by_cases ha : a = 0 <;> simp [ha]
      · intro hp
        change x p ≠ 0 ∨ z p = sign i at hp
        by_cases hx : x p = 0
        · have hz := hp.resolve_left (not_not.mpr hx)
          refine ⟨(x p, y p / (2*sign i)), ?_⟩
          apply pt_ext
          · rfl
          · change 2*sign i*(y p/(2*sign i)) + x p*(y p/(2*sign i))^2 = y p
            rw [hx, zero_mul, add_zero]
            field_simp [sign_ne i]
          · change sign i + x p*(y p/(2*sign i)) = z p
            simp [hx, hz]
        · refine ⟨(x p, (z p-sign i)/x p), ?_⟩
          apply pt_ext
          · rfl
          · change 2*sign i*((z p-sign i)/x p) + x p*((z p-sign i)/x p)^2 = y p
            field_simp
            linear_combination -geom p - sign_sq i
          · change sign i + x p*((z p-sign i)/x p) = z p
            field_simp
            ring
    · intro p hp
      rcases hp with hp | hp
      · exact Or.inl hp
      · right
        rw [hp, ← two_mul]
        exact mul_ne_zero (by norm_num) (sign_ne i)
    · intro a u
      constructor
      · intro ha
        change (sign i + a*u - sign i) / a = u
        field_simp
        ring
      · intro hu
        change sign i + a*u + sign i ≠ 0 at hu
        change (2*sign i*u + a*u^2) / (sign i + a*u + sign i) = u
        apply (div_eq_iff hu).mpr
        ring
  · ext p
    change ((x p ≠ 0 ∨ z p = sign false) ∧ (x p ≠ 0 ∨ z p = sign true)) ↔ x p ≠ 0
    by_cases h : x p = 0
    · simp [h, sign]
      intro hzminus hzplus
      rw [hzminus] at hzplus
      norm_num at hzplus
    · simp [h, sign]
  · rintro ⟨P, hP⟩
    have hzero : (0,0) ∈ mixedDiagonal := by
      rw [hP]
      intro f hf
      obtain ⟨g, hg⟩ := eval_diagonal f
      have hz : g = 0 := g.eq_zero_of_infinite_isRoot <|
        (Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))).mono (by
          intro a ha
          have ha0 : a ≠ 0 := ha.2
          have hmem : (a,a) ∈ mixedDiagonal := by rw [hmixed]; exact ⟨rfl, ha0⟩
          rw [hP] at hmem
          change g.eval a = 0
          rw [hg]
          simpa using hmem f hf)
      have heval : MvPolynomial.eval (fun _ : Bool => (0 : ℂ)) f = 0 := by
        rw [← hg 0, hz]
        simp
      simpa using heval
    rw [hmixed] at hzero
    exact hzero.2 rfl
