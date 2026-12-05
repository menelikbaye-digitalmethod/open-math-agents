import OMAStatements.S_mo_44807
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_44807.main) := by
  intro claim
  have hX : ¬ IsUnit (Polynomial.X : Polynomial ℂ) := by
    intro h
    have h' := h.map (Polynomial.evalRingHom (0 : ℂ))
    simpa using h'
  have hyp : ∃ q : Polynomial ℂ, q ≠ 0 ∧ ¬ IsUnit q ∧
      ({0} : Set ℂ) = {x | q.eval x = 0} := by
    refine ⟨Polynomial.X, Polynomial.X_ne_zero, hX, ?_⟩
    ext x
    simp
  obtain ⟨p, hp, hz⟩ := (claim {0} hyp).mp (by
    intro g h x
    simp [mul_eq_zero, Units.ne_zero])
  have he : p = Polynomial.C (p.eval 1) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ))
      (fun a b hab => Nat.succ.inj (Nat.cast_injective hab))).mono
    rintro _ ⟨n, rfl⟩
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simpa using hp (Units.mk0 _ hn) 1 1
  have h0 : p.eval 0 = 0 := by
    have hm : (0 : ℂ) ∈ ({0} : Set ℂ) := by simp
    rwa [hz] at hm
  have h1 : p.eval 1 = 0 := calc
    p.eval 1 = p.eval 0 := by conv_rhs => rw [he, Polynomial.eval_C]
    _ = 0 := h0
  have hm : (1 : ℂ) ∈ ({0} : Set ℂ) := by
    rw [hz]
    exact h1
  simpa using hm
