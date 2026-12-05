import OMAStatements.S_mo_449959
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449959.main) := by
  intro h
  let a : Fin 2 →₀ ℕ := .single 0 1 + .single 1 1
  let b : Fin 2 →₀ ℕ := .single 0 2
  let c : Fin 2 →₀ ℕ := .single 1 2
  let f : MvPolynomial (Fin 2) ℚ := monomial b 1 + monomial a 1 + monomial c 1
  have mem (x : Fin 2 →₀ ℕ) (hx : x = b ∨ x = a ∨ x = c) : x ∈ f.support := by
    rcases hx with rfl | rfl | rfl <;>
      simp [mem_support_iff, f, a, b, c, coeff_monomial, Finsupp.ext_iff, Fin.forall_fin_two]
  obtain ⟨m, hm⟩ := h ℚ 2 f a (mem a (.inr (.inl rfl))) fun x hx hax => by
    have h3 : x = b ∨ x = a ∨ x = c := by
      by_contra! hne; simp [mem_support_iff, f, coeff_monomial, hne.1.symm, hne.2.1.symm, hne.2.2.symm] at hx
    rcases h3 with rfl | rfl | rfl
    · exact absurd (hax 1) (by simp [a, b])
    · rfl
    · exact absurd (hax 0) (by simp [a, c])
  have h1 : m.toSyn b ≤ m.toSyn a := hm ▸ MonomialOrder.le_degree (mem b (.inl rfl))
  have h2 : m.toSyn c ≤ m.toSyn a := hm ▸ MonomialOrder.le_degree (mem c (.inr (.inr rfl)))
  have hsyn : m.toSyn b + m.toSyn c = m.toSyn a + m.toSyn a := by
    rw [← map_add, ← map_add, show b + c = a + a by ext i; fin_cases i <;> simp [a, b, c]]
  rcases lt_or_eq_of_le h1 with hlt | heq
  · exact lt_irrefl _ (hsyn ▸ add_lt_add_of_lt_of_le hlt h2)
  · have := congrArg (· 1) (m.toSyn.injective heq); simp [a, b] at this
