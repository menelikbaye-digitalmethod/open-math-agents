import OMAStatements.S_mo_303320
import Mathlib
open Polynomial OMA.S_mo_303320

theorem OMA.solution : type_of% @OMA.S_mo_303320.main := by
  refine ⟨1, ?_, ?_⟩
  · intro I h
    by_cases hb : I = ⊥
    · exact Or.inl hb
    right
    obtain ⟨f,hf,h0⟩ : ∃ f ∈ I, f ≠ 0 := by
      by_contra! hn
      exact hb (le_antisymm (fun x hx => by simpa using hn x hx) bot_le)
    have aux (n : ℕ) : ∀ f : ℂ[X], f.natDegree = n → f ∈ I → f ≠ 0 → I = ⊤ := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro f hn hf h0
        by_cases hz : f.natDegree = 0
        · obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hz
          apply I.eq_top_of_isUnit_mem hf
          exact (isUnit_iff_ne_zero.mpr (show c ≠ 0 by aesop)).map C
        · apply ih (derivative f).natDegree (hn ▸ natDegree_derivative_lt hz) _ rfl
          · simpa using I.sub_mem (h f hf) (I.mul_mem_left 1 hf)
          · exact fun he => hz (derivative_eq_zero.mp he)
    exact aux _ f rfl hf h0
  · rintro ⟨p,q,hp,hq,h⟩
    have h1 := degree_derivative_lt hp
    have h2 := degree_derivative_lt hq
    have ha : (derivative p*q).degree < (p*q).degree := by
      rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right (degree_ne_bot.mpr hq) h1
    have hb : (p*derivative q).degree < (p*q).degree := by
      rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_left (degree_ne_bot.mpr hp) h2
    have hadd := degree_add_eq_left_of_degree_lt ha
    have hsub : (p*q + derivative p*q - p*derivative q).degree = (p*q).degree := by
      rw [degree_sub_eq_left_of_degree_lt (show (p*derivative q).degree < (p*q+derivative p*q).degree by rwa [hadd]), hadd]
    rw [one_mul, degree_mul, degree_X, hsub, degree_eq_natDegree (mul_ne_zero hp hq)] at h
    norm_cast at h
    omega
