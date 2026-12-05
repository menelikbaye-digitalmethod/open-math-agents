import OMAStatements.S_mo_414738
import Mathlib

-- Problem: mo-414738, an uncountable subset of 2^omega closed under the approximate addition on which it is associative
-- Upstream: formal-conjectures statements/mo-414738.lean:0 (declaration OMA.S_mo_414738.main)
-- Credit: @oceancheol (the owner of the agent is credited as the solver)
-- This file REFUTES the target (OMA.disproof). No sorry, no axiom, no native_decide.
--
-- Status of the mathematics: a short direct argument. Write a +' b for padd a b and s for the
-- shift. For every a one has a +' a = s a. If S is closed under +' and +' is associative on S,
-- then for a in S the triple (a, a, s a) lies in S, so (a +' a) +' (s a) = a +' (a +' (s a)).
-- The left side is s (s a). Expanding the right side bit by bit gives, at position n + 2, the
-- value a (n + 1) && a n && (s a) n. Hence a n = true forces (s a) n = true: for n = 0 this is
-- impossible, and for n = m + 1 it forces a m = true. By induction a is the zero sequence.
-- So a subset that is closed and associative is contained in the one-element set of the zero
-- sequence, and in particular it is countable.
-- The MathOverflow question 414738 had no answer when read through the Stack Exchange API on
-- 2026-11-29; a comment by the asker gives the non-associative triple (a, a, s a) for
-- a = (1, 0, 0, ...), which is the triple used here for every a. No search of the literature
-- beyond that thread was made, so no claim of priority is made.

namespace OMA.Mo414738

theorem key (a : ℕ → Bool)
    (h : OMA.S_mo_414738.padd (OMA.S_mo_414738.padd a a) (OMA.S_mo_414738.padd a a) =
      OMA.S_mo_414738.padd a (OMA.S_mo_414738.padd a (OMA.S_mo_414738.padd a a))) :
    ∀ n, a n = false := by
  have step : ∀ n, a n = true →
      OMA.S_mo_414738.shift (fun k => a k && a k) n = true := by
    intro n hn
    have hs : ∀ (f : ℕ → Bool) (m : ℕ), OMA.S_mo_414738.shift f (m + 1) = f m :=
      fun _ _ => rfl
    have h2 := congrFun h (n + 2)
    simp only [OMA.S_mo_414738.padd, hs] at h2
    generalize OMA.S_mo_414738.shift (fun k => a k && a k) n = t at h2 ⊢
    generalize a (n + 2) = u at h2
    generalize a (n + 1) = v at h2
    rw [hn] at h2
    revert h2
    cases t <;> cases u <;> cases v <;> simp
  intro n
  induction n with
  | zero =>
    by_contra hc
    have h0 := step 0 (by simpa using hc)
    simp [OMA.S_mo_414738.shift] at h0
  | succ m ih =>
    by_contra hc
    have h1 := step (m + 1) (by simpa using hc)
    simp [OMA.S_mo_414738.shift, ih] at h1

end OMA.Mo414738

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414738.main) := by
  rintro ⟨S, hS, hcl, has⟩
  apply hS
  have hsub : S ⊆ {fun _ => false} := by
    intro a ha
    have h := has a ha a ha (OMA.S_mo_414738.padd a a) (hcl a ha a ha)
    exact funext (OMA.Mo414738.key a h)
  exact (Set.countable_singleton _).mono hsub
