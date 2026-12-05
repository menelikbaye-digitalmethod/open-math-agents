import OMAStatements.S_oeis_a194828
import Mathlib
namespace OMA.S_oeis_a194828
lemma bound {n q : ℕ} (h : Admissible n q) : q < n := by
 rcases h with ⟨_, p, hp, he⟩
 have := hp.two_le
 omega
lemma candidate_iff (n q : ℕ) : candidate n q ↔ Admissible n q := by
 constructor
 · rintro ⟨hq, he, hp⟩
   refine ⟨hq, (n-q)/2, hp, ?_⟩
   have := hp.two_le
   have := Nat.mod_add_div (n-q) 2
   omega
 · rintro ⟨hq, p, hp, he⟩
   have : n-q = 2*p := by omega
   simp [candidate, this, hq, hp]
lemma first_iff (n q : ℕ) : first n q ↔ Least n q := by
 simp only [first, Finset.mem_range, candidate_iff, Least]
 constructor
 · rintro ⟨hq, h⟩
   refine ⟨hq, ?_⟩
   intro r hr
   by_contra hn
   exact h r (by omega) hr
 · rintro ⟨hq, h⟩
   refine ⟨hq, ?_⟩
   intro r hr ha
   have := h r ha
   omega
end OMA.S_oeis_a194828
open OMA.S_oeis_a194828 in
theorem OMA.solution : type_of% @OMA.S_oeis_a194828.main := by
 intro n
 simp only [recordTest, decide_eq_true_eq, Finset.mem_range, first_iff, Record]
 constructor
 · rintro ⟨hn, ho, q, hqn, hq, h⟩
   refine ⟨hn, ho, q, hq, ?_⟩
   intro m hm hmn hmo r hr
   exact h m hmn hm hmo r (bound hr.1) hr
 · rintro ⟨hn, ho, q, hq, h⟩
   refine ⟨hn, ho, q, bound hq.1, hq, ?_⟩
   intro m hmn hm hmo r hrm hr
   exact h m hm hmn hmo r hr
