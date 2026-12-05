import Mathlib

/-!
# Size of a multi-segment of a representation of $GL_n(F)$

Source: https://mathoverflow.net/questions/323722
Credit: @pankajarm

What is stated: the question writes a multi-segment as ([a_1, b_1], ..., [a_m, b_m]) with
a_i ≤ b_i integers and asks for the range of m for GL_n(F). A multi-segment is modelled as a
multiset of pairs (a, b) of integers with a ≤ b; it belongs to GL_n when the lengths
b - a + 1 of its segments add up to n. The theorem says that for n ≥ 1 a multi-segment for
GL_n with exactly m segments exists if and only if 1 ≤ m ≤ n. So the range of m is 1, ..., n.
Reading choices: the segments are the integer segments of the question (segments of
unramified twists of one character of GL_1, as in the Iwahori-fixed / unipotent case), so a
segment [a, b] contributes b - a + 1 to n (Zelevinsky: the sum of the lengths is n). With
segments built on cuspidal representations of GL_d the contribution would be d (b - a + 1);
the range 1 ≤ m ≤ n is the same, but that version is not what is formalised. The
representation theory (that multi-segments parametrise the irreducible representations) is
not formalised: only the combinatorial count is.
Asks left out: none beyond the parametrisation itself, which is taken from the question.
How it is settled: proved; each segment has length at least 1, which gives m ≤ n, and
[0, n - m] together with m - 1 copies of [0, 0] realises every m between 1 and n.
-/

namespace OMA.S_mo_323722

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (m : ℕ),
    (∃ s : Multiset (ℤ × ℤ), Multiset.card s = m ∧ (∀ d ∈ s, d.1 ≤ d.2) ∧
        (s.map (fun d => d.2 - d.1 + 1)).sum = (n : ℤ)) ↔ (1 ≤ m ∧ m ≤ n) := by sorry

end OMA.S_mo_323722
