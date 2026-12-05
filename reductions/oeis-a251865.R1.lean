import OMAStatements.S_oeis_a251865

-- Reduction oeis-a251865.R1 of A251865: Irregular triangle read by rows in which row n lists the maximal-order elements (<n) mod n.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: rows `n = q ^ j` (`q` prime, `j` large). For `m = 3, 5 (mod 8)` take `q = 2` (H2); otherwise
-- take an odd prime `p` for which `m` is a primitive root modulo `p ^ 2` (H3, the Artin-type core),
-- and lift it to every `p ^ j` (H1, the classical lifting of primitive roots).

namespace OMA.R_oeis_a251865_R1

/-- Lifting: a primitive root modulo `p ^ 2` (`p` an odd prime) has maximal order modulo every
`p ^ j`, `j ≥ 2`. -/
def H1 : Prop :=
  ∀ p m j : ℕ, p.Prime → p ≠ 2 → orderOf (m : ZMod (p ^ 2)) = p * (p - 1) → 2 ≤ j →
    orderOf (m : ZMod (p ^ j)) = Monoid.exponent (ZMod (p ^ j))ˣ

/-- The 2-adic case: `m = 3, 5 (mod 8)` has maximal order modulo every `2 ^ j`, `j ≥ 3`. -/
def H2 : Prop :=
  ∀ m j : ℕ, (m % 8 = 3 ∨ m % 8 = 5) → 3 ≤ j →
    orderOf (m : ZMod (2 ^ j)) = Monoid.exponent (ZMod (2 ^ j))ˣ

/-- Artin-type core: every nonsquare `m` with `m ≠ 3, 5 (mod 8)` is a primitive root modulo `p ^ 2`
for some odd prime `p`. -/
def H3 : Prop :=
  ∀ m : ℕ, ¬ IsSquare m → m % 8 ≠ 3 → m % 8 ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a251865.main := by
  intro h1 h2 h3 m hm
  -- a prime `q` and a threshold `j0` with maximal order of `m` modulo every `q ^ j`, `j ≥ j0`
  obtain ⟨q, j0, hq, hord⟩ : ∃ q j0 : ℕ, 1 < q ∧ ∀ j, j0 ≤ j →
      orderOf (m : ZMod (q ^ j)) = Monoid.exponent (ZMod (q ^ j))ˣ := by
    by_cases h8 : m % 8 = 3 ∨ m % 8 = 5
    · exact ⟨2, 3, by norm_num, fun j hj => h2 m j h8 hj⟩
    · rw [not_or] at h8
      obtain ⟨p, hp, hp2, hpo⟩ := h3 m hm h8.1 h8.2
      exact ⟨p, 2, hp.one_lt, fun j hj => h1 p m j hp hp2 hpo hj⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  set j := j0 + a + m with hj
  have hlt : j < q ^ j := Nat.lt_pow_self hq
  have hpos : 0 < q ^ j := by positivity
  refine ⟨q ^ j, ⟨hpos, by omega, ?_, hord j (by omega)⟩, by omega⟩
  have : NeZero (q ^ j) := ⟨hpos.ne'⟩
  have hne : orderOf (m : ZMod (q ^ j)) ≠ 0 := by
    rw [hord j (by omega)]
    exact Monoid.exponent_ne_zero_of_finite
  have hfin : IsOfFinOrder (m : ZMod (q ^ j)) := orderOf_ne_zero_iff.mp hne
  exact (ZMod.isUnit_iff_coprime m (q ^ j)).mp hfin.isUnit

end OMA.R_oeis_a251865_R1
