import OMAStatements.S_oeis_a351902

/-!
Reduction oeis-a351902.R1 of A351902 (n = w^2 + x^2 + y^2 + z^2 + 3xyz with w > 0, x <= y <= z,
for every positive n except 23).

Taking x = 0 kills the cubic term, so any n that is a sum of three squares a^2 + b^2 + c^2 is
represented: sort the three so that p <= q <= r, then put w = r (positive since n > 0), x = 0,
y = p and z = q. By the Gauss-Legendre three-square theorem (H1, a classical theorem that is
not yet in Mathlib) this covers every n not of the form 4^a (8b + 7). The open core is H2: the
conjecture for n of the form 4^a (8b + 7), where the term 3xyz is really needed. Finally a
bounded search (all variables are at most 4) shows that 23 itself has no representation.

Credit: @loopstudioapp
-/

namespace OMA.R_oeis_a351902_R1

/-- The Gauss-Legendre three-square theorem. -/
def H1 : Prop := ∀ n : ℕ, (¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) →
  ∃ a b c : ℕ, n = a ^ 2 + b ^ 2 + c ^ 2

/-- The open core: positive n = 4^a (8b + 7) other than 23. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → (∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) → n ≠ 23 →
  ∃ w x y z : ℕ, 0 < w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + 3 * x * y * z

lemma rep3 (n p q r : ℕ) (hn : 0 < n) (h : n = p ^ 2 + q ^ 2 + r ^ 2) (hpq : p ≤ q)
    (hqr : q ≤ r) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + 3 * x * y * z := by
  refine ⟨r, 0, p, q, ?_, Nat.zero_le _, hpq, by rw [h]; ring⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · exfalso
    subst hr
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    simp at h
    omega
  · exact hr

lemma rep_of_three (n a b c : ℕ) (hn : 0 < n) (h : n = a ^ 2 + b ^ 2 + c ^ 2) :
    ∃ w x y z : ℕ, 0 < w ∧ x ≤ y ∧ y ≤ z ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + 3 * x * y * z := by
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | exact rep3 n a b c hn (by rw [h]) (by omega) (by omega)
    | exact rep3 n a c b hn (by rw [h]; ring) (by omega) (by omega)
    | exact rep3 n b a c hn (by rw [h]; ring) (by omega) (by omega)
    | exact rep3 n b c a hn (by rw [h]; ring) (by omega) (by omega)
    | exact rep3 n c a b hn (by rw [h]; ring) (by omega) (by omega)
    | exact rep3 n c b a hn (by rw [h]; ring) (by omega) (by omega)

lemma not_rep_23 : ¬ ∃ w x y z : ℕ, 0 < w ∧ x ≤ y ∧ y ≤ z ∧
    23 = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 + 3 * x * y * z := by
  rintro ⟨w, x, y, z, hw, hxy, hyz, h⟩
  have hw2 : w ^ 2 ≤ 23 := by
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (y ^ 2), Nat.zero_le (z ^ 2),
      Nat.zero_le (3 * x * y * z)]
  have hz2 : z ^ 2 ≤ 23 := by
    nlinarith [Nat.zero_le (x ^ 2), Nat.zero_le (y ^ 2), Nat.zero_le (w ^ 2),
      Nat.zero_le (3 * x * y * z)]
  have bw : w ≤ 4 := by
    by_contra hc
    have : 5 ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at this
    linarith
  have bz : z ≤ 4 := by
    by_contra hc
    have : 5 ^ 2 ≤ z ^ 2 := Nat.pow_le_pow_left (by omega) 2
    norm_num at this
    linarith
  interval_cases w <;> interval_cases z <;> interval_cases y <;> interval_cases x <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351902.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hno⟩
    by_contra h23
    by_cases hf : ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)
    · exact hno (h2 n hn hf h23)
    · obtain ⟨a, b, c, h⟩ := h1 n hf
      exact hno (rep_of_three n a b c hn h)
  · rintro rfl
    exact ⟨by norm_num, not_rep_23⟩

end OMA.R_oeis_a351902_R1
