import OMAStatements.S_oeis_a159082
import Mathlib.Tactic

-- Reduction oeis-a159082.R1 of A159082: Numbers whose squares added to 7! are prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a159082: the three OEIS comments are instances of Bunyakovsky and Schinzel

The target asks for three infinite sets:
* the terms `k` with `k^2 + 7!` prime,
* the terms that are themselves prime,
* the terms that are perfect squares.

* `H1`: Bunyakovsky for the quadratic family `X^2 + c` with `c > 0` (open).
* `H2`: Bunyakovsky for the quartic family `X^4 + c` with `c > 0`, `c ≠ 4 m^4` (open).
  The excluded values are exactly those for which `X^4 + c` is reducible over the rationals,
  namely `c = 4 m^4`, where `(X^2 - 2mX + 2m^2)(X^2 + 2mX + 2m^2) = X^4 + 4 m^4`.
* `H3`: Schinzel's hypothesis H for the pair `(X, X^2 + c)` with `c > 0` (open).

The reduction proves the local (Schinzel) conditions for `c = 7! = 5040` by explicit residues,
and derives the three conjuncts: the third one by mapping `m` to the square `m^2`.
-/

namespace OMA.R_oeis_a159082_R1

/-- Bunyakovsky for `X^2 + c`, `c > 0`: open. -/
def H1 : Prop :=
  ∀ c : ℕ, 0 < c →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ^ 2 + c) →
    {k : ℕ | 0 < k ∧ (k ^ 2 + c).Prime}.Infinite

/-- Bunyakovsky for `X^4 + c`, `c > 0`, `c ≠ 4 m^4`: open. -/
def H2 : Prop :=
  ∀ c : ℕ, 0 < c → (∀ m : ℕ, c ≠ 4 * m ^ 4) →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ^ 4 + c) →
    {m : ℕ | 0 < m ∧ (m ^ 4 + c).Prime}.Infinite

/-- Schinzel's hypothesis H for the pair `(X, X^2 + c)`, `c > 0`: open. -/
def H3 : Prop :=
  ∀ c : ℕ, 0 < c →
    (∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ∧ ¬ p ∣ k ^ 2 + c) →
    {k : ℕ | 0 < k ∧ k.Prime ∧ (k ^ 2 + c).Prime}.Infinite

lemma fac : Nat.factorial 7 = 5040 := by decide

lemma not_dvd_5041 {p : ℕ} (hp : p.Prime) (hp71 : p ≠ 71) : ¬ p ∣ 5041 := by
  intro hd
  have h71 : Nat.Prime 71 := by norm_num
  have hsq : p ∣ 71 ^ 2 := by
    rw [show (71 : ℕ) ^ 2 = 5041 by norm_num]
    exact hd
  have hd71 : p ∣ 71 := hp.dvd_of_dvd_pow hsq
  have heq : 71 = p := (h71.dvd_iff_eq hp.ne_one).mp hd71
  exact hp71 heq.symm

/-- The local condition for `X^2 + 5040`. -/
lemma local_quad : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ^ 2 + 5040 := by
  intro p hp
  by_cases h : p ∣ 5040
  · have hp71 : p ≠ 71 := by
      intro hp71
      subst hp71
      norm_num at h
    refine ⟨1, ?_⟩
    have h1 : (1 : ℕ) ^ 2 + 5040 = 5041 := by norm_num
    rw [h1]
    exact not_dvd_5041 hp hp71
  · refine ⟨0, ?_⟩
    simpa using h

/-- The local condition for `X^4 + 5040`. -/
lemma local_quart : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ^ 4 + 5040 := by
  intro p hp
  by_cases h : p ∣ 5040
  · have hp71 : p ≠ 71 := by
      intro hp71
      subst hp71
      norm_num at h
    refine ⟨1, ?_⟩
    have h1 : (1 : ℕ) ^ 4 + 5040 = 5041 := by norm_num
    rw [h1]
    exact not_dvd_5041 hp hp71
  · refine ⟨0, ?_⟩
    simpa using h

/-- The local condition for the pair `(X, X^2 + 5040)`. -/
lemma local_pair : ∀ p : ℕ, p.Prime → ∃ k : ℕ, ¬ p ∣ k ∧ ¬ p ∣ k ^ 2 + 5040 := by
  intro p hp
  by_cases hp71 : p = 71
  · subst hp71
    refine ⟨2, by norm_num, ?_⟩
    have h2 : (2 : ℕ) ^ 2 + 5040 = 5044 := by norm_num
    rw [h2]
    norm_num
  · refine ⟨1, hp.not_dvd_one, ?_⟩
    have h1 : (1 : ℕ) ^ 2 + 5040 = 5041 := by norm_num
    rw [h1]
    exact not_dvd_5041 hp hp71

/-- `5040` is not of the reducible quartic shape `4 m^4`. -/
lemma c_ne_4m4 : ∀ m : ℕ, 5040 ≠ 4 * m ^ 4 := by
  intro m h
  have h4 : m ^ 4 = 1260 := by omega
  have hm : m < 6 := by
    by_contra hge
    have h6 : 6 ≤ m := by omega
    have hle : 6 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left h6 4
    rw [h4] at hle
    norm_num at hle
  interval_cases m <;> norm_num at h4

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a159082.main := by
  intro h1 h2 h3
  have hfac : Nat.factorial 7 = 5040 := fac
  refine ⟨?_, ?_, ?_⟩
  · have h := h1 5040 (by norm_num) local_quad
    simpa [OMA.S_oeis_a159082.a159082Set, hfac] using h
  · have h := h3 5040 (by norm_num) local_pair
    simpa [OMA.S_oeis_a159082.a159082Set, hfac, and_assoc, and_left_comm, and_comm] using h
  · have h := h2 5040 (by norm_num) c_ne_4m4 local_quart
    refine Set.infinite_of_injOn_mapsTo (f := fun m : ℕ => m ^ 2) ?_ ?_ h
    · intro a _ b _ hab
      exact Nat.pow_left_injective (by norm_num) hab
    · intro m hm
      obtain ⟨hm0, hmp⟩ := hm
      refine ⟨?_, ⟨m, by ring⟩⟩
      simp only [OMA.S_oeis_a159082.a159082Set, Set.mem_setOf_eq, hfac]
      exact ⟨pow_pos hm0 2, by rwa [show (m ^ 2) ^ 2 = m ^ 4 by ring]⟩

end OMA.R_oeis_a159082_R1
