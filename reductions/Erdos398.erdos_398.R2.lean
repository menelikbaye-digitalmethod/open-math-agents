import FormalConjectures.ErdosProblems.«398»
import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Wilson prime and quadratic residue restrictions for Brocard's problem

Wilson forces a prime successor of a solution index to divide the square root.
For a prime two or three above the index, Wilson forces two to be a quadratic residue.

Credit: @aptimass
-/

namespace OMA.R_Erdos398_erdos_398_R2

/-- For Wilson primes above 7, rule out a square after removing the forced square factor. -/
def H1 : Prop :=
  ∀ p : ℕ, 8 < p → p.Prime → p ^ 2 ∣ (p - 1).factorial + 1 →
    ∀ k : ℕ, ((p - 1).factorial + 1) / p ^ 2 ≠ k ^ 2

/-- In the composite-successor case, only indices passing both neighboring prime tests remain. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ¬ (n + 1).Prime →
    (∀ p : ℕ, (p = n + 2 ∨ p = n + 3) → p.Prime → p % 8 = 1 ∨ p % 8 = 7) →
    ∀ m : ℕ, n.factorial + 1 ≠ m ^ 2

lemma neighboring_prime (n m p : ℕ) (hm : n.factorial + 1 = m ^ 2) (hp : p.Prime)
    (hp2 : p ≠ 2) (hnear : p = n + 2 ∨ p = n + 3) : p % 8 = 1 ∨ p % 8 = 7 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.exists_sq_eq_two_iff hp2).mp
  have hs : (n.factorial : ZMod p) + 1 = (m : ZMod p) ^ 2 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using
      congrArg (fun a : ℕ => (a : ZMod p)) hm
  have hw := ZMod.wilsons_lemma p
  have hz := ZMod.natCast_self p
  rcases hnear with h | h
  · have hz' : (n : ZMod p) + 2 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (show ((n + 2 : ℕ) : ZMod p) = 0 from h ▸ hz)
    have hn : (n : ZMod p) + 1 = -1 := by linear_combination hz'
    rw [show p - 1 = n + 1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, hn] at hw
    refine ⟨(m : ZMod p), ?_⟩
    linear_combination hw + hs
  · have hz' : (n : ZMod p) + 3 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (show ((n + 3 : ℕ) : ZMod p) = 0 from h ▸ hz)
    have hn1 : (n : ZMod p) + 1 = -2 := by linear_combination hz'
    have hn2 : (n : ZMod p) + 1 + 1 = -1 := by linear_combination hz'
    rw [show p - 1 = n + 2 by omega, Nat.factorial_succ (n + 1), Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_succ, Nat.cast_succ, hn2, hn1] at hw
    refine ⟨2 * (m : ZMod p), ?_⟩
    linear_combination -2 * hw + 4 * hs

lemma prime_successor (n m : ℕ) (hp : (n + 1).Prime) (hm : n.factorial + 1 = m ^ 2) :
    n + 1 ∣ m := by
  let _ : Fact (n + 1).Prime := ⟨hp⟩
  have hw : (n.factorial : ZMod (n + 1)) = -1 := by
    simpa only [Nat.add_sub_cancel] using ZMod.wilsons_lemma (n + 1)
  apply hp.dvd_of_dvd_pow (n := 2)
  rw [← hm, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hw, neg_add_cancel]

-- The finite square test follows the merged proof of R1.H2, specialized to the first eight indices.
lemma initial (n : ℕ) (hn : n < 8) :
    (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ n ∈ ({4, 5, 7} : Set ℕ) := by
  simp only [eq_comm (a := n.factorial + 1), Nat.exists_mul_self', Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact (by decide +kernel : ∀ j : Fin 8, (j.val.factorial + 1).sqrt ^ 2 = j.val.factorial + 1 ↔
    j.val = 4 ∨ j.val = 5 ∨ j.val = 7) ⟨n, hn⟩

theorem main : H1 → H2 → type_of% @Erdos398.erdos_398 := by
  intro h1 h2
  ext n
  change (∃ m : ℕ, n.factorial + 1 = m ^ 2) ↔ n ∈ ({4, 5, 7} : Set ℕ)
  by_cases hsmall : n < 8
  · exact initial n hsmall
  constructor
  · rintro ⟨m, hm⟩
    exfalso
    by_cases hp : (n + 1).Prime
    · obtain ⟨k, rfl⟩ := prime_successor n m hp hm
      rw [mul_pow] at hm
      have hd : (n + 1) ^ 2 ∣ n.factorial + 1 := ⟨k ^ 2, hm⟩
      have hq := h1 (n + 1) (by omega) hp (by simpa using hd) k
      simp only [Nat.add_sub_cancel] at hq
      exact hq (by rw [hm, Nat.mul_div_cancel_left _ (by positivity)])
    · apply h2 n (by omega) hp _ m hm
      intro p hnear hprime
      exact neighboring_prime n m p hm hprime (by rcases hnear with h | h <;> omega) hnear
  · intro hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    omega

end OMA.R_Erdos398_erdos_398_R2
