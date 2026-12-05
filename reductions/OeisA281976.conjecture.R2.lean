import FormalConjectures.OEIS.«281976»

-- Reduction OeisA281976.conjecture.R2
-- Credit: @perturbedmuffin

/-!
# Twelve mixed ternary forms

Each listed coefficient is the sum of two squares of coordinates satisfying
Sun's linked-square conditions. Scaling those two coordinates by the square
of one common multiplier leaves a sum-of-two-squares problem for the other
two coordinates. The hypotheses ask for one of these finitely many forms,
separately at odd and even fourth-power-free inputs.

The fourth-power induction follows the reduction by @JamesSlash in PR #6896.
-/

namespace OMA.R_OeisA281976_conjecture_R2

open OeisA281976

/-- One of the fixed mixed ternary forms represents every odd primitive input. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ),
      ∃ t : ℕ, c * t ^ 4 ≤ n ∧
        ∀ q ∈ (n - c * t ^ 4).primeFactors,
          q % 4 = 3 → Even (padicValNat q (n - c * t ^ 4))

/-- One of the fixed mixed ternary forms represents every even primitive input. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ),
      ∃ t : ℕ, c * t ^ 4 ≤ n ∧
        ∀ q ∈ (n - c * t ^ 4).primeFactors,
          q % 4 = 3 → Even (padicValNat q (n - c * t ^ 4))

theorem ray_seed (c : ℕ)
    (hc : c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ)) :
    ∃ x y : ℕ, c = x ^ 2 + y ^ 2 ∧ IsSquare x ∧ IsSquare (x + 24 * y) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;>
    subst c
  · exact ⟨1, 0, by norm_num, ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩
  · exact ⟨1, 1, by norm_num, ⟨1, by norm_num⟩, ⟨5, by norm_num⟩⟩
  · exact ⟨1, 2, by norm_num, ⟨1, by norm_num⟩, ⟨7, by norm_num⟩⟩
  · exact ⟨1, 5, by norm_num, ⟨1, by norm_num⟩, ⟨11, by norm_num⟩⟩
  · exact ⟨0, 6, by norm_num, ⟨0, by norm_num⟩, ⟨12, by norm_num⟩⟩
  · exact ⟨1, 7, by norm_num, ⟨1, by norm_num⟩, ⟨13, by norm_num⟩⟩
  · exact ⟨9, 3, by norm_num, ⟨3, by norm_num⟩, ⟨9, by norm_num⟩⟩
  · exact ⟨1, 12, by norm_num, ⟨1, by norm_num⟩, ⟨17, by norm_num⟩⟩
  · exact ⟨1, 15, by norm_num, ⟨1, by norm_num⟩, ⟨19, by norm_num⟩⟩
  · exact ⟨16, 2, by norm_num, ⟨4, by norm_num⟩, ⟨8, by norm_num⟩⟩
  · exact ⟨16, 10, by norm_num, ⟨4, by norm_num⟩, ⟨16, by norm_num⟩⟩
  · exact ⟨25, 1, by norm_num, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩⟩

theorem scale_square {x : ℕ} (hx : IsSquare x) (t : ℕ) : IsSquare (t ^ 2 * x) := by
  obtain ⟨r, hr⟩ := hx
  refine ⟨t * r, ?_⟩
  rw [hr]
  ring

theorem scale_linked {x y : ℕ} (h : IsSquare (x + 24 * y)) (t : ℕ) :
    IsSquare (t ^ 2 * x + 24 * (t ^ 2 * y)) := by
  rw [show t ^ 2 * x + 24 * (t ^ 2 * y) = t ^ 2 * (x + 24 * y) by ring]
  exact scale_square h t

theorem rep_of_ray {n c t : ℕ}
    (hc : c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ))
    (hle : c * t ^ 4 ≤ n)
    (hgood : ∀ q ∈ (n - c * t ^ 4).primeFactors,
      q % 4 = 3 → Even (padicValNat q (n - c * t ^ 4))) : A n := by
  obtain ⟨x, y, hcxy, hx, hy⟩ := ray_seed c hc
  obtain ⟨z, w, hr⟩ := Nat.eq_sq_add_sq_iff.mpr hgood
  have hs : n = (t ^ 2 * x) ^ 2 + (t ^ 2 * y) ^ 2 + z ^ 2 + w ^ 2 := by
    calc
      n = c * t ^ 4 + (n - c * t ^ 4) := by omega
      _ = _ := by rw [hr, hcxy]; ring
  have hxs := scale_square hx t
  have hys := scale_linked hy t
  rcases le_total z w with hzw | hwz
  · exact ⟨_, _, z, w, hs, hzw, hxs, hys⟩
  · exact ⟨_, _, w, z, by omega, hwz, hxs, hys⟩

theorem lift_rep {n : ℕ} (h : A n) (t : ℕ) : A (t ^ 4 * n) := by
  obtain ⟨x, y, z, w, hs, hzw, hx, hy⟩ := h
  refine ⟨t ^ 2 * x, t ^ 2 * y, t ^ 2 * z, t ^ 2 * w, ?_,
    Nat.mul_le_mul_left _ hzw, scale_square hx t, scale_linked hy t⟩
  rw [hs]
  ring

theorem main : H1 → H2 → type_of% @OeisA281976.conjecture := by
  intro h1 h2 n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simpa [hz] using OeisA281976.a_0
    by_cases hf : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · obtain ⟨c, hc, t, ht, hr⟩ := h2 n he hf
        exact rep_of_ray hc ht hr
      · obtain ⟨c, hc, t, ht, hr⟩ := h1 n ho hf
        exact rep_of_ray hc ht hr
    · push Not at hf
      obtain ⟨p, hp, m, rfl⟩ := hf
      have hm : 0 < m := by
        by_contra! hm
        have hm0 : m = 0 := by omega
        simp [hm0] at hz
      have hp4 : 1 < p ^ 4 := Nat.one_lt_pow (by decide) hp.one_lt
      have hlt : m < p ^ 4 * m := by
        simpa using Nat.mul_lt_mul_of_pos_right hp4 hm
      exact lift_rep (ih m hlt) p

end OMA.R_OeisA281976_conjecture_R2
