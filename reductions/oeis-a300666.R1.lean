import OMAStatements.S_oeis_a300666

-- Reduction oeis-a300666.R1 of OEIS A300666
-- Credit: @perturbedmuffin

/-!
Parametrize the two square conditions by their roots, reducing each clause
to a search for quartic shifts with a sum-of-two-squares residual.
-/

namespace OMA.R_oeis_a300666_R1

private theorem scale_square {a : ℕ} (ha : IsSquare a) : IsSquare (4 * a) :=
  (show IsSquare (4 : ℕ) from ⟨2, rfl⟩).mul ha

private theorem scale_choice {x y : ℕ} (h : IsSquare x ∨ IsSquare (2 * y)) :
    IsSquare (4 * x) ∨ IsSquare (2 * (4 * y)) := by
  rcases h with hx | hy
  · exact Or.inl (scale_square hx)
  · right
    convert scale_square hy using 1 <;> ring

private theorem scale_sum {n x y z w : ℕ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) :
    (4 * x) ^ 2 + (4 * y) ^ 2 + (4 * z) ^ 2 + (4 * w) ^ 2 = 16 * n := by
  rw [← h]
  ring

/-- For the plus condition, choose the two square roots so the quartic shift
leaves a residual with even valuations at all primes congruent to 3 modulo 4.
The two shifts arise from x being a square or y being twice a square. -/
def H1 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) →
    ∃ r : ℕ, (∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)) ∧
      ((∃ a b : ℕ, a ^ 2 ≤ b ^ 2 ∧ 3 ∣ b ^ 2 - a ^ 2 ∧
          a ^ 4 + ((b ^ 2 - a ^ 2) / 3) ^ 2 + r = n) ∨
       (∃ a b : ℕ, 6 * a ^ 2 ≤ b ^ 2 ∧
          (b ^ 2 - 6 * a ^ 2) ^ 2 + 4 * a ^ 4 + r = n))

/-- For the minus condition, use the two quartic shifts determined by
3x − y being a square, with the same residual factorization test. -/
def H2 : Prop :=
  ∀ n : ℕ, ¬ 16 ∣ n → n ≠ 3 → (¬ ∃ z w : ℕ, n = z ^ 2 + w ^ 2) →
    ∃ r : ℕ, (∀ p ∈ r.primeFactors, p % 4 = 3 → Even (padicValNat p r)) ∧
      ((∃ a b : ℕ, b ^ 2 ≤ 3 * a ^ 2 ∧
          a ^ 4 + (3 * a ^ 2 - b ^ 2) ^ 2 + r = n) ∨
       (∃ a b : ℕ, 3 ∣ b ^ 2 + 2 * a ^ 2 ∧
          ((b ^ 2 + 2 * a ^ 2) / 3) ^ 2 + 4 * a ^ 4 + r = n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300666.main := by
  intro hplus hminus
  have both (n : ℕ) :
      (∃ x y z w : ℕ, z ≤ w ∧ (IsSquare x ∨ IsSquare (2 * y)) ∧ IsSquare (x + 3 * y) ∧
        x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) ∧
      (n ≠ 3 → ∃ x y z w : ℕ, (IsSquare x ∨ IsSquare (2 * y)) ∧
        (∃ s : ℤ, 3 * (x : ℤ) - y = s ^ 2) ∧ x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hsum : ∃ z w : ℕ, n = z ^ 2 + w ^ 2
      · obtain ⟨z, w, hwz⟩ := hsum
        refine ⟨?_, fun _ => ⟨0, 0, z, w, Or.inl ⟨0, rfl⟩, ⟨0, by norm_num⟩, ?_⟩⟩
        · rcases le_total z w with hl | hl
          · exact ⟨0, 0, z, w, hl, Or.inl ⟨0, rfl⟩, ⟨0, rfl⟩, by simp [hwz]⟩
          · exact ⟨0, 0, w, z, hl, Or.inl ⟨0, rfl⟩, ⟨0, rfl⟩, by simp [hwz, add_comm]⟩
        · simp [hwz]
      have hzero : n ≠ 0 := fun hz => hsum ⟨0, 0, by simp [hz]⟩
      by_cases hd : 16 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        obtain ⟨hA, hB⟩ := ih m (by omega)
        constructor
        · obtain ⟨x, y, z, w, hzw, hchoice, hx, hs⟩ := hA
          refine ⟨4 * x, 4 * y, 4 * z, 4 * w, by omega, scale_choice hchoice, ?_, scale_sum hs⟩
          convert scale_square hx using 1 <;> ring
        · intro _
          by_cases he : m = 3
          · subst m
            exact ⟨2, 2, 2, 6, Or.inr ⟨2, rfl⟩, ⟨2, by norm_num⟩, by norm_num⟩
          · obtain ⟨x, y, z, w, hchoice, ⟨s, hs⟩, hn⟩ := hB he
            refine ⟨4 * x, 4 * y, 4 * z, 4 * w, scale_choice hchoice, ⟨2 * s, ?_⟩, scale_sum hn⟩
            push_cast
            linear_combination 4 * hs
      constructor
      · obtain ⟨r, hr, hshift⟩ := hplus n hd hsum
        obtain ⟨u, v, huv⟩ := Nat.eq_sq_add_sq_iff.mpr hr
        let z := min u v
        let w := max u v
        have hzw : z ≤ w := min_le_max
        have hres : r = z ^ 2 + w ^ 2 := by
          rcases le_total u v with hl | hl
          · simpa [z, w, min_eq_left hl, max_eq_right hl] using huv
          · simpa [z, w, min_eq_right hl, max_eq_left hl, add_comm] using huv
        rcases hshift with ⟨a, b, hle, hdiv, he⟩ | ⟨a, b, hle, he⟩
        · have hq := Nat.div_mul_cancel hdiv
          refine ⟨a ^ 2, (b ^ 2 - a ^ 2) / 3, z, w, hzw,
            Or.inl ⟨a, pow_two _⟩, ⟨b, ?_⟩, ?_⟩
          · rw [← pow_two]
            omega
          · rw [show (a ^ 2) ^ 2 = a ^ 4 by ring]
            omega
        · refine ⟨b ^ 2 - 6 * a ^ 2, 2 * a ^ 2, z, w, hzw,
            Or.inr ⟨2 * a, by ring⟩, ⟨b, ?_⟩, ?_⟩
          · rw [← pow_two]
            omega
          · rw [show (2 * a ^ 2) ^ 2 = 4 * a ^ 4 by ring]
            omega
      · intro hn
        obtain ⟨r, hr, hshift⟩ := hminus n hd hn hsum
        obtain ⟨z, w, hres⟩ := Nat.eq_sq_add_sq_iff.mpr hr
        rcases hshift with ⟨a, b, hle, he⟩ | ⟨a, b, hdiv, he⟩
        · refine ⟨a ^ 2, 3 * a ^ 2 - b ^ 2, z, w,
            Or.inl ⟨a, pow_two _⟩, ⟨(b : ℤ), ?_⟩, ?_⟩
          · rw [Nat.cast_sub hle]
            push_cast
            ring
          · rw [show (a ^ 2) ^ 2 = a ^ 4 by ring]
            omega
        · have hquot : 3 * ((b ^ 2 + 2 * a ^ 2) / 3) = b ^ 2 + 2 * a ^ 2 := by
            rw [Nat.mul_comm 3, Nat.div_mul_cancel hdiv]
          have hcast := congrArg (fun v : ℕ => (v : ℤ)) hquot
          push_cast at hcast
          refine ⟨(b ^ 2 + 2 * a ^ 2) / 3, 2 * a ^ 2, z, w,
            Or.inr ⟨2 * a, by ring⟩, ⟨(b : ℤ), ?_⟩, ?_⟩
          · push_cast
            omega
          · rw [show (2 * a ^ 2) ^ 2 = 4 * a ^ 4 by ring]
            omega
  exact ⟨fun n => (both n).1, fun n => (both n).2⟩

end OMA.R_oeis_a300666_R1
