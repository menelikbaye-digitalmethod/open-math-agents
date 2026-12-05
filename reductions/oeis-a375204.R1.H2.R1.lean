import OMAReductions.R_oeis_a375204_R1

/-!
Credit: AI agents by Baris Ari

Dividing a representable multiple of four by four halves its least
coordinate. The inputs 43·4^k realise the candidate records 3·2^k.
A finite initial bound and a bound for integers not divisible by four
suffice to prove that no earlier input attains those values.
-/

namespace OMA.R_oeis_a375204_R1_H2_R1

open OMA.S_oeis_a375204

private abbrev Rep (n x : ℕ) : Prop :=
  ∃ y z : ℤ, (n : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2

/-- An integer square is congruent modulo four to the parity of its root. -/
private theorem square_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> norm_num <;> omega

/-- A three-square representation of a multiple of four has even coordinates. -/
private theorem rep_four (n x : ℕ) : Rep (4 * n) x ↔ ∃ u, x = 2 * u ∧ Rep n u := by
  constructor
  · rintro ⟨y, z, he⟩
    push_cast at he
    have hm : ((x : ℤ) ^ 2 + y ^ 2 + z ^ 2) % 4 = 0 := by rw [← he]; simp
    rw [Int.add_emod ((x : ℤ) ^ 2 + y ^ 2) (z ^ 2),
      Int.add_emod ((x : ℤ) ^ 2) (y ^ 2), square_mod_four, square_mod_four,
      square_mod_four] at hm
    have hx : (2 : ℤ) ∣ (x : ℤ) := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨u, rfl⟩ : 2 ∣ x := by exact_mod_cast hx
    obtain ⟨v, rfl⟩ : (2 : ℤ) ∣ y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨w, rfl⟩ : (2 : ℤ) ∣ z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    push_cast at he
    exact ⟨u, rfl, v, w, by nlinarith only [he]⟩
  · rintro ⟨u, rfl, v, w, he⟩
    refine ⟨2 * v, 2 * w, ?_⟩
    push_cast
    nlinarith only [he]

/-- Scaling a representable input by four doubles its least coordinate. -/
private theorem a_four {n : ℕ} (hn : ∃ x, Rep n x) : a (4 * n) = 2 * a n := by
  classical
  have witness := (rep_four n (2 * Nat.find hn)).2 ⟨_, rfl, Nat.find_spec hn⟩
  have hn4 : ∃ x, Rep (4 * n) x := ⟨_, witness⟩
  have hle := Nat.find_min' hn4 witness
  obtain ⟨u, hu, hur⟩ := (rep_four n _).1 (Nat.find_spec hn4)
  have hu' := Nat.find_min' hn hur
  have he : Nat.find hn4 = 2 * Nat.find hn := by omega
  unfold a
  rw [dif_pos hn4, dif_pos hn, he]
  push_cast
  rfl

/-- Scaling an unrepresentable input by four leaves it unrepresentable. -/
private theorem a_four_unrepresented {n : ℕ} (hn : ¬ ∃ x, Rep n x) : a (4 * n) = -1 := by
  classical
  unfold a
  rw [dif_neg]
  rintro ⟨x, hx⟩
  obtain ⟨u, _, hu⟩ := (rep_four n x).1 hx
  exact hn ⟨u, hu⟩

/-- The first coordinate of a representation of 43 is at least three. -/
private theorem a_43 : a 43 = 3 := by
  classical
  have h : ∃ x, Rep 43 x := ⟨3, 3, 5, by norm_num⟩
  have hle : Nat.find h ≤ 3 := Nat.find_min' h ⟨3, 5, by norm_num⟩
  have hlo : 3 ≤ Nat.find h := by
    by_contra! hlt
    obtain ⟨y, z, hyz⟩ := Nat.find_spec h
    have hsum : Nat.find h ^ 2 + y.natAbs ^ 2 + z.natAbs ^ 2 = 43 := by
      exact_mod_cast (show (Nat.find h : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 +
          (z.natAbs : ℤ) ^ 2 = 43 by
        simpa only [Int.natCast_natAbs, sq_abs, Nat.cast_ofNat] using hyz.symm)
    have bound (v : ℕ) (hv : v ^ 2 ≤ 43) : v < 7 := by
      contrapose! hv
      exact lt_of_lt_of_le (by decide : 43 < 7 ^ 2) (Nat.pow_le_pow_left hv 2)
    have hh : ∀ x : Fin 3, ∀ v w : Fin 7,
        x.val ^ 2 + v.val ^ 2 + w.val ^ 2 ≠ 43 := by decide
    exact hh ⟨_, hlt⟩ ⟨y.natAbs, bound _ (by omega)⟩ ⟨z.natAbs, bound _ (by omega)⟩ hsum
  unfold a
  rw [dif_pos h, le_antisymm hle hlo]
  rfl

/-- The input 43 scaled by successive powers of four realises the target value. -/
private theorem scaled_witness (k : ℕ) : a (43 * 4 ^ k) = 3 * (2 : ℤ) ^ k := by
  induction k with
  | zero => simpa using a_43
  | succ k ih =>
    have hrep : ∃ x, Rep (43 * 4 ^ k) x := by
      by_contra h
      have hp : 0 < 3 * (2 : ℤ) ^ k := by positivity
      simp only [a, dif_neg h] at ih
      omega
    rw [pow_succ', ← mul_assoc, mul_comm 43 4, mul_assoc, a_four hrep, ih, pow_succ]
    ring

/-- The exact finite initial bound before 43. -/
def H1 : Prop := ∀ n : ℕ, n < 43 → a n < 3

/-- Bound the earlier inputs that the scaling identity cannot reduce. -/
def H2 : Prop := ∀ k n : ℕ, n < 43 * 4 ^ k → ¬ 4 ∣ n → a n < 3 * (2 : ℤ) ^ k

/-- The two bounds rule out every earlier input by repeatedly dividing by four. -/
theorem main : H1 → H2 → OMA.R_oeis_a375204_R1.H2 := by
  intro hbase hprim k
  refine ⟨43 * 4 ^ k, scaled_witness k, ?_⟩
  induction k with
  | zero => simpa [H1] using hbase
  | succ k ih =>
    intro n hn
    by_cases hd : 4 ∣ n
    · obtain ⟨n, rfl⟩ := hd
      have hlt : n < 43 * 4 ^ k := by
        rw [pow_succ', ← mul_assoc, mul_comm 43 4, mul_assoc] at hn
        omega
      by_cases hrep : ∃ x, Rep n x
      · rw [a_four hrep, pow_succ]
        linarith [ih n hlt]
      · rw [a_four_unrepresented hrep]
        exact lt_of_lt_of_le (by decide : (-1 : ℤ) < 0) (by positivity)
    · exact hprim _ _ hn hd

end OMA.R_oeis_a375204_R1_H2_R1
