import OMAReductions.R_oeis_a273875_R1

-- Reduction oeis-a273875.R1.H2.R1 of step oeis-a273875.R1.H2
-- Credit: @TheBeems

/-!
Strip powers of four from the argument. The exponent modulo three determines
the factor multiplying the cube in the representation of the primitive part.
In the residue-one case, four times the primitive part can also supply an
all-odd representation.
-/

namespace OMA.R_oeis_a273875_R1_H2_R1

open OMA.S_oeis_a273875

private theorem mem_square_box {m : ℕ} {u : ℤ} (h : u ^ 2 ≤ m) :
    u ∈ Set.Icc (-(m : ℤ)) (m : ℤ) := by
  have hself (v : ℤ) : v ≤ v ^ 2 := by
    by_cases hn : v ≤ 0
    · exact hn.trans (sq_nonneg v)
    · have hp : 1 ≤ v := by omega
      simpa [pow_two] using (mul_le_mul_of_nonneg_left hp (by omega : (0 : ℤ) ≤ v))
  have hneg : -u ≤ u ^ 2 := by simpa using hself (-u)
  exact ⟨by omega, (hself u).trans h⟩

private theorem representations_finite (n : ℕ) :
    {p : ℤ × ℤ × ℤ × ℤ | P n p.1 p.2.1 p.2.2.1 p.2.2.2}.Finite := by
  let box : Set ℤ := Set.Icc (-(n : ℤ)) (n : ℤ)
  have hf : box.Finite := Set.finite_Icc _ _
  refine (hf.prod (hf.prod (hf.prod hf))).subset ?_
  rintro ⟨w, x, y, z⟩ hp
  have hs : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (n : ℤ) := hp.2.2.2
  have hw := sq_nonneg w
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  change w ∈ box ∧ x ∈ box ∧ y ∈ box ∧ z ∈ box
  exact ⟨mem_square_box (by omega), mem_square_box (by omega),
    mem_square_box (by omega), mem_square_box (by omega)⟩

private theorem lift_count {m k : ℕ} {w x y z : ℤ} {t : ℕ}
    (hw : 0 ≤ w) (hx : 0 < x) (hs : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ))
    (hc : x * y + 2 * y * z + 4 * z * x = (2 : ℤ) ^ (k % 3) * (t : ℤ) ^ 3) :
    0 < a (4 ^ k * m) := by
  let s : ℤ := 2 ^ k
  let e := (2 * k + 2) / 3
  have hpos : 0 < s := pow_pos (by decide) _
  have hpower : s ^ 2 = (4 : ℤ) ^ k := by
    dsimp [s]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    rfl
  have he : e * 3 = 2 * k + k % 3 := by dsimp [e]; omega
  unfold a
  apply (Set.ncard_pos (representations_finite _)).mpr
  refine ⟨(s * w, s * x, s * y, s * z), mul_nonneg hpos.le hw, mul_pos hpos hx,
    ⟨2 ^ e * t, ?_⟩, ?_⟩
  · change (s * x) * (s * y) + 2 * (s * y) * (s * z) + 4 * (s * z) * (s * x) =
      ((2 ^ e * t : ℕ) : ℤ) ^ 3
    calc
      _ = s ^ 2 * (x * y + 2 * y * z + 4 * z * x) := by ring
      _ = (2 : ℤ) ^ (2 * k + k % 3) * (t : ℤ) ^ 3 := by
        dsimp [s]
        rw [hc, pow_add, ← pow_mul, Nat.mul_comm k 2]
        ring
      _ = _ := by
        rw [← he, pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  · change (s * w) ^ 2 + (s * x) ^ 2 + (s * y) ^ 2 + (s * z) ^ 2 = ((4 ^ k * m : ℕ) : ℤ)
    calc
      _ = s ^ 2 * (w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) := by ring
      _ = _ := by rw [hpower, hs, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- An ordinary cube representation for the primitive part. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → ¬ 4 ∣ m → ∃ w x y z : ℤ, P m w x y z

/-- The factor-two representation or an all-odd representation at four times the primitive part. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → ¬ 4 ∣ m →
  (∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) ∧
    x * y + 2 * y * z + 4 * z * x = 2 * (t : ℤ) ^ 3) ∨
  (Odd m ∧ ∃ w x y z : ℤ, P (4 * m) w x y z ∧ Odd w ∧ Odd x ∧ Odd y ∧ Odd z)

/-- The factor-four representation for the primitive part. -/
def H3 : Prop := ∀ m : ℕ, 0 < m → ¬ 4 ∣ m →
  ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = (m : ℤ) ∧
    x * y + 2 * y * z + 4 * z * x = 4 * (t : ℤ) ^ 3

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273875_R1.H2 := by
  intro h1 h2 h3 n hn
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 4 (by decide)
  have hmpos : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hn
    omega
  have hk : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hk with hk | hk | hk
  · obtain ⟨w, x, y, z, hw, hx, ⟨t, hc⟩, hs⟩ := h1 m hmpos hm
    exact lift_count (k := k) hw hx hs (by simpa [hk] using hc)
  · rcases h2 m hmpos hm with hyes | ho
    · obtain ⟨w, x, y, z, t, hw, hx, hs, hc⟩ := hyes
      exact lift_count (k := k) hw hx hs (by simpa [hk] using hc)
    · obtain ⟨_, w, x, y, z, hp, _, _, _, _⟩ := ho
      obtain ⟨hw, hx, ⟨t, hc⟩, hs⟩ := hp
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hj : j % 3 = 0 := by omega
      have h := lift_count (m := 4 * m) (k := j) hw hx hs (by simpa [hj] using hc)
      simpa [pow_succ, Nat.mul_assoc] using h
  · obtain ⟨w, x, y, z, t, hw, hx, hs, hc⟩ := h3 m hmpos hm
    exact lift_count (k := k) hw hx hs (by simpa [hk] using hc)

end OMA.R_oeis_a273875_R1_H2_R1

