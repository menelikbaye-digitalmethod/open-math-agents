import OMAStatements.S_oeis_a273432
import Mathlib

-- Reduction oeis-a273432.R1 of A273432: Number of ordered ways to write n as x^2 + y^2 + z^2 + w^2 with 2*x + y - z a nonnegative cube, where x,y,z,w are nonnegative inte
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.


namespace OMA.R_oeis_a273432_R1

private theorem scale_by_two {n : ℕ} {c d : ℤ} {r : ℕ}
    (hcd : 2 * c = (r : ℤ) ^ 3 * d)
    (h : ∃ x y z w : ℕ, y ≤ z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, d * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3) :
    ∃ x y z w : ℕ, y ≤ z ∧ 4 * n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
  obtain ⟨x, y, z, w, hyz, hn, m, hm⟩ := h
  refine ⟨2 * x, 2 * y, 2 * z, 2 * w, by omega, ?_, r * m, ?_⟩
  · rw [hn]
    ring
  · push_cast
    calc
      c * (2 * (2 * (x : ℤ)) + 2 * y - 2 * z) =
          (2 * c) * (2 * (x : ℤ) + y - z) := by ring
      _ = (r : ℤ) ^ 3 * (d * (2 * (x : ℤ) + y - z)) := by rw [hcd]; ring
      _ = _ := by rw [hm]; ring

private theorem zero_cube {n u v w : ℕ} {c : ℤ} (huv : u ≤ v)
    (hn : n = w ^ 2 + 2 * v ^ 2 + 3 * u ^ 2) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le huv
  refine ⟨u, t, t + 2 * u, w, by omega, ?_, 0, ?_⟩
  · rw [hn, ht]
    ring
  · push_cast
    ring

private theorem from_ternary_cone {n : ℕ} {c s A B W : ℤ} {m : ℕ}
    (hs : 0 ≤ s) (hm : c * s = (m : ℤ) ^ 3)
    (hn : 6 * (n : ℤ) - s ^ 2 = 2 * A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2)
    (hx : 3 ∣ A + s) (hb : B % 2 = s % 2)
    (hlo : 0 ≤ 2 * A - s) (hhi : 2 * A - s ≤ 3 * B) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
  obtain ⟨x, hA⟩ := hx
  let d : ℤ := 2 * x - s
  let y : ℤ := (B - d) / 2
  let z : ℤ := y + d
  have hd : 0 ≤ d := by dsimp [d]; omega
  have hy2 : 2 * y = B - d := by dsimp [y, d]; omega
  have hx0 : 0 ≤ x := by omega
  have hy0 : 0 ≤ y := by dsimp [d] at hy2; omega
  have hz0 : 0 ≤ z := by dsimp [z]; omega
  have hxy : y ≤ z := by dsimp [z]; omega
  have hlinear : 2 * x + y - z = s := by dsimp [z, d]; ring
  have hsum : (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + W ^ 2 := by
    have hB : B = y + z := by dsimp [z]; omega
    have hA' : A = 3 * x - s := by omega
    rw [hA', hB, ← hlinear] at hn
    have hzdiv : 6 * ((n : ℤ) - (x ^ 2 + y ^ 2 + z ^ 2 + W ^ 2)) = 0 := by
      linear_combination hn
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzdiv).resolve_left (by decide))
  have hxabs : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  have hyabs : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy0
  have hzabs : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  refine ⟨x.toNat, y.toNat, z.toNat, W.natAbs, Int.toNat_le_toNat hxy, ?_, m, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast
    rw [hxabs, hyabs, hzabs, sq_abs]
    exact hsum
  · rw [hxabs, hyabs, hzabs, hlinear, hm]

private theorem sporadic {n : ℕ} {c : ℤ} (hn : n ∈ ({7, 13, 23, 65, 127, 157, 322, 407} : Finset ℕ))
    (hc : c ∈ ({1, 2, 4} : Finset ℤ)) :
    ∃ x y z w : ℕ, y ≤ z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn hc
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl
  · exact ⟨1, 1, 2, 1, by decide, by decide, 1, by decide⟩
  · exact ⟨2, 1, 1, 1, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 1, 1, 2, by decide, by decide, 2, by decide⟩
  · exact ⟨2, 0, 3, 0, by decide, by decide, 1, by decide⟩
  · exact ⟨2, 0, 0, 3, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 2, 2, 2, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 2, 3, 3, by decide, by decide, 1, by decide⟩
  · exact ⟨2, 3, 3, 1, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 3, 3, 2, by decide, by decide, 2, by decide⟩
  · exact ⟨2, 3, 6, 4, by decide, by decide, 1, by decide⟩
  · exact ⟨3, 2, 4, 6, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 0, 0, 8, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 1, 2, 11, by decide, by decide, 1, by decide⟩
  · exact ⟨2, 1, 1, 11, by decide, by decide, 2, by decide⟩
  · exact ⟨2, 5, 7, 7, by decide, by decide, 2, by decide⟩
  · exact ⟨2, 0, 3, 12, by decide, by decide, 1, by decide⟩
  · exact ⟨2, 4, 4, 11, by decide, by decide, 2, by decide⟩
  · exact ⟨4, 4, 10, 5, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 10, 11, 10, by decide, by decide, 1, by decide⟩
  · exact ⟨16, 1, 1, 8, by decide, by decide, 4, by decide⟩
  · exact ⟨1, 4, 4, 17, by decide, by decide, 2, by decide⟩
  · exact ⟨1, 9, 10, 15, by decide, by decide, 1, by decide⟩
  · exact ⟨3, 5, 7, 18, by decide, by decide, 2, by decide⟩
  · exact ⟨2, 13, 15, 3, by decide, by decide, 2, by decide⟩

private theorem part_i_of_arithmetic
    (hzero : ∀ n : ℕ, n % 4 ≠ 0 → n % 16 ≠ 10 →
      n ∉ ({7, 13, 23, 65, 127, 157, 322, 407} : Finset ℕ) →
      ∃ u v w : ℕ, u ≤ v ∧ n = w ^ 2 + 2 * v ^ 2 + 3 * u ^ 2)
    (hcone : ∀ n : ℕ, n % 16 = 10 → ∀ s ∈ ({1, 2, 4} : Finset ℤ),
      ∃ A B W : ℤ, 6 * (n : ℤ) - s ^ 2 = 2 * A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 ∧
        3 ∣ A + s ∧ B % 2 = s % 2 ∧ 0 ≤ 2 * A - s ∧ 2 * A - s ≤ 3 * B) :
    ∀ n : ℕ, ∀ c ∈ ({1, 2, 4} : Finset ℤ),
      ∃ x y z w : ℕ, y ≤ z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hc
    by_cases hz : n = 0
    · subst n
      exact ⟨0, 0, 0, 0, by decide, by decide, 0, by simp⟩
    by_cases h4 : n % 4 = 0
    · have he : n = 4 * (n / 4) := by omega
      have hn : n / 4 < n := by omega
      rw [he]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact scale_by_two (r := 1) (by decide) (ih _ hn 2 (by decide))
      · exact scale_by_two (r := 1) (by decide) (ih _ hn 4 (by decide))
      · exact scale_by_two (r := 2) (by decide) (ih _ hn 1 (by decide))
    by_cases hs : n ∈ ({7, 13, 23, 65, 127, 157, 322, 407} : Finset ℕ)
    · exact sporadic hs hc
    by_cases hm : n % 16 = 10
    · have transfer (s : ℤ) (m : ℕ) (hsset : s ∈ ({1, 2, 4} : Finset ℤ))
          (hs0 : 0 ≤ s) (hcm : c * s = (m : ℤ) ^ 3) :
          ∃ x y z w : ℕ, y ≤ z ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
            ∃ m : ℕ, c * (2 * (x : ℤ) + y - z) = (m : ℤ) ^ 3 := by
        obtain ⟨A, B, W, hnorm, hA, hB, hlo, hhi⟩ := hcone n hm s hsset
        exact from_ternary_cone hs0 hcm hnorm hA hB hlo hhi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact transfer 1 1 (by decide) (by decide) (by decide)
      · exact transfer 4 2 (by decide) (by decide) (by decide)
      · exact transfer 2 2 (by decide) (by decide) (by decide)
    · obtain ⟨u, v, w, huv, hn⟩ := hzero n h4 hm hs
      exact zero_cube huv hn


private theorem exceptional_of_three_mul {n a b : ℕ}
    (h : 3 * n = 4 ^ a * (8 * b + 7)) :
    ∃ d : ℕ, n = 4 ^ a * (8 * d + 5) := by
  have hc : (4 ^ a : ℕ).Coprime 3 := (show Nat.Coprime 4 3 by decide).pow_left a
  obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_left (show 4 ^ a ∣ 3 * n from ⟨_, h⟩)
  have he : 3 * u = 8 * b + 7 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4 ^ a by positivity)
    simpa only [hu, mul_left_comm] using h
  exact ⟨u / 8, hu.trans (congrArg (fun v : ℕ ↦ 4 ^ a * v) (by omega))⟩

private theorem zero_cube_of_ternary {n : ℕ} {a b c : ℤ}
    (h : (3 : ℤ) * n = 2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2) :
    ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x - y + z = 0 := by
  have ha : (3 : ℤ) ∣ a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp
    have he := congrArg (fun z : ℤ ↦ (z : ZMod 3)) h
    push_cast at he
    have hzero : (0 : ZMod 3) = 2 * (a : ZMod 3) ^ 2 := by
      simpa only [show (3 : ZMod 3) = 0 by decide, show (6 : ZMod 3) = 0 by decide,
        zero_mul, add_zero] using he
    have hm := (mul_eq_zero.mp hzero.symm).resolve_left (by decide : (2 : ZMod 3) ≠ 0)
    rw [pow_two] at hm
    exact (mul_eq_zero.mp hm).elim id id
  obtain ⟨u, hu⟩ := ha
  let U : ℤ := |u|
  let C : ℤ := |c|
  have hU : 0 ≤ U := abs_nonneg _
  have hC : 0 ≤ C := abs_nonneg _
  have hn : (n : ℤ) = b ^ 2 + 2 * C ^ 2 + 6 * U ^ 2 := by
    dsimp [U, C]
    rw [sq_abs, sq_abs]
    rw [hu] at h
    nlinarith only [h]
  by_cases hle : U ≤ C
  · refine ⟨C + U, C - U, -2 * U, b, by omega, by omega, ?_, ?_, by ring⟩
    · rw [abs_of_nonpos (by omega)]
      omega
    · calc (n : ℤ) = b ^ 2 + 2 * C ^ 2 + 6 * U ^ 2 := hn
           _ = _ := by ring
  · refine ⟨2 * U, C + U, C - U, b, by omega, by omega, ?_, ?_, by ring⟩
    · rw [abs_of_nonpos (by omega)]
      omega
    · calc (n : ℤ) = b ^ 2 + 2 * C ^ 2 + 6 * U ^ 2 := hn
           _ = _ := by ring

private theorem scale_cube_by_eight {n : ℕ}
    (h : ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, x - y + z = (m : ℤ) ^ 3) :
    ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      ((64 * n : ℕ) : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, x - y + z = (m : ℤ) ^ 3 := by
  obtain ⟨x, y, z, w, hy, hyx, hzx, hn, m, hm⟩ := h
  refine ⟨8 * x, 8 * y, 8 * z, 8 * w, by omega, by omega, ?_, ?_, 2 * m, ?_⟩
  · rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 8)]
    omega
  · push_cast
    rw [hn]
    ring
  · push_cast
    linear_combination 8 * hm

private theorem part_ii_of_arithmetic
    (hregular : ∀ n : ℕ, n % 3 ≠ 1 → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
      ∃ a b c : ℤ, (n : ℤ) = 2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2)
    (hescape : ∀ a b : ℕ, a < 3 →
      ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
        ((4 ^ a * (8 * b + 5) : ℕ) : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
        x - y + z = (if a = 2 then 8 else 1)) :
    ∀ n : ℕ, ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
      (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      ∃ m : ℕ, x - y + z = (m : ℤ) ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hex : ∃ a b : ℕ, n = 4 ^ a * (8 * b + 5)
    · obtain ⟨a, b, he⟩ := hex
      by_cases ha : a < 3
      · rw [he]
        obtain ⟨x, y, z, w, hy, hyx, hzx, hn, hcube⟩ := hescape a b ha
        refine ⟨x, y, z, w, hy, hyx, hzx, hn, if a = 2 then 2 else 1, ?_⟩
        rw [hcube]
        split <;> decide
      · let n₀ := 4 ^ (a - 3) * (8 * b + 5)
        have hp : 0 < n₀ := by dsimp [n₀]; positivity
        have hs : n = 64 * n₀ := by
          dsimp [n₀]
          calc
            n = 4 ^ a * (8 * b + 5) := he
            _ = 4 ^ ((a - 3) + 3) * (8 * b + 5) := by rw [show a - 3 + 3 = a by omega]
            _ = _ := by rw [pow_add]; ring
        have hlt : n₀ < n := by omega
        rw [hs]
        exact scale_cube_by_eight (ih n₀ hlt)
    · obtain ⟨a, b, c, ht⟩ := hregular (3 * n) (by omega) (fun i j hij ↦ by
        obtain ⟨d, hd⟩ := exceptional_of_three_mul hij
        exact hex ⟨i, d, hd⟩)
      push_cast at ht
      obtain ⟨x, y, z, w, hy, hyx, hzx, hn, hz⟩ := zero_cube_of_ternary ht
      exact ⟨x, y, z, w, hy, hyx, hzx, hn, 0, by simpa using hz⟩


/-- The representability direction of Dickson's exception list, as stated in
Sun, Restricted sums of four squares, Lemma 2.5 (https://arxiv.org/abs/1701.05868). -/
def H1 : Prop := ∀ n : ℕ, n % 3 ≠ 1 → (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) →
  ∃ a b c : ℤ, (n : ℤ) = 2 * a ^ 2 + 3 * b ^ 2 + 6 * c ^ 2

/-- A representation giving cube zero in (i), away from the dyadic obstruction
and the eight values supplied by explicit witnesses. -/
def H2 : Prop := ∀ n : ℕ, n % 4 ≠ 0 → n % 16 ≠ 10 →
  n ∉ ({7, 13, 23, 65, 127, 157, 322, 407} : Finset ℕ) →
  ∃ u v w : ℕ, u ≤ v ∧ n = w ^ 2 + 2 * v ^ 2 + 3 * u ^ 2

/-- The residue missing from the zero-cube form in (i). The two linear
inequalities ensure the original coordinates are nonnegative and ordered. -/
def H3 : Prop := ∀ n : ℕ, n % 16 = 10 → ∀ s ∈ ({1, 2, 4} : Finset ℤ),
  ∃ A B W : ℤ, 6 * (n : ℤ) - s ^ 2 = 2 * A ^ 2 + 3 * B ^ 2 + 6 * W ^ 2 ∧
    3 ∣ A + s ∧ B % 2 = s % 2 ∧ 0 ≤ 2 * A - s ∧ 2 * A - s ≤ 3 * B

/-- The three exceptional progressions in (ii) after removing powers of 64.
The requested cube can be fixed to 1 or 8 on each progression. -/
def H4 : Prop := ∀ a b : ℕ, a < 3 →
  ∃ x y z w : ℤ, 0 ≤ y ∧ y ≤ x ∧ |z| ≤ x ∧
    ((4 ^ a * (8 * b + 5) : ℕ) : ℤ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
    x - y + z = (if a = 2 then 8 else 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a273432.main := by
  intro h1 h2 h3 h4
  exact ⟨fun c hc n ↦ part_i_of_arithmetic h2 h3 n c hc, part_ii_of_arithmetic h1 h4⟩

end OMA.R_oeis_a273432_R1
