import OMAStatements.S_oeis_a087597

/-!
# An interpolation criterion for OEIS A087597

A digit word has two distinguished places where equal-width blocks may be inserted.
The three sample inputs use zero, one, and two copies at each place. Their
triangular indices, and those of their digit-difference outputs, must have first
differences in ratio ten to the power of the common block width.
-/

namespace OMA.R_oeis_a087597_R1

open OMA.S_oeis_a087597

private theorem three_roots (A B C z : ℤ) (hz : 1 < z)
    (h0 : C = 0) (h1 : A + B + C = 0) (hz' : A * z ^ 2 + B * z + C = 0) :
    ∀ t : ℤ, A * t ^ 2 + B * t + C = 0 := by
  have hp : A * (z * (z - 1)) = 0 := by
    linear_combination hz' - z * h1 + (z - 1) * h0
  have hA : A = 0 := (mul_eq_zero.mp hp).resolve_right (by positivity)
  have hB : B = 0 := by omega
  simp [hA, hB, h0]

private theorem extend_samples (s F : ℕ → ℕ) (i d : ℕ)
    (h0 : s 0 = 0) (h1 : s 1 = 1) (h2 : 1 < s 2)
    (hquad : ∃ A B C : ℕ, ∀ k, F k = A * s k ^ 2 + B * s k + C)
    (hs : ∀ k : Fin 3, 2 * F k = (i + d * s k) * (i + d * s k + 1)) :
    ∀ k, 2 * F k = (i + d * s k) * (i + d * s k + 1) := by
  obtain ⟨A, B, C, hF⟩ := hquad
  let P : ℤ := 2 * (A : ℤ) - (d : ℤ) ^ 2
  let R : ℤ := 2 * (B : ℤ) - (d : ℤ) * (2 * (i : ℤ) + 1)
  let U : ℤ := 2 * (C : ℤ) - (i : ℤ) * ((i : ℤ) + 1)
  have sample (k : Fin 3) : P * (s k : ℤ) ^ 2 + R * (s k : ℤ) + U = 0 := by
    have h := hs k
    rw [hF] at h
    have eqZ : 2 * ((A : ℤ) * (s k : ℤ)^2 + (B : ℤ) * (s k : ℤ) + (C : ℤ)) =
        ((i : ℤ) + (d : ℤ) * (s k : ℤ)) * ((i : ℤ) + (d : ℤ) * (s k : ℤ) + 1) := by
      exact_mod_cast h
    dsimp [P, R, U]
    linear_combination eqZ
  have r0 := sample 0
  have r1 := sample 1
  have r2 := sample 2
  change P * (s 0 : ℤ)^2 + R * (s 0 : ℤ) + U = 0 at r0
  change P * (s 1 : ℤ)^2 + R * (s 1 : ℤ) + U = 0 at r1
  change P * (s 2 : ℤ)^2 + R * (s 2 : ℤ) + U = 0 at r2
  simp [h0] at r0
  simp only [h1, Nat.cast_one, one_pow, mul_one] at r1
  have roots := three_roots P R U (s 2) (by exact_mod_cast h2) r0 r1 r2
  intro k
  rw [hF]
  have eqZ : 2 * ((A : ℤ) * (s k : ℤ)^2 + (B : ℤ) * (s k : ℤ) + (C : ℤ)) =
      ((i : ℤ) + (d : ℤ) * (s k : ℤ)) * ((i : ℤ) + (d : ℤ) * (s k : ℤ) + 1) := by
    have r := roots (s k)
    dsimp [P, R, U] at r
    linear_combination r
  exact_mod_cast eqZ

/-- Two equal-width repeated blocks give quadratic functions of the geometric sum,
both for the input and for its adjacent-digit differences. Digits are least significant first.
Each block begins with the digit immediately following its last copy. -/
def H1 : Prop :=
  ∀ (lo u mid v hi : List (Fin 10)) (a b : Fin 10),
    0 < ((b :: hi).getLast (by simp)).val → u.length = v.length →
    let m := fun k : ℕ => Nat.ofDigits 10
      ((lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
          (List.replicate k (b :: v)).flatten ++ (b :: hi)).map Fin.val)
    let q : ℕ := 10 ^ (u.length + 1)
    let s := fun k : ℕ => ∑ r ∈ Finset.range k, q ^ r
    ∀ f : ℕ → ℕ, f = id ∨ f = a040115 →
      ∃ A B C : ℕ, ∀ k : ℕ, f (m k) = A * s k ^ 2 + B * s k + C

/-- A finite certificate. The input and output indices have prescribed first
differences at the three sample points. All checks on proposed data are finite.
For instance, adding one digit to each run of 21 gives 2211 and then 222111. Their
images are 1, 10, and 100. The first two give output indices 1 and 4, but the
third sample would require the number at index 34, which is 595. -/
def H2 : Prop :=
  ∃ (lo u mid v hi : List (Fin 10)) (a b : Fin 10),
    0 < ((b :: hi).getLast (by simp)).val ∧ u.length = v.length ∧
    ∃ i di j dj : ℕ, 0 < di ∧ 0 < dj ∧
    let m := fun k : ℕ => Nat.ofDigits 10
      ((lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
          (List.replicate k (b :: v)).flatten ++ (b :: hi)).map Fin.val)
    let q : ℕ := 10 ^ (u.length + 1)
    let s := fun k : ℕ => ∑ r ∈ Finset.range k, q ^ r
    ∀ k : Fin 3,
      2 * m k = (i + di * s k) * (i + di * s k + 1) ∧
      2 * a040115 (m k) = (j + dj * s k) * (j + dj * s k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087597.main := by
  intro law seed
  obtain ⟨lo, u, mid, v, hi, a, b, htop, hw, i, di, j, dj, hdi, _, samples⟩ := seed
  let m := fun k : ℕ => Nat.ofDigits 10
      ((lo ++ (List.replicate k (a :: u)).flatten ++ (a :: mid) ++
          (List.replicate k (b :: v)).flatten ++ (b :: hi)).map Fin.val)
  let q : ℕ := 10 ^ (u.length + 1)
  let s := fun k : ℕ => ∑ r ∈ Finset.range k, q ^ r
  have hq : 0 < q := by dsimp [q]; positivity
  have hs0 : s 0 = 0 := by simp [s]
  have hs1 : s 1 = 1 := by simp [s]
  have hs2 : 1 < s 2 := by
    simp only [s, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    omega
  have quad := law lo u mid v hi a b htop hw
  have sqIn := extend_samples s m i di hs0 hs1 hs2 (quad id (Or.inl rfl))
    (fun k => (samples k).1)
  have sqOut := extend_samples s (fun k => a040115 (m k)) j dj hs0 hs1 hs2
    (quad a040115 (Or.inr rfl)) (fun k => (samples k).2)
  have member (k : ℕ) : m k ∈ a087597Set := by
    constructor
    · exact ⟨i + di * s k, by have h := sqIn k; omega⟩
    · exact ⟨j + dj * s k, by have h := sqOut k; omega⟩
  have grows (k : ℕ) : k ≤ s k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hp : 0 < q ^ k := by positivity
      change k + 1 ≤ ∑ r ∈ Finset.range (k + 1), q ^ r
      rw [Finset.sum_range_succ]
      change k + 1 ≤ s k + q ^ k
      omega
  intro finite
  obtain ⟨B, hB⟩ := finite.bddAbove
  let k := B + 1
  let t := i + di * s k
  have ht : k ≤ t := by
    have hmul := Nat.mul_le_mul_right (s k) hdi
    simp only [Nat.one_mul] at hmul
    dsimp [t]
    have := grows k
    omega
  have hgt : 1 ≤ t := by dsimp [k] at ht; omega
  have hmul := Nat.mul_le_mul_left t (show 2 ≤ t + 1 by omega)
  have heq : 2 * m k = t * (t + 1) := sqIn k
  have hle := hB (member k)
  dsimp [k] at ht
  omega

end OMA.R_oeis_a087597_R1
