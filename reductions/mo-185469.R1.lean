import OMAStatements.S_mo_185469

/-!
# A fixed cubic obstruction for Jagy's Lucas exceptions

Will Jagy identified the discriminant and the exceptional indices in the
[original question](https://mathoverflow.net/questions/185469). Kevin Buzzard
and Hendrik Lenstra used inert primes for a related form of discriminant −23
in their [MathOverflow argument](https://mathoverflow.net/questions/12486).
Here an explicit change of generator transfers roots even at primes dividing
its index. A Pell descent handles the representation side on the same
discriminant square class. Formalization by @UlteriorAI.
-/

namespace OMA.R_mo_185469_R1

open OMA.S_mo_185469

/-- For a generator `t` satisfying `t^3+3*t=1`, the element
`a*t+b*(t^2+2)` has the indicated cubic norm. The determinant `d` of this
change of basis either vanishes, giving the root `a/b`, or can be inverted. -/
private theorem base_root {K : Type*} [Field K] {a b z : K}
    (hN : a ^ 2 - a * b - b ^ 2 = 1)
    (hz : z ^ 3 + 3 * z = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3) :
    ∃ t : K, t ^ 3 + 3 * t = 1 := by
  let d := a ^ 3 + 3 * a * b ^ 2 - b ^ 3
  by_cases hd : d = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      have ha : a = 0 := by simpa [d] using hd
      simp [ha] at hN
    refine ⟨a / b, ?_⟩
    field_simp [hb]
    dsimp [d] at hd
    linear_combination hd
  · let u := -b
    let v := a ^ 2 + b ^ 2
    let c := -2 * b * (a ^ 2 - a * b - b ^ 2)
    let w := u * z ^ 2 + v * z + c
    let N := a ^ 2 - a * b - b ^ 2
    let M := a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3
    have hz' : z ^ 3 + 3 * N * z - M = 0 := by
      dsimp [N, M]
      rw [hN]
      linear_combination hz
    have identity : w ^ 3 + 3 * w * d ^ 2 - d ^ 3 = 0 := by
      let q := u ^ 3 * z ^ 3 + 3 * u ^ 2 * v * z ^ 2 +
        (3 * u ^ 2 * c + 3 * u * v ^ 2 - 3 * N * u ^ 3) * z +
        v ^ 3 + 6 * u * v * c - 9 * N * u ^ 2 * v + M * u ^ 3
      linear_combination (norm := (dsimp [q, w, d, u, v, c, N, M]; ring)) q * hz'
    refine ⟨w / d, ?_⟩
    field_simp [hd]
    linear_combination identity

/-- Simultaneous coordinates for the odd Lucas sequence and its third powers. -/
private theorem lucas_coordinates (n : ℕ) : ∃ a b : ℤ,
    a ^ 2 - a * b - b ^ 2 = 1 ∧ lucas (2 * n) = 2 * a - b ∧ lucas (2 * n + 1) = a + 2 * b ∧
    lucas (6 * n) = 2 * a ^ 3 - 3 * a ^ 2 * b + 9 * a * b ^ 2 - 4 * b ^ 3 ∧
    lucas (6 * n + 1) = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3 := by
  induction n with
  | zero => exact ⟨1, 0, by decide, by decide, by decide, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨a, b, hn, h₂, h₃, h₆, h₇⟩ := ih
    refine ⟨2 * a + b, a + b, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination hn
    all_goals
      simp only [Nat.mul_succ, lucas, h₂, h₃, h₆, h₇]
      ring

private theorem lucas_data (n : ℕ) :
    (∃ a b : ℤ, a ^ 2 - a * b - b ^ 2 = 1 ∧
      lucas (6 * n + 1) = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3) ∧
    (∃ a b : ℤ, a ^ 2 - a * b - b ^ 2 = 1 ∧
      lucas (6 * n + 5) = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3) ∧
    lucas (6 * n + 3) = lucas (2 * n + 1) ^ 3 + 3 * lucas (2 * n + 1) := by
  obtain ⟨a, b, hn, _, ht, h₆, h₇⟩ := lucas_coordinates n
  refine ⟨⟨a, b, hn, h₇⟩, ⟨-a, a + b, ?_, ?_⟩, ?_⟩
  · linear_combination hn
  · simp only [lucas, h₆, h₇]
    ring
  · simp only [lucas, h₆, h₇, ht]
    linear_combination 3 * (a + 2 * b) * hn

private theorem lucas_norm (n : ℕ) (m : ℤ)
    (hm : m = lucas (6 * n + 1) ∨ m = lucas (6 * n + 5)) :
    ∃ a b : ℤ, a ^ 2 - a * b - b ^ 2 = 1 ∧
      m = a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3 := by
  rcases hm with rfl | rfl
  · exact (lucas_data n).1
  · exact (lucas_data n).2.1

/-- Over any field the two Lucas families have exactly the same root-existence
criterion as `T^3+3*T-1`. This includes the primes dividing the discriminant. -/
theorem lucas_cubic_root_iff (K : Type*) [Field K] (n : ℕ) (m : ℤ)
    (hm : m = lucas (6 * n + 1) ∨ m = lucas (6 * n + 5)) :
    (∃ z : K, z ^ 3 + 3 * z = (m : K)) ↔ ∃ t : K, t ^ 3 + 3 * t = 1 := by
  obtain ⟨a, b, hN, hM⟩ := lucas_norm n m hm
  have h : (a : K) ^ 2 - a * b - b ^ 2 = 1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → K) hN
  rw [hM]
  push_cast
  constructor
  · rintro ⟨z, hz⟩
    exact base_root h hz
  · rintro ⟨t, ht⟩
    let A : K := a
    let B : K := b
    let w := A * t + B * (t ^ 2 + 2)
    refine ⟨w, ?_⟩
    let q := B ^ 3 * t ^ 3 + 3 * A * B ^ 2 * t ^ 2 + 3 * B * (A ^ 2 + B ^ 2) * t +
      A ^ 3 + 3 * A * B ^ 2 + B ^ 3
    linear_combination (norm := (dsimp [q, w, A, B]; ring)) q * ht - 3 * w * h

/-- Every positive solution of the negative Pell equation has an odd Lucas
coordinate. The neighboring Lucas value records the inverse descent step. -/
private theorem pell_descent (m y : ℤ) (hm : 0 ≤ m) (hy : 0 ≤ y)
    (eqn : m ^ 2 + 4 = 5 * y ^ 2) :
    ∃ j : ℕ, m = lucas (2 * j + 1) ∧ 2 * lucas (2 * j + 3) = 3 * m + 5 * y := by
  by_cases small : y ≤ 1
  · interval_cases y <;> norm_num at eqn
    · nlinarith [sq_nonneg m]
    · have h : m = 1 := by nlinarith [sq_nonneg (m - 1)]
      subst m
      exact ⟨0, by decide, by decide⟩
  have ysq : 4 ≤ y ^ 2 := by
    nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 2) (by omega : 2 ≤ y)]
  have lower : 5 * y ≤ 3 * m := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 3 * m) h]
  have upper : m ≤ 3 * y := by
    by_contra! h
    nlinarith [mul_self_lt_mul_self (by positivity : 0 ≤ 3 * y) h]
  have strict : y < m := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hm h]
  have parity : m % 2 = y % 2 := by
    have h : m ^ 2 % 2 = y ^ 2 % 2 := by omega
    have square (k : ℤ) : k ^ 2 % 2 = k % 2 := by
      rw [sq, Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one k with e | e <;> simp [e]
    simpa only [square] using h
  let v := (3 * m - 5 * y) / 2
  let u := (3 * y - m) / 2
  have hv : 2 * v = 3 * m - 5 * y := by dsimp [v]; omega
  have hu : 2 * u = 3 * y - m := by dsimp [u]; omega
  have reduced : v ^ 2 + 4 = 5 * u ^ 2 := by
    nlinarith [congrArg (fun z : ℤ => z ^ 2) hv, congrArg (fun z : ℤ => z ^ 2) hu]
  obtain ⟨j, hj, hj'⟩ := pell_descent v u (by omega) (by omega) reduced
  have step : lucas (2 * j + 5) = 3 * lucas (2 * j + 3) - lucas (2 * j + 1) := by
    simp only [lucas]
    ring
  refine ⟨j + 1, ?_, ?_⟩
  · rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega]
    omega
  · rw [show 2 * (j + 1) + 3 = 2 * j + 5 by omega]
    omega
termination_by y.toNat
decreasing_by omega

/-- Every Pell target is either represented by the cubic alone or belongs to
one of the four signed exceptional families. -/
theorem pell_cubic_or_exception {m y : ℤ} (hy : m ^ 2 + 4 = 5 * y ^ 2) :
    (∃ z : ℤ, z ^ 3 + 3 * z = m) ∨ ∃ n : ℕ,
      m = lucas (6 * n + 1) ∨ m = -lucas (6 * n + 1) ∨
      m = lucas (6 * n + 5) ∨ m = -lucas (6 * n + 5) := by
  obtain ⟨j, hj, _⟩ := pell_descent |m| |y| (abs_nonneg _) (abs_nonneg _) (by simpa using hy)
  have sign : m = lucas (2 * j + 1) ∨ m = -lucas (2 * j + 1) := by
    rcases abs_choice m with h | h <;> omega
  let n := j / 3
  have cases : 2 * j + 1 = 6 * n + 1 ∨ 2 * j + 1 = 6 * n + 3 ∨
      2 * j + 1 = 6 * n + 5 := by dsimp [n]; omega
  rcases cases with h | h | h <;> rw [h] at sign
  · exact Or.inr ⟨n, sign.imp_right Or.inl⟩
  · left
    rw [(lucas_data n).2.2] at sign
    rcases sign with pos | neg
    · exact ⟨lucas (2 * n + 1), pos.symm⟩
    · exact ⟨-lucas (2 * n + 1), by rw [neg]; ring⟩
  · exact Or.inr ⟨n, Or.inr (Or.inr sign)⟩

/-- A primitively represented value coprime to 6 has a prime divisor at
which the single cubic `T^3+3*T-1` has no root. The index-three splitting
criterion of [Spearman and Williams](https://people.math.carleton.ca/~williams/papers/pdf/233.pdf)
applies to primes greater than 3 with `(-135/p)=1`. -/
def H1 : Prop :=
  ∀ x y : ℤ, x.gcd y = 1 → ¬ (3 : ℤ) ∣ x →
    ¬ (2 : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 → ∃ p : ℕ, p.Prime ∧
    (p : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 ∧ ∀ t : ZMod p, t ^ 3 + 3 * t ≠ 1

/-- Representation for irreducible cubics outside the discriminant square class. -/
def H2 : Prop :=
  ∀ m : ℤ, (¬ ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2) →
    (∀ t : ℤ, t ^ 3 + 3 * t ≠ m) → ∃ x y z : ℤ, f x y z = m

/-- Removing the common coordinate factor and using the root obstruction at 2
extends the primitive odd case to all quadratic values coprime to 3. -/
theorem prime_obstruction (h : H1) (x y : ℤ) (hx : ¬ (3 : ℤ) ∣ x) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 ∧
      ∀ t : ZMod p, t ^ 3 + 3 * t ≠ 1 := by
  by_cases even : (2 : ℤ) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2
  · exact ⟨2, by decide, even, by decide⟩
  have hx₀ : x ≠ 0 := by rintro rfl; exact hx (dvd_zero _)
  obtain ⟨u, v, primitive, hu, hv⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left y hx₀)
  have divides : (4 * u ^ 2 + 3 * u * v + 9 * v ^ 2) ∣ 4 * x ^ 2 + 3 * x * y + 9 * y ^ 2 := by
    refine ⟨(x.gcd y : ℤ) ^ 2, ?_⟩
    calc
      _ = 4 * (u * x.gcd y) ^ 2 + 3 * (u * x.gcd y) * (v * x.gcd y) + 9 * (v * x.gcd y) ^ 2 :=
        congrArg₂ (fun i j : ℤ => 4 * i ^ 2 + 3 * i * j + 9 * j ^ 2) hu hv
      _ = _ := by ring
  have hu₃ : ¬ (3 : ℤ) ∣ u := fun h₃ => hx (h₃.trans ⟨_, hu⟩)
  obtain ⟨p, hp, hd, ht⟩ := h u v primitive hu₃ (fun h₂ => even (h₂.trans divides))
  exact ⟨p, hp, hd.trans divides, ht⟩

private theorem cubic_congruence {d : ℕ} {m z : ℤ} (h : (d : ℤ) ∣ z ^ 3 + 3 * z - m) :
    (z : ZMod d) ^ 3 + 3 * (z : ZMod d) = (m : ZMod d) := by
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hz
  exact sub_eq_zero.mp hz

/-- When 3 divides the first quadratic coordinate, 9 divides the quadratic
value. The following implication covers all 729 triples of residues modulo 9. -/
private theorem obstruction_mod_nine : ∀ a b z : ZMod 9, a ^ 2 - a * b - b ^ 2 = 1 →
    z ^ 3 + 3 * z ≠ a ^ 3 + 6 * a ^ 2 * b - 3 * a * b ^ 2 + 3 * b ^ 3 := by decide

private theorem exclude_lucas (obstruction : H1) (x y z : ℤ) (n : ℕ) (m : ℤ)
    (hm : m = lucas (6 * n + 1) ∨ m = lucas (6 * n + 5)) :
    f x y z ≠ m ∧ f x y z ≠ -m := by
  have exclude (s : ℤ)
      (div : (4 * x ^ 2 + 3 * x * y + 9 * y ^ 2) ∣ s ^ 3 + 3 * s - m) : False := by
    by_cases hx : (3 : ℤ) ∣ x
    · obtain ⟨a, b, hab, hM⟩ := lucas_norm n m hm
      obtain ⟨k, rfl⟩ := hx
      have hq : (9 : ℤ) ∣ 4 * (3 * k) ^ 2 + 3 * (3 * k) * y + 9 * y ^ 2 := by
        exact ⟨4 * k ^ 2 + k * y + y ^ 2, by ring⟩
      have hz := cubic_congruence (d := 9) (hq.trans div)
      rw [hM] at hz
      push_cast at hz
      exact obstruction_mod_nine a b s (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 9) hab) hz
    · obtain ⟨p, hp, hd, hroot⟩ := prime_obstruction obstruction x y hx
      let : Fact p.Prime := ⟨hp⟩
      obtain ⟨t, ht⟩ := (lucas_cubic_root_iff (ZMod p) n m hm).1
        ⟨s, cubic_congruence (hd.trans div)⟩
      exact hroot t ht
  constructor
  · intro h
    apply exclude z
    exact ⟨-1, by unfold f at h; linarith⟩
  · intro h
    apply exclude (-z)
    exact ⟨1, by unfold f at h; linear_combination -h⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_185469.main := by
  intro obstruction represent m
  constructor
  · rintro ⟨x, y, z, rfl⟩ ⟨n, hm⟩
    obtain ⟨e₁, ne₁⟩ := exclude_lucas obstruction x y z n _ (Or.inl rfl)
    obtain ⟨e₅, ne₅⟩ := exclude_lucas obstruction x y z n _ (Or.inr rfl)
    rcases hm with h | h | h | h
    · exact e₁ h
    · exact ne₁ h
    · exact e₅ h
    · exact ne₅ h
  · intro nonexceptional
    by_cases hcubic : ∃ z : ℤ, z ^ 3 + 3 * z = m
    · obtain ⟨z, hz⟩ := hcubic
      exact ⟨0, 0, z, by simpa [f] using hz⟩
    by_cases hpell : ∃ y : ℤ, m ^ 2 + 4 = 5 * y ^ 2
    · obtain ⟨y, hy⟩ := hpell
      rcases pell_cubic_or_exception hy with h | h
      · exact (hcubic h).elim
      · exact (nonexceptional h).elim
    · exact represent m hpell (fun t ht => hcubic ⟨t, ht⟩)

end OMA.R_mo_185469_R1
