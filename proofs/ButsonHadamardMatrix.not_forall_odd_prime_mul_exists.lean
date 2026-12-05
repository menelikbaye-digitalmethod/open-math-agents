import FormalConjectures.Wikipedia.ButsonHadamardMatrix

/-!
There is no `H(3, 15)`.

Reused from the incumbent proof: the choice `p = 3`, `m = 5`; factoring `x ^ 3 - 1` to list the
three possible entries, the algebra being done by `linear_combination` from `√3 * √3 = 3`;
the observation that the determinant lies in a ring of Eisenstein type, so that its squared norm
is an integral binary form; taking determinants of `M * Mᴴ = 15 • 1` to get
`det M * star (det M) = 15 ^ 15`; and refuting the resulting integer equation by descent
(induction on the exponent of a prime).

Changed here: doubling the matrix puts its entries in the image of `ℤ√(-3)` under `Zsqrtd.lift`,
so `RingHom.map_det` replaces the subring closure, its normal form induction and the Leibniz
expansion. The norm equation becomes `a ^ 2 + 3 * b ^ 2 = 3 ^ 15 * 20 ^ 15`, and the descent runs at
the prime 3 instead of 5: `a = 3 c` sends `(a, b)` to `(b, c)` and lowers the exponent of 3 by one,
until the right side is `20 ^ 15`, which is `2` modulo `3` and so not a square modulo `3`.
-/
theorem OMA.solution : type_of% @ButsonHadamardMatrix.not_forall_odd_prime_mul_exists := by
  intro h
  have ⟨M, _, p, o⟩ := h 3 5 Nat.prime_three le_rfl (by simp)
  let s : ℂ := ⟨0, √3⟩
  have k : s * s = (-3 : ℤ) := by simp [s, Complex.ext_iff]
  let f := Zsqrtd.lift ⟨s, k⟩
  push_cast at k
  have g (x) (p : x ^ 3 = 1) : ∃ z, f z = 2 * x := by
    have q : (x - 1) * ((2 * x + 1 - s) * (2 * x + 1 + s)) = 0 := by
      linear_combination 4 * p - (x - 1) * k
    simp at q
    rcases q with q | q | q
    exacts [⟨⟨2, 0⟩, by simp [f]; grind⟩, ⟨⟨-1, 1⟩, by simp [f]; grind⟩, ⟨⟨-1, -1⟩, by simp [f]; grind⟩]
  choose N e using fun i j ↦ g _ (p i j)
  obtain ⟨⟨a, b⟩, q⟩ : ∃ d, f d = 2 ^ 15 * M.det := ⟨(Matrix.of N).det, by
    rw [f.map_det, show f.mapMatrix (.of N) = (2 : ℂ) • M by ext; simp [e]]
    simp⟩
  have o := congrArg Matrix.det o
  simp [f] at q o
  have r := congrArg star q
  simp [show star s = -s by simp [s, Complex.ext_iff]] at r
  have u n : ∀ a b : ℤ, a ^ 2 + 3 * b ^ 2 ≠ 3 ^ n * 20 ^ 15 := by
    induction n <;> intro a b h <;>
      obtain ⟨c, rfl | rfl | rfl⟩ : ∃ c, a = 3 * c ∨ a = 3 * c + 1 ∨ a = 3 * c + 2 := ⟨a / 3, by omega⟩ <;>
      ring_nf at h <;> try omega
    rename_i i
    exact i b c (by omega)
  apply u 15 a b
  exact_mod_cast show (a : ℂ) ^ 2 + 3 * b ^ 2 = 3 ^ 15 * 20 ^ 15 by
    linear_combination (a - b * s) * q + 2 ^ 15 * M.det * r + 4 ^ 15 * o + b ^ 2 * k
