import OMAStatements.S_oeis_a083514

-- Reduction oeis-a083514.R2 of A083514: iterating x ↦ (4/3)⌈x⌉ from 3n+1 reaches an integer
-- larger than 3n+1.
-- Credit: @loopstudioapp

/-!
# oeis-a083514: 211 of the 243 residue classes of n mod 3^5, and the 32 that are left

Put `g y = ⌈4y/3⌉ = (4y+2)/3` on `ℕ`. Then `f^[j+1] N = 4 (g^[j] N) / 3`, an integer exactly
when `3 ∣ g^[j] N`, and then larger than `N` because `g^[j] N ≥ N`. Since
`g (y + 3 s) = g y + 4 s`, we get `g^[j] (y + 3^(j+1) t) = g^[j] y + 3 * 4^j * t`, so for
`N = 3n+1` the residue `g^[j] N mod 3` with `j ≤ 5` depends only on `n mod 3^5`. Checking the
243 residues settles all but 32 classes of `n mod 243`, which are left open, grouped by
`n mod 9` (they all have `n ≡ 2, 3, 6, 8 mod 9`).
-/

namespace OMA.R_oeis_a083514_R2

open OMA.S_oeis_a083514

/-- The 8 open classes mod 243 with `n ≡ 2 (mod 9)`. -/
def H1 : Prop := ∀ n : ℕ, n % 243 ∈ ([2, 38, 56, 119, 137, 146, 164, 227] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The 8 open classes mod 243 with `n ≡ 3 (mod 9)`. -/
def H2 : Prop := ∀ n : ℕ, n % 243 ∈ ([3, 21, 57, 75, 138, 156, 165, 183] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The 8 open classes mod 243 with `n ≡ 6 (mod 9)`. -/
def H3 : Prop := ∀ n : ℕ, n % 243 ∈ ([60, 78, 114, 132, 195, 213, 222, 240] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

/-- The 8 open classes mod 243 with `n ≡ 8 (mod 9)`. -/
def H4 : Prop := ∀ n : ℕ, n % 243 ∈ ([62, 80, 89, 107, 170, 188, 224, 242] : List ℕ) →
  ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m

theorem ceil_step (y : ℕ) :
    ⌈((4 * y : ℕ) : ℚ) / 3⌉ = (((fun y : ℕ => (4 * y + 2) / 3) y : ℕ) : ℤ) := by
  rw [show ((4 * y : ℕ) : ℚ) / 3 = ((4 * y : ℕ) : ℚ) / ((3 : ℕ) : ℚ) by norm_num,
    Rat.ceil_natCast_div_natCast]
  beta_reduce
  omega

theorem iterate_f (N j : ℕ) :
    f^[j + 1] (N : ℚ) = ((4 * (fun y : ℕ => (4 * y + 2) / 3)^[j] N : ℕ) : ℚ) / 3 := by
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, f,
      Int.ceil_natCast]
    push_cast; ring
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [f]
    rw [ceil_step, Int.cast_natCast]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    ring

lemma g_add (y s : ℕ) :
    (fun y : ℕ => (4 * y + 2) / 3) (y + 3 * s) = (fun y : ℕ => (4 * y + 2) / 3) y + 4 * s := by
  show (4 * (y + 3 * s) + 2) / 3 = (4 * y + 2) / 3 + 4 * s
  omega

lemma g_iter_add (j : ℕ) : ∀ y t : ℕ, (fun y : ℕ => (4 * y + 2) / 3)^[j] (y + 3 ^ (j + 1) * t) =
    (fun y : ℕ => (4 * y + 2) / 3)^[j] y + 3 * 4 ^ j * t := by
  induction j with
  | zero => intro y t; simp
  | succ j ih =>
    intro y t
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show 3 ^ (j + 1 + 1) * t = 3 * (3 ^ (j + 1) * t) by ring]
    have e := g_add y (3 ^ (j + 1) * t)
    simp only at e ⊢
    rw [e, show 4 * (3 ^ (j + 1) * t) = 3 ^ (j + 1) * (4 * t) by ring, ih]
    ring

lemma g_iter_ge (j : ℕ) : ∀ y : ℕ, y ≤ (fun y : ℕ => (4 * y + 2) / 3)^[j] y := by
  induction j with
  | zero => intro y; simp
  | succ j ih =>
    intro y
    rw [Function.iterate_succ_apply]
    exact (show y ≤ (4 * y + 2) / 3 by omega).trans (ih _)

lemma iter_mod (j r q : ℕ) (hj : j ≤ 5) :
    (fun y : ℕ => (4 * y + 2) / 3)^[j] (r + 729 * q) % 3 =
      (fun y : ℕ => (4 * y + 2) / 3)^[j] r % 3 := by
  have h : 729 * q = 3 ^ (j + 1) * (3 ^ (5 - j) * q) := by
    rw [← mul_assoc, ← pow_add, show j + 1 + (5 - j) = 6 by omega]; norm_num
  rw [h, g_iter_add, show 3 * 4 ^ j * (3 ^ (5 - j) * q) = (4 ^ j * (3 ^ (5 - j) * q)) * 3 by ring,
    Nat.add_mul_mod_self_right]

lemma reach (N j : ℕ) (h : 3 ∣ (fun y : ℕ => (4 * y + 2) / 3)^[j] N) (hN : 1 ≤ N) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, f^[k] (N : ℚ) = (m : ℚ) ∧ (N : ℤ) < m := by
  obtain ⟨c, hc⟩ := h
  have hge := g_iter_ge j N
  refine ⟨j + 1, by omega, ((4 * c : ℕ) : ℤ), ?_, ?_⟩
  · rw [iterate_f, hc, Int.cast_natCast]
    push_cast; ring
  · rw [hc] at hge
    exact_mod_cast (show N < 4 * c by omega)

set_option maxRecDepth 100000 in
lemma cover : ∀ r : ℕ, r < 243 →
    r ∈ ([2, 38, 56, 119, 137, 146, 164, 227] : List ℕ) ∨
    r ∈ ([3, 21, 57, 75, 138, 156, 165, 183] : List ℕ) ∨
    r ∈ ([60, 78, 114, 132, 195, 213, 222, 240] : List ℕ) ∨
    r ∈ ([62, 80, 89, 107, 170, 188, 224, 242] : List ℕ) ∨
    (fun y : ℕ => (4 * y + 2) / 3)^[1] (3 * r + 1) % 3 = 0 ∨
    (fun y : ℕ => (4 * y + 2) / 3)^[2] (3 * r + 1) % 3 = 0 ∨
    (fun y : ℕ => (4 * y + 2) / 3)^[3] (3 * r + 1) % 3 = 0 ∨
    (fun y : ℕ => (4 * y + 2) / 3)^[4] (3 * r + 1) % 3 = 0 ∨
    (fun y : ℕ => (4 * y + 2) / 3)^[5] (3 * r + 1) % 3 = 0 := by
  decide

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a083514.main := by
  intro h1 h2 h3 h4 n
  have hN : 3 * n + 1 = (3 * (n % 243) + 1) + 729 * (n / 243) := by omega
  have step : ∀ j, j ≤ 5 → (fun y : ℕ => (4 * y + 2) / 3)^[j] (3 * (n % 243) + 1) % 3 = 0 →
      ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ,
        f^[k] ((3 * n + 1 : ℕ) : ℚ) = (m : ℚ) ∧ ((3 * n + 1 : ℕ) : ℤ) < m := by
    intro j hj hz
    have e := iter_mod j (3 * (n % 243) + 1) (n / 243) hj
    rw [← hN] at e
    exact reach (3 * n + 1) j (Nat.dvd_of_mod_eq_zero (e.trans hz)) (by omega)
  rcases cover (n % 243) (Nat.mod_lt _ (by norm_num)) with
    h | h | h | h | h | h | h | h | h
  · exact h1 n h
  · exact h2 n h
  · exact h3 n h
  · exact h4 n h
  · exact step 1 (by norm_num) h
  · exact step 2 (by norm_num) h
  · exact step 3 (by norm_num) h
  · exact step 4 (by norm_num) h
  · exact step 5 (by norm_num) h

end OMA.R_oeis_a083514_R2
