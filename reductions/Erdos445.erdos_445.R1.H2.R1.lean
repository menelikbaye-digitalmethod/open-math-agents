import OMAReductions.R_Erdos445_erdos_445_R1

-- Reduction Erdos445.erdos_445.R1.H2.R1 of step Erdos445.erdos_445.R1.H2
-- Credit: @shunendo181-boop

/-!
# Erdős 445, inverse pairs in short windows: `k = 1` proved, `k = 2` (Heath-Brown's range) and `k ≥ 3`

`H2` of `Erdos445.erdos_445.R1` asks, for every `k ≥ 1`, that for all large primes `p` and every
`r < p` there are `a, b > r` with `a - r, b - r < p ^ ((k + 1) / (2k))` and `a b ≡ 1 (mod p)`.

* `k = 1` (window `p`) is proved here (`k_one`), for every prime `p ≥ 5`. Among `r + 1, r + 2, r + 3`
  at most one is `0` mod `p` and at most one is `r⁻¹` mod `p` (three distinct residues, two
  excluded values), so some `a = r + d`, `1 ≤ d ≤ 3`, is invertible with `a⁻¹ ≢ r`. Then
  `b = r + e` with `e = (a⁻¹ - r) mod p ∈ [1, p)` satisfies `a b ≡ 1`.
* `H1` (`k = 2`, window `p ^ (3/4)`): the boundary of Heath-Brown's Kloosterman-sum theorem
  (`erdos_445.variants.heath_brown` covers every exponent `c > 3/4`).
* `H2` (`k ≥ 3`, windows `p ^ (2/3)` and shorter): open, the range of the conjecture itself.
-/

namespace OMA.R_Erdos445_erdos_445_R1_H2_R1

/-- `k = 2`: windows of length `p ^ (3/4)`. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * 2) < p ^ (2 + 1) ∧
      r < b ∧ (b - r) ^ (2 * 2) < p ^ (2 + 1) ∧ a * b ≡ 1 [MOD p]

/-- `k ≥ 3`: windows of length `p ^ ((k + 1) / (2k))`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * k) < p ^ (k + 1) ∧
      r < b ∧ (b - r) ^ (2 * k) < p ^ (k + 1) ∧ a * b ≡ 1 [MOD p]

/-- Among `r + 1, r + 2, r + 3` (as residues mod a prime `p ≥ 5`) one is nonzero with inverse
different from `r`. -/
lemma exists_good (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (r : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 ∧ ((r + d : ℕ) : ZMod p) ≠ 0 ∧
      ((r + d : ℕ) : ZMod p)⁻¹ ≠ (r : ZMod p) := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2n : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2n
    have := Nat.le_of_dvd (by norm_num) h2n
    omega
  have hbad : ∀ x : ZMod p, ¬ (x ≠ 0 ∧ x⁻¹ ≠ (r : ZMod p)) → x = 0 ∨ x * r = 1 := by
    intro x hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have : x⁻¹ = (r : ZMod p) := by
        by_contra hne; exact hx ⟨hx0, hne⟩
      rw [← this, mul_inv_cancel₀ hx0]
  by_contra hno
  push Not at hno
  have b1 := hbad ((r + 1 : ℕ) : ZMod p) (fun h => h.2 (hno 1 le_rfl (by norm_num) h.1))
  have b2 := hbad ((r + 2 : ℕ) : ZMod p) (fun h => h.2 (hno 2 (by norm_num) (by norm_num) h.1))
  have b3 := hbad ((r + 3 : ℕ) : ZMod p) (fun h => h.2 (hno 3 (by norm_num) le_rfl h.1))
  push_cast at b1 b2 b3
  rcases b1 with e1 | e1 <;> rcases b2 with e2 | e2 <;> rcases b3 with e3 | e3
  · exact h1 (by linear_combination e2 - e1)
  · exact h1 (by linear_combination e2 - e1)
  · exact h2 (by linear_combination e3 - e1)
  · have hr : (r : ZMod p) ≠ 0 := by intro h; rw [h] at e2; simp at e2
    exact h1 (mul_right_cancel₀ hr (by linear_combination e3 - e2))
  · exact h1 (by linear_combination e3 - e2)
  · have hr : (r : ZMod p) ≠ 0 := by intro h; rw [h] at e1; simp at e1
    exact h2 (mul_right_cancel₀ hr (by linear_combination e3 - e1))
  · have hr : (r : ZMod p) ≠ 0 := by intro h; rw [h] at e1; simp at e1
    exact h1 (mul_right_cancel₀ hr (by linear_combination e2 - e1))
  · have hr : (r : ZMod p) ≠ 0 := by intro h; rw [h] at e1; simp at e1
    exact h1 (mul_right_cancel₀ hr (by linear_combination e2 - e1))

/-- The case `k = 1`: inverse pairs in `(r, r + p)`, for every prime `p ≥ 5`. -/
theorem k_one : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → ∀ r : ℕ, r < p →
    ∃ a b : ℕ, r < a ∧ (a - r) ^ (2 * 1) < p ^ (1 + 1) ∧
      r < b ∧ (b - r) ^ (2 * 1) < p ^ (1 + 1) ∧ a * b ≡ 1 [MOD p] := by
  refine ⟨5, fun p hp hpr r _ => ?_⟩
  have := Fact.mk hpr
  obtain ⟨d, hd1, hd3, hx0, hxr⟩ := exists_good p hp r
  set x : ZMod p := ((r + d : ℕ) : ZMod p) with hx
  set e : ℕ := (x⁻¹ - (r : ZMod p)).val with he
  have he0 : e ≠ 0 := by
    rw [he, Ne, ZMod.val_eq_zero, sub_eq_zero]; exact hxr
  have hep : e < p := ZMod.val_lt _
  refine ⟨r + d, r + e, by omega, ?_, by omega, ?_, ?_⟩
  · rw [show r + d - r = d by omega]
    exact Nat.pow_lt_pow_left (by omega) (by norm_num)
  · rw [show r + e - r = e by omega]
    exact Nat.pow_lt_pow_left hep (by norm_num)
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    have hb : ((r : ZMod p) + (e : ZMod p)) = x⁻¹ := by
      rw [he, ZMod.natCast_zmod_val]; ring
    rw [hb, ← Nat.cast_add, ← hx, mul_inv_cancel₀ hx0]

/-- Main: `k = 1` is proved, `k = 2` is `H1`, `k ≥ 3` is `H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos445_erdos_445_R1.H2 := by
  intro h1 h2 k hk
  rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | h3
  · exact k_one
  · exact h1
  · exact h2 k h3

end OMA.R_Erdos445_erdos_445_R1_H2_R1
