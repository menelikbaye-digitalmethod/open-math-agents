import OMAReductions.R_oeis_a338103_R1

-- Step oeis-a338103.R1.H1: hypothesis H1 of reduction oeis-a338103.R1
-- Credit: @shenxicao
-- 4627 is not x^2 + y^2 + z^2 + w^2 with x + 2 y + 3 z = 4^k, k >= 1. All of x, y, z are below 69,
-- so 4^k <= 408 and k <= 4; for each k, y, z the value x is forced and the remainder
-- 4627 - x^2 - y^2 - z^2 is checked not to be a square (one kernel evaluation).

def OMA.okf338103 (k y z : ℕ) : Bool :=
  if 2 * y + 3 * z ≤ 4 ^ k then
    (if (4 ^ k - 2 * y - 3 * z) * (4 ^ k - 2 * y - 3 * z) + y * y + z * z ≤ 4627 then
       Nat.sqrt (4627 - ((4 ^ k - 2 * y - 3 * z) * (4 ^ k - 2 * y - 3 * z) + y * y + z * z)) *
         Nat.sqrt (4627 - ((4 ^ k - 2 * y - 3 * z) * (4 ^ k - 2 * y - 3 * z) + y * y + z * z)) !=
         4627 - ((4 ^ k - 2 * y - 3 * z) * (4 ^ k - 2 * y - 3 * z) + y * y + z * z)
     else true)
  else true
lemma OMA.okall338103 : ∀ k < 5, ∀ y < 69, ∀ z < 69, OMA.okf338103 k y z = true := by decide +kernel
theorem OMA.solution : OMA.R_oeis_a338103_R1.H1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨x, y, z, w, k, hk, h1, h2⟩
  have hx : x < 69 := by nlinarith
  have hy : y < 69 := by nlinarith
  have hz : z < 69 := by nlinarith
  have hk5 : k < 5 := by
    by_contra hc
    have h4 : (1024 : ℕ) ≤ 4 ^ k :=
      calc (1024 : ℕ) = 4 ^ 5 := by norm_num
        _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hc := OMA.okall338103 k hk5 y hy z hz
  have hle : 2 * y + 3 * z ≤ 4 ^ k := by omega
  have hxe : 4 ^ k - 2 * y - 3 * z = x := by omega
  have hs : x * x + y * y + z * z ≤ 4627 := by nlinarith
  have hw : 4627 - (x * x + y * y + z * z) = w * w :=
    Nat.sub_eq_of_eq_add (by nlinarith)
  unfold OMA.okf338103 at hc
  rw [if_pos hle, hxe, if_pos hs, hw, Nat.sqrt_eq] at hc
  simp at hc
