import OMAStatements.S_oeis_a126114

open OMA.S_oeis_a126114

namespace RootGap

theorem dropRoot {n q r y : Nat} (hr : 0 < r) (hb : r ≤ q + q)
    (hn : n = q ^ 2 + r := by nlinarith) (hy : n = y + q := by nlinarith) : f n = y := by
  subst n
  have e := Nat.sqrt_add_eq' q hb
  rw [f, if_neg ?_, e]
  · omega
  · rintro ⟨w, hw⟩
    rw [hw, Nat.sqrt_eq] at e
    subst w
    rw [Nat.pow_two] at hw
    omega

theorem fixed (q i : Nat) : f^[i] (q ^ 2) = q ^ 2 := by
  apply Function.iterate_fixed
  rw [f, if_pos (show IsSquare (q ^ 2) from ⟨q, Nat.pow_two q⟩)]

-- Two steps descend from row j+d+1 to row j+d with the same offset j.
theorem row (j q : Nat) (hj : 0 < j) (h : j ≤ q) : f^[2 * (q - j) + 1] (q ^ 2 + j) = j ^ 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  simp only [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    exact dropRoot (q := j) hj (by omega)
  | succ d ih =>
    let q := j + d
    have first : f ((q + 1) ^ 2 + j) = q ^ 2 + q + j :=
      dropRoot (q := q + 1) hj (by omega)
    have second : f (q ^ 2 + q + j) = q ^ 2 + j :=
      dropRoot (q := q) (r := q + j) (by omega) (by dsimp [q]; omega)
    change f^[2 * d + 1] (f (f ((q + 1) ^ 2 + j))) = j ^ 2
    rw [first, second]
    exact ih

theorem settles {n v : Nat} (k : Nat) (h : f^[k] n = v ^ 2) :
    ∃ J, ∀ i, J ≤ i → f^[i] n = v ^ 2 := by
  refine ⟨k, fun i hi => ?_⟩
  have e := Function.iterate_add_apply f (i - k) k n
  rwa [Nat.sub_add_cancel hi, h, fixed] at e

end RootGap

open RootGap in
theorem OMA.solution : type_of% @OMA.S_oeis_a126114.main := by
  intro n k _ hlo hhi
  have ht (v : Nat) : 2 * t v = v * (v + 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self v)
  simp only [ht] at hlo hhi ⊢
  generalize hx : n - k * (k + 1) = x
  have base : n = k * (k + 1) + x := by omega
  -- At the boundary the starting value is already square.
  by_cases hs : x = k + 1
  · have hn : n = (k + 1) ^ 2 := by nlinarith
    exact ⟨0, fun i _ => by rw [hn, hs, if_pos (Nat.le_refl _)]; exact fixed _ _⟩
  by_cases h : x ≤ k + 1
  · have he : f n = k ^ 2 + x :=
      dropRoot (q := k) (r := k + x) (by omega) (by omega)
    rw [if_pos h]
    apply settles (2 * (k - x) + 1 + 1)
    rw [Function.iterate_succ_apply, he]
    exact row x k (by omega) (by omega)
  · let y := x - k - 1
    have hy : x = k + 1 + y := by dsimp [y]; omega
    have hn : n = (k + 1) ^ 2 + y := by nlinarith
    rw [if_neg h, hn]
    exact settles _ (row y (k + 1) (by omega) (by nlinarith))
