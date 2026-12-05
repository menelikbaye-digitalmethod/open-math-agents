import OMAStatements.S_oeis_a078098

namespace OMA.S_oeis_a078098

private def weight (n k : ℕ) : ℕ :=
  let (x, y, z) := window n k
  x + 2 * y + z

private lemma step {n k x y z : ℕ} (h : window n k = (x, y, z)) :
    window n (k + 1) = (y, z, Nat.dist z (x + y)) := by
  rw [window, h]

private lemma weight_step {n k : ℕ} : weight n k ≤ weight n (k + 1) := by
  cases h : window n k with
  | mk a p =>
    obtain ⟨b, c⟩ := p
    simp only [weight, h, step h]
    unfold Nat.dist
    omega

-- During these pairs of steps the adjacent sums stay at B and B+d,
-- and the middle entry decreases by d in each pair.
private lemma pairs {n k B d q r : ℕ} (hle : q * d + r ≤ B)
    (h : window n k = (B - (q * d + r), q * d + r, B + d - (q * d + r))) :
    window n (k + 2 * q) = (B - r, r, B + d - r) := by
  induction q generalizing k with
  | zero => simpa using h
  | succ q ih =>
    rw [Nat.succ_mul] at hle h
    have h₁ := step h
    rw [Nat.dist_eq_sub_of_le (by omega)] at h₁
    have h₁' : window n (k + 1) =
        (q * d + d + r, B - (q * d + r), q * d + r) := by
      rw [h₁]
      congr 2 <;> omega
    have h₂ := step h₁'
    rw [Nat.dist_eq_sub_of_le (by omega)] at h₂
    have h₂' : window n (k + 2) =
        (B - (q * d + r), q * d + r, B + d - (q * d + r)) := by
      rw [h₂]
      congr 2; omega
    rw [show k + 2 * (q + 1) = (k + 2) + 2 * q by omega]
    exact ih (k := k + 2) (by omega) h₂'

-- Here d is the excess z - (x+y) minus y. The next such window
-- has parameters q+1, d-2r, and 2(q+1)r+y.
private lemma advance {n k x y z q d r : ℕ}
    (h : window n k = (x, y, z)) (hz : z = q * d + r)
    (hx : z = x + 2 * y + d) (hd : 2 * r ≤ d) :
    ∃ j x' z', k ≤ j ∧ window n j = (x', r, z') ∧
      z' = (q + 1) * (d - 2 * r) + (2 * (q + 1) * r + y) ∧
      z' = x' + 2 * r + (d - 2 * r) ∧
      weight n j = weight n k + 2 * (d + y) := by
  have hs := step h
  rw [Nat.dist_eq_sub_of_le_right (by omega)] at hs
  have hs' : window n (k + 1) =
      (z + y - (q * d + r), q * d + r, z + y + d - (q * d + r)) := by
    rw [hs]
    congr 2 <;> omega
  have hp := pairs (B := z + y) (d := d) (by omega) hs'
  refine ⟨k + 1 + 2 * q, z + y - r, z + y + d - r, by omega, hp, ?_, ?_, ?_⟩
  · calc
      z + y + d - r = (q + 1) * d + y := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ = (q + 1) * ((d - 2 * r) + 2 * r) + y := by
        rw [show d - 2 * r + 2 * r = d by omega]
      _ = _ := by rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (q + 1) 2, Nat.add_assoc]
  · omega
  · simp only [weight, hp, h]
    omega

private lemma gains (m q r y : ℕ) :
    ∃ T : ℕ, ∀ (n k x z d L : ℕ),
      T + L ≤ d → window n k = (x, y, z) →
      z = q * d + r → z = x + 2 * y + d →
      ∃ j, k ≤ j ∧ weight n k + m * (2 * L) ≤ weight n j := by
  induction m generalizing q r y with
  | zero =>
    exact ⟨0, fun _ k _ _ _ _ _ _ _ _ => ⟨k, le_rfl, by simp⟩⟩
  | succ m ih =>
    obtain ⟨T, hT⟩ := ih (q + 1) (2 * (q + 1) * r + y) r
    refine ⟨T + 2 * r, ?_⟩
    intro n k x z d L hd h hz hx
    obtain ⟨j, x', z', hj, hw, hz', hx', he⟩ := advance h hz hx (by omega)
    obtain ⟨i, hi, hg⟩ := hT n j x' z' (d - 2 * r) L (by omega) hw hz' hx'
    refine ⟨i, hj.trans hi, ?_⟩
    rw [Nat.succ_mul]
    omega

private lemma weight_mono {n i j : ℕ} (h : i ≤ j) : weight n i ≤ weight n j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact ih.trans weight_step

private lemma weight_u (n k : ℕ) :
    weight n k = u n k + 2 * u n (k + 1) + u n (k + 2) := by
  cases h : window n k with
  | mk x p =>
    obtain ⟨y, z⟩ := p
    simp only [weight, u, h, step h, step (step h)]

end OMA.S_oeis_a078098

open OMA.S_oeis_a078098 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a078098.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨T, hT⟩ := gains (2 * C + 1) 1 3 1
  let n := T + 2
  have hn : 0 < n := by omega
  obtain ⟨j, _, hj⟩ := hT n 0 1 (2 * n + 1) (2 * n - 2) n
    (by omega) rfl (by omega) (by omega)
  obtain ⟨t, ht⟩ := hC n hn
  let i := j + t
  have hji : weight n j ≤ weight n i := weight_mono (by omega)
  have hi : weight n i ≤ 4 * (C * n) := by
    rw [weight_u]
    have h₀ := (ht i (by omega)).2
    have h₁ := (ht (i + 1) (by omega)).2
    have h₂ := (ht (i + 2) (by omega)).2
    omega
  have hm : (2 * C + 1) * (2 * n) = 4 * (C * n) + 2 * n := by
    rw [Nat.add_mul, Nat.one_mul]
    congr 1
    ac_rfl
  rw [hm] at hj
  omega
