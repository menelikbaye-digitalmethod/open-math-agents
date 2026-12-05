import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1

/-! An integer gap bounds the smaller of the two factors removed from the support. -/

/-- A small deficiency between two neighboring-prime products bounds the smaller prime. -/
theorem prime_gap_bound {x D U p q : ℕ}
    (hp : 0 < p) (hpq : p ≤ q)
    (hlt : (x + 1) * U * (p + 1) * (q + 1) < x * D * p * q)
    (hgap : (x * D * p * q - (x + 1) * U * (p + 1) * (q + 1)) * p ≤
      2 * (x * D * p * q)) :
    p ≤ 5 * D * (U + 1) := by
  let L := x * D
  let R := (x + 1) * U
  let G := L * p * q - R * (p + 1) * (q + 1)
  let C := L - R
  change R * (p + 1) * (q + 1) < L * p * q at hlt
  change G * p ≤ 2 * (L * p * q) at hgap
  have hRL : R < L := by
    by_contra! h
    exact (Nat.not_le_of_lt hlt) (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.le_succ p)) (Nat.le_succ q))
  have hC : 0 < C := Nat.sub_pos_of_lt hRL
  have hCR : C + R = L := Nat.sub_add_cancel hRL.le
  have hEq : R * (p + 1) * (q + 1) + G = L * p * q := Nat.add_sub_of_le hlt.le
  have hdiff : C * p * q = G + R * (p + q + 1) := by
    have hm := congrArg (fun n : ℕ => n * p * q) hCR
    nlinarith only [hEq, hm]
  have hq : 0 < q := hp.trans_le hpq
  have ht : (p + q + 1) * p ≤ 3 * p * q := by
    have h₁ := Nat.mul_le_mul_left p hpq
    have h₂ : p ≤ p * q := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1 ≤ q from hq)
    nlinarith only [h₁, h₂]
  have hkey : (C * p) * (p * q) ≤ (5 * L) * (p * q) := by
    have hd := congrArg (fun n : ℕ => n * p) hdiff
    have ht' := Nat.mul_le_mul_left R ht
    have hR' := Nat.mul_le_mul_right (3 * p * q) hRL.le
    nlinarith only [hd, ht', hR', hgap]
  have hcP := Nat.le_of_mul_le_mul_right hkey (Nat.mul_pos hp hq)
  have hxU : x * U ≤ R := Nat.mul_le_mul_right U (Nat.le_succ x)
  have hUD : U < D := Nat.lt_of_mul_lt_mul_left (hxU.trans_lt hRL)
  have hx : x ≤ C + U := by
    have hd := congrArg (fun n : ℕ => x * n) (Nat.sub_add_cancel hUD.le)
    have hR : R = x * U + U := by dsimp [R]; ring
    have hL : L = x * D := rfl
    have hxD : x * (D - U) = C + U := by nlinarith only [hd, hCR, hR, hL]
    rw [← hxD]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x (show 1 ≤ D - U from Nat.sub_pos_of_lt hUD)
  have hx' : x ≤ C * (U + 1) := calc
    x ≤ C + U := hx
    _ ≤ C * (U + 1) := by
      have hU := Nat.mul_le_mul_right U (show 1 ≤ C from hC)
      nlinarith only [hU]
  apply Nat.le_of_mul_le_mul_left _ hC
  calc
    C * p ≤ 5 * L := hcP
    _ ≤ 5 * (C * (U + 1) * D) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right D hx')
    _ = C * (5 * D * (U + 1)) := by ring

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R2_H2_R1.H1 := @prime_gap_bound
