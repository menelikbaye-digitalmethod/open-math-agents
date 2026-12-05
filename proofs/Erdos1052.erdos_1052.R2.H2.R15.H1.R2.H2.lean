import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.OrderIsoNat

/-! Finiteness of dyadic exponents by coordinatewise comparison of supports. -/

private lemma fixed_size (c D k : ℕ) (hc : 0 < c) (hD : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}.Finite := by
  classical
  by_contra hinf
  let T := {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}
  have hT : T.Infinite := hinf
  let := hT.to_subtype
  let a := Nat.Subtype.orderIsoOfNat T
  have ha (n : ℕ) := (a n).property
  choose S card pos bal using ha
  let x (n : ℕ) (i : Fin k) : ℕ := ((S n).equivFinOfCardEq (card n) |>.symm i).val
  have transfer (n : ℕ) (g : ℕ → ℕ) :
      (∏ i, g (x n i)) = ∏ p ∈ S n, g p := by
    rw [← Finset.prod_finset_coe g (S n)]
    exact Fintype.prod_equiv ((S n).equivFinOfCardEq (card n)).symm (fun i => g (x n i)) (fun p => g p.val) (fun _ => rfl)
  obtain ⟨i,j,hij,hx⟩ := wellQuasiOrdered_le x
  have cross : (∏ p ∈ S j, (1+p)) * (∏ p ∈ S i, p) ≤
      (∏ p ∈ S i, (1+p)) * (∏ p ∈ S j, p) := by
    rw [← transfer j (fun p => 1+p), ← transfer i (fun p => p), ← transfer i (fun p => 1+p),
      ← transfer j (fun p => p), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro l _
    simpa only [add_mul, one_mul, mul_comm (x j l) (x i l), add_le_add_iff_right] using
      (show x i l + x i l * x j l ≤ x j l + x i l * x j l from Nat.add_le_add_right (hx l) _)
  have grow : 2^(a i).val < (2:ℕ)^(a j).val :=
    pow_lt_pow_right₀ (by decide) (a.strictMono hij)
  have pi := Finset.prod_pos (s := S i) (f := id) (pos i)
  have pj := Finset.prod_pos (s := S j) (f := id) (pos j)
  have cmp := Nat.mul_le_mul_left (((2^(a i).val+1)*D)*((2^(a j).val+1)*D)) cross
  have rearr (u v b d : ℕ) : (u*v)*(b*d) = u*(v*b)*d := by ring
  let w (n : ℕ) := (2^(a n).val+1)*D
  change (w i*w j)*_ ≤ (w i*w j)*_ at cmp
  conv_lhs at cmp => rw [rearr (w i) (w j), bal j]
  conv_rhs at cmp => rw [mul_comm (w i) (w j), rearr (w j) (w i), bal i]
  dsimp [w] at cmp
  have cancel : ((2^(a i).val+1)*2^(a j).val) * (D*2*c*(∏ p ∈ S i,p)*(∏ p ∈ S j,p)) ≤
      ((2^(a j).val+1)*2^(a i).val) * (D*2*c*(∏ p ∈ S i,p)*(∏ p ∈ S j,p)) := by
    convert cmp using 1 <;> ring
  have hpos : 0 < D*2*c*(∏ p ∈ S i,p)*(∏ p ∈ S j,p) := by
    change 0 < D*2*c*(∏ p ∈ S i,id p)*(∏ p ∈ S j,id p)
    positivity
  have := (Nat.mul_le_mul_right_iff hpos).mp cancel
  nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R2.H2 := by
  intro c D K hc hD
  apply (Set.finite_iUnion (fun k : Fin (K+1) => fixed_size c D k hc hD)).subset
  rintro a ⟨S, hK, hp, h⟩
  exact Set.mem_iUnion.mpr ⟨⟨S.card, by omega⟩, S, rfl, hp, h⟩
