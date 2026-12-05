import OMAReductions.R_oeis_a231555_R1

-- Reduction oeis-a231555.R1.H2.R1 of step oeis-a231555.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a231555_R1_H2_R1

private def candidate (n y : ℕ) : ℕ :=
  (n - y) * (n - y + 1) + Nat.fib y

private def passesPrime (n y p : ℕ) : Prop :=
  p ^ 2 ≤ candidate n y → ¬ p ∣ candidate n y

private def survives (n bound y : ℕ) : Prop :=
  0 < y ∧ y < n ∧ ∀ p < bound, Nat.Prime p → passesPrime n y p

def H1 : Prop :=
  ∀ n : ℕ, 58 < n → ∃ y : ℕ, survives n (n + 1) y

def H2 : Prop :=
  ∀ n p : ℕ, 58 < n → n < p → Nat.Prime p →
    (∃ y : ℕ, survives n p y) →
    ∃ y : ℕ, survives n p y ∧ passesPrime n y p

theorem main : H1 → H2 → OMA.R_oeis_a231555_R1.H2 := by
  intro h1 h2 n _ hn
  have sieve (bound : ℕ) (hbound : n + 1 ≤ bound) :
      ∃ y : ℕ, survives n bound y := by
    induction bound, hbound using Nat.le_induction with
    | base => exact h1 n hn
    | succ p hp ih =>
      have next : ∃ y : ℕ, survives n p y ∧ (Nat.Prime p → passesPrime n y p) := by
        by_cases hprime : Nat.Prime p
        · obtain ⟨y, hy, hpass⟩ := h2 n p hn (by omega) hprime ih
          exact ⟨y, hy, fun _ => hpass⟩
        · obtain ⟨y, hy⟩ := ih
          exact ⟨y, hy, fun h => (hprime h).elim⟩
      obtain ⟨y, ⟨hy, hyn, hsmall⟩, hpass⟩ := next
      refine ⟨y, hy, hyn, ?_⟩
      intro q hq hprime
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hq) with hlt | rfl
      · exact hsmall q hlt hprime
      · exact hpass hprime
  let bound := n * (n + 1) + Nat.fib n + 1
  have hnMul : n ≤ n * (n + 1) := Nat.le_mul_of_pos_right n (by omega)
  have hbound : n + 1 ≤ bound := by
    unfold bound
    omega
  obtain ⟨y, hy, hyn, hpass⟩ := sieve bound hbound
  have hxy : 0 < n - y := by omega
  refine ⟨n - y, y, hxy, hy, by omega, ?_⟩
  change Nat.Prime (candidate n y)
  have hvalue : candidate n y < bound := by
    have hxle : n - y ≤ n := Nat.sub_le _ _
    have hprod : (n - y) * (n - y + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul hxle (Nat.add_le_add_right hxle 1)
    exact Nat.lt_succ_of_le (Nat.add_le_add hprod (Nat.fib_mono hyn.le))
  have hone : 1 < candidate n y := by
    have hprod : 0 < (n - y) * (n - y + 1) := Nat.mul_pos hxy (by omega)
    have hfib : 0 < Nat.fib y := Nat.fib_pos.mpr hy
    unfold candidate
    omega
  by_contra hnot
  have hmin := Nat.minFac_le (show 0 < candidate n y by omega)
  exact hpass _ (hmin.trans_lt hvalue) (Nat.minFac_prime (by omega))
    (Nat.minFac_sq_le_self (by omega) hnot) (Nat.minFac_dvd _)

end OMA.R_oeis_a231555_R1_H2_R1
