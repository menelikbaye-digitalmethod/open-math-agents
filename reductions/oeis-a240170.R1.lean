import OMAStatements.S_oeis_a240170

/-!
# Cousin-prime starts across decimal boundaries

Use unboundedness to take the first pair starting on or beyond a lower digit
boundary. Its predecessor lies below the boundary, so a multiplicative gap
estimate for these consecutive starts places both new primes in the decade.
The maximum then exists by boundedness of a set of natural numbers.
-/
-- Credit: @perturbedmuffin
namespace OMA.R_oeis_a240170_R1

open OMA.S_oeis_a240170

private theorem window_of_consecutive_gaps (S : Set ℕ) (hthree : 3 ∈ S)
    (hUnbounded : ∀ d : ℕ, ∃ y ∈ S, d ≤ y)
    (hGap : ∀ x ∈ S, ∀ y ∈ S, x < y → (∀ z ∈ S, x < z → z < y → False) → y + 4 ≤ 10 * x)
    (d : ℕ) (hd : 4 ≤ d) : ∃ p ∈ S, d ≤ p ∧ p + 4 < 10 * d := by
  classical
  let x := Nat.findGreatest (fun z => z ∈ S) (d - 1)
  have hx : x ∈ S := Nat.findGreatest_spec (by omega : 3 ≤ d - 1) hthree
  have hxd : x < d := by
    have := Nat.findGreatest_le (P := fun z => z ∈ S) (d - 1)
    omega
  let y := Nat.find (hUnbounded d)
  have hy : y ∈ S ∧ d ≤ y := Nat.find_spec (hUnbounded d)
  have hxy : x < y := hxd.trans_le hy.2
  have hconsecutive : ∀ z ∈ S, x < z → z < y → False := by
    intro z hz hxz hzy
    by_cases hzd : z < d
    · exact hxz.not_ge (Nat.le_findGreatest (by omega : z ≤ d - 1) hz)
    · exact hzy.not_ge (Nat.find_min' (hUnbounded d) ⟨hz, by omega⟩)
  have h := hGap x hx y hy.1 hxy hconsecutive
  exact ⟨y, hy.1, hy.2, by omega⟩

/-- The lower members of cousin-prime pairs are unbounded. -/
def H1 : Prop := ∀ d : ℕ, ∃ p : ℕ, (p.Prime ∧ (p + 4).Prime) ∧ d ≤ p

/-- A multiplicative spacing bound for two existing consecutive pair starts. -/
def H2 : Prop := ∀ x y : ℕ, x.Prime → (x + 4).Prime → y.Prime → (y + 4).Prime →
  x < y → (∀ z : ℕ, x < z → z < y → ¬ (z.Prime ∧ (z + 4).Prime)) → y + 4 ≤ 10 * x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a240170.main := by
  intro hunbounded hgap n hn
  have hb : BddAbove (upperEndpoints n) := by
    refine ⟨10 ^ n, ?_⟩
    rintro q ⟨p, _, _, _, _, hq⟩
    exact hq.le
  apply hb.exists_isGreatest_of_nonempty
  by_cases hone : n = 1
  · subst n
    exact ⟨7, 3, by decide, by decide, rfl, by decide, by decide⟩
  let S : Set ℕ := {p | p.Prime ∧ (p + 4).Prime}
  have hthree : 3 ∈ S := ⟨by decide, by decide⟩
  have hd : 4 ≤ 10 ^ (n - 1) := by
    calc 4 ≤ 10 ^ 1 := by decide
         _ ≤ 10 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hwindow := window_of_consecutive_gaps S hthree hunbounded
    (fun x hx y hy hxy hnone => hgap x y hx.1 hx.2 hy.1 hy.2 hxy
      (fun z hxz hzy hz => hnone z hz hxz hzy)) (10 ^ (n - 1)) hd
  obtain ⟨p, hp, hlow, hupp⟩ := hwindow
  refine ⟨p + 4, p, hp.1, hp.2, rfl, hlow, ?_⟩
  have he : (n - 1) + 1 = n := by omega
  rwa [← he, pow_succ, Nat.mul_comm]

end OMA.R_oeis_a240170_R1
