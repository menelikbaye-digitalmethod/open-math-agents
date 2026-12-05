import OMAReductions.R_Erdos726_erdos_726_R1

namespace OMA.R_Erdos726_erdos_726_R1_H1_R1

/-- Centered first moments of fractional parts at the checkpoint and its double. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ,
    let x := 2^k + j*(k+1)^2
    let B := (k+3)^4
    let T := 2^(k.sqrt.sqrt^3)
    x < 2^(k+1) → ∀ a : ℕ, a = 1 ∨ a = 2 →
      |∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T),
        ((((a*x)%p : ℕ) : ℝ)/(p:ℝ) - 1/2)/(p:ℝ)| ≤ ε*Real.log (k:ℝ)

/-- The total reciprocal mass of the prime band, without a residue restriction. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ j : ℕ,
    let x := 2^k + j*(k+1)^2
    let B := (k+3)^4
    let T := 2^(k.sqrt.sqrt^3)
    x < 2^(k+1) →
      |(∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T),
        (1:ℝ)/p) - (3:ℝ)/4*Real.log (k:ℝ)| ≤ ε*Real.log (k:ℝ)

private lemma doubleResidue (x p : ℕ) (hp : p.Prime) (hlarge : 2 < p) :
    (2*x)%p = if p < 2*(x%p) then 2*(x%p)-p else 2*(x%p) := by
  have hmod : (2*x)%p = (2*(x%p))%p := by
    have h := Nat.mod_add_div x p
    calc
      _ = (2*(x%p) + p*(x/p+x/p))%p := by rw [Nat.mul_add]; congr 1 <;> omega
      _ = _ := Nat.add_mul_mod_self_left _ _ _
  rw [hmod]
  have hr := Nat.mod_lt x hp.pos
  have hodd := hp.eq_two_or_odd
  split
  next h =>
    rw [Nat.mod_eq_sub_mod (by omega : p ≤ 2*(x%p))]
    exact Nat.mod_eq_of_lt (by omega)
  next h => exact Nat.mod_eq_of_lt (by omega)

private lemma oneTerm (x p : ℕ) (hp : p.Prime) (hlarge : 2 < p) :
    (if (p:ℝ)/2 < ((x%p:ℕ):ℝ) then (1:ℝ)/p else 0) =
      2*((((x%p:ℕ):ℝ)/p - 1/2)/p) -
        ((((2*x)%p:ℕ):ℝ)/p - 1/2)/p + (1/2)*(1/p) := by
  have hn : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases h : p < 2*(x%p)
  · have hc : (p:ℝ) < 2*((x%p:ℕ):ℝ) := by exact_mod_cast h
    rw [if_pos (by linarith), doubleResidue x p hp hlarge, if_pos h,
      Nat.cast_sub (Nat.le_of_lt h)]
    push_cast
    field_simp [hn]
    <;> ring
  · have hc : 2*((x%p:ℕ):ℝ) ≤ (p:ℝ) := by exact_mod_cast Nat.le_of_not_gt h
    rw [if_neg (by linarith), doubleResidue x p hp hlarge, if_neg h]
    push_cast
    field_simp [hn]
    <;> ring

theorem main : H1 → H2 → OMA.R_Erdos726_erdos_726_R1.H1 := by
  intro hMoment hMass ε hε
  obtain ⟨K, hK⟩ := hMoment (ε/4) (by positivity)
  obtain ⟨L, hL⟩ := hMass (ε/4) (by positivity)
  refine ⟨max K L, ?_⟩
  intro k hk j
  dsimp only
  let x := 2^k + j*(k+1)^2
  let B := (k+3)^4
  let T := 2^(k.sqrt.sqrt^3)
  let P := (Finset.range (x+1)).filter (fun p : ℕ => p.Prime ∧ B<p ∧ p≤T)
  let C := fun a : ℕ => ∑ p ∈ P, (((((a*x)%p:ℕ):ℝ)/p - 1/2)/p)
  let W := ∑ p ∈ P, (1:ℝ)/p
  let S := ∑ p ∈ (Finset.range (x+1)).filter (fun p : ℕ =>
    p.Prime ∧ (p:ℝ)/2 < ((x%p:ℕ):ℝ) ∧ B<p ∧ p≤T), (1:ℝ)/p
  intro hx
  change |S - (3:ℝ)/8*Real.log (k:ℝ)| ≤ ε*Real.log (k:ℝ)
  have hbounds := hK k (le_trans (le_max_left K L) hk) j hx
  have hA : |C 1| ≤ ε/4*Real.log (k:ℝ) := hbounds 1 (Or.inl rfl)
  have hB : |C 2| ≤ ε/4*Real.log (k:ℝ) := hbounds 2 (Or.inr rfl)
  have hW : |W-(3:ℝ)/4*Real.log (k:ℝ)| ≤ ε/4*Real.log (k:ℝ) :=
    hL k (le_trans (le_max_right K L) hk) j hx
  have hset : (Finset.range (x+1)).filter (fun p : ℕ =>
      p.Prime ∧ (p:ℝ)/2 < ((x%p:ℕ):ℝ) ∧ B<p ∧ p≤T) =
      P.filter (fun p : ℕ => (p:ℝ)/2 < ((x%p:ℕ):ℝ)) := by
    ext p
    simp only [P, Finset.mem_filter]
    tauto
  have hid : S = 2*C 1 - C 2 + (1/2)*W := by
    dsimp only [S, C, W]
    rw [hset, Finset.sum_filter]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨_, hprime, hlow, _⟩ := Finset.mem_filter.mp hp
    have hthree : 2 < B := calc
      2 < 3^4 := by decide
      _ ≤ (k+3)^4 := Nat.pow_le_pow_left (by omega) 4
    simpa only [one_mul] using oneTerm x p hprime (lt_trans hthree hlow)
  have ha := abs_le.mp hA
  have hb := abs_le.mp hB
  have hw := abs_le.mp hW
  rw [hid, abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hw.1, hw.2]

end OMA.R_Erdos726_erdos_726_R1_H1_R1
