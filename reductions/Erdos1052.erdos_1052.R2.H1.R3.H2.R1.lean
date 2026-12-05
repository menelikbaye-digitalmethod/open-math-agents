import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3

/-! Separate a one-sided gap for bounded products from a packing question:
can the retained support and the least omitted component grow together? -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1

def H1 : Prop := ∀ c : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (n.primeFactors \ (R \ U)).card ≤ K ∨
        ∃ p ∈ R \ U, p ^ n.factorization p ≤ K

def H2 : Prop := ∀ K : ℕ, ∃ D : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
    S.card ≤ K → (∀ p ∈ S, 0 < f p) →
    let w := ∏ p ∈ S, (1 + 1 / (f p : ℚ))
    w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3.H2 := by
  classical
  intro pack gap c
  obtain ⟨K, hK⟩ := pack c
  obtain ⟨D, hD⟩ := gap K
  refine ⟨max K D, ?_⟩
  intro n hn hs
  dsimp only
  intro U hU hprod hpre below
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := R \ U
  let S := n.primeFactors \ T
  let f (p : ℕ) := p ^ n.factorization p
  let g (p : ℕ) := 1 + 1 / ((f p : ℕ) : ℚ)
  let w := ∏ p ∈ S, g p
  have hsub : T ⊆ n.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  have pos (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < f p :=
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have one (p : ℕ) : 1 ≤ g p := by dsimp [g]; linarith [show (0 : ℚ) ≤ 1 / (f p : ℚ) by positivity]
  have wpos : 0 ≤ w := Finset.prod_nonneg fun p _ => (zero_le_one.trans (one p))
  have split : w * (∏ p ∈ T, g p) = 2 := by
    dsimp only [w,S]
    rw [Finset.prod_sdiff hsub]
    simpa [g,f] using OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  have hw : w < 2 := by simpa [w,S,T,R,g,f] using below
  suffices goal : w * (1 + 1 / ((max K D : ℕ) + 1 : ℚ)) ≤ 2 by
    simpa [w,S,T,R,g,f] using goal
  have nonempty : T.Nonempty := by
    by_contra! he
    rw [he, Finset.prod_empty, mul_one] at split
    linarith
  rcases hK n hn hs U hU hprod hpre nonempty with small | ⟨p,hp,hle⟩
  · have bd := hD S f small (fun p h => pos p (Finset.mem_sdiff.mp h).1) hw
    apply le_trans (b := w * (1 + 1 / ((D : ℚ) + 1))) _ bd
    apply mul_le_mul_of_nonneg_left _ wpos
    gcongr
    exact le_max_right K D
  · have hp0 : 0 < (f p : ℚ) := by exact_mod_cast pos p (hsub hp)
    have hle' : (f p : ℚ) ≤ ((max K D : ℕ) : ℚ) + 1 := by
      have h : f p ≤ max K D := hle.trans (le_max_left ..)
      exact_mod_cast Nat.le_succ_of_le h
    have hrest : 1 ≤ ∏ q ∈ T.erase p, g q := Finset.one_le_prod fun q _ => one q
    rw [← split, ← Finset.mul_prod_erase T g hp]
    apply mul_le_mul_of_nonneg_left _ wpos
    exact (add_le_add_right (one_div_le_one_div_of_le hp0 hle') 1).trans
      (le_mul_of_one_le_right (zero_le_one.trans (one p)) hrest)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1
