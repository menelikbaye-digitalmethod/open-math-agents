import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3

/-! Count each fixed class of binary shift valuations by its terminal primes.
For a multiplier larger than two, consecutive affine steps translate by minus one
modulo the multiplier minus one. At multiplier two the full class still needs a bound.
The decomposition by exact shift valuations and terminal primes follows @bennybuoy, PR #97037. -/
-- Credit: @Rexarrior, @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H2_R2

/-- Any finite set of primes is bounded in terms of the terminal primes for a fixed multiplier. -/
def H1 : Prop :=
  ∀ A : ℕ, 3 ≤ A → ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
    T.card ≤ (A-1) * (T.filter (fun p => A*p-1 ∉ T)).card

/-- Bound the class at multiplier two, and the terminal primes at each other multiplier. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∀ j : ℕ, ∃ N : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S,p →
      let T := S.filter (fun p => (1+p).factorization 2 = j)
      if j = 1 then T.card ≤ N else (T.filter (fun p => 2^j*p-1 ∉ T)).card ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3.H2 := by
  classical
  intro count terminal c hc powerful other k
  choose B hb using terminal c hc powerful other
  refine ⟨∑ j ∈ Finset.range (k+1), 2^j * B j, ?_⟩
  intro a S b u ha hs hsub hp bal
  let T := fun j : ℕ => S.filter (fun p => (1+p).factorization 2 = j)
  have bound (j : ℕ) : (T j).card ≤ 2^j * B j := by
    have ends := hb j a S ha hs hsub hp bal
    change (if j = 1 then (T j).card ≤ B j else
      ((T j).filter (fun p => 2^j*p-1 ∉ T j)).card ≤ B j) at ends
    rcases j with _ | j
    · have empty : T 0 = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p h
        obtain ⟨hm,hv⟩ := Finset.mem_filter.mp h
        have prime := (hp p hm).1
        have lower := (Finset.mem_Icc.mp (hsub hm)).1
        have odd := prime.odd_of_ne_two (by omega)
        have dv : 2 ∣ 1+p := by obtain ⟨v,hv⟩ := odd; omega
        have pos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega : 1+p ≠ 0) dv
        omega
      simp [empty]
    · rcases j with _ | j
      · have cap : (T 1).card ≤ B 1 := ends
        change (T 1).card ≤ 2 * B 1
        omega
      · have scale : 3 ≤ (2:ℕ)^(j+2) := by
          have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ j+2 by omega)
          omega
        have cap := count (2^(j+2)) scale (T (j+2))
          (fun p hm => (hp p (Finset.mem_filter.mp hm).1).1)
        rw [if_neg (by omega)] at ends
        exact cap.trans (Nat.mul_le_mul (Nat.sub_le (2^(j+2)) 1) ends)
  have cover : S.filter (fun p => (1+p).factorization 2 ≤ k) ⊆
      (Finset.range (k+1)).biUnion T := by
    intro p h
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun j _ => bound j))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H2_R2
