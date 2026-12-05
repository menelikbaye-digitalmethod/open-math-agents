import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3

/-! Count chains of primes related by the shift q = 2^j p − 1. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H2_R1

/-- Bound the terminal primes of each exact valuation class. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∀ j : ℕ, ∃ N : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S,p →
      let T := S.filter (fun p => (1+p).factorization 2 = j)
      let f := fun p : ℕ => 2^j*p-1
      (T.filter (fun p => f p ∉ T)).card ≤ N

/-- Bound the number of successive affine shifts staying in one class. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∀ j : ℕ, ∃ N : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S,p →
      let T := S.filter (fun p => (1+p).factorization 2 = j)
      let f := fun p : ℕ => 2^j*p-1
      ∀ p ∈ T, ∃ i ≤ N, f^[i] p ∉ T

lemma count_chains (T : Finset ℕ) (f : ℕ → ℕ) (J : Set.InjOn f (T : Set ℕ))
    (B L : ℕ) (ends : (T.filter (fun p => f p ∉ T)).card ≤ B)
    (leaves : ∀ p ∈ T, ∃ i ≤ L, f^[i] p ∉ T) : T.card ≤ L*B := by
  classical
  let E := T.filter (fun p => f p ∉ T)
  let U (i : ℕ) := T.filter (fun p => ∀ j ≤ i, f^[j] p ∈ T)
  have recstep (n : ℕ) : (U n).card ≤ E.card + (U (n+1)).card := by
    let A := (U n).filter (fun p => f^[n+1] p ∉ T)
    have hstay {p : ℕ} (hp : p ∈ U n) : ∀ j ≤ n, f^[j] p ∈ T :=
      (Finset.mem_filter.mp hp).2
    have inj (m : ℕ) (hm : m ≤ n) {p q : ℕ} (hp : p ∈ U n) (hq : q ∈ U n)
        (he : f^[m] p = f^[m] q) : p = q := by
      induction m with
      | zero => exact he
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at he
        exact ih (by omega) (J (hstay hp m (by omega)) (hstay hq m (by omega)) he)
    have small : A.card ≤ E.card := by
      apply Finset.card_le_card_of_injOn (f^[n])
      · intro p hp
        obtain ⟨hu, hx⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hstay hu n le_rfl, by
          simpa only [Function.iterate_succ_apply'] using hx⟩
      · intro p hp q hq eq
        exact inj n le_rfl (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 eq
    have cover : U n ⊆ A ∪ U (n+1) := by
      intro p hp
      by_cases h : f^[n+1] p ∈ T
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, ?_⟩
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact h
        · exact hstay hp j (by omega)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right small _))
  have bound (i : ℕ) : T.card ≤ i*B + (U i).card := by
    induction i with
    | zero => simp [U]
    | succ i ih =>
      have step := recstep i
      change E.card ≤ B at ends
      rw [Nat.succ_mul]
      omega
  have empty : U L = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ht, hall⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, hi, hout⟩ := leaves p ht
    exact hout (hall i hi)
  have h := bound L
  rw [empty] at h
  simp only [Finset.card_empty, add_zero] at h
  exact h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3.H2 := by

  intro h₁ h₂ c hc powerful other k
  choose B hb using h₁ c hc powerful other
  choose L hl using h₂ c hc powerful other
  refine ⟨∑ j ∈ Finset.range (k+1), L j*B j, ?_⟩
  intro a S b u ha hs hsub hp bal
  let T := fun j : ℕ => S.filter (fun p => (1+p).factorization 2 = j)
  have bound (j : ℕ) : (T j).card ≤ L j*B j := by
    apply count_chains (T j) (fun p => 2^j*p-1)
    · intro x hx y hy eq
      have hx' := (hp x (Finset.mem_filter.mp hx).1).1.pos
      have hy' := (hp y (Finset.mem_filter.mp hy).1).1.pos
      have hpow : 0 < (2:ℕ)^j := by positivity
      have posx := Nat.mul_pos hpow hx'
      have posy := Nat.mul_pos hpow hy'
      exact Nat.eq_of_mul_eq_mul_left hpow (by dsimp at eq; omega)
    · exact hb j a S ha hs hsub hp bal
    · exact hl j a S ha hs hsub hp bal
  have cover : S.filter (fun p => (1+p).factorization 2 ≤ k) ⊆
      (Finset.range (k+1)).biUnion T := by
    intro p h
    obtain ⟨hm,hle⟩ := Finset.mem_filter.mp h
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le hle),
      Finset.mem_filter.mpr ⟨hm,rfl⟩⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_biUnion_le).trans
    (Finset.sum_le_sum fun j _ => bound j))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H2_R1
