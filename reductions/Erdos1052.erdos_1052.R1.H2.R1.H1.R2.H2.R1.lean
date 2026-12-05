import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2

/-! Simple odd prime factors are arranged in Cunningham chains of the second kind.
A simple prime q has (q+1)/2 dividing n. If this predecessor is a prime
larger than 2, it either extends the chain backwards or is repeated in n.
Fermat bounds the length of a chain with a small start, so it suffices to
control composite-predecessor starts and chain lengths above repeated primes. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1

private theorem chain_obstruction {b : ℕ} (hb : b.Prime) (hodd : 2 < b) :
    ¬ (2 ^ (b - 1) * (b - 1) + 1).Prime := by
  have hcop : Nat.Coprime 2 b := (Nat.prime_two.coprime_iff_not_dvd).mpr
    (hb.odd_of_ne_two (by omega)).not_two_dvd_nat
  have hmod := Nat.ModEq.pow_card_sub_one_eq_one hb hcop
  have hd : b ∣ 2 ^ (b - 1) * (b - 1) + 1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    calc
      2 ^ (b - 1) * (b - 1) + 1 ≡ 1 * (b - 1) + 1 [MOD b] :=
        (hmod.mul_right _).add_right _
      _ ≡ 0 [MOD b] := by simp [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  intro hp
  have heq := (Nat.dvd_prime hp).mp hd
  have hpow : 2 ≤ 2 ^ (b - 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rcases heq with h | h
  · omega
  · nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ b),
        Nat.mul_le_mul_right (b - 1) hpow]

/-- Trace predecessors until the first prime whose predecessor is absent. -/
private theorem trace_chain (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime ∧ 2 < q)
    (q : ℕ) (hq : q ∈ P) :
    ∃ b ∈ P, (b + 1) / 2 ∉ P ∧ ∃ i < b - 1,
      q = 2 ^ i * (b - 1) + 1 ∧ ∀ j ≤ i, 2 ^ j * (b - 1) + 1 ∈ P := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨hqprime, hqbig⟩ := hP q hq
    by_cases hpred : (q + 1) / 2 ∈ P
    · have hlt : (q + 1) / 2 < q := by omega
      obtain ⟨b, hb, hroot, i, hi, hval, hseg⟩ := ih _ hlt hpred
      have hodd := hqprime.odd_of_ne_two (by omega)
      have hnext : q = 2 ^ (i + 1) * (b - 1) + 1 := by
        rw [pow_succ]
        obtain ⟨k, hk⟩ := hodd
        have hdouble : q + 1 = 2 * ((q + 1) / 2) := by omega
        rw [hval] at hdouble
        nlinarith only [hdouble]
      have hne : i + 1 ≠ b - 1 := by
        intro he
        rw [he] at hnext
        exact chain_obstruction (hP b hb).1 (hP b hb).2 (hnext ▸ hqprime)
      refine ⟨b, hb, hroot, i + 1, by omega, hnext, ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hs
      · rwa [← hnext]
      · exact hseg j (by omega)
    · refine ⟨q, hq, hpred, 0, by omega, by simp [Nat.sub_add_cancel (by omega : 1 ≤ q)], ?_⟩
      intro j hj
      have : j = 0 := by omega
      simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ q)] using hq

/-- Bound simple primes whose half-successor is composite. -/
def H1 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime → q ≤ B

/-- Uniform length bound for simple Cunningham chains immediately above a repeated prime.
The prescribed prime z is exempt because Fermat already bounds its chains. -/
def H2 : Prop :=
  ∀ K z : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    ∀ p ∈ S, p ≠ z → ∀ i : ℕ,
      (∀ j ≤ i, let q := 2 ^ (j + 1) * (p - 1) + 1
                q ∈ n.primeFactors ∧ q ∉ S) → i ≤ B

private theorem half_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hne : q ≠ 2) (hnosq : ¬ q ^ 2 ∣ n) :
    (q + 1) / 2 ∣ n := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have he : n.factorization q = 1 := by
    have := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hnosq
    omega
  have hd := dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one, add_comm 1 q] at hd
  have hodd := hp.odd_of_ne_two hne
  obtain ⟨k, hk⟩ := hodd
  exact (mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    (show 2 * ((q + 1) / 2) ∣ 2 * n by rwa [show 2 * ((q + 1) / 2) = q + 1 by omega])

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2.H2 := by
  classical
  intro h1 h2 K z
  obtain ⟨C, hc⟩ := h1 K z
  obtain ⟨L, hl⟩ := h2 K z
  let B := max C 3
  let M := 2 ^ B * B + 2
  have hf := (Set.finite_Iic (M + K * (max L z + 1) + K + 1)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  refine ⟨hf.toFinset.sup (padicValNat 2), ?_⟩
  intro n hn hsq S hS hbad hK hz
  let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)
  let T := (S ×ˢ range (max L z + 1)).image (fun u => 2 ^ (u.2 + 1) * (u.1 - 1) + 1)
  have hP (q : ℕ) (hq : q ∈ P) : q.Prime ∧ 2 < q := by
    obtain ⟨hp, hne, -⟩ := mem_filter.mp hq
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact ⟨hp', by have := hp'.two_le; omega⟩
  have hcover : P ⊆ range M ∪ T := by
    intro q hq
    obtain ⟨b, hb, hout, i, hi, hval, hseg⟩ := trace_chain P hP q hq
    obtain ⟨hbn, hne, hsimple⟩ := mem_filter.mp hb
    by_cases hbound : b ≤ B
    · have hpow : 2 ^ i ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
      have hmul := Nat.mul_le_mul hpow (show b - 1 ≤ B by omega)
      exact mem_union_left _ (mem_range.mpr (by dsimp [M]; omega))
    have hp : ((b + 1) / 2).Prime := by
      by_contra h
      exact hbound ((hc n hn hsq S hS hbad hK hz b hbn hne hsimple h).trans (le_max_left _ _))
    have hbodd := (hP b hb).1.odd_of_ne_two hne
    obtain ⟨d, hd⟩ := hbodd
    have hlarge : 3 < b := lt_of_le_of_lt (le_max_right C 3) (lt_of_not_ge hbound)
    let p := (b + 1) / 2
    have hp' : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, half_dvd hn hbn hne
      (fun hs => hsimple ((hS b).mpr ⟨(hP b hb).1, hne, hs⟩)), hn.2.ne'⟩
    have hpS : p ∈ S := by
      by_contra hs
      exact hout (mem_filter.mpr ⟨hp', by dsimp [p]; omega, hs⟩)
    have hbase : b - 1 = 2 * (p - 1) := by dsimp [p]; omega
    have hterm (j : ℕ) : 2 ^ (j + 1) * (p - 1) + 1 = 2 ^ j * (b - 1) + 1 := by
      rw [hbase, pow_succ, Nat.mul_assoc]
    have hlen : i ≤ max L z := by
      by_cases heq : p = z
      · have hpbig : 2 < p := by dsimp [p]; omega
        have hcap : i < p - 2 := by
          by_contra! h
          have hpr := (hP _ (hseg (p - 2) h)).1
          rw [← hterm, show p - 2 + 1 = p - 1 by omega] at hpr
          exact chain_obstruction hp hpbig hpr
        omega
      · apply le_trans (hl n hn hsq S hS hbad hK hz p hpS heq i ?_) (le_max_left _ _)
        intro j hj
        obtain ⟨hm, -, hs⟩ := mem_filter.mp (hseg j hj)
        exact ⟨(hterm j).symm ▸ hm, (hterm j).symm ▸ hs⟩
    exact mem_union_right _ (mem_image.mpr ⟨(p, i), mem_product.mpr
      ⟨hpS, mem_range.mpr (by omega)⟩, (hterm i).trans hval.symm⟩)
  have hall : n.primeFactors ⊆ insert 2 (P ∪ S) := by
    intro q hq
    by_cases he : q = 2
    · simp [he]
    by_cases hs : q ∈ S
    · exact mem_insert_of_mem (mem_union_right _ hs)
    · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hq, he, hs⟩))
  have hcT : T.card ≤ K * (max L z + 1) := calc
    T.card ≤ (S ×ˢ range (max L z + 1)).card := card_image_le
    _ = S.card * (max L z + 1) := by rw [card_product, card_range]
    _ ≤ K * (max L z + 1) := Nat.mul_le_mul_right _ hK
  have hcard : n.primeFactors.card ≤ M + K * (max L z + 1) + K + 1 := by
    have hcP := (card_le_card hcover).trans (card_union_le _ _)
    rw [card_range] at hcP
    have := card_le_card hall
    have := card_insert_le 2 (P ∪ S)
    have := card_union_le P S
    omega
  exact le_sup (f := padicValNat 2) (hf.mem_toFinset.mpr
    (Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hcard) ⟨hn, rfl⟩))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1
