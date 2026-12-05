import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3

/-!
For a prime factor `p` counted by the target, the unitary divisor product gives
`p + 1 ∣ 2 * n`. Thus if `(p + 1) / 2` is prime, it divides `n` and is again
one modulo three. Descending while this prime has exponent one places each
counted prime on a chain determined by its starting prime and its link index.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1

-- A chain starts at p when its half-successor is composite or occurs
-- with multiplicity at least two in n.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)).filter
      (fun p => ¬ ((p + 1) / 2).Prime ∨ 2 ≤ n.factorization ((p + 1) / 2))).card ≤ B

-- Bound the number of successive links b, 2b - 1, 4b - 3, ... whose
-- terms all occur to exponent one and lie in the residue class.
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ b k : ℕ, 1 < b →
    (∀ i ≤ k, n.factorization (2 ^ i * (b - 1) + 1) = 1 ∧
      (2 ^ i * (b - 1) + 1) % 3 = 1) → k ≤ L

lemma descend_to_start (S T : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (step : ∀ p ∈ S, p ∉ T → ∃ q ∈ S, q < p ∧ p = 2 * (q - 1) + 1)
    (p : ℕ) (hp : p ∈ S) :
    ∃ b ∈ T, ∃ k : ℕ, p = 2 ^ k * (b - 1) + 1 ∧
      ∀ i ≤ k, 2 ^ i * (b - 1) + 1 ∈ S := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases ht : p ∈ T
    · have hbase : 2 ^ 0 * (p - 1) + 1 = p := by
        have := hpos p hp
        simp only [pow_zero, one_mul]
        omega
      refine ⟨p, ht, 0, hbase.symm, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa only [this, hbase] using hp
    · obtain ⟨q, hq, hlt, hpq⟩ := step p hp ht
      obtain ⟨b, hb, k, hform, hchain⟩ := ih q hlt hq
      have hnext : p = 2 ^ (k + 1) * (b - 1) + 1 := by
        rw [hpq, hform, Nat.add_sub_cancel, pow_succ]
        ring
      refine ⟨b, hb, k + 1, hnext, ?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact hchain i (by omega)
      · exact hnext ▸ hp

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3.H3 := by
  rintro ⟨B, hB⟩ ⟨L, hL⟩
  refine ⟨B * (L + 1), fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 1)
  let T := S.filter (fun p => ¬ ((p + 1) / 2).Prime ∨ 2 ≤ n.factorization ((p + 1) / 2))
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have step (p : ℕ) (hp : p ∈ S) (ht : p ∉ T) :
      ∃ q ∈ S, q < p ∧ p = 2 * (q - 1) + 1 := by
    obtain ⟨hpn, hp2, he, hr⟩ := Finset.mem_filter.mp hp
    let q := (p + 1) / 2
    have hreg : ¬ (¬ q.Prime ∨ 2 ≤ n.factorization q) :=
      fun h => ht (Finset.mem_filter.mpr ⟨hp, h⟩)
    push Not at hreg
    obtain ⟨hqp, hqe⟩ := hreg
    obtain ⟨j, hj⟩ := (hprime p hp).odd_of_ne_two hp2
    have hpq : p + 1 = 2 * q := by dsimp [q]; omega
    have hd : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact Finset.dvd_prod_of_mem _ hpn
    rw [he, pow_one, add_comm, hpq] at hd
    have hqd : q ∣ n := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
    have hqn := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hn.2.ne'⟩
    have hne : n.factorization q ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hqn)
    have hqgt := hqp.one_lt
    have hqr : q % 3 = 1 := by omega
    exact ⟨q, Finset.mem_filter.mpr ⟨hqn, by omega, by omega, hqr⟩, by omega, by omega⟩
  let pairs := T ×ˢ Finset.range (L + 1)
  let term := fun t : ℕ × ℕ => 2 ^ t.2 * (t.1 - 1) + 1
  have hcover : S ⊆ pairs.image term := by
    intro p hp
    obtain ⟨b, hb, k, hform, hchain⟩ :=
      descend_to_start S T (fun q hq => (hprime q hq).pos) step p hp
    have hbgt := (hprime b (Finset.mem_filter.mp hb).1).one_lt
    have hk := hL n hn b k hbgt fun i hi => (Finset.mem_filter.mp (hchain i hi)).2.2
    exact Finset.mem_image.mpr ⟨(b, k),
      Finset.mem_product.mpr ⟨hb, Finset.mem_range.mpr (by omega)⟩, hform.symm⟩
  calc
    S.card ≤ (pairs.image term).card := Finset.card_le_card hcover
    _ ≤ pairs.card := Finset.card_image_le
    _ = T.card * (L + 1) := by simp [pairs]
    _ ≤ B * (L + 1) := Nat.mul_le_mul_right _ (hB n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1
