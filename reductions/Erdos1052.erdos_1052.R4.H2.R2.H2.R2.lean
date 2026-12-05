import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2

/-!
For an odd prime p, the product formula expresses its exponent in n as the sum
of its exponents in the factors q^e + 1. At each factor divisible by p,
lifting the exponent gives v_p(q^e + 1) = v_p(q^(p-1) - 1) + v_p(e).
Consequently the three sets counted below cover exactly the repeated odd primes.
-/
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

open Finset

/-- Count odd primes dividing the shifts of at least two distinct components. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧
      2 ≤ (n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)).card)).card ≤ A

/-- Count odd primes dividing both a shift and the exponent of that component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 ∧ p ∣ n.factorization q)).card ≤ B

/-- Count odd primes satisfying the base-q Wieferich congruence at a contributing shift. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧
      ∃ q ∈ n.primeFactors, p ∣ q ^ n.factorization q + 1 ∧ p ^ 2 ∣ q ^ (p - 1) - 1)).card ≤ C

lemma coprime_of_dvd_shift {p q e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (hs : p ∣ q ^ e + 1) : Nat.Coprime q p := by
  apply (hp.coprime_iff_not_dvd.mpr _).symm
  intro h
  exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow h he)).mpr hs)

lemma valuation_of_shift {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : 1 < q) (he : e ≠ 0) (hs : p ∣ q ^ e + 1) :
    (q ^ e + 1).factorization p =
      (q ^ (p - 1) - 1).factorization p + e.factorization p := by
  have hodd := hp.odd_of_ne_two hp2
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hcop := coprime_of_dvd_shift hp he hs
  have hbase : ¬ p ∣ q ^ e := fun h => hp.coprime_iff_not_dvd.mp hcop.symm (hp.dvd_of_dvd_pow h)
  have hflt : p ∣ q ^ (p - 1) - 1 :=
    Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp hcop)
  have hlt : 1 < q ^ (p - 1) := one_lt_pow₀ hq hpos.ne'
  -- Apply lifting to q^e and -1. The even exponent p - 1 removes the sign.
  have hA := Int.emultiplicity_pow_sub_pow hp hodd
    (x := (q : ℤ) ^ e) (y := -1)
    (by simpa using (Int.natCast_dvd_natCast.mpr hs))
    (by exact_mod_cast hbase) (p - 1)
  have hEven : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  have hpred : ¬ p ∣ p - 1 := Nat.not_dvd_of_pos_of_lt hpos (by omega)
  rw [hEven.neg_one_pow, sub_neg_eq_add, emultiplicity_eq_zero.mpr hpred, add_zero] at hA
  -- The same power is obtained by raising the Fermat congruence to e.
  have hB := Nat.emultiplicity_pow_sub_pow hp hodd (x := q ^ (p - 1)) (y := 1) hflt
    (fun h => hp.coprime_iff_not_dvd.mp hcop.symm (hp.dvd_of_dvd_pow h)) e
  rw [one_pow] at hB
  have hsame : emultiplicity p (q ^ e + 1) =
      emultiplicity p (q ^ (p - 1) - 1) + emultiplicity p e := by
    rw [← hB, ← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity,
      Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_add, Nat.cast_one,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← pow_mul, Nat.mul_comm (p - 1) e, pow_mul]
    exact hA.symm
  let : Fact p.Prime := ⟨hp⟩
  simp only [Nat.factorization_def _ hp]
  apply ENat.natCast_inj.mp
  rw [Nat.cast_add, padicValNat_eq_emultiplicity (by omega : q ^ e + 1 ≠ 0),
    padicValNat_eq_emultiplicity (by omega : q ^ (p - 1) - 1 ≠ 0),
    padicValNat_eq_emultiplicity he]
  exact hsame

lemma sum_shift_valuations {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization p) =
      n.factorization p := by
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  simp_rw [Nat.add_comm 1] at hbal
  have h2 : ¬ p ∣ 2 := fun h => hp2
    ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
  rw [← Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero (q ^ n.factorization q)),
    hbal, Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add]

lemma repeated_prime_iff {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    let S := n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)
    2 ≤ n.factorization p ↔ 2 ≤ S.card ∨
      ∃ q ∈ S, p ∣ n.factorization q ∨ p ^ 2 ∣ q ^ (p - 1) - 1 := by
  intro S
  let v := fun q : ℕ => (q ^ n.factorization q + 1).factorization p
  have hsum : ∑ q ∈ S, v q = n.factorization p := by
    calc
      ∑ q ∈ S, v q = ∑ q ∈ n.primeFactors, v q :=
        sum_filter_of_ne (fun _ _ => Nat.dvd_of_factorization_pos)
      _ = _ := sum_shift_valuations hn hp hp2
  have hlocal (q : ℕ) (hq : q ∈ S) :
      2 ≤ v q ↔ p ∣ n.factorization q ∨ p ^ 2 ∣ q ^ (p - 1) - 1 := by
    obtain ⟨hqmem, hd⟩ := mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqmem
    have hqe := (hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqmem)).ne'
    have hf : p ∣ q ^ (p - 1) - 1 := Nat.dvd_of_mod_eq_zero
      (Nat.pow_card_sub_one_sub_one_mod_card hp (coprime_of_dvd_shift hp hqe hd))
    have hlt := one_lt_pow₀ hqp.one_lt (Nat.sub_pos_of_lt hp.one_lt).ne'
    have haf := hp.factorization_pos_of_dvd (by omega : q ^ (p - 1) - 1 ≠ 0) hf
    change 2 ≤ (q ^ n.factorization q + 1).factorization p ↔ _
    rw [valuation_of_shift hp hp2 hqp.one_lt hqe hd,
      hp.pow_dvd_iff_le_factorization (by omega : q ^ (p - 1) - 1 ≠ 0)]
    by_cases he : p ∣ n.factorization q
    · have := hp.factorization_pos_of_dvd hqe he
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd he]
      simp [he]
  constructor
  · intro h
    by_cases hcard : 2 ≤ S.card
    · exact Or.inl hcard
    · right
      have hnemp : S.Nonempty := by
        by_contra! h0
        rw [h0, sum_empty] at hsum
        omega
      have hpos := card_pos.mpr hnemp
      obtain ⟨q, hq⟩ := card_eq_one.mp (by omega : S.card = 1)
      have hmem : q ∈ S := hq ▸ mem_singleton_self q
      rw [hq, sum_singleton] at hsum
      exact ⟨q, hmem, (hlocal q hmem).mp (by omega)⟩
  · rintro (hc | ⟨q, hq, he⟩)
    · rw [← hsum]
      apply hc.trans
      rw [card_eq_sum_ones]
      exact sum_le_sum fun q hq => hp.factorization_pos_of_dvd (Nat.succ_ne_zero _)
        (mem_filter.mp hq).2
    · calc
        2 ≤ v q := (hlocal q hq).mpr he
        _ ≤ ∑ i ∈ S, v i := single_le_sum (fun i _ => Nat.zero_le (v i)) hq
        _ = _ := hsum

lemma card_le_three_filters (s : Finset ℕ) (P A B C : ℕ → Prop)
    [DecidablePred P] [DecidablePred A] [DecidablePred B] [DecidablePred C]
    (h : ∀ p ∈ s, P p → A p ∨ B p ∨ C p) :
    (s.filter P).card ≤ (s.filter A).card + (s.filter B).card + (s.filter C).card := by
  have hsub : s.filter P ⊆ (s.filter A ∪ s.filter B) ∪ s.filter C := by
    intro p hp
    obtain ⟨hs, hP⟩ := mem_filter.mp hp
    rcases h p hs hP with ha | hb | hc <;> simp [*]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨A + B + C, fun n hn _ _ _ _ => ?_⟩
  apply le_trans _ (add_le_add (add_le_add (hA n hn) (hB n hn)) (hC n hn))
  apply card_le_three_filters
  rintro p hp ⟨hp2, hrep⟩
  rcases (repeated_prime_iff hn (Nat.prime_of_mem_primeFactors hp) hp2).mp hrep with
    hc | ⟨q, hq, he | hw⟩
  · exact Or.inl ⟨hp2, hc⟩
  · obtain ⟨hqmem, hd⟩ := mem_filter.mp hq
    exact Or.inr (Or.inl ⟨hp2, q, hqmem, hd, he⟩)
  · obtain ⟨hqmem, hd⟩ := mem_filter.mp hq
    exact Or.inr (Or.inr ⟨hp2, q, hqmem, hd, hw⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2
