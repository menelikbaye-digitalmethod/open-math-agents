import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3

/-!
For a fixed p use only prime divisors of the nested numbers
(2^64)^(p^j)+1. Each level adds a prime. At most 518 of the resulting
primes are repeated in n. If a remaining prime r sends an odd divisor
q of r+1 to a simple component, uniqueness of that component permits
only one such r for each q. The two estimates concern small simple
divisors and the number of times a repeated divisor can be used.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3 (odd_add_dvd quotient_valuation shared_factors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup)

/-- Every simple tower prime has an odd divisor of its successor that
is either bounded in terms of p or repeated in n. -/
def H1 : Prop :=
  ∀ p : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    p ∈ (padicValNat 2 n / 64).primeFactors → p ∣ 2^(padicValNat 2 n)+1 → p%3=1 →
    ∀ j : ℕ, p^j ∣ padicValNat 2 n / 64 →
      ∀ r ∈ (((2^64 : ℕ)^(p^j)+1).primeFactors \ S),
        ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ r+1 ∧ (q ≤ B ∨ q ∈ S)

/-- Bound how many simple tower primes can supply the same repeated
prime divisor through their successors. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    p ∈ (padicValNat 2 n / 64).primeFactors → p ∣ 2^(padicValNat 2 n)+1 → p%3=1 →
    ∀ j : ℕ, p^j ∣ padicValNat 2 n / 64 → ∀ q ∈ S,
      ((((2^64 : ℕ)^(p^j)+1).primeFactors \ S).filter (fun r => q ∣ r+1)).card ≤ C

-- The size and lifting arguments adapt the 65536-base proof by proxical.
lemma linear_le_power {x k : ℕ} (hx : 3 ≤ x) (hk : 2 ≤ k) :
    (x + 1) * k ≤ x ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    calc
      (x + 1) * 2 ≤ x * 3 := by omega
      _ ≤ x ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_left x hx
  | succ k hk ih =>
    have step := Nat.mul_le_mul_left k hx
    calc
      (x + 1) * (k + 1) ≤ (x + 1) * (k * x) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = ((x + 1) * k) * x := (Nat.mul_assoc ..).symm
      _ ≤ x ^ (k + 1) := by simpa only [pow_succ] using Nat.mul_le_mul_right x ih

/-- If every prime of the quotient also divided x + 1, odd-prime lifting
would make the whole quotient divide r. Its size rules this out. -/
theorem fresh_prime {x r : ℕ} (hx : 3 ≤ x) (heven : Even x) (hr : r.Prime)
    (hodd : Odd r) : ∃ q : ℕ, q.Prime ∧ q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1 := by
  obtain ⟨Q, hQ⟩ : x + 1 ∣ x ^ r + 1 := by
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow x 1
  have large : r < Q := by
    by_contra! h
    have upper := Nat.mul_le_mul_left (x + 1) h
    rw [← hQ] at upper
    have lower := linear_le_power hx hr.two_le
    omega
  have hQ0 : Q ≠ 0 := by omega
  by_contra! hold
  have divides : Q ∣ r := by
    apply (Nat.factorization_le_iff_dvd hQ0 hr.ne_zero).mp
    intro q
    by_cases hp : q.Prime
    · by_cases hd : q ∣ Q
      · have htop : q ∣ x ^ r + 1 := hQ ▸ dvd_mul_of_dvd_right hd _
        have hbase := hold q hp htop
        have hq2 : q ≠ 2 := by
          rintro rfl
          obtain ⟨v, hv⟩ := heven
          omega
        have hv := quotient_valuation hp (hp.odd_of_ne_two hq2) hodd hbase hQ.symm
        simpa only [Nat.factorization_def _ hp, hv] using (le_refl (padicValNat q r))
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact large.not_ge (Nat.le_of_dvd hr.pos divides)

lemma tower_card {p : ℕ} (hp : p.Prime) (ho : Odd p) (j : ℕ) :
    j ≤ (((2^64 : ℕ)^(p^j)+1).primeFactors).card := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    let x := (2^64 : ℕ)^(p^i)
    have hpow : p^i ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hx : 3 ≤ x := (by decide : 3 ≤ (2:ℕ)^64).trans (Nat.le_self_pow hpow _)
    have he : Even x := (show Even ((2:ℕ)^64) from ⟨2^63, by decide⟩).pow_of_ne_zero hpow
    obtain ⟨r,hr,hd,hold⟩ := fresh_prime hx he hp ho
    have hsub := Nat.primeFactors_mono (odd_add_dvd (x := x) ho) (by positivity)
    have hstrict : (x+1).primeFactors ⊂ (x^p+1).primeFactors := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun eq => hold ?_⟩
      have hm := Nat.mem_primeFactors.mpr ⟨hr,hd,by positivity⟩
      rw [← eq] at hm
      exact Nat.dvd_of_mem_primeFactors hm
    rw [pow_succ p, pow_mul]
    exact Nat.succ_le_of_lt (ih.trans_lt (Finset.card_lt_card hstrict))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3.H3 := by
  classical
  intro h₁ h₂ p
  obtain ⟨B,hB⟩ := h₁ p
  obtain ⟨C,hC⟩ := h₂ p
  refine ⟨B+1 + 518*C + 518, ?_⟩
  intro n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid fixed pm hit modP
  let a := padicValNat 2 n
  let t := a/64
  let j := t.factorization p
  let F := (2^64 : ℕ)^(p^j)+1
  let T := F.primeFactors \ S
  let U := (Finset.range (B+1)).filter (fun q => q.Prime ∧ q ≠ 2 ∧ q ∉ S)
  let fiber (q : ℕ) := T.filter (fun r => q ∣ r+1)
  obtain ⟨hp,pt,_⟩ := Nat.mem_primeFactors.mp pm
  have pk : p^j ∣ t := by
    dsimp [j]
    rw [Nat.factorization_def t hp]
    exact pow_padicValNat_dvd
  have cover := hB n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid
    fixed pm hit modP j pk
  have many := hC n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid
    fixed pm hit modP j pk
  have cap := (shared_factors hn mem size upper h5 mid fixed).1
  have eqA : a = 64*t := by dsimp [a,t]; omega
  have oddT : Odd t := ⟨a/128, by dsimp [a,t]; omega⟩
  have oddP := Odd.of_dvd_nat oddT pt
  obtain ⟨u,hu⟩ := pk
  have oddU : Odd u := Odd.of_dvd_nat oddT (hu ▸ dvd_mul_left _ _)
  have divides : F ∣ 2^a+1 := by
    have heq : 2^a = ((2^64 : ℕ)^(p^j))^u := by
      rw [← pow_mul, ← pow_mul, eqA, hu]
    rw [heq]
    exact odd_add_dvd oddU
  obtain ⟨_,_,K,K',P,hP,hK,_,balance,_⟩ := core_setup hn mem size upper
    (dvd_of_one_le_padicValNat (by omega))
  obtain ⟨_,seed,unique,_,_,_,_,_⟩ := facts hP hK balance
  have simple (r) (hr : r ∈ T) : r ∈ P := by
    obtain ⟨hm,miss⟩ := Finset.mem_sdiff.mp hr
    have rd := (Nat.dvd_of_mem_primeFactors hm).trans divides
    have ne : r ≠ 2 := by
      rintro rfl
      have apos : a ≠ 0 := by dsimp [a]; omega
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 apos)).mp rd)
    exact seed r (Nat.prime_of_mem_primeFactors hm) ne miss rd
  have single (q) (hq : q ∈ U) : (fiber q).card ≤ 1 := by
    obtain ⟨_,qp,qo,miss⟩ := Finset.mem_filter.mp hq
    apply Finset.card_le_one.mpr
    intro r hr s hs'
    obtain ⟨rm,rd⟩ := Finset.mem_filter.mp hr
    obtain ⟨sm,sd⟩ := Finset.mem_filter.mp hs'
    exact unique q qp qo miss r (simple r rm) s (simple s sm) rd sd
  have sub : T ⊆ U.biUnion fiber ∪ S.biUnion fiber := by
    intro r hr
    obtain ⟨q,qp,qo,qd,whereq⟩ := cover r hr
    have hf : r ∈ fiber q := Finset.mem_filter.mpr ⟨hr,qd⟩
    by_cases rep : q ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,rep,hf⟩)
    · have qb : q ≤ B := whereq.resolve_right rep
      have qu : q ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),qp,qo,rep⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,qu,hf⟩)
  have ub : U.card ≤ B+1 := by
    simpa [U] using (Finset.card_filter_le (s := Finset.range (B+1))
      (p := fun q => q.Prime ∧ q ≠ 2 ∧ q ∉ S))
  have ts : T.card ≤ B+1 + 518*C := calc
    T.card ≤ (U.biUnion fiber ∪ S.biUnion fiber).card := Finset.card_le_card sub
    _ ≤ (U.biUnion fiber).card + (S.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ U.card*1 + S.card*C := Nat.add_le_add
      (Finset.card_biUnion_le_card_mul U fiber 1 single)
      (Finset.card_biUnion_le_card_mul S fiber C many)
    _ ≤ B+1 + 518*C := by simpa using Nat.add_le_add ub (Nat.mul_le_mul_right C cap)
  have inter : (F.primeFactors ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  have split := Finset.card_sdiff_add_card_inter F.primeFactors S
  have levels : j ≤ F.primeFactors.card := tower_card hp oddP j
  change j ≤ _
  change T.card + _ = _ at split
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3_H3_R1
