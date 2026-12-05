import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1

/-! A finite inequality for simple-prime successors separates the cardinality
question from the exponent bound. At eight repeated primes its sharp case
requires one of seven explicit bases. Each has a forbidden prime divisor in its
fourth-power successor. The final bound uses Subbarao and Warren's finiteness at
fixed total rank, as formalized by @adammcarter. The finite inequality and
its rational path bounds are described in desk note 280630. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1


private theorem simple_div {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p+1)) ∣ 2*n := by
  have full := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  rw [←full]
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have eq : (∏ p∈P, (p+1)) = ∏ p∈P, (1+p^n.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2.2,pow_one,add_comm]
  rw [eq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private theorem fourth {s e : ℕ} (he : e%8=4) : s^4+1 ∣ s^e+1 := by
  let t := 2*(e/8)+1
  have eq : e=4*t := by dsimp [t]; omega
  have ho : Odd t := ⟨e/8,rfl⟩
  rw [eq,pow_mul]
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (s^4) 1

private theorem bad_factor {s : ℕ}
    (hs : s∈({6841,10321,15391,17839,22531,30781,35311} : Finset ℕ)) :
    ∃ p ∈ ({17,89,113,337,353,881} : Finset ℕ), p∣s^4+1 := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with h|h|h|h|h|h|h <;> subst s
  · exact ⟨89, by decide, by decide⟩
  · exact ⟨17, by decide, by decide⟩
  · exact ⟨337, by decide, by decide⟩
  · exact ⟨881, by decide, by decide⟩
  · exact ⟨113, by decide, by decide⟩
  · exact ⟨353, by decide, by decide⟩
  · exact ⟨17, by decide, by decide⟩

private theorem no_fourth {n s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mem : s∈n.primeFactors)
    (hs : s∈({6841,10321,15391,17839,22531,30781,35311} : Finset ℕ))
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    n.factorization s % 8 ≠ 4 := by
  intro he
  obtain ⟨p,hp,hdiv⟩ := bad_factor hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  have facts : p.Prime ∧ p<1899 ∧ p≠2 := by
    rcases hp with h|h|h|h|h|h <;> rw [h] <;> norm_num
  obtain ⟨pp,lt,h2⟩ := facts
  have dv : 1+s^n.factorization s ∣ 2*n := by
    rw [←(sum_udiv_of_isUnitaryPerfect hn).2,sum_udiv_eq_prod hn.2.ne']
    exact Finset.dvd_prod_of_mem _ mem
  rw [add_comm 1] at dv
  have pd := pp.dvd_mul.mp ((hdiv.trans (fourth he)).trans dv)
  have pn := pd.resolve_left (fun d => h2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d))
  have in_list := small p pp pn lt
  clear * - hp in_list
  omega

private theorem rank_bound (k : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card ≤ k → padicValNat 2 n ≤ A := by
  have finite := (Set.finite_Iic k).biUnion fun j _ => finite_card_primeFactors j
  obtain ⟨A,hA⟩ := (finite.image (fun n : ℕ => padicValNat 2 n)).bddAbove
  refine ⟨A,fun n hn hc => hA ?_⟩
  exact ⟨n,Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,hc,hn,rfl⟩,rfl⟩

private theorem total_rank {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {S : Finset ℕ}
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    n.primeFactors.card ≤ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card
      + S.card + 1 := by
  let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
  have sub : n.primeFactors ⊆ insert 2 (P∪S) := by
    intro p hp
    by_cases two : p=2
    · simp [two]
    have pp := Nat.prime_of_mem_primeFactors hp
    have e := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_cases one : n.factorization p=1
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,two,one⟩))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hS p).mpr
        ⟨pp,two,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩))
  have u := Finset.card_union_le P S
  have i := Finset.card_insert_le 2 (P∪S)
  have t := Finset.card_le_card sub
  change _ ≤ P.card+S.card+1
  omega

/-- A numerical inequality on unitary-abundant integers. Only the combined
successors of the simple odd primes need to divide twice the integer. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → S.Nonempty →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    48 ≤ padicValNat 2 n →
    (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p+1)) ∣ 2*n →
    2*n ≤ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) →
    S.card ≤ 7 ∨ (S.card = 8 ∧ ∃ s ∈ S, s ∈ ({6841,10321,15391,17839,22531,30781,35311} : Finset ℕ) ∧
      n.factorization (2*s-1) = 1 ∧ n.factorization (4*s-3) = 1 ∧ n.factorization (8*s-1) = 1)

/-- A bound for the number of simple odd primes when at most seven repeat. -/
def H2 : Prop :=
  ∀ r : Fin 280000, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r.val ∧ r.val ∣ p^n.factorization p+1 ∧
      ¬ r.val ∣ n.factorization p ∧ p ≡ (p%r.val)^r.val [MOD r.val^2]) →
    S.card ≤ 7 → (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ B

/-- A bound for the number of simple odd primes in the seven possible
rank-eight families, with an entire congruence class of exponents excluded. -/
def H3 : Prop :=
  ∀ r : Fin 280000, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    (¬r.val ∣ 2^(padicValNat 2 n)+1) →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r.val ∧ r.val ∣ p^n.factorization p+1 ∧
      ¬ r.val ∣ n.factorization p ∧ p ≡ (p%r.val)^r.val [MOD r.val^2]) →
    S.card = 8 → (∃ s ∈ S, s ∈ ({6841,10321,15391,17839,22531,30781,35311} : Finset ℕ) ∧
      n.factorization (2*s-1) = 1 ∧ n.factorization (4*s-3) = 1 ∧
      n.factorization (8*s-1) = 1 ∧ n.factorization s % 8 ≠ 4) →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ B


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1.H1 := by
  intro ht hlow hhigh r
  obtain ⟨B,lo⟩ := hlow r
  obtain ⟨C,hi⟩ := hhigh r
  obtain ⟨A,hA⟩ := rank_bound (max B C + 9)
  refine ⟨A,?_⟩
  intro n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno hex
  have eq := (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have cases := ht n hn.2 S hS ⟨r.val,hrS⟩ hsep hupper h3 h5 h7 h19 h31 h223 h991 h1783 hsmall ha48
    (simple_div hn) eq.ge
  apply hA n hn
  have allr := total_rank hn hS
  rcases cases with low|⟨eight,s,hs,seven,first,second,other⟩
  · have bd := lo n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno hex low
    exact allr.trans (Nat.succ_le_succ (Nat.add_le_add (bd.trans (le_max_left B C))
      (low.trans (by decide : 7≤8))))
  · obtain ⟨pp,_,sq⟩ := (hS s).mp hs
    have mem := Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self s (by decide : 2≠0)).trans sq,hn.2.ne'⟩
    have bd := hi n hn hns S hS hsep hupper ha4 h3 h5 h7 h19 hall ha16 h64 h31 hsmall h223 h991 h1783 ha48 hlower hcard hrS hno hex eight ⟨s,hs,seven,first,second,other,no_fourth hn mem seven hsmall⟩
    exact allr.trans (Nat.succ_le_succ (Nat.add_le_add (bd.trans (le_max_right B C)) eight.le))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1
