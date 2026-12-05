import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2

/-! Let M be the complementary product in the parent. Its prime factors that
also divide 2^M+1 can be restored in increasing order. At each stage the next
prime already divides the binary sum for the current partial product. A
uniform bound on the starting product and an exponent bound at each *fixed*
marked prime suffice, since every marked prime is repeated in n. The two
bounds concern the smaller seed 2^M+1 throughout. We use the unitary divisor formula
stated by M. V. Subbarao and L. J. Warren. For related deletion and extension
of prime divisors in Lucas sequences see Lawrence Somer’s deletion theorem and
Theorems 12 and 15 of Chris Smyth’s The Terms in Lucas Sequences Divisible by
Their Indices. A shared-prime
square consequence also appears in event PR 52513. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1

open Finset

/-- The exponent left to restore is odd and coprime to p−1. The negative of
the current power of two therefore already equals one modulo p. -/
theorem descend_seed {p u t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ht : Odd t) (hc : t.Coprime (p-1)) (hd : p ∣ 2^(u*t)+1) : p ∣ 2^u+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have bad : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using h)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp bad)
  let z := -((2 : ZMod p)^u)
  have hz : z ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ htwo)
  have ht' : z^t = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h
    change (-((2 : ZMod p)^u))^t = 1
    rw [ht.neg_pow, ← pow_mul]
    linear_combination -h
  have h1 := orderOf_dvd_of_pow_eq_one ht'
  have h2 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hdvd := Nat.dvd_gcd h1 h2
  rw [hc.gcd_eq_one] at hdvd
  have he := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdvd)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change -((2 : ZMod p)^u) = 1 at he
  linear_combination -he

/-- At a marked prime the valuation of the binary sum exceeds even the full
valuation of the exponent. -/
theorem lift_full_power {p m : ℕ} (hp : p.Prime) (ho : Odd p) (hd : p ∣ 2^m+1) :
    m.factorization p < (2^m+1).factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  let v := m.factorization p
  let b := ordCompl[p] m
  have hm : b*p^v = m := by simpa [b,v,mul_comm] using Nat.ordProj_mul_ordCompl_eq_self m p
  have hp2 : p ≠ 2 := by obtain ⟨s,hs⟩ := ho; omega
  have hc : p.Coprime (p-1) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by have := hp.two_le; omega) (by have := hp.two_le; omega))
  have early := descend_seed hp hp2 (ho.pow (n:=v)) (hc.pow_left v) (hm ▸ hd)
  have unit : ¬ p ∣ 2^b := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have h := padicValNat.pow_add_pow ho early unit (ho.pow (n:=v))
  have hpos := hp.factorization_pos_of_dvd (by positivity : 2^b+1 ≠ 0) early
  rw [one_pow, ← pow_mul, hm, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    ← Nat.factorization_def _ hp, Nat.factorization_pow_self hp] at h
  change v < (2^m+1).factorization p
  omega

/-- Exactly the unmarked maximal prime powers survive cancellation against
the smaller binary sum. -/
theorem unmarked_quotient {m : ℕ} (hm : 0 < m) :
    let P := m.primeFactors.filter (fun p => p ∣ 2^m+1)
    (∏ p ∈ m.primeFactors \ P, p^m.factorization p) = m / Nat.gcd m (2^m+1) := by
  let N := 2^m+1
  let P := m.primeFactors.filter (fun p => p ∣ N)
  let K := ∏ p ∈ m.primeFactors \ P, p^m.factorization p
  let J := ∏ p ∈ P, p^m.factorization p
  change K = m / Nat.gcd m N
  have hn : 0 < N := Nat.succ_pos _
  have hsplit : K*J = m :=
    (prod_sdiff (filter_subset _ _)).trans (Nat.prod_primeFactors_pow_factorization hm.ne').symm
  have hcop : K.Coprime N := by
    by_contra bad
    obtain ⟨p,hp,hpK,hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    obtain ⟨r,hr,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun r => r^m.factorization r)).mp hpK
    obtain ⟨hrm,hrP⟩ := mem_sdiff.mp hr
    have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hrm)).mp (hp.dvd_of_dvd_pow hd)
    exact hrP (mem_filter.mpr ⟨hrm, heq ▸ hpN⟩)
  have hsub : P ⊆ N.primeFactors := fun p h => (Nat.mem_primeFactors_of_ne_zero hn.ne').mpr
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  have hdiv : J ∣ N := by
    calc
      J ∣ ∏ p ∈ P, p ^ N.factorization p := by
        apply prod_dvd_prod_of_dvd
        intro p h
        have hp := Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
        have hd := (mem_filter.mp h).2
        have ho := ((even_two.pow_of_ne_zero hm.ne').add_odd odd_one).of_dvd_nat hd
        exact pow_dvd_pow p (lift_full_power hp ho hd).le
      _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        prod_dvd_prod_of_subset _ _ _ hsub
      _ = N := (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hg : Nat.gcd m N = J := by
    rw [← hsplit, hcop.gcd_mul_left_cancel J, Nat.gcd_eq_left hdiv]
  have hJ : 0 < J := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  rw [hg, ← hsplit, Nat.mul_div_cancel _ hJ]

/-- In particular, every shared odd prime is repeated in the binary sum. -/
theorem square_in_seed {p m : ℕ} (hm : 0 < m) (hp : p.Prime) (ho : Odd p)
    (hpm : p ∣ m) (hd : p ∣ 2^m+1) : p^2 ∣ 2^m+1 := by
  have low := hp.factorization_pos_of_dvd hm.ne' hpm
  have high := lift_full_power hp ho hd
  exact (hp.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega)

/-- Recover a finite collection of marked powers with just a pointwise
exponent bound. The maximum exponent is taken only after bounding the next prime. -/
theorem restoring_bound (E : ℕ → ℕ) (h C : ℕ) :
    ∃ B : ℕ, ∀ (T : Finset ℕ) (v : ℕ → ℕ) (u : ℕ),
      T.card ≤ h → u ≤ C → (∀ p ∈ T, p.Prime ∧ Odd p) →
      (∀ p ∈ T, v p ≤ E p) →
      (∀ p ∈ T, p ∣ 2^(u * ∏ r ∈ T, r^(v r))+1) →
      u * (∏ r ∈ T, r^(v r)) ≤ B := by
  induction h generalizing C with
  | zero =>
    refine ⟨C, ?_⟩
    intro T v u hT hu _ _ _
    have ht : T = ∅ := card_eq_zero.mp (by omega)
    simpa [ht] using hu
  | succ h ih =>
    let cap := (range (2^C+2)).sup (fun j => j^(E j))
    obtain ⟨B,hB⟩ := ih (C*cap)
    refine ⟨max C B, ?_⟩
    intro T v u hT hu primes exps seeds
    by_cases hn : T.Nonempty
    · let p := T.min' hn
      have hpt : p ∈ T := min'_mem _ hn
      obtain ⟨hp,ho⟩ := primes p hpt
      let t := ∏ r ∈ T, r^(v r)
      have htodd : Odd t := prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
        (fun r hr => (primes r hr).2.pow)
      have hcop : t.Coprime (p-1) := by
        by_contra bad
        obtain ⟨q,hq,hqt,hqsmall⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        obtain ⟨r,hr,hdiv⟩ := (hq.prime.dvd_finsetProd_iff (fun r => r^(v r))).mp hqt
        have heq := (Nat.prime_dvd_prime_iff_eq hq (primes r hr).1).mp (hq.dvd_of_dvd_pow hdiv)
        have hmin : p ≤ r := min'_le _ r hr
        have hpbound := hp.two_le
        have hsmall := Nat.le_of_dvd (show 0<p-1 by omega) hqsmall
        omega
      have hd := descend_seed hp (by obtain ⟨s,hs⟩ := ho; omega) htodd hcop (seeds p hpt)
      have hlo : p ≤ 2^C+1 := (Nat.le_of_dvd (by positivity) hd).trans
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hu) 1)
      have hcap : p^(v p) ≤ cap := (Nat.pow_le_pow_right hp.pos (exps p hpt)).trans
        (le_sup (f:=fun j => j^(E j)) (mem_range.mpr (by omega : p < 2^C+2)))
      let U := T.erase p
      have hu' : u*p^(v p) ≤ C*cap := Nat.mul_le_mul hu hcap
      have heq : (u*p^(v p))*(∏ r ∈ U, r^(v r)) = u*t := by
        rw [mul_assoc, mul_prod_erase _ (fun r => r^(v r)) hpt]
      have hU : U.card ≤ h := by
        change (T.erase p).card ≤ h
        rw [card_erase_of_mem hpt]
        omega
      have hnext := hB U v (u*p^(v p)) hU hu'
        (fun r hr => primes r (mem_of_mem_erase hr)) (fun r hr => exps r (mem_of_mem_erase hr))
        (fun r hr => heq ▸ seeds r (mem_of_mem_erase hr))
      rw [heq] at hnext
      exact hnext.trans (le_max_right _ _)
    · have he := not_nonempty_iff_eq_empty.mp hn
      simpa [he] using hu.trans (le_max_left C B)

private theorem residue_one (p : ℕ) (h₀ : p%3≠0) (h₂ : p%3≠2) : p%3=1 := by omega

/-- The base of the reconstruction is bounded uniformly. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    let a:=padicValNat 2 n
    let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
    M / Nat.gcd M (2^M+1) ≤ A

/-- At each fixed marked prime of residue one, the exponent is bounded. -/
def H2 : Prop :=
  ∀ t : ℕ, t.Prime → t%3=1 → ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    let a:=padicValNat 2 n
    let G:=a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
    let M := ∏ p ∈ a.primeFactors \ G, p ^ a.factorization p
    let P := M.primeFactors.filter (fun p => p ∣ 2^M+1)
    t ∈ P → M.factorization t ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2.H2 := by
  classical
  rintro ⟨C,hbase⟩ hlocal
  let E : ℕ → ℕ := fun t => if ht : t.Prime ∧ t%3=1 then (hlocal t ht.1 ht.2).choose else 0
  obtain ⟨B,hB⟩ := restoring_bound E 274177 C
  refine ⟨B, ?_⟩
  intro n hn ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
  let a := padicValNat 2 n
  let G := a.primeFactors.filter (fun p => p%3=2 ∧ p∣2^a+1)
  let M := ∏ p ∈ a.primeFactors \ G, p^a.factorization p
  let P := M.primeFactors.filter (fun p => p∣2^M+1)
  let K := ∏ p ∈ M.primeFactors \ P, p^M.factorization p
  change M ≤ B
  have ha : 0 < a := by change padicValNat 2 n % 128 = 64 at dy; dsimp [a]; omega
  have hM : 0 < M := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _
  have haEq : a = M * ∏ p ∈ G, p^a.factorization p :=
    (Nat.prod_primeFactors_pow_factorization ha.ne').trans (prod_sdiff (filter_subset _ _)).symm
  have oddG : Odd (∏ p ∈ G, p^a.factorization p) := prod_induction _ Odd
    (fun _ _ => Odd.mul) odd_one (fun p hp =>
      (((even_two.pow_of_ne_zero ha.ne').add_odd odd_one).of_dvd_nat (mem_filter.mp hp).2.2).pow)
  have hsmall : 2^M+1 ∣ 2^a+1 := by
    conv_rhs => rw [haEq, pow_mul]
    simpa only [one_pow] using oddG.nat_add_dvd_pow_add_pow (2^M) 1
  have hsource (p : ℕ) (hpm : p ∈ M.primeFactors) : p ∈ a.primeFactors \ G := by
    have hp := Nat.prime_of_mem_primeFactors hpm
    obtain ⟨r,hr,hd⟩ := (hp.prime.dvd_finsetProd_iff (fun r => r^a.factorization r)).mp
      (show p ∣ M from Nat.dvd_of_mem_primeFactors hpm)
    have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hr).1)).mp
      (hp.dvd_of_dvd_pow hd)
    simpa only [he] using hr
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat ha
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2n,hn.2.ne'⟩
  have hbinary : 2^a+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [Nat.factorization_def _ Nat.prime_two, a, add_comm] using
      dvd_prod_of_mem (fun q => 1+q^n.factorization q) htwo
  have hthree : ¬ 3 ∣ 2^a+1 := by
    intro bad
    have heven : Even a := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr bad
    push_cast at hz
    rw [show (2 : ZMod 3) = -1 by decide, heven.neg_one_pow] at hz
    exact (by decide : (1:ZMod 3)+1 ≠ 0) hz
  have marked (p : ℕ) (h : p ∈ P) : p.Prime ∧ Odd p ∧ p%3=1 ∧ p∈S := by
    obtain ⟨hpm,hd⟩ : p ∈ M.primeFactors ∧ p ∣ 2^M+1 := mem_filter.mp h
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hseed := hd.trans hsmall
    have ho := ((even_two.pow_of_ne_zero ha.ne').add_odd odd_one).of_dvd_nat hseed
    have hp2 : p ≠ 2 := fun he => (by decide : ¬ Odd 2) (he ▸ ho)
    have hres : p%3≠2 := by
      intro he
      obtain ⟨hpa, notG⟩ := mem_sdiff.mp (hsource p hpm)
      exact notG (mem_filter.mpr ⟨hpa,he,hseed⟩)
    have hnonzero : p%3≠0 := by
      intro he
      have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero he
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3
      exact hthree (heq ▸ hseed)
    have hsq := (square_in_seed hM hp ho (Nat.dvd_of_mem_primeFactors hpm) hd).trans (hsmall.trans hbinary)
    have hpn : p^2 ∣ n := (Nat.coprime_two_right.mpr ho).pow_left 2 |>.dvd_of_dvd_mul_left hsq
    exact ⟨hp, ho, residue_one p hnonzero hres, (hs p).mpr ⟨hp,hp2,hpn⟩⟩
  have hsize : S.card ≤ 274177 := by
    rcases anchor with h|h
    · exact (Nat.le_add_right S.card 3).trans (size 274177 h).2
    · exact ((Nat.le_add_right S.card 3).trans (size 137089 h).2).trans (by decide)
  have hcount : P.card ≤ 274177 := (card_le_card (fun p hp => (marked p hp).2.2.2)).trans hsize
  have hK : K ≤ C := (unmarked_quotient hM).le.trans
    (hbase n hn ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor)
  have hMeq : K*(∏ p ∈ P, p^M.factorization p) = M :=
    (prod_sdiff (filter_subset _ _)).trans (Nat.prod_primeFactors_pow_factorization hM.ne').symm
  have hexp (p : ℕ) (hp : p ∈ P) : M.factorization p ≤ E p := by
    obtain ⟨prime,_,residue,_⟩ := marked p hp
    have h := (hlocal p prime residue).choose_spec n hn ns S hs size adm h4 h3 h5 h7 h19
      res h16 h32 h31 gap h223 dy anchor hp
    simpa only [E, dif_pos (show p.Prime ∧ p%3=1 from ⟨prime,residue⟩)] using h
  have hbound := hB P (fun p => M.factorization p) K hcount hK
    (fun p hp => ⟨(marked p hp).1,(marked p hp).2.1⟩) hexp
    (fun p hp => by rw [hMeq]; exact (mem_filter.mp hp).2)
  simpa only [hMeq] using hbound

/-- A bound on M supplies both children, including a bound on the unmarked
product when the marked set is empty. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2.H2) :
    H1 ∧ H2 := by
  obtain ⟨A, hA⟩ := h
  constructor
  · refine ⟨A, ?_⟩
    intro n hn ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
    exact (Nat.div_le_self _ _).trans
      (hA n hn ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor)
  · intro t ht _
    refine ⟨A, ?_⟩
    intro n hn ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor
    dsimp only
    intro _
    rw [Nat.factorization_def _ ht]
    exact (Nat.padicValNat_le_self _).trans
      (hA n hn ns S hs size adm h4 h3 h5 h7 h19 res h16 h32 h31 gap h223 dy anchor)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R2_H2_R1
