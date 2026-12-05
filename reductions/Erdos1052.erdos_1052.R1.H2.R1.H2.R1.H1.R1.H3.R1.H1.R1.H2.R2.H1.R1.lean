import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2

/-!
# Prime-power sources for 7933 and 8191

Each prime occurs exactly once in the unitary-divisor product. If both come from
simple primes, the allowed small prime divisors of the successor cofactors give a
finite sieve. A common simple source must be at least 43,406,107,603. For distinct
sources the sieve gives individual cutoffs and explicit exceptions. A repeated
source for 8191 requires a third repeated odd prime. A repeated source for 7933
has exponent indivisible by four and cannot be 3967.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main

private lemma component_dvd {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem _ hp

-- uses note #257259
/-- Two distinct prime-power components cannot both supply a prime of multiplicity one. -/
private lemma same_source {n q p r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hodd : q ≠ 2) (he : n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (sp : q ∣ 1 + p ^ n.factorization p) (sr : q ∣ 1 + r ^ n.factorization r) : p = r := by
  by_contra hne
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hr)
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1 + i ^ n.factorization i) sub
  rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton, prod_eq_two_mul h] at hd
  have hsq : q^2 ∣ 2*n := (by simpa only [pow_two] using Nat.mul_dvd_mul sp sr :
    q^2 ∣ (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r)).trans hd
  have hc : q.Coprime 2 := hq.coprime_iff_not_dvd.mpr fun hq2 =>
    hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
  have := (hq.pow_dvd_iff_le_factorization h.2.ne').mp ((hc.pow_left 2).dvd_of_dvd_mul_left hsq)
  omega

private lemma unique_supplier {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (ho : q ≠ 2) (he : n.factorization q = 1) :
    ∃! p, p ∈ n.primeFactors ∧ q ∣ 1 + p ^ n.factorization p := by
  have hd : q ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have heq := prod_eq_two_mul h
  have hp : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := heq ▸ hd.mul_left 2
  obtain ⟨p, hmem, hsrc⟩ := (hq.prime.dvd_finsetProd_iff _).mp hp
  exact ⟨p, ⟨hmem, hsrc⟩, fun r hr => same_source h hq ho he hr.1 hmem hr.2 hsrc⟩

-- uses note #257265
-- uses note #257270
/-- The product budget forces all the required small odd primes, including 223 and 607,
    to occur with multiplicity one. -/
private lemma simple_small {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀ z ∈ S, S.card + 3 ≤ z)
    (wt : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {p : ℕ} (pp : p.Prime) (po : p ≠ 2) (pd : p ∣ n) (ps : p ≤ 607) :
    n.factorization p = 1 := by
  have hp := pp.factorization_pos_of_dvd h.2.ne' pd
  by_contra hn
  have hm := (hS p).mpr ⟨pp,po,(pp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  let w (z : ℕ) : ℚ := ((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))
  have pos (z : ℕ) (hz : z ∈ S) : (0 : ℚ) < z-2-(S.card : ℚ) := by
    have hle : (S.card : ℚ)+3 ≤ (z : ℚ) := by exact_mod_cast adm z hz
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ w z := by
    apply (le_div_iff₀ (pos z hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have sub := Finset.singleton_subset_iff.mpr hm
  have hs := Finset.prod_le_prod_of_subset_of_one_le (f := w) sub
    (fun z hz => (zero_le_one.trans (one z (sub hz)))) (fun z hz _ => one z hz)
  have hb : w p ≤ 2101 / 2097 := (by simpa using hs : w p ≤ ∏ z ∈ S, w z).trans wt
  have hp' : (p : ℚ) ≤ 607 := by exact_mod_cast ps
  have := (div_le_iff₀ (pos p hm)).mp hb
  linarith [Nat.cast_nonneg (α := ℚ) S.card]

/-- A large simple component cannot spend 3, 5, 7 or 19 a second time. -/
private lemma multiplier_primes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (simple : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ n → r ≤ 607 → n.factorization r = 1)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → r < 152 → r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (ep : n.factorization p = 1) (pl : 607 < p)
    {r : ℕ} (hr : r.Prime) (hd : r ∣ p+1) (hlt : r < 152) : r = 2 ∨ r = 31 := by
  by_cases htwo : r = 2
  · exact Or.inl htwo
  have src : r ∣ 1 + p ^ n.factorization p := by simpa [ep, add_comm] using hd
  have rd : r ∣ n := (hr.dvd_mul.mp (src.trans (component_dvd h hp))).resolve_left fun he =>
    htwo ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp he)
  have block (t : ℕ) (tp : t.Prime) (td : t ∣ n) (t2 : t ≠ 2) (ts : t ≤ 607) (rt : r ∣ 1+t) : False := by
    have te := simple t tp t2 td ts
    have eq := same_source h hr htwo (simple r hr htwo rd (by omega)) hp
      (Nat.mem_primeFactors.mpr ⟨tp,td,h.2.ne'⟩) src (by simpa [te] using rt)
    omega
  rcases small r hr rd hlt with h2 | rfl | rfl | rfl | rfl | h31
  · exact Or.inl h2
  · exact (block 5 (by decide) h5 (by decide) (by decide) (by decide)).elim
  · exact (block 19 (by decide) h19 (by decide) (by decide) (by decide)).elim
  · exact (block 223 (by norm_num) h223 (by decide) (by decide) (by decide)).elim
  · exact (block 607 (by norm_num) h607 (by decide) (by decide) (by decide)).elim
  · exact Or.inr h31

private lemma power_eq_neg_one {q p e : ℕ} (hd : q ∣ 1+p^e) : (p : ZMod q)^e = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  linear_combination hz

private lemma fourth_power_cycle {G : Type*} [Monoid G] (x : G) (hx : x^4 = 1) (e : ℕ) :
    x^e = x^(e%4) := by
  calc
    x^e = x^(e%4 + 4*(e/4)) := congrArg (x^·) (Nat.mod_add_div e 4).symm
    _ = x^(e%4) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]

set_option maxRecDepth 12000 in
/-- As 7933 - 1 is four times an odd number, a fourth power cannot be minus one. -/
private lemma exponent_7933 {p e : ℕ} (hd : 7933 ∣ 1+p^e) : ¬4 ∣ e := by
  let _ : Fact (Nat.Prime 7933) := ⟨by norm_num⟩
  have hn := power_eq_neg_one hd
  rintro ⟨k,rfl⟩
  let u := (p : ZMod 7933)^k
  have hu : u^4 = -1 := by simpa [u, ← pow_mul, Nat.mul_comm k] using hn
  have hu0 : u ≠ 0 := by
    intro hz
    rw [hz] at hu
    exact (by decide : (0 : ZMod 7933)^4 ≠ -1) hu
  have hf : u^(4*1983) = 1 := ZMod.pow_card_sub_one_eq_one hu0
  rw [pow_mul,hu] at hf
  exact (by decide : (-1 : ZMod 7933)^1983 ≠ 1) hf

-- uses note #257262
set_option maxRecDepth 12000 in
/-- A contribution to 7933 from 3967 would give a second contribution to 5,
    whose unique supplier is the component 19. -/
private lemma exclude_3967_7933 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3967 : 3967 ∣ n) (h19 : 19 ∣ n) (e5 : n.factorization 5 = 1)
    (e19 : n.factorization 19 = 1) : ¬7933 ∣ 1 + 3967 ^ n.factorization 3967 := by
  let e := n.factorization 3967
  intro hd
  have hpow : (3967 : ZMod 7933)^e = -1 := power_eq_neg_one hd
  have hr : (2950 : ZMod 7933)^e = -1 := calc
    _ = ((3967 : ZMod 7933)^1983)^e := by rw [show (3967 : ZMod 7933)^1983 = 2950 by decide]
    _ = ((3967 : ZMod 7933)^e)^1983 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 1983 e]
    _ = -1 := by rw [hpow]; decide
  rw [fourth_power_cycle _ (by decide) e] at hr
  have tab : ∀ i : Fin 4, (2950 : ZMod 7933)^i.val = -1 → i.val = 2 := by decide
  have he := tab ⟨e%4, Nat.mod_lt _ (by decide)⟩ hr
  change e%4 = 2 at he
  have h5 : 5 ∣ 1 + 3967^e := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [fourth_power_cycle (3967 : ZMod 5) (by decide) e, he]
    decide
  have eq := same_source h (by norm_num : Nat.Prime 5) (by decide) e5
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 3967),h3967,h.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,h.2.ne'⟩)
    h5 (by rw [e19]; decide)
  exact (by decide : (3967 : ℕ) ≠ 19) eq

private lemma restrictions_8191 {p e : ℕ} (hd : 8191 ∣ 1+p^e) :
    Odd e ∧ ¬IsSquare (p : ZMod 8191) := by
  let _ : Fact (Nat.Prime 8191) := ⟨by norm_num⟩
  have hm := power_eq_neg_one hd
  have hn : ¬IsSquare (-1 : ZMod 8191) := fun h => ZMod.exists_sq_eq_neg_one_iff.mp h rfl
  constructor
  · by_contra hodd
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hodd
    exact hn ⟨(p : ZMod 8191)^k, by rw [← hm,hk,pow_add]⟩
  · rintro ⟨x,hx⟩
    exact hn ⟨x^e, by rw [← hm,hx,mul_pow]⟩

/-- Check a finite table of cofactors. A rejected cofactor has an explicit proper divisor
    of the proposed prime. The remaining cofactors are recorded in `exceptions`. -/
private lemma cofactor_cutoff {p q limit : ℕ} (hp : p.Prime) (hd : q ∣ p+1)
    (small : ∀ r : ℕ, r.Prime → r ∣ p+1 → r < 152 → r = 2 ∨ r = 31)
    (exceptions divisors : Finset ℕ) (proper : ∀ d ∈ divisors, 1 < d ∧ d < q-1)
    (table : ∀ k ∈ Finset.range limit,
      k.Coprime 6236084484735105 →
      k ∈ exceptions ∨ ∃ d ∈ divisors, d ∣ q*k-1) :
    ∃ k : ℕ, p+1 = q*k ∧ (k ∈ exceptions ∨ limit ≤ k) := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨k,hk,?_⟩
  by_cases hlt : k < limit
  · have hkdiv : k ∣ p+1 := ⟨q, by simpa only [Nat.mul_comm k] using hk⟩
    let wheel : Finset ℕ := {3,5,7,11,13,17,19,41,43,73,97,103}
    have factors : ∀ r ∈ wheel, r.Prime ∧ r < 152 ∧ r ≠ 2 ∧ r ≠ 31 := by decide
    have value : (∏ r ∈ wheel, r) = 6236084484735105 := by decide
    have cop : k.Coprime (∏ r ∈ wheel, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      obtain ⟨prime,lt,h2,h31⟩ := factors r hr
      apply Nat.Coprime.symm
      apply prime.coprime_iff_not_dvd.mpr
      intro rk
      exact (small r prime (rk.trans hkdiv) lt).elim h2 h31
    rw [value] at cop
    rcases table k (Finset.mem_range.mpr hlt) cop with he | ⟨d,hm,hd⟩
    · exact Or.inl he
    · have hq : q ≤ p+1 := Nat.le_of_dvd (by omega) ⟨k,hk⟩
      have hform : q*k-1 = p := by omega
      rw [hform] at hd
      obtain ⟨h1,h2⟩ := proper d hm
      exact ((Nat.not_prime_of_dvd_of_lt hd h1 (by omega)) hp).elim
  · exact Or.inr (by omega)

set_option maxRecDepth 4096 in
private lemma cutoff_7933 {p : ℕ} (hp : p.Prime) (hd : 7933 ∣ p+1)
    (small : ∀ r : ℕ, r.Prime → r ∣ p+1 → r < 152 → r = 2 ∨ r = 31) :
    p = 63463 ∨ 1015423 ≤ p := by
  obtain ⟨k,hk,he⟩ := cofactor_cutoff (limit := 128) hp hd small {8} {2,3,5,7}
    (by decide) (by decide)
  simp only [Finset.mem_singleton] at he
  omega

set_option maxRecDepth 4096 in
private lemma cutoff_8191 {p : ℕ} (hp : p.Prime) (hd : 8191 ∣ p+1)
    (small : ∀ r : ℕ, r.Prime → r ∣ p+1 → r < 152 → r = 2 ∨ r = 31) :
    p = 16381 ∨ p = 262111 ∨ 1048447 ≤ p := by
  obtain ⟨k,hk,he⟩ := cofactor_cutoff (limit := 128) hp hd small {2,32} {2,3,5,7,11,17,181}
    (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma cutoff_common {p : ℕ} (hp : p.Prime) (h7 : 7933 ∣ p+1) (h8 : 8191 ∣ p+1)
    (small : ∀ r : ℕ, r.Prime → r ∣ p+1 → r < 152 → r = 2 ∨ r = 31) :
    43406107603 ≤ p := by
  have hd : 64979203 ∣ p+1 := (show Nat.Coprime 7933 8191 by decide).mul_dvd_of_dvd_of_dvd h7 h8
  obtain ⟨k,hk,he⟩ := cofactor_cutoff (limit := 668) hp hd small ∅
    {2,3,5,7,11,13,17,19,23,29,31,47,53,61,79,89,97,137,157,269,277,709,25867,32987,35803,53959} (by decide) (by decide)
  simp only [Finset.notMem_empty, false_or] at he
  omega

/-- Different simple primes supply 7933 and 8191. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p q, p ≠ q ∧ v p = 1 ∧ v q = 1 ∧ 7933 ∣ p+1 ∧ 8191 ∣ q+1 ∧
      ¬8191 ∣ p+1 ∧ ¬7933 ∣ q+1 ∧ (p = 63463 ∨ 1015423 ≤ p) ∧
      (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) → a ≤ A

/-- One simple prime supplies both primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p : ℕ, p.Prime ∧ v p = 1 ∧ 64979203 ∣ p+1 ∧ 43406107603 ≤ p) → a ≤ A

/-- A repeated odd prime supplies 8191. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    3 ≤ S.card → (∃ q ∈ S, q ≠ 3967 ∧ q%3 = 1 ∧ Odd (v q) ∧
      ¬IsSquare (q : ZMod 8191) ∧ 8191 ∣ 1+q^(v q)) → a ≤ A

/-- A repeated odd prime supplies 7933 and a simple prime supplies 8191. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ)+1) / ((z : ℚ)-2-(N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a+1 ∧ z%3 = 2) ∧ ∀ z ∈ N, z%3 = 2 → Even (v z)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    607 ∣ n → 223 ∣ n → ¬433 ∣ n → ¬991 ∣ n → ¬1213 ∣ n → ¬1783 ∣ n → 3967 ∣ n →
    (64 ∣ a ∨ (a%32 = 16 ∧ 65537 ∣ n ∧ 0 < v 65537 ∧ 128 ∣ v 65537)) →
    3967 ∈ S → S.card ≤ 4 → a%4096 ≠ 2048 → a%8192 ≠ 4096 →
    v 7933 = 1 → v 8191 = 1 → 2 ≤ S.card →
    (3967^(v 3967) ∣ ∏ p ∈ n.primeFactors.filter (fun p => v p = 1 ∧ 3967 ∣ p+1), (p+1)) →
    (∃ p, p.Prime ∧ 126943 ≤ p ∧ v p = 1 ∧ 3967 ∣ p+1) →
    (∃ p ∈ S, p ≠ 3967 ∧ ¬4 ∣ v p ∧ 7933 ∣ 1+p^(v p)) →
    (∃ q, v q = 1 ∧ 8191 ∣ q+1 ∧ (q = 16381 ∨ q = 262111 ∨ 1048447 ≤ q)) → a ≤ A

set_option maxHeartbeats 800000 in
/-- Trace both simple prime factors through the unitary-divisor product. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max A B) (max C D), ?_⟩
  intro n h hn S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
    h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge
  specialize hA n h hn S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
    h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge
  specialize hB n h hn S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
    h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge
  specialize hC n h hn S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
    h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge
  specialize hD n h hn S hS adm wt h4 h3 h5 h7 h19 hN h16 h64 h31 small h607 h223 n433 n991 n1213 n1783
    h3967 hcasediv hm3967 hc4 h4096 h8192 e7933 e8191 hc2 hprod hlarge
  have boundA : A ≤ max (max A B) (max C D) := (le_max_left A B).trans (le_max_left _ _)
  have boundB : B ≤ max (max A B) (max C D) := (le_max_right A B).trans (le_max_left _ _)
  have boundC : C ≤ max (max A B) (max C D) := (le_max_left C D).trans (le_max_right _ _)
  have boundD : D ≤ max (max A B) (max C D) := (le_max_right C D).trans (le_max_right _ _)
  have simple (r : ℕ) := @simple_small n S h hS (fun z hz => (adm z hz).2) wt r
  have screened {t : ℕ} (ht : t ∈ n.primeFactors) (et : n.factorization t = 1) (lt : 607 < t) :=
    fun r : ℕ => @multiplier_primes n h simple small h5 h19 h223 h607 t ht et lt r
  have repeated {t : ℕ} (ht : t ∈ n.primeFactors) (h2 : t ≠ 2) (he : n.factorization t ≠ 1) : t ∈ S := by
    obtain ⟨tp,td,hn0⟩ := Nat.mem_primeFactors.mp ht
    have tpos := tp.factorization_pos_of_dvd hn0 td
    have lower : 2 ≤ n.factorization t := Nat.lt_of_le_of_ne tpos (Ne.symm he)
    exact (hS t).mpr ⟨tp,h2,(tp.pow_dvd_iff_le_factorization hn0).mpr lower⟩
  obtain ⟨p,⟨pm,psrc⟩,up⟩ := unique_supplier h (by norm_num : Nat.Prime 7933) (by decide) e7933
  obtain ⟨q,⟨qm,qsrc⟩,uq⟩ := unique_supplier h (by norm_num : Nat.Prime 8191) (by decide) e8191
  have pp := Nat.prime_of_mem_primeFactors pm
  have qp := Nat.prime_of_mem_primeFactors qm
  obtain ⟨qodd,qnonsq⟩ := restrictions_8191 qsrc
  by_cases eqs : n.factorization q = 1
  · have qd : 8191 ∣ q+1 := by simpa [eqs,add_comm] using qsrc
    have ql := Nat.le_of_dvd (Nat.succ_pos q) qd
    have qs := cutoff_8191 qp qd (screened qm eqs (Nat.le_of_succ_le_succ ((by decide : 609 ≤ 8191).trans ql)))
    by_cases eps : n.factorization p = 1
    · have pd : 7933 ∣ p+1 := by simpa [eps,add_comm] using psrc
      have pl := Nat.le_of_dvd (Nat.succ_pos p) pd
      have fs := screened pm eps (Nat.le_of_succ_le_succ ((by decide : 609 ≤ 7933).trans pl))
      by_cases hpq : p = q
      · subst q
        have both := (show Nat.Coprime 7933 8191 by decide).mul_dvd_of_dvd_of_dvd pd qd
        exact (hB ⟨p,pp,eps,both,cutoff_common pp pd qd fs⟩).trans boundB
      · have np : ¬8191 ∣ p+1 := fun hs => hpq (uq p ⟨pm, by simpa [eps,add_comm] using hs⟩)
        have nq : ¬7933 ∣ q+1 := fun hs => hpq (up q ⟨qm, by simpa [eqs,add_comm] using hs⟩).symm
        exact (hA ⟨p,q,hpq,eps,eqs,pd,qd,np,nq,cutoff_7933 pp pd fs,qs⟩).trans boundA
    · have pe := exponent_7933 psrc
      have p2 : p ≠ 2 := by
        rintro rfl
        exact pe (by rwa [n.factorization_def Nat.prime_two])
      have pn : p ≠ 3967 := by
        rintro rfl
        exact exclude_3967_7933 h h3967 h19 (simple 5 (by decide) (by decide) h5 (by decide))
          (simple 19 (by decide) (by decide) h19 (by decide)) psrc
      exact (hD ⟨p,repeated pm p2 eps,pn,pe,psrc⟩ ⟨q,eqs,qd,qs⟩).trans boundD
  · have q2 : q ≠ 2 := by
      rintro rfl
      exact qnonsq ⟨128,by decide⟩
    have qn : q ≠ 3967 := by
      rintro rfl
      exact qnonsq ⟨2684,by decide⟩
    have qr := repeated qm q2 eqs
    have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨((hS z).mp hz).1, adm z hz⟩
    obtain ⟨⟨z,zm,_,z3⟩,par⟩ := hN S subset_rfl hNS wt
    have q3 : q%3 = 1 := by
      have qnot2 : q%3 ≠ 2 := fun he => (Nat.not_even_iff_odd.mpr qodd) (par q qr he)
      have qnot0 : q%3 ≠ 0 := by
        intro he
        have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qp).mp (Nat.dvd_of_mod_eq_zero he)
        have hl := (adm q qr).1
        rw [← eq] at hl
        exact (by decide : ¬128 ≤ 3) hl
      have tab : ∀ r : Fin 3, r.val ≠ 0 → r.val ≠ 2 → r.val = 1 := by decide
      exact tab ⟨q%3, Nat.mod_lt _ (by decide)⟩ qnot0 qnot2
    have qz : q ≠ z := fun he => (by decide : (1 : ℕ) ≠ 2)
      (q3.symm.trans ((congrArg (fun t : ℕ => t%3) he).trans z3))
    have zn : z ≠ 3967 := by rintro rfl; norm_num at z3
    have sub : ({q,z,3967} : Finset ℕ) ⊆ S :=
      Finset.insert_subset qr (Finset.insert_subset zm (Finset.singleton_subset_iff.mpr hm3967))
    have hc : 3 ≤ S.card := by simpa [qz,qn,zn] using Finset.card_le_card sub
    exact (hC hc ⟨q,qr,qn,q3,qodd,qnonsq,qsrc⟩).trans boundC

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R1
