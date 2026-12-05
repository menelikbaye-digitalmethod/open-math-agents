import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4

/-!
For a unitary perfect number n, let a be the exponent of 2 and let k
count the odd primes whose squares divide n.

* If a ≥ 45, some such prime is less than 10^14 (k + 2)^2.
* If a ≡ 128 modulo 256, at least three distinct odd prime squares divide n.

The first result bounds the product of the factors (1 + 1/p) from primes
occurring only once. The successor-chain estimate and the unitary product
identity adapt HThreeTransfer from upstream PR #57893. The search below
enumerates the possible simple primes starting from the empty set.
The second result combines this bound with explicit divisor chains from
the two prime factors of 2^128 + 1.
-/

namespace OMA.SeventhFermatLayer

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

private theorem z8 {M : Type*} [Monoid M] (k : ℕ) (x : M) :
    npowBinRec k x = x ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

/-- Lucas certificates evaluated by binary powering in the residue ring. -/
private theorem w2 (p a : ℕ) (fs : List (ℕ × ℕ))
    (hprod : p - 1 = (fs.map fun f => f.1 ^ f.2).prod)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1)
    (hfull : npowBinRec (p - 1) (a : ZMod p) = 1)
    (hproper : ∀ f ∈ fs, npowBinRec ((p - 1) / f.1) (a : ZMod p) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p) (by simpa only [z8] using hfull)
  intro q hq hdiv
  rw [hprod] at hdiv
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
  have heq := (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqx)
  simpa only [heq, z8] using hproper f hf

private theorem v2 : Nat.Prime 18533742247 := by
  apply w2 18533742247 6 [(2, 1), (3, 3), (181, 1), (1896229, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem q1 : Nat.Prime 116503103764643 := by
  apply w2 116503103764643 2 [(2, 1), (7, 1), (449, 1), (18533742247, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact v2 | norm_num

private theorem v0 : Nat.Prime 59649589127497217 := by
  apply w2 59649589127497217 3 [(2, 9), (116503103764643, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    first | exact q1 | norm_num

private theorem w7 : Nat.Prime 6939437 := by
  apply w2 6939437 2 [(2, 2), (7, 1), (139, 1), (1783, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem w5 : Nat.Prime 55515497 := by
  apply w2 55515497 3 [(2, 3), (6939437, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl <;>
    first | exact w7 | norm_num

private theorem z2 : Nat.Prime 733803839347 := by
  apply w2 733803839347 2 [(2, 1), (3, 1), (2203, 1), (55515497, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact w5 | norm_num

private theorem q0 : Nat.Prime 5704689200685129054721 := by
  apply w2 5704689200685129054721 21 [(2, 9), (3, 5), (5, 1), (12497, 1), (733803839347, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    first | exact z2 | norm_num

private theorem w0 : Nat.Prime 324942424281449593 := by
  apply w2 324942424281449593 5 [(2, 3), (3, 1), (17, 1), (509, 1), (1677019, 1), (933019, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem z0 : Nat.Prime 407477800048937789623 := by
  apply w2 407477800048937789623 3 [(2, 1), (3, 1), (11, 1), (19, 1), (324942424281449593, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;>
    first | exact w0 | norm_num

private abbrev w14 (n p : ℕ) := 1 + p ^ n.factorization p

private theorem q7 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) : w14 n p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.2.ne'⟩)

private theorem simple_component {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n) : w14 n p = p + 1 := by
  have lower := (hp.dvd_iff_one_le_factorization hn).mp hd
  have upper := mt (hp.pow_dvd_iff_le_factorization hn).mpr hs
  have he : n.factorization p = 1 := by omega
  simp [w14, he, Nat.add_comm]

private theorem successor_dvd {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hd : p ∣ n) (hs : ¬ p ^ 2 ∣ n)
    (hodd : d.Coprime 2) (hdiv : d ∣ p + 1) : d ∣ n := by
  apply hodd.dvd_of_dvd_mul_left
  exact hdiv.trans (simple_component hn.2.ne' hp hd hs ▸ q7 hn hp hd)

private theorem pair_dvd {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hr : r.Prime) (hpn : p ∣ n) (hrn : r ∣ n) (hne : p ≠ r) :
    w14 n p * w14 n r ∣ 2 * n := by
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ (w14 n) hsub
  rwa [Finset.prod_pair hne, prod_eq_two_mul hn] at h

private theorem z12 {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) (hodd : d.Coprime 2)
    (hd : d ∣ 2 ^ 128 + 1) : d ∣ n := by
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat 2 n)
  have hfermat : 2 ^ 128 + 1 ∣ w14 n 2 := by
    simpa only [w14, Nat.factorization_def _ Nat.prime_two, Nat.add_comm 1] using
      two_pow_add_one_dvd_of_odd_mul (d := 128) ha
  exact hodd.dvd_of_dvd_mul_left (hd.trans (hfermat.trans (q7 hn Nat.prime_two htwo)))

private abbrev v12 : List ℕ := [59649589127497217, 733, 367, 23, 3]
private abbrev v9 : List ℕ := [5704689200685129054721, 407477800048937789623, 71699, 5]

private theorem v3 : ∀ t ∈ v12, Nat.Prime t ∧ t ≠ 2 := by
  intro t ht
  simp only [v12, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> constructor <;>
    first | exact v0 | norm_num

private theorem z3 : ∀ t ∈ v9, Nat.Prime t ∧ t ≠ 2 := by
  intro t ht
  simp only [v9, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> constructor <;>
    first | exact q0 | exact z0 | norm_num

private theorem w4 : ∀ t ∈ v12, t ∉ v9 := by decide

/-- The smaller Fermat factor and 23 supply independent factors of 3. -/
private theorem z10 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) : ∃ p ∈ v12, p ^ 2 ∣ n := by
  by_contra! hs
  have hp : 59649589127497217 ∣ n := z12 hn ha (by decide) (by decide)
  have h733 : 733 ∣ n :=
    successor_dvd hn v0 hp (hs _ (by decide)) (by decide) (by decide)
  have h367 : 367 ∣ n :=
    successor_dvd hn (by norm_num : Nat.Prime 733) h733 (hs _ (by decide)) (by decide) (by decide)
  have h23 : 23 ∣ n :=
    successor_dvd hn (by norm_num : Nat.Prime 367) h367 (hs _ (by decide)) (by decide) (by decide)
  have both := pair_dvd hn v0 (by decide : Nat.Prime 23) hp h23 (by decide)
  rw [simple_component hn.2.ne' v0 hp (hs _ (by decide)),
      simple_component hn.2.ne' (by decide) h23 (hs _ (by decide))] at both
  apply hs 3 (by decide)
  exact (show (3 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left
    ((show 3 ^ 2 ∣ (59649589127497217 + 1) * (23 + 1) by decide).trans both)

/-- The larger Fermat factor leads to 71699, whose successor is divisible by 25. -/
private theorem w8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) : ∃ p ∈ v9, p ^ 2 ∣ n := by
  by_contra! hs
  have hq : 5704689200685129054721 ∣ n := z12 hn ha (by decide) (by decide)
  have hr : 407477800048937789623 ∣ n :=
    successor_dvd hn q0 hq (hs _ (by decide)) (by decide) (by decide)
  have h71699 : 71699 ∣ n :=
    successor_dvd hn z0 hr (hs _ (by decide)) (by decide) (by decide)
  exact hs 5 (by decide)
    (successor_dvd hn (by norm_num : Nat.Prime 71699) h71699 (hs _ (by decide))
      (by decide) (by decide))

/-- Every unitary perfect number whose binary exponent is an odd multiple of
128 has at least two distinct odd prime divisors of multiplicity at least two. -/
theorem two_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) :
    ∃ p q : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ∧ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ∧ p ≠ q := by
  obtain ⟨p, hp, hp2⟩ := z10 hn ha
  obtain ⟨q, hq, hq2⟩ := w8 hn ha
  exact ⟨p, q, (v3 p hp).1, (v3 p hp).2, hp2, (z3 q hq).1,
    (z3 q hq).2, hq2, fun e => w4 _ hp (e ▸ hq)⟩

end OMA.SeventhFermatLayer

namespace OMA.OddPrimePacking

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private abbrev q8 : ℚ := 10000000000001 / 10000000000000
private abbrev z11 : ℚ := 19999999999999 / 10000000000000

def w17 (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
def q16 (B : Finset ℕ) : ℚ := ∏ p ∈ B, w17 p
def v13 (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
/-- A simple prime can divide at most one successor. These primes are still available. -/
def z17 (B : Finset ℕ) := B.filter fun q => ∀ b ∈ B, ¬ q ∣ b+1

lemma w16 (p : ℕ) : 1 ≤ w17 p := by unfold w17; linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity]

lemma q13 (B : Finset ℕ) : 1 ≤ q16 B :=
  Finset.one_le_prod fun p _ => w16 p

lemma v11 {B A : Finset ℕ} (h : B ⊆ A) : q16 B ≤ q16 A :=
  Finset.prod_le_prod_of_subset_of_one_le h (fun p _ => zero_le_one.trans (w16 p))
    (fun p _ _ => w16 p)

/-- Here A consists of the odd prime divisors occurring once, and S of those occurring repeatedly. -/
structure Graph (A S : Finset ℕ) : Prop where
  primes : ∀ p ∈ A, p.Prime ∧ p ≠ 2
  large : ∀ q ∈ S, 100000000000000 ≤ q
  disj : ∀ q ∈ A, q ∉ S
  closed : ∀ p ∈ A, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S ∨ q ∈ A
  unique : ∀ q ∈ A, ∀ p ∈ A, ∀ b ∈ A, q ∣ p+1 → q ∣ b+1 → p = b
  simple : ∀ q ∈ A, ∀ p ∈ A, ¬ q*q ∣ p+1
  smooth : ∏ z ∈ S, ((z : ℚ) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ q8
  admiss : ∀ z ∈ S, z.Prime ∧ S.card + 3 ≤ z
  lower : z11 ≤ q16 A
  upper : q16 A ≤ 2

lemma w6 {M : Finset ℕ} {L : ℕ} (hL : 4 ≤ L)
    (hm : ∀ p ∈ M, L ≤ p ∧ ∃ k : ℕ, p+1 = 2^k) :
    ∏ p ∈ M, v13 p ≤ ((L : ℚ)+1)/(L-3) := by
  apply tail_bound _ _ _ rfl hL (fun p hp => (hm p hp).1)
  intro p hp b hb hpb
  obtain ⟨k,hk⟩ := (hm p hp).2
  obtain ⟨j,hj⟩ := (hm b hb).2
  have hkj : k < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (n:=2) (by decide) h
    omega
  have h := Nat.pow_le_pow_right (n:=2) (by decide) (show k+1 ≤ j from hkj)
  rw [pow_succ] at h
  omega

-- Bound the q16 beyond a known subset B by following one odd divisor
-- of each successor.  At most one path can reach each unused prime of B.
lemma v7 {A S B : Finset ℕ} (G : Graph A S) (sub : B ⊆ A)
    {L : ℕ} (hl : 4 ≤ L) (gap : ∀ p ∈ A \ B, L ≤ p) :
    q16 A ≤ q16 B * (v13 L ^ (z17 B).card *
      (q8 * (((L : ℚ)+1)/(L-3)))) := by
  classical
  let D := A \ B
  obtain ⟨g,hg⟩ := exists_child S
  have da : ∀ p ∈ D, p ∈ A := fun p hp => (Finset.mem_sdiff.mp hp).1
  have pos : ∀ p ∈ A, 0 < p := fun p hp => (G.primes p hp).1.pos
  have nonneg : ∀ p ∈ D, 0 ≤ v13 p := by
    intro p hp
    exact (zero_le_one.trans (w16 p)).trans (one_add_le_B (G.primes p (da p hp)).1.two_le)
  have ga : ∀ p ∈ D, g p ≠ 1 → g p ∈ A := by
    intro p hp h
    obtain ⟨hq,h2,hs⟩ := (hg p).2.2.1 h
    exact (G.closed p (da p hp) _ hq h2 (hg p).1).resolve_left hs
  have dbl : ∀ p ∈ D, g p ∈ D → 2*g p ≤ p+1 := by
    intro p hp h
    exact two_mul_le (G.primes _ (da _ h)).1 (G.primes _ (da _ h)).2
      (G.primes _ (da _ hp)).1 (G.primes _ (da _ hp)).2 (hg p).1
  have path := path_bound g v13 _ D rfl (fun p hp => pos _ (da _ hp))
    (fun p hp h => by have := dbl p hp h; have := (G.primes _ (da _ h)).1.two_le; omega)
    (fun p hp b hb h e => G.unique _ (da _ h) _ (da _ hp) _ (da _ hb) (hg p).1 (e ▸ (hg b).1))
    (fun p hp => one_add_le_B (G.primes _ (da _ hp)).1.two_le)
    (fun p hp h => B_step (G.primes _ (da _ h)).1.two_le (dbl p hp h))
  let T := D.filter fun p => g p ∉ D
  let F := T.filter fun p => g p ≠ 1
  let Z := T.filter fun p => ¬ g p ≠ 1
  have td : ∀ p ∈ T, p ∈ D := fun p hp => (Finset.mem_filter.mp hp).1
  have ff : ∀ p ∈ F, g p ∈ z17 B := by
    intro p hp
    obtain ⟨ht,h1⟩ := Finset.mem_filter.mp hp
    have hga := ga p (td p ht) h1
    have hgb : g p ∈ B := by
      by_contra h
      exact (Finset.mem_filter.mp ht).2 (Finset.mem_sdiff.mpr ⟨hga,h⟩)
    refine Finset.mem_filter.mpr ⟨hgb,?_⟩
    intro b hb hd
    have e := G.unique _ hga _ (da _ (td _ ht)) _ (sub hb) (hg p).1 hd
    exact (Finset.mem_sdiff.mp (td _ ht)).2 (e ▸ hb)
  have cardF : F.card ≤ (z17 B).card := Finset.card_le_card_of_injOn g ff (by
    intro p hp b hb e
    exact G.unique _ (sub (Finset.mem_filter.mp (ff p hp)).1) _
      (da _ (td _ (Finset.mem_filter.mp hp).1)) _ (da _ (td _ (Finset.mem_filter.mp hb).1))
      (hg p).1 (e ▸ (hg b).1))
  have oneL : 1 ≤ v13 L := (w16 L).trans (one_add_le_B (by omega))
  have fbound : ∏ p ∈ F, v13 p ≤ v13 L ^ (z17 B).card := by
    calc _ ≤ ∏ _p ∈ F, v13 L := Finset.prod_le_prod
            (fun p hp => nonneg _ (td _ (Finset.mem_filter.mp hp).1))
            (fun p hp => B_anti (by omega) (gap _ (td _ (Finset.mem_filter.mp hp).1)))
         _ = _ := Finset.prod_const _
         _ ≤ _ := pow_le_pow_right₀ oneL cardF
  let U := Z.filter fun p => (p+1) / 2^(p+1).factorization 2 ≠ 1
  let M := Z.filter fun p => ¬ (p+1) / 2^(p+1).factorization 2 ≠ 1
  have zd : ∀ p ∈ Z, p ∈ D := fun p hp => td _ (Finset.mem_filter.mp hp).1
  have ubound : ∏ p ∈ U, v13 p ≤ q8 := by
    apply le_trans _ G.smooth
    apply nleaf_bound G.admiss
    intro p hp
    obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hp
    have pp := G.primes p (da _ (zd p hz))
    exact ⟨by rcases pp.1.eq_two_or_odd with h|h <;> omega, hn,
      (hg p).2.1 (not_not.mp (Finset.mem_filter.mp hz).2)⟩
  have mbound : ∏ p ∈ M, v13 p ≤ ((L : ℚ)+1)/(L-3) := by
    apply w6 hl
    intro p hp
    obtain ⟨hz,hm⟩ := Finset.mem_filter.mp hp
    refine ⟨gap p (zd p hz), (p+1).factorization 2, ?_⟩
    have e := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
    rwa [not_not.mp hm,mul_one,eq_comm] at e
  have nz : ∀ p ∈ Z, 0 ≤ v13 p := fun p hp => nonneg _ (zd _ hp)
  have zbound := mul_le_mul ubound mbound
    (Finset.prod_nonneg (fun p (hp : p ∈ M) => nz _ (Finset.mem_filter.mp hp).1)) (by norm_num)
  change (∏ p ∈ U, v13 p) * (∏ p ∈ M, v13 p) ≤ _ at zbound
  rw [show (∏ p ∈ U, v13 p) * (∏ p ∈ M, v13 p) = ∏ p ∈ Z, v13 p from
    Finset.prod_filter_mul_prod_filter_not ..] at zbound
  have tb := mul_le_mul fbound zbound (Finset.prod_nonneg nz) (pow_nonneg (zero_le_one.trans oneL) _)
  rw [show (∏ p ∈ F, v13 p) * (∏ p ∈ Z, v13 p) = ∏ p ∈ T, v13 p from
    Finset.prod_filter_mul_prod_filter_not ..] at tb
  have e : q16 B * q16 D = q16 A := by
    unfold q16
    rw [mul_comm]
    exact Finset.prod_sdiff sub
  rw [← e]
  exact mul_le_mul_of_nonneg_left (path.trans tb) (zero_le_one.trans (q13 B))

private def q15 : List ℕ → List ℕ
  | [] => [1]
  | q :: qs =>
    let rest := q15 qs
    rest ++ rest.map (q * ·)

private def v8 : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, x, L =>
    if x ≤ L then (x - 1) :: v8 fuel (2 * x) L else []

private def z6 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71, 79, 83,
   89, 97, 107, 113, 137, 167, 181, 197, 211, 223, 227, 229, 233, 281, 1447, 1531,
   2239, 2693, 3041, 4021, 9241, 19379, 20897, 33601]

/-- The odd part of the successor of the least missing prime is a squarefree
product of available primes. Powers of two give all possible successors below L.
Trial division discards composites; completeness only requires retaining primes. -/
private def q12 (f : List ℕ) (lo L u v : ℕ) : List ℕ :=
  (q15 f).flatMap fun x =>
    (v8 44 x L).filter fun p =>
      lo < p && u * (p + 1) ≤ 2 * v * p &&
        z6.all (fun d => p % d != 0 || p == d)

private def v15 (m u v : ℕ) : ℕ := ((2 * m + 7) * u) / (2 * v - u) + 31

private abbrev z14 : ℕ := 10000000000000

/-- Clear denominators in the upper bound for the remaining q16.
Each proposed v15 must pass this test before any children are examined. -/
private def q14 (m u v L : ℕ) : Bool :=
  4 ≤ L && L ≤ z14 &&
    u * (L + 1) ^ (m + 1) * (z14 + 1) <
      v * (L - 1) ^ m * (L - 3) * (2 * z14 - 1)

private def z5 (p : ℕ) (f : List ℕ) : List ℕ :=
  p :: f.filter (fun q => (p + 1) % q != 0)

/-- The known primes have q16 u/v, with largest prime lo and available list f.
A successful node rules out the tail above L and checks every possible smaller
next prime. Exhausting the recursion budget always fails. -/
private def z16 : ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, f, lo, u, v =>
    let L := v15 f.length u v
    q14 f.length u v L &&
      (q12 f lo L u v).all fun p =>
        z16 fuel (z5 p f) p (u * (p + 1)) (v * p)

private theorem w9 (f : List ℕ) (T : Finset ℕ) (h : T ⊆ f.toFinset) :
    (∏ q ∈ T, q) ∈ q15 f := by
  induction f generalizing T with
  | nil =>
    have he : T = ∅ := by simpa using h
    simp [he, q15]
  | cons q qs ih =>
    by_cases hq : q ∈ T
    · have hs : T.erase q ⊆ qs.toFinset := by
        intro x hx
        have hm := h (Finset.mem_of_mem_erase hx)
        simpa [Finset.ne_of_mem_erase hx] using hm
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨_, ih _ hs, Finset.mul_prod_erase T (fun x => x) hq⟩
    · apply List.mem_append_left
      apply ih
      intro x hx
      have ne : x ≠ q := fun e => hq (e ▸ hx)
      simpa [ne] using h hx

private theorem w11 {k fuel x L : ℕ} (hk : k < fuel) (h : x * 2 ^ k ≤ L) :
    x * 2 ^ k - 1 ∈ v8 fuel x L := by
  induction fuel generalizing k x with
  | zero => omega
  | succ fuel ih =>
    have hx : x ≤ L := le_trans (Nat.le_mul_of_pos_right x (by positivity)) h
    cases k with
    | zero => simp [v8, hx]
    | succ k =>
      have e : x * 2 ^ (k+1) = (2*x) * 2^k := by rw [pow_succ]; ring
      have hm := ih (x := 2*x) (k := k) (by omega) (e ▸ h)
      simpa only [v8, if_pos hx, e, List.mem_cons] using
        (Or.inr hm : (2*x)*2^k-1 = x-1 ∨ (2*x)*2^k-1 ∈ v8 fuel (2*x) L)

private theorem v5 {B : Finset ℕ} {f : List ℕ} {p : ℕ}
    (h : z17 B ⊆ f.toFinset) : z17 (insert p B) ⊆ (z5 p f).toFinset := by
  intro q hq
  obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hq
  rcases Finset.mem_insert.mp hm with rfl | hb
  · simp [z5]
  · have hf : q ∈ f := List.mem_toFinset.mp (h (Finset.mem_filter.mpr
        ⟨hb, fun b hB => hn b (Finset.mem_insert_of_mem hB)⟩))
    have nd := hn p (Finset.mem_insert_self p B)
    have rem : (p+1) % q ≠ 0 := fun hh => nd (Nat.dvd_of_mod_eq_zero hh)
    simp [z5, hf, rem]

private theorem z4 {A S B : Finset ℕ} (G : Graph A S) (sub : B ⊆ A)
    {p lo L u v : ℕ} {f : List ℕ} (hp : p ∈ A \ B) (least : ∀ b ∈ A \ B, p ≤ b)
    (hlo : lo < p) (hpL : p < L) (hL : L ≤ z14)
    (hf : z17 B ⊆ f.toFinset) (hv : 0 < v) (hw : q16 B = (u:ℚ) / v) :
    p ∈ q12 f lo L u v := by
  classical
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  let k := (p + 1).factorization 2
  let x := (p + 1) / 2^k
  have hodd : ¬ 2 ∣ x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : p+1 ≠ 0)
  have hxd : x ∣ p+1 := Nat.ordCompl_dvd _ _
  have hx : 2^k * x = p+1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have qfacts : ∀ q, q.Prime → q ∣ x → q ∈ A ∧ q ∈ z17 B := by
    intro q hq hqx
    have qd := hqx.trans hxd
    have q2 : q ≠ 2 := fun e => hodd (e ▸ hqx)
    have qle := Nat.le_of_dvd (by omega : 0 < p+1) qd
    have qa := (G.closed _ ha _ hq q2 qd).resolve_left (fun h => by
      have := G.large _ h; change L ≤ 10000000000000 at hL; omega)
    have qb : q ∈ B := by
      by_contra hn
      have := least q (Finset.mem_sdiff.mpr ⟨qa,hn⟩)
      have := two_mul_le hq q2 (G.primes _ ha).1 (G.primes _ ha).2 qd
      have := hq.two_le
      omega
    refine ⟨qa,Finset.mem_filter.mpr ⟨qb,?_⟩⟩
    intro b hb' hd
    exact hb (G.unique _ qa _ ha _ (sub hb') qd hd ▸ hb')
  have hsq : Squarefree x := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro q hq hd
    have hqx : q ∣ x := (dvd_mul_right q q).trans hd
    exact G.simple q (qfacts _ hq hqx).1 _ ha (hd.trans hxd))
  have hpow : 2 ^ k ≤ p + 1 := Nat.le_of_dvd (by omega) ⟨x,hx.symm⟩
  have hk : k < 44 := by
    by_contra! h
    have := Nat.pow_le_pow_right (n:=2) (by decide) h
    norm_num at this
    change L ≤ 10000000000000 at hL
    omega
  have hpr : p.Prime := (G.primes _ ha).1
  have hprod : q16 B * w17 p ≤ 2 := by
    have t := (v11 (Finset.insert_subset ha sub)).trans G.upper
    simpa [q16,Finset.prod_insert hb,mul_comm] using t
  have vp : (0:ℚ) < v := by exact_mod_cast hv
  have pp : (0:ℚ) < p := by exact_mod_cast hpr.pos
  have hweight : u * (p+1) ≤ 2 * v * p := by
    rw [hw] at hprod
    unfold w17 at hprod
    field_simp at hprod
    exact_mod_cast (show (u:ℚ) * (p+1) ≤ 2 * v * p by linarith only [hprod])
  have hxmem : x ∈ q15 f := by
    have hm := w9 f x.primeFactors (fun q hq =>
      hf (qfacts q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)).2)
    rwa [Nat.prod_primeFactors_of_squarefree hsq] at hm
  apply List.mem_flatMap.mpr
  refine ⟨x, hxmem, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · have h : x * 2^k = p + 1 := by simpa only [Nat.mul_comm] using hx
    simpa only [h, Nat.add_sub_cancel] using w11 (x := x) hk (h ▸ (by omega : p+1 ≤ L))
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      bne_iff_ne, beq_iff_eq]
    refine ⟨⟨hlo,hweight⟩,?_⟩
    intro d hd
    by_cases dv : d ∣ p
    · rcases (Nat.dvd_prime hpr).mp dv with e|e
      · subst d
        exact False.elim ((by decide : 1 ∉ z6) hd)
      · exact Or.inr e.symm
    · exact Or.inl (fun h => dv (Nat.dvd_of_mod_eq_zero h))

private theorem q4 (m u v L : ℕ) (hv : 0 < v) (h : q14 m u v L = true) :
    4 ≤ L ∧ L ≤ z14 ∧
    (u:ℚ)/v * (v13 L ^ m * (q8 * (((L:ℚ)+1)/(L-3)))) < z11 := by
  simp only [q14, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl, hu⟩, hvv⟩ := h
  refine ⟨hl, hu, ?_⟩
  have four : (4:ℚ) ≤ L := by exact_mod_cast hl
  have l1 : (0:ℚ) < (L:ℚ) - 1 := by linarith
  have l3 : (0:ℚ) < (L:ℚ) - 3 := by linarith
  have vv : (0:ℚ) < v := by exact_mod_cast hv
  have casted := (Nat.cast_lt (α := ℚ)).mpr hvv
  push_cast [Nat.cast_sub (show 1 ≤ L by omega), Nat.cast_sub (show 3 ≤ L by omega),
    Nat.cast_sub (show 1 ≤ 2 * z14 by decide)] at casted
  unfold v13 q8 z11
  rw [div_pow]
  field_simp
  norm_num [z14] at casted ⊢
  rw [pow_succ] at casted
  linarith only [casted]

private theorem z15 {A S : Finset ℕ} (G : Graph A S) {fuel B f lo u v}
    (check : z16 fuel f lo u v = true) (sub : B ⊆ A) (low : ∀ p ∈ A \ B, lo < p)
    (hf : z17 B ⊆ f.toFinset) (hv : 0 < v) (hw : q16 B = (u:ℚ) / v) : False := by
  classical
  induction fuel generalizing B f lo u v with
  | zero => simp [z16] at check
  | succ fuel ih =>
    simp only [z16, Bool.and_eq_true, List.all_eq_true] at check
    obtain ⟨hl, hu, hi⟩ := q4 _ _ _ _ hv check.1
    have fc := (Finset.card_le_card hf).trans (List.toFinset_card_le f)
    have hbad : q16 B * (v13 (v15 f.length u v) ^ (z17 B).card *
        (q8 * (((v15 f.length u v : ℕ):ℚ)+1)/((v15 f.length u v:ℚ)-3))) < z11 := by
      rw [hw]
      have base : 1 ≤ v13 (v15 f.length u v) :=
        (w16 _).trans (one_add_le_B (by omega))
      have tailpos : 0 ≤ q8 * ((((v15 f.length u v : ℕ):ℚ)+1)/
          ((v15 f.length u v:ℚ)-3)) := by
        have hh : (4:ℚ) ≤ (v15 f.length u v : ℚ) := by exact_mod_cast hl
        exact mul_nonneg (by norm_num [q8]) (div_nonneg (by linarith) (by linarith))
      rw [mul_div_assoc]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base fc) tailpos) (by positivity)) hi
    have found : ∃ p ∈ A \ B, p < v15 f.length u v := by
      by_contra! gap
      have htail := v7 G sub hl gap
      rw [← mul_div_assoc] at htail
      exact hbad.not_ge (G.lower.trans htail)
    obtain ⟨b,hb,hbl⟩ := found
    let D := A \ B
    have ne : D.Nonempty := ⟨b,hb⟩
    let p := D.min' ne
    have hp : p ∈ D := D.min'_mem ne
    have least : ∀ c ∈ D, p ≤ c := fun c hc => D.min'_le c hc
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hp
    have hc := z4 G sub hp least (low _ hp) (lt_of_le_of_lt (least _ hb) hbl) hu hf hv hw
    apply ih (check.2 p hc) (Finset.insert_subset ha sub) ?_ (v5 hf) (Nat.mul_pos hv (G.primes _ ha).1.pos)
    · rw [q16, Finset.prod_insert hn, ← q16, hw]
      unfold w17
      push_cast
      have pos : (0:ℚ) < p := by exact_mod_cast (G.primes _ ha).1.pos
      have vp : (0:ℚ) < v := by exact_mod_cast hv
      field_simp
    · intro c hcm
      obtain ⟨ca,cn⟩ := Finset.mem_sdiff.mp hcm
      have cb : c ∉ B := fun h => cn (Finset.mem_insert_of_mem h)
      exact lt_of_le_of_ne (least _ (Finset.mem_sdiff.mpr ⟨ca,cb⟩))
        (fun e => cn (e ▸ Finset.mem_insert_self p B))
/- The kernel checks the full branching search in natural arithmetic. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 50000000 in
private theorem q5 : z16 26 [] 2 1 1 = true := by decide +kernel

private theorem v14 {A S : Finset ℕ} (G : Graph A S) : False := by
  apply z15 (B := ∅) G q5 (Finset.empty_subset _) ?_ (by simp [z17]) (by decide)
    (by simp [q16])
  intro p hp
  have pr := G.primes p (Finset.mem_sdiff.mp hp).1
  have := pr.1.two_le
  omega

private theorem z7 (s : Finset ℕ) (cost : ℕ → ℚ)
    (h : ∀ p ∈ s, 0 ≤ cost p ∧ cost p ≤ 1) :
    1 - ∑ p ∈ s, cost p ≤ ∏ p ∈ s, (1 - cost p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hs ih =>
    have hx := h x (Finset.mem_insert_self x s)
    have tail := fun p hp => h p (Finset.mem_insert_of_mem hp)
    have hsum : 0 ≤ ∑ p ∈ s, cost p := Finset.sum_nonneg fun p hp => (tail p hp).1
    rw [Finset.sum_insert hs, Finset.prod_insert hs]
    calc _ ≤ (1-cost x)*(1-∑ p ∈ s, cost p) := by nlinarith [mul_nonneg hx.1 hsum]
         _ ≤ _ := mul_le_mul_of_nonneg_left (ih tail) (sub_nonneg.mpr hx.2)

private abbrev q17 : ℕ := 100000000000000
private abbrev q10 : ℚ := 100000000000000 / 99999999999999

/-- If every exceptional prime is large compared with the number of them,
their total effect on the successor-chain bound is small. -/
private theorem q9 (S : Finset ℕ) (big : ∀ z ∈ S, q17 * (S.card + 2)^2 ≤ z) :
    ∏ z ∈ S, ((z:ℚ) / (z - 2 - (S.card:ℚ))) ≤ q10 := by
  let d : ℚ := (S.card:ℚ) + 2
  let C : ℚ := 100000000000000
  let cost (z : ℕ) : ℚ := d / z
  have hd : 2 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hc : 1 < C := by norm_num [C]
  have limit (z : ℕ) (hz : z ∈ S) : C * d^2 ≤ (z:ℚ) := by
    dsimp [C,d]
    exact_mod_cast big z hz
  have positive (z : ℕ) (hz : z ∈ S) : (0:ℚ) < z :=
    lt_of_lt_of_le (mul_pos (by linarith) (sq_pos_of_pos (by linarith))) (limit z hz)
  have per (z : ℕ) (hz : z ∈ S) : cost z ≤ 1 / (C*d) := by
    rw [show cost z = d / z from rfl, div_le_div_iff₀ (positive z hz) (mul_pos (by linarith) (by linarith))]
    nlinarith only [limit z hz]
  have budget : (∑ p ∈ S, cost p) ≤ 1/C := by
    calc _ ≤ ∑ _p ∈ S, 1/(C*d) := Finset.sum_le_sum per
         _ = (S.card:ℚ)/(C*d) := by simp [div_eq_mul_inv]
         _ ≤ 1/C := by
           rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
           dsimp [d,C]
           linarith
  have hcost (p : ℕ) (hp : p ∈ S) : 0 ≤ cost p ∧ cost p ≤ 1 := by
    have hz := positive p hp
    refine ⟨div_nonneg (by linarith) hz.le, (per p hp).trans ?_⟩
    rw [div_le_one (mul_pos (by linarith) (by linarith))]
    nlinarith
  have bound : 1 - 1/C ≤ ∏ p ∈ S, (1 - cost p) :=
    le_trans (by linarith only [budget]) (z7 S cost hcost)
  have den (z : ℕ) (hz : z ∈ S) : d < (z:ℚ) := by
    have h := limit z hz
    dsimp [C] at h
    nlinarith [sq_nonneg (d-1)]
  let mult (z : ℕ) : ℚ := (z:ℚ) / (z - d)
  have eqn : (∏ z ∈ S, mult z) * (∏ z ∈ S, (1 - cost z)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro z hz
    have hden := sub_pos.mpr (den z hz)
    have hpos := positive z hz
    dsimp [mult,cost]
    field_simp
  have nonneg : 0 ≤ ∏ z ∈ S, mult z := Finset.prod_nonneg fun z hz =>
    div_nonneg (positive z hz).le (sub_pos.mpr (den z hz)).le
  have h := mul_le_mul_of_nonneg_left bound nonneg
  rw [eqn] at h
  have low : (∏ z ∈ S, mult z) ≤ q10 := by
    unfold q10
    dsimp [C] at h
    linarith only [h]
  simpa only [mult, d, sub_add_eq_sub_sub, sub_right_comm] using low

def part (n p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ n.factorization p

lemma v16 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, part n p = 2 := by
  have hu := congrArg (Nat.cast : ℕ → ℚ) (prod_eq_two_mul hn)
  have hv := congrArg (Nat.cast : ℕ → ℚ) (prod_primeFactors_pow_self hn.2.ne')
  push_cast at hu hv
  have e : ∏ p ∈ n.primeFactors, part n p =
      (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) /
      (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpos : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold part
    field_simp
    ring
  rw [e,hu,hv]
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn.2
  field_simp

/-- For a binary exponent of at least 45, there is a repeated odd prime
below 10^14 times the square of two plus the number of repeated odd primes. -/
theorem small_repeated_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 45 ≤ padicValNat 2 n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    ∃ p ∈ S, p < 100000000000000 * (S.card + 2)^2 := by
  classical
  by_contra! big
  have hbig := q9 S big
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  let A := (n.primeFactors.erase 2) \ S
  have mem (p : ℕ) : p ∈ A ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S := by
    simp only [A, Finset.mem_sdiff, Finset.mem_erase, Nat.mem_primeFactors]
    have := hn.2.ne'
    tauto
  have memS (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨((hS p).mp hp).1, (dvd_pow_self p two_ne_zero).trans ((hS p).mp hp).2.2, hn.2.ne'⟩
  have small (p : ℕ) (hp : p ∈ A) : ¬ p^2 ∣ n := by
    obtain ⟨pr,odd,_,out⟩ := (mem p).mp hp
    exact fun h => out ((hS p).mpr ⟨pr,odd,h⟩)
  have simple (p : ℕ) (hp : p ∈ A) : n.factorization p = 1 := by
    obtain ⟨pr,_,pd,_⟩ := (mem p).mp hp
    have l := pr.factorization_pos_of_dvd hn.2.ne' pd
    have h := mt (pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (small p hp)
    omega
  have split : n.primeFactors = insert 2 (S ∪ A) := by
    ext p
    simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      by_cases hs : p ∈ S
      · exact Or.inr (Or.inl hs)
      exact Or.inr (Or.inr ((mem p).mpr ⟨Nat.prime_of_mem_primeFactors hp,h2,
        Nat.dvd_of_mem_primeFactors hp,hs⟩))
    · rintro (rfl | hs | hp)
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,htwo,hn.2.ne'⟩
      · exact memS _ hs
      · exact Nat.mem_primeFactors.mpr ⟨((mem p).mp hp).1,((mem p).mp hp).2.2.1,hn.2.ne'⟩
  have disjoint : Disjoint S A := Finset.disjoint_left.mpr fun p hs hp => ((mem p).mp hp).2.2.2 hs
  have n2 : 2 ∉ S ∪ A := by
    intro h
    rcases Finset.mem_union.mp h with hs | hp
    · exact ((hS _).mp hs).2.1 rfl
    · exact ((mem _).mp hp).2.1 rfl
  have ew : ∏ p ∈ A, part n p = q16 A :=
    Finset.prod_congr rfl fun p hp => by simp [part, w17, simple p hp]
  have eqn := v16 hn
  rw [split, Finset.prod_insert n2, Finset.prod_union disjoint, ew, ← mul_assoc] at eqn
  have hlarge (z : ℕ) (hz : z ∈ S) : 100000000000000 ≤ z := by
    have h := big z hz
    exact (Nat.le_mul_of_pos_right _ (show 0 < (S.card+2)^2 from Nat.pow_pos (by omega))).trans h
  have beyond (z : ℕ) (hz : z ∈ S) : S.card + 3 ≤ z := by
    have h := big z hz
    nlinarith only [h, Nat.zero_le S.card, Nat.zero_le (S.card^2)]
  have kernelFactor (z : ℕ) (hz : z ∈ S) :
      part n z ≤ (z:ℚ) / (z-2-(S.card:ℚ)) := by
    have zpos : (1:ℚ) ≤ z := by exact_mod_cast ((hS z).mp hz).1.one_lt.le
    have hzq : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast beyond z hz
    have power := ((hS z).mp hz).1.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (memS z hz))
    have hpow : (z:ℚ) ≤ (z:ℚ)^n.factorization z := by
      simpa only [pow_one] using pow_le_pow_right₀ zpos power
    calc part n z ≤ 1 + 1/(z:ℚ) := by
           unfold part
           exact add_le_add_right (one_div_le_one_div_of_le (by linarith) hpow) _
         _ ≤ _ := by
           apply (le_div_iff₀ (by linarith)).mpr
           have zp : (0:ℚ) < z := by linarith
           field_simp
           nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℚ) S.card) zp.le, zp, Nat.cast_nonneg (α := ℚ) S.card]
  have part_one (p : ℕ) : 1 ≤ part n p := by
    unfold part
    exact le_add_of_nonneg_right (by positivity)
  have sk : ∏ z ∈ S, part n z ≤ q10 :=
    (Finset.prod_le_prod (fun z _ => (zero_le_one.trans (part_one z))) kernelFactor).trans hbig
  have tpos : 1 ≤ part n 2 * ∏ z ∈ S, part n z :=
    one_le_mul_of_one_le_of_one_le (part_one _) (Finset.one_le_prod fun z _ => part_one z)
  have twoBound : part n 2 ≤ (1 + 1/(2:ℚ)^45) := by
    unfold part
    rw [Nat.factorization_def _ Nat.prime_two]
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) _
  have low : z11 ≤ q16 A := by
    by_contra! short
    have upper := mul_le_mul twoBound sk
      (Finset.prod_nonneg fun z _ => zero_le_one.trans (part_one z)) (by positivity)
    have bad := lt_of_lt_of_le (mul_lt_mul_of_pos_left short (lt_of_lt_of_le zero_lt_one tpos))
      (mul_le_mul_of_nonneg_right upper (by norm_num [z11] : (0:ℚ) ≤ z11))
    rw [eqn] at bad
    norm_num [z11,q10] at bad
  have coprime {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) : q.Coprime 2 :=
    (Nat.coprime_primes hq Nat.prime_two).mpr ho
  apply v14 (A := A) (S := S)
  refine ⟨fun p hp => ⟨((mem p).mp hp).1,((mem p).mp hp).2.1⟩,hlarge,
    fun p hp => ((mem p).mp hp).2.2.2,?_,?_,?_,hbig.trans (by norm_num [q10,q8]),?_,low,?_⟩
  · intro p hp q hq ho hd
    by_cases qs : q ∈ S
    · exact Or.inl qs
    obtain ⟨pp,_,pd,_⟩ := (mem p).mp hp
    have qd := SeventhFermatLayer.successor_dvd hn pp pd (small p hp) (coprime hq ho) hd
    exact Or.inr ((mem q).mpr ⟨hq,ho,qd,qs⟩)
  · intro q hq p hp b hb dp db
    by_contra ne
    obtain ⟨pp,_,pd,_⟩ := (mem p).mp hp
    obtain ⟨bp,_,bd,_⟩ := (mem b).mp hb
    obtain ⟨qp,qo,_,_⟩ := (mem q).mp hq
    have pair := SeventhFermatLayer.pair_dvd hn pp bp pd bd ne
    rw [SeventhFermatLayer.simple_component hn.2.ne' pp pd (small p hp),
        SeventhFermatLayer.simple_component hn.2.ne' bp bd (small b hb)] at pair
    apply small q hq
    apply ((coprime qp qo).pow_left 2).dvd_of_dvd_mul_left
    rw [pow_two]
    exact (Nat.mul_dvd_mul dp db).trans pair
  · intro q hq p hp hd
    obtain ⟨pp,_,pd,_⟩ := (mem p).mp hp
    obtain ⟨qp,qo,_,_⟩ := (mem q).mp hq
    apply small q hq
    apply SeventhFermatLayer.successor_dvd hn pp pd (small p hp) ((coprime qp qo).pow_left 2)
    simpa only [pow_two] using hd
  · exact fun z hz => ⟨((hS z).mp hz).1, beyond z hz⟩
  · calc q16 A ≤ (part n 2 * ∏ z ∈ S, part n z) * q16 A :=
           le_mul_of_one_le_left (zero_le_one.trans (q13 A)) tpos
         _ = 2 := eqn

end OMA.OddPrimePacking

namespace OMA.SeventhFermatLayer

private abbrev q11 : ℕ := 59649589127497217
private abbrev w10 : ℕ := 5704689200685129054721
private abbrev q6 : ℕ := 407477800048937789623

private theorem z1 : Nat.Prime 13562889751591 := by
  apply w2 13562889751591 6 [(2, 1), (3, 1), (5, 1), (503, 1), (57457, 1), (15643, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

private theorem v1 : Nat.Prime 105619474963 := by
  apply w2 105619474963 2 [(2, 1), (3, 3), (54167, 1), (36109, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private theorem w1 : Nat.Prime 12040620145783 := by
  apply w2 12040620145783 3 [(2, 1), (3, 1), (19, 1), (105619474963, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    first | exact v1 | norm_num

private theorem v4 : Nat.Prime 41544593 := by
  apply w2 41544593 3 [(2, 4), (73, 1), (35569, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    norm_num

private theorem w3 : Nat.Prime 498535117 := by
  apply w2 498535117 2 [(2, 2), (3, 1), (41544593, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl <;>
    first | exact v4 | norm_num

private theorem v6 : Nat.Prime 8040889 := by
  apply w2 8040889 11 [(2, 3), (3, 2), (29, 1), (3851, 1)] (by decide) ?_ (by decide) (by decide)
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;>
    norm_num

private abbrev z13 : List ℕ := [13562889751591, 37967, 1440437, 240073, 307, 7]
private abbrev v10 : List ℕ := [12040620145783, 498535117, 8040889, 13, 7]

private lemma w13 {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hr : r.Prime) (pd : p ∣ n) (rd : r ∣ n) (hne : p ≠ r)
    (ps : ¬ p^2 ∣ n) (rs : ¬ r^2 ∣ n) (hq : (q^2).Coprime 2)
    (dp : q ∣ p+1) (dr : q ∣ r+1) : q^2 ∣ n := by
  have h := pair_dvd hn hp hr pd rd hne
  rw [simple_component hn.2.ne' hp pd ps, simple_component hn.2.ne' hr rd rs] at h
  apply hq.dvd_of_dvd_mul_left
  rw [pow_two]
  exact (Nat.mul_dvd_mul dp dr).trans h

/-- If the smaller Fermat factor is simple, its two descendants 37967
and 307 both supply 7 unless a prime on their paths is already repeated. -/
private theorem w12 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) (ds : ¬ q11^2 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    ∃ p ∈ S, p ∈ z13 := by
  by_contra! miss
  have simple {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hm : p ∈ z13) :
      ¬ p^2 ∣ n := fun hd => miss _ ((hS p).mpr ⟨hp,h2,hd⟩) hm
  have root : q11 ∣ n := z12 hn ha (by decide) (by decide)
  have hT : 13562889751591 ∣ n := successor_dvd hn v0 root ds (by decide) (by decide)
  have tSimple := simple z1 (by decide) (by decide)
  have h37967 : 37967 ∣ n := successor_dvd hn z1 hT tSimple (by decide) (by decide)
  have h1440437 : 1440437 ∣ n := successor_dvd hn z1 hT tSimple (by decide) (by decide)
  have p1440437 : Nat.Prime 1440437 := by norm_num
  have p240073 : Nat.Prime 240073 := by norm_num
  have h240073 : 240073 ∣ n := successor_dvd hn p1440437 h1440437
    (simple p1440437 (by decide) (by decide)) (by decide) (by decide)
  have h307 : 307 ∣ n := successor_dvd hn p240073 h240073
    (simple p240073 (by decide) (by decide)) (by decide) (by decide)
  have p37967 : Nat.Prime 37967 := by norm_num
  have p307 : Nat.Prime 307 := by norm_num
  exact simple (by decide : Nat.Prime 7) (by decide) (by decide)
    (w13 hn p37967 p307 h37967 h307 (by decide)
      (simple p37967 (by decide) (by decide)) (simple p307 (by decide) (by decide))
      (by decide) (by decide) (by decide))

/-- A second contribution of 7 travels through 13 on the larger side. -/
private theorem z9 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) (qs : ¬ w10^2 ∣ n)
    (rs : ¬ q6^2 ∣ n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) :
    ∃ p ∈ S, p ∈ v10 := by
  by_contra! miss
  have simple {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hm : p ∈ v10) :
      ¬ p^2 ∣ n := fun hd => miss _ ((hS p).mpr ⟨hp,h2,hd⟩) hm
  have root : w10 ∣ n := z12 hn ha (by decide) (by decide)
  have hC : q6 ∣ n := successor_dvd hn q0 root qs (by decide) (by decide)
  have hT : 12040620145783 ∣ n := successor_dvd hn z0 hC rs (by decide) (by decide)
  have h498535117 : 498535117 ∣ n := successor_dvd hn w1 hT
    (simple w1 (by decide) (by decide)) (by decide) (by decide)
  have h8040889 : 8040889 ∣ n := successor_dvd hn w3 h498535117
    (simple w3 (by decide) (by decide)) (by decide) (by decide)
  have h13 : 13 ∣ n := successor_dvd hn v6 h8040889
    (simple v6 (by decide) (by decide)) (by decide) (by decide)
  exact simple (by decide : Nat.Prime 7) (by decide) (by decide)
    (w13 hn q0 (by decide) root h13 (by decide) qs
      (simple (by decide : Nat.Prime 13) (by decide) (by decide)) (by decide) (by decide) (by decide))

private lemma w15 {S : Finset ℕ} {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S)
    (hne : p ≠ q) (hc : S.card ≤ 2) : S = {p,q} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hp hq
  · simpa only [Finset.card_pair hne] using hc

/-- With at most two repeated primes, the independent chains leave only two possible pairs. -/
private theorem q3 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hc : S.card ≤ 2) :
    S = {q11,w10} ∨ S = {q11,q6} := by
  obtain ⟨p,pl,ps⟩ := z10 hn ha
  obtain ⟨q,qr,qs⟩ := w8 hn ha
  have pair := w15 ((hS p).mpr ⟨(v3 p pl).1,(v3 p pl).2,ps⟩)
    ((hS q).mpr ⟨(z3 q qr).1,(z3 q qr).2,qs⟩) (fun e => w4 p pl (e ▸ qr)) hc
  have miss (T : List ℕ) (off : ∀ t ∈ T, t ∉ v12 ∧ t ∉ v9) :
      ¬ ∃ t ∈ S, t ∈ T := by
    rintro ⟨t,ht,hm⟩
    rw [pair, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (off _ hm).1 pl
    · exact (off _ hm).2 qr
  have hA : q11^2 ∣ n := by
    by_contra ns
    exact miss z13 (by decide) (w12 hn ha ns S hS)
  have mA := (hS q11).mpr ⟨v0,by decide,hA⟩
  by_cases hB : w10^2 ∣ n
  · exact Or.inl (w15 mA ((hS w10).mpr ⟨q0,by decide,hB⟩)
      (by decide) hc)
  have hC : q6^2 ∣ n := by
    by_contra ns
    exact miss v10 (by decide) (z9 hn ha hB ns S hS)
  exact Or.inr (w15 mA ((hS q6).mpr ⟨z0,by decide,hC⟩)
    (by decide) hc)

/-- At the seventh Fermat level at least three distinct odd primes divide
the unitary perfect number with exponent at least two. -/
theorem three_repeated_odd_primes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 256 = 128) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) : 3 ≤ S.card := by
  by_contra! few
  have hc : S.card ≤ 2 := by omega
  obtain ⟨z,hz,small⟩ := OMA.OddPrimePacking.small_repeated_prime hn (by omega) S hS
  have bound : z < 100000000000000 * (2 + 2)^2 :=
    lt_of_lt_of_le small (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  rcases q3 hn ha S hS hc with pair | pair <;>
    rw [pair, Finset.mem_insert, Finset.mem_singleton] at hz <;>
    rcases hz with rfl | rfl <;> norm_num [q11, w10, q6] at bound

end OMA.SeventhFermatLayer

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H3_R4.H2 := by
  refine ⟨0, ?_⟩
  intro n hn repeated _ _ _ _ _ _ _ _ ha
  have h128 : padicValNat 2 n % 256 = 128 := by omega
  have one (p : ℕ) : p ∈ ({3} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
    simpa only [Finset.mem_singleton] using (repeated p).symm
  have impossible := OMA.SeventhFermatLayer.three_repeated_odd_primes hn h128 {3} one
  simp at impossible
