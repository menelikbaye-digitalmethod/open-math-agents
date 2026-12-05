import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.Multiplicity

/-!
The prime divisors of a Fermat number cannot all have shifts with large
3-adic valuation. If they did, their product would be a sign modulo a
higher power of 3. Reduction modulo 3 determines the sign, and LTE
bounds the available power of 3 in the successor of the Fermat number.
-/
-- Credit: @UlteriorAI
-- The parent chain is due to @CongressionalInsights. The squarefree balance
-- uses kernel_balance_one and facts from @adammcarter. Mathlib supplies the
-- Fermat prime divisor congruence and the odd-prime lifting-the-exponent lemma.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1

/-- At each fixed level, bound the primes supplied by the part of the binary
seed outside the Fermat number. The bound may depend on the level. -/
def H1 : Prop :=
  ∀ s : ℕ, ∃ B : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 3
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → 500 < e →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39,41,43,44,46,47,49,
        52,53,55,57,58,59,61,62,64,65,67,68,71,73,74,76,77,79,82,83,86,89,91,92,94,95,97,101,103,
        106,107,109,113,116,118,121,122,124,127,128,131,133,134,137,139,142,143,146,148,149,151,
        157,158,163,164,166,167,169,172,173,178,179,181,188,191,193,194,197,199,202,206,209,211,
        212,214,218,223,226,227,229,233,236,239,241,244,247,251,254,256,257,262,263,268,269,271,
        274,277,278,281,283,284,292,293,298,302,307,311,313,314,316,317,326,331,332,334,337,346,
        347,349,353,356,358,361,367,373,379,382,383,386,388,389,394,397,398,401,404,409,412,419,
        421,422,428,431,433,436,439,443,449,452,454,457,461,463,466,467,478,479,482,491} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,
        64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,
        131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2*d) ≠ d) →
    e % 4 = 1 →
    (¬ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x+1) r 7) →
    a.factorization 2 = s → ∀ p : ℕ, p.Prime → 3 < p →
    p ∣ 2^a+1 → ¬ p ∣ Nat.fermatNumber s → p ≤ B

/-- At each realized level above one, choose a Fermat prime divisor minimizing
the ternary valuation of its successor. Bound the primes above three in the
successor that have no path to seven, uniformly over the levels. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 3
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → 500 < e →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39,41,43,44,46,47,49,
        52,53,55,57,58,59,61,62,64,65,67,68,71,73,74,76,77,79,82,83,86,89,91,92,94,95,97,101,103,
        106,107,109,113,116,118,121,122,124,127,128,131,133,134,137,139,142,143,146,148,149,151,
        157,158,163,164,166,167,169,172,173,178,179,181,188,191,193,194,197,199,202,206,209,211,
        212,214,218,223,226,227,229,233,236,239,241,244,247,251,254,256,257,262,263,268,269,271,
        274,277,278,281,283,284,292,293,298,302,307,311,313,314,316,317,326,331,332,334,337,346,
        347,349,353,356,358,361,367,373,379,382,383,386,388,389,394,397,398,401,404,409,412,419,
        421,422,428,431,433,436,439,443,449,452,454,457,461,463,466,467,478,479,482,491} : Finset ℕ), e % (2*d) ≠ d) →
    (∀ d ∈ ({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,
        64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,
        131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ), a % (2*d) ≠ d) →
    e % 4 = 1 →
    (¬ ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ 2^a+1 ∧
      Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x+1) r 7) →
    let s := a.factorization 2
    1 < s → ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fermatNumber s ∧
      (∀ r : ℕ, r.Prime → r ∣ Nat.fermatNumber s →
        (p+1).factorization 3 ≤ (r+1).factorization 3) ∧
      ∀ q : ℕ, q.Prime → 3 < q → q ∣ p+1 →
        (¬ Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x+1) q 7) → q ≤ C

/-- Both neighbors of a positive power of two divide the same difference of squares. -/
theorem three_parts {a : ℕ} (ha : 0 < a) :
    3 ^ (2^a+1).factorization 3 ≤ 3 * 3 ^ a.factorization 3 ∧
    3 ^ (2^a-1).factorization 3 ≤ 3 * 3 ^ a.factorization 3 := by
  have big : 1 < 2^a := Nat.one_lt_two_pow ha.ne'
  have sq : 4^a-1 = (2^a+1)*(2^a-1) := by
    rw [show 4=2*2 by decide, mul_pow]
    have h := Nat.sub_add_cancel big.le
    nlinarith [Nat.sub_add_cancel (show 1 ≤ 2^a*2^a from Nat.mul_pos (by positivity) (by positivity))]
  have nz : 4^a-1 ≠ 0 := by rw [sq]; exact mul_ne_zero (by positivity) (by omega)
  have val := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide : Odd 3) (by decide) (by decide) (by decide) ha.ne'
  have exactVal : (4^a-1).factorization 3 = 1 + a.factorization 3 := by
    simpa [Nat.factorization_def _ Nat.prime_three, padicValNat.self, one_pow] using val
  have bound (t : ℕ) (hd : t ∣ 4^a-1) :
      3 ^ t.factorization 3 ≤ 3 * 3 ^ a.factorization 3 := by
    have tn := (Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero nz)).ne'
    have tle := (Nat.factorization_le_iff_dvd tn nz).mpr hd 3
    rw [exactVal] at tle
    simpa [pow_add, Nat.mul_comm] using (Nat.pow_le_pow_right (by decide : 0 < 3) tle)
  constructor
  · apply bound
    rw [sq]
    exact dvd_mul_right _ _
  · apply bound
    rw [sq]
    exact dvd_mul_left _ _

theorem fermat_successor_three_part {s : ℕ} (hs : 0 < s) :
    3 ^ (Nat.fermatNumber s + 1).factorization 3 ≤ 9*s := by
  have b : 1 < 2^s := Nat.one_lt_two_pow hs.ne'
  have eqn : Nat.fermatNumber s + 1 = 2 * (2 ^ (2^s-1) + 1) := by
    unfold Nat.fermatNumber
    conv_lhs => rw [← Nat.sub_add_cancel b.le, pow_succ]
    ring
  have f := (three_parts (a := 2^s-1) (by omega)).1
  have g := (three_parts hs).2
  have h : 3 ^ s.factorization 3 ≤ s := Nat.ordProj_le 3 hs.ne'
  rw [eqn, Nat.factorization_mul (by decide) (by positivity), Finsupp.add_apply]
  norm_num [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
  omega

/-- If every prime factor is minus one modulo m, the whole number is a sign modulo m. -/
theorem signed_product (m : ℕ) {n : ℕ} (hn : 0 < n)
    (all : ∀ p, p.Prime → p ∣ n → (p : ZMod m) = -1) :
    (n : ZMod m) = 1 ∨ (n : ZMod m) = -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · simp [one]
    have pr := Nat.minFac_prime one
    obtain ⟨t, eqn⟩ := Nat.minFac_dvd n
    have pos : 0 < t := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at eqn; omega
    have lt : t < n := by nlinarith [pr.two_le, Nat.mul_le_mul_right t pr.two_le]
    have pm := all n.minFac pr (Nat.minFac_dvd n)
    have ht := ih t lt pos (fun p hp hd => all p hp (eqn ▸ hd.trans (dvd_mul_left _ _)))
    rw [eqn, Nat.cast_mul, pm]
    rcases ht with ht | ht <;> simp [ht]

/-- At some Fermat prime divisor the 3-part of its successor is at most 9s. -/
theorem fermat_light_root {s : ℕ} (hs : 0 < s) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.fermatNumber s ∧ 3 ^ (p+1).factorization 3 ≤ 9*s := by
  let F := Nat.fermatNumber s
  let v := (F+1).factorization 3
  let M := 3^(v+1)
  have actual : 3^v ≤ 9*s := fermat_successor_three_part hs
  have hF : 0 < F := (Nat.two_lt_fermatNumber s).trans' (by decide)
  have fm : F % 3 = 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    change (2^(2^(t+1))+1)%3=2
    rw [pow_succ, Nat.mul_comm (2^t) 2, pow_mul]
    have mod4 : 4^(2^t) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    norm_num only [Nat.reducePow, Nat.add_mod, mod4]
  by_contra! no
  have high (p : ℕ) (hp : p.Prime) (hd : p ∣ F) : M ∣ p+1 := by
    apply (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr
    have h := no p hp hd
    have hlt : 3^v < 3^(p+1).factorization 3 := lt_of_le_of_lt actual h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
  have signs := signed_product M hF (fun p hp hd => by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (p+1) M).mpr (high p hp hd))
  rcases signs with plus | minus
  · have md : (3 : ℕ) ∣ M := dvd_pow_self 3 (Nat.succ_ne_zero v)
    have h := (ZMod.natCast_eq_natCast_iff F 1 M).mp (by simpa using plus)
    have h3 := h.of_dvd md
    change F%3=1%3 at h3
    omega
  · have h : M ∣ F+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; rw [minus]; ring)
    exact (Nat.pow_succ_factorization_not_dvd (Nat.succ_ne_zero F) Nat.prime_three) h

/-- Bounded ordinary prime factors of multiplicity one contribute at most B!. -/
theorem smooth_bound {m B : ℕ} (hm : m ≠ 0)
    (ordinary : ∀ q, q.Prime → 3 < q → q ∣ m → q ≤ B ∧ ¬ q^2 ∣ m) :
    m ≤ 2 ^ m.factorization 2 * 3 ^ m.factorization 3 * B.factorial := by
  have nz : 2 ^ m.factorization 2 * 3 ^ m.factorization 3 * B.factorial ≠ 0 := by positivity
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
  apply (Nat.factorization_le_iff_dvd hm nz).mp
  intro q
  rw [Nat.factorization_mul (by positivity) (Nat.factorial_ne_zero B), Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply]
  by_cases h2 : q = 2
  · subst q
    rw [Nat.factorization_pow_self Nat.prime_two]
    omega
  by_cases h3 : q = 3
  · subst q
    rw [Nat.factorization_pow_self Nat.prime_three]
    omega
  by_cases z : m.factorization q = 0
  · rw [z]; omega
  have mem : q ∈ m.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr z
  have pr := Nat.prime_of_mem_primeFactors mem
  have ⟨small, simple⟩ := ordinary q pr (by have := pr.two_le; omega) (Nat.dvd_of_mem_primeFactors mem)
  have pos := pr.factorization_pos_of_dvd (Nat.factorial_ne_zero B) (Nat.dvd_factorial pr.pos small)
  have := mt (pr.pow_dvd_iff_le_factorization hm).mpr simple
  omega

theorem bound_from_exponential {x c : ℕ} (h : 2^x ≤ c*x) : x ≤ max 4 c := by
  by_cases small : x ≤ 4
  · exact small.trans (le_max_left ..)
  have sq (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left k hk]
  have bound := (sq x (by omega)).trans h
  exact (Nat.le_of_mul_le_mul_right bound (by omega)).trans (le_max_right ..)

/-- The exact power of two dividing a gives a Fermat factor of the binary seed. -/
theorem fermat_dvd_seed {a : ℕ} (ha : a ≠ 0) :
    Nat.fermatNumber (a.factorization 2) ∣ 2^a+1 := by
  have split := Nat.ordProj_mul_ordCompl_eq_self a 2
  have odd := (Nat.coprime_ordCompl Nat.prime_two ha).odd_of_left
  have lift := odd.nat_add_dvd_pow_add_pow (2^(2^a.factorization 2)) 1
  rw [one_pow, ← pow_mul, split] at lift
  exact lift

/-- The squarefree ordinary components in the unitary balance control both
the seed and each of its prime divisors' successors. -/
theorem simple_seed_and_shifts {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (high : 500 < n.factorization 3) :
    (∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ 2^(padicValNat 2 n)+1) ∧
    (∀ p : ℕ, p.Prime → 3 < p → p ∣ 2^(padicValNat 2 n)+1 →
      ∀ q : ℕ, q.Prime → 3 < q → ¬ q*q ∣ p+1) := by
  have nz := perfect.2.ne'
  have three : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),nz⟩
  have simple (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (h3 : p ≠ 3) :
      n.factorization p = 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have pos := pr.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hp)
    have bound : ¬ 2 ≤ n.factorization p :=
      fun h => h3 ((repeated p).mp ⟨pr,h2,(pr.pow_dvd_iff_le_factorization nz).mpr h⟩)
    omega
  obtain ⟨primes, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one perfect three (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  obtain ⟨_, member, _, _, seed, shift, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts primes
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_three_pow balance
  have out {p : ℕ} (hp : 3 < p) : p ∉ ({3} : Finset ℕ) := by simp; omega
  exact ⟨fun q hq h => seed q hq (by omega) (out h),
    fun p hp h hd q hq h' => shift q hq (by omega) (out h') p
      (member p hp (by omega) (out h) hd)⟩

theorem fermat_factor_size {s p : ℕ} (hs : 1 < s) (hp : p.Prime) (hd : p ∣ Nat.fermatNumber s) :
    3 < p ∧ 2^s ≤ p+1 ∧ (p+1).factorization 2 ≤ 1 := by
  obtain ⟨k, form⟩ := Nat.fermat_primeFactors_one_lt s p hs hp hd
  have kpos : 1 ≤ k := by
    by_contra! h
    have kz : k = 0 := by omega
    exact hp.ne_one (by simpa [kz] using form)
  have eqn : p = (k*2^s)*4+1 := by rw [form, pow_add]; ring
  have low := Nat.mul_le_mul_right (2^s) kpos
  have pos : 0 < 2^s := by positivity
  refine ⟨by omega, by omega, ?_⟩
  by_contra! big
  obtain ⟨j,hj⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr big
  norm_num at hj
  omega

/-- A bound on the ordinary children of a minimizing Fermat factor gives an
explicit bound for its index. -/
theorem bound_level {s C p : ℕ} (hs : 1 < s) (hp : p.Prime) (hd : p ∣ Nat.fermatNumber s)
    (minimal : ∀ r : ℕ, r.Prime → r ∣ Nat.fermatNumber s →
      (p+1).factorization 3 ≤ (r+1).factorization 3)
    (children : ∀ q, q.Prime → 3 < q → q ∣ p+1 → q ≤ C ∧ ¬ q^2 ∣ p+1) :
    s ≤ max 4 (18*C.factorial) := by
  obtain ⟨r, hr, hd', light⟩ := fermat_light_root (by omega : 0 < s)
  have small3 := (Nat.pow_le_pow_right (by decide : 0 < 3) (minimal r hr hd')).trans light
  obtain ⟨_, base, small2⟩ := fermat_factor_size hs hp hd
  have pow2 : 2^(p+1).factorization 2 ≤ 2 := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) small2
  have total := smooth_bound (Nat.succ_ne_zero p) children
  apply bound_from_exponential
  calc
    2^s ≤ p+1 := base
    _ ≤ 2^(p+1).factorization 2 * 3^(p+1).factorization 3 * C.factorial := total
    _ ≤ 2*(9*s)*C.factorial := Nat.mul_le_mul_right _ (Nat.mul_le_mul pow2 small3)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1.H1 := by
  classical
  intro hfixed hchildren
  obtain ⟨C, hC⟩ := hchildren
  choose B hB using hfixed
  let S := max 4 (18*C.factorial)
  let R := max ((Finset.range (S+1)).sup B) (Nat.fermatNumber S)
  refine ⟨max 4 (3*R.factorial), ?_⟩
  intro n perfect repeated high sieveE sieveA parity miss
  let a := padicValNat 2 n
  let s := a.factorization 2
  change a ≤ _
  by_cases zero : a = 0
  · simp [zero]
  have seed : Nat.fermatNumber s ∣ 2^a+1 := fermat_dvd_seed zero
  obtain ⟨seedSimple, shiftSimple⟩ := simple_seed_and_shifts perfect repeated high
  have level : s ≤ S := by
    by_cases small : s ≤ 1
    · exact (show s ≤ 4 by omega).trans (le_max_left ..)
    obtain ⟨p, hp, hd, minimal, size⟩ := hC n perfect repeated high sieveE sieveA parity miss
      (by omega : 1 < s)
    have large := (fermat_factor_size (by omega : 1 < s) hp hd).1
    apply bound_level (by omega : 1 < s) hp hd minimal
    intro q hq big qd
    refine ⟨size q hq big qd (fun path => miss ⟨p, hp, large, hd.trans seed,
      path.head ⟨hq,big,qd⟩⟩), ?_⟩
    simpa [pow_two] using shiftSimple p hp large (hd.trans seed) q hq big
  have fixed := hB s n perfect repeated high sieveE sieveA parity miss rfl
  have every (q : ℕ) (hq : q.Prime) (big : 3 < q) (qd : q ∣ 2^a+1) :
      q ≤ R ∧ ¬ q^2 ∣ 2^a+1 := by
    refine ⟨?_, by simpa [a,pow_two] using seedSimple q hq big⟩
    by_cases divides : q ∣ Nat.fermatNumber s
    · exact ((Nat.le_of_dvd (by have := Nat.two_lt_fermatNumber s; omega) divides).trans
        (Nat.fermatNumber_mono level)).trans (le_max_right ..)
    · exact ((fixed q hq big qd divides).trans (Finset.le_sup (f := B)
        (Finset.mem_range.mpr (by omega : s < S+1)))).trans (le_max_left ..)
  have total := smooth_bound (Nat.succ_ne_zero (2^a)) every
  have odd : ¬ 2 ∣ 2^a+1 := by have := dvd_pow_self 2 zero; omega
  rw [Nat.factorization_eq_zero_of_not_dvd odd, pow_zero, one_mul] at total
  have upper := (three_parts (Nat.pos_of_ne_zero zero)).1
  have hproj : 3^a.factorization 3 ≤ a := Nat.ordProj_le 3 zero
  apply bound_from_exponential
  calc
    2^a ≤ 2^a+1 := Nat.le_succ _
    _ ≤ 3^(2^a+1).factorization 3 * R.factorial := total
    _ ≤ (3*a)*R.factorial :=
      Nat.mul_le_mul_right _ (upper.trans (Nat.mul_le_mul_left _ hproj))
    _ = _ := by ring

/-- The original bound also supplies both local bounds. -/
theorem necessary
    (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1.H1) :
    H1 ∧ H2 := by
  classical
  obtain ⟨A, hA⟩ := original
  constructor
  · intro s
    refine ⟨2^A+1, ?_⟩
    intro n
    dsimp only
    intro perfect repeated high sieveE sieveA parity miss _ p _ _ hd _
    have bound := hA n perfect repeated high sieveE sieveA parity miss
    exact (Nat.le_of_dvd (Nat.succ_pos _) hd).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) bound) 1)
  · refine ⟨2^A+2, ?_⟩
    intro n
    dsimp only
    intro perfect repeated high sieveE sieveA parity miss hs
    let a := padicValNat 2 n
    let s := a.factorization 2
    change 1 < s at hs
    obtain ⟨r, pr, rd, _⟩ := fermat_light_root (by omega : 0 < s)
    let F := Nat.fermatNumber s
    have nz : F ≠ 0 := by have := Nat.two_lt_fermatNumber s; dsimp [F]; omega
    have nonempty : F.primeFactors.Nonempty := ⟨r, Nat.mem_primeFactors.mpr ⟨pr, rd, nz⟩⟩
    obtain ⟨p, pm, least⟩ := F.primeFactors.exists_min_image (fun q => (q+1).factorization 3) nonempty
    have pd := Nat.dvd_of_mem_primeFactors pm
    refine ⟨p, Nat.prime_of_mem_primeFactors pm, pd,
      fun t ht hd => least t (Nat.mem_primeFactors.mpr ⟨ht, hd, nz⟩), ?_⟩
    intro q _ _ qd _
    have a0 : a ≠ 0 := by intro z; simp [s, z] at hs
    have low := Nat.le_of_dvd (Nat.succ_pos _) (pd.trans (fermat_dvd_seed a0))
    have bound : a ≤ A := hA n perfect repeated high sieveE sieveA parity miss
    have growth := Nat.pow_le_pow_right (by decide : 0 < 2) bound
    have size := Nat.le_of_dvd (Nat.succ_pos p) qd
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H2_R1_H1_R1
