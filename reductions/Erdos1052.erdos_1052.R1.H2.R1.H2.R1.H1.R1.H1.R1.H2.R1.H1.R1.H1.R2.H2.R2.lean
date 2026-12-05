import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

/-!
# Prime-power orders at simple divisors of a unitary perfect number

Write the exponent of two as `a = 2^t u` with `u` odd, and put
`b = 2^(2^t)`. The two product bounds give at most 9534 repeated odd
primes and at least one below 50 billion. For large t, a distinct repeated
prime occurs to odd multiplicity in the t-th Fermat number.

For every odd prime power `p^j` dividing u, a prime divisor of n detects
exact order `p^j` for `-b`. Lifting the exponent proves the existence of a
new prime at each level. Distinct orders require distinct primes. A bound
on the orders at simple primes therefore leaves at most 9534 further
levels in total. A bound on the first-level indices with only repeated
witnesses controls the remaining prime bases. If both bounds are at most
`M ≥ 1`, each such level costs one factor at most M and `u ≤ M! * M^9534`.

The three estimates below concern the Fermat index, those first-level
indices, and orders at simple primes. The final bound follows by prime
factorization. The product comparison uses the merged Erdos1052C7 lemmas.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (prod_one_add_mul_le one_sub_sum_mul_prod_le)

/-- The lower product bound and the cardinality in the denominator of the
upper product restrict both the number of repeated primes and their minimum. -/
theorem support_bounds {S : Finset ℕ} (size : ∀ z ∈ S, S.card+3 ≤ z)
    (adm : ∏ z ∈ S, (((z : ℚ)+1)/(z-2-(S.card : ℚ))) ≤ 2101/2097)
    (thick : 1000001/1000000 < ∏ z ∈ S, (1+5/(z : ℚ))) :
    S.card ≤ 9534 ∧ ∃ z ∈ S, z < 50000000000 := by
  have card : S.card ≤ 9534 := by
    by_contra! big
    have sc : (9535 : ℚ) ≤ S.card := by exact_mod_cast big
    have strong : ∏ z ∈ S, (1+9538/(z : ℚ)) ≤ 2101/2097 := by
      refine (Finset.prod_le_prod (fun z _ => by positivity) (fun z hz => ?_)).trans adm
      have cap : (S.card : ℚ)+3 ≤ z := by exact_mod_cast size z hz
      have zp : (0 : ℚ) < z := by linarith
      rw [show 1+9538/(z : ℚ) = (z+9538)/z by field_simp]
      apply (div_le_div_iff₀ zp (by linarith)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr sc) zp.le]
    have scaled := prod_one_add_mul_le S (fun z => 9538/(z : ℚ)) (5/9538)
      (by norm_num) (by norm_num) (fun _ _ => by positivity)
    have cancel (z : ℕ) : (5/9538 : ℚ) * (9538/z) = 5/z := by ring
    simp only [cancel] at scaled
    linarith
  refine ⟨card, ?_⟩
  by_contra! large
  let W := ∏ z ∈ S, (1+5/(z : ℚ))
  let s := ∑ z ∈ S, 5/(z : ℚ)
  have Wlo : (1000001 : ℚ)/1000000 < W := thick
  have ss : s ≤ 9534*(5/50000000000 : ℚ) := by
    calc s ≤ ∑ _z ∈ S, (5/50000000000 : ℚ) := by
           exact Finset.sum_le_sum fun z hz => div_le_div_of_nonneg_left (by norm_num)
             (by norm_num) (by exact_mod_cast large z hz)
         _ = (S.card : ℚ)*(5/50000000000) := by simp
         _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by norm_num)
  have lim : (1-s)*W ≤ 1 := one_sub_sum_mul_prod_le S (fun z => 5/(z : ℚ))
    (fun _ _ => by positivity)
  have low := mul_le_mul_of_nonneg_right
    (show (1-9534*(5/50000000000 : ℚ)) ≤ 1-s by linarith) (by linarith : 0 ≤ W)
  linarith

/-- For an odd prime power level, the higher shifted power has a prime
divisor absent from the preceding one. If all its primes were old, lifting
the exponent would allow the higher number to grow by at most a factor p. -/
theorem new_prime_at_level {b p : ℕ} (hb : 4 ≤ b) (be : Even b)
    (hp : p.Prime) (po : Odd p) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ∣ b ^ (p ^ (j+1)) + 1 ∧ ¬ r ∣ b ^ (p^j) + 1 := by
  let x := b^(p^j)
  have ep := pow_pos hp.pos j
  have hx : 4 ≤ x := hb.trans (Nat.le_self_pow ep.ne' b)
  have xe : Even x := be.pow_of_ne_zero ep.ne'
  have grow (k : ℕ) (hk : 3 ≤ k) : k*(x+1) < x^k+1 := by
    induction k, hk using Nat.le_induction with
    | base => nlinarith [Nat.mul_le_mul (show 4 ≤ x from hx) hx]
    | succ k hk ih =>
      rw [pow_succ]
      have xk : x ≤ x^k := Nat.le_self_pow (by omega) _
      nlinarith [Nat.mul_le_mul hx xk]
  have h3 : 3 ≤ p := by have := hp.two_le; have := po.not_two_dvd_nat; omega
  rw [pow_succ p j, pow_mul]
  change ∃ r : ℕ, r.Prime ∧ r ∣ x^p+1 ∧ ¬r ∣ x+1
  by_contra! none
  have d : x^p+1 ∣ (x+1)*p := by
    apply (Nat.factorization_le_iff_dvd (by positivity) (by positivity [hp.pos])).mp
    intro r
    by_cases hr : r ∈ (x^p+1).primeFactors
    · have rp := Nat.prime_of_mem_primeFactors hr
      have dr := Nat.dvd_of_mem_primeFactors hr
      have dx := none r rp dr
      have ro : Odd r := (xe.add_one.of_dvd_nat dx)
      have rx : ¬r ∣ x := fun h => rp.not_dvd_one ((Nat.dvd_add_right h).mp dx)
      let : Fact r.Prime := ⟨rp⟩
      have lift := padicValNat.pow_add_pow (y := 1) ro dx rx po
      rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply]
      simpa only [one_pow, Nat.factorization_def _ rp] using lift.le
    · have hz : (x^p+1).factorization r = 0 := by
        simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] using hr
      rw [hz]
      exact Nat.zero_le _
  have le := Nat.le_of_dvd (by positivity [hp.pos]) d
  nlinarith [grow p h3]

/-- The new prime detects the exact power of p as a multiplicative order. -/
theorem order_at_level {b p r j : ℕ} (hp : p.Prime) (po : Odd p)
    (high : r ∣ b^(p^(j+1)) + 1) (low : ¬r ∣ b^(p^j) + 1) :
    orderOf (-(b : ZMod r)) = p^(j+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have test (i : ℕ) : (-(b : ZMod r))^(p^i) = 1 ↔ r ∣ b^(p^i)+1 := by
    rw [(po.pow (n := i)).neg_pow, ← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  exact orderOf_eq_prime_pow (fun h => low ((test _).mp h)) ((test _).mpr high)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem exponent_one {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hd : q ∣ n)
    (single : ¬q^2 ∣ n) : n.factorization q = 1 := by
  have lo := hq.factorization_pos_of_dvd hn hd
  have hi := mt (hq.pow_dvd_iff_le_factorization hn).mpr single
  omega

theorem two_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n) :
    (2^(padicValNat 2 n)+1) *
      (∏ q ∈ n.primeFactors.erase 2, (1+q^(n.factorization q))) = 2*n := by
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  have h := Finset.mul_prod_erase n.primeFactors (fun q => 1+q^n.factorization q) mem
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (2^_),
    prod_eq_two_mul hn] at h
  exact h

theorem seed_divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 0 < padicValNat 2 n) :
    2^(padicValNat 2 n)+1 ∣ n := by
  have cop := Nat.coprime_two_right.mpr ((even_two.pow_of_ne_zero ha.ne').add_one)
  apply cop.dvd_of_dvd_mul_left
  exact ⟨_, (two_component hn ha).symm⟩

/-- An odd prime of multiplicity one can divide only one shifted component. -/
theorem saturated {n l s r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (lo : Odd l) (ls : ¬l^2 ∣ n)
    (sm : s ∈ n.primeFactors) (rm : r ∈ n.primeFactors) (ne : r ≠ s)
    (ds : l ∣ 1+s^n.factorization s) : ¬l ∣ 1+r^n.factorization r := by
  intro dr
  have sub : ({r,s} : Finset ℕ) ⊆ n.primeFactors :=
    Finset.insert_subset rm (Finset.singleton_subset_iff.mpr sm)
  have d := Finset.prod_dvd_prod_of_subset _ _ (fun q => 1+q^n.factorization q) sub
  rw [Finset.prod_pair ne, prod_eq_two_mul hn] at d
  have odd : (l^2).Coprime 2 := (Nat.coprime_two_right.mpr lo).pow_left _
  have both := (Nat.mul_dvd_mul dr ds).trans d
  rw [← pow_two] at both
  exact ls (odd.dvd_of_dvd_mul_left both)

theorem seed_prime_gap {n r : ℕ} (rp : r.Prime) (ro : r ≠ 2)
    (sn : ¬r^2 ∣ n) (rn : r ∣ n) (seed : r ∣ 2^(padicValNat 2 n)+1)
    (sixteen : 16 ∣ padicValNat 2 n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬q^2 ∣ n → q < 68378 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨
      q=8191 ∨ q=16381) : 68378 ≤ r := by
  obtain ⟨v,hv⟩ := sixteen
  have hd : r ∣ (2^v)^(2^4)+1 := by simpa [← pow_mul, hv, Nat.mul_comm] using seed
  obtain ⟨k,hk⟩ := Nat.pow_pow_add_primeFactors_one_lt rp ro hd
  by_contra! small
  have one := gap r rp rn sn small
  norm_num at hk
  rcases one with h|h|h|h|h|h|h|h|h|h|h <;> omega

/-- The six core primes whose unique occurrence is already accounted for cannot
divide the successor of a further simple prime. Its odd half also divides the
cofactor left after removing the full shifted power of two. -/
theorem simple_successor {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (rp : r.Prime) (rn : r ∣ n) (single : ¬r^2 ∣ n)
    (large : 68378 ≤ r)
    (floor : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → 25000 ≤ q)
    (d5 : 5 ∣ n) (d19 : 19 ∣ n) (d223 : 223 ∣ n)
    (d607 : 607 ∣ n) (d3967 : 3967 ∣ n) (d16381 : 16381 ∣ n) :
    r % 3 = 1 ∧ ((r+1)/2).Coprime (3*5*7*19*31*8191) ∧
    (r+1)/2 ∣ n/(2^padicValNat 2 n+1) := by
  have rm := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
  have re := exponent_one hn.2.ne' rp rn single
  have sat (l s : ℕ) (lp : l.Prime) (sp : s.Prime) (ls : 2 < l ∧ l < 25000)
      (ss : 2 < s ∧ s < 25000) (ds : s ∣ n) (dl : l ∣ 1+s) : ¬l ∣ r+1 := by
    have sm := Nat.mem_primeFactors.mpr ⟨sp,ds,hn.2.ne'⟩
    have se := exponent_one hn.2.ne' sp ds (fun h => (Nat.not_le_of_lt ss.2)
      (floor s sp (ne_of_gt ss.1) h))
    have cl := saturated hn (lp.odd_of_ne_two (ne_of_gt ls.1))
      (fun h => (Nat.not_le_of_lt ls.2) (floor l lp (ne_of_gt ls.1) h))
      sm rm (ne_of_gt (ss.2.trans_le ((by decide : 25000 ≤ 68378).trans large)))
      (by simpa only [se, pow_one] using dl)
    simpa only [re, pow_one, Nat.add_comm 1] using cl
  have r2 : r ≠ 2 := ne_of_gt ((by decide : 2 < 68378).trans_le large)
  have r3 : 3 ≠ r := ne_of_lt ((by decide : 3 < 68378).trans_le large)
  have mod_three (v : ℕ) (a : ¬3 ∣ v) (b : ¬3 ∣ v+1) : v%3=1 := by clear * - v a b; omega
  have c3 := sat 3 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) d5 (by norm_num)
  have c5 := sat 5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) d19 (by norm_num)
  have c7 := sat 7 223 (by norm_num) (by norm_num) (by norm_num) (by norm_num) d223 (by norm_num)
  have c19 := sat 19 607 (by norm_num) (by norm_num) (by norm_num) (by norm_num) d607 (by norm_num)
  have c31 := sat 31 3967 (by norm_num) (by norm_num) (by norm_num) (by norm_num) d3967 (by norm_num)
  have c8191 := sat 8191 16381 (by norm_num) (by norm_num) (by norm_num) (by norm_num) d16381 (by norm_num)
  have odd := rp.odd_of_ne_two r2
  have half : 2*((r+1)/2) = r+1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp odd.add_one)
  have cop (l : ℕ) (lp : l.Prime) (nd : ¬l ∣ r+1) : ((r+1)/2).Coprime l := by
    apply Nat.Coprime.symm
    apply lp.coprime_iff_not_dvd.mpr
    intro h
    apply nd
    rw [← half]
    exact h.trans (dvd_mul_left _ _)
  have n3 : ¬3 ∣ r := by
    intro h
    exact r3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp h)
  refine ⟨mod_three r n3 c3, ?_, ?_⟩
  · exact (((((cop 3 (by norm_num) c3).mul_right (cop 5 (by norm_num) c5)).mul_right
      (cop 7 (by norm_num) c7)).mul_right (cop 19 (by norm_num) c19)).mul_right
      (cop 31 (by norm_num) c31)).mul_right (cop 8191 (by norm_num) c8191)
  · have mr := Finset.mem_erase.mpr ⟨r2,rm⟩
    have rem := Finset.dvd_prod_of_mem (fun q => 1+q^n.factorization q) mr
    rw [re,pow_one,Nat.add_comm 1] at rem
    obtain ⟨k,hk⟩ := rem
    have eq := two_component hn ha
    rw [hk,← half] at eq
    have ne : n = (2^padicValNat 2 n+1)*((r+1)/2*k) := by nlinarith only [eq]
    have div : n/(2^padicValNat 2 n+1) = (r+1)/2*k := by
      exact Nat.div_eq_of_eq_mul_right (by positivity) ne
    rw [div]
    exact dvd_mul_right _ _

/-- An integer that is two modulo three has a prime of that class with odd valuation. -/
theorem odd_prime_mod_three {m : ℕ} (hm : m % 3 = 2) :
    ∃ r ∈ m.primeFactors, r % 3 = 2 ∧ Odd (m.factorization r) := by
  by_contra! none
  have nz : m ≠ 0 := by omega
  have red := congrArg (fun x : ℕ => (x : ZMod 3)) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at red
  have each (r : ℕ) (hr : r ∈ m.primeFactors) : (r : ZMod 3)^m.factorization r = 1 := by
    have n0 : r % 3 ≠ 0 := fun zero =>
      (show ¬3 ∣ m by omega) ((Nat.dvd_of_mod_eq_zero zero).trans (Nat.dvd_of_mem_primeFactors hr))
    by_cases two : r % 3 = 2
    · have er := Nat.not_odd_iff_even.mp (none r hr two)
      rw [← ZMod.natCast_mod r 3, two]
      exact er.neg_one_pow (α := ZMod 3)
    · have one : r%3=1 := by have := Nat.mod_lt r (by decide : 0<3); omega
      rw [← ZMod.natCast_mod r 3, one]
      simp
  rw [Finset.prod_eq_one each] at red
  have : m % 3 = 1 := (ZMod.natCast_eq_natCast_iff m 1 3).mp red
  omega

theorem odd_source_of_fermat {n t u r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (decomp : padicValNat 2 n = 2^t*u) (uo : Odd u)
    (rp : r.Prime) (ro : r ≠ 2) (rd : r ∣ Nat.fermatNumber t)
    (fv : Odd ((Nat.fermatNumber t).factorization r)) (ev : Even (n.factorization r)) :
    r ∣ u ∨ ∃ q ∈ n.primeFactors.erase 2, q ≠ r ∧ Odd ((1+q^n.factorization q).factorization r) := by
  by_cases ru : r ∣ u
  · exact Or.inl ru
  right
  have r2 : ¬r ∣ 2 := fun d => ro ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d)
  let : Fact r.Prime := ⟨rp⟩
  have lift := padicValNat.pow_add_pow (x := 2^(2^t)) (y := 1) (rp.odd_of_ne_two ro)
    rd (fun d => r2 (rp.dvd_of_dvd_pow d)) uo
  have sv : Odd ((2^padicValNat 2 n+1).factorization r) := by
    rw [Nat.factorization_def _ rp, decomp, pow_mul]
    rw [one_pow, padicValNat.eq_zero_of_not_dvd ru, add_zero] at lift
    rwa [lift, ← Nat.factorization_def _ rp]
  let T := n.primeFactors.erase 2
  let v (q : ℕ) := (1+q^n.factorization q).factorization r
  have eq := congrArg (fun x : ℕ => x.factorization r) (two_component hn ha)
  have pp : (∏ q ∈ T, (1+q^n.factorization q)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by positivity
  change ((2^padicValNat 2 n+1)*(∏ q ∈ T, (1+q^n.factorization q))).factorization r =
    (2*n).factorization r at eq
  rw [Nat.factorization_mul (by positivity) pp, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q (_ : q ∈ T) => by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd r2, zero_add] at eq
  have someodd : ∃ q ∈ T, Odd (v q) := by
    by_contra! none
    have evenSum := Finset.even_sum v (s := T) (fun q hq => Nat.not_odd_iff_even.mp (none q hq))
    change (2^padicValNat 2 n+1).factorization r + (∑ q ∈ T, v q) = n.factorization r at eq
    rw [Nat.even_iff] at evenSum ev
    rw [Nat.odd_iff] at sv
    omega
  obtain ⟨q,hq,hv⟩ := someodd
  refine ⟨q,hq,?_,hv⟩
  rintro rfl
  have mr := (Finset.mem_erase.mp hq).2
  have e := (rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mr)).ne'
  have nd : ¬q ∣ 1+q^n.factorization q := fun d =>
    rp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q e)).mp d)
  have zero : v q = 0 := Nat.factorization_eq_zero_of_not_dvd nd
  exact Nat.not_odd_zero (zero ▸ hv)

/-- Remove a single prime factor for each prime-power level above M. Its
witness cannot survive in the smaller number, since its exact label no
longer divides the quotient. All remaining prime powers divide M factorial. -/
theorem factorial_bound_of_witnesses (label : ℕ → ℕ) {M u : ℕ} (hM : 1 ≤ M)
    {S : Finset ℕ} (hu : 0 < u) (bases : ∀ p ∈ u.primeFactors, p ≤ M)
    (cover : ∀ p j : ℕ, p.Prime → p^(j+1) ∣ u → M < p^(j+1) →
      ∃ r ∈ S, label r = p^(j+1)) : u ≤ M.factorial * M^S.card := by
  classical
  induction u using Nat.strong_induction_on generalizing S with
  | h u ih =>
    by_cases low : ∀ p ∈ u.primeFactors, p^u.factorization p ≤ M
    · have d : u ∣ M.factorial := by
        apply (Nat.factorization_le_iff_dvd hu.ne' (Nat.factorial_pos _).ne').mp
        intro p
        by_cases pm : p ∈ u.primeFactors
        · apply ((Nat.prime_of_mem_primeFactors pm).pow_dvd_iff_le_factorization
            (Nat.factorial_pos _).ne').mp
          exact Nat.dvd_factorial (pow_pos (Nat.prime_of_mem_primeFactors pm).pos _) (low p pm)
        · have hz : u.factorization p = 0 := by
            simpa only [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] using pm
          simp [hz]
      exact (Nat.le_of_dvd (Nat.factorial_pos _) d).trans (Nat.le_mul_of_pos_right _
        (pow_pos hM _))
    · push Not at low
      obtain ⟨p,pm,high⟩ := low
      have pp := Nat.prime_of_mem_primeFactors pm
      have pd := Nat.dvd_of_mem_primeFactors pm
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (pp.factorization_pos_of_dvd hu.ne' pd).ne'
      rw [hj] at high
      have pj := (pp.pow_dvd_iff_le_factorization hu.ne').mpr hj.ge
      obtain ⟨r,rm,hr⟩ := cover p j pp pj high
      let x := u / p
      have xu : x ∣ u := Nat.div_dvd_of_dvd pd
      have xp : x*p = u := Nat.div_mul_cancel pd
      have xpos : 0 < x := Nat.div_pos (Nat.le_of_dvd hu pd) pp.pos
      have missing : ¬p^(j+1) ∣ x := by
        intro dx
        have extra : p^((j+1)+1) ∣ u := by
          rw [← xp, pow_succ]
          exact Nat.mul_dvd_mul_right dx p
        have le := (pp.pow_dvd_iff_le_factorization hu.ne').mp extra
        omega
      have xbound : x ≤ M.factorial * M^(S.erase r).card := by
        apply ih x (Nat.div_lt_self hu pp.one_lt) xpos
        · intro q qm
          exact bases q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors qm,
            (Nat.dvd_of_mem_primeFactors qm).trans xu, hu.ne'⟩)
        · intro q k qp qd large
          obtain ⟨s,sm,hs⟩ := cover q k qp (qd.trans xu) large
          refine ⟨s,Finset.mem_erase.mpr ⟨?_,sm⟩,hs⟩
          rintro rfl
          exact missing ((hr.symm.trans hs) ▸ qd)
      calc
        u = x*p := xp.symm
        _ ≤ (M.factorial * M^(S.erase r).card)*M := Nat.mul_le_mul xbound (bases p pm)
        _ = M.factorial * M^S.card := by rw [← Finset.card_erase_add_one rm, pow_succ, mul_assoc]

/-- At every level beyond the simple-order bound a repeated prime supplies
the exact order. Bounding the remaining prime bases at the first level is
enough to bound the entire odd part. -/
theorem odd_part_bound {b u M : ℕ} {S : Finset ℕ} (hb : 4 ≤ b) (be : Even b)
    (uo : Odd u) (hM : 1 ≤ M)
    (first : ∀ p : ℕ, p.Prime → p ∣ u →
      (∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S) → p ≤ M)
    (simple : ∀ p j r : ℕ, p.Prime → p^(j+1) ∣ u → r.Prime →
      r ∣ b^(p^(j+1))+1 → ¬r ∣ b^(p^j)+1 → r ∉ S → p^(j+1) ≤ M) :
    u ≤ M.factorial * M^S.card := by
  have up : 0 < u := by obtain ⟨v,hv⟩ := uo; omega
  apply factorial_bound_of_witnesses (fun r => orderOf (-(b : ZMod r))) hM up
  · intro p pm
    have pp := Nat.prime_of_mem_primeFactors pm
    have pd := Nat.dvd_of_mem_primeFactors pm
    by_cases onlyRep : ∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S
    · exact first p pp pd onlyRep
    · push Not at onlyRep
      obtain ⟨r,rp,hi,lo,out⟩ := onlyRep
      simpa using simple p 0 r pp (by simpa using pd) rp
        (by simpa using hi) (by simpa using lo) out
  · intro p j pp pd high
    have po := uo.of_dvd_nat ((dvd_pow_self p (Nat.succ_ne_zero j)).trans pd)
    obtain ⟨r,rp,hi,lo⟩ := new_prime_at_level hb be pp po j
    have mem : r ∈ S := by
      by_contra outside
      exact (Nat.not_le_of_lt high) (simple p j r pp pd rp hi lo outside)
    exact ⟨r,mem,order_at_level pp po hi lo⟩

/-- Bound a large Fermat index using a repeated prime that occurs oddly in
the Fermat number. There is a smaller repeated prime, and the witness either
divides the odd multiplier or has a second source. -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    S.card ≤ 9534 →
    ∀ t u : ℕ, padicValNat 2 n = 2^t*u → Odd u → 34 ≤ t →
    ∀ z ∈ S, z % 3 = 2 → z ∣ Nat.fermatNumber t → Odd ((Nat.fermatNumber t).factorization z) →
    2^(t+2) ∣ z-1 → Even (n.factorization z) →
    (∃ s ∈ S, s < 50000000000 ∧ s < z) →
    (z ∣ u ∨ ∃ q ∈ n.primeFactors.erase 2, q ≠ z ∧ Odd ((1+q^n.factorization q).factorization z)) →
    t ≤ T

/-- For fixed t, bound the odd prime indices p for which every new prime
of the first shifted power at p is repeated in n. -/
def H2 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    S.card ≤ 9534 → (∃ s ∈ S, s < 50000000000) →
    ∀ u : ℕ, padicValNat 2 n = 2^t*u → Odd u →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ u →
    let b := 2^(2^t)
    (∃ r ∈ S, r ∣ b^p+1 ∧ ¬r ∣ b+1 ∧ orderOf (-(b : ZMod r)) = p) →
    (∀ r : ℕ, r.Prime → r ∣ b^p+1 → ¬r ∣ b+1 → r ∈ S) →
    p ≤ B

/-- For fixed t, bound prime-power orders detected by a simple prime.
The odd half of its successor avoids the six saturated core primes and
divides the cofactor remaining after the shifted power of two. -/
def H3 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 64 ≤ padicValNat 2 n →
    1000001 / 1000000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → 16381 ∣ n → ¬ 19423 ∣ n → ¬ 126943 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    S.card ≤ 9534 → (∃ s ∈ S, s < 50000000000) →
    ∀ u : ℕ, padicValNat 2 n = 2^t*u → Odd u →
    ∀ p j r : ℕ, p.Prime → p ≠ 2 → p^(j+1) ∣ u → r.Prime → r ∣ n → ¬r^2 ∣ n →
    let b := 2^(2^t)
    r ∣ b^(p^(j+1))+1 → ¬r ∣ b^(p^j)+1 → orderOf (-(b : ZMod r)) = p^(j+1) →
    68378 ≤ r → r % 3 = 1 → ((r+1)/2).Coprime (3*5*7*19*31*8191) →
    (r+1)/2 ∣ n/(2^padicValNat 2 n+1) → p^(j+1) ≤ B

theorem shifted_dvd {b u d : ℕ} (uo : Odd u) (du : d ∣ u) : b^d+1 ∣ b^u+1 := by
  obtain ⟨k,hk⟩ := du
  have ko := uo.of_dvd_nat (show k ∣ u from hk ▸ dvd_mul_left _ _)
  simpa only [one_pow, ← pow_mul, ← hk] using ko.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2.H2 := by
  classical
  rintro ⟨T,hT⟩ first simple
  choose B hB using first
  choose C hC using simple
  let ts := Finset.range (max 33 T + 1)
  let M := max 1 (ts.sup (fun t => max (B t) (C t)))
  have mpos : 1 ≤ M := le_max_left _ _
  refine ⟨2^(max 33 T) * (M.factorial * M^9534), ?_⟩
  intro n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31 d223 d607 d3967
    large thick thin floor d8191 no7933 d16381 no19423 no126943 gap
  have familyT := hT n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
    d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap
  obtain ⟨card,small⟩ := support_bounds (fun z hz => (size z hz).2) adm thick
  have apos : 0 < padicValNat 2 n := (by decide : 0 < 64).trans_le large
  obtain ⟨t,u,uo,dec⟩ := Nat.exists_eq_two_pow_mul_odd apos.ne'
  have tpos : 0 < t := by
    by_contra! z
    have tz : t = 0 := Nat.eq_zero_of_le_zero z
    rw [tz,pow_zero,one_mul] at dec
    have := uo.not_two_dvd_nat
    exact this ((by decide : 2 ∣ 16).trans (dec ▸ sixteen))
  let b := 2^(2^t)
  have bp : 4 ≤ b := by
    have e : 2^1 ≤ (2 : ℕ)^t := Nat.pow_le_pow_right (by decide) tpos
    exact Nat.pow_le_pow_right (n := 2) (by decide) e
  have be : Even b := even_two.pow_of_ne_zero (pow_ne_zero t (by decide : (2:ℕ) ≠ 0))
  have seed : b^u+1 = 2^(padicValNat 2 n)+1 := by rw [dec,pow_mul]
  have seedn : b^u+1 ∣ n := by rw [seed]; exact seed_divides hn apos
  have floor' (q : ℕ) (pq : q.Prime) (ne : q ≠ 2) (sq : q^2 ∣ n) : 25000 ≤ q :=
    floor q ((hS q).mpr ⟨pq,ne,sq⟩)
  have tbound : t ≤ max 33 T := by
    by_cases high : 34 ≤ t
    · have modF : Nat.fermatNumber t % 3 = 2 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero tpos.ne'
        have step : 2^(2^t) = 4^(2^k) := by
          rw [hk,pow_succ 2 k, Nat.mul_comm (2^k) 2, pow_mul]; rfl
        have one := (show 4 ≡ 1 [MOD 3] by decide).pow (2^k)
        simp only [Nat.ModEq, one_pow, Nat.one_mod] at one
        rw [Nat.fermatNumber, step, Nat.add_mod, one]
      obtain ⟨r,mem,rmod,rv⟩ := odd_prime_mod_three modF
      have rp := Nat.prime_of_mem_primeFactors mem
      have rd := Nat.dvd_of_mem_primeFactors mem
      obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt t r ((by decide : 1 < 34).trans_le high) rp rd
      have kpos : 1 ≤ k := by
        by_contra! h
        have kz : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
        rw [kz,zero_mul,zero_add] at hk
        exact rp.ne_one hk
      have big : 50000000000 ≤ r := by
        calc
          50000000000 ≤ (2:ℕ)^36 := by decide
          _ ≤ 2^(t+2) := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right high 2)
          _ = 1*2^(t+2) := (one_mul _).symm
          _ ≤ k*2^(t+2) := Nat.mul_le_mul_right _ kpos
          _ ≤ r := hk ▸ Nat.le_succ _
      have fd : Nat.fermatNumber t ∣ b^u+1 := by
        simpa only [Nat.fermatNumber,b,one_pow] using uo.nat_add_dvd_pow_add_pow (x := b) (y := 1)
      have rd' := rd.trans fd
      have rn := rd'.trans seedn
      have r2 : r ≠ 2 := ne_of_gt ((by decide : 2 < 50000000000).trans_le big)
      have rm : r ∈ S := by
        apply (hS r).mpr
        refine ⟨rp,r2,?_⟩
        by_contra single
        have sc := simple_successor hn apos rp rn single ((by decide : 68378 ≤ 50000000000).trans big) floor' d5 d19 d223 d607 d3967 d16381
        exact (by decide : (1:ℕ) ≠ 2) (sc.1.symm.trans rmod)
      have even := (residue S (by rfl) (fun z hz => ⟨((hS z).mp hz).1,size z hz⟩) adm).2 r rm rmod
      obtain ⟨s,sm,sl⟩ := small
      have cong : 2^(t+2) ∣ r-1 := ⟨k,by rw [hk]; simp [Nat.mul_comm]⟩
      exact (familyT card t u dec uo high r rm rmod rd rv cong even
        ⟨s,sm,sl,sl.trans_le big⟩ (odd_source_of_fermat hn apos dec uo rp r2 rd rv even)).trans
          (le_max_right _ _)
    · exact (Nat.le_of_lt_succ (Nat.lt_of_not_ge high)).trans (le_max_left _ _)
  have mcap : max (B t) (C t) ≤ M :=
    (Finset.le_sup (f := fun s => max (B s) (C s)) (s := ts)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le tbound))).trans (le_max_right _ _)
  have applyB := hB t n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
    d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap card small u dec uo
  have applyC := hC t n hn nsq S hS size adm four d3 d5 d7 d19 residue sixteen rem64 d31
    d223 d607 d3967 large thick thin floor d8191 no7933 d16381 no19423 no126943 gap card small u dec uo
  have ubound : u ≤ M.factorial * M^S.card := by
    apply odd_part_bound bp be uo mpos
    · intro p pp pd onlyRep
      have po := uo.of_dvd_nat pd
      obtain ⟨r,rp,hi,lo⟩ := new_prime_at_level bp be pp po 0
      have hi' : r ∣ b^p+1 := by simpa using hi
      have lo' : ¬r ∣ b+1 := by simpa using lo
      have ord : orderOf (-(b : ZMod r)) = p := by simpa using order_at_level pp po hi lo
      have bound := applyB p pp (po.ne_two_of_dvd_nat (dvd_refl p)) pd
        ⟨r,onlyRep r rp hi' lo',hi',lo',ord⟩ onlyRep
      exact bound.trans ((le_max_left _ _).trans mcap)
    · intro p j r pp pd rp hi lo outside
      have pd' : p ∣ u := (dvd_pow_self p (Nat.succ_ne_zero j)).trans pd
      have po := uo.of_dvd_nat pd'
      have rs := hi.trans (shifted_dvd uo pd)
      have rn := rs.trans seedn
      have r2 := (be.pow_of_ne_zero (pow_ne_zero _ pp.ne_zero)).add_one.ne_two_of_dvd_nat hi
      have single : ¬r^2 ∣ n := fun sq => outside ((hS r).mpr ⟨rp,r2,sq⟩)
      have gapr := seed_prime_gap rp r2 single rn (seed ▸ rs) sixteen gap
      obtain ⟨mod3,coprime,cofactor⟩ := simple_successor hn apos rp rn single gapr floor'
        d5 d19 d223 d607 d3967 d16381
      have bound := applyC p j r pp (po.ne_two_of_dvd_nat (dvd_refl p)) pd rp rn single
        hi lo (order_at_level pp po hi lo) gapr mod3 coprime cofactor
      exact bound.trans ((le_max_right _ _).trans mcap)
  rw [dec]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) tbound)
    (ubound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right mpos card)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R2
