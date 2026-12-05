import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Central
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2

open Finset

private theorem factorial_low_digit {p : ℕ} (hp : p.Prime) (u : ℕ) {r : ℕ} (hr : r < p) :
    (p * u + r).factorial.factorization p = u.factorial.factorization p + u := by
  induction r with
  | zero => simpa using (Nat.factorization_factorial_mul (n := u) hp)
  | succ r ih =>
    have hd : ¬p ∣ p * u + (r + 1) := by
      intro h
      have z := Nat.mod_eq_zero_of_dvd h
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr] at z
      omega
    rw [show p * u + (r + 1) = (p * u + r) + 1 by omega, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬p ∣ p * u + r + 1 by simpa only [Nat.add_assoc] using hd), zero_add]
    exact ih (by omega)

private theorem factorial_quotient {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = (n / p).factorial.factorization p + n / p := by
  have h := factorial_low_digit hp (n / p) (Nat.mod_lt n hp.pos)
  rwa [Nat.div_add_mod] at h

private theorem double_factorial (p n : ℕ) :
    n.centralBinom.factorization p + 2 * n.factorial.factorization p = (2 * n).factorial.factorization p := by
  have base : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [Nat.centralBinom_eq_two_mul_choose, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have v := congrArg (fun m : ℕ => m.factorization p) base
  rw [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.centralBinom_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Finsupp.add_apply] at v
  omega

/-- Strip one low digit, including all carries that propagate into the quotient. -/
theorem central_digit {p : ℕ} (hp : p.Prime) (u : ℕ) {r : ℕ} (hr : r < p) :
    (p * u + r).centralBinom.factorization p = u.centralBinom.factorization p +
      (if p ≤ 2 * r then 1 + (2 * u + 1).factorization p else 0) := by
  have v := double_factorial p (p * u + r)
  rw [factorial_low_digit hp u hr] at v
  have hi := double_factorial p u
  split_ifs with h
  · have rr : 2 * r - p < p := by omega
    have two : 2 * (p * u + r) = p * (2 * u + 1) + (2 * r - p) := by
      calc 2 * (p * u + r) = p * (2 * u) + 2 * r := by ring
           _ = _ := by rw [Nat.mul_add, mul_one]; omega
    rw [two, factorial_low_digit hp _ rr, Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply] at v
    omega
  · have two : 2 * (p * u + r) = p * (2 * u) + 2 * r := by ring
    rw [two, factorial_low_digit hp _ (by omega)] at v
    omega

private theorem falling_factorial_balance {n L : ℕ} (h : L ≤ n) (p : ℕ) :
    (n - L).factorial.factorization p + (n.descFactorial L).factorization p = n.factorial.factorization p := by
  have v := congrArg (fun x : ℕ => x.factorization p) (Nat.factorial_mul_descFactorial h)
  rwa [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.descFactorial_pos.mpr h).ne',
    Finsupp.add_apply] at v

/-- The multiples of p in the block become a consecutive shorter block after division. -/
theorem falling_digit {p n L : ℕ} (hp : p.Prime) (h : L ≤ n) :
    let b := n / p - (n - L) / p
    (n.descFactorial L).factorization p = b + ((n / p).descFactorial b).factorization p := by
  intro b
  have leq : (n - L) / p ≤ n / p := Nat.div_le_div_right (Nat.sub_le _ _)
  have smaller : b ≤ n / p := Nat.sub_le _ _
  have endpt : n / p - b = (n - L) / p := by dsimp [b]; omega
  have L1 := falling_factorial_balance h p
  have L2 := falling_factorial_balance smaller p
  rw [endpt] at L2
  rw [factorial_quotient hp (n - L), factorial_quotient hp n] at L1
  dsimp [b] at *
  omega

theorem carry_count {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ((Icc 1 (Nat.log p (2 * n))).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =
      n.centralBinom.factorization p := by
  have h := Nat.factorization_choose' (n := n) (k := n) hp (Nat.lt_succ_self (Nat.log p (n + n)))
  simpa [Nat.centralBinom, two_mul, Finset.Ico_add_one_right_eq_Icc] using h.symm

theorem falling_sum {p n : ℕ} (hp : p.Prime) {L : ℕ} (hn : L ≤ n) :
    ∑ i ∈ range L, padicValNat p (n - i) = (n.descFactorial L).factorization p := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, Nat.descFactorial_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Finsupp.add_apply, Nat.factorization_def _ hp, ih (by omega), Nat.add_comm]


/-- Appending a block of h base-p digits to u separates the factorial valuation into
the contribution of u!, that of r!, and u full blocks of length p^h. -/
theorem factorial_chunk {p : ℕ} (hp : p.Prime) (h u : ℕ) {r : ℕ} (hr : r < p ^ h) :
    (p ^ h * u + r).factorial.factorization p =
      r.factorial.factorization p + u.factorial.factorization p + u * (p ^ h).factorial.factorization p := by
  induction h generalizing r with
  | zero =>
    have eq : r = 0 := by simpa only [pow_zero, Nat.lt_one_iff] using hr
    simp [eq]
  | succ h ih =>
    have low : r / p < p ^ h := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_succ] using hr)
    have rmod := Nat.mod_lt r hp.pos
    have e : p ^ (h + 1) * u + r = p * (p ^ h * u + r / p) + r % p := by
      calc _ = p * (p ^ h * u) + (p * (r / p) + r % p) := by rw [Nat.div_add_mod, pow_succ]; ring
           _ = _ := by ring
    have tr := factorial_quotient hp r
    have size : (p ^ (h + 1)).factorial.factorization p = (p ^ h).factorial.factorization p + p ^ h := by
      rw [pow_succ', Nat.factorization_factorial_mul hp]
    rw [e, factorial_low_digit hp _ rmod, ih low, size, tr]
    ring

/-- The only interaction between two blocks of digits is a carry from twice the
low block. Its extra length is the valuation of twice the high block plus one. -/
theorem central_chunk {p : ℕ} (hp : p.Prime) (h u : ℕ) {r : ℕ} (hr : r < p ^ h) :
    (p ^ h * u + r).centralBinom.factorization p = u.centralBinom.factorization p +
      r.centralBinom.factorization p + (if p ^ h ≤ 2 * r then (2 * u + 1).factorization p else 0) := by
  let D := p ^ h
  have big := double_factorial p (D * u + r)
  rw [factorial_chunk hp h u hr] at big
  have cv := double_factorial p u
  have cr := double_factorial p r
  change (D * u + r).centralBinom.factorization p = _ at ⊢
  by_cases cross : D ≤ 2 * r
  · have rem : 2 * r - D < p ^ h := by change _ < D; change r < D at hr; omega
    have e : 2 * (D * u + r) = D * (2 * u + 1) + (2 * r - D) := by
      calc _ = D * (2 * u) + 2 * r := by ring
           _ = _ := by rw [Nat.mul_add, mul_one]; omega
    have e' : 2 * r = D * 1 + (2 * r - D) := by rw [mul_one]; omega
    rw [e, factorial_chunk hp h (2 * u + 1) rem] at big
    rw [e', factorial_chunk hp h 1 rem] at cr
    simp only [Nat.factorial_one, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, add_zero, one_mul] at cr
    have suc : (2 * u + 1).factorial.factorization p =
        (2 * u + 1).factorization p + (2 * u).factorial.factorization p := by
      rw [Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.add_apply]
    rw [suc, Nat.add_mul, one_mul] at big
    rw [if_pos cross]
    nlinarith only [big, cv, cr]
  · have low : 2 * r < p ^ h := by change 2 * r < D; omega
    have e : 2 * (D * u + r) = D * (2 * u) + 2 * r := by ring
    rw [e, factorial_chunk hp h (2 * u) low] at big
    rw [if_neg cross, add_zero]
    nlinarith only [big, cv, cr]


theorem stable_block {p L r h : ℕ} (hp : p.Prime) (low : L ≤ r) (hr : r < p ^ h) (u : ℕ) :
    ((p ^ h * u + r).descFactorial L).factorization p = (r.descFactorial L).factorization p := by
  have hu : L ≤ p ^ h * u + r := by omega
  have s := falling_factorial_balance hu p
  have t := falling_factorial_balance low p
  have sub : p ^ h * u + r - L = p ^ h * u + (r - L) := Nat.add_sub_assoc low _ 
  rw [sub, factorial_chunk hp h u (show r - L < p ^ h by omega), factorial_chunk hp h u hr] at s
  omega

/-- A residue certifies the prime inequality for every lift exactly when the whole
block lies in the nonzero residues and the residue representative itself passes. -/
theorem all_lifts_iff {p h L r : ℕ} (hp : p.Prime) (size : L ≤ p ^ h) (hr : r < p ^ h) :
    (∀ u : ℕ, L ≤ p ^ h * u + r →
      ((p ^ h * u + r).descFactorial L).factorization p ≤ (p ^ h * u + r).centralBinom.factorization p) ↔
    (L ≤ r ∧ (r.descFactorial L).factorization p ≤ r.centralBinom.factorization p) := by
  constructor
  · intro all
    have low : L ≤ r := by
      by_contra! bad
      let m := r.centralBinom.factorization p + (1 : ℕ).centralBinom.factorization p + 1
      have mp : 0 < m := by dsimp [m]; omega
      have powpos : 0 < p ^ m := pow_pos hp.pos _
      have aligned : L ≤ p ^ h * p ^ m + r := by
        have := Nat.mul_le_mul_left (p ^ h) (show 1 ≤ p ^ m by omega)
        simp only [mul_one] at this
        omega
      have deep : h + m ≤ ((p ^ h * p ^ m + r).descFactorial L).factorization p := by
        have bound := Finset.single_le_sum (s := range L) (f := fun i : ℕ => padicValNat p (p ^ h * p ^ m + r - i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr bad)
        rw [falling_sum hp aligned, ← Nat.factorization_def _ hp, Nat.add_sub_cancel,
          ← pow_add, Nat.factorization_pow_self hp] at bound
        simpa only [pow_add] using bound
      have one : (p ^ m).centralBinom.factorization p = (1 : ℕ).centralBinom.factorization p := by
        have e := central_chunk hp m 1 (r := 0) powpos
        simpa [Nat.centralBinom, hp.ne_zero] using e
      have div : p ∣ 2 * p ^ m := dvd_mul_of_dvd_right (dvd_pow_self p mp.ne') _
      have nd : ¬p ∣ 2 * p ^ m + 1 := fun d => hp.not_dvd_one ((Nat.dvd_add_right div).mp d)
      have high := all (p ^ m) aligned
      rw [central_chunk hp h (p ^ m) hr, one, Nat.factorization_eq_zero_of_not_dvd nd, ite_self, add_zero] at high
      have impossible := deep.trans high
      dsimp only [m] at impossible
      omega
    exact ⟨low, by simpa only [mul_zero, zero_add] using all 0 (by simpa only [mul_zero, zero_add] using low)⟩
  · rintro ⟨low, bound⟩ u _
    rw [stable_block hp low hr, central_chunk hp h u hr]
    omega


/-- At a prime larger than the offset, the valuation in the shifted number is
covered by the stripped cofactor, with exactly one credit when twice the offset reaches p. -/
theorem stripped_test {p i e : ℕ} (hp : p.Prime) (hi : i < p) (he : 0 < e) (u : ℕ) :
    (e ≤ (p ^ e * u + i).centralBinom.factorization p) ↔
      e ≤ u.centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) := by
  have pe : p ≤ p ^ e := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
  have si : i.centralBinom.factorization p = (if p ≤ 2 * i then 1 else 0) := by
    have v := central_digit hp 0 hi
    simpa [Nat.centralBinom] using v
  rw [central_chunk hp e u (hi.trans_le pe), si]
  by_cases crossing : p ^ e ≤ 2 * i
  · have small : e = 1 := by
      by_contra! no
      have sq : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
      have two : 2 * p ≤ p ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right p hp.two_le
      omega
    rw [if_pos crossing, if_pos (pe.trans crossing), small]
    omega
  · rw [if_neg crossing, add_zero]

private theorem stripped_factor {n p i : ℕ} (hp : p.Prime) (positive : i < n) (small : i < p)
    (divides : p ∣ n - i) :
    (padicValNat p (n - i) ≤ n.centralBinom.factorization p) ↔
      (let e := (n - i).factorization p
       e ≤ ((n - i) / p ^ e).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0)) := by
  let e := (n - i).factorization p
  have pe : 0 < e := hp.factorization_pos_of_dvd (by omega) divides
  have mul : p ^ e * ((n - i) / p ^ e) = n - i := Nat.mul_div_cancel' (Nat.ordProj_dvd (n - i) p)
  have form : p ^ e * ((n - i) / p ^ e) + i = n := by rw [mul, Nat.sub_add_cancel positive.le]
  have key := stripped_test hp small pe ((n - i) / p ^ e)
  rw [form] at key
  simpa only [e, Nat.factorization_def _ hp] using key


private theorem residue_count (B : Finset ℕ) (N m : ℕ) :
    ((range N).filter fun x => x % m ∈ B).card ≤ (N / m + 1) * B.card := by
  rw [← card_range (N / m + 1), ← card_product]
  apply card_le_card_of_injOn (fun x : ℕ => (x / m, x % m))
  · intro x hx
    obtain ⟨h, hb⟩ := mem_filter.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp h).le)), hb⟩
  · intro x _ y _ eq
    have q := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    change x / m = y / m at q
    change x % m = y % m at r
    calc x = m * (x / m) + x % m := (Nat.div_add_mod _ _).symm
         _ = m * (y / m) + y % m := by rw [q, r]
         _ = y := Nat.div_add_mod _ _

private theorem avoid_residues {N c : ℕ} (P G : Finset ℕ) (M : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (hc : 0 < c) (many : N < c * G.card) (in_range : G ⊆ range N)
    (enough : ∀ p ∈ P, M p ≤ N)
    (rare : ∀ p ∈ P, 2 * (c * (P.card + 1)) * (B p).card ≤ M p) :
    ∃ n ∈ G, ∀ p ∈ P, n % M p ∉ B p := by
  classical
  let a := c * (P.card + 1)
  let bad := fun p => (range N).filter fun n => n % M p ∈ B p
  have ap : 0 < a := Nat.mul_pos hc (Nat.succ_pos _)
  have each (p : ℕ) (hp : p ∈ P) : (bad p).card ≤ N / a := by
    let m := M p
    have mN := enough p hp
    have first : (bad p).card ≤ (N / m + 1) * (B p).card := residue_count _ _ _
    have dbl : 2 * ((bad p).card * a) ≤ 2 * N := calc
      _ = (2 * a) * (bad p).card := by ring
      _ ≤ (2 * a) * ((N / m + 1) * (B p).card) := Nat.mul_le_mul_left _ first
      _ = (N / m + 1) * (2 * a * (B p).card) := by ring
      _ ≤ (N / m + 1) * m := Nat.mul_le_mul_left _ (rare p hp)
      _ = N / m * m + m := by ring
      _ ≤ 2 * N := by have h := Nat.div_mul_le_self N m; change m ≤ N at mN; omega
    exact (Nat.le_div_iff_mul_le ap).mpr (by omega)
  have union : (P.biUnion bad).card ≤ P.card * (N / a) :=
    card_biUnion_le.trans (P.sum_le_card_nsmul (fun p => (bad p).card) _ each)
  have bound : c * (P.biUnion bad).card ≤ N := calc
    _ ≤ c * (P.card * (N / a)) := Nat.mul_le_mul_left c union
    _ = (c * P.card) * (N / a) := (Nat.mul_assoc _ _ _).symm
    _ ≤ a * (N / a) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ ≤ N := Nat.mul_div_le _ _
  have less : (P.biUnion bad).card < G.card := by
    by_contra! h
    have h' := Nat.mul_le_mul_left c h
    omega
  obtain ⟨n, hn, good⟩ := exists_mem_notMem_of_card_lt_card less
  refine ⟨n, hn, ?_⟩
  intro p hp hit
  exact good (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨in_range hn, hit⟩⟩)


/-- Positive upper density of windows passing the stripped-cofactor test at large primes. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ, 0 < c ∧ ∀ lo : ℕ, ∃ N : ℕ, lo ≤ N ∧
    N < c * ((range N).filter (fun n => k < n ∧
      ∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, k + 1 < p →
        let e := (n - i).factorization p
        e ≤ ((n - i) / p ^ e).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0))).card

/-- For one prime and a fixed block length, residue classes that fail to certify every
lift occupy an arbitrarily small fraction at some finite base-p precision. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ L c : ℕ, 0 < L → 0 < c → ∃ h : ℕ, L ≤ p ^ h ∧
    c * ((range (p ^ h)).filter (fun r => r < L ∨
      r.centralBinom.factorization p < (r.descFactorial L).factorization p)).card ≤ p ^ h


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3.H3 := by
  classical
  intro big localEstimate _ _ _ _ k
  let L := k + 1
  let P := (range (L + 1)).filter Nat.Prime
  obtain ⟨c, hc, many⟩ := big k
  let A := 2 * (c * (P.card + 1))
  have a0 : 0 < A := by dsimp [A]; positivity
  have len : 0 < L := Nat.succ_pos _
  let depth := fun p : ℕ => if hp : p.Prime then (localEstimate p hp L A len a0).choose else 0
  let M := fun p : ℕ => p ^ depth p
  let B := fun p : ℕ => (range (M p)).filter (fun r => r < L ∨
    r.centralBinom.factorization p < (r.descFactorial L).factorization p)
  have spec {p : ℕ} (hp : p.Prime) : L ≤ M p ∧ A * (B p).card ≤ M p := by
    simpa only [B, M, depth, dif_pos hp] using (localEstimate p hp L A len a0).choose_spec
  obtain ⟨N, hN, density⟩ := many (∑ p ∈ P, M p)
  let G := (range N).filter (fun n => k < n ∧
    ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
      let e := (n - i).factorization p
      e ≤ ((n - i) / p ^ e).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0))
  have bound : ∀ p ∈ P, M p ≤ N := fun p hp =>
    (Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) hp).trans hN
  obtain ⟨n, hn, clean⟩ := avoid_residues P G M B hc density (filter_subset _ _) bound
    (fun p hp => (spec (mem_filter.mp hp).2).2)
  obtain ⟨_, kn, high⟩ := mem_filter.mp hn
  refine ⟨n, kn, ?_, ?_⟩
  · intro p pp small
    have pin : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), pp⟩
    have pos : 0 < M p := pow_pos pp.pos _
    have hr := Nat.mod_lt n pos
    have comp := clean p pin
    have regular : L ≤ n % M p ∧
        ((n % M p).descFactorial L).factorization p ≤ (n % M p).centralBinom.factorization p := by
      by_contra! h
      have bad : n % M p < L ∨ (n % M p).centralBinom.factorization p <
          ((n % M p).descFactorial L).factorization p := by omega
      exact comp (mem_filter.mpr ⟨mem_range.mpr hr, bad⟩)
    have lift := (all_lifts_iff pp (spec pp).1 hr).mpr regular (n / M p)
    change (L ≤ M p * (n / M p) + n % M p → _) at lift
    rw [Nat.div_add_mod] at lift
    rw [carry_count pp, falling_sum pp (show k + 1 ≤ n by omega)]
    exact lift (by omega)
  · intro p pp pl i ik
    rw [carry_count pp]
    by_cases hit : p ∣ n - i
    · have pi : p ∈ (n - i).primeFactors := Nat.mem_primeFactors.mpr ⟨pp, hit, by omega⟩
      exact (stripped_factor pp (by omega) (by omega) hit).mpr (high i (mem_range.mpr (by omega)) p pi pl)
    · rw [← Nat.factorization_def _ pp, Nat.factorization_eq_zero_of_not_dvd hit]
      exact Nat.zero_le _


end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R3_H3_R2
