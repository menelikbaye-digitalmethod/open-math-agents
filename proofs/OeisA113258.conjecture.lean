import FormalConjectures.OEIS.«113258»
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix

/-! Disproof of `OeisA113258.conjecture`. -/

section
/-
# Partial results on OEIS A113258

The registered problem asks whether any term after the fourth is a perfect power.
The principal theorem, `exponent_factors_ge_index`, proves that any prime factor of
the exponent in such a representation must be at least the index. Terms five through
eight are ruled out for all exponents.
-/

namespace OeisA113258

/- For n at least three, only the first two summands contribute modulo three. -/
end OeisA113258


namespace FactorialSeries

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def partialSum (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => partialSum n k + (Nat.factorial (k+1)) ^ (Nat.factorial (n-k))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def term (n : Nat) := partialSum n n

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def summand (n i : Nat) := (Nat.factorial (i+1))^(Nat.factorial (n-i))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facAtLeastTwo {k : Nat} (hk : 2 ≤ k) : 2 ≤ Nat.factorial k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change 2 ≤ (t+1)*Nat.factorial t
  exact Nat.le_trans hk (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nextLeFac {k : Nat} (hk : 3 ≤ k) : k+1 ≤ Nat.factorial k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have := Nat.mul_le_mul_left (t+1) (facAtLeastTwo (k := t) (by omega))
  change t+1+1 ≤ (t+1)*Nat.factorial t
  omega

/- After the third summand, each exponent shrinks fast enough to offset its larger base. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem summand_le_prev {n i : Nat} (hi : 2 ≤ i) (hin : i+1 < n) :
    summand n (i+1) ≤ summand n i := by
  have b := nextLeFac (k:=i+1) (by omega)
  have hsq : Nat.factorial (i+2) ≤ Nat.factorial (i+1)^2 := by
    change (i+2)*Nat.factorial (i+1) ≤ Nat.factorial (i+1)^2
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ b
  have hbase := Nat.le_trans hsq
    (Nat.pow_le_pow_right (Nat.factorial_pos (i+1)) (by omega : 2 ≤ n-i))
  have hpow := Nat.pow_le_pow_left hbase (Nat.factorial (n-(i+1)))
  change Nat.factorial (i+2)^Nat.factorial (n-(i+1)) ≤ Nat.factorial (i+1)^Nat.factorial (n-i)
  rw [← Nat.pow_mul] at hpow
  have hfac : Nat.factorial (n-i) = (n-i)*Nat.factorial (n-(i+1)) := by
    conv => lhs; rw [show n-i = (n-(i+1))+1 by omega]
    change ((n-(i+1))+1)*_ = (n-i)*_
    rw [show (n-(i+1))+1 = n-i by omega]
  rwa [hfac]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem summand_le_third (n t : Nat) (h : t+2<n) : summand n (t+2) ≤ 6^Nat.factorial (n-2) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => exact Nat.le_trans (summand_le_prev (i:=t+2) (by omega) (by omega)) (ih (by omega))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sum_bounds (n t : Nat) (h : t+2≤n) :
    (1 + 2^Nat.factorial (n-1) ≤ partialSum n (t+2)) ∧
    (partialSum n (t+2) ≤ 1 + 2^Nat.factorial (n-1) + t*6^Nat.factorial (n-2)) := by
  induction t with
  | zero =>
    change (1+2^Nat.factorial (n-1) ≤ 0+1^Nat.factorial (n-0)+2^Nat.factorial (n-1)) ∧ _
    simp [partialSum, Nat.factorial]
  | succ t ih =>
    have ⟨hl, hu⟩ := ih (by omega)
    have hs := summand_le_third n t (by omega)
    change (1 + 2^Nat.factorial (n-1) ≤ partialSum n (t+2) + summand n (t+2)) ∧
      partialSum n (t+2) + summand n (t+2) ≤ 1 + 2^Nat.factorial (n-1) + (t+1)*6^Nat.factorial (n-2)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/- The second summand dominates, and all other summands fit inside a gap between powers. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gap_bounds {n : Nat} (hn : 9 ≤ n) :
    2^Nat.factorial (n-1) < term n ∧ term n < 2^Nat.factorial (n-1) + 2^(4*Nat.factorial (n-2)) := by
  obtain ⟨hl,hu⟩ := sum_bounds n (n-2) (by omega)
  rw [show n-2+2 = n by omega] at hl hu
  let E := Nat.factorial (n-2)
  have hE : n-1 ≤ E := by
    have := nextLeFac (k:=n-2) (by omega)
    dsimp [E]; omega
  have hg : n-1 < 2^E := Nat.lt_of_le_of_lt hE (Nat.lt_pow_self (by decide))
  have h6 : 6^E ≤ 8^E := Nat.pow_le_pow_left (by decide) E
  have hpos := Nat.one_le_pow E 8 (by decide)
  have hle := Nat.mul_le_mul_left (n-2) h6
  have hlarger := Nat.mul_lt_mul_of_pos_right hg (by omega : 0<8^E)
  have hsub : n-1 = (n-2)+1 := by omega
  rw [hsub, Nat.add_mul, Nat.one_mul] at hlarger
  have hprod : 2^E * 8^E = 2^(4*E) := by
    rw [show (8:Nat)=2^3 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1; omega
  rw [hprod] at hlarger
  change 2 ^ Nat.factorial (n-1) < partialSum n n ∧ partialSum n n < 2 ^ Nat.factorial (n-1) + 2^(4*E)
  change partialSum n n ≤ 1+2^Nat.factorial (n-1)+(n-2)*6^E at hu
  omega

/- The leading term is an e-th power because e divides (n-1)!, and the next e-th power is too large. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ne_small_power {n e : Nat} (hn : 9 ≤ n) (he : 2 ≤ e) (hen : e < n) (b : Nat) :
    term n ≠ b^e := by
  obtain ⟨lo,hi⟩ := gap_bounds hn
  obtain ⟨j,hj⟩ := Nat.dvd_factorial (by omega : 0 < e) (by omega : e ≤ n - 1)
  let X := 2^j
  have hX : X^e = 2^Nat.factorial (n-1) := by dsimp [X]; rw [← Nat.pow_mul,hj,Nat.mul_comm j e]
  intro heq
  rw [heq, ← hX] at lo
  have hXb := (Nat.pow_lt_pow_iff_left (by omega : e≠0)).mp lo
  have epos : 0 < e-1 := by omega
  have hj_le : j ≤ j*(e-1) := Nat.le_mul_of_pos_right j epos
  have hprod : j*(e-1)+j = Nat.factorial (n-1) := by
    rw [← Nat.mul_succ,show (e-1).succ=e by omega,Nat.mul_comm,hj]
  have big : 8*Nat.factorial (n-2) ≤ Nat.factorial (n-1) := by
    have hfac : Nat.factorial (n-1)=(n-1)*Nat.factorial (n-2) := by
      conv => lhs; rw [show n-1=(n-2)+1 by omega]
      change ((n-2)+1)*_=(n-1)*_
      rw [show (n-2)+1=n-1 by omega]
    rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
  have hgrow := Nat.pow_le_pow_right (n:=2) (by decide) (show 4*Nat.factorial (n-2) ≤ j*(e-1) by omega)
  change 2^(4*Nat.factorial (n-2)) ≤ 2^(j*(e-1)) at hgrow
  rw [Nat.pow_mul 2 j (e-1)] at hgrow
  change 2^(4*Nat.factorial (n-2)) ≤ X^(e-1) at hgrow
  have hgap : X^e + X^(e-1) ≤ (X+1)^e := by
    have hmon := Nat.mul_le_mul_right (X+1) (Nat.pow_le_pow_left (Nat.le_succ X) (e-1))
    rw [Nat.mul_add, Nat.mul_one] at hmon
    have cut (t : Nat) : t^(e-1)*t = t^e := by
      rw [← Nat.pow_succ,show (e-1).succ=e by omega]
    rwa [cut X, cut (X+1)] at hmon
  have hlast := Nat.pow_le_pow_left hXb e
  change (X+1)^e ≤ b^e at hlast
  rw [← hX, heq] at hi
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partialSum_eq (n t : ℕ) :
    partialSum n t = ∑ i ∈ Finset.range t, (i+1).factorial ^ (n-i).factorial := by
  induction t with
  | zero => simp [partialSum]
  | succ t ih => rw [partialSum, Finset.sum_range_succ, ih]

end FactorialSeries

namespace OeisA113258

/- For all n ≥ 9, the sequence avoids every nontrivial e-th power for e < n. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ne_power_of_exponent_lt {n e : ℕ} (hn : 9 ≤ n) (he : 2 ≤ e) (hen : e < n) (b : ℕ) :
    a n ≠ b^e := by
  simpa only [FactorialSeries.term, FactorialSeries.partialSum_eq, a] using
    FactorialSeries.ne_small_power hn he hen b

end OeisA113258

namespace OeisA113258

/- A prime dividing a number exactly once certifies that it is not a nontrivial power. -/
private theorem FactorialPowers_not_power_of_single_prime_factor {m p b e : ℕ} (hp : p.Prime)
    (hd : p ∣ m) (hs : ¬ p^2 ∣ m) (he : 2 ≤ e) : m ≠ b^e := by
  rintro rfl
  exact hs (pow_dvd_pow_of_dvd_of_le (hp.dvd_of_dvd_pow hd) he)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ne_power_five_to_eight {n b e : ℕ} (lo : 5 ≤ n) (hi : n ≤ 8) (he : 2 ≤ e) :
    a n ≠ b^e := by
  have hs : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hs with rfl | rfl | rfl | rfl
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=23) (by decide) _ _ he <;> decide +kernel
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=661) (by decide) _ _ he <;> decide +kernel
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=13) (by decide) _ _ he <;> decide +kernel
  · apply FactorialPowers_not_power_of_single_prime_factor (p:=733) (by decide) _ _ he <;> decide +kernel

/- Any nontrivial power after term four has prime factors of its exponent at least n. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exponent_factors_ge_index {n b e p : ℕ} (hn : 4 < n) (hp : p.Prime) (hd : p ∣ e)
    (he : 2 ≤ e) (ht : a n = b^e) : n ≤ p := by
  by_contra h
  by_cases hs : n ≤ 8
  · exact (ne_power_five_to_eight hn hs he) ht
  obtain ⟨k, hk⟩ := hd
  apply ne_power_of_exponent_lt (by omega : 9 ≤ n) hp.two_le (by omega : p < n) (b^k)
  rw [ht, hk, Nat.mul_comm p k, Nat.pow_mul]

end OeisA113258


namespace OeisA113258

/- A single modular witness excludes all p-th powers with the same residue. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclude_power_by_witness {q p t : ℕ} (hq : q.Prime) (hpq : p ∣ q - 1)
    (ht : (t : ZMod q) ≠ 0) (hw : (t : ZMod q) ^ ((q - 1) / p) ≠ 1)
    (b : ℕ) : t ≠ b ^ p := by
  intro heq
  let _ : Fact q.Prime := ⟨hq⟩
  by_cases hp0 : p = 0
  · subst p
    simp at hw
  have hcast : (t : ZMod q) = (b : ZMod q)^p := by rw [heq, Nat.cast_pow]
  have hb : (b : ZMod q) ≠ 0 := by
    intro h
    apply ht
    rw [hcast, h, zero_pow hp0]
  apply hw
  rw [hcast, ← pow_mul, Nat.mul_comm p, Nat.div_mul_cancel hpq]
  exact ZMod.pow_card_sub_one_eq_one hb

/- The exponent bound established in the written argument using Laurent's Corollary 2. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def AnalyticCutoff : Prop :=
  ∀ n p b : ℕ, 9 ≤ n → p.Prime → a n = b^p → p < 6000 ∧ (p < 3000 ∨ n ≤ 100)

/- The finite modular certificate checked by the two companion programs. -/
end OeisA113258
end




section
namespace OeisA113258.PackedCompute

/- Bounded local exponents use natural-number powers directly. Larger exponents split in base 8. -/
def powerAux (m b : Nat) : Nat → Nat → Nat
  | 0,e => b^e % m
  | k+1,e =>
    if e < 8 then b^e % m else
      let t := powerAux m b k (e/8)
      ((t^8 % m) * (b^(e%8) % m)) % m

def power (m b e : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow b (Nat.div e 16)) m) 16)
    (Nat.pow b (Nat.mod e 16))) m

def update (m : Nat) : Nat → List Nat → List Nat
  | _,[] => []
  | j,b::bs => power m b j :: update m (j+1) bs

/- From the terms and n! at n, produce their new values at n+1. -/
def step (m nextN : Nat) (st : Nat × List Nat) : Nat × List Nat :=
  let factorial := st.1 * nextN % m
  (factorial, factorial :: update m 2 st.2)

def state (m : Nat) : Nat → Nat × List Nat
  | 0 => (1 % m, [])
  | n+1 => step m (n+1) (state m n)

/- Check a whole interval using the triangular recurrence exactly once per row. -/
def replay (m : Nat) : Nat → Nat × List Nat → List Nat → Bool
  | _, _, [] => true
  | n, st, r::rs =>
    let next := step m (n+1) st
    next.2.sum % m == r && replay m (n+1) next rs

end OeisA113258.PackedCompute
end

section
namespace OeisA113258.BookCheck

abbrev Book := List (Nat × List Nat)

def goodResidue (p r q : Nat) : Bool :=
  let t := r % q
  decide (t ≠ 0) && decide (PackedCompute.power q t ((q-1)/p) ≠ 1)

def cells (p : Nat) (qs : List Nat) : Nat → List Nat → Bool
  | _, [] => true
  | n, r::rs =>
    (decide (n < 9 ∨ p < n) || qs.any (goodResidue p r)) && cells p qs (n+1) rs

def checked (start : Nat) (rs : List Nat) (book : Book) : Bool :=
  book.all (fun entry => cells entry.1 entry.2 start rs)

end OeisA113258.BookCheck

namespace OeisA113258.BookCheck
theorem checked_append (n : Nat) (rs : List Nat) (b c : Book) :
    checked n rs (b++c) = (checked n rs b && checked n rs c) := by
  simp [checked]
end OeisA113258.BookCheck
end

section
namespace OeisA113258.BookCheck

/- Small, executable primality test for the prime moduli and exponent keys. -/
def primeTrial (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (q.sqrt+1)).all (fun d => decide (d < 2 ∨ q%d ≠ 0))

/- Prime exponent keys in the half-open interval [lo, hi). -/
def primeKeys (lo hi : Nat) : List Nat :=
  (List.range' lo (hi-lo)).filter primeTrial

/- Arithmetic conditions on the entries of a packed witness table. -/
def fastValidBook (M : Nat) (book : Book) : Bool :=
  book.all (fun e => e.2.all (fun q => primeTrial q && decide (e.1 ∣ q-1 ∧ q ∣ M)))

end OeisA113258.BookCheck
end

section
/- Soundness of the packed residue-table verifier. -/

namespace OeisA113258.BookCheck

/- Check each modulus for primality, exponent compatibility and divisibility of
the common modulus used to compute all residues at once. -/
def validBook (M : ℕ) (book : Book) : Bool :=
  book.all (fun e => e.2.all (fun q => decide (q.Prime ∧ e.1 ∣ q-1 ∧ q ∣ M)))

theorem validBook_entry {M : ℕ} {book : Book} (h : validBook M book = true)
    {e : ℕ × List ℕ} (he : e ∈ book) {q : ℕ} (hq : q ∈ e.2) :
    q.Prime ∧ e.1 ∣ q-1 ∧ q ∣ M := by
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h e he) q hq
  simpa using h'

private lemma PackedBookSound_cells_have_witness {p : ℕ} {qs : List ℕ} :
    ∀ (rs : List ℕ) (start i : ℕ) (hi : i < rs.length),
    cells p qs start rs = true → 9 ≤ start+i → start+i ≤ p →
    ∃ q ∈ qs, goodResidue p rs[i] q = true := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro start i hi hc hlo hle
    rw [cells, Bool.and_eq_true] at hc
    rcases i with _ | i
    · simp only [Nat.add_zero] at hlo hle
      have hskip : ¬ (start < 9 ∨ p < start) := by omega
      have hgood : qs.any (goodResidue p r) = true := by simpa [hskip] using hc.1
      exact List.any_eq_true.mp hgood
    · have hi' : i < rs.length := by simpa using hi
      exact ih (start+1) i hi' hc.2 (by omega) (by omega)

/- Turn an accepted block into the modular witness for an arbitrary sequence
whose residues agree with the packed entries. -/
theorem witness_of_checked
    (hpow : ∀ m b e, PackedCompute.power m b e = b^e % m)
    {M start n p : ℕ} {book : Book} {rs : List ℕ} {f : ℕ → ℕ}
    (hcheck : checked start rs book = true) (hvalid : validBook M book = true)
    (hres : ∀ i : Fin rs.length, f (start+i.val) % M = rs[i.val])
    (hmem : p ∈ book.map Prod.fst) (hs : start ≤ n) (hne : n < start+rs.length)
    (h9 : 9 ≤ n) (hnp : n ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (f n : ZMod q) ≠ 0 ∧
      (f n : ZMod q)^((q-1)/p) ≠ 1 := by
  obtain ⟨e, he, hep⟩ := List.mem_map.mp hmem
  rcases e with ⟨p',qs⟩
  change p' = p at hep
  subst p'
  have hc : cells p qs start rs = true := List.all_eq_true.mp hcheck _ he
  have hi : n-start < rs.length := by omega
  have hn : start + (n-start) = n := by omega
  obtain ⟨q, hq, hg⟩ := PackedBookSound_cells_have_witness rs start (n-start) hi hc (by omega) (by omega)
  obtain ⟨hprime, hd, hqM⟩ := validBook_entry hvalid he hq
  have heq := hres ⟨n-start,hi⟩
  change f (start+(n-start)) % M = rs[n-start] at heq
  rw [hn] at heq
  let t := rs[n-start] % q
  have ht : t = f n % q := by
    dsimp [t]
    rw [← heq, Nat.mod_mod_of_dvd _ hqM]
  change (decide (t ≠ 0) && decide (PackedCompute.power q t ((q-1)/p) ≠ 1)) = true at hg
  rw [Bool.and_eq_true] at hg
  obtain ⟨ht0, ht1⟩ := hg
  have not0 : t ≠ 0 := of_decide_eq_true ht0
  have not1 : t^((q-1)/p) % q ≠ 1 := by
    rw [← hpow]
    exact of_decide_eq_true ht1
  have cast_t : (t:ZMod q) = f n := by rw [ht,ZMod.natCast_mod]
  refine ⟨q,hprime,hd,?_,?_⟩
  · intro hz
    exact not0 (ht.trans (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)))
  · intro hz
    let _ : Fact (1 < q) := ⟨hprime.one_lt⟩
    rw [← cast_t, ← Nat.cast_pow] at hz
    exact not1 (by simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hz)

end OeisA113258.BookCheck
end

section
namespace OeisA113258.BookCheck

theorem primeTrial_iff {q : ℕ} : primeTrial q = true ↔ q.Prime := by
  rw [primeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h2,h⟩
    refine ⟨h2, ?_⟩
    intro d hd hq hdvd
    have hr := of_decide_eq_true (h d (List.mem_range.mpr (by omega)))
    exact (hr.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2,h⟩
    refine ⟨h2, ?_⟩
    intro d hd
    rw [decide_eq_true_eq]
    by_cases hsmall : d<2
    · exact Or.inl hsmall
    · exact Or.inr (fun hz => h d (by omega) (by have := List.mem_range.mp hd; omega)
          (Nat.dvd_of_mod_eq_zero hz))

theorem mem_primeKeys {lo hi p : ℕ} :
    p ∈ primeKeys lo hi ↔ lo ≤ p ∧ p < hi ∧ p.Prime := by
  simp only [primeKeys, List.mem_filter, List.mem_range'_1, primeTrial_iff]
  constructor
  · rintro ⟨⟨hle,hlt⟩,hprime⟩
    exact ⟨hle, by omega, hprime⟩
  · rintro ⟨hle,hlt,hprime⟩
    exact ⟨⟨hle,by omega⟩,hprime⟩

theorem validBook_of_fast {M : ℕ} {book : Book} (h : fastValidBook M book = true) :
    validBook M book = true := by
  rw [validBook, List.all_eq_true]
  intro e he
  rw [List.all_eq_true]
  intro q hq
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h e he) q hq
  simpa only [Bool.and_eq_true, primeTrial_iff, decide_eq_true_eq] using hw

end OeisA113258.BookCheck
end


section
namespace OeisA113258.PackedCompute

def seq (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial

theorem powerAux_eq (m b : ℕ) (k e : ℕ) : powerAux m b k e = b^e % m := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [powerAux]
    split
    · rfl
    · rw [ih]
      dsimp only
      rw [← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]
      congr 2
      omega

theorem power_eq (m b e : ℕ) : power m b e = b^e % m := by
  change (((b^(e/16) % m)^16 * b^(e%16)) % m) = _
  calc
    _ = (((b^(e/16))^16 % m) * (b^(e%16) % m)) % m := by
      rw [Nat.mul_mod _ _ m, ← Nat.pow_mod]
    _ = ((b^(e/16))^16 * b^(e%16)) % m := (Nat.mul_mod _ _ _).symm
    _ = _ := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 2
      omega

theorem update_ofFn (m j : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    update m j (List.ofFn f) = List.ofFn (fun i => power m (f i) (j+i.val)) := by
  induction n generalizing j with
  | zero => simp [update]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [update, Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    rw [ih]
    congr 1
    funext i
    simp only [Fin.val_succ]
    congr 1
    omega

theorem state_eq (m n : ℕ) : state m n =
    (n.factorial%m,List.ofFn (fun i : Fin n => (n-i.val).factorial^(i.val+1).factorial % m)) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state, ih, step]
    simp only
    rw [Nat.factorial_succ, Nat.mod_mul_mod, Nat.mul_comm n.factorial, update_ofFn, List.ofFn_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.zero_add, Nat.factorial_one, pow_one,
      Prod.mk.injEq, List.cons.injEq, true_and, Nat.factorial_succ n]
    congr 1
    funext i
    rw [power_eq, ← Nat.pow_mod, ← pow_mul]
    simp only [Fin.val_succ, Nat.add_sub_add_right]
    congr 2
    rw [Nat.factorial_succ (i.val+1), Nat.mul_comm]
    congr 1
    omega

theorem state_sum (m n : ℕ) : (state m n).2.sum % m = seq n % m := by
  rw [state_eq, List.sum_ofFn, ← Finset.sum_nat_mod]
  unfold seq
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  calc
    _ = ∑ i : Fin n, ((Fin.rev i).val+1).factorial ^ (n-(Fin.rev i).val).factorial := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fin.val_rev]
      congr 2 <;> omega
    _ = _ := Equiv.sum_comp Fin.revPerm (fun i : Fin n => (i.val+1).factorial ^ (n-i.val).factorial)

theorem replay_sound {m start : ℕ} {rs : List ℕ}
    (hr : replay m start (state m start) rs = true) :
    ∀ i : Fin rs.length, seq (start+i.val+1) % m = rs[i] := by
  induction rs generalizing start with
  | nil => intro i; exact Fin.elim0 i
  | cons r rs ih =>
    change ((_ == r) && _) = true at hr
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp hr
    have h0 := (state_sum m (start+1)).symm.trans (beq_iff_eq.mp head)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h0
    · have h := ih (start := start+1) tail j
      simpa [Nat.add_assoc, Nat.add_comm 1, Nat.add_left_comm] using h

end OeisA113258.PackedCompute
end

section
namespace OeisA113258.PackedCompute
abbrev State := Nat × List Nat

def reduceState (m : Nat) (s : State) : State := (s.1 % m, s.2.map (· % m))

/- Check the residue emitted at each index and the full state passed to the next chunk. -/
def checkpoint (m : Nat) (last : State) : Nat → State → List Nat → Bool
  | _, s, [] => s == last
  | n, s, r::rs =>
    let t := step m (n+1) s
    t.2.sum % m == r && checkpoint m last (n+1) t rs

end OeisA113258.PackedCompute
end

section
/- # One-pass packed residual trace and its equivalent checkpoint verifier -/
namespace OeisA113258.Compact
open PackedCompute

/- Compute all residues of a certified block and its outgoing state together.
The block is traversed once when its result is materialized. -/
noncomputable def blockResult (m : Nat) : Nat → Nat → State → List Nat × State
  | 0,_,s => ([],s)
  | k+1,n,s =>
    let t := step m (n+1) s
    let tail := blockResult m k (n+1) t
    (t.2.sum % m :: tail.1, tail.2)

/- The computed residues and outgoing state always pass the existing
checkpoint verifier, for every modulus, number of steps, and incoming state. -/
theorem blockResult_spec (m k n : Nat) (s : State) :
    (blockResult m k n s).1.length = k ∧
    checkpoint m (blockResult m k n s).2 n s (blockResult m k n s).1 = true := by
  induction k generalizing n s with
  | zero => simp [blockResult,checkpoint]
  | succ k ih =>
    obtain ⟨hlen,hrun⟩ := ih (n+1) (step m (n+1) s)
    simp only [blockResult,List.length_cons, hlen,checkpoint,beq_self_eq_true,Bool.true_and,hrun,and_self]

/- Project the proof attached to a materialized result into the exact two
hypotheses used by both the initial and subsequent prefix-chain blocks. -/
theorem verified_block {m k n : Nat} {s : State} {v : List Nat × State}
    (h : blockResult m k n s = v) :
    v.1.length = k ∧ checkpoint m v.2 n s v.1 = true := by
  rw [← h]
  exact blockResult_spec m k n s

end OeisA113258.Compact
end

section
namespace OeisA113258.PackedCompute

theorem checkpoint_sound {m n : Nat} {last : State} {rs : List Nat}
    (h : checkpoint m last n (state m n) rs = true) :
    replay m n (state m n) rs = true ∧ state m (n + rs.length) = last := by
  induction rs generalizing n with
  | nil => exact ⟨rfl,by simpa using (beq_iff_eq.mp h)⟩
  | cons r rs ih =>
    change ((_ == r) && _) = true at h
    obtain ⟨hhead,htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hr,hend⟩ := ih (n:=n+1) htail
    constructor
    · exact Bool.and_eq_true_iff.mpr ⟨hhead,hr⟩
    · simpa [Nat.add_assoc,Nat.add_comm 1] using hend

theorem reduceState_correct {m k : Nat} (h : k ∣ m) (n : Nat) :
    reduceState k (state m n) = state k n := by
  rw [state_eq,state_eq,reduceState]
  simp only [Nat.mod_mod_of_dvd _ h, List.map_ofFn, Function.comp_def]

end OeisA113258.PackedCompute
end

section
namespace OeisA113258.BookCheck

/- The factorials are literal integers so that all trial checks share them. -/
def fac80 : Nat := 0x71864253b6affa79c2ea1bc52a6a1d446ca57e6ffc4196e88af1b894823817f63f40c910e81fcc940000000000000000000
def fac1024 : Nat := 0x2022f598887b1b677793eea7338140b96edd924fcab3a183421f3dcfe257e91fdb9fbda6fdc765c78087e0afb0469ee9dc04e88b57dbc8a8850c431640a70a5553f274cf95cf31ef50ff773bb46b4f14badbef976885d017edb30ca9d17100464466d8e2c424c4eb35a8ad96698ab9da18c5941a808585b16d700ea60fe4742b55d151d2fa72fb5314bf93374f6ba357b7e7b81928b2fcef3b564380dc3bd2d0d3580a28d5aead0d707cdd521cb09f953e45849e4ea04445db770f4473bfd62494ba215e1370df02adb30f0aec0dc9adccc96284cf6d8ffed1dd2833033d53dbb87f602c4c286f1c03b25795d45d8fd8d989a47ec52b856055b878c7329f655f487052c38bcd4a790b30277c68153bcb18a167e393143051e069b23b51d05cb8b0040c7086c76707d0d69400443d00223aaa1c24dc6aa22eeb60f1402efea0babf3f916fe20dfeca617d4a72b2818db64445eb896f589524c9803c6b97c05803e5333357ef9281627249eba91582c91ef846f3f0a84b92a079c62b33dd2419af649fbcc579686ae8fb54746b82b83fc3402833941f035b655216b02bb7a0b42ba292f70af8fd3c6922a2c065dd523c7723b37f1bba4f2411f9d917091b4c99c676242826777b15c868fa3e528596e5ce1ebe1634565a393a60c8d7daaa16b1bd7679f6f5e923569eefc0fbcea6da292fef18f19bc4b6306fc70161c9f19b75c55710ddd3a2d4edfa892b7184e2a601bf85b047b9b256a8338739e257ee896dadbfa43e08360591f78cd6a3d40e8c04beebd2e22f357d2fcf22ec25cb48ed2cee17f7a638ce99a83b6db18a25e6418e162c55479577a5b781703c46174b9b929095e732845329dde20b46d0ec7e74e90aff69906f485a24d40bae6190296d0218ce544d19db6fcdc55a624493b698ecbb01751e1a1ad46d2cf590df06e631bb6048680bd616f3e4d80b5c562d5660cf611154ad88ef87290d24ba9e89eebc2fd3cce8560a034f23134f9813c48debd014e2ccda5d947ecf35e2f40464199f5fa75900d1a2c47c50d1982caea69002fb8057c97f6eec6e1040202741885d11ad136965f70bbaa24ee85dd09dace0b2bc1008b3180a501be1e791f016fbf750ce18f1a4352b2caf0f01fa1d7020ea70f9bb3cdfce1b26b73172809e1dfa5ef33f4c89a3f6e4219d024f29cf91ecf25ae7620cdd6453351bf2e64e97212b56d7bdeb9c7fa700468ab881cda84380998f47e46a537948431b47f258fd092c739d207eeb3b91fe231adab484d6161b750c2cd6f77f650f76a8deac564d2da13a26650ee9aa992797601b1629d7ac4e540699eeb66183724dede658673e0a3b3b5c06a3c741c1c4aa746d7458000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/- A single gcd with k! detects compositeness when sqrt(q) ≤ k < q. -/
def gcdPrime (q : Nat) : Bool :=
  if q ≤ 80 then primeTrial q
  else if q.sqrt ≤ 80 then decide (Nat.gcd q fac80 = 1)
  else if q ≤ 1024 then primeTrial q
  else if q.sqrt ≤ 1024 then decide (Nat.gcd q fac1024 = 1)
  else primeTrial q

def gcdPrimeKeys (lo hi : Nat) := (List.range' lo (hi-lo)).filter gcdPrime
def gcdValidBook (M : Nat) (book : Book) :=
  book.all (fun e => e.2.all (fun q => gcdPrime q && decide (e.1 ∣ q-1 ∧ q ∣ M)))

end OeisA113258.BookCheck
end
section
namespace OeisA113258.BookCheck

private theorem GcdPrimeSound_prime_of_coprime_factorial {q k : ℕ} (h2 : 2 ≤ q) (hk : k < q)
    (hs : q.sqrt ≤ k) : Nat.gcd q k.factorial = 1 ↔ q.Prime := by
  constructor
  · intro hc
    refine Nat.prime_def_le_sqrt.mpr ⟨h2, ?_⟩
    intro d hd hds hdq
    have hfac : d ∣ k.factorial := Nat.dvd_factorial (by omega) (hds.trans hs)
    have h := Nat.dvd_gcd hdq hfac
    rw [hc, Nat.dvd_one] at h
    omega
  · intro hp
    change q.Coprime k.factorial
    exact hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hk) (hp.dvd_factorial.mp h))

set_option maxRecDepth 10000 in
private theorem GcdPrimeSound_fac80_eq : fac80 = Nat.factorial 80 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem GcdPrimeSound_fac1024_eq : fac1024 = Nat.factorial 1024 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdPrime_iff {q : ℕ} : gcdPrime q = true ↔ q.Prime := by
  unfold gcdPrime
  split
  · exact primeTrial_iff
  split
  · rw [decide_eq_true_eq, GcdPrimeSound_fac80_eq]
    exact GcdPrimeSound_prime_of_coprime_factorial (by omega) (by omega) (by assumption)
  split
  · exact primeTrial_iff
  split
  · rw [decide_eq_true_eq, GcdPrimeSound_fac1024_eq]
    exact GcdPrimeSound_prime_of_coprime_factorial (by omega) (by omega) (by assumption)
  · exact primeTrial_iff

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdPrime_eq : gcdPrime = primeTrial := by
  funext q
  exact Bool.eq_iff_iff.mpr (gcdPrime_iff.trans primeTrial_iff.symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdPrimeKeys_eq (lo hi : ℕ) : gcdPrimeKeys lo hi = primeKeys lo hi := by
  simp only [gcdPrimeKeys, primeKeys, gcdPrime_eq]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gcdValidBook_eq (M : ℕ) (book : Book) : gcdValidBook M book = fastValidBook M book := by
  simp only [gcdValidBook, fastValidBook, gcdPrime_eq]

end OeisA113258.BookCheck
end

section
namespace OeisA113258.BookCheck
open PackedCompute

abbrev TimedBook := List (Nat × List (Nat × Nat))

def toBook (tb : TimedBook) : Book :=
  tb.map fun e => (e.1, e.2.map Prod.fst)

def filterQsRev (n0 : Nat) : List (Nat × Nat) → List (Nat × Nat) → List (Nat × Nat)
  | [], acc => acc
  | (q, exp) :: xs, acc =>
    match Nat.ble n0 exp with
    | true => filterQsRev n0 xs ((q, exp) :: acc)
    | false => filterQsRev n0 xs acc

def pruneRev (n0 : Nat) : TimedBook → TimedBook → TimedBook
  | [], acc => acc
  | (p, qs) :: rest, acc =>
    match Nat.ble p n0 with
    | true => pruneRev n0 rest acc
    | false =>
      match (filterQsRev n0 qs []).reverse with
      | [] => pruneRev n0 rest ((p, []) :: acc)
      | x :: xs => pruneRev n0 rest ((p, x :: xs) :: acc)

def pruneBook (tb : TimedBook) (n0 : Nat) : TimedBook :=
  (pruneRev n0 tb []).reverse

private theorem filterQsRev_eq (n0 : Nat) : ∀ l acc,
    filterQsRev n0 l acc = (l.filter (fun x => Nat.ble n0 x.2)).reverse ++ acc
  | [], acc => rfl
  | (q, exp) :: xs, acc => by
    unfold filterQsRev
    cases hb : Nat.ble n0 exp <;> simp [filterQsRev_eq, hb, List.reverse_cons, List.append_assoc]

private theorem pruneRev_eq (n0 : Nat) : ∀ tb acc,
    pruneRev n0 tb acc =
      ((tb.filter (fun e => !(Nat.ble e.1 n0))).map fun e =>
        (e.1, e.2.filter (fun x => Nat.ble n0 x.2))).reverse ++ acc
  | [], acc => rfl
  | (p, qs) :: rest, acc => by
    unfold pruneRev
    cases hp : Nat.ble p n0 with
    | true => simp [pruneRev_eq, hp]
    | false =>
      have hfq : (filterQsRev n0 qs []).reverse = qs.filter (fun x => Nat.ble n0 x.2) := by
        rw [filterQsRev_eq, List.append_nil, List.reverse_reverse]
      cases hq : (filterQsRev n0 qs []).reverse with
      | nil =>
        dsimp only
        rw [pruneRev_eq]
        simp [hp, List.reverse_cons, List.append_assoc, ← hfq, hq]
      | cons x xs =>
        dsimp only
        rw [pruneRev_eq]
        simp [hp, List.reverse_cons, List.append_assoc, ← hfq, hq]

theorem pruneBook_eq (tb : TimedBook) (n0 : Nat) :
    pruneBook tb n0 =
      (tb.filter (fun e => !(Nat.ble e.1 n0))).map fun e =>
        (e.1, e.2.filter (fun x => Nat.ble n0 x.2)) := by
  unfold pruneBook
  rw [pruneRev_eq, List.append_nil, List.reverse_reverse]

def listProdAcc : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, q :: qs =>
    match Nat.beq (Nat.mod acc q) 0 with
    | true => listProdAcc acc qs
    | false =>
      match Nat.mul acc q with
      | 0 => listProdAcc 0 qs
      | v + 1 => listProdAcc (v + 1) qs

def bookModulus (b : Book) : Nat :=
  listProdAcc 1 (b.flatMap Prod.snd)

def validBookNoMod (book : Book) : Bool :=
  book.all (fun e => e.2.all (fun q => gcdPrime q && decide (e.1 ∣ q - 1)))

private theorem dvd_listProdAcc : ∀ (acc : Nat) (l : List Nat), acc ∣ listProdAcc acc l
  | acc, [] => dvd_refl acc
  | acc, q :: qs => by
    unfold listProdAcc
    cases Nat.beq (Nat.mod acc q) 0 with
    | true => exact dvd_listProdAcc acc qs
    | false =>
      cases hm : Nat.mul acc q with
      | zero =>
        have hmul : acc * q = 0 := hm
        have h0 : acc ∣ 0 := dvd_zero acc
        exact dvd_trans h0 (dvd_listProdAcc 0 qs)
      | succ v =>
        have hmul : acc * q = v + 1 := hm
        exact dvd_trans (hmul ▸ Nat.dvd_mul_right acc q) (dvd_listProdAcc (v + 1) qs)

private theorem mem_dvd_listProdAcc : ∀ {acc q : Nat} {l : List Nat}, q ∈ l → q ∣ listProdAcc acc l
  | acc, q, [], h => by cases h
  | acc, q, x :: xs, h => by
    unfold listProdAcc
    rcases List.mem_cons.mp h with rfl | h'
    · cases hb : Nat.beq (Nat.mod acc q) 0 with
      | true => exact dvd_trans (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)) (dvd_listProdAcc acc xs)
      | false =>
        cases hm : Nat.mul acc q with
        | zero => exact dvd_trans (dvd_zero q) (dvd_listProdAcc 0 xs)
        | succ v =>
          have hmul : acc * q = v + 1 := hm
          exact dvd_trans (hmul ▸ Nat.dvd_mul_left q acc) (dvd_listProdAcc (v + 1) xs)
    · cases Nat.beq (Nat.mod acc x) 0 with
      | true => exact mem_dvd_listProdAcc h'
      | false =>
        cases Nat.mul acc x with
        | zero => exact mem_dvd_listProdAcc h'
        | succ v => exact mem_dvd_listProdAcc h'

private theorem listProdAcc_dvd_of_forall : ∀ (acc : Nat) (l : List Nat) {M : Nat},
    acc ∣ M → (∀ q ∈ l, q.Prime ∧ q ∣ M) → listProdAcc acc l ∣ M
  | acc, [], M, hacc, _ => hacc
  | acc, q :: qs, M, hacc, h => by
    unfold listProdAcc
    obtain ⟨hq, hqM⟩ := h q List.mem_cons_self
    have hqs := fun x hx => h x (List.mem_cons_of_mem q hx)
    cases hb : Nat.beq (Nat.mod acc q) 0 with
    | true => exact listProdAcc_dvd_of_forall acc qs hacc hqs
    | false =>
      have hndvd : ¬ q ∣ acc := fun hd => by
        have : Nat.mod acc q = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [this] at hb; cases hb
      have hmul : acc * q ∣ M :=
        Nat.mul_comm q acc ▸ (hq.coprime_iff_not_dvd.mpr hndvd).mul_dvd_of_dvd_of_dvd hqM hacc
      cases hm : Nat.mul acc q with
      | zero => exact listProdAcc_dvd_of_forall 0 qs (hm ▸ hmul) hqs
      | succ v => exact listProdAcc_dvd_of_forall (v + 1) qs (hm ▸ hmul) hqs

theorem validBook_of_noMod {book : Book} (h : validBookNoMod book = true) :
    validBook (bookModulus book) book = true := by
  rw [validBook, List.all_eq_true]
  intro e he
  rw [List.all_eq_true]
  intro q hq
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h e he) q hq
  rw [Bool.and_eq_true, gcdPrime_iff, decide_eq_true_eq] at hw
  exact decide_eq_true ⟨hw.1, hw.2, mem_dvd_listProdAcc (List.mem_flatMap.mpr ⟨e, he, hq⟩)⟩

theorem mem_toBook_prune {tb : TimedBook} {n0 : Nat} {e : Nat × List Nat}
    (he : e ∈ toBook (pruneBook tb n0)) :
    ∃ e' ∈ tb, e'.1 = e.1 ∧ ∀ q ∈ e.2, q ∈ e'.2.map Prod.fst := by
  rw [toBook, pruneBook_eq, List.mem_map] at he
  obtain ⟨⟨p, l⟩, h1, rfl⟩ := he
  rw [List.mem_map] at h1
  obtain ⟨e', h2, h3⟩ := h1
  have he' : e' ∈ tb := (List.mem_filter.mp h2).1
  have hp : e'.1 = p := congrArg Prod.fst h3
  have hl : e'.2.filter (fun x => Nat.ble n0 x.2) = l := congrArg Prod.snd h3
  refine ⟨e', he', hp, fun q hq => ?_⟩
  rw [← hl, List.mem_map] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  exact List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩

theorem validBookNoMod_prune {tb : TimedBook} (n0 : Nat)
    (h : validBookNoMod (toBook tb) = true) : validBookNoMod (toBook (pruneBook tb n0)) = true := by
  rw [validBookNoMod, List.all_eq_true] at h ⊢
  intro e he
  obtain ⟨e', he', hp, hsub⟩ := mem_toBook_prune he
  have h' := List.all_eq_true.mp (h (e'.1, e'.2.map Prod.fst) (List.mem_map.mpr ⟨e', he', rfl⟩))
  rw [List.all_eq_true]
  intro q hq
  rw [← hp]
  exact h' q (hsub q hq)

theorem bookModulus_prune_dvd {tb : TimedBook} (n0 : Nat)
    (h : validBookNoMod (toBook tb) = true) :
    bookModulus (toBook (pruneBook tb n0)) ∣ bookModulus (toBook tb) := by
  apply listProdAcc_dvd_of_forall 1 _ (one_dvd _)
  intro q hq
  obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
  obtain ⟨e', he', _, hsub⟩ := mem_toBook_prune he
  have hmem' : (e'.1, e'.2.map Prod.fst) ∈ toBook tb := List.mem_map.mpr ⟨e', he', rfl⟩
  have hq' : q ∈ e'.2.map Prod.fst := hsub q hqe
  rw [validBookNoMod] at h
  have hw := List.all_eq_true.mp (List.all_eq_true.mp h _ hmem') q hq'
  rw [Bool.and_eq_true, gcdPrime_iff] at hw
  exact ⟨hw.1, mem_dvd_listProdAcc (List.mem_flatMap.mpr ⟨_, hmem', hq'⟩)⟩

theorem mem_prune_keys {tb : TimedBook} {n0 p : Nat}
    (hmem : p ∈ (toBook tb).map Prod.fst) (hle : n0 + 1 ≤ p) :
    p ∈ (toBook (pruneBook tb n0)).map Prod.fst := by
  simp only [toBook, pruneBook_eq, List.map_map] at hmem ⊢
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hmem
  refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, rfl⟩
  have hble : Nat.ble e.1 n0 = false := by
    rw [Bool.eq_false_iff]; intro hlt; rw [Nat.ble_eq] at hlt; dsimp only [Function.comp_def] at hle; omega
  simp [hble]

def p8 (m b e : Nat) : Nat :=
  match Nat.blt e 8 with
  | true => Nat.mod (Nat.pow b e) m
  | false =>
    Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.pow b (Nat.div e 8)) m) 8) m)
      (Nat.mod (Nat.pow b (Nat.mod e 8)) m)) m

def fastPow (m b e : Nat) : Nat :=
  match Nat.blt e 64 with
  | true => p8 m b e
  | false =>
    match Nat.blt e 512 with
    | true =>
      Nat.mod (Nat.mul (Nat.mod (Nat.pow (p8 m b (Nat.div e 8)) 8) m)
        (Nat.mod (Nat.pow b (Nat.mod e 8)) m)) m
    | false =>
      Nat.mod (Nat.mul (Nat.mod (Nat.pow (Nat.mod (Nat.mul
        (Nat.mod (Nat.pow (p8 m b (Nat.div e 64)) 8) m)
        (Nat.mod (Nat.pow b (Nat.mod (Nat.div e 8) 8)) m)) m) 8) m)
        (Nat.mod (Nat.pow b (Nat.mod e 8)) m)) m

private theorem pow8_step (m b a c : Nat) :
    (((b ^ a % m) ^ 8 % m) * (b ^ c % m)) % m = b ^ (8 * a + c) % m := by
  rw [← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm a 8]

theorem p8_eq (m b e : Nat) : p8 m b e = b ^ e % m := by
  unfold p8
  cases Nat.blt e 8
  · change (((b ^ (e / 8) % m) ^ 8 % m) * (b ^ (e % 8) % m)) % m = _
    rw [pow8_step]; congr 2; omega
  · rfl

theorem fastPow_eq (m b e : Nat) : fastPow m b e = b ^ e % m := by
  unfold fastPow
  cases Nat.blt e 64
  · cases Nat.blt e 512
    · change (((((p8 m b (e / 64)) ^ 8 % m * (b ^ ((e / 8) % 8) % m)) % m) ^ 8 % m) * (b ^ (e % 8) % m)) % m = _
      rw [p8_eq, pow8_step, pow8_step]; congr 2; omega
    · change (((p8 m b (e / 8)) ^ 8 % m) * (b ^ (e % 8) % m)) % m = _
      rw [p8_eq, pow8_step]; congr 2; omega
  · exact p8_eq m b e

def fastGoodResidue (p r q : Nat) : Bool :=
  match Nat.mod r q with
  | 0 => false
  | t + 1 => !(Nat.beq (fastPow q (t + 1) (Nat.div (Nat.sub q 1) p)) 1)

theorem fastGoodResidue_eq (p r q : Nat) : fastGoodResidue p r q = goodResidue p r q := by
  unfold fastGoodResidue goodResidue
  cases hm : Nat.mod r q with
  | zero => change false = (decide (r % q ≠ 0) && _); rw [show r % q = 0 from hm]; simp
  | succ t =>
    dsimp only
    rw [fastPow_eq, PackedCompute.power_eq]
    change (!(Nat.beq ((t + 1) ^ ((q - 1) / p) % q) 1)) =
      (decide (r % q ≠ 0) && decide ((r % q) ^ ((q - 1) / p) % q ≠ 1))
    rw [show r % q = t + 1 from hm]
    simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
    cases hb : Nat.beq ((t + 1) ^ ((q - 1) / p) % q) 1 with
    | true => have h1 := Nat.eq_of_beq_eq_true hb; simp [h1]
    | false =>
      have hne1 : (t + 1) ^ ((q - 1) / p) % q ≠ 1 := fun h => by rw [h] at hb; cases hb
      simp [hne1]

def rowOk (b : Book) (n r : Nat) : Bool :=
  b.all (fun e => (Nat.blt n 9 || Nat.blt e.1 n) || e.2.any (fastGoodResidue e.1 r))

def rowOkTimed (tb : TimedBook) (n r : Nat) : Bool :=
  tb.all (fun e => (Nat.blt n 9 || Nat.blt e.1 n) || e.2.any (fun x => fastGoodResidue e.1 r x.1))

theorem rowOkTimed_eq (tb : TimedBook) (n r : Nat) : rowOkTimed tb n r = rowOk (toBook tb) n r := by
  simp [rowOkTimed, rowOk, toBook, List.all_map, List.any_map, Function.comp_def]

theorem witness_of_rowOk {M n p r : ℕ} {book : Book} {f : ℕ → ℕ}
    (hrow : rowOk book n r = true) (hvalid : validBook M book = true)
    (hres : f n % M = r) (hmem : p ∈ book.map Prod.fst) (h9 : 9 ≤ n) (hnp : n ≤ p) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q - 1 ∧ (f n : ZMod q) ≠ 0 ∧ (f n : ZMod q) ^ ((q - 1) / p) ≠ 1 := by
  obtain ⟨⟨p', qs⟩, he, hep⟩ := List.mem_map.mp hmem
  change p' = p at hep; subst p'
  have h1 := List.all_eq_true.mp hrow _ he
  have hskip1 : Nat.blt n 9 = false := by
    rw [Bool.eq_false_iff]; intro hlt; rw [Nat.blt_eq] at hlt; omega
  have hskip2 : Nat.blt p n = false := by
    rw [Bool.eq_false_iff]; intro hlt; rw [Nat.blt_eq] at hlt; omega
  have hgood : qs.any (fastGoodResidue p r) = true := by simpa [hskip1, hskip2] using h1
  obtain ⟨q, hq, hg⟩ := List.any_eq_true.mp hgood
  rw [fastGoodResidue_eq] at hg
  obtain ⟨hprime, hd, hqM⟩ := validBook_entry hvalid he hq
  let t := r % q
  have ht : t = f n % q := by dsimp [t]; rw [← hres, Nat.mod_mod_of_dvd _ hqM]
  change (decide (t ≠ 0) && decide (PackedCompute.power q t ((q - 1) / p) ≠ 1)) = true at hg
  rw [Bool.and_eq_true] at hg
  have not0 : t ≠ 0 := of_decide_eq_true hg.1
  have not1 : t ^ ((q - 1) / p) % q ≠ 1 := by rw [← PackedCompute.power_eq]; exact of_decide_eq_true hg.2
  have cast_t : (t : ZMod q) = f n := by rw [ht, ZMod.natCast_mod]
  refine ⟨q, hprime, hd, fun hz => not0 (ht.trans (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))), fun hz => ?_⟩
  let _ : Fact (1 < q) := ⟨hprime.one_lt⟩
  rw [← cast_t, ← Nat.cast_pow] at hz
  exact not1 (by simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val hz)

def updateSumRev (m : Nat) : Nat → List Nat → Nat → List Nat → Nat × List Nat
  | _, [], s, acc => (s, acc)
  | j, b :: bs, s, acc =>
    match fastPow m b j with
    | 0 => updateSumRev m (Nat.add j 1) bs s (0 :: acc)
    | v + 1 =>
      match Nat.add s (v + 1) with
      | 0 => updateSumRev m (Nat.add j 1) bs 0 ((v + 1) :: acc)
      | s' + 1 => updateSumRev m (Nat.add j 1) bs (s' + 1) ((v + 1) :: acc)

private theorem updateSumRev_eq (m : Nat) : ∀ j l s acc,
    updateSumRev m j l s acc = (s + (update m j l).sum, (update m j l).reverse ++ acc)
  | _, [], s, acc => by simp [updateSumRev, update]
  | j, b :: bs, s, acc => by
    unfold updateSumRev
    have hfp : fastPow m b j = power m b j := by rw [fastPow_eq, power_eq]
    cases hv : fastPow m b j with
    | zero =>
      dsimp only
      rw [updateSumRev_eq, update, ← hfp, hv]
      simp [List.sum_cons, List.reverse_cons, List.append_assoc]
    | succ v =>
      dsimp only
      rw [updateSumRev_eq, update, ← hfp, hv]
      change (s + (v + 1) + (update m (j + 1) bs).sum, (update m (j + 1) bs).reverse ++ (v + 1) :: acc) = _
      simp [List.sum_cons, List.reverse_cons, List.append_assoc, Nat.add_assoc]

def stepRow (m nextN : Nat) (st : State) : Nat × State :=
  match Nat.mod (Nat.mul st.1 nextN) m with
  | 0 =>
    match updateSumRev m 2 st.2 0 [] with
    | (s, rev) =>
      match Nat.mod s m with
      | 0 => (0, (0, 0 :: rev.reverse))
      | r + 1 => (r + 1, (0, 0 :: rev.reverse))
  | fac + 1 =>
    match updateSumRev m 2 st.2 (fac + 1) [] with
    | (s, rev) =>
      match Nat.mod s m with
      | 0 => (0, (fac + 1, (fac + 1) :: rev.reverse))
      | r + 1 => (r + 1, (fac + 1, (fac + 1) :: rev.reverse))

theorem stepRow_eq (m nextN : Nat) (st : State) :
    stepRow m nextN st = ((step m nextN st).2.sum % m, step m nextN st) := by
  unfold stepRow step
  cases hf : Nat.mod (Nat.mul st.1 nextN) m with
  | zero =>
    dsimp only
    simp only [updateSumRev_eq, List.append_nil, List.reverse_reverse, Nat.zero_add,
      show st.1 * nextN % m = 0 from hf, List.sum_cons]
    cases hr : Nat.mod (update m 2 st.2).sum m with
    | zero => exact Prod.ext (Eq.symm hr) rfl
    | succ r => exact Prod.ext (Eq.symm hr) rfl
  | succ fac =>
    dsimp only
    simp only [updateSumRev_eq, List.append_nil, List.reverse_reverse,
      show st.1 * nextN % m = fac + 1 from hf, List.sum_cons]
    cases hr : Nat.mod (fac + 1 + (update m 2 st.2).sum) m with
    | zero => exact Prod.ext (Eq.symm hr) rfl
    | succ r => exact Prod.ext (Eq.symm hr) rfl

def reduceListRev (m : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc =>
    match Nat.mod x m with
    | 0 => reduceListRev m xs (0 :: acc)
    | v + 1 => reduceListRev m xs ((v + 1) :: acc)

private theorem reduceListRev_eq (m : Nat) : ∀ l acc,
    reduceListRev m l acc = (l.map (· % m)).reverse ++ acc
  | [], acc => rfl
  | x :: xs, acc => by
    unfold reduceListRev
    cases hx : Nat.mod x m with
    | zero => dsimp only; rw [reduceListRev_eq]; change _ = (x % m :: xs.map (· % m)).reverse ++ acc; rw [show x % m = 0 from hx]; simp [List.reverse_cons, List.append_assoc]
    | succ v => dsimp only; rw [reduceListRev_eq]; change _ = (x % m :: xs.map (· % m)).reverse ++ acc; rw [show x % m = v + 1 from hx]; simp [List.reverse_cons, List.append_assoc]

def reduceStateStrict (m : Nat) (st : State) : State :=
  match Nat.mod st.1 m with
  | 0 => (0, (reduceListRev m st.2 []).reverse)
  | f + 1 => (f + 1, (reduceListRev m st.2 []).reverse)

theorem reduceStateStrict_eq (m : Nat) (st : State) : reduceStateStrict m st = reduceState m st := by
  unfold reduceStateStrict reduceState
  rw [reduceListRev_eq, List.append_nil, List.reverse_reverse]
  cases hf : Nat.mod st.1 m with
  | zero => exact Prod.ext (Eq.symm hf) rfl
  | succ f => exact Prod.ext (Eq.symm hf) rfl

def advance (m : Nat) : Nat → Nat → State → State
  | 0, _, s => s
  | k + 1, n, s =>
    match stepRow m (Nat.add n 1) s with
    | (_, s') => advance m k (Nat.add n 1) s'

theorem advance_eq (m : Nat) : ∀ k n, advance m k n (state m n) = state m (n + k)
  | 0, n => rfl
  | k + 1, n => by
    simp only [advance, stepRow_eq]
    change advance m k (n + 1) (state m (n + 1)) = state m (n + (k + 1))
    rw [advance_eq m k (n + 1), Nat.add_assoc, Nat.add_comm 1 k]

def runRows (b : Book) (m : Nat) : Nat → Nat → State → Option State
  | 0, _, s => some s
  | k + 1, n, s =>
    match stepRow m (Nat.add n 1) s with
    | (r, s') =>
      match rowOk b (Nat.add n 1) r with
      | true => runRows b m k (Nat.add n 1) s'
      | false => none

def runRowsTimed (tb : TimedBook) (m : Nat) : Nat → Nat → State → Option State
  | 0, _, s => some s
  | k + 1, n, s =>
    match stepRow m (Nat.add n 1) s with
    | (r, s') =>
      match rowOkTimed tb (Nat.add n 1) r with
      | true => runRowsTimed tb m k (Nat.add n 1) s'
      | false => none

theorem runRowsTimed_eq (tb : TimedBook) (m : Nat) : ∀ k n s,
    runRowsTimed tb m k n s = runRows (toBook tb) m k n s
  | 0, _, _ => rfl
  | k + 1, n, s => by
    unfold runRowsTimed runRows
    cases stepRow m (Nat.add n 1) s with
    | mk r s' =>
      dsimp only
      rw [rowOkTimed_eq]
      cases rowOk (toBook tb) (Nat.add n 1) r <;> [rfl; exact runRowsTimed_eq tb m k (Nat.add n 1) s']

theorem runRows_sound (b : Book) (m : Nat) (hval : validBook m b = true) :
    ∀ k n s', runRows b m k n (state m n) = some s' →
      state m (n + k) = s' ∧
      ∀ j p, n + 1 ≤ j → j ≤ n + k → 9 ≤ j → j ≤ p → p ∈ b.map Prod.fst →
        ∃ q : ℕ, q.Prime ∧ p ∣ q - 1 ∧ (seq j : ZMod q) ≠ 0 ∧ (seq j : ZMod q) ^ ((q - 1) / p) ≠ 1
  | 0, n, s', h => by
    simp only [runRows, Option.some.injEq] at h
    exact ⟨h, fun j _ h1 h2 => by omega⟩
  | k + 1, n, s', h => by
    simp only [runRows, stepRow_eq] at h
    change (match rowOk b (n + 1) ((state m (n + 1)).2.sum % m) with
      | true => runRows b m k (n + 1) (state m (n + 1))
      | false => none) = some s' at h
    cases hrow : rowOk b (n + 1) ((state m (n + 1)).2.sum % m) with
    | false => rw [hrow] at h; cases h
    | true =>
      rw [hrow] at h
      have hrec := runRows_sound b m hval k (n + 1) s' h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrec.1, fun j p hj1 hj2 h9 hjp hp => ?_⟩
      by_cases hjeq : j = n + 1
      · subst hjeq
        exact witness_of_rowOk hrow hval (state_sum m (n + 1)).symm hp h9 hjp
      · exact hrec.2 j p (by omega) (by omega) h9 hjp hp

end OeisA113258.BookCheck
end


section
namespace OeisA113258.Interval9To100
open PackedCompute BookCheck

def b0 : Book := [(11,[23,67]),(13,[53]),(17,[103,137]),(19,[191]),(23,[47]),(29,[59,233]),(31,[311]),(37,[149,223]),(41,[83,739]),(43,[173,431]),(47,[283,659]),(53,[107]),(59,[709]),(61,[367]),(67,[269]),(71,[569,853]),(73,[293]),(79,[317,1423]),(83,[167]),(89,[179,1069]),(97,[389]),(101,[607]),(103,[619]),(107,[643,857]),(109,[1091]),(113,[227,1583]),(127,[509,2287]),(131,[263,787]),(137,[823]),(139,[557]),(149,[1193]),(151,[907]),(157,[1571,3769]),(163,[653,2609]),(167,[2339,5011]),(173,[347,1039]),(179,[359,1433]),(181,[1087,1811]),(191,[383,2293]),(193,[773,1931])]
def b1 : Book := [(197,[3547]),(199,[797,2389]),(211,[2111]),(223,[2677,6691]),(227,[5449,5903]),(229,[2749]),(233,[467]),(239,[479]),(241,[1447]),(251,[503]),(257,[1543]),(263,[1579]),(269,[2153]),(271,[1627]),(277,[1109,1663]),(281,[563]),(283,[1699]),(293,[587]),(307,[1229]),(311,[1867]),(313,[1879]),(317,[8243]),(331,[1987]),(337,[3371]),(347,[2083]),(349,[3491]),(353,[4943]),(359,[719]),(367,[2203]),(373,[1493,2239]),(379,[4549]),(383,[4597]),(389,[9337]),(397,[2383]),(401,[3209]),(409,[1637]),(419,[839,5867]),(421,[4211]),(431,[863]),(433,[1733])]
def b2 : Book := [(439,[4391]),(443,[887]),(449,[3593]),(457,[13711]),(461,[2767]),(463,[5557]),(467,[2803]),(479,[3833,5749]),(487,[1949,4871]),(491,[983]),(499,[1997]),(503,[3019]),(509,[1019]),(521,[16673]),(523,[5231,6277]),(541,[9739]),(547,[5471]),(557,[3343]),(563,[7883]),(569,[6829,10243]),(571,[5711]),(577,[2309]),(587,[8219]),(593,[1187]),(599,[4793]),(601,[3607]),(607,[3643]),(613,[6131]),(617,[4937]),(619,[2477]),(631,[6311,7573]),(641,[1283]),(643,[7717]),(647,[9059]),(653,[1307]),(659,[1319]),(661,[3967,7933]),(673,[2693]),(677,[5417,9479]),(683,[1367])]
def b3 : Book := [(691,[6911]),(701,[12619,21031]),(709,[2837]),(719,[1439]),(727,[2909]),(733,[7331]),(739,[2957]),(743,[1487]),(751,[4507]),(757,[12113]),(761,[1523]),(769,[7691]),(773,[4639]),(787,[4723]),(797,[4783]),(809,[1619,6473]),(811,[8111]),(821,[6569]),(823,[8231,19753]),(827,[11579]),(829,[8291]),(839,[10069,25171]),(853,[3413]),(857,[6857]),(859,[18899]),(863,[5179]),(877,[14033]),(881,[15859]),(883,[3533]),(887,[5323]),(907,[5443]),(911,[1823]),(919,[3677]),(929,[7433]),(937,[5623]),(941,[5647]),(947,[5683]),(953,[1907]),(967,[15473]),(971,[5827])]
def b4 : Book := [(977,[7817]),(983,[13763]),(991,[17839]),(997,[3989]),(1009,[10091]),(1013,[2027]),(1019,[2039]),(1021,[10211]),(1031,[2063]),(1033,[4133]),(1039,[4157]),(1049,[2099]),(1051,[12613]),(1061,[6367]),(1063,[4253]),(1069,[10691]),(1087,[4349]),(1091,[6547]),(1093,[4373]),(1097,[15359]),(1103,[2207]),(1109,[13309]),(1117,[6703]),(1123,[4493]),(1129,[4517]),(1151,[6907]),(1153,[25367]),(1163,[37217]),(1171,[7027]),(1181,[14173]),(1187,[9497]),(1193,[7159]),(1201,[7207]),(1213,[14557]),(1217,[29209]),(1223,[2447]),(1229,[2459]),(1231,[19697]),(1237,[19793]),(1249,[12491])]
def b5 : Book := [(1259,[17627]),(1277,[25541]),(1279,[12791]),(1283,[7699]),(1289,[2579,10313]),(1291,[12911]),(1297,[5189]),(1301,[26021]),(1303,[20849]),(1307,[10457]),(1319,[23743]),(1321,[7927]),(1327,[5309]),(1361,[8167]),(1367,[10937]),(1373,[16477]),(1381,[8287]),(1399,[25183]),(1409,[2819]),(1423,[5693,8539]),(1427,[8563]),(1429,[5717]),(1433,[8599]),(1439,[2879]),(1447,[34729]),(1451,[2903]),(1453,[5813]),(1459,[14591]),(1471,[23537]),(1481,[2963]),(1483,[14831]),(1487,[8923]),(1489,[14891]),(1493,[20903]),(1499,[2999]),(1511,[3023]),(1523,[21323]),(1531,[9187]),(1543,[6173]),(1549,[6197])]
def b6 : Book := [(1553,[9319]),(1559,[3119]),(1567,[6269]),(1571,[12569]),(1579,[6317]),(1583,[3167]),(1597,[6389]),(1601,[3203]),(1607,[9643]),(1609,[16091]),(1613,[9679]),(1619,[12953]),(1621,[29179]),(1627,[29287]),(1637,[62207]),(1657,[26513]),(1663,[6653]),(1667,[13337]),(1669,[16691]),(1693,[10159]),(1697,[13577]),(1699,[20389]),(1709,[20509]),(1721,[34421]),(1723,[17231]),(1733,[3467,10399]),(1741,[38303]),(1747,[17471]),(1753,[7013]),(1759,[31663]),(1777,[7109]),(1783,[21397]),(1787,[10723]),(1789,[17891,32203]),(1801,[21613]),(1811,[3623]),(1823,[10939]),(1831,[10987]),(1847,[11083]),(1861,[74441])]
def b7 : Book := [(1867,[18671]),(1871,[14969]),(1873,[11239]),(1877,[15017]),(1879,[7517,22549]),(1889,[3779]),(1901,[3803,68437]),(1907,[11443]),(1913,[26783,38261]),(1931,[3863]),(1933,[23197]),(1949,[35083]),(1951,[42923]),(1973,[3947]),(1979,[39581]),(1987,[7949]),(1993,[11959]),(1997,[87869]),(1999,[19991]),(2003,[4007]),(2011,[24133]),(2017,[8069]),(2027,[12163]),(2029,[8117]),(2039,[4079]),(2053,[94439]),(2063,[4127]),(2069,[4139,16553]),(2081,[12487]),(2083,[33329]),(2087,[37567]),(2089,[45959]),(2099,[25189]),(2111,[16889]),(2113,[25357]),(2129,[4259]),(2131,[59669]),(2137,[12823]),(2141,[4283]),(2143,[8573])]
def b8 : Book := [(2153,[12919]),(2161,[12967]),(2179,[47939]),(2203,[13219]),(2207,[17657]),(2213,[26557]),(2221,[13327]),(2237,[31319]),(2239,[22391]),(2243,[71777]),(2251,[22511]),(2267,[45341]),(2269,[22691]),(2273,[4547]),(2281,[13687]),(2287,[13723]),(2293,[9173]),(2297,[32159]),(2309,[32327]),(2311,[27733]),(2333,[13999]),(2339,[4679]),(2341,[42139]),(2347,[14083]),(2351,[4703]),(2357,[14143]),(2371,[52163]),(2377,[42787]),(2381,[28573]),(2383,[9533]),(2389,[28669,43003]),(2393,[4787]),(2399,[4799]),(2411,[19289]),(2417,[14503]),(2423,[29077]),(2437,[9749]),(2441,[48821]),(2447,[14683]),(2459,[4919])]
def b9 : Book := [(2467,[24671]),(2473,[39569]),(2477,[34679]),(2503,[25031]),(2521,[30253]),(2531,[15187]),(2539,[25391]),(2543,[5087]),(2549,[5099]),(2551,[15307]),(2557,[46027]),(2579,[30949]),(2591,[46639]),(2593,[15559]),(2609,[20873]),(2617,[26171]),(2621,[15727]),(2633,[94789]),(2647,[10589]),(2657,[37199]),(2659,[26591]),(2663,[31957]),(2671,[26711]),(2677,[10709]),(2683,[10733,42929]),(2687,[37619]),(2689,[26891]),(2693,[5387]),(2699,[5399]),(2707,[43313]),(2711,[16267]),(2713,[10853]),(2719,[27191]),(2729,[32749]),(2731,[60083]),(2741,[5483]),(2749,[82471]),(2753,[5507]),(2767,[11069,16603]),(2777,[55541])]
def b10 : Book := [(2789,[33469]),(2791,[16747]),(2797,[44753]),(2801,[22409]),(2803,[11213]),(2819,[5639,33829]),(2833,[33997]),(2837,[22697]),(2843,[90977]),(2851,[17107]),(2857,[28571]),(2861,[17167]),(2879,[34549]),(2887,[11549]),(2897,[17383]),(2903,[5807,17419]),(2909,[52363]),(2917,[70009]),(2927,[23417]),(2939,[5879]),(2953,[11813]),(2957,[41399]),(2963,[5927]),(2969,[5939]),(2971,[17827]),(2999,[23993]),(3001,[30011]),(3011,[96353]),(3019,[36229]),(3023,[6047]),(3037,[12149]),(3041,[24329]),(3049,[12197]),(3061,[18367]),(3067,[12269]),(3079,[73897]),(3083,[36997]),(3089,[55603,61781]),(3109,[12437]),(3119,[24953,74857])]
def b11 : Book := [(3121,[49937]),(3137,[25097]),(3163,[12653]),(3167,[114013]),(3169,[95071]),(3181,[19087]),(3187,[50993,57367]),(3191,[95731]),(3203,[19219]),(3209,[25673]),(3217,[51473]),(3221,[38653]),(3229,[12917]),(3251,[19507]),(3253,[32531,110603]),(3257,[19543,45599]),(3259,[13037]),(3271,[71963]),(3299,[6599]),(3301,[52817,59419]),(3307,[13229]),(3313,[99391]),(3319,[33191]),(3323,[39877]),(3329,[6659]),(3331,[33311]),(3343,[73547]),(3347,[26777]),(3359,[6719]),(3361,[53777]),(3371,[60679]),(3373,[80953]),(3389,[6779]),(3391,[20347]),(3407,[20443]),(3413,[6827]),(3433,[20599]),(3449,[6899]),(3457,[13829]),(3461,[27689])]
def b12 : Book := [(3463,[34631]),(3467,[27737]),(3469,[13877]),(3491,[6983]),(3499,[13997]),(3511,[21067]),(3517,[35171]),(3527,[21163]),(3529,[35291]),(3533,[42397]),(3539,[7079]),(3541,[21247]),(3547,[21283]),(3557,[85369]),(3559,[35591]),(3571,[42853]),(3581,[21487]),(3583,[21499]),(3593,[7187]),(3607,[57713]),(3613,[36131]),(3617,[72341]),(3623,[7247]),(3631,[21787]),(3637,[14549]),(3643,[21859]),(3659,[73181]),(3671,[22027,44053]),(3673,[22039]),(3677,[22063]),(3691,[22147,44293]),(3697,[88729]),(3701,[74021]),(3709,[66763]),(3719,[29753]),(3727,[89449]),(3733,[44797]),(3739,[14957]),(3761,[7523,22567]),(3767,[30137])]
def b13 : Book := [(3769,[15077]),(3779,[7559]),(3793,[15173]),(3797,[22783]),(3803,[7607]),(3821,[7643]),(3823,[38231]),(3833,[229981]),(3847,[61553]),(3851,[7703]),(3853,[15413]),(3863,[7727]),(3877,[108557]),(3881,[46573]),(3889,[38891]),(3907,[15629]),(3911,[7823]),(3917,[31337]),(3919,[39191]),(3923,[23539]),(3929,[47149]),(3931,[62897]),(3943,[15773]),(3947,[55259]),(3967,[39671,63473]),(3989,[47869]),(4001,[24007]),(4003,[24019]),(4007,[24043]),(4013,[48157]),(4019,[8039]),(4021,[72379]),(4027,[64433]),(4049,[48589]),(4051,[64817]),(4057,[16229]),(4073,[8147]),(4079,[32633]),(4091,[24547]),(4093,[49117])]
def b14 : Book := [(4099,[73783]),(4111,[49333]),(4127,[24763]),(4129,[49549]),(4133,[24799]),(4139,[33113]),(4153,[24919]),(4157,[24943]),(4159,[91499]),(4177,[41771]),(4201,[67217]),(4211,[8423]),(4217,[25303]),(4219,[168761]),(4229,[59207]),(4231,[50773]),(4241,[25447]),(4243,[101833,127291]),(4253,[85061]),(4259,[51109]),(4261,[42611]),(4271,[8543]),(4273,[17093]),(4283,[85661]),(4289,[34313]),(4297,[17189]),(4327,[43271]),(4337,[60719]),(4339,[43391]),(4349,[8699]),(4357,[78427]),(4363,[69809]),(4373,[8747]),(4391,[8783]),(4397,[61559]),(4409,[8819]),(4421,[79579]),(4423,[26539]),(4441,[26647]),(4447,[17789])]
def b15 : Book := [(4451,[89021]),(4457,[115883]),(4463,[62483]),(4481,[8963]),(4483,[98627]),(4493,[26959]),(4507,[27043]),(4513,[45131]),(4517,[27103]),(4519,[18077]),(4523,[54277]),(4547,[27283]),(4549,[45491]),(4561,[27367]),(4567,[18269]),(4583,[119159]),(4591,[128549]),(4597,[27583]),(4603,[18413]),(4621,[101663]),(4637,[27823]),(4639,[102059]),(4643,[55717]),(4649,[111577]),(4651,[46511]),(4657,[27943]),(4663,[74609]),(4673,[65423]),(4679,[56149]),(4691,[37529]),(4703,[28219]),(4721,[84979]),(4723,[160583]),(4729,[18917]),(4733,[9467,123059]),(4751,[95021]),(4759,[19037]),(4783,[57397]),(4787,[28723]),(4789,[19157])]
def b16 : Book := [(4793,[9587]),(4799,[38393]),(4801,[28807]),(4813,[28879]),(4817,[125243]),(4831,[48311]),(4861,[29167]),(4871,[9743]),(4877,[68279]),(4889,[39113]),(4903,[49031]),(4909,[58909]),(4919,[9839]),(4931,[29587]),(4933,[29599]),(4937,[69119]),(4943,[9887]),(4951,[89119]),(4957,[89227]),(4967,[29803]),(4969,[59629]),(4973,[69623]),(4987,[19949]),(4993,[19973]),(4999,[19997]),(5003,[10007]),(5009,[90163]),(5011,[50111]),(5021,[40169]),(5023,[30139]),(5039,[10079]),(5051,[10103]),(5059,[50591]),(5077,[81233]),(5081,[10163]),(5087,[40697]),(5099,[71387]),(5101,[112223]),(5107,[30643]),(5113,[51131])]
def b17 : Book := [(5119,[20477,92143]),(5147,[41177]),(5153,[61837]),(5167,[186013]),(5171,[10343]),(5179,[20717]),(5189,[41513]),(5197,[20789]),(5209,[93763]),(5227,[397253,407707]),(5231,[10463]),(5233,[115127]),(5237,[41897]),(5261,[31567]),(5273,[63277]),(5279,[10559]),(5281,[31687]),(5297,[74159]),(5303,[10607]),(5309,[42473]),(5323,[53231]),(5333,[10667,63997]),(5347,[32083]),(5351,[107021]),(5381,[43049]),(5387,[32323]),(5393,[32359]),(5399,[10799]),(5407,[32443]),(5413,[32479]),(5417,[32503]),(5419,[65029]),(5431,[32587,54311]),(5437,[54371]),(5441,[10883]),(5443,[21773]),(5449,[185267]),(5471,[98479]),(5477,[76679]),(5479,[120539])]
def b18 : Book := [(5483,[109661]),(5501,[11003]),(5503,[22013]),(5507,[132169,165211]),(5519,[77267]),(5521,[88337]),(5527,[22109]),(5531,[44249]),(5557,[22229]),(5563,[55631]),(5569,[22277]),(5573,[66877]),(5581,[33487]),(5591,[33547]),(5623,[33739]),(5639,[11279]),(5641,[327179]),(5647,[90353]),(5651,[101719]),(5653,[22613]),(5657,[147083]),(5659,[22637]),(5669,[79367]),(5683,[136393]),(5689,[56891]),(5693,[34159]),(5701,[125423]),(5711,[11423]),(5717,[34303]),(5737,[160637]),(5741,[11483]),(5743,[22973]),(5749,[103483]),(5779,[23117]),(5783,[80963]),(5791,[34747]),(5801,[34807]),(5807,[34843]),(5813,[209269]),(5821,[58211])]
def b19 : Book := [(5827,[34963]),(5839,[23357]),(5843,[35059]),(5849,[11699]),(5851,[35107]),(5857,[163997]),(5861,[46889,105499]),(5867,[82139]),(5869,[70429]),(5879,[70549]),(5881,[70573]),(5897,[82559]),(5903,[11807]),(5923,[130307]),(5927,[47417]),(5939,[47513]),(5953,[23813]),(5981,[215317]),(5987,[35923])]
def book : Book := b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 ++ b10 ++ b11 ++ b12 ++ b13 ++ b14 ++ b15 ++ b16 ++ b17 ++ b18 ++ b19

def checkInterval : Bool :=
  match bookModulus book with
  | 0 => false
  | m + 1 =>
    let s0 := advance (m + 1) 8 0 (1 % (m + 1), [])
    (runRows book (m + 1) 92 8 s0).isSome

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allCells : checkInterval = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validNoMod : validBookNoMod book = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keysByGcd : book.map Prod.fst = gcdPrimeKeys 9 6000 := by decide +kernel

theorem certificates_up_to_100 (n p : ℕ) (hn : 9 ≤ n) (h100 : n ≤ 100)
    (hp : p.Prime) (hnp : n ≤ p) (h6 : p < 6000) :
    ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (seq n : ZMod q) ≠ 0 ∧
      (seq n : ZMod q)^((q-1)/p) ≠ 1 := by
  have hchk := allCells
  unfold checkInterval at hchk
  cases hm : bookModulus book with
  | zero => rw [hm] at hchk; cases hchk
  | succ m =>
    rw [hm] at hchk
    dsimp only at hchk
    have hs0 : advance (m + 1) 8 0 (1 % (m + 1), []) = state (m + 1) 8 := by
      simpa [state] using advance_eq (m + 1) 8 0
    rw [hs0, Option.isSome_iff_exists] at hchk
    obtain ⟨s', hs'⟩ := hchk
    have hkey : p ∈ book.map Prod.fst := by
      rw [keysByGcd, gcdPrimeKeys_eq, mem_primeKeys]
      exact ⟨by omega, h6, hp⟩
    exact (runRows_sound book (m + 1) (hm ▸ validBook_of_noMod validNoMod) 92 8 s' hs').2
      n p (by omega) (by omega) hn hnp hkey

end OeisA113258.Interval9To100
end

section
namespace OeisA113258

/- Unconditionally exclude every exponent with a prime factor below 6000
for all indices 5 through 100. -/
theorem no_perfect_power_through_100_of_small_factor {n b e p : ℕ}
    (hn : 5 ≤ n) (h100 : n ≤ 100) (he : 2 ≤ e) (hp : p.Prime)
    (hd : p ∣ e) (h6 : p < 6000) : a n ≠ b^e := by
  intro heq
  by_cases hs : n ≤ 8
  · exact ne_power_five_to_eight hn hs he heq
  have hnp := exponent_factors_ge_index hn hp hd he heq
  obtain ⟨j, hj⟩ := hd
  have hpow : a n = (b^j)^p := by rw [heq, hj, ← pow_mul, Nat.mul_comm p j]
  obtain ⟨q, hq, hpq, hz, hw⟩ :=
    Interval9To100.certificates_up_to_100 n p (by omega) h100 hp hnp h6
  exact exclude_power_by_witness (t := a n) hq hpq hz hw _ hpow

/- At every index from 5 to 100, the stated special case of Laurent's
Corollary 2 alone suffices to exclude all nontrivial powers. -/
end OeisA113258
end

section
/- Elementary explicit parameters for the A113258 determinant argument.
All logarithms are natural. The computations here use real inequalities alone. -/
open Real
namespace OeisA113258.Direct

theorem log_five_bounds : (1.6 : ℝ) < log 5 ∧ log 5 < 1.62 := by
  have h₁ := Real.log_lt_log (by positivity : (0:ℝ)<2^37)
    (by norm_num : (2:ℝ)^37 < 5^16)
  have h₂ := Real.log_lt_log (by positivity : (0:ℝ)<5^3)
    (by norm_num : (5:ℝ)^3 < 2^7)
  rw [Real.log_pow, Real.log_pow] at h₁ h₂
  norm_num1 at h₁ h₂
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private theorem DirectParameters_log_three_thousand : log (3000:ℝ) < 8.05 := by
  have hpow : (3000:ℝ) = 3*(2*5)^3 := by norm_num
  rw [hpow, Real.log_mul (by norm_num) (by norm_num), Real.log_pow,
    Real.log_mul (by norm_num) (by norm_num)]
  -- 3*log(2)+3*log(5)+log(3)<8.05 using 3*log(5)<7*log(2).
  have h := Real.log_lt_log (by norm_num : 0<(5:ℝ)^3) (by norm_num : (5:ℝ)^3<2^7)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num1 at h ⊢
  linarith [Real.log_three_lt_d9,Real.log_two_lt_d9]

private theorem DirectParameters_log_six_thousand : log (6000:ℝ) < 9 := by
  rw [show (6000:ℝ) = 3000*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith [DirectParameters_log_three_thousand,Real.log_two_lt_d9]

noncomputable def rows (p : ℝ) : ℕ := ⌊2*log p⌋₊+8
noncomputable def halfColumns (L : ℕ) (v : ℝ) : ℕ := ⌈3*L*v⌉₊

theorem rows_bounds {p : ℝ} (hp : 1 ≤ p) :
    2*log p+7 ≤ (rows p : ℝ) ∧ (rows p : ℝ) ≤ 2*log p+8 := by
  have hz : 0 ≤ 2*log p := by have := Real.log_nonneg hp; linarith
  dsimp [rows]
  push_cast
  constructor
  · linarith [Nat.lt_floor_add_one (2*log p)]
  · linarith [Nat.floor_le hz]

theorem columns_bounds (L : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    6*L*v ≤ (2*halfColumns L v : ℕ) ∧ (2*halfColumns L v : ℕ) ≤ 6*L*v+2 := by
  dsimp [halfColumns]
  push_cast
  have hz : 0 ≤ 3*(L:ℝ)*v := by positivity
  constructor
  · linarith [Nat.le_ceil (3*(L:ℝ)*v)]
  · linarith [Nat.ceil_lt_add_one hz]

private theorem DirectParameters_row_envelope {x k c : ℝ} (hk : 0 < k) (hx : k ≤ x)
    (hc : 8 ≤ c) (hlog : 2*log k+8 ≤ c) :
    (rows x : ℝ)^2*k ≤ c^2*x ∧ (rows x : ℝ)*k ≤ c*x := by
  have hx0 := hk.trans_le hx
  have hy : 0 < x/k := div_pos hx0 hk
  let s := √(x/k)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr ((le_div_iff₀ hk).mpr (by linarith))
  have hs2 : s^2*k = x := by dsimp [s]; rw [Real.sq_sqrt hy.le]; field_simp
  have hr := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
  have hslog : log s = log (x/k)/2 := Real.log_sqrt hy.le
  rw [Real.log_div hx0.ne' hk.ne'] at hslog
  have hL : (rows x : ℝ) ≤ c*s := by
    by_cases h1 : 1 ≤ x
    · have hh := (rows_bounds h1).2
      nlinarith [mul_nonneg (by linarith : 0≤c-4) (by linarith : (0 : ℝ) ≤ s - 1)]
    · have h0 : 2*log x ≤ 0 := by nlinarith [Real.log_nonpos hx0.le (by linarith : x≤1)]
      have he : rows x = 8 := by simp [rows,Nat.floor_of_nonpos h0]
      rw [he]; push_cast
      nlinarith [mul_nonneg (by linarith : 0≤c) (by linarith : (0 : ℝ) ≤ s - 1)]
  have h0 : 0 ≤ (rows x : ℝ) := by positivity
  have hsq := mul_self_le_mul_self h0 hL
  constructor
  · calc
      (rows x : ℝ)^2 * k ≤ (c*s)^2*k := mul_le_mul_of_nonneg_right (by nlinarith) hk.le
      _ = c^2*x := by rw [← hs2]; ring
  · calc
      (rows x : ℝ)*k ≤ (c*s)*k := mul_le_mul_of_nonneg_right hL hk.le
      _ ≤ c*x := by rw [← hs2]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hk.le) (by linarith) : 0≤c*k*s) (by linarith : (0 : ℝ) ≤ s - 1)]

/- Above either endpoint, the determinant exponent is smaller than the
negative logarithm forced by the factorial gap. -/
theorem endpoint_small {p : ℝ} (hp : 3000 ≤ p) :
    0.81 * (6*(rows p : ℝ)^2 + 2*rows p) < 0.96*(p-1) := by
  obtain ⟨h,h'⟩ := DirectParameters_row_envelope (by norm_num : (0:ℝ)<3000) hp
    (by norm_num : (8:ℝ)≤24.1) (by linarith [DirectParameters_log_three_thousand] : 2*log 3000+8 ≤ 24.1)
  nlinarith

theorem endpoint_large {p : ℝ} (hp : 6000 ≤ p) :
    0.81 * (6*(rows p : ℝ)^2 + 2*rows p) < 0.6*(p-1) := by
  obtain ⟨h,h'⟩ := DirectParameters_row_envelope (by norm_num : (0:ℝ)<6000) hp
    (by norm_num : (8:ℝ)≤26) (by linarith [DirectParameters_log_six_thousand] : 2*log 6000+8 ≤ 26)
  nlinarith

end OeisA113258.Direct
end

section
namespace OeisA113258.Direct

/- The positive logarithmic discrepancy bound needed for the direct cutoff. -/
def LogBound : Prop :=
  ∀ (H p b : ℕ), 3000 ≤ p → 3 ≤ b → p.Coprime H →
    0 < (p:ℝ)*Real.log b - H*Real.log 2 →
      -(0.81:ℝ)*(6*(rows p : ℝ)^2+2*rows p)*Real.log b <
        Real.log ((p:ℝ)*Real.log b-H*Real.log 2)

end OeisA113258.Direct
end

section
namespace OeisA113258.Direct
open Real

/- An upper estimate for a logarithmic discrepancy from a certified integer gap. -/
theorem discrepancy_of_gap {N F p b : ℕ} (hb : 3 ≤ b)
    (hF : 4*F ≤ N)
    (hlo : (2:ℕ)^N < b^p) (hhi : b^p < 2^N+2^(4*F)) :
    let L : ℝ := (p:ℝ)*log b - N*log 2
    0 < L ∧ log L < ((4:ℝ)*F - N)*log 2 ∧ (p:ℝ)*log b < (N+1)*log 2 := by
  dsimp only
  have hB : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hS : 0 < (2:ℝ)^N := by positivity
  have hT : 0 < (2:ℝ)^(4*F) := by positivity
  have hY : 0 < (b:ℝ)^p := by positivity
  have low : (2:ℝ)^N < (b:ℝ)^p := by exact_mod_cast hlo
  have high : (b:ℝ)^p < 2^N + 2^(4*F) := by exact_mod_cast hhi
  have small : (2:ℝ)^(4*F) ≤ 2^N := pow_le_pow_right₀ (by norm_num) hF
  have high2 : (b:ℝ)^p < 2^(N+1) := by rw [pow_succ]; linarith
  have lp := Real.log_lt_log hS low
  rw [Real.log_pow,Real.log_pow] at lp
  have lu := Real.log_lt_log hY high2
  rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at lu
  refine ⟨sub_pos.mpr lp, ?_, lu⟩
  have hratio : log ((b:ℝ)^p / 2^N) = (p:ℝ)*log b - N*log 2 := by
    rw [Real.log_div hY.ne' hS.ne', Real.log_pow, Real.log_pow]
  have hinc := Real.log_le_sub_one_of_pos (div_pos hY hS)
  rw [hratio] at hinc
  have hratio' : (b:ℝ)^p / 2^N - 1 < (2:ℝ)^(4*F) / 2^N := by
    rw [sub_lt_iff_lt_add]
    calc
      (b:ℝ)^p / 2^N < ((2:ℝ)^(4*F) + 2^N) / 2^N := div_lt_div_of_pos_right (by linarith) hS
      _ = _ := by rw [add_div, div_self hS.ne']
  have l2 := Real.log_lt_log (sub_pos.mpr lp) (hinc.trans_lt hratio')
  rw [Real.log_div hT.ne' hS.ne', Real.log_pow, Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat] at l2
  linarith

end OeisA113258.Direct
end

section
namespace OeisA113258.Direct
open Real

/- A logarithmic lower bound is incompatible with a factorial exponential gap
as soon as the determinant size falls below the stated fraction of p−1. -/
theorem endpoint_contradiction (h : LogBound) {N F p b : ℕ} {d : ℝ}
    (hthree : 3000 ≤ p) (hb : 3 ≤ b) (hc : p.Coprime N) (hd : 0 ≤ d)
    (hsize : d*N ≤ (N:ℝ)-4*F)
    (hrows : 0.81*(6*(rows p:ℝ)^2+2*rows p) < d*((p:ℝ)-1))
    (hF : 4*F ≤ N) (hlo : (2:ℕ)^N < b^p) (hhi : b^p < 2^N+2^(4*F)) : False := by
  obtain ⟨hpos,hgap,hup⟩ := discrepancy_of_gap hb hF hlo hhi
  have hl := h N p b hthree hb hc hpos
  have h2 : (0:ℝ) < log 2 := Real.log_pos (by norm_num)
  have h2b : log 2 ≤ log (b:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2≤b))
  have hb0 := h2.trans_le h2b
  have hbp : ((p:ℝ)-1)*log b ≤ (N:ℝ)*log 2 := by linarith only [hup,h2b]
  have hchain := calc
    0.81*(6*(rows p:ℝ)^2+2*rows p)*log b < (d*((p:ℝ)-1))*log b :=
      mul_lt_mul_of_pos_right hrows hb0
    _ = d*(((p:ℝ)-1)*log b) := by ring
    _ ≤ d*((N:ℝ)*log 2) := mul_le_mul_of_nonneg_left hbp hd
    _ = (d*N)*log 2 := by ring
    _ ≤ ((N:ℝ)-4*F)*log 2 := mul_le_mul_of_nonneg_right hsize h2.le
  linarith only [hl,hgap,hchain]

end OeisA113258.Direct
end

section
namespace OeisA113258.ValEval
def powAux (m b : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | k+1, e =>
    if e = 0 then 1 % m else
      let s := (powAux m b k (e/2))^2
      if e%2 = 0 then s % m else s*b % m

def powMod (m b e : Nat) : Nat := powAux m b e e

def factStream (m : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k+1, i, f =>
    let g := (i+1)*f % m
    g :: factStream m k (i+1) g

def residueTerms (m d n : Nat) : List Nat :=
  List.zipWith (powMod m) (factStream m n 0 (1%m)) (factStream d n 0 (1%d)).reverse

def rawResidue (m d n : Nat) : Nat := (residueTerms m d n).sum % m

def check (n q : Nat) : Bool :=
  match rawResidue (q^2) (q*(q-1)) n with
  | 0 => false
  | k+1 => (k+1)%q == 0

end OeisA113258.ValEval
end

section
namespace OeisA113258.ValEval

theorem powAux_eq (m b : Nat) : ∀ k e : Nat, e ≤ k → powAux m b k e = b^e % m := by
  intro k
  induction k with
  | zero => intro e h; have := Nat.eq_zero_of_le_zero h; subst e; rfl
  | succ k ih =>
    intro e h
    rw [powAux]
    split
    · rename_i hz; subst e; simp
    · rename_i hz
      rw [ih (e/2) (by omega)]
      split
      · rename_i he
        conv_rhs => rw [show e = (e/2)*2 by omega, pow_mul]
        exact (Nat.pow_mod _ _ _).symm
      · rename_i he
        conv_rhs => rw [show e = (e/2)*2+1 by omega, pow_succ, pow_mul]
        rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem powMod_eq (m b e : Nat) : powMod m b e = b^e % m :=
  powAux_eq m b e e (le_refl _)

theorem factStream_eq (m : Nat) (k i : Nat) :
    factStream m k i (i.factorial%m) =
    List.ofFn (fun x : Fin k => (i+1+x.val).factorial % m) := by
  induction k generalizing i with
  | zero => simp [factStream]
  | succ k ih =>
    rw [factStream, List.ofFn_succ]
    have hg : (i+1)*(i.factorial%m)%m = (i+1).factorial%m := by
      rw [Nat.factorial_succ, Nat.mul_mod_mod]
    rw [hg, ih]
    simp only [Fin.val_zero, Nat.add_zero, List.cons.injEq, true_and]
    congr 1
    funext j
    congr 2
    simp only [Fin.val_succ]
    omega

theorem residueTerms_eq (m d n : Nat) :
    residueTerms m d n = List.ofFn (fun i : Fin n =>
      powMod m ((i.val+1).factorial%m) ((n-i.val).factorial%d)) := by
  unfold residueTerms
  rw [← Nat.factorial_zero, factStream_eq, factStream_eq]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zipWith, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn]
    have hii : i < n := by simpa using hj
    simp only [Nat.factorial_zero, Nat.zero_add]
    have he : 1 + (n-1-i) = n-i := by omega
    rw [Nat.add_comm 1 i, he]

theorem rawResidue_eq (m d n : Nat)
    (hc : ∀ i : Fin n, (((i.val+1).factorial : Nat) : ZMod m)^d = 1) :
    rawResidue m d n =
      (∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial)%m := by
  unfold rawResidue
  rw [residueTerms_eq, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_mod,
      ← pow_eq_pow_mod _ (hc i)]

def seq (n : Nat) : Nat := ∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial

/- Evaluate the exact sequence in the upstream statement for a prime q above the index. -/
theorem squareResidue_eq {q n : Nat} (hq : q.Prime) (hnq : n < q) :
    rawResidue (q^2) (q*(q-1)) n = seq n % (q^2) := by
  apply rawResidue_eq
  intro i
  have hc : (i.val+1).factorial.Coprime q :=
    (hq.coprime_iff_not_dvd.mpr (by rw [hq.dvd_factorial]; omega)).symm
  have hm := (ZMod.natCast_eq_natCast_iff _ _ (q^2)).mpr (Nat.ModEq.pow_totient (hc.pow_right 2))
  simpa [Nat.totient_prime_pow_succ hq] using hm

/- A witness with a single factor q automatically handles every p at its index. -/
theorem not_power_of_squareResidue {q n : Nat} (hq : q.Prime) (hnq : n < q)
    (hz : rawResidue (q^2) (q*(q-1)) n ≠ 0)
    (hd : q ∣ rawResidue (q^2) (q*(q-1)) n)
    {p b : Nat} (hp : 2 ≤ p) : seq n ≠ b^p := by
  rw [squareResidue_eq hq hnq] at hz hd
  have hqq : q ∣ q^2 := by exact dvd_pow_self _ (by decide)
  have hdiv : q ∣ seq n := (Nat.dvd_mod_iff hqq).1 hd
  intro he
  rw [he] at hdiv
  have hq2 := pow_dvd_pow_of_dvd_of_le (hq.dvd_of_dvd_pow hdiv) hp
  exact hz (Nat.mod_eq_zero_of_dvd (he ▸ hq2))



end OeisA113258.ValEval
end

section
namespace OeisA113258.ValEval
def rows0 : List (Nat × Nat) := [(9,113),(10,11069)]
theorem checked0 : rows0.all (fun x => check x.1 x.2) = true := by decide +kernel
end OeisA113258.ValEval
end

section
namespace OeisA113258.ValEval
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem valCheck_sound {n q : Nat} (hp : q.Prime) (hn : n<q) (hc : ValEval.check n q = true)
    {e b : Nat} (he : 2 ≤ e) : seq n ≠ b^e := by
  unfold ValEval.check at hc
  cases h : rawResidue (q^2) (q*(q-1)) n with
  | zero => simp [h] at hc
  | succ k =>
    have hk : (k+1)%q = 0 := by simpa only [h, beq_iff_eq] using hc
    apply not_power_of_squareResidue hp hn _ _ he
    · rw [h]; exact Nat.succ_ne_zero _
    · rw [h]; exact Nat.dvd_of_mod_eq_zero hk
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def isPrimeTrial (q : Nat) : Bool :=
  decide (2 ≤ q) && (List.range (q.sqrt+1)).all (fun d => decide (d < 2 ∨ q%d ≠ 0))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem isPrimeTrial_sound {q : Nat} (h : isPrimeTrial q = true) : q.Prime := by
  rcases Bool.and_eq_true_iff.mp h with ⟨h1,h2⟩
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h1, ?_⟩
  intro d hd hq hdvd
  have hle : d < q.sqrt+1 := by omega
  have := List.all_eq_true.mp h2 d (List.mem_range.mpr hle)
  have hr : d<2 ∨ q%d ≠ 0 := of_decide_eq_true this
  exact (hr.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def tableWellFormed (xs : List (Nat × Nat)) : Bool :=
  xs.all (fun x => isPrimeTrial x.2 && decide (x.1<x.2))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem notPower_of_valuationTable (rows : List (Nat × Nat))
    (arith : rows.all (fun x => ValEval.check x.1 x.2) = true)
    (domain : tableWellFormed rows = true)
    {n q : Nat} (hmem : (n,q) ∈ rows) {e b : Nat} (he : 2 ≤ e) :
    (∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial) ≠ b^e := by
  have ha := List.all_eq_true.mp arith (n,q) hmem
  have ht := List.all_eq_true.mp domain (n,q) hmem
  have hh := Bool.and_eq_true_iff.mp ht
  have ht' : q.Prime ∧ n < q := ⟨isPrimeTrial_sound hh.1, of_decide_eq_true hh.2⟩
  exact valCheck_sound ht'.1 ht'.2 ha he

set_option maxRecDepth 100000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem firstValuationTable_correct {n q : Nat} (hmem : (n,q) ∈ ValEval.rows0)
    {e b : Nat} (he : 2 ≤ e) :
    (∑ i ∈ Finset.range n, (i+1).factorial ^ (n-i).factorial) ≠ b^e :=
  notPower_of_valuationTable _ ValEval.checked0 (by decide +kernel) hmem he

end OeisA113258.ValEval
end

section
/- Reduction of the A113258 exponent cutoff to the direct determinant inequality. -/
namespace OeisA113258.Direct
open Real

private theorem DirectSequence_odd_partial_sum (n t : ℕ) : Odd (FactorialSeries.partialSum n (t+1)) := by
  induction t with
  | zero => simp [FactorialSeries.partialSum]
  | succ t ih =>
    change Odd (FactorialSeries.partialSum n (t+1) + (t+2).factorial ^ (n-(t+1)).factorial)
    apply ih.add_even
    apply Even.pow_of_ne_zero _ (Nat.factorial_pos _).ne'
    exact even_iff_two_dvd.mpr (Nat.dvd_factorial (by decide) (by omega))

/- The direct logarithmic estimate supplies the complete finite exponent cutoff. -/
theorem analyticCutoff_of_logBound (h : LogBound) : AnalyticCutoff := by
  intro n p b hn hp hab
  by_cases hsmall : n ≤ 10
  · have hor : n = 9 ∨ n = 10 := by omega
    rcases hor with rfl | rfl
    · exact False.elim (ValEval.firstValuationTable_correct (n:=9) (q:=113) (by decide +kernel) hp.two_le hab)
    · exact False.elim (ValEval.firstValuationTable_correct (n:=10) (q:=11069) (by decide +kernel) hp.two_le hab)
  have hnp := exponent_factors_ge_index (by omega : 4 < n) hp (dvd_refl p) hp.two_le hab
  have hterm : FactorialSeries.term n = a n := by
    simp only [FactorialSeries.term, FactorialSeries.partialSum_eq, a]
  have ht : Odd (FactorialSeries.term n) := by
    simpa only [show n-1+1 = n by omega, FactorialSeries.term] using DirectSequence_odd_partial_sum n (n-1)
  rw [hterm, hab] at ht
  have hodd := (Nat.odd_pow_iff hp.ne_zero).mp ht
  obtain ⟨hlo,hi⟩ := FactorialSeries.gap_bounds hn
  rw [hterm, hab] at hlo hi
  have hbase : 1 < b := by
    by_contra! hb
    have hsmall := Nat.pow_le_pow_left hb p
    simp only [one_pow] at hsmall
    have hpos : 0 < 2^(n-1).factorial := by positivity
    omega
  have hb : 3 ≤ b := by obtain ⟨k,hk⟩ := hodd; omega
  have hc : p.Coprime (n-1).factorial := hp.coprime_iff_not_dvd.mpr (by
    rw [hp.dvd_factorial]; omega)
  have hfac : (n-1).factorial = (n-1)*(n-2).factorial := by
    rw [show n-1 = n-2+1 by omega, Nat.factorial_succ]
  have hten : 10*(n-2).factorial ≤ (n-1).factorial := by
    rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
  have hfour : 4*(n-2).factorial ≤ (n-1).factorial := by omega
  constructor
  · by_contra! hp6
    have hr : 6000 ≤ (p:ℝ) := by exact_mod_cast hp6
    have htR : 10*((n-2).factorial:ℝ) ≤ (n-1).factorial := by exact_mod_cast hten
    exact endpoint_contradiction h (by omega) hb hc (by norm_num : (0:ℝ)≤0.6)
      (by linarith only [htR]) (endpoint_large hr) hfour hlo hi
  · by_cases h100 : n ≤ 100
    · exact Or.inr h100
    left
    by_contra! hp3
    have hr : 3000 ≤ (p:ℝ) := by exact_mod_cast hp3
    have hhundred : 100*(n-2).factorial ≤ (n-1).factorial := by
      rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
    have htR : 100*((n-2).factorial:ℝ) ≤ (n-1).factorial := by exact_mod_cast hhundred
    exact endpoint_contradiction h hp3 hb hc (by norm_num : (0:ℝ)≤0.96)
      (by linarith only [htR]) (endpoint_small hr) hfour hlo hi

/- Published-problem statement reduced to the direct logarithm inequality and finite residues. -/
end OeisA113258.Direct
end

section
open Real
namespace OeisA113258.Direct

private theorem DirectAdmissible_logK_small {K : ℝ} (hK : 100 ≤ K) : log K ≤ K/20 := by
  have h100 : log (100:ℝ) < 5 := by
    rw [show (100:ℝ) = (2*5)^2 by norm_num, log_pow, log_mul (by norm_num) (by norm_num)]
    norm_num1
    linarith [Real.log_two_lt_d9, log_five_bounds.2]
  have hr := Real.log_le_sub_one_of_pos (by linarith : 0 < K/100)
  rw [Real.log_div (by linarith) (by norm_num)] at hr
  linarith

/- A conservative upper bound for the normalized contribution of N!, where
N=KL, and the exp(N) cost from summing the Taylor terms. -/
private theorem DirectAdmissible_log_dimension_overhead {K L : ℝ} (hK : 100 ≤ K) (hL : 0 < L) (hle : L ≤ K) :
    (2*log (K*L)+2)/K ≤ 0.22 := by
  have hK0 : 0 < K := by linarith
  have hl := Real.log_le_log hL hle
  rw [Real.log_mul hK0.ne' hL.ne']
  apply (div_le_iff₀ hK0).mpr
  linarith [DirectAdmissible_logK_small hK]

/- Establish the strict determinant parameter inequality after normalization.
Here v=log b, H=(n−1)!, B=((R−1)p+(S−1)H)/2, S=2L, R≤K/2+L.
The parameter F is log of the product of j! for j<K. -/
theorem parameter_inequality {p H v K L R F B : ℝ}
    (hp : 3000 ≤ p) (hv : 1 ≤ v) (hL : 17 ≤ L) (hlog : 2*log p+7 ≤ L)
    (hK : 6*L*v ≤ K) (hR : 0<R) (hRK : R ≤ K/2+L)
    (hH : H*log 2 ≤ p*v) (hB : 0<B)
    (hBval : 2*B ≤ R*p + 2*L*H)
    (hfac : K*(K-1)*log K - 2*K*(K-1) ≤ 2*F) :
    K*(7/8*L-1)*log 5 >
      2*log (K*L)+2 + (K-1)*log B - 2/K*F +
      (1/4 - K/(24*R))*L*(R*(6*log 2) + 2*L*(6*v)) := by
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < p := by linarith
  have h6 : 6*L ≤ K := by nlinarith [mul_nonneg hL0.le (by linarith : 0 ≤ v-1)]
  have hK0 : 0 < K := by linarith
  have hRmax : R ≤ 2/3*K := by linarith
  have hcor : 1/4 - K/(24*R) ≤ 3/16 := by
    have hh : 1/16 ≤ K/(24*R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have harg : 0 ≤ L*(R*(6*log 2)+2*L*(6*v)) := by
    have hl := Real.log_two_gt_d9
    positivity
  have hlog2 : log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hsum : R*(6*log 2) + 2*L*(6*v) ≤ 4.8*K := by
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hlog2)]
  have hg : (1/4 - K/(24*R))*L*(R*(6*log 2) + 2*L*(6*v)) ≤ 0.9*K*L := by
    have h := mul_le_mul_of_nonneg_right hcor harg
    have h' := mul_le_mul_of_nonneg_left hsum hL0.le
    nlinarith only [h,h']
  have hH' : H ≤ 1.5*p*v := by
    by_cases hh : 0 ≤ H
    · nlinarith [mul_nonneg hh (sub_nonneg.mpr (le_of_lt (by linarith [Real.log_two_gt_d9] : 2/3<log 2)))]
    · have hpos : 0 ≤ p*v := mul_nonneg hP0.le (by linarith)
      linarith
  have hB' : B ≤ (3/5)*K*p := by
    have he := mul_le_mul_of_nonneg_right hRmax hP0.le
    have hf := mul_le_mul_of_nonneg_left hH' hL0.le
    have hj := mul_le_mul_of_nonneg_right hK hP0.le
    have hkp := mul_pos hK0 hP0
    nlinarith only [he,hf,hj,hBval,hkp]
  have hlogB : log B ≤ log K + log p-0.4 := by
    have hh := Real.log_le_log hB hB'
    rw [Real.log_mul (by positivity) hP0.ne',Real.log_mul (by norm_num) hK0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3/5)]
  have hFI : (K-1)*log K-2*(K-1) ≤ 2/K*F := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hK0).mpr (by linarith only [hfac])
  have hK100 : 100 ≤ K := by linarith
  have hOF := (div_le_iff₀ hK0).mp (DirectAdmissible_log_dimension_overhead hK100 hL0 (by linarith))
  have hcoeff := mul_le_mul_of_nonneg_left hlogB (by linarith : 0 ≤ K-1)
  have hlogp : 0.4 ≤ log p := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : 2≤p)
    linarith [Real.log_two_gt_d9]
  have hcut : (7/8*L-1)*log 5 > 0.9*L+log p+1.82 := by
    have q₁ := mul_le_mul_of_nonneg_left (log_five_bounds.1.le) hL0.le
    nlinarith [log_five_bounds.2]
  have hfinish := mul_lt_mul_of_pos_left hcut hK0
  nlinarith only [hfinish,hOF,hcoeff,hFI,hg,hlogp]

end OeisA113258.Direct
end

section
namespace OeisA113258.Analysis
open Real Finset

/- A single factorial dominates the corresponding term in the exponential series. -/
theorem log_factorial_lower (j : ℕ) (hj : 0 < j) :
    (j:ℝ)*log j-j ≤ log (j.factorial : ℝ) := by
  have hjp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hfp : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (x:=(j:ℝ)) (by positivity) j)
  rw [Real.log_div (by positivity) hfp.ne', Real.log_pow, Real.log_exp] at h
  linarith

/- Uniform factorial lower bound with a common logarithm on each summand. -/
theorem log_factorial_lower_at (j K : ℕ) (hj : 0 < j) (hK : 0 < K) :
    (j:ℝ)*log K-K ≤ log (j.factorial:ℝ) := by
  have hjp : 0 < (j:ℝ) := by exact_mod_cast hj
  have hKp : 0 < (K:ℝ) := by exact_mod_cast hK
  have h := Real.log_le_sub_one_of_pos (show 0 < (K:ℝ)/j by positivity)
  rw [Real.log_div hKp.ne' hjp.ne'] at h
  have hm := mul_le_mul_of_nonneg_right h hjp.le
  simp only [sub_mul, div_mul_cancel₀ _ hjp.ne', one_mul] at hm
  nlinarith [log_factorial_lower j hj]

/- Twice the logarithm of the product of the factorials 0!,..., (K−1)!. -/
theorem log_product_factorials_lower (K : ℕ) (hK : 1 ≤ K) :
    (K:ℝ)*(K-1)*log K-2*(K:ℝ)*(K-1) ≤ 2*log (∏ j ∈ range K, (j.factorial : ℝ)) := by
  cases K with
  | zero => omega
  | succ k =>
    rw [Real.log_prod (fun i _ => (show (i.factorial:ℝ) ≠ 0 by positivity)), Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, Real.log_one, add_zero]
    have ht : 2*(∑ j ∈ range k, ((j:ℝ)+1)) = (k:ℝ)*(k+1) := by
      induction k with
      | zero => simp
      | succ q ih => rw [Finset.sum_range_succ]; push_cast; linarith [ih (by omega)]
    have hs := Finset.sum_le_sum (s:=range k) (fun j _ => log_factorial_lower_at (j+1) (k+1) (by omega) (by omega))
    simp only [Nat.cast_add, Nat.cast_one, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [congrArg (fun x : ℝ => x * log ((k:ℝ)+1)) ht]

end OeisA113258.Analysis
end

section
open Real Finset
namespace OeisA113258.Direct

theorem seventeen_rows {p : ℝ} (hp : 3000 ≤ p) : 17 ≤ (rows p : ℝ) := by
  have h : log ((3:ℝ)^5) ≤ log p := Real.log_le_log (by positivity) (by norm_num; linarith)
  rw [log_pow] at h
  norm_num1 at h
  linarith [(rows_bounds (by linarith : 1≤p)).1, Real.log_three_gt_d9]

theorem row_square {p : ℝ} (hp : 3000 ≤ p) : (rows p : ℝ)^2 ≤ p := by
  have hz : 0 ≤ (rows p : ℝ) := by positivity
  nlinarith [endpoint_small hp]

noncomputable def radiusScale (p H R L : ℕ) : ℝ :=
  ((p:ℝ)*((R:ℝ)-1) + (H:ℝ)*(2*(L:ℝ)-1))/2

/- This is the actual parameter premise of the specialized determinant bound.
The polynomial grid uses R=L+J−1, S=2L, K=2J. -/
theorem parameters_for_sequence (p H b : ℕ) (hp : 3000 ≤ p) (hb : 3 ≤ b)
    (horder : (H:ℝ)*log 2 ≤ p*log b) :
    let L := rows p
    let J := halfColumns L (log b)
    let K := 2*J
    let R := L+J-1
    let B := radiusScale p H R L
    0<J ∧ 0<L ∧ 1<R ∧ 2*L ≤ p ∧ 0<B ∧
    (K:ℝ)*(7/8*(L:ℝ)-1)*log 5 >
      2*log ((K:ℝ)*L)+2+((K:ℝ)-1)*log B -
      2/(K:ℝ)*(∑ j ∈ range K, log (j.factorial:ℝ)) +
      (1/4-(K:ℝ)/(24*R))*L*((R:ℝ)*(6*log 2)+2*L*(6*log b)) := by
  intro L J K R B
  have hp' : (3000:ℝ) ≤ p := by exact_mod_cast hp
  have hv : 1 ≤ log (b:ℝ) := by
    have h := log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hb : (3:ℝ)≤b)
    linarith [Real.log_three_gt_d9]
  have hl : 17 ≤ (L:ℝ) := seventeen_rows hp'
  have hK : 6*(L:ℝ)*log b ≤ K := (columns_bounds L (by linarith : 0≤log b)).1
  have hKcast : (K:ℝ) = 2*(J:ℝ) := by dsimp [K]; push_cast; rfl
  have hLpos : 0<L := by exact_mod_cast (by linarith : (0:ℝ)<L)
  have hJpos : 0<J := by
    by_contra! he
    have he0 : J=0 := by omega
    rw [hKcast,he0] at hK
    norm_num1 at hK
    nlinarith [mul_nonneg (by linarith : 0 ≤ (L:ℝ)) (by linarith : 0 ≤ log b-1)]
  have hRcast : (R:ℝ) = (L:ℝ)+J-1 := by
    dsimp [R]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hRgt : 1 < R := by
    have : 1 < L := by exact_mod_cast (by linarith : (1:ℝ)<L)
    dsimp [R]; omega
  have hRgt' : (1:ℝ)<R := by exact_mod_cast hRgt
  have hs : 2*L ≤ p := by
    have hsq : (L:ℝ)^2 ≤ p := row_square hp'
    exact_mod_cast (by nlinarith [mul_nonneg (by linarith : 0≤(L:ℝ)) (by linarith : 0≤(L:ℝ)-2)] : (2:ℝ)*L≤p)
  have hBpos : 0<B := by
    dsimp only [B,radiusScale]; have hp0 : (0:ℝ)<p := by linarith
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos hp0 (by linarith)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (by norm_num)
  refine ⟨hJpos,hLpos,hRgt,hs,hBpos,?_⟩
  have hf := Analysis.log_product_factorials_lower K (by dsimp [K]; omega)
  rw [Real.log_prod (fun j _ => by exact_mod_cast (Nat.factorial_pos j).ne')] at hf
  apply parameter_inequality (H := (H:ℝ)) hp' hv hl (rows_bounds (by linarith : 1≤(p:ℝ))).1 hK (by linarith) (by linarith) horder hBpos _ hf
  dsimp only [B,radiusScale]
  nlinarith [Nat.cast_nonneg (α:=ℝ) H]

end OeisA113258.Direct
end

section
/- A zero estimate for the product of the additive and multiplicative groups.
Translating the polynomial in its first coordinate preserves every column's
leading coefficient. The leading coefficient matrix is a scaled Vandermonde. -/
open Finset Polynomial Matrix
namespace LaurentTwoLog
variable {F : Type*} [Field F] {L : ℕ}

private theorem ZeroEstimate_coeff_det_columns (A : Matrix (Fin L) (Fin L) F[X])
    (d : Fin L → ℕ) (hn : ∀ i j, A i j ≠ 0)
    (hd : ∀ i j, (A i j).natDegree = d j) :
    A.det.coeff (∑ j, d j) = (Matrix.of fun i j => (A i j).leadingCoeff).det := by
  classical
  rw [Matrix.det_apply, finsetSum_coeff, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro g _
  rw [coeff_smul]
  congr 1
  have h : (∏ j, A (g j) j).natDegree = ∑ j, d j := by
    rw [natDegree_prod]
    · simp only [hd]
    · exact fun j _ => hn _ _
  rw [← h, ← leadingCoeff, leadingCoeff_prod]
  rfl

private theorem ZeroEstimate_degree_det_columns (A : Matrix (Fin L) (Fin L) F[X])
    (d : Fin L → ℕ) (hd : ∀ i j, (A i j).natDegree ≤ d j) :
    A.det.natDegree ≤ ∑ j, d j := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro g _
  exact (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans
    (Finset.sum_le_sum fun j _ => hd _ j))

/- A polynomial of partial degrees at most d and less than L cannot vanish
on every sum of two sets of points in Ga × Gm when the first set has L
distinct multiplicative coordinates and the second has more than Ld
distinct additive coordinates. -/
theorem additive_multiplicative_zero_estimate {ι : Type*} [Fintype ι]
    (d : ℕ) (x y : Fin L → F) (t u : ι → F)
    (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (ht : Function.Injective t) (hu : ∀ j, u j ≠ 0)
    (hcard : L*d < Fintype.card ι)
    (p : Fin L → F[X]) (hdeg : ∀ j, (p j).natDegree ≤ d)
    (hvan : ∀ i k, ∑ j, (p j).eval (t k+x i) * (y i*u k)^j.val = 0) :
    ∀ j, p j = 0 := by
  classical
  by_contra! hn
  obtain ⟨z,hz⟩ := hn
  let q (j : Fin L) : F[X] := if p j = 0 then 1 else p j
  have hq (j) : q j ≠ 0 := by simp [q]; split <;> simp_all
  have hqd (j) : (q j).natDegree ≤ d := by
    by_cases h : p j = 0 <;> simp [q,h,hdeg]
  let A : Matrix (Fin L) (Fin L) F[X] := Matrix.of fun i j =>
    C (y i ^ j.val) * taylor (x i) (q j)
  have ha (i j) : A i j ≠ 0 := by
    change C _ * _ ≠ 0
    simp [hy0,hq]
  have hdegA (i j) : (A i j).natDegree = (q j).natDegree := by
    change (C _ * _).natDegree = _
    rw [natDegree_C_mul (pow_ne_zero _ (hy0 i))]
    exact natDegree_taylor _ _
  have hnz : A.det ≠ 0 := by
    intro he
    have hc := ZeroEstimate_coeff_det_columns A (fun j => (q j).natDegree) ha hdegA
    rw [he] at hc
    have hmat : (Matrix.of fun i j => (A i j).leadingCoeff) =
        Matrix.of (fun i j => (q j).leadingCoeff * Matrix.vandermonde y i j) := by
      ext i j
      simp [A, leadingCoeff_mul, mul_comm, Matrix.vandermonde_apply]
    rw [hmat, Matrix.det_mul_row (fun j => (q j).leadingCoeff) (Matrix.vandermonde y)] at hc
    have hprod : (∏ j, (q j).leadingCoeff) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => leadingCoeff_ne_zero.mpr (hq j))
    exact (mul_ne_zero hprod (Matrix.det_vandermonde_ne_zero_iff.mpr hy)) (by simpa using hc.symm)
  apply hnz
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero A.det ht
  · intro k
    change (evalRingHom (t k)) A.det = 0
    rw [RingHom.map_det]
    by_contra h
    let w (j : Fin L) := if p j = 0 then (0 : F) else (u k)^j.val
    have hw : (A.map (evalRingHom (t k))).mulVec w = 0 := by
      funext i
      change ∑ j : Fin L, (evalRingHom (t k)) (A i j) * w j = (0 : F)
      rw [← hvan i k]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p j = 0
      · simp [A,w,q,hj]
      · simp [A,w,q,hj,taylor_eval,mul_pow,mul_comm,mul_left_comm,mul_assoc]
    have zero := congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hw) z
    simp [w,hz,hu] at zero
  · refine lt_of_le_of_lt ((ZeroEstimate_degree_det_columns A _ (fun i j => (hdegA i j).le)).trans ?_) hcard
    calc
      ∑ j, (q j).natDegree ≤ ∑ _j : Fin L, d := Finset.sum_le_sum fun j _ => hqd j
      _ = L*d := by simp

end LaurentTwoLog
end

section
open Finset Polynomial Matrix
namespace LaurentTwoLog

/- Express the Newton binomial basis over the rationals. -/
private noncomputable def BinomialRank_newtonCombination {K : ℕ} (c : Fin K → ℚ) : ℚ[X] :=
  ∑ j, C (c j / (j.val.factorial : ℚ)) * descPochhammer ℚ j.val

private theorem BinomialRank_newton_degree {K : ℕ} (c : Fin K → ℚ) :
    (BinomialRank_newtonCombination c).natDegree ≤ K-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((descPochhammer_natDegree ℚ j.val).le.trans (by omega))

private theorem BinomialRank_newton_eval {K : ℕ} (c : Fin K → ℚ) (n : ℕ) :
    (BinomialRank_newtonCombination c).eval (n : ℚ) = ∑ j, c j * (n.choose j.val : ℚ) := by
  simp only [BinomialRank_newtonCombination, eval_finsetSum, eval_mul, eval_C, Nat.cast_choose_eq_descPochhammer_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/- At 0,1,... the matrix of binomial coefficients is triangular with diagonal one. -/
private theorem BinomialRank_newton_injective {K : ℕ} (c : Fin K → ℚ) (h : BinomialRank_newtonCombination c = 0) :
    ∀ j, c j = 0 := by
  suffices hs : ∀ n, ∀ hn : n < K, c ⟨n,hn⟩ = 0 from fun j => hs j.val j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let z : Fin K := ⟨n,hn⟩
    have he := BinomialRank_newton_eval c n
    rw [h,eval_zero] at he
    have hs : (∑ j : Fin K, c j * (n.choose j.val : ℚ)) =
        c z * (n.choose z.val : ℚ) := by
      apply Finset.sum_eq_single z
      · intro j _ hne
        have hne' : j.val ≠ n := fun hj => hne (Fin.ext hj)
        rcases lt_or_gt_of_ne hne' with hj|hj
        · simp [ih j.val hj j.isLt]
        · simp [Nat.choose_eq_zero_of_lt hj]
      · simp
    rw [hs] at he
    simpa [z] using he.symm

/- Coefficient-vector form of the LMN rank estimate. The selected grids may
have arbitrary shapes. The first has distinct powers, the second distinct
linear arguments. Over their sum the binomial interpolation rows are independent. -/
theorem binomial_grid_coefficients {ι : Type*} [Fintype ι] {L K : ℕ}
    (x : Fin L → ℕ) (y : Fin L → ℚ) (t : ι → ℕ) (u : ι → ℚ)
    (hy : Function.Injective y) (hy0 : ∀ i, y i ≠ 0)
    (ht : Function.Injective t) (hu : ∀ j, u j ≠ 0)
    (hcard : L*(K-1) < Fintype.card ι) (c : Fin L → Fin K → ℚ)
    (h : ∀ i k, ∑ l, ∑ j, c l j * ((t k + x i).choose j.val : ℚ) *
                            (y i * u k)^l.val = 0) : ∀ l j, c l j = 0 := by
  have ht' : Function.Injective (fun k => (t k : ℚ)) :=
    ((Nat.cast_injective (R := ℚ)).comp ht)
  have hp := additive_multiplicative_zero_estimate (K-1) (fun i => (x i : ℚ)) y
    (fun k => (t k : ℚ)) u hy hy0 ht' hu hcard (fun l => BinomialRank_newtonCombination (c l))
    (fun l => BinomialRank_newton_degree _) (by
      intro i k
      simpa only [← Nat.cast_add, BinomialRank_newton_eval, Finset.sum_mul] using h i k)
  exact fun l => BinomialRank_newton_injective _ (hp l)

end LaurentTwoLog
end

section
open Matrix Set Submodule Module
namespace LaurentTwoLog

/- A full-row-rank matrix contains a nonsingular square minor using every row. -/
theorem select_nonsingular_minor {F m n : Type*} [Field F] [Fintype m] [DecidableEq m]
    [Fintype n] (A : Matrix m n F) (h : LinearIndependent F A.row) :
    ∃ g : m → n, Function.Injective g ∧ (A.submatrix id g).det ≠ 0 := by
  classical
  have hd : finrank F (span F (range A.col)) = Fintype.card m :=
    (rank_eq_finrank_span_cols A).symm.trans h.rank_matrix
  obtain ⟨f,hf,_,hli⟩ := exists_fun_fin_finrank_span_eq F (range A.col)
  let e := (Fintype.equivFin m).trans (finCongr hd.symm)
  choose i hi using hf
  let g (j : m) := i (e j)
  have hcol : (A.submatrix id g).col = f ∘ e := by
    funext j
    exact hi (e j)
  have hi' : LinearIndependent F (A.submatrix id g).col := by
    rw [hcol]
    exact hli.comp _ e.injective
  refine ⟨g,?_,?_⟩
  · intro j k eq
    apply hi'.injective
    funext a
    change A a (g j) = A a (g k)
    rw [eq]
  · have hu := Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hi')
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

end LaurentTwoLog
end

section
/-
# Lowest possible degree in Laurent's interpolation determinant

Formalizes the identical-row cancellation in the proof of Lemma 4 (M. Laurent,
Acta Arithmetica 133 (2008), pp. 332–333). The row function is arbitrary,
so the result applies to each row-scaled monomial in the Taylor expansion.
-/

namespace LaurentTwoLog

/- A set of (v) distinct nonnegative degrees has total at least `v.choose 2`. -/
theorem choose_card_le_sum (s : Finset ℕ) : s.card.choose 2 ≤ ∑ i ∈ s, i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (ha a h).false
    have hc : s.card ≤ a := by
      simpa using Finset.card_le_card (show s ⊆ Finset.range a from
        fun i hi => Finset.mem_range.mpr (ha i hi))
    rw [Finset.card_insert_of_notMem hn, Finset.sum_insert hn, Nat.choose_succ_succ,
      Nat.choose_one_right]
    simp only [show Nat.succ 1 = 2 from rfl]
    omega

/- If the scaled interpolation coefficient is nonzero, within each group of
rows with the same exponent label the Taylor degrees must be distinct. -/
theorem taylor_degree_of_det_ne_zero
    {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] (label : ι → κ) (degree : ι → ℕ)
    (scale : ι → R) (row : κ → ℕ → ι → R)
    (hd : (Matrix.of (fun i j => scale i * row (label i) (degree i) j)).det ≠ 0) :
    (∑ k, ((Finset.univ.filter (fun i => label i = k)).card.choose 2)) ≤ ∑ i, degree i := by
  classical
  let M : Matrix ι ι R := Matrix.of fun i j => row (label i) (degree i) j
  have hM : M.det ≠ 0 := by
    intro h
    exact hd (by rw [show (Matrix.of (fun i j => scale i * row (label i) (degree i) j)).det =
       (∏ i, scale i) * M.det from Matrix.det_mul_column scale M, h, mul_zero])
  rw [← Finset.sum_fiberwise Finset.univ label degree]
  apply Finset.sum_le_sum
  intro k _
  let S := Finset.univ.filter fun i => label i = k
  change S.card.choose 2 ≤ ∑ i ∈ S, degree i
  have hinj : Set.InjOn degree (S : Set ι) := by
    intro i hi j hj he
    by_contra hne
    have hlabel : label i = label j :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
    exact hM (Matrix.det_zero_of_row_eq hne (by
      funext u
      change row (label i) (degree i) u = row (label j) (degree j) u
      rw [hlabel,he]))
  have h := choose_card_le_sum (S.image degree)
  rwa [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at h

end LaurentTwoLog
end

section
/-
# The integer arithmetic in Laurent's interpolation minor

Common powers of the two integer bases divide each signed permutation term of
the minor. This includes the actual matrix in Laurent's 2008 proof by taking
the scalar coefficient to be the integral binomial factor.
-/

namespace LaurentTwoLog

/- The lower exponent bounds may be proved separately, without any
coprimality assumption on the two bases. -/
theorem pow_mul_pow_dvd_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℤ) (e f : ℕ) (u v : ι → ι → ℕ) (c : ι → ι → ℤ)
    (he : ∀ π : Equiv.Perm ι, e ≤ ∑ i, u (π i) i)
    (hf : ∀ π : Equiv.Perm ι, f ≤ ∑ i, v (π i) i) :
    a ^ e * b ^ f ∣ (Matrix.of fun i j => c i j * (a ^ u i j * b ^ v i j)).det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro π _
  apply dvd_mul_of_dvd_right
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow a (he π)) (pow_dvd_pow b (hf π))) _

/- Absolute arithmetic lower bound for an actual nonzero binomial interpolation
minor of positive natural integer bases (including `2` and an odd integer). -/
theorem integer_minor_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ e f : ℕ) (l k r s : ι → ℕ)
    (he : ∀ π : Equiv.Perm ι, e ≤ ∑ i, l (π i) * r i)
    (hf : ∀ π : Equiv.Perm ι, f ≤ ∑ i, l (π i) * s i)
    (h : (Matrix.of fun i j =>
         (((r j*b₂+s j*b₁).choose (k i) : ℕ) : ℤ) *
         ((a : ℤ) ^ (l i*r j) * (b : ℤ) ^ (l i*s j))).det ≠ 0) :
    (a : ℤ)^e * (b : ℤ)^f ≤ |(Matrix.of fun i j =>
         (((r j*b₂+s j*b₁).choose (k i) : ℕ) : ℤ) *
         ((a : ℤ) ^ (l i*r j) * (b : ℤ) ^ (l i*s j))).det| :=
  Int.le_abs_of_dvd h (pow_mul_pow_dvd_det _ _ _ _ _ _ _ he hf)

end LaurentTwoLog
end

section
/- # The centered exponent bound for Laurent's integer minor -/
open Finset
namespace LaurentTwoLog

/- Distinct labels with at most `K` occurrences per value have a lower bound
on their first LaurentExponent_moment, allowing partial occupation at the last value. -/
private theorem LaurentExponent_moment_aux (K : ℝ) (c : ℕ → ℝ) (hn : ∀ j, 0 ≤ c j)
    (hc : ∀ j, c j ≤ K) (L : ℕ) :
    (∑ j ∈ range L, c j)^2 ≤ K * (∑ j ∈ range L, c j) +
      2*K*(∑ j ∈ range L, (j:ℝ)*c j) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hb : (∑ j ∈ range L, c j) ≤ (L:ℝ)*K := by
      calc
        _ ≤ ∑ _j ∈ range L, K := sum_le_sum (fun j _ => hc j)
        _ = _ := by simp
    simp only [sum_range_succ] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (hn L),
      mul_nonneg (sub_nonneg.mpr (hc L)) (hn L)]

private theorem LaurentExponent_moment {ι : Type*} [DecidableEq ι] (U : Finset ι)
    (l : ι → ℕ) (K L : ℕ) (hl : ∀ i ∈ U, l i < L)
    (hK : ∀ j, (U.filter fun i => l i = j).card ≤ K) :
    (U.card:ℝ)^2 ≤ (K:ℝ)*U.card+2*K*(∑ i ∈ U, (l i:ℝ)) := by
  classical
  let c (j : ℕ) : ℝ := (U.filter fun i => l i = j).card
  have htotal : ∑ j ∈ range L, c j = (U.card:ℝ) := by
    dsimp [c]
    exact_mod_cast card_eq_sum_card_fiberwise (s := U) (t := range L) (f := l)
      (fun i hi => mem_range.mpr (hl i hi)) |>.symm
  have hfirst : ∑ j ∈ range L, (j:ℝ)*c j = ∑ i ∈ U, (l i:ℝ) := by
    rw [← sum_fiberwise_of_maps_to (s := U) (t := range L) (g := l)
      (fun i hi => mem_range.mpr (hl i hi)) (fun i => (l i : ℝ))]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _i ∈ U.filter (fun i => l i = j), (j:ℝ) := by simp [c,mul_comm]
      _ = _ := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  have hh := LaurentExponent_moment_aux (K:ℝ) c (fun _ => Nat.cast_nonneg _) (fun j => by dsimp [c]; exact_mod_cast hK j) L
  rwa [htotal,hfirst] at hh

private theorem LaurentExponent_cubic_step (u v N S : ℝ) (hlo : 0 ≤ u-v) (hhi : u-v ≤ S) :
    2*((u-N/2)^3-(v-N/2)^3) ≤ 3*S*((u-N/2)^2+(v-N/2)^2) := by
  calc
    _ ≤ 3*(u-v)*((u-N/2)^2+(v-N/2)^2) := by
      nlinarith [mul_nonneg hlo (sq_nonneg (u-v))]
    _ ≤ _ := by gcongr

private theorem LaurentExponent_sum_step (f : ℕ → ℝ) (R : ℕ) :
    (∑ t ∈ range R, (f t-f (t+1))) = f 0-f R := by
  induction R with
  | zero => simp
  | succ R ih => rw [sum_range_succ, ih]; ring

/- The correction N³/(12S) follows by telescoping a cubic along the counts of
columns above successive levels, whose downward jumps are at most S. -/
private theorem LaurentExponent_tail_variance (u : ℕ → ℝ) (N S : ℝ) (R : ℕ)
    (hs : 0 < S) (h0 : u 0 = N) (hR : u R = 0)
    (hlo : ∀ t < R, 0 ≤ u t-u (t+1)) (hhi : ∀ t < R, u t-u (t+1) ≤ S) :
    (∑ t ∈ range R, (N*u (t+1)-(u (t+1))^2)) ≤
      (R:ℝ)*N^2/4 - N^3/(12*S) := by
  let P (t : ℕ) := N*u t - (u t)^2
  let F (t : ℕ) := (u t-N/2)^3
  have hsum := sum_le_sum (s := range R) (fun t ht => LaurentExponent_cubic_step (u t) (u (t+1)) N S
    (hlo t (mem_range.mp ht)) (hhi t (mem_range.mp ht)))
  have he : ∀ t, (u t-N/2)^2+(u (t+1)-N/2)^2 = N^2/2-(P t+P (t+1)) := by
    intro t; dsimp [P]; ring
  change ∑ t ∈ range R, 2*(F t-F (t+1)) ≤ _ at hsum
  simp_rw [he] at hsum
  rw [← mul_sum, LaurentExponent_sum_step, ← mul_sum, sum_sub_distrib, sum_add_distrib] at hsum
  have hbal := LaurentExponent_sum_step P R
  rw [sum_sub_distrib] at hbal
  have hP₀ : P 0 = 0 := by dsimp [P]; rw [h0]; ring
  have hPR : P R = 0 := by dsimp [P]; rw [hR]; ring
  rw [hP₀,hPR,sub_self,sub_eq_zero] at hbal
  rw [hbal] at hsum
  simp only [sum_const, card_range, nsmul_eq_mul, F, h0, hR] at hsum
  change (∑ t ∈ range R, P (t+1)) ≤ _
  field_simp [ne_of_gt hs] at *
  nlinarith

private theorem LaurentExponent_layer_sum {ι : Type*} [Fintype ι] (r : ι → ℕ)
    (R : ℕ) (hr : ∀ i, r i ≤ R) (w : ι → ℝ) :
    (∑ t ∈ range R, ∑ i ∈ univ.filter (fun i => t < r i), w i) =
        ∑ i, (r i:ℝ)*w i := by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter]
  have hset : (range R).filter (fun t => t < r i) = range (r i) := by
    ext t
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le (hr i)
  simp [hset]

/- The sharp one-coordinate exponent estimate in Laurent's arithmetic bound.
The labels represent the (L) row levels, each appearing at most (K) times.
The column coordinates repeat at most (S) times in an (R)-wide grid. -/
theorem centered_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℕ) (K L R S : ℕ) (hcard : Fintype.card ι = K*L)
    (hK : 0 < K) (hS : 0 < S) (hl : ∀ i, l i < L) (hr : ∀ i, r i < R)
    (hrow : ∀ j, (univ.filter fun i => l i = j).card ≤ K)
    (hcol : ∀ j, (univ.filter fun i => r i = j).card ≤ S) :
    ((L:ℝ)-1)/2 * (∑ i, (r i:ℝ)) -
      ((L:ℝ)*R*(Fintype.card ι)/8 - (L:ℝ)*(Fintype.card ι)^2/(24*S)) ≤
      ∑ i, (l i:ℝ)*(r i:ℝ) := by
  classical
  let N : ℝ := Fintype.card ι
  let U (t : ℕ) := univ.filter fun i => t ≤ r i
  let u (t : ℕ) : ℝ := (U t).card
  let W (t : ℕ) : ℝ := ∑ i ∈ U t, (l i:ℝ)
  have hKL : N = (K:ℝ)*L := by dsimp [N]; exact_mod_cast hcard
  have h0 : u 0 = N := by simp [u,U,N]
  have hR : u R = 0 := by
    have he : U R = ∅ := filter_eq_empty_iff.mpr (fun i _ => (hr i).not_ge)
    simp [u,he]
  have hlo (t : ℕ) : 0 ≤ u t-u (t+1) := by
    apply sub_nonneg.mpr
    change ((U (t+1)).card:ℝ) ≤ (U t).card
    exact_mod_cast card_le_card (show U (t+1) ⊆ U t from fun i hi =>
      mem_filter.mpr ⟨mem_univ i, Nat.le_trans (Nat.le_succ _) (mem_filter.mp hi).2⟩)
  have hhi (t : ℕ) : u t-u (t+1) ≤ S := by
    have hh : U t ⊆ U (t+1) ∪ (univ.filter fun i => r i = t) := by
      intro i hi
      have h := (mem_filter.mp hi).2
      rcases eq_or_lt_of_le h with h|h
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ i,h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ i,h⟩)
    have hc := (card_le_card hh).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (hcol t) _))
    apply sub_le_iff_le_add.mpr
    change ((U t).card:ℝ) ≤ (S:ℝ)+(U (t+1)).card
    exact_mod_cast hc.trans_eq (Nat.add_comm _ _)
  have hbound (t : ℕ) :
         (K:ℝ)*((L:ℝ)-1)*u (t+1) - (2*K)*W (t+1) ≤ N*u (t+1)-(u (t+1))^2 := by
    have h := LaurentExponent_moment (U (t+1)) l K L (fun i _ => hl i)
      (fun j => (card_le_card (show (U (t+1)).filter (fun i => l i = j) ⊆
             univ.filter (fun i => l i = j) from
        fun i hi => mem_filter.mpr ⟨mem_univ i, (mem_filter.mp hi).2⟩)).trans (hrow j))
    change (u (t+1))^2 ≤ _ + _ * W (t+1) at h
    rw [hKL]
    change (u (t+1))^2 ≤ (K:ℝ)*u (t+1)+2*K*W (t+1) at h
    linarith only [h]
  have hm := sum_le_sum (s := range R) (fun t _ => hbound t)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum] at hm
  have hv := LaurentExponent_tail_variance u N S R (by exact_mod_cast hS) h0 hR
    (fun t _ => hlo t) (fun t _ => hhi t)
  have hall := hm.trans hv
  have hi : (∑ t ∈ range R, u (t+1)) = ∑ i, (r i:ℝ) := by
    simpa [u,U] using LaurentExponent_layer_sum r R (fun i => (hr i).le) (fun _ => (1:ℝ))
  have hw : (∑ t ∈ range R, W (t+1)) = ∑ i, (l i:ℝ)*(r i:ℝ) := by
    simpa [W,U,mul_comm] using LaurentExponent_layer_sum r R (fun i => (hr i).le) (fun i => (l i:ℝ))
  rw [hi,hw] at hall
  change ((L:ℝ)-1)/2 * _ - ((L:ℝ)*R*N/8-(L:ℝ)*N^2/(24*S)) ≤ _
  have hid : 2*(K:ℝ)*((L:ℝ)*R*N/8-(L:ℝ)*N^2/(24*S)) =
      (R:ℝ)*N^2/4-N^3/(12*S) := by
    rw [hKL]
    ring
  rw [← hid] at hall
  apply le_of_mul_le_mul_left (a := 2*(K:ℝ)) _ (by positivity)
  linarith only [hall]

end LaurentTwoLog
end

section
/- # The arithmetic lower bound in Laurent 2008, Lemma 1, for integer bases -/

open Finset
namespace LaurentTwoLog

/- Laurent's unnormalized binomial interpolation minor. -/
def integerMinor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ : ℕ) (l k r s : ι → ℕ) : ℤ :=
  (Matrix.of fun i j => (((r j*b₂+s j*b₁).choose (k i) : ℕ) : ℤ) *
         ((a:ℤ)^(l i*r j)*(b:ℤ)^(l i*s j))).det

/- `M-G` for one coordinate, equal to the central exponent minus Laurent's
grid correction `(1/4 - N/(12*R*S))*L*R*N/2`. -/
noncomputable def lowerExponent {ι : Type*} [Fintype ι] (L R S : ℕ) (r : ι → ℕ) : ℝ :=
  ((L:ℝ)-1)/2*(∑ i, (r i:ℝ)) -
    ((L:ℝ)*R*(Fintype.card ι)/8-(L:ℝ)*(Fintype.card ι)^2/(24*S))

private theorem LaurentIntegerLower_exponent_for_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l r : ι → ℕ) (K L R S : ℕ) (hcard : Fintype.card ι = K*L)
    (hK : 0 < K) (hS : 0 < S) (hl : ∀ i, l i < L) (hr : ∀ i, r i < R)
    (hrow : ∀ j, (univ.filter fun i => l i = j).card ≤ K)
    (hcol : ∀ j, (univ.filter fun i => r i = j).card ≤ S)
    (π : Equiv.Perm ι) :
    ⌈lowerExponent L R S r⌉₊ ≤ ∑ i, l (π i)*r i := by
  classical
  have hp (j : ℕ) : (univ.filter fun i => l (π i)=j).card ≤ K := by
    have hh : (univ.filter (fun i => l (π i)=j)).image π = univ.filter (fun i => l i=j) := by
      ext x
      constructor
      · intro hx
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩
      · intro hx
        apply mem_image.mpr
        refine ⟨π.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, π.apply_symm_apply x⟩
        simpa using (mem_filter.mp hx).2
    have eq := congrArg Finset.card hh
    rw [card_image_of_injective _ π.injective] at eq
    exact eq.trans_le (hrow j)
  have h := centered_exponent (fun i => l (π i)) r K L R S hcard hK hS
      (fun i => hl (π i)) hr hp hcol
  apply Nat.ceil_le.mpr
  push_cast
  exact h

/- The full centered arithmetic lower bound for a nonzero binomial
interpolation minor with positive integer bases. Row multiplicities and the
two column-coordinate multiplicities are the ones supplied by Laurent's grid. -/
theorem integer_log_minor_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ K L R S : ℕ) (l k r s : ι → ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcard : Fintype.card ι = K*L)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (hl : ∀ i, l i < L) (hr : ∀ i, r i < R) (hs : ∀ i, s i < S)
    (hrow : ∀ j, (univ.filter fun i => l i = j).card ≤ K)
    (hrcol : ∀ j, (univ.filter fun i => r i = j).card ≤ S)
    (hscol : ∀ j, (univ.filter fun i => s i = j).card ≤ R)
    (hdet : integerMinor a b b₁ b₂ l k r s ≠ 0) :
    lowerExponent L R S r * Real.log a + lowerExponent L S R s * Real.log b ≤
      Real.log |(integerMinor a b b₁ b₂ l k r s : ℝ)| := by
  let E := lowerExponent L R S r
  let F := lowerExponent L S R s
  have hd := integer_minor_lower a b b₁ b₂ ⌈E⌉₊ ⌈F⌉₊ l k r s
    (LaurentIntegerLower_exponent_for_perm l r K L R S hcard hK hS hl hr hrow hrcol)
    (LaurentIntegerLower_exponent_for_perm l s K L S R hcard hK hR hl hs hrow hscol) hdet
  change (a:ℤ)^⌈E⌉₊*(b:ℤ)^⌈F⌉₊ ≤ |integerMinor a b b₁ b₂ l k r s| at hd
  have hd' : (a:ℝ)^⌈E⌉₊*(b:ℝ)^⌈F⌉₊ ≤ |(integerMinor a b b₁ b₂ l k r s : ℝ)| := by
    exact_mod_cast hd
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have ha₀ : (0:ℝ) < a := by linarith
  have hb₀ : (0:ℝ) < b := by linarith
  have hlog := Real.log_le_log (by positivity) hd'
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  exact (add_le_add
    (mul_le_mul_of_nonneg_right (Nat.le_ceil E) (Real.log_nonneg ha'))
    (mul_le_mul_of_nonneg_right (Nat.le_ceil F) (Real.log_nonneg hb'))).trans hlog

theorem grid_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : ℕ} (P : ι → Fin R × Fin S) (hP : Function.Injective P) (j : ℕ) :
    (univ.filter fun i => (P i).1.val = j).card ≤ S := by
  classical
  let U := univ.filter fun i => (P i).1.val = j
  have hinj : Set.InjOn (fun i => (P i).2) (U : Set ι) := by
    intro x hx y hy e
    apply hP
    apply Prod.ext _ e
    exact Fin.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  change U.card ≤ S
  rw [← card_image_of_injOn hinj]
  simpa using (card_le_card (subset_univ (U.image fun i => (P i).2)))

/- Laurent's exact integer-base arithmetic lemma for a square minor cut from
the rectangular interpolation matrix. Distinct selected column pairs give
both coordinate caps. A bijection numbers all rows of the `L × K` grid. -/
theorem integer_grid_log_minor_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b b₁ b₂ K L R S : ℕ) (row : ι ≃ Fin L × Fin K) (col : ι ↪ Fin R × Fin S)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (hdet : integerMinor a b b₁ b₂ (fun i => (row i).1) (fun i => (row i).2)
      (fun i => (col i).1) (fun i => (col i).2) ≠ 0) :
    lowerExponent L R S (fun i => (col i).1) * Real.log a +
      lowerExponent L S R (fun i => (col i).2) * Real.log b ≤
        Real.log |(integerMinor a b b₁ b₂ (fun i => (row i).1) (fun i => (row i).2)
          (fun i => (col i).1) (fun i => (col i).2) : ℝ)| := by
  have hcard : Fintype.card ι = K*L := by
    simpa [Nat.mul_comm] using Fintype.card_congr row
  exact integer_log_minor_lower a b b₁ b₂ K L R S _ _ _ _ ha hb hcard hK hR hS
    (fun i => (row i).1.isLt) (fun i => (col i).1.isLt) (fun i => (col i).2.isLt)
    (grid_fiber row row.injective) (grid_fiber col col.injective)
    (grid_fiber (fun i => (col i).swap) (Prod.swap_injective.comp col.injective)) hdet

end LaurentTwoLog
end

section
/- # Existence of Laurent's integer interpolation minor
The two image-cardinality conditions are precisely those in Theorem 1.
All grid columns occur in the original rectangle, and every row occurs exactly once. -/
open Finset Matrix
namespace LaurentTwoLog
private abbrev InterpolationRank_Rect (r s : ℕ) := Fin r × Fin s

private theorem InterpolationRank_representatives {I A : Type*} [Fintype I] [DecidableEq A] (f : I → A)
    (v : (Finset.univ.image f : Finset A)) : ∃ i, f i = v.val := by
  simpa using (Finset.mem_image.mp v.property)

theorem integer_interpolation_minor (a b b₁ b₂ K L R₁ R₂ S₁ S₂ : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h₁ : L ≤ (univ.image (fun z : InterpolationRank_Rect R₁ S₁ => a^z.1.val*b^z.2.val)).card)
    (h₂ : L*(K-1) < (univ.image (fun z : InterpolationRank_Rect R₂ S₂ => z.1.val*b₂+z.2.val*b₁)).card) :
    ∃ col : InterpolationRank_Rect L K ↪ InterpolationRank_Rect (R₁+R₂-1) (S₁+S₂-1),
      integerMinor a b b₁ b₂ (fun i : InterpolationRank_Rect L K => i.1.val) (fun i => i.2.val)
        (fun i => (col i).1.val) (fun i => (col i).2.val) ≠ 0 := by
  classical
  let powerCoord (r s : ℕ) := a^r*b^s
  let addCoord (r s : ℕ) := r*b₂+s*b₁
  let y₁ (z : InterpolationRank_Rect R₁ S₁) := powerCoord z.1.val z.2.val
  let x₂ (z : InterpolationRank_Rect R₂ S₂) := addCoord z.1.val z.2.val
  let Y := univ.image y₁
  let T := univ.image x₂
  obtain ⟨e⟩ : Nonempty (Fin L ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Y,y₁,powerCoord] using h₁)
  choose first hfirst using InterpolationRank_representatives y₁
  choose second hsecond using InterpolationRank_representatives x₂
  let f (i : Fin L) : InterpolationRank_Rect R₁ S₁ := first (e i)
  let g (k : T) : InterpolationRank_Rect R₂ S₂ := second k
  let x (i : Fin L) := addCoord (f i).1.val (f i).2.val
  let y (i : Fin L) : ℚ := powerCoord (f i).1.val (f i).2.val
  let t (k : T) := addCoord (g k).1.val (g k).2.val
  let u (k : T) : ℚ := powerCoord (g k).1.val (g k).2.val
  let A : Matrix (InterpolationRank_Rect L K) (InterpolationRank_Rect (R₁+R₂-1) (S₁+S₂-1)) ℚ := Matrix.of fun i z =>
    ((addCoord z.1.val z.2.val).choose i.2.val : ℚ) *
      (powerCoord z.1.val z.2.val : ℚ)^i.1.val
  have hy (i : Fin L) : y i = ((e i).val : ℚ) := congrArg Nat.cast (hfirst (e i))
  have ht (k : T) : t k = k.val := hsecond k
  have hA : LinearIndependent ℚ A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have hz := binomial_grid_coefficients x y t u
      (fun i j h => e.injective (Subtype.ext (Nat.cast_injective (R := ℚ) (by simpa only [hy] using h))))
      (fun i => by simp [y,powerCoord,ha,hb]) (fun i j h => Subtype.ext (by simpa [ht] using h))
      (fun k => by simp [u,powerCoord,ha,hb]) (by simpa [T,x₂,addCoord] using h₂)
      (fun l j => c (l,j)) (by
        intro i k
        let z : InterpolationRank_Rect (R₁+R₂-1) (S₁+S₂-1) :=
          (⟨(f i).1.val + (g k).1.val, by have := (f i).1.isLt; have := (g k).1.isLt; omega⟩,
           ⟨(f i).2.val + (g k).2.val, by have := (f i).2.isLt; have := (g k).2.isLt; omega⟩)
        have hsum := congrFun h z
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.row_apply, A, Matrix.of_apply, Fintype.sum_prod_type] at hsum
        have hx : addCoord z.1.val z.2.val = t k + x i := by dsimp [z,t,x,addCoord]; ring
        have hv : (powerCoord z.1.val z.2.val : ℚ) = y i * u k := by
          dsimp [z,y,u,powerCoord]; push_cast; simp only [pow_add]; ring
        simpa only [hx,hv,mul_assoc] using hsum)
    exact hz i.1 i.2
  obtain ⟨col,hinj,hnz⟩ := select_nonsingular_minor A hA
  refine ⟨⟨col,hinj⟩,?_⟩
  intro he
  apply hnz
  have he' := congrArg (Int.castRingHom ℚ) he
  simp only [integerMinor, RingHom.map_det, map_zero] at he'
  convert he' using 1
  congr 1
  ext i j
  simp [A,addCoord,powerCoord,mul_pow,← pow_mul,submatrix_apply, mul_comm]

end LaurentTwoLog
end

section
open Finset Matrix
namespace OeisA113258.Direct
open LaurentTwoLog
/- The small rectangle uses only powers of two. The large rectangle has
distinct linear arguments because its second side is at most p. -/
private theorem DirectRank_distinct_arguments {J S p H : ℕ} (hp : 0<p) (hcop : p.Coprime H)
    (hs : S ≤ p) : Function.Injective (fun z : Fin J × Fin S =>
        z.1.val*p+z.2.val*H) := by
  intro z w hw
  have hh : z.2.val*H ≡ w.2.val*H [MOD p] := by
    have he := congrArg (· % p) hw
    simpa [Nat.add_mod, Nat.ModEq] using he
  have hy := (Nat.ModEq.cancel_right_of_coprime hcop hh).eq_of_lt_of_lt
    (z.2.isLt.trans_le hs) (w.2.isLt.trans_le hs)
  have hx : z.1.val = w.1.val := by
    have he : z.1.val*p = w.1.val*p := Nat.add_right_cancel (m := w.2.val*H) (by simpa only [hy] using hw)
    exact Nat.eq_of_mul_eq_mul_right hp he
  exact Prod.ext (Fin.ext hx) (Fin.ext hy)

theorem direct_minor {J L H p b : ℕ} (hJ : 0<J) (hL : 0<L) (hp : 0<p)
    (hb : b ≠ 0) (hcop : p.Coprime H) (hs : 2*L ≤ p) :
    ∃ col : (Fin (2*J) × Fin L) ↪ (Fin (L+J-1) × Fin (2*L)),
      integerMinor 2 b H p
        (fun i : Fin (2*J) × Fin L => i.2.val) (fun i => i.1.val)
        (fun i => (col i).1.val) (fun i => (col i).2.val) ≠ 0 := by
  classical
  have hfir : Function.Injective (fun z : Fin L × Fin 1 =>
      2^z.1.val*b^z.2.val) := by
    intro z w he
    have hz := z.2.isLt
    have hw := w.2.isLt
    have he' : (2:ℕ)^z.1.val = 2^w.1.val := by
      simpa [show z.2.val=0 by omega, show w.2.val=0 by omega] using he
    exact Prod.ext (Fin.ext (Nat.pow_right_injective (by decide : 1<2) he')) (Subsingleton.elim _ _)
  have hc1 : L ≤ (univ.image fun z : Fin L × Fin 1 => 2^z.1.val*b^z.2.val).card := by
    rw [card_image_of_injective _ hfir]; simp
  have hc2 : L*(2*J-1) < (univ.image fun z : Fin J × Fin (2*L) => z.1.val*p+z.2.val*H).card := by
    rw [card_image_of_injective _ (DirectRank_distinct_arguments hp hcop hs)]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    have e : (2*J-1)+1=2*J := by omega
    nlinarith [congrArg (L*·) e]
  have h := integer_interpolation_minor 2 b H p (2*J) L L J 1 (2*L) (by decide) hb hc1 hc2
  rw [show 1+2*L-1 = 2*L by omega] at h
  obtain ⟨f,hn⟩ := h
  let e := Equiv.prodComm (Fin (2*J)) (Fin L)
  refine ⟨e.toEmbedding.trans f,?_⟩
  have hd := Matrix.det_submatrix_equiv_self e (Matrix.of fun (i j : Fin L × Fin (2*J)) =>
      ((((f j).1.val*p+(f j).2.val*H).choose i.2.val : ℕ) : ℤ) *
      ((2:ℤ)^(i.1.val*(f j).1.val)*(b:ℤ)^(i.1.val*(f j).2.val)))
  exact fun hz => hn (hd.symm.trans hz)

end OeisA113258.Direct
end

section
/- # The two-sided grid exponent bound for Laurent's analytic Lemma 4 -/
open Finset
namespace LaurentTwoLog

/- Laurent's `G₁` for the first coordinate of an `R × S` grid. -/
noncomputable def gridCorrection (L R S N : ℕ) : ℝ :=
  (L:ℝ)*R*N/8-(L:ℝ)*(N:ℝ)^2/(24*S)

private theorem LaurentGridGrowth_reflected_val {L : ℕ} (v : Fin L) :
    (v.rev.val:ℝ) = (L:ℝ)-1-v.val := by
  rw [Fin.val_rev, Nat.cast_sub (Nat.succ_le_of_lt v.isLt)]
  push_cast
  ring

/- Reflection in the row levels supplies the opposite direction of the
centered exponent estimate with precisely the same grid correction. -/
theorem abs_grid_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L R S : ℕ} (row : ι ≃ Fin L × Fin K) (r : ι → ℕ)
    (hK : 0 < K) (hS : 0 < S) (hr : ∀ i, r i < R)
    (hcol : ∀ j, (univ.filter fun i => r i=j).card ≤ S) :
    |∑ i, (((row i).1.val:ℝ)-((L:ℝ)-1)/2)*(r i:ℝ)| ≤
       gridCorrection L R S (Fintype.card ι) := by
  let flip := row.trans ((Fin.revPerm : Equiv.Perm (Fin L)).prodCongr (Equiv.refl (Fin K)))
  have hc : Fintype.card ι = K*L := by simpa [Nat.mul_comm] using Fintype.card_congr row
  have low (p : ι ≃ Fin L × Fin K) := centered_exponent (fun i => (p i).1.val) r
      K L R S hc hK hS (fun i => (p i).1.isLt) hr (grid_fiber p p.injective) hcol
  have h₁ := low row
  have h₂ := low flip
  have hh (i : ι) : ((flip i).1.val:ℝ) = (L:ℝ)-1-(row i).1.val := LaurentGridGrowth_reflected_val (row i).1
  simp_rw [hh,sub_mul] at h₂
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum] at h₂
  simp_rw [sub_mul]
  rw [sum_sub_distrib, ← mul_sum,abs_le]
  dsimp [gridCorrection]
  constructor <;> linarith

theorem centered_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L : ℕ} (row : ι ≃ Fin L × Fin K) :
    (∑ i, (((row i).1.val:ℝ)-((L:ℝ)-1)/2)) = 0 := by
  let flip := row.trans ((Fin.revPerm : Equiv.Perm (Fin L)).prodCongr (Equiv.refl (Fin K)))
  let f (j : Fin L × Fin K) := (j.1.val:ℝ)-((L:ℝ)-1)/2
  have h : (∑ i, f (flip i)) = ∑ i, f (row i) := (Equiv.sum_comp flip f).trans
    (Equiv.sum_comp row f).symm
  have hh (i : ι) : f (flip i) = -f (row i) := by
    change (((row i).1.rev.val:ℝ)-((L:ℝ)-1)/2) = -(((row i).1.val:ℝ)-((L:ℝ)-1)/2)
    rw [LaurentGridGrowth_reflected_val]
    ring
  simp_rw [hh] at h
  rw [sum_neg_distrib] at h
  change (∑ i, f (row i)) = 0
  linarith

/- The real phase in the exponential factors of Laurent (2008), p.333, after
centering at any `η`. The bound is valid for any injection of chosen columns,
so it applies after every permutation in the determinant expansion. -/
theorem abs_phase_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K L R S : ℕ} (row : ι ≃ Fin L × Fin K) (col : ι ↪ Fin R × Fin S)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S) (β η : ℝ) (hβ : 0 ≤ β) :
    |∑ i, (((row i).1.val:ℝ)-((L:ℝ)-1)/2)*
        ((col i).1.val+β*(col i).2.val-η)| ≤
         gridCorrection L R S (Fintype.card ι)+β*gridCorrection L S R (Fintype.card ι) := by
  let w (i : ι) := ((row i).1.val:ℝ)-((L:ℝ)-1)/2
  let r (i : ι) : ℝ := (col i).1.val
  let s (i : ι) : ℝ := (col i).2.val
  have h₁ := abs_grid_exponent row (fun i => (col i).1.val) hK hS
    (fun i => (col i).1.isLt) (grid_fiber col col.injective)
  have h₂ := abs_grid_exponent row (fun i => (col i).2.val) hK hR
    (fun i => (col i).2.isLt) (grid_fiber (fun i => (col i).swap) (Prod.swap_injective.comp col.injective))
  have hz : ∑ i, w i = 0 := centered_sum_zero row
  change |∑ i, w i*(r i+β*s i-η)| ≤ _
  have h (i : ι) : w i*(r i+β*s i-η) = w i*r i + β*(w i*s i) - w i*η := by ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,hz,zero_mul,sub_zero]
  exact (abs_add_le _ _).trans (add_le_add h₁ (by rw [abs_mul,abs_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left h₂ hβ))

end LaurentTwoLog
end

section
/-
# Divisibility of a finite Taylor interpolation determinant

For every truncation of the Taylor series in Laurent's proof of Lemma 4,
the full determinant is divisible by the power predicted by the sizes of the
exponent classes. This result works over arbitrary commutative coefficient rings.
-/

namespace LaurentTwoLog

/- Specializing `x` to the indeterminate proves the order of vanishing bound
for a determinant whose entries have been Taylor-expanded to any fixed degree. -/
theorem pow_dvd_truncated_det {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommRing R] (D : ℕ) (x : R)
    (label : ι → κ) (coef : ι → Fin D → R) (row : κ → ℕ → ι → R) :
    x ^ (∑ k, ((Finset.univ.filter fun i => label i = k).card.choose 2)) ∣
      (Matrix.of (fun i j => ∑ h : Fin D, x^h.val * (coef i h * row (label i) h.val j))).det := by
  classical
  let T := ∑ k, ((Finset.univ.filter fun i => label i = k).card.choose 2)
  let g (i : ι) (h : Fin D) (j : ι) := x^h.val * (coef i h * row (label i) h.val j)
  let A := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
  have hexpand : (Matrix.of (fun i j => ∑ h : Fin D, g i h j)).det =
      ∑ d : ι → Fin D, (Matrix.of fun i j => g i (d i) j).det := by
    convert A.map_sum g using 1
    change (Matrix.of (fun i j => ∑ h, g i h j)).det =
      (Matrix.of (fun i => ∑ h, g i h)).det
    congr 1
    ext i j
    simp
    rfl
  change x^T ∣ (Matrix.of (fun i j => ∑ h : Fin D, g i h j)).det
  rw [hexpand]
  apply Finset.dvd_sum
  intro d _
  let M := Matrix.of (fun i j => coef i (d i) * row (label i) (d i).val j)
  change x^T ∣ (Matrix.of (fun i j => x^(d i).val * M i j)).det
  rw [Matrix.det_mul_column]
  by_cases hM : M.det = 0
  · simp [hM]
  have hT := taylor_degree_of_det_ne_zero label (fun i => (d i).val) (fun i => coef i (d i)) row hM
  rw [Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_of_dvd_left (pow_dvd_pow x hT) M.det

end LaurentTwoLog
end

section
/-
# Order of vanishing for Laurent's interpolation determinant

For the coefficient shape used in the proof of Lemma 4 of Laurent (2008), the
determinant of the formal Taylor expansions vanishes to order at least the sum
of the binomial occupancy numbers. Individual power series may be infinite.
-/

open scoped PowerSeries

namespace LaurentTwoLog

theorem dvd_det_of_entry_congr {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] {d : R} {A B : Matrix ι ι R}
    (h : ∀ i j, d ∣ A i j - B i j) (hb : d ∣ B.det) : d ∣ A.det := by
  let f : R →+* R ⧸ Ideal.span ({d} : Set R) := Ideal.Quotient.mk _
  have hab : f.mapMatrix A = f.mapMatrix B := by
    ext i j
    change f (A i j) = f (B i j)
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (h i j)
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change f A.det = 0
  rw [f.map_det, hab, ← f.map_det]
  exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hb

/- Every formal interpolation determinant with Laurent's grouped row
coefficients vanishes through Taylor degree `∑ choose 2 - 1`. -/
end LaurentTwoLog
end

section
/- # Taylor divisibility and the Schwarz bound for entire interpolation determinants

For the coefficient determinant in Laurent's 2008 Lemma 4, we work in the
ring of entire functions. Repeated divided differences give a finite Taylor
expansion with an entire remainder. This gives a global analytic factor,
to which the maximum modulus principle applies directly.
-/

open Finset Metric Set
open scoped Topology
namespace LaurentTwoLog

noncomputable section

/- The ring of entire complex functions. -/
def entireRing : Subring (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f}
  zero_mem' := differentiable_const _
  one_mem' := differentiable_const _
  add_mem' := fun hf hg => hf.add hg
  mul_mem' := fun hf hg => hf.mul hg
  neg_mem' := fun hf => hf.neg

abbrev Entire := ↥entireRing

namespace Entire

def C (a : ℂ) : Entire := ⟨fun _ => a, differentiable_const _⟩
def X : Entire := ⟨id, differentiable_id⟩
def E (z : ℂ) : Entire →+* ℂ where
  toFun f := f.val z
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem E_C (z a : ℂ) : E z (C a) = a := rfl
@[simp] theorem E_X (z : ℂ) : E z X = z := rfl

def dilate (f : Entire) (c : ℂ) : Entire :=
  ⟨fun z => f.val (z*c), (f.property : Differentiable ℂ _).comp
    (differentiable_id.mul_const c)⟩

@[simp] theorem E_dilate (z c : ℂ) (f : Entire) : E z (dilate f c) = E (z*c) f := rfl

def next (f : Entire) : Entire :=
  ⟨dslope f.val 0, differentiableOn_univ.mp ((Complex.differentiableOn_dslope
    (s := univ) (c := 0) Filter.univ_mem).mpr (f.property : Differentiable ℂ _).differentiableOn)⟩

theorem split (f : Entire) (z : ℂ) : E z f = E 0 f + z*E z (next f) := by
  have h := sub_smul_dslope f.val 0 z
  simp only [sub_zero,smul_eq_mul] at h
  change f.val z = f.val 0 + z * dslope f.val 0 z
  linear_combination -h

def tail (f : Entire) : ℕ → Entire
  | 0 => f
  | n+1 => next (tail f n)

theorem expand (f : Entire) (z : ℂ) (n : ℕ) :
    E z f = (∑ t ∈ range n, z^t*E 0 (tail f t)) + z^n*E z (tail f n) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [sum_range_succ, ih, split (tail f n) z]
    simp only [tail, pow_succ]
    ring

/- Sharp Schwarz estimate at 1 for an entire function divisible by (X^t).
Here it follows by maximum modulus applied to the entire quotient. -/
theorem bound_one_of_dvd {f : Entire} {ρ B : ℝ} (t : ℕ) (hρ : 1 < ρ)
    (hd : X^t ∣ f) (hB : ∀ z : ℂ, ‖z‖ = ρ → ‖E z f‖ ≤ B) :
    ‖E 1 f‖ ≤ B/ρ^t := by
  obtain ⟨g,hg⟩ := hd
  have he (z : ℂ) : E z f = z^t * E z g := by simp [hg]
  rw [he]
  simp only [one_pow,one_mul]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball 0 ρ) isBounded_ball
    (g.property : Differentiable ℂ _).diffContOnCl
  · intro z hz
    have hs := frontier_ball_subset_sphere hz
    rw [mem_sphere_iff_norm, sub_zero] at hs
    have hu := hB z hs
    rw [he,norm_mul,norm_pow,hs,mul_comm] at hu
    exact (le_div_iff₀ (pow_pos (lt_trans zero_lt_one hρ) t)).mpr hu
  · apply subset_closure
    simpa [mem_ball_iff_norm] using hρ

end Entire

/- `A(z)` is the determinant appearing in Laurent Lemma 4, with arbitrary
entire row functions and arbitrary scalar, column and grouped row factors. -/
theorem entire_interpolation_dvd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι → Entire) (z scale : ι → ℂ)
    (label : ι → κ) (w : κ → ι → ℂ) :
    Entire.X ^ (∑ k, ((univ.filter fun i => label i=k).card.choose 2)) ∣
      (Matrix.of fun i j => Entire.C (scale i * w (label i) j) *
        Entire.dilate (f i) (z j)).det := by
  classical
  let T := ∑ k, ((univ.filter fun i => label i=k).card.choose 2)
  let c (i : ι) (h : Fin T) := Entire.C (scale i * Entire.E 0 (Entire.tail (f i) h.val))
  let v (k : κ) (h : ℕ) (j : ι) := Entire.C (w k j * (z j)^h)
  let B : Matrix ι ι Entire := Matrix.of fun i j => ∑ h : Fin T, Entire.X^h.val * (c i h * v (label i) h.val j)
  have hb : Entire.X^T ∣ B.det := pow_dvd_truncated_det T Entire.X label c v
  apply dvd_det_of_entry_congr (B := B) _ hb
  intro i j
  refine ⟨Entire.C (scale i * w (label i) j * (z j)^T) * Entire.dilate (Entire.tail (f i) T) (z j), ?_⟩
  apply Subtype.ext
  funext x
  change Entire.E x (_ - B i j) = Entire.E x (Entire.X^T * _)
  simp only [B,c,v,Matrix.of_apply,map_sub,map_mul,map_sum,map_pow,Entire.E_X,
    Entire.E_C,Entire.E_dilate]
  rw [Entire.expand (f i) (x*z j) T]
  have eq : (∑ h : Fin T, x^h.val * ((scale i * Entire.E 0 (Entire.tail (f i) h.val)) *
      (w (label i) j * z j ^ h.val))) = scale i * w (label i) j *
      ∑ t ∈ range T, (x*z j)^t*Entire.E 0 (Entire.tail (f i) t) := by
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro h _
    rw [mul_pow]
    ring
  rw [eq,mul_pow]
  ring

/- Schwarz's factor (ρ^{-T}) for the actual analytic interpolation determinant. -/
theorem entire_interpolation_bound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι → Entire) (z scale : ι → ℂ)
    (label : ι → κ) (w : κ → ι → ℂ) {ρ B : ℝ} (hρ : 1 < ρ)
    (hB : ∀ x : ℂ, ‖x‖ = ρ → ‖(Matrix.of fun i j =>
      scale i * w (label i) j * Entire.E (x*z j) (f i)).det‖ ≤ B) :
    ‖(Matrix.of fun i j => scale i * w (label i) j * Entire.E (z j) (f i)).det‖ ≤
      B/ρ^(∑ k, ((univ.filter fun i => label i=k).card.choose 2)) := by
  let A := Matrix.of fun i j => Entire.C (scale i * w (label i) j) * Entire.dilate (f i) (z j)
  have he (x : ℂ) : Entire.E x A.det = (Matrix.of fun i j =>
      scale i * w (label i) j * Entire.E (x*z j) (f i)).det := by
    rw [(Entire.E x).map_det]
    congr 1
  have hh := Entire.bound_one_of_dvd _ hρ (entire_interpolation_dvd f z scale label w)
    (fun x hx => (congrArg norm (he x)).trans_le (hB x hx))
  change ‖Entire.E 1 A.det‖ ≤ _ at hh
  simpa only [he, one_mul] using hh

end
end LaurentTwoLog
end

section
/- # Boundary estimate for the determinant in Laurent's analytic Lemma 4 -/

open Finset
namespace LaurentTwoLog

theorem norm_det_le_factorial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (A : ℝ)
    (h : ∀ π : Equiv.Perm ι, (∏ i, ‖M (π i) i‖) ≤ A) :
    ‖M.det‖ ≤ ((Fintype.card ι).factorial:ℝ)*A := by
  classical
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _π : Equiv.Perm ι, A := by
      apply sum_le_sum
      intro π _
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e|e <;> simpa [e,norm_prod] using h π
    _ = _ := by simp [Fintype.card_perm]

end LaurentTwoLog
end

section
/-
# Laurent's interpolation determinant occupancy bound

This is Lemma 3 of Michel Laurent, *Linear forms in two logarithms and
interpolation determinants II*, Acta Arithmetica 133 (2008), 330–331.
The zero-based index `i` here is the paper's `k-1`. Completing squares in
the first two coordinates avoids using the existence of a constrained minimizer.
-/

namespace LaurentTwoLog

/- With the tail mass (z), the first two coordinates control the entire bound. -/
private theorem LaurentOccupancy_first_two (μ N x y z : ℝ) (hμ : 1/3 ≤ μ) (hN : 0 ≤ N)
    (hz : 0 ≤ z) (hmass : N = x+y+z) :
    ((1+2*μ-μ^2)/2)*N^2 ≤ x^2 + y^2 + 2*μ*N*(y+2*z) := by
  have hcoef : 0 ≤ 3*μ-1 := by linarith
  have hrest := mul_nonneg (mul_nonneg hcoef hN) hz
  have hx := sq_nonneg (x - N*(1+μ)/2)
  have hy := sq_nonneg (y - N*(1-μ)/2)
  rw [hmass] at *
  nlinarith only [hx,hy,hrest]

/- A real-valued form that also permits zero occupancies. -/
theorem occupancy_squares (m : ℕ) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    (μ : ℝ) (hμ : 1/3 ≤ μ) (_hμ' : μ ≤ 1) :
    ((1 + 2*μ - μ^2)/2)*(∑ i, a i)^2 ≤
      (∑ i, (a i)^2) + 2*μ*(∑ i, a i)* ∑ i, (i.val:ℝ)*a i := by
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero =>
      simp
      nlinarith only [sq_nonneg ((1-μ)*a 0)]
    | succ n =>
      let x := a 0
      let y := a (Fin.succ 0)
      let t := fun (j : Fin n) => a j.succ.succ
      let z := ∑ j, t j
      let N := ∑ j, a j
      have hz : 0 ≤ z := Finset.sum_nonneg (fun j _ => ha j.succ.succ)
      have hn : 0 ≤ N := Finset.sum_nonneg (fun j _ => ha j)
      have hmass : N = x+y+z := by
        dsimp [N,x,y,z,t]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => a j.succ)]
        simp [Fin.succ_zero_eq_one, add_assoc]
      have hsquare : x^2 + y^2 ≤ ∑ j, (a j)^2 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => (a j.succ)^2)]
        dsimp [x,y]
        have ht : 0 ≤ ∑ j : Fin n, (a j.succ.succ)^2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        linarith
      have htail : 2*z ≤ ∑ j : Fin n, ((j.succ.succ.val:ℕ):ℝ) * t j := by
        dsimp [z]
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (ha j.succ.succ)
        exact_mod_cast (show 2 ≤ j.val+1+1 by omega)
      have hweight : y + 2*z ≤ ∑ j, (j.val:ℝ)*a j := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => (j.succ.val:ℝ)*a j.succ)]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, Fin.val_succ,
          Nat.cast_add, Nat.cast_one, one_mul] at *
        exact add_le_add (le_refl _) htail
      have hfactor : 0 ≤ 2*μ*N := by
        have : 0 ≤ μ := by linarith
        positivity
      exact (LaurentOccupancy_first_two μ N x y z hμ hn hz hmass).trans
        (add_le_add hsquare (mul_le_mul_of_nonneg_left hweight hfactor))

/- Laurent's Lemma 3, including its exact coefficient σ and the binomial terms. -/
theorem occupancy (m : ℕ) (ν : Fin m → ℕ) (μ : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) :
    let N : ℝ := ∑ i, (ν i : ℝ)
    (((1 + 2*μ - μ^2)/2)*N^2 - N)/2 ≤
      (∑ i, ((ν i).choose 2 : ℝ)) + μ*N*∑ i, (i.val:ℝ)*(ν i : ℝ) := by
  dsimp only
  have h := occupancy_squares m (fun i => (ν i : ℝ)) (fun i => Nat.cast_nonneg _)
    μ hμ hμ'
  have hchoose : 2*(∑ i, ((ν i).choose 2 : ℝ)) =
      ∑ i, (ν i : ℝ)^2 - ∑ i, (ν i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_choose_two]
    ring
  linarith

end LaurentTwoLog
end

section
/- # A direct summation of Laurent's analytic determinant terms

Taking one occupancy class for every Taylor degree, including empty classes,
allows the entire gain to be taken before summing reciprocal factorials.
-/

open Finset
namespace LaurentTwoLog

noncomputable def gainExponent (N : ℕ) (μ : ℝ) : ℝ :=
  (((1+2*μ-μ^2)/2)*(N:ℝ)^2-N)/2

def collisions {ι : Type*} [Fintype ι] (D : ℕ) (d : ι → Fin D) : ℕ :=
  ∑ j, ((univ.filter fun i => d i=j).card.choose 2)

/- Empty degree classes may be left in the table, giving an exact raw-degree
bound for every rectangular truncation of the multivariate Taylor expansion. -/
theorem raw_degree_gain {ι : Type*} [Fintype ι] (D : ℕ) (d : ι → Fin D)
    (μ : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) :
    gainExponent (Fintype.card ι) μ ≤ (collisions D d:ℝ)+
      μ*(Fintype.card ι)*(∑ i, ((d i).val:ℝ)) := by
  classical
  let ν (j : Fin D) := (univ.filter fun i => d i=j).card
  have hN : ∑ j, (ν j:ℝ) = (Fintype.card ι:ℝ) := by
    dsimp [ν]
    exact_mod_cast (card_eq_sum_card_fiberwise (s := (univ : Finset ι)) (t := univ)
      (f := d) (fun _ _ => mem_univ _)).symm.trans (card_univ)
  have hW : ∑ j, (j.val:ℝ)*(ν j:ℝ) = ∑ i, ((d i).val:ℝ) := by
    rw [← sum_fiberwise univ d (fun i => ((d i).val:ℝ))]
    apply sum_congr rfl
    intro j _
    calc
      _ = ∑ _i ∈ univ.filter (fun i => d i=j), (j.val:ℝ) := by simp [ν,mul_comm]
      _ = _ := sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  have h := occupancy D ν μ hμ hμ'
  dsimp only at h
  rw [hN,hW] at h
  simpa [gainExponent,collisions,ν] using h

theorem raw_term_gain {ι : Type*} [Fintype ι] (D : ℕ) (d : ι → Fin D)
    (μ ρ a : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) (hρ : 1 < ρ) (ha : 0 ≤ a)
    (hsmall : a ≤ ρ^(-μ*(Fintype.card ι))) :
    a^(∑ i, (d i).val)/ρ^(collisions D d) ≤ ρ^(-gainExponent (Fintype.card ι) μ) := by
  have hp : 0 < ρ := lt_trans zero_lt_one hρ
  have h := raw_degree_gain D d μ hμ hμ'
  calc
    _ ≤ (ρ^(-μ*(Fintype.card ι)))^(∑ i, (d i).val)/ρ^(collisions D d) := by gcongr
    _ = ρ^((-μ*(Fintype.card ι))*((∑ i, (d i).val:ℕ):ℝ)-(collisions D d:ℝ)) := by
      rw [Real.rpow_sub hp,Real.rpow_mul_natCast hp.le (-μ*(Fintype.card ι)) _,Real.rpow_natCast]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hρ.le
      push_cast
      linarith

theorem factorial_weight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ) :
    (∑ d : ι → Fin D, ∏ i, ((d i).val.factorial:ℝ)⁻¹) ≤
      (Real.exp 1)^(Fintype.card ι) := by
  classical
  rw [← Fintype.prod_sum (fun (_ : ι) (j : Fin D) => (j.val.factorial:ℝ)⁻¹), prod_const,card_univ]
  have hle := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) D
  apply pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity))
  rw [Fin.sum_univ_eq_sum_range (fun j => (j.factorial:ℝ)⁻¹)]
  simpa only [one_pow,one_div] using hle

/- Uniform truncation estimate, with the cost `e^N` from the sum of
reciprocal factorials. The term bound is exactly the output of the analytic
interpolation determinant estimate before summing the outer Taylor indices. -/
theorem sum_row_terms_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ℕ)
    (μ ρ a Ω : ℝ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1) (hρ : 1 < ρ) (ha : 0 ≤ a)
    (hΩ : 0 ≤ Ω) (hs : a ≤ ρ^(-μ*(Fintype.card ι))) (term : (ι → Fin D) → ℂ)
    (ht : ∀ d, ‖term d‖ ≤ Ω*(a^(∑ i,(d i).val)/ρ^(collisions D d))*
      (∏ i, ((d i).val.factorial:ℝ)⁻¹)) :
    ‖∑ d, term d‖ ≤ Ω*ρ^(-gainExponent (Fintype.card ι) μ)*(Real.exp 1)^(Fintype.card ι) := by
  classical
  calc
    _ ≤ ∑ d, ‖term d‖ := norm_sum_le _ _
    _ ≤ ∑ d : ι → Fin D, Ω*ρ^(-gainExponent (Fintype.card ι) μ)*
          (∏ i, ((d i).val.factorial:ℝ)⁻¹) := by
      apply sum_le_sum
      intro d _
      exact (ht d).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (raw_term_gain D d μ ρ a hμ hμ' hρ ha hs) hΩ)
        (prod_nonneg (fun _ _ => by positivity)))
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left (factorial_weight_sum D)
      exact mul_nonneg hΩ (Real.rpow_nonneg (by linarith) _)

end LaurentTwoLog
end

section
/- # A uniform analytic upper bound for the two-variable interpolation determinant

This is the analytic mechanism of Laurent (2008), pp.332–335. The phase
and polynomial growth of the chosen entire row functions are summarized
by their product bound on the boundary circle. The second-variable
exponentials are expanded diagonally through finite rectangular truncations,
so no rearrangement of an infinite multivariate series is necessary.
-/

open Finset Filter
open scoped Topology
namespace LaurentTwoLog

private theorem LaurentAnalyticUpper_det_sum_rows {ι τ R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [CommRing R] (g : ι → τ → ι → R) :
    (Matrix.of (fun i j => ∑ h, g i h j)).det =
      ∑ d : ι → τ, (Matrix.of fun i j => g i (d i) j).det := by
  classical
  let A := (Matrix.detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
  convert A.map_sum g using 1
  · change (Matrix.of (fun i j => ∑ h, g i h j)).det = (Matrix.of (fun i => ∑ h, g i h)).det
    congr 1
    ext i j
    simp
  · rfl

/- The uniform product bound for the unperturbed row functions controls the
full exponential determinant with the exact `ρ^{-gainExponent N μ}` saving. -/
theorem analytic_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → Entire) (z b w : ι → ℂ) (ρ a H μ : ℝ)
    (hρ : 1 < ρ) (ha : 0 ≤ a) (hH : 0 ≤ H) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1)
    (hsmall : a ≤ ρ^(-μ*(Fintype.card ι)))
    (hbw : ∀ i j, ‖b i * w j‖ ≤ a)
    (hbase : ∀ x : ℂ, ‖x‖ = ρ → ∀ π : Equiv.Perm ι,
      (∏ i, ‖Entire.E (x*z i) (f (π i))‖) ≤ H) :
    ‖(Matrix.of fun i j => Complex.exp (b i*w j)*Entire.E (z j) (f i)).det‖ ≤
      ((Fintype.card ι).factorial:ℝ)*H*ρ^(-gainExponent (Fintype.card ι) μ)*
        (Real.exp 1)^(Fintype.card ι) := by
  classical
  let g (i : ι) (h : ℕ) (j : ι) := (b i*w j)^h/(h.factorial:ℂ)*Entire.E (z j) (f i)
  let M (D : ℕ) : Matrix ι ι ℂ := Matrix.of fun i j => ∑ h : Fin D, g i h.val j
  have finite_bound (D : ℕ) : ‖(M D).det‖ ≤
      ((Fintype.card ι).factorial:ℝ)*H*ρ^(-gainExponent (Fintype.card ι) μ)*
        (Real.exp 1)^(Fintype.card ι) := by
    change ‖(Matrix.of fun i j => ∑ h : Fin D, g i h.val j).det‖ ≤ _
    rw [LaurentAnalyticUpper_det_sum_rows (fun i (h : Fin D) j => g i h.val j)]
    apply sum_row_terms_bound D μ ρ a (((Fintype.card ι).factorial:ℝ)*H) hμ hμ' hρ ha
      (mul_nonneg (Nat.cast_nonneg _) hH) hsmall
    intro d
    let C (i : ι) := (b i)^(d i).val/((d i).val.factorial:ℂ)
    let W (h : Fin D) (j : ι) := (w j)^h.val
    let fac : ℝ := ∏ i, ((d i).val.factorial:ℝ)⁻¹
    let P := a^(∑ i,(d i).val)*fac
    have hprod (π : Equiv.Perm ι) :
        (∏ i, ‖C (π i)*W (d (π i)) i‖) ≤ P := by
      dsimp only [P,fac]
      conv_rhs => rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← Equiv.prod_comp π]
      apply prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      simp only [C,W,norm_mul,norm_pow,div_eq_mul_inv,norm_inv,Complex.norm_natCast]
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hbw (π i) i) (d (π i)).val
      rw [norm_mul,mul_pow] at hh
      calc
        _ = (‖b (π i)‖ ^ (d (π i)).val * ‖w i‖ ^ (d (π i)).val) * ((d (π i)).val.factorial:ℝ)⁻¹ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
    have hB (x : ℂ) (hx : ‖x‖ = ρ) :
      ‖(Matrix.of fun i j => C i*W (d i) j*Entire.E (x*z j) (f i)).det‖ ≤
        ((Fintype.card ι).factorial:ℝ)*(P*H) := by
      apply norm_det_le_factorial
      intro π
      simp only [Matrix.of_apply,norm_mul,prod_mul_distrib]
      have hleft : (∏ i, ‖C (π i)‖) * (∏ i, ‖W (d (π i)) i‖) ≤ P := by
        simpa only [norm_mul,prod_mul_distrib] using hprod π
      exact mul_le_mul hleft (hbase x hx π) (prod_nonneg (fun _ _ => norm_nonneg _))
        ((prod_nonneg (fun _ _ => norm_nonneg _)).trans (hprod π))
    have hbound := entire_interpolation_bound f z C d W hρ hB
    have hmatrix : (Matrix.of fun i j => g i (d i).val j) =
        (Matrix.of fun i j => C i*W (d i) j*Entire.E (z j) (f i)) := by
      ext i j
      simp only [Matrix.of_apply,g,C,W,mul_pow]
      ring
    rw [hmatrix]
    convert hbound using 1
    dsimp [P,fac,collisions]
    ring
  let A := Matrix.of fun i j => Complex.exp (b i*w j)*Entire.E (z j) (f i)
  have hmat : Tendsto M atTop (𝓝 A) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have h := (NormedSpace.expSeries_div_hasSum_exp (b i*w j)).tendsto_sum_nat
    rw [← Complex.exp_eq_exp_ℂ] at h
    have ee (D : ℕ) : (∑ h : Fin D, (b i*w j)^h.val/(h.val.factorial:ℂ)) =
        ∑ h ∈ range D, (b i*w j)^h/(h.factorial:ℂ) :=
      Fin.sum_univ_eq_sum_range (fun h => (b i*w j)^h/(h.factorial:ℂ)) D
    simpa only [M,A,g,Matrix.of_apply,← sum_mul,ee] using
      h.mul (tendsto_const_nhds (x := Entire.E (z j) (f i)))
  have hd : Tendsto (fun D => ‖(M D).det‖) atTop (𝓝 ‖A.det‖) :=
    ((continuous_id.matrix_det.continuousAt.tendsto).comp hmat).norm
  exact le_of_tendsto' hd finite_bound

end LaurentTwoLog
end

section
/- # The centered analytic grid estimate for Laurent's real logarithms -/
open Finset
namespace LaurentTwoLog

noncomputable section

/- The exact finite-product version of the upper bound for Laurent's centered
grid determinant. The perturbation coefficient is `δ = Λ/b₂`. The choice
`c_i=b₂^k_i/k_i!` gives Laurent's polynomial normalization. -/
theorem centered_grid_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {K L R S : ℕ}
    (row : ι ≃ Fin L × Fin K) (col : ι ↪ Fin R × Fin S)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S) (β η γ ρ Z μ : ℝ)
    (δ : ℂ) (c : ι → ℂ) (hβ : 0 ≤ β) (hρ : 1 < ρ) (hZ₀ : 0 ≤ Z)
    (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1)
    (hsmall : ‖δ‖*((L:ℝ)/2)*S ≤ ρ^(-μ*(Fintype.card ι)))
    (hZ : ∀ j, |((col j).1.val:ℝ)+β*(col j).2.val-η| ≤ Z) :
    let z (j : ι) := ((col j).1.val:ℝ)+β*(col j).2.val-η
    let ell (i : ι) := ((row i).1.val:ℝ)-((L:ℝ)-1)/2
    let k (i : ι) := (row i).2.val
    let G := gridCorrection L R S (Fintype.card ι)+β*gridCorrection L S R (Fintype.card ι)
    ‖(Matrix.of fun i j => Complex.exp (δ*(ell i:ℂ)*((col j).2.val:ℂ))*
      (c i*(z j:ℂ)^(k i)*Complex.exp ((γ*ell i:ℝ)*(z j:ℂ)))).det‖ ≤
      ((Fintype.card ι).factorial:ℝ)*((∏ i, ‖c i‖*(ρ*Z)^k i)*Real.exp (ρ*(|γ| *G)))*
       ρ^(-gainExponent (Fintype.card ι) μ)*(Real.exp 1)^(Fintype.card ι) := by
  classical
  intro z ell k G
  let f (i : ι) : Entire := ⟨fun y => c i*y^k i * Complex.exp ((γ*ell i:ℝ)*y), by
    change Differentiable ℂ (fun y : ℂ => c i*y^k i * Complex.exp ((γ*ell i:ℝ)*y))
    fun_prop⟩
  have hρ₀ : 0 ≤ ρ := by linarith
  apply analytic_upper f (fun j => (z j:ℂ)) (fun i => δ*(ell i:ℂ))
    (fun j => ((col j).2.val:ℂ)) ρ (‖δ‖*((L:ℝ)/2)*S) _ μ hρ (by positivity)
    (by positivity) hμ hμ' hsmall
  · intro i j
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    have hb : |ell i| ≤ (L:ℝ)/2 := by
      have hi := (row i).1.isLt
      have hf : ((row i).1.val:ℝ)+1 ≤ L := by exact_mod_cast hi
      dsimp only [ell]
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (row i).1.val]
    gcongr
    exact_mod_cast (col j).2.isLt.le
  · intro x hx π
    have he (i : ι) : ‖Entire.E (x*(z i:ℂ)) (f (π i))‖ =
        (‖c (π i)‖*(ρ*|z i|)^k (π i)) *
        Real.exp ((γ*ell (π i)*z i)*x.re) := by
      change ‖c (π i)*(x*(z i:ℂ))^k (π i)*Complex.exp _‖ = _
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,
        Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_mul,sub_zero,hx]
      congr 2
      ring
    simp_rw [he]
    rw [prod_mul_distrib,← Real.exp_sum]
    apply mul_le_mul _ _ (Real.exp_pos _).le (prod_nonneg (fun _ _ => by positivity))
    · conv_rhs => rw [← Equiv.prod_comp π]
      apply prod_le_prod (fun _ _ => by positivity)
      intro i _
      gcongr
      exact hZ i
    · apply Real.exp_le_exp.mpr
      have hph := abs_phase_bound (π.trans row) col hK hR hS β η hβ
      have eq : (∑ i, γ*ell (π i)*z i*x.re) = x.re*γ*∑ i, ell (π i)*z i := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        ring
      rw [eq]
      calc
        _ ≤ |x.re*γ*∑ i, ell (π i)*z i| := le_abs_self _
        _ = |x.re| * |γ| * |∑ i, ell (π i)*z i| := by rw [abs_mul,abs_mul]
        _ ≤ ‖x‖ * |γ| * G := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
            hph (abs_nonneg _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        _ = _ := by rw [hx]; ring

end
end LaurentTwoLog
end

section
/- # Monic row changes for Laurent's binomial interpolation determinant -/
open Finset Polynomial
namespace LaurentTwoLog

/- Replace each monic polynomial of degree `k` by the monomial of degree
`k` inside each fixed exponent block of interpolation rows. Arbitrary
column factors for that block are allowed. -/
theorem det_monic_blocks {R : Type*} [CommRing R] (K L : ℕ)
    (p : Fin K → R[X]) (hdeg : ∀ k, (p k).natDegree=k.val) (hmon : ∀ k, (p k).Monic)
    (z : Fin K × Fin L → R) (w : Fin L → Fin K × Fin L → R) :
    (Matrix.of (fun (i j : Fin K × Fin L) => (p i.1).eval (z j)*w i.2 j)).det =
    (Matrix.of (fun (i j : Fin K × Fin L) => (z j)^i.1.val*w i.2 j)).det := by
  classical
  let P : Matrix (Fin K) (Fin K) R := (Matrix.of fun (i j : Fin K) => (p j).coeff i.val).transpose
  let B := Matrix.blockDiagonal (fun _ : Fin L => P)
  let V := Matrix.of (fun (i j : Fin K × Fin L) => (z j)^i.1.val*w i.2 j)
  have hP : P.det = 1 := by
    rw [show P = (Matrix.of fun (i j : Fin K) => (p j).coeff i.val).transpose from rfl,
      Matrix.det_transpose, Matrix.det_matrixOfPolynomials p hdeg hmon]
  have hB : B.det = 1 := by simp [B,Matrix.det_blockDiagonal,hP]
  have he : (Matrix.of (fun (i j : Fin K × Fin L) => (p i.1).eval (z j)*w i.2 j)) = B*V := by
    ext i j
    simp only [Matrix.of_apply,Matrix.mul_apply,B,V,Matrix.blockDiagonal_apply,Fintype.sum_prod_type]
    simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    rw [(p i.1).eval_eq_sum_range' (show (p i.1).natDegree < K by rw [hdeg]; exact i.1.isLt),
      ← Fin.sum_univ_eq_sum_range, sum_mul]
    apply sum_congr rfl
    intro m _
    change (p i.1).coeff m.val * (z j)^m.val * w i.2 j =
      (p i.1).coeff m.val * ((z j)^m.val * w i.2 j)
    ring
  rw [he,Matrix.det_mul,hB,one_mul]

/- Laurent's replacement of `choose(t,k)` by `(t−η)^k/k!` in the chosen
minor. The translation parameter may be arbitrary and complex. -/
theorem det_binomial_recenter (K L : ℕ) (t : Fin K × Fin L → ℕ) (η : ℂ)
    (w : Fin L → Fin K × Fin L → ℂ) :
    (Matrix.of (fun (i j : Fin K × Fin L) => ((t j).choose i.1.val:ℂ)*w i.2 j)).det =
    (Matrix.of (fun (i j : Fin K × Fin L) => ((t j:ℂ)-η)^i.1.val/(i.1.val.factorial:ℂ)*w i.2 j)).det := by
  let p (k : Fin K) := taylor η (descPochhammer ℂ k.val)
  have hd (k : Fin K) : (p k).natDegree = k.val := by
    simp [p,natDegree_taylor,descPochhammer_natDegree]
  have hm (k : Fin K) : (p k).Monic := by
    change (taylor η (descPochhammer ℂ k.val)).leadingCoeff = 1
    rw [leadingCoeff_taylor]
    exact monic_descPochhammer ℂ _
  have h := det_monic_blocks K L p hd hm (fun j => (t j:ℂ)-η) w
  have hev (k : Fin K) (j : Fin K × Fin L) :
     (p k).eval ((t j:ℂ)-η) = (k.val.factorial:ℂ)*((t j).choose k.val:ℂ) := by
    rw [show p k = _ from rfl,taylor_eval,sub_add_cancel,descPochhammer_eval_eq_descFactorial]
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (t j) k.val
  simp_rw [hev] at h
  let d (i : Fin K × Fin L) : ℂ := (i.1.val.factorial:ℂ)
  have hd₀ : (∏ i, d i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => by dsimp [d]; exact_mod_cast Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hd₀
  rw [← Matrix.det_mul_column d, ← Matrix.det_mul_column d]
  convert h using 2
  · congr 1
    ext i j
    change (i.1.val.factorial:ℂ)*(((t j).choose i.1.val:ℂ)*w i.2 j) =
      (i.1.val.factorial:ℂ)*((t j).choose i.1.val:ℂ)*w i.2 j
    ring
  · congr 1
    ext i j
    change (i.1.val.factorial:ℂ)*(((t j:ℂ)-η)^i.1.val/(i.1.val.factorial:ℂ)*w i.2 j) = _
    have hf : (i.1.val.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hf]

end LaurentTwoLog
end

section
/- # Exact recentering of the exponential interpolation determinant
This is the identity on pp.331–332 of Laurent (2008). -/
open Finset
namespace LaurentTwoLog

/- Exact exponential normalization, including the cancellation of the row
factors involving the translated origin `η`. The uncentered abscissae are
`t_j = b₀(r_j+βs_j)`. -/
theorem exponential_recenter (K L : ℕ) (t : Fin K × Fin L → ℕ)
    (r s : Fin K × Fin L → ℝ) (b₀ β η γ θ : ℝ)
    (ht : ∀ j, (t j:ℝ) = b₀*(r j+β*s j)) :
    let m := ((L:ℝ)-1)/2
    let ell (i : Fin K × Fin L) := (i.2.val:ℝ)-m
    let z (j : Fin K × Fin L) := r j+β*s j-η
    let c (i : Fin K × Fin L) := (b₀:ℂ)^i.1.val/(i.1.val.factorial:ℂ)
    (Matrix.of (fun (i j : Fin K × Fin L) => ((t j).choose i.1.val:ℂ) *
      Complex.exp (((i.2.val:ℝ)*(r j*γ+s j*θ):ℝ):ℂ))).det =
    (∏ j, Complex.exp ((m*(r j*γ+s j*θ):ℝ):ℂ)) *
      (Matrix.of (fun (i j : Fin K × Fin L) =>
        Complex.exp ((((θ-β*γ)*ell i*s j:ℝ):ℂ)) *
          (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ)))).det := by
  intro m ell z c
  let RF (i : Fin K × Fin L) := Complex.exp ((γ*η*ell i:ℝ):ℂ)
  let CF (j : Fin K × Fin L) := Complex.exp ((m*(r j*γ+s j*θ):ℝ):ℂ)
  let w (l : Fin L) (j : Fin K × Fin L) := Complex.exp (((l.val:ℝ)*(r j*γ+s j*θ):ℝ):ℂ)
  let T := Matrix.of (fun (i j : Fin K × Fin L) => Complex.exp (((θ-β*γ)*ell i*s j:ℝ):ℂ) *
      (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ)))
  change (Matrix.of (fun (i j : Fin K × Fin L) => ((t j).choose i.1.val:ℂ)*w i.2 j)).det =
    (∏ j, CF j)*T.det
  rw [det_binomial_recenter K L t ((b₀*η:ℝ):ℂ) w]
  have hc : ∑ i, ell i = 0 := centered_sum_zero (Equiv.prodComm (Fin K) (Fin L))
  have hRF : ∏ i, RF i = 1 := by
    simp only [RF, ← Complex.exp_sum, ← Complex.ofReal_sum, ← mul_sum, hc, mul_zero,
      Complex.ofReal_zero, Complex.exp_zero]
  have hmat :
      (Matrix.of fun (i j : Fin K × Fin L) => ((t j:ℂ)-((b₀*η:ℝ):ℂ))^i.1.val/(i.1.val.factorial:ℂ)*w i.2 j) =
      Matrix.of fun i j => RF i * (CF j*T i j) := by
    ext i j
    have hp : (t j:ℂ)-((b₀*η:ℝ):ℂ) = (b₀:ℂ)*(z j:ℂ) := by
      exact_mod_cast (show (t j:ℝ)-b₀*η=b₀*z j by rw [ht]; dsimp [z]; ring)
    have hexp : w i.2 j = RF i * CF j * Complex.exp (((θ-β*γ)*ell i*s j:ℝ):ℂ) *
      Complex.exp ((γ*ell i*z j:ℝ):ℂ) := by
      dsimp only [w,RF,CF]
      simp only [← Complex.exp_add, ← Complex.ofReal_add]
      congr 2
      dsimp [ell,z]
      ring
    simp only [Matrix.of_apply,hp,hexp,T,c,mul_pow]
    ring
  rw [hmat]
  let U := Matrix.of fun i j => CF j*T i j
  change (Matrix.of fun i j => RF i * U i j).det = _
  rw [Matrix.det_mul_column RF U,hRF,one_mul]
  exact Matrix.det_mul_row CF T

end LaurentTwoLog
end

section
/- # Conversion of the integer interpolation minor to a centered analytic determinant -/
open Finset
namespace LaurentTwoLog

theorem natural_powers_exp (a m : ℕ) (ha : 0 < a) :
    (a:ℂ)^m = Complex.exp (((m:ℝ)*Real.log a:ℝ):ℂ) := by
  rw [← Complex.ofReal_exp,Real.exp_nat_mul,Real.exp_log (by exact_mod_cast ha)]
  push_cast
  rfl

/- Identify the exact integer determinant used for the arithmetic lower bound
with the real-exponential model, then factor out its central column term. -/
theorem integer_minor_normalization (a b b₁ b₂ K L : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h₂ : 0 < b₂) (η : ℝ) (r s : Fin K × Fin L → ℕ) :
    let β := (b₁:ℝ)/b₂
    let γ := Real.log a
    let θ := Real.log b
    let m := ((L:ℝ)-1)/2
    let ell (i : Fin K × Fin L) := (i.2.val:ℝ)-m
    let z (j : Fin K × Fin L) := (r j:ℝ)+β*(s j:ℝ)-η
    let c (i : Fin K × Fin L) := (b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)
    (integerMinor a b b₁ b₂ (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val) r s:ℂ) =
      (∏ j, Complex.exp ((m*((r j:ℝ)*γ+(s j:ℝ)*θ):ℝ):ℂ)) *
        (Matrix.of (fun (i j : Fin K × Fin L) =>
          Complex.exp (((θ-β*γ)*ell i*(s j:ℝ):ℝ):ℂ) *
            (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ)))).det := by
  intro β γ θ m ell z c
  let t (j : Fin K × Fin L) := r j*b₂+s j*b₁
  have ht (j : Fin K × Fin L) : (t j:ℝ) = (b₂:ℝ)*((r j:ℝ)+β*(s j:ℝ)) := by
    dsimp [t,β]
    push_cast
    have h : (b₂:ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
    field_simp
  have hf := exponential_recenter K L t (fun j => (r j:ℝ)) (fun j => (s j:ℝ))
    (b₂:ℝ) β η γ θ ht
  refine Eq.trans ?_ hf
  dsimp only [integerMinor]
  rw [Int.cast_det]
  congr 1
  ext i j
  simp only [Matrix.map_apply,Matrix.of_apply,Int.cast_mul,Int.cast_natCast,Int.cast_pow]
  rw [natural_powers_exp a _ ha,natural_powers_exp b _ hb,← Complex.exp_add,← Complex.ofReal_add]
  congr 3
  dsimp [γ,θ,t]
  push_cast
  ring

/- The radius used by Laurent's centered grid coordinates. -/
noncomputable def gridRadius (R S : ℕ) (β : ℝ) : ℝ :=
    (((R:ℝ)-1)+β*((S:ℝ)-1))/2

theorem abs_sub_gridRadius {R S : ℕ} (r : Fin R) (s : Fin S) {β : ℝ} (hβ : 0 ≤ β) :
    |(r.val:ℝ)+β*s.val-gridRadius R S β| ≤ gridRadius R S β := by
  have hr : (r.val:ℝ)+1 ≤ R := by exact_mod_cast r.isLt
  have hs : (s.val:ℝ)+1 ≤ S := by exact_mod_cast s.isLt
  dsimp [gridRadius]
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) r.val, mul_nonneg hβ (Nat.cast_nonneg (α := ℝ) s.val)]
  · nlinarith [mul_nonneg hβ (sub_nonneg.mpr hs)]

end LaurentTwoLog
end

section
/- # The logarithm of the polynomial part of Laurent's grid bound -/
open Finset
namespace LaurentTwoLog

theorem sum_fin_real (K : ℕ) : (∑ k : Fin K, (k.val:ℝ)) = (K:ℝ)*((K:ℝ)-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (j:ℝ))]
  induction K with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

/- Laurent's total polynomial degree and the complete product of reciprocal
factorials, with each degree occurring once for each of the `L` row levels. -/
theorem log_grid_polynomial_product (K L b₂ : ℕ) {ρ Z : ℝ} (hb : 0 < b₂)
    (hρ : 0 < ρ) (hZ : 0 < Z) :
    Real.log (∏ i : Fin K × Fin L, ‖(b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)‖*
      (ρ*Z)^i.1.val) =
      ((K:ℝ)-1)*((K:ℝ)*L)/2*Real.log (ρ*((b₂:ℝ)*Z)) -
        (L:ℝ)*∑ j ∈ range K, Real.log (j.factorial:ℝ) := by
  have hbr : (0:ℝ) < b₂ := by exact_mod_cast hb
  have hfac (k : ℕ) : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hterm (i : Fin K × Fin L) : Real.log (‖(b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)‖*
      (ρ*Z)^i.1.val) =
      ((i.1.val:ℝ)*Real.log (ρ*((b₂:ℝ)*Z)) - Real.log (i.1.val.factorial:ℝ)) := by
    simp only [norm_div,norm_pow,Complex.norm_natCast]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (hfac _).ne',
      Real.log_pow, Real.log_pow, Real.log_mul hρ.ne' hZ.ne', Real.log_mul hρ.ne' (by positivity),
      Real.log_mul hbr.ne' hZ.ne']
    ring
  rw [Real.log_prod (fun i _ => by
    simp only [norm_div,norm_pow,Complex.norm_natCast]; positivity)]
  simp_rw [hterm]
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,sum_fin_real]
  rw [Fin.sum_univ_eq_sum_range (fun t => Real.log (t.factorial:ℝ))]
  ring

end LaurentTwoLog
end

section
/- # The explicit integer-base determinant competition for two logarithms -/

open Finset
namespace LaurentTwoLog

theorem gridCorrection_nonneg (L R S N : ℕ) (hS : 0 < S) (hN : N ≤ R*S) :
    0 ≤ gridCorrection L R S N := by
  have hs : (0:ℝ) < S := by exact_mod_cast hS
  have hN' : (N:ℝ) ≤ R*S := by exact_mod_cast hN
  have he : gridCorrection L R S N = (L:ℝ)*N/(24*S)*(3*(R:ℝ)*S-N) := by
    dsimp [gridCorrection]
    field_simp
    ring
  rw [he]
  apply mul_nonneg (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) S)]

/- If a nonzero minor exists and the linear form is small, the numeric
Laurent parameter inequality must point in the indicated direction. Its
strict reverse excludes that small linear form. All quantities are explicit. -/
theorem integer_grid_condition_of_small
    (a b b₁ b₂ K L R S : ℕ) (μ ρ : ℝ)
    (col : Fin K × Fin L ↪ Fin R × Fin S)
    (ha : 0 < a) (hb : 0 < b) (h₂ : 0 < b₂)
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S)
    (hρ : 1 < ρ) (hμ : 1/3 ≤ μ) (hμ' : μ ≤ 1)
    (hZ : 0 < gridRadius R S ((b₁:ℝ)/b₂))
    (horder : ((b₁:ℝ)/b₂)*Real.log a ≤ Real.log b)
    (hdet : integerMinor a b b₁ b₂ (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val)
      (fun j => (col j).1.val) (fun j => (col j).2.val) ≠ 0)
    (hsmall : |Real.log b-((b₁:ℝ)/b₂)*Real.log a| * ((L:ℝ)/2)*S ≤ ρ^(-μ*((K*L:ℕ):ℝ))) :
    let N := K*L
    let G₁ := gridCorrection L R S N
    let G₂ := gridCorrection L S R N
    let Z := gridRadius R S ((b₁:ℝ)/b₂)
    gainExponent N μ * Real.log ρ ≤
      Real.log (N.factorial:ℝ) + ((K:ℝ)-1)*(N:ℝ)/2*Real.log (ρ*((b₂:ℝ)*Z)) -
        (L:ℝ)*∑ k ∈ range K, Real.log (k.factorial:ℝ) + N +
        (ρ+1)*(G₁*Real.log a+G₂*Real.log b) := by
  classical
  intro N G₁ G₂ Z
  let r (j : Fin K × Fin L) := (col j).1.val
  let s (j : Fin K × Fin L) := (col j).2.val
  let γ := Real.log a
  let θ := Real.log b
  let β := (b₁:ℝ)/b₂
  let m := ((L:ℝ)-1)/2
  let z (j : Fin K × Fin L) := (r j:ℝ)+β*(s j:ℝ)-Z
  let ell (i : Fin K × Fin L) := (i.2.val:ℝ)-m
  let c (i : Fin K × Fin L) := (b₂:ℂ)^i.1.val/(i.1.val.factorial:ℂ)
  let Δ := integerMinor a b b₁ b₂ (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val) r s
  let T := (Matrix.of fun (i j : Fin K × Fin L) =>
      Complex.exp ((((θ-β*γ)*ell i*(s j:ℝ):ℝ):ℂ)) *
      (c i*(z j:ℂ)^i.1.val*Complex.exp ((γ*ell i*z j:ℝ):ℂ))).det
  let P := ∏ i : Fin K × Fin L, ‖c i‖*(ρ*Z)^i.1.val
  let Xr := m*(∑ j, (r j:ℝ))
  let Xs := m*(∑ j, (s j:ℝ))
  let M := Xr*γ+Xs*θ
  have hcard : Fintype.card (Fin K × Fin L) = N := by simp [N]
  have hρ₀ : 0 < ρ := lt_trans zero_lt_one hρ
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hg : 0 ≤ γ := Real.log_nonneg (by exact_mod_cast ha)
  have hc : (∑ j : Fin K × Fin L, m*((r j:ℝ)*γ+(s j:ℝ)*θ)) = M := by
    dsimp only [M,Xr,Xs]
    simp_rw [mul_add]
    rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← sum_mul]
    ring
  have hn := integer_minor_normalization a b b₁ b₂ K L ha hb h₂ Z r s
  change (Δ:ℂ) = (∏ j, Complex.exp ((m*((r j:ℝ)*γ+(s j:ℝ)*θ):ℝ):ℂ))*T at hn
  have heval : ‖(Δ:ℂ)‖ = Real.exp M * ‖T‖ := by
    rw [hn,norm_mul,norm_prod]
    simp only [Complex.norm_exp,Complex.ofReal_re,← Real.exp_sum,hc]
  have hsm : ‖((θ-β*γ:ℝ):ℂ)‖*((L:ℝ)/2)*S ≤ ρ^(-μ*(Fintype.card (Fin K × Fin L))) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,hcard] using hsmall
  have hu := centered_grid_upper (Equiv.prodComm (Fin K) (Fin L)) col hK hR hS
    β Z γ ρ Z μ ((θ-β*γ:ℝ):ℂ) c hβ hρ hZ.le hμ hμ' hsm
    (fun j => abs_sub_gridRadius (col j).1 (col j).2 hβ)
  dsimp only at hu
  have hu' : ‖T‖ ≤ (N.factorial:ℝ)*(P*Real.exp (ρ*(γ*(G₁+β*G₂))))*
      ρ^(-gainExponent N μ)*(Real.exp 1)^N := by
    simpa only [T,z,ell,m,r,s,Equiv.prodComm_apply,Prod.swap,hcard,abs_of_nonneg hg,Complex.ofReal_mul,
      Complex.ofReal_natCast,G₁,G₂,P] using hu
  have hupper := mul_le_mul_of_nonneg_left hu' (Real.exp_pos M).le
  rw [← heval] at hupper
  have hΔ₀ : (0:ℝ) < ‖(Δ:ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast hdet)
  have hlog := Real.log_le_log hΔ₀ hupper
  have hP : 0 < P := by
    apply prod_pos
    intro i _
    dsimp only [c]
    rw [norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
    have hf : 0 < (i.1.val.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  have hfact : 0 < (N.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp,Real.log_rpow hρ₀,Real.log_pow,Real.log_exp,mul_one] at hlog
  have hpoly := log_grid_polynomial_product K L b₂ h₂ hρ₀ hZ
  change Real.log P = _ at hpoly
  rw [hpoly] at hlog
  have hlow := integer_grid_log_minor_lower a b b₁ b₂ K L R S (Equiv.prodComm (Fin K) (Fin L))
    col ha hb hK hR hS hdet
  have hrr : lowerExponent L R S r = Xr-G₁ := by simp [lowerExponent,Xr,m,G₁,gridCorrection,hcard]
  have hss : lowerExponent L S R s = Xs-G₂ := by simp [lowerExponent,Xs,m,G₂,gridCorrection,hcard]
  have habs : ‖(Δ:ℂ)‖ = |(Δ:ℝ)| := by
    change ‖((Δ:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs]
  change lowerExponent L R S r*γ + lowerExponent L S R s*θ ≤ Real.log |(Δ:ℝ)| at hlow
  rw [hrr,hss,← habs] at hlow
  have hncap : N ≤ S*R := by
    have h := Fintype.card_le_of_injective _ col.injective
    simpa [hcard,N,Nat.mul_comm] using h
  have hG₂ : 0 ≤ G₂ := gridCorrection_nonneg L S R N hR hncap
  have hph : ρ*γ*(β*G₂) ≤ ρ*θ*G₂ := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right horder hG₂) hρ₀.le
    change ρ*(β*γ*G₂) ≤ ρ*(θ*G₂) at h
    linarith
  dsimp only [M] at hlog
  have hNr : (N:ℝ) = (K:ℝ)*L := by simp [N]
  rw [← hNr] at hlog
  change gainExponent N μ*Real.log ρ ≤ Real.log (N.factorial:ℝ) + ((K:ℝ)-1)*N/2*Real.log (ρ*((b₂:ℝ)*Z)) - (L:ℝ)*∑ k ∈ range K, Real.log (k.factorial:ℝ) + N + (ρ+1)*(G₁*γ+G₂*θ)
  linarith only [hlow,hlog,hph]

end LaurentTwoLog
end

section
/- # The choice of `ρ=5`, `μ=1/2` for the A113258 determinant bound -/
open Finset
namespace LaurentTwoLog

/- The contrapositive of the determinant competition with the parameters
used for the factorial-power application. -/
theorem five_excludes_small
    (b H p K L R : ℕ) (col : Fin K × Fin L ↪ Fin R × Fin (2*L))
    (hb : 0 < b) (hp : 0 < p) (hK : 0 < K) (hL : 0 < L) (hR : 0 < R)
    (horder : ((H:ℝ)/p)*Real.log 2 ≤ Real.log b)
    (hdet : integerMinor 2 b H p (fun i : Fin K × Fin L => i.2.val) (fun i => i.1.val)
      (fun j => (col j).1.val) (fun j => (col j).2.val) ≠ 0)
    (B : ℝ) (hB : 0 < B) (hBdef : B = (p:ℝ)*gridRadius R (2*L) ((H:ℝ)/p))
    (hparam : (K:ℝ)*(7/8*(L:ℝ)-1)*Real.log 5 >
      2*Real.log ((K:ℝ)*L)+2 + ((K:ℝ)-1)*Real.log B -
        2/(K:ℝ)*(∑ k ∈ range K, Real.log (k.factorial:ℝ)) +
      (1/4-(K:ℝ)/(24*R))*L*(R*(6*Real.log 2)+2*L*(6*Real.log b))) :
    (5:ℝ)^(-(1/2:ℝ)*((K*L:ℕ):ℝ)) <
      |Real.log b-((H:ℝ)/p)*Real.log 2| * ((L:ℝ)/2)*(2*L) := by
  by_contra! hs
  let N := K*L
  let F := ∑ j ∈ range K, Real.log (j.factorial:ℝ)
  let g := 1/4-(K:ℝ)/(24*R)
  have hk : (0:ℝ)<K := by exact_mod_cast hK
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  have hn : (0:ℝ)<N := by dsimp [N]; positivity
  have hN : (N:ℝ) = (K:ℝ)*L := by dsimp [N]; push_cast; rfl
  have hZ : 0 < gridRadius R (2*L) ((H:ℝ)/p) := by
    rw [hBdef] at hB
    exact pos_of_mul_pos_right hB (Nat.cast_nonneg p)
  have hh := integer_grid_condition_of_small 2 b H p K L R (2*L) (1/2) 5 col (by decide) hb hp hK hR
    (by omega) (by norm_num) (by norm_num) (by norm_num) hZ horder hdet (by simpa using hs)
  dsimp only at hh
  rw [← hBdef,Real.log_mul (by norm_num) hB.ne'] at hh
  have he : gainExponent N (1/2) = ((7/8:ℝ)*(N:ℝ)^2-N)/2 := by
    dsimp [gainExponent]
    ring
  have h₁ : gridCorrection L R (2*L) N = (N:ℝ)/2 * (g*L*R) := by
    dsimp [gridCorrection,g]
    push_cast
    rw [hN]
    field_simp
    ring
  have h₂ : gridCorrection L (2*L) R N = (N:ℝ)/2 * (g*L*(2*L)) := by
    dsimp [gridCorrection,g]
    push_cast
    rw [hN]
    field_simp
    ring
  change gainExponent N (1/2)*Real.log 5 ≤ Real.log (N.factorial:ℝ)+
    ((K:ℝ)-1)*N/2*(Real.log 5+Real.log B) - (L:ℝ)*F + N +
      (5+1)*(gridCorrection L R (2*L) N*Real.log 2+
        gridCorrection L (2*L) R N*Real.log b) at hh
  rw [he,h₁,h₂] at hh
  have hfact := Real.log_le_log (show 0 < (N.factorial:ℝ) by exact_mod_cast Nat.factorial_pos N)
    (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast N.factorial_le_pow)
  rw [Real.log_pow] at hfact
  have hcmp := mul_lt_mul_of_pos_left hparam (show 0<(N:ℝ)/2 by positivity)
  change (N:ℝ)/2*(2*Real.log ((K:ℝ)*L)+2+((K:ℝ)-1)*Real.log B-2/(K:ℝ)*F+
    g*L*(R*(6*Real.log 2)+2*L*(6*Real.log b))) <
    (N:ℝ)/2*((K:ℝ)*(7/8*(L:ℝ)-1)*Real.log 5) at hcmp
  rw [← hN] at hcmp
  have hf : (N:ℝ)/2*(2/(K:ℝ)*F) = (L:ℝ)*F := by rw [hN]; field_simp
  have ht : (N:ℝ)/2*((K:ℝ)*(7/8*(L:ℝ)-1)*Real.log 5) =
      ((7/8:ℝ)*(N:ℝ)^2-N)/2*Real.log 5 - ((K:ℝ)-1)*N/2*Real.log 5 := by
    rw [hN]
    ring
  rw [ht] at hcmp
  linarith only [hh,hfact,hcmp,hf]

end LaurentTwoLog
end

section
/- # Effective lower bound for the A113258 logarithmic discrepancy -/
open Real Finset LaurentTwoLog
namespace OeisA113258.Direct

/- Kernel-checked effective bound for the moving odd base and coprime
exponents. This follows from the explicit interpolation grid. -/
theorem direct_log_bound : LogBound := by
  intro H p b hp hb hcop hδ
  let L := rows p
  let J := halfColumns L (log b)
  let K := 2*J
  let R := L+J-1
  let B := radiusScale p H R L
  let v := log (b:ℝ)
  let D := (p:ℝ)*v-(H:ℝ)*log 2
  have horder : (H:ℝ)*log 2 ≤ p*log b := by linarith
  obtain ⟨hJ,hL,hR,hS,hB,hpar⟩ := parameters_for_sequence p H b hp hb horder
  change 0 < J at hJ
  change 0 < L at hL
  change 1 < R at hR
  change 2*L ≤ p at hS
  change 0 < B at hB
  have hp₀ : 0 < p := by omega
  have hpr : (0:ℝ) < p := by exact_mod_cast hp₀
  have hLr : (0:ℝ) < L := by exact_mod_cast hL
  have hv : 1 ≤ v := by
    have h := log_le_log (by norm_num : (0:ℝ)<3) (by exact_mod_cast hb : (3:ℝ)≤b)
    dsimp [v]
    linarith [Real.log_three_gt_d9]
  have hδ₀ : 0 < D := hδ
  have horder' : ((H:ℝ)/p)*log 2 ≤ log b := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hpr).mpr (by linarith)
  obtain ⟨col,hdet⟩ := direct_minor (H := H) (p := p) (b := b) hJ hL hp₀
    (by omega) hcop hS
  have hBdef : B = (p:ℝ)*gridRadius R (2*L) ((H:ℝ)/p) := by
    dsimp only [B,radiusScale,gridRadius]
    push_cast
    field_simp
  have hbound := five_excludes_small b H p K L R col (by omega) hp₀ (by dsimp [K]; omega)
    hL (by omega) horder' hdet B hB hBdef hpar
  have hD : log b-((H:ℝ)/p)*log 2 = D/p := by
    dsimp only [D,v]
    field_simp
  have hscaled : |log b-((H:ℝ)/p)*log 2| * ((L:ℝ)/2)*(2*L) ≤ D := by
    rw [hD,abs_of_nonneg (div_nonneg hδ₀.le hpr.le)]
    have hsquare : (L:ℝ)^2 ≤ p := row_square (by exact_mod_cast hp)
    have hle := mul_le_mul_of_nonneg_left hsquare hδ₀.le
    apply (le_of_mul_le_mul_right (a := (p:ℝ)) _ hpr)
    field_simp
    linarith only [hsquare,hle]
  have hlog := log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<5) _) (hbound.trans_le hscaled)
  rw [log_rpow (by norm_num)] at hlog
  have hK : (K:ℝ) ≤ 6*(L:ℝ)*v+2 := (columns_bounds L (by linarith : 0≤v)).2
  have hn : ((K*L:ℕ):ℝ) = (K:ℝ)*L := by push_cast; rfl
  rw [hn] at hlog
  have hKL : (K:ℝ)*L*log 5 ≤ (6*(L:ℝ)^2+2*L)*v*1.62 := by
    calc
      (K:ℝ)*L*log 5 ≤ ((6*(L:ℝ)*v+2)*L)*1.62 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hK hLr.le) log_five_bounds.2.le
          (by linarith [log_five_bounds.1]) (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hLr.le (sub_nonneg.mpr hv)]
  change -0.81*(6*(L:ℝ)^2+2*L)*v < log D
  linarith only [hlog,hKL]

end OeisA113258.Direct
end

section
/- Unconditional consequences of the direct determinant inequality for A113258. -/
namespace OeisA113258.Direct

/- The complete prime-exponent cutoff with no analytic premise. -/
theorem exponent_cutoff : AnalyticCutoff := analyticCutoff_of_logBound direct_log_bound

/- Every A113258 term from index 5 through index 100 is not a nontrivial integer power. -/
theorem no_perfect_power_through_100 {n b e : ℕ} (hn : 5 ≤ n) (h100 : n ≤ 100)
    (he : 2 ≤ e) : a n ≠ b^e := by
  intro h
  by_cases h8 : n ≤ 8
  · exact ne_power_five_to_eight hn h8 he h
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : e ≠ 1)
  have hd : p ∣ e := Nat.minFac_dvd e
  obtain ⟨j, hj⟩ := hd
  have hpow : a n = (b^j)^p := by rw [h,hj,← pow_mul,Nat.mul_comm p j]
  have h6 := (exponent_cutoff n p (b^j) (by omega) hp hpow).1
  exact no_perfect_power_through_100_of_small_factor hn h100 he hp ⟨j,hj⟩ h6 h

/- The only remaining input for the global negative answer is the finite certificate. -/
end OeisA113258.Direct
end

section
/- The sharper determinant window for terms of index above 100. -/
namespace OeisA113258.Direct
open Real

/- The fixed-grid endpoint contradiction used on 1300 ≤ p < 3000. -/
def FixedWindowEndpoint : Prop :=
  ∀ {N F p b : ℕ}, 1300 ≤ p → p < 3000 → 3 ≤ b → 1000 ≤ log (b:ℝ) → p.Coprime N →
    (0.96:ℝ)*N ≤ (N:ℝ)-4*F → 4*F ≤ N → (2:ℕ)^N < b^p → b^p < 2^N+2^(4*F) → False

/- For n ≥ 101 the moving-base logarithm exceeds 1000 in the unresolved window. -/
theorem cutoff_1300_of_endpoint (hcoarse : AnalyticCutoff) (hfixed : FixedWindowEndpoint)
    {n p b : ℕ} (hn : 101 ≤ n) (hp : p.Prime) (hab : a n = b^p) : p < 1300 := by
  obtain ⟨_,hlo3⟩ := hcoarse n p b (by omega) hp hab
  have hp3 := hlo3.resolve_right (by omega)
  by_contra! h1300
  have hnp := exponent_factors_ge_index (by omega : 4<n) hp (dvd_refl p) hp.two_le hab
  have hc : p.Coprime (n-1).factorial := hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)
  have hterm : FactorialSeries.term n = a n := by
    simp only [FactorialSeries.term, FactorialSeries.partialSum_eq, a]
  obtain ⟨hlo,hhi⟩ := FactorialSeries.gap_bounds (by omega : 9≤n)
  rw [hterm,hab] at hlo hhi
  have hN : 5000000 ≤ (n-1).factorial :=
    (by decide : 5000000 ≤ Nat.factorial 11).trans (Nat.factorial_le (by omega))
  have hb : 3 ≤ b := by
    by_contra! hsmall
    have hmono := Nat.pow_le_pow_left (show b ≤ 2 by omega) p
    have hexp := Nat.pow_le_pow_right (by decide : 0<2) (show p ≤ (n-1).factorial by omega)
    exact (not_lt_of_ge (hmono.trans hexp)) hlo
  have hfac : (n-1).factorial = (n-1)*(n-2).factorial := by
    rw [show n-1=n-2+1 by omega,Nat.factorial_succ]
  have hh : 100*(n-2).factorial ≤ (n-1).factorial := by
    rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
  have hF : 4*(n-2).factorial ≤ (n-1).factorial := by omega
  have hhR : 100*((n-2).factorial:ℝ) ≤ (n-1).factorial := by exact_mod_cast hh
  have hdelta := (discrepancy_of_gap hb hF hlo hhi).1
  have hpR : (p:ℝ) < 3000 := by exact_mod_cast hp3
  have hNR : (5000000:ℝ) ≤ (n-1).factorial := by exact_mod_cast hN
  have hlog : 1000 ≤ log (b:ℝ) := by
    by_contra! hl
    have hbl : 0 ≤ log (b:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤b))
    have hsm : (p:ℝ)*log b ≤ 3000*1000 := mul_le_mul hpR.le hl.le hbl (by norm_num)
    have hlg : (0.6:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
    have hbig : (5000000:ℝ)*0.6 ≤ ((n-1).factorial:ℝ)*log 2 := mul_le_mul hNR hlg (by norm_num) (by positivity)
    linarith only [hsm,hbig,hdelta]
  exact hfixed h1300 hp3 hb hlog hc (by linarith only [hhR]) hF hlo hhi

/- Modular witnesses remaining after the first hundred indices and the fixed-grid bound. -/
def TailCoverage1300 : Prop :=
  ∀ n p : ℕ, 101 ≤ n → p.Prime → n ≤ p → p < 1300 →
    ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (a n : ZMod q) ≠ 0 ∧ (a n : ZMod q)^((q-1)/p) ≠ 1

end OeisA113258.Direct
end

section
/- # The fixed 16-level grid at large integer base -/
open Real Finset LaurentTwoLog
namespace OeisA113258.Direct

/- Consequence of the fixed-grid parameter inequality. The logarithm of the
moving integer base is large enough to absorb the rounding in `K=2J`. -/
theorem fixed_log_of_parameters (H p b : ℕ) (hp : 1300 ≤ p) (hb : 3 ≤ b)
    (hv : 1000 ≤ log (b:ℝ)) (hcop : p.Coprime H)
    (hδ : 0 < (p:ℝ)*log b - H*log 2)
    (hpgrid :
      let L : ℕ := 16
      let J := halfColumns L (log b)
      let K := 2*J
      let R := L+J-1
      let B := radiusScale p H R L
      0<J ∧ 0<L ∧ 1<R ∧ 2*L ≤ p ∧ 0<B ∧
        (K:ℝ)*(7/8*(L:ℝ)-1)*log 5 >
          2*log ((K:ℝ)*L)+2+((K:ℝ)-1)*log B -
            2/(K:ℝ)*(∑ j ∈ range K, log (j.factorial:ℝ)) +
          (1/4-(K:ℝ)/(24*R))*L*((R:ℝ)*(6*log 2)+2*L*(6*log b))) :
    -1245*log b < log ((p:ℝ)*log b-H*log 2) := by
  let L : ℕ := 16
  let J := halfColumns L (log b)
  let K := 2*J
  let R := L+J-1
  let B := radiusScale p H R L
  let v := log (b:ℝ)
  let D := (p:ℝ)*v-(H:ℝ)*log 2
  obtain ⟨hJ,hL,hR,hS,hB,hpar⟩ := hpgrid
  change 0 < J at hJ
  change 0 < L at hL
  change 1 < R at hR
  change 2*L ≤ p at hS
  change 0 < B at hB
  have hp₀ : 0 < p := by omega
  have hpr : (0:ℝ) < p := by exact_mod_cast hp₀
  have hδ₀ : 0 < D := hδ
  have horder' : ((H:ℝ)/p)*log 2 ≤ log b := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hpr).mpr (by linarith)
  obtain ⟨col,hdet⟩ := direct_minor (H := H) (p := p) (b := b) hJ hL hp₀
    (by omega) hcop hS
  have hBdef : B = (p:ℝ)*gridRadius R (2*L) ((H:ℝ)/p) := by
    dsimp only [B,radiusScale,gridRadius]
    push_cast
    field_simp
  have hbound := five_excludes_small b H p K L R col (by omega) hp₀ (by dsimp [K]; omega)
    hL (by omega) horder' hdet B hB hBdef hpar
  have hD : log b-((H:ℝ)/p)*log 2 = D/p := by
    dsimp only [D,v]
    field_simp
  have hscaled : |log b-((H:ℝ)/p)*log 2| * ((L:ℝ)/2)*(2*L) ≤ D := by
    rw [hD,abs_of_nonneg (div_nonneg hδ₀.le hpr.le)]
    have hsquare : (L:ℝ)^2 ≤ p := by
      norm_num [L]
      exact_mod_cast (by omega : 256 ≤ p)
    have hle := mul_le_mul_of_nonneg_left hsquare hδ₀.le
    apply (le_of_mul_le_mul_right (a := (p:ℝ)) _ hpr)
    field_simp
    linarith only [hsquare,hle]
  have hlog := log_lt_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<5) _) (hbound.trans_le hscaled)
  rw [log_rpow (by norm_num)] at hlog
  have hv' : 1000 ≤ v := hv
  have hK : (K:ℝ) ≤ 96*v+2 := by
    have h := (columns_bounds L (by linarith only [hv'] : 0≤v)).2
    change (K:ℝ) ≤ 6*(16:ℝ)*v+2 at h
    linarith only [h]
  have hn : ((K*L:ℕ):ℝ) = (K:ℝ)*16 := by simp [L]
  rw [hn] at hlog
  have hKL : (K:ℝ)*16*log 5 ≤ 2490*v := by
    calc
      (K:ℝ)*16*log 5 ≤ ((96*v+2)*16)*1.62 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hK (by norm_num)) log_five_bounds.2.le
          (by linarith [log_five_bounds.1]) (by positivity)
      _ ≤ _ := by linarith only [hv']
  change -1245*v < log D
  linarith only [hlog,hKL]

end OeisA113258.Direct
end

section
/- A fixed 16-row grid excludes the entire high-exponent window once
the unknown base has logarithm at least 1000. -/
open Real Finset
namespace OeisA113258.Direct

private theorem DirectFixedParameters_fixed_inequality {p H v K R F B : ℝ}
    (hp : 1300 ≤ p) (hhi : p < 3000) (hv : 1000 ≤ v)
    (hK : 96*v ≤ K) (hR : 0<R) (hRK : R ≤ K/2+16)
    (hH : H*log 2 ≤ p*v) (hB : 0<B)
    (hBval : 2*B ≤ R*p + 32*H)
    (hfac : K*(K-1)*log K - 2*K*(K-1) ≤ 2*F) :
    K*(7/8*16-1)*log 5 >
      2*log (K*16)+2+(K-1)*log B-2/K*F+
      (1/4-K/(24*R))*16*(R*(6*log 2)+2*16*(6*v)) := by
  have hK0 : 0<K := by linarith
  have hp0 : 0<p := by linarith
  have hrmax : R ≤ 0.501*K := by linarith
  have hcor : 1/4-K/(24*R) ≤ 0.167 := by
    have hh : 0.083 ≤ K/(24*R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hlog2 : log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
  have hsum : R*(6*log 2) + 2*16*(6*v) ≤ 4.105*K := by
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hlog2)]
  have harg : 0 ≤ 16*(R*(6*log 2)+2*16*(6*v)) := by
    have : 0 < log 2 := by linarith [Real.log_two_gt_d9]
    positivity
  have hg : (1/4-K/(24*R))*16*(R*(6*log 2)+2*16*(6*v)) ≤ 10.97*K := by
    have h := mul_le_mul_of_nonneg_right hcor harg
    nlinarith only [h,hsum,hK0]
  have hH' : H ≤ 1.5*p*v := by
    by_cases hh : 0 ≤ H
    · nlinarith [mul_nonneg hh (sub_nonneg.mpr (le_of_lt (by linarith [Real.log_two_gt_d9] : 2/3<log 2)))]
    · have hpos : 0 ≤ p*v := mul_nonneg hp0.le (by linarith)
      linarith
  have hB' : B ≤ 0.501*K*p := by
    nlinarith only [mul_le_mul_of_nonneg_right hrmax hp0.le,
      mul_le_mul_of_nonneg_right hK hp0.le,hH',hBval,mul_pos hK0 hp0]
  have hlogB : log B ≤ log K+log p-0.499 := by
    have hh := log_le_log hB hB'
    rw [log_mul (by positivity) hp0.ne', log_mul (by norm_num) hK0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.501)]
  have hlogp : log p < 8.05 := by
    have hh := log_lt_log hp0 hhi
    have h3 := Real.log_lt_log (by norm_num : 0<(5:ℝ)^3) (by norm_num : (5:ℝ)^3<2^7)
    rw [log_pow,log_pow] at h3
    rw [show (3000:ℝ) = 3*(2*5)^3 by norm_num,log_mul (by norm_num) (by norm_num),
      log_pow,log_mul (by norm_num) (by norm_num)] at hh
    norm_num1 at h3 hh
    linarith [Real.log_three_lt_d9,Real.log_two_lt_d9]
  have hm : log 10000 < 10 := by
    rw [show (10000:ℝ) = (2*5)^4 by norm_num,log_pow, log_mul (by norm_num) (by norm_num)]
    norm_num1
    linarith [Real.log_two_lt_d9,log_five_bounds.2]
  have hr := Real.log_le_sub_one_of_pos (by linarith : 0<K/10000)
  rw [log_div hK0.ne' (by norm_num)] at hr
  have hOF : 2*log (K*16)+2 ≤ 0.02*K := by
    rw [log_mul hK0.ne' (by norm_num)]
    have h16 := log_le_log (by norm_num : (0:ℝ)<16) (by linarith : 16≤K)
    linarith
  have hFI : (K-1)*log K-2*(K-1) ≤ 2/K*F := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hK0).mpr (by linarith only [hfac])
  have ha : log B ≤ log K+7.551 := by linarith
  have hcoeff := mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ K-1)
  have h5 := mul_lt_mul_of_pos_right log_five_bounds.1 hK0
  nlinarith only [h5,hOF,hcoeff,hFI,hg,hK0]

theorem parameters_full (p H b : ℕ) (hp : 1300 ≤ p) (hhi : p < 3000)
    (hv : 1000 ≤ log (b:ℝ)) (horder : (H:ℝ)*log 2 ≤ p*log b) :
    let L : ℕ := 16
    let J := halfColumns L (log b)
    let K := 2*J
    let R := L+J-1
    let B := radiusScale p H R L
    0<J ∧ 0<L ∧ 1<R ∧ 2*L ≤ p ∧ 0<B ∧
    (K:ℝ)*(7/8*(L:ℝ)-1)*log 5 >
      2*log ((K:ℝ)*L)+2+((K:ℝ)-1)*log B -
      2/(K:ℝ)*(∑ j ∈ range K, log (j.factorial:ℝ)) +
      (1/4-(K:ℝ)/(24*R))*L*((R:ℝ)*(6*log 2)+2*L*(6*log b)) := by
  intro L J K R B
  have hp' : (1300:ℝ) ≤ p := by exact_mod_cast hp
  have hhi' : (p:ℝ)<3000 := by exact_mod_cast hhi
  have hl : (L:ℝ)=16 := by norm_num [L]
  have hK' : 6*(L:ℝ)*log b ≤ K := (columns_bounds L (by linarith : 0≤log b)).1
  have hK : 96*log (b:ℝ) ≤ K := by linarith only [hK',hl, (congrArg (fun x : ℝ => 6*x*log b) hl)]
  have hc : (K:ℝ) = 2*(J:ℝ) := by dsimp [K]; push_cast; rfl
  have hj : 0<J := by exact_mod_cast (by linarith : (0:ℝ)<J)
  have hr : 1<R := by dsimp [R,L]; omega
  have hr' : (1:ℝ)<R := by exact_mod_cast hr
  have hRcast : (R:ℝ) = (L:ℝ)+J-1 := by
    dsimp [R]; rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hBpos : 0<B := by
    dsimp only [B,radiusScale]
    exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (Nat.cast_nonneg _) (by linarith))) (by norm_num)
  refine ⟨hj,by decide,hr,by dsimp [L]; omega,hBpos,?_⟩
  have hf := Analysis.log_product_factorials_lower K (by dsimp [K]; omega)
  rw [Real.log_prod (fun j _ => by exact_mod_cast (Nat.factorial_pos j).ne')] at hf
  rw [hl]
  apply DirectFixedParameters_fixed_inequality (H := (H:ℝ)) hp' hhi' hv hK (by linarith) (by linarith) horder hBpos _ hf
  dsimp only [B,radiusScale]
  rw [hl]
  nlinarith [Nat.cast_nonneg (α:=ℝ) H]

end OeisA113258.Direct
end

section
open Real
namespace OeisA113258.Direct

/- The effective lower bound at fixed row height 16, for (1300 ≤ p < 3000)
and `log b ≥ 1000`. -/
theorem direct_fixed_log_bound (H p b : ℕ) (hp1300 : 1300 ≤ p) (hp3000 : p < 3000)
    (hb : 3 ≤ b) (hlog : 1000 ≤ Real.log (b:ℝ)) (hcop : p.Coprime H)
    (hpos : 0 < (p:ℝ)*Real.log b-H*Real.log 2) :
    -1245*Real.log b < Real.log ((p:ℝ)*Real.log b-H*Real.log 2) :=
  fixed_log_of_parameters H p b hp1300 hb hlog hcop hpos
    (parameters_full p H b hp1300 hp3000 hlog (by linarith))

/- The fixed-grid logarithm bound contradicts the gap inherited from two
successive factorial indices when at least 96 percent of the exponent remains. -/
theorem fixed_endpoint_contradiction {N F p b : ℕ} (hp1300 : 1300 ≤ p) (hp3000 : p < 3000)
    (hb : 3 ≤ b) (hlog : 1000 ≤ Real.log (b:ℝ)) (hcop : p.Coprime N)
    (hsize : 0.96*N ≤ (N:ℝ)-4*F)
    (hF : 4*F ≤ N) (hlo : (2:ℕ)^N < b^p) (hhi : b^p < 2^N+2^(4*F)) : False := by
  obtain ⟨hpos,hgap,hup⟩ := discrepancy_of_gap hb hF hlo hhi
  have hl := direct_fixed_log_bound N p b hp1300 hp3000 hb hlog hcop hpos
  have h2 : (0:ℝ) < log 2 := Real.log_pos (by norm_num)
  have h2b : log 2 ≤ log (b:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2≤b))
  have hbp : ((p:ℝ)-1)*log b ≤ (N:ℝ)*log 2 := by linarith only [hup,h2b]
  have hnum : 1245 < 0.96*((p:ℝ)-1) := by
    have h : (1300:ℝ) ≤ p := by exact_mod_cast hp1300
    linarith
  have hchain := calc
    1245*log b < (0.96*((p:ℝ)-1))*log b := mul_lt_mul_of_pos_right hnum (by linarith)
    _ = 0.96*(((p:ℝ)-1)*log b) := by ring
    _ ≤ 0.96*((N:ℝ)*log 2) := mul_le_mul_of_nonneg_left hbp (by norm_num)
    _ = (0.96*N)*log 2 := by ring
    _ ≤ ((N:ℝ)-4*F)*log 2 := mul_le_mul_of_nonneg_right hsize h2.le
  linarith only [hl,hgap,hchain]

end OeisA113258.Direct
end

section
namespace OeisA113258.Chain

open PackedCompute

/- A witness excludes the p-th power representation for term n. -/
def Witness (n p : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ p ∣ q-1 ∧ (seq n : ZMod q) ≠ 0 ∧
    (seq n : ZMod q)^((q-1)/p) ≠ 1

/- Correct recurrence state and proofs for all eligible rows through n. -/
end OeisA113258.Chain
end

section
namespace OeisA113258.Chain1300

open PackedCompute

abbrev Witness := Chain.Witness

/- Correct recurrence state and proofs for all eligible rows through n. -/
def Prefix (n m : ℕ) (last : State) : Prop :=
  state m n = last ∧
    ∀ k p : ℕ, 9 ≤ k → k ≤ n → p.Prime → k ≤ p → p < 6000 →
      (p < 1300 ∨ k ≤ 100) → Witness k p

/- The first hundred rows use the separately verified full-range witnesses.
The packed state is recomputed for the smaller modulus of the late checks. -/
theorem start {m : ℕ} {last : State} {rs : List ℕ}
    (hrun : checkpoint m last 0 (reduceState m (1, [])) rs = true)
    (hlen : rs.length = 100) : Prefix 100 m last := by
  have hst : reduceState m (1, []) = state m 0 := rfl
  rw [hst] at hrun
  obtain ⟨_,hend⟩ := checkpoint_sound hrun
  rw [Nat.zero_add, hlen] at hend
  refine ⟨hend, ?_⟩
  intro k p h9 h100 hp hkp h6 _
  exact Interval9To100.certificates_up_to_100 k p h9 h100 hp hkp h6

/- A segment may discard modulus factors once all its future checks are covered by the remainder. -/
theorem extend {n0 old newM : ℕ} {start last : State}
    {rs : List ℕ} {book : BookCheck.Book}
    (hpref : Prefix n0 old start) (hdiv : newM ∣ old)
    (hrun : checkpoint newM last n0 (reduceState newM start) rs = true)
    (hchecks : BookCheck.checked (n0+1) rs book = true)
    (hvalid : BookCheck.validBook newM book = true)
    (hcover : ∀ p : ℕ, p.Prime → max 9 (n0+1) ≤ p →
        p < (if n0 < 100 then 6000 else 1300) → p ∈ book.map Prod.fst) :
    Prefix (n0+rs.length) newM last := by
  obtain ⟨hst,hold⟩ := hpref
  rw [← hst, reduceState_correct hdiv] at hrun
  obtain ⟨hr, hlast⟩ := checkpoint_sound hrun
  refine ⟨hlast, ?_⟩
  intro k p h9 hlen hprime hkp h6 h3
  by_cases hprevious : k ≤ n0
  · exact hold k p h9 hprevious hprime hkp h6 h3
  · have hstart : n0+1 ≤ k := by omega
    have hend : k < (n0+1)+rs.length := by omega
    have hmax : max 9 (n0+1) ≤ p := by omega
    have hbound : p < (if n0 < 100 then 6000 else 1300) := by
      split <;> omega
    have hres : ∀ i : Fin rs.length, seq ((n0+1)+i.val) % newM = rs[i.val] := by
      intro i
      have h := replay_sound hr i
      have hh : rs[i] = rs[i.val] := by cases i; rfl
      rw [Nat.add_right_comm n0 1 i.val]
      exact h.trans hh
    exact BookCheck.witness_of_checked power_eq hchecks hvalid hres
      (hcover p hprime hmax hbound) hstart hend h9 hkp

/- Beyond row 1299 the analytic domain is empty since then n ≤ p < 1300. -/
theorem finish {m : ℕ} {s : State} (h : Prefix 1299 m s) :
    ∀ n p : ℕ, 9 ≤ n → p.Prime → n ≤ p → p < 6000 →
      (p < 1300 ∨ n ≤ 100) → Witness n p := by
  intro n p hn hp hnp h6 h3
  exact h.2 n p hn (by omega) hp hnp h6 h3

end OeisA113258.Chain1300
end

section
/- Unconditional sharper cutoff and the reduction to the remaining modular certificates. -/
namespace OeisA113258.Direct

/- Above index 100, every hypothetical prime exponent is below 1300. -/
theorem exponent_cutoff_1300 {n p b : ℕ} (hn : 101 ≤ n) (hp : p.Prime)
    (hab : a n = b^p) : p < 1300 :=
  cutoff_1300_of_endpoint exponent_cutoff (by intro N F p b; exact @fixed_endpoint_contradiction N F p b) hn hp hab

/- Every term from index 1300 onward is unconditionally free of nontrivial powers. -/
theorem no_perfect_power_of_tail1300 (hc : TailCoverage1300) :
    ¬ (∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b^e) := by
  rintro ⟨n,hn,b,_,e,he,hab⟩
  by_cases hs : n ≤ 100
  · exact no_perfect_power_through_100 hn hs he hab
  let p := e.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : e ≠ 1)
  have hdiv : p ∣ e := Nat.minFac_dvd e
  have hnp := exponent_factors_ge_index hn hp hdiv he hab
  obtain ⟨j,hj⟩ := hdiv
  have hpow : a n = (b^j)^p := by rw [hab,hj,← pow_mul,Nat.mul_comm p j]
  have h101 : 101 ≤ n := by omega
  have h1300 := exponent_cutoff_1300 h101 hp hpow
  obtain ⟨q,hq,hd,hz,hw⟩ := hc n p h101 hp hnp h1300
  exact exclude_power_by_witness hq hd hz hw _ hpow

/- Kernel replay of the final packed numerical prefix completes the exact upstream claim. -/
theorem no_perfect_power_of_prefix1300 {m : ℕ} {s : PackedCompute.State}
    (h : Chain1300.Prefix 1299 m s) : ¬ (∃ n > 4, ∃ b > 1, ∃ e > 1, a n = b ^ e) := by
  apply no_perfect_power_of_tail1300
  intro n p hn hp hnp hp13
  exact Chain1300.finish h n p (by omega) hp hnp (by omega) (Or.inl hp13)

end OeisA113258.Direct
end


section
namespace OeisA113258.ChainVerify
open PackedCompute BookCheck

def m0 : TimedBook := [(101,[(607,100)]),(103,[(619,100)]),(107,[(643,100)]),(109,[(1091,100)]),(113,[(227,100),(1583,100)]),(127,[(509,100)]),(131,[(263,100)]),(137,[(823,100)]),(139,[(557,100)]),(149,[(1193,100)]),(151,[(907,150)]),(157,[(1571,150)]),(163,[(653,150)]),(167,[(2339,150),(5011,100)]),(173,[(347,150),(1039,100)]),(179,[(359,150)]),(181,[(1087,150)]),(191,[(383,150),(2293,100)]),(193,[(773,150),(1931,100)]),(197,[(3547,150)]),(199,[(797,150)]),(211,[(2111,200),(4643,150)]),(223,[(2677,200)]),(227,[(5449,200)]),(229,[(2749,200)]),(233,[(467,200),(1399,100)]),(239,[(479,200)]),(241,[(1447,239)]),(251,[(503,239),(4519,200)]),(257,[(1543,239)]),(263,[(1579,239)]),(269,[(2153,239),(3229,150)]),(271,[(1627,239),(2711,239)]),(277,[(1109,272)]),(281,[(563,272),(3373,150)]),(283,[(1699,272)]),(293,[(587,272),(1759,239)]),(307,[(1229,301),(5527,100)]),(311,[(1867,301),(3733,200)]),(313,[(1879,301)])]
def m1 : TimedBook := [(317,[(8243,301)]),(331,[(1987,327),(5297,100)]),(337,[(3371,327),(5393,200)]),(347,[(2083,327),(2777,239)]),(349,[(3491,327),(8377,327)]),(353,[(4943,351),(14827,272)]),(359,[(719,351),(10771,200)]),(367,[(2203,351)]),(373,[(1493,351)]),(379,[(4549,373)]),(383,[(4597,373)]),(389,[(9337,373)]),(397,[(2383,394),(6353,351)]),(401,[(3209,394)]),(409,[(1637,394),(4091,272)]),(419,[(839,414),(5867,351)]),(421,[(4211,414)]),(431,[(863,414),(3449,414)]),(433,[(1733,414),(5197,394)]),(439,[(4391,433),(13171,414)]),(443,[(887,433),(2659,301)]),(449,[(3593,433),(6287,373)]),(457,[(13711,451),(16453,373)]),(461,[(2767,451),(9221,351)]),(463,[(5557,451),(11113,373)]),(467,[(2803,451)]),(479,[(3833,468),(5749,373)]),(487,[(1949,485),(4871,150)]),(491,[(983,485)]),(499,[(1997,485),(10979,327)]),(503,[(3019,501)]),(509,[(1019,501),(4073,394)]),(521,[(16673,516)]),(523,[(5231,516)]),(541,[(9739,531)]),(547,[(5471,546)]),(557,[(3343,546),(4457,485)]),(563,[(7883,560),(11261,150)]),(569,[(6829,560),(10243,546)]),(571,[(5711,560),(9137,150)])]
def m2 : TimedBook := [(577,[(2309,574),(3463,373)]),(587,[(8219,574)]),(593,[(1187,587)]),(599,[(4793,587)]),(601,[(3607,600),(6011,451)]),(607,[(3643,600),(18211,485)]),(613,[(6131,600)]),(617,[(4937,613),(23447,560)]),(619,[(2477,613)]),(631,[(6311,626)]),(641,[(1283,638),(3847,516)]),(643,[(7717,638),(10289,150)]),(647,[(9059,638),(12941,546)]),(653,[(1307,650),(3919,516)]),(659,[(1319,650),(5273,638)]),(661,[(3967,650),(7933,239)]),(673,[(2693,662),(24229,574)]),(677,[(5417,674),(9479,560)]),(683,[(1367,674),(4099,546)]),(691,[(6911,685),(8293,200)]),(701,[(12619,696),(21031,100)]),(709,[(2837,707),(12763,272)]),(719,[(1439,718)]),(727,[(2909,718),(4363,516)]),(733,[(7331,729),(16127,327)]),(739,[(2957,729),(17737,200)]),(743,[(1487,739),(19319,516)]),(751,[(4507,749)]),(757,[(12113,749)]),(761,[(1523,759),(4567,200)]),(769,[(7691,759)]),(773,[(4639,769),(9277,100),(15461,451)]),(787,[(4723,779)]),(797,[(4783,789),(11159,546)]),(809,[(1619,799)]),(811,[(8111,809),(9733,739)]),(821,[(6569,818),(14779,100)]),(823,[(8231,818),(19753,433)]),(827,[(11579,818),(14887,809)]),(829,[(8291,827),(9949,587)])]
def m3 : TimedBook := [(839,[(10069,836),(25171,809)]),(853,[(3413,845)]),(857,[(6857,854)]),(859,[(18899,854),(25771,301)]),(863,[(5179,854),(10357,818)]),(877,[(14033,872)]),(881,[(15859,872),(22907,818)]),(883,[(3533,881)]),(887,[(5323,881)]),(907,[(5443,906),(27211,301)]),(911,[(1823,906),(23687,150)]),(919,[(3677,914),(20219,351)]),(929,[(7433,922),(11149,696)]),(937,[(5623,930),(9371,872)]),(941,[(5647,938),(7529,239)]),(947,[(5683,946)]),(953,[(1907,946),(11437,718)]),(967,[(15473,962),(23209,779)]),(971,[(5827,970),(19421,638)]),(977,[(7817,970),(13679,100)]),(983,[(13763,978)]),(991,[(17839,986),(21803,818)]),(997,[(3989,994),(23929,239)]),(1009,[(10091,1002)]),(1013,[(2027,1009)]),(1019,[(2039,1016),(32609,930)]),(1021,[(10211,1016),(12253,100)]),(1031,[(2063,1030)]),(1033,[(4133,1030),(6199,946)]),(1039,[(4157,1037)]),(1049,[(2099,1044)]),(1051,[(12613,1044),(18919,485)]),(1061,[(6367,1058),(21221,574)]),(1063,[(4253,1058)]),(1069,[(10691,1065),(12829,516)]),(1087,[(4349,1086),(17393,468)]),(1091,[(6547,1086)]),(1093,[(4373,1086),(17489,946)]),(1097,[(15359,1093),(32911,749)]),(1103,[(2207,1100),(6619,587)])]
def m4 : TimedBook := [(1109,[(13309,1107)]),(1117,[(6703,1114)]),(1123,[(4493,1121),(13477,531)]),(1129,[(4517,1128)]),(1151,[(6907,1148),(9209,516)]),(1153,[(25367,1148),(27673,200)]),(1163,[(37217,1160),(48847,1016)]),(1171,[(7027,1166),(25763,994)]),(1181,[(14173,1178)]),(1187,[(9497,1184),(16619,150)]),(1193,[(7159,1190),(16703,1023)]),(1201,[(7207,1196),(12011,872)]),(1213,[(14557,1208)]),(1217,[(29209,1214)]),(1223,[(2447,1220),(17123,1196)]),(1229,[(2459,1226)]),(1231,[(19697,1226)]),(1237,[(19793,1232),(44533,239)]),(1249,[(12491,1244),(22483,759)]),(1259,[(17627,1256)]),(1277,[(25541,1274)]),(1279,[(12791,1274),(15349,200)]),(1283,[(7699,1280)]),(1289,[(2579,1286),(10313,1079)]),(1291,[(12911,1286),(15493,501)]),(1297,[(5189,1292),(20753,685)])]
def masterBook : TimedBook := m0 ++ m1 ++ m2 ++ m3 ++ m4

def bookModulusTimed (tb : TimedBook) : Nat :=
  listProdAcc 1 (tb.flatMap fun e => e.2.map Prod.fst)

theorem bookModulusTimed_eq (tb : TimedBook) : bookModulusTimed tb = bookModulus (toBook tb) := by
  simp [bookModulusTimed, bookModulus, toBook, List.flatMap_map]

def runSeg : TimedBook → Nat → State → List Nat → Option (TimedBook × Nat × State)
  | tb, n0, s, [] => some (tb, n0, s)
  | tb, n0, s, k :: ks =>
    match pruneBook tb n0 with
    | [] => none
    | e :: es =>
      let tb' := e :: es
      match bookModulusTimed tb' with
      | 0 => none
      | m + 1 =>
        match reduceStateStrict (m + 1) s with
        | (f0, xs0) =>
          match runRowsTimed tb' (m + 1) k n0 (f0, xs0) with
          | none => none
          | some s' => runSeg tb' (Nat.add n0 k) s' ks

def SegInv (tb : TimedBook) (n0 : Nat) (s : State) : Prop :=
  100 ≤ n0 ∧
  Chain1300.Prefix n0 (bookModulus (toBook tb)) s ∧
  validBookNoMod (toBook tb) = true ∧
  (∀ p : ℕ, p.Prime → n0 + 1 ≤ p → p < 1300 → p ∈ (toBook tb).map Prod.fst)

theorem runSeg_sound {tb tb' : TimedBook} {n0 n0' : Nat} {s s' : State} {ks : List Nat}
    (hinv : SegInv tb n0 s)
    (hrun : runSeg tb n0 s ks = some (tb', n0', s')) :
    SegInv tb' n0' s' := by
  induction ks generalizing tb n0 s with
  | nil =>
    simp only [runSeg, Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl, rfl⟩ := hrun
    exact hinv
  | cons k ks ih =>
    obtain ⟨hn, hpref, hval, hcov⟩ := hinv
    simp only [runSeg] at hrun
    cases hpr : pruneBook tb n0 with
    | nil => rw [hpr] at hrun; cases hrun
    | cons e es =>
      rw [hpr] at hrun
      dsimp only at hrun
      set tb1 : TimedBook := e :: es
      have htb_eq : tb1 = pruneBook tb n0 := hpr.symm
      cases hm : bookModulusTimed tb1 with
      | zero => rw [hm] at hrun; cases hrun
      | succ m =>
        rw [hm] at hrun
        dsimp only at hrun
        have hm_eq : m + 1 = bookModulus (toBook tb1) := by rw [← hm, bookModulusTimed_eq]
        have hd : m + 1 ∣ bookModulus (toBook tb) := by
          rw [hm_eq, htb_eq]; exact bookModulus_prune_dvd n0 hval
        have hst : reduceStateStrict (m + 1) s = state (m + 1) n0 := by
          rw [reduceStateStrict_eq, ← hpref.1, reduceState_correct hd]
        simp only [Prod.mk.eta] at hrun
        cases hrr : runRowsTimed tb1 (m + 1) k n0 (reduceStateStrict (m + 1) s) with
        | none => rw [hrr] at hrun; cases hrun
        | some s1 =>
          rw [hrr] at hrun
          rw [hst, runRowsTimed_eq] at hrr
          have hvalb : validBookNoMod (toBook tb1) = true := by
            rw [htb_eq]; exact validBookNoMod_prune n0 hval
          have hcovb : ∀ p : ℕ, p.Prime → n0 + 1 ≤ p → p < 1300 → p ∈ (toBook tb1).map Prod.fst :=
            fun p hp hlo hhi => by rw [htb_eq]; exact mem_prune_keys (hcov p hp hlo hhi) hlo
          obtain ⟨hst', hwit⟩ := runRows_sound (toBook tb1) (m + 1)
            (hm_eq ▸ validBook_of_noMod hvalb) k n0 s1 hrr
          have hpref' : Chain1300.Prefix (n0 + k) (bookModulus (toBook tb1)) s1 := by
            rw [← hm_eq]
            refine ⟨hst', fun j p h9 hj hp hjp h6 h3 => ?_⟩
            by_cases hprev : j ≤ n0
            · exact hpref.2 j p h9 hprev hp hjp h6 h3
            · have hp13 : p < 1300 := h3.resolve_right (by omega)
              exact hwit j p (by omega) hj h9 hjp (hcovb p hp (by omega) hp13)
          exact ih ⟨by omega, hpref', hvalb, fun p hp hlo hhi => hcovb p hp (by omega) hhi⟩ hrun

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validMaster : validBookNoMod (toBook masterBook) = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem keysMaster : (toBook masterBook).map Prod.fst = gcdPrimeKeys 101 1300 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg0 :
    {r : State // advance (bookModulusTimed masterBook) 100 0 (1 % (bookModulusTimed masterBook), []) = r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg1 : {r : TimedBook × Nat × State // runSeg masterBook 100 seg0.val [50] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg2 : {r : TimedBook × Nat × State // runSeg seg1.val.1 seg1.val.2.1 seg1.val.2.2 [50] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg3 : {r : TimedBook × Nat × State // runSeg seg2.val.1 seg2.val.2.1 seg2.val.2.2 [39] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg4 : {r : TimedBook × Nat × State // runSeg seg3.val.1 seg3.val.2.1 seg3.val.2.2 [33] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg5 : {r : TimedBook × Nat × State // runSeg seg4.val.1 seg4.val.2.1 seg4.val.2.2 [29] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg6 : {r : TimedBook × Nat × State // runSeg seg5.val.1 seg5.val.2.1 seg5.val.2.2 [26] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg7 : {r : TimedBook × Nat × State // runSeg seg6.val.1 seg6.val.2.1 seg6.val.2.2 [24, 22] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg8 : {r : TimedBook × Nat × State // runSeg seg7.val.1 seg7.val.2.1 seg7.val.2.2 [21, 20] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg9 : {r : TimedBook × Nat × State // runSeg seg8.val.1 seg8.val.2.1 seg8.val.2.2 [19, 18] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg10 : {r : TimedBook × Nat × State // runSeg seg9.val.1 seg9.val.2.1 seg9.val.2.2 [17, 17] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg11 : {r : TimedBook × Nat × State // runSeg seg10.val.1 seg10.val.2.1 seg10.val.2.2 [16, 15] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg12 : {r : TimedBook × Nat × State // runSeg seg11.val.1 seg11.val.2.1 seg11.val.2.2 [15, 15] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg13 : {r : TimedBook × Nat × State // runSeg seg12.val.1 seg12.val.2.1 seg12.val.2.2 [14, 14] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg14 : {r : TimedBook × Nat × State // runSeg seg13.val.1 seg13.val.2.1 seg13.val.2.2 [13, 13, 13] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg15 : {r : TimedBook × Nat × State // runSeg seg14.val.1 seg14.val.2.1 seg14.val.2.2 [13, 12, 12] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg16 : {r : TimedBook × Nat × State // runSeg seg15.val.1 seg15.val.2.1 seg15.val.2.2 [12, 12, 11] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg17 : {r : TimedBook × Nat × State // runSeg seg16.val.1 seg16.val.2.1 seg16.val.2.2 [11, 11, 11] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg18 : {r : TimedBook × Nat × State // runSeg seg17.val.1 seg17.val.2.1 seg17.val.2.2 [11, 10, 10, 10] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg19 : {r : TimedBook × Nat × State // runSeg seg18.val.1 seg18.val.2.1 seg18.val.2.2 [10, 10, 10, 10] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg20 : {r : TimedBook × Nat × State // runSeg seg19.val.1 seg19.val.2.1 seg19.val.2.2 [10, 9, 9, 9] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg21 : {r : TimedBook × Nat × State // runSeg seg20.val.1 seg20.val.2.1 seg20.val.2.2 [9, 9, 9, 9] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg22 : {r : TimedBook × Nat × State // runSeg seg21.val.1 seg21.val.2.1 seg21.val.2.2 [9, 9, 8, 8] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg23 : {r : TimedBook × Nat × State // runSeg seg22.val.1 seg22.val.2.1 seg22.val.2.2 [8, 8, 8, 8] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg24 : {r : TimedBook × Nat × State // runSeg seg23.val.1 seg23.val.2.1 seg23.val.2.2 [8, 8, 8, 8] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg25 : {r : TimedBook × Nat × State // runSeg seg24.val.1 seg24.val.2.1 seg24.val.2.2 [8, 8, 8, 8, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg26 : {r : TimedBook × Nat × State // runSeg seg25.val.1 seg25.val.2.1 seg25.val.2.2 [7, 7, 7, 7, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg27 : {r : TimedBook × Nat × State // runSeg seg26.val.1 seg26.val.2.1 seg26.val.2.2 [7, 7, 7, 7, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg28 : {r : TimedBook × Nat × State // runSeg seg27.val.1 seg27.val.2.1 seg27.val.2.2 [7, 7, 7, 7, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg29 : {r : TimedBook × Nat × State // runSeg seg28.val.1 seg28.val.2.1 seg28.val.2.2 [7, 7, 7, 7, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg30 : {r : TimedBook × Nat × State // runSeg seg29.val.1 seg29.val.2.1 seg29.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg31 : {r : TimedBook × Nat × State // runSeg seg30.val.1 seg30.val.2.1 seg30.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg32 : {r : TimedBook × Nat × State // runSeg seg31.val.1 seg31.val.2.1 seg31.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg33 : {r : TimedBook × Nat × State // runSeg seg32.val.1 seg32.val.2.1 seg32.val.2.2 [6, 6, 6, 6, 6] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
noncomputable def seg34 : {r : TimedBook × Nat × State // runSeg seg33.val.1 seg33.val.2.1 seg33.val.2.2 [6, 6, 6, 6, 7] = some r} := by
  refine ⟨?v, ?p⟩
  case p => conv => lhs; reduce; rfl

private theorem inv0_aux {m : Nat} {s : State} (hm : m = bookModulus (toBook masterBook))
    (hs : advance m 100 0 (1 % m, []) = s) : SegInv masterBook 100 s := by
  subst hm
  have ha := advance_eq (bookModulus (toBook masterBook)) 100 0
  change advance _ 100 0 (1 % _, []) = _ at ha
  rw [Nat.zero_add] at ha
  refine ⟨le_refl 100, ⟨ha.symm.trans hs, fun k p h9 h100 hp hkp h6 _ =>
    Interval9To100.certificates_up_to_100 k p h9 h100 hp hkp h6⟩, validMaster, fun p hp hlo hhi => ?_⟩
  rw [keysMaster, gcdPrimeKeys_eq, mem_primeKeys]
  exact ⟨hlo, hhi, hp⟩

theorem inv0 : SegInv masterBook 100 seg0.val :=
  inv0_aux (bookModulusTimed_eq masterBook) seg0.property

theorem inv_all : SegInv seg34.val.1 seg34.val.2.1 seg34.val.2.2 := by
  have h := inv0
  have h := runSeg_sound h seg1.property
  have h := runSeg_sound h seg2.property
  have h := runSeg_sound h seg3.property
  have h := runSeg_sound h seg4.property
  have h := runSeg_sound h seg5.property
  have h := runSeg_sound h seg6.property
  have h := runSeg_sound h seg7.property
  have h := runSeg_sound h seg8.property
  have h := runSeg_sound h seg9.property
  have h := runSeg_sound h seg10.property
  have h := runSeg_sound h seg11.property
  have h := runSeg_sound h seg12.property
  have h := runSeg_sound h seg13.property
  have h := runSeg_sound h seg14.property
  have h := runSeg_sound h seg15.property
  have h := runSeg_sound h seg16.property
  have h := runSeg_sound h seg17.property
  have h := runSeg_sound h seg18.property
  have h := runSeg_sound h seg19.property
  have h := runSeg_sound h seg20.property
  have h := runSeg_sound h seg21.property
  have h := runSeg_sound h seg22.property
  have h := runSeg_sound h seg23.property
  have h := runSeg_sound h seg24.property
  have h := runSeg_sound h seg25.property
  have h := runSeg_sound h seg26.property
  have h := runSeg_sound h seg27.property
  have h := runSeg_sound h seg28.property
  have h := runSeg_sound h seg29.property
  have h := runSeg_sound h seg30.property
  have h := runSeg_sound h seg31.property
  have h := runSeg_sound h seg32.property
  have h := runSeg_sound h seg33.property
  exact runSeg_sound h seg34.property

theorem seg_end_n : seg34.val.2.1 = 1299 := rfl

theorem exists_prefix1300 : ∃ m s', Chain1300.Prefix 1299 m s' :=
  ⟨bookModulus (toBook seg34.val.1), seg34.val.2.2,
    Eq.mp (congrArg (fun n => Chain1300.Prefix n (bookModulus (toBook seg34.val.1)) seg34.val.2.2) seg_end_n) inv_all.2.1⟩

end OeisA113258.ChainVerify
end

theorem OMA.disproof : ¬ (type_of% @OeisA113258.conjecture) := by
  obtain ⟨_, _, h⟩ := OeisA113258.ChainVerify.exists_prefix1300
  exact OeisA113258.Direct.no_perfect_power_of_prefix1300 h
