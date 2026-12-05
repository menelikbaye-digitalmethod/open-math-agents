import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A second-order endpoint prime-gap criterion for Melfi prime pairs

An eventual bound 6*g*(g-2) ≤ p, where g is a consecutive prime gap, suffices
for the parent dyadic prime-pair construction. The leading square-root constant
is still 1/sqrt(6); the subtractive term weakens the sufficient hypothesis.
The independent arithmetic input selects unbounded scales X=4^j and even K
with 6K²+6K+2 ≤ X ≤ 6K(K+2). At each even cut x≤X above the gap threshold,
parity and the analytic bound force the next prime to be within K-1 units.
Cuts X and X-2K-2 give offsets b≤K-1, K+3≤a≤2K+1 and a+b≤3K.
Thus b+3<a and a(a+b)≤6K²+3K<X, exactly the parent criterion.

Melfi's construction: G. Melfi, J. Number Theory 147 (2015), 508–514.
Parent reduction and divisor proof: @biondadave. Existing coefficient 2/5 route:
@KoaOkano. Research and formalization: @parton69 with ChatGPT, 30 November 2026.
-/

-- Credit: @parton69
namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3

open Finset

/-- An eventual endpoint gap bound with a second-order improvement. This is open. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → M ≤ p → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → 6 * (q-p) * (q-p-2) ≤ p

/-- An unbounded family of dyadic scales with an even rounding parameter. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ j K : ℕ, B ≤ j ∧ Even K ∧
    6 * K^2 + 6*K + 2 ≤ 4^j ∧ 4^j ≤ 6*K*(K+2)

/-- The selected scales turn the gap bound into a short interval containing a prime. -/
lemma primeAfterEvenCut {M X K x : ℕ}
    (base : ∃ p, p.Prime ∧ max M 3 ≤ p ∧ p ≤ x)
    (cap : x ≤ X) (xeven : Even x) (keven : Even K)
    (upper : X ≤ 6*K*(K+2))
    (gaps : ∀ p q : ℕ, p.Prime → q.Prime → M ≤ p → p < q →
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → 6 * (q-p) * (q-p-2) ≤ p) :
    ∃ q : ℕ, q.Prime ∧ x < q ∧ q-x ≤ K-1 := by
  classical
  obtain ⟨b, pb, Mb, bx⟩ := base
  let L := (range (x+1)).filter Nat.Prime
  have hb : b ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega), pb⟩
  let p := L.max' ⟨b, hb⟩
  have pmem : p ∈ L := L.max'_mem _
  obtain ⟨prange, pp⟩ := mem_filter.mp pmem
  have px : p ≤ x := by have := mem_range.mp prange; omega
  have bp : b ≤ p := L.le_max' b hb
  have somePrime : ∃ q : ℕ, x < q ∧ q.Prime := by
    obtain ⟨q, hq, qp⟩ := Nat.exists_infinite_primes (x+1)
    exact ⟨q, by omega, qp⟩
  let q := Nat.find somePrime
  obtain ⟨xq, qp⟩ := Nat.find_spec somePrime
  change x < q at xq
  change q.Prime at qp
  have consecutive : ∀ r : ℕ, p < r → r < q → ¬ r.Prime := by
    intro r left right prime
    by_cases rx : r ≤ x
    · have mem : r ∈ L := mem_filter.mpr ⟨mem_range.mpr (by omega), prime⟩
      exact (L.le_max' r mem).not_gt left
    · have first : q ≤ r := Nat.find_min' somePrime ⟨by omega, prime⟩
      omega
  have estimate := gaps p q pp qp (by omega) (px.trans_lt xq) consecutive
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := qp.odd_of_ne_two (by omega)
  obtain ⟨w, hw⟩ := keven
  obtain ⟨z, hz⟩ := xeven
  have pX : p < X := by omega
  have gap_lt : q-p < K+2 := by
    by_contra! h
    have hs : (K+2)*K ≤ (q-p)*(q-p-2) :=
      Nat.mul_le_mul h (by omega)
    nlinarith
  exact ⟨q, qp, xq, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1.H2 := by
  intro hgap hscales N
  obtain ⟨M, gaps⟩ := hgap
  obtain ⟨z, hz, zp⟩ := Nat.exists_infinite_primes (max M 3)
  obtain ⟨j, K, hj, keven, low, high⟩ := hscales (max (N+2) (z+4))
  have hj2 : 2 ≤ j := by omega
  let T := 2^j
  let X := 4^j
  change 6*K^2+6*K+2 ≤ X at low
  change X ≤ 6*K*(K+2) at high
  have xeq : X = T^2 := by
    dsimp [X, T]
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    omega
  have jT : j < T := Nat.lt_two_pow_self
  have Tk : K ≤ T := by
    have hsq : K^2 ≤ T^2 := by rw [← xeq]; nlinarith
    by_contra! h
    have hs : T^2 < K^2 := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
    omega
  have hzT : z+2 ≤ T := by omega
  have room : z + 2*K+2 ≤ X := by
    rw [xeq]
    have hp : 3*T ≤ T*T := Nat.mul_le_mul_right T (by omega : 3 ≤ T)
    nlinarith
  have xeven : Even X := by
    refine ⟨2 * 4^(j-1), ?_⟩
    calc X = 4^(j-1)*4 := by
           dsimp [X]
           rw [← pow_succ]
           congr 1
           omega
         _ = _ := by ring
  let Y := X-(2*K+2)
  have Yeven : Even Y := by
    obtain ⟨u, hu⟩ := xeven
    refine ⟨u-K-1, ?_⟩
    dsimp [Y]
    omega
  obtain ⟨q, qp, xq, qclose⟩ :=
    primeAfterEvenCut ⟨z, zp, hz, by omega⟩ le_rfl xeven keven high gaps
  obtain ⟨p, pp, yp, pclose⟩ :=
    primeAfterEvenCut ⟨z, zp, hz, show z ≤ Y by dsimp [Y]; omega⟩
      (Nat.sub_le _ _) Yeven keven high gaps
  let a := X-p
  let b := q-X
  have sep : b+3 < a := by dsimp [a,b,Y] at *; omega
  have ap : a ≤ 2*K+1 := by dsimp [a,Y] at *; omega
  have abp : a+b ≤ 3*K := by dsimp [a,b,Y] at *; omega
  have size : a*(a+b) < X := by
    have product := Nat.mul_le_mul ap abp
    change 6*K^2+6*K+2 ≤ X at low
    nlinarith
  have poweq : 2^(2*j-2+2) = X := by
    rw [show 2*j-2+2=2*j by omega]
    dsimp [X]
    rw [show (4:ℕ)=2^2 by norm_num, ← pow_mul]
  refine ⟨2*j-2, a, b, by omega, sep, ?_, ?_, ?_⟩
  · rwa [poweq]
  · rw [poweq]
    have eq : X-a=p := by dsimp [a,Y] at *; omega
    rwa [eq]
  · rw [poweq]
    have eq : X+b=q := by dsimp [b]; omega
    rwa [eq]

lemma six_sqrt_bounds (x : ℕ) :
    6 * (Nat.sqrt (x / 6)) ^ 2 ≤ x ∧
      x < 6 * (Nat.sqrt (x / 6) + 1) ^ 2 := by
  have hlo := Nat.sqrt_le (x / 6)
  have hhi := Nat.lt_succ_sqrt (x / 6)
  have hmod := Nat.mod_lt x (by decide : 0 < 6)
  have hsplit := Nat.mod_add_div x 6
  constructor
  · calc
      6 * (Nat.sqrt (x / 6)) ^ 2 = 6 * (Nat.sqrt (x / 6) * Nat.sqrt (x / 6)) := by ring
      _ ≤ 6 * (x / 6) := Nat.mul_le_mul_left 6 hlo
      _ ≤ x := by simpa only [Nat.mul_comm] using Nat.div_mul_le_self x 6
  · nlinarith

/-- Purely arithmetic endpoint input, with no hypothesis about primes. -/
theorem unbounded_odd_dyadic_scales :
    ∀ B : ℕ, ∃ j K : ℕ,
      B ≤ j ∧ Odd K ∧ 6 * K ^ 2 ≤ 4 ^ j ∧ 4 ^ j < 6 * (K + 1) ^ 2 := by
  intro B
  classical
  let K : ℕ → ℕ := fun j => Nat.sqrt (4 ^ j / 6)
  have bounds (j : ℕ) : 6 * (K j) ^ 2 ≤ 4 ^ j ∧
      4 ^ j < 6 * (K j + 1) ^ 2 := six_sqrt_bounds (4 ^ j)
  by_contra none
  have even_late (j : ℕ) (hj : B ≤ j) : Even (K j) := by
    rcases Nat.even_or_odd (K j) with he | ho
    · exact he
    · exact (none ⟨j, K j, hj, ho, (bounds j).1, (bounds j).2⟩).elim
  have double (j : ℕ) (hj : B ≤ j) : K (j + 1) = 2 * K j := by
    obtain ⟨hlo, hhi⟩ := bounds j
    obtain ⟨hnlo, hnhi⟩ := bounds (j + 1)
    rw [pow_succ 4 j] at hnlo hnhi
    have lower : 2 * K j ≤ K (j + 1) := by
      by_contra! h
      have hs := Nat.pow_le_pow_left (show K (j + 1) + 1 ≤ 2 * K j by omega) 2
      nlinarith
    have upper : K (j + 1) < 2 * K j + 2 := by
      by_contra! h
      have hs := Nat.pow_le_pow_left h 2
      nlinarith
    obtain ⟨r, hr⟩ := even_late (j + 1) (by omega)
    omega
  have growth (t : ℕ) : K (B + t) = 2 ^ t * K B := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show B + (t + 1) = (B + t) + 1 by omega, double (B + t) (by omega), ih]
      rw [pow_succ]
      ring
  have strict : 6 * (K B) ^ 2 < 4 ^ B := by
    have hle := (bounds B).1
    have hne : 6 * (K B) ^ 2 ≠ 4 ^ B := by
      intro heq
      have h := congrArg (fun n : ℕ => n % 3) heq
      norm_num [Nat.mul_mod, Nat.pow_mod] at h
    omega
  let t := 12 * K B + 6
  let L := 2 ^ t
  have hL : 12 * K B + 6 < L := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hfour : 4 ^ t = L ^ 2 := by
    dsimp [L]
    calc
      4 ^ t = ((2 : ℕ) ^ 2) ^ t := by norm_num
      _ = (2 ^ t) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul]
  have htop := (bounds (B + t)).2
  rw [pow_add, growth, hfour] at htop
  change 4 ^ B * L ^ 2 < 6 * (L * K B + 1) ^ 2 at htop
  have hdefect := Nat.mul_le_mul_right (L ^ 2)
    (show 6 * (K B) ^ 2 + 1 ≤ 4 ^ B by omega)
  have hlarge := Nat.mul_le_mul_left L (show 12 * K B + 6 ≤ L by omega)
  nlinarith



lemma six_sqrt_unique {x k : ℕ}
    (low : 6*k^2 ≤ x) (high : x < 6*(k+1)^2) :
    k = Nat.sqrt (x/6) := by
  obtain ⟨hl, hh⟩ := six_sqrt_bounds x
  apply Nat.le_antisymm
  · by_contra! h
    have hs := Nat.pow_le_pow_left (show Nat.sqrt (x/6)+1 ≤ k by omega) 2
    nlinarith
  · by_contra! h
    have hs := Nat.pow_le_pow_left (show k+1 ≤ Nat.sqrt (x/6) by omega) 2
    nlinarith

lemma six_sqrt_double (j : ℕ) :
    2 * Nat.sqrt (4^j/6) ≤ Nat.sqrt (4^(j+1)/6) ∧
      Nat.sqrt (4^(j+1)/6) < 2 * Nat.sqrt (4^j/6)+2 := by
  obtain ⟨hlo, hhi⟩ := six_sqrt_bounds (4^j)
  obtain ⟨hnlo, hnhi⟩ := six_sqrt_bounds (4^(j+1))
  have hnlo' : 6*(Nat.sqrt (4^(j+1)/6))^2 ≤ 4^j*4 :=
    hnlo.trans_eq (pow_succ 4 j)
  have hnhi' : 4^j*4 < 6*(Nat.sqrt (4^(j+1)/6)+1)^2 :=
    (pow_succ 4 j).symm.trans_lt hnhi
  constructor
  · by_contra! h
    have hs := Nat.pow_le_pow_left
      (show Nat.sqrt (4^(j+1)/6)+1 ≤ 2*Nat.sqrt (4^j/6) by omega) 2
    nlinarith
  · by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    nlinarith

lemma unbounded_even_six_sqrt :
    ∀ B : ℕ, ∃ j : ℕ, B ≤ j ∧ Even (Nat.sqrt (4^j/6)) := by
  intro B
  classical
  let K : ℕ → ℕ := fun j => Nat.sqrt (4^j/6)
  have bounds (j : ℕ) : 6*(K j)^2 ≤ 4^j ∧
      4^j < 6*(K j+1)^2 := six_sqrt_bounds (4^j)
  by_contra none
  have odd_late (j : ℕ) (hj : B ≤ j) : Odd (K j) := by
    rcases Nat.even_or_odd (K j) with he | ho
    · exact (none ⟨j, hj, he⟩).elim
    · exact ho
  have double (j : ℕ) (hj : B ≤ j) : K (j+1)+1 = 2*(K j+1) := by
    obtain ⟨lower, upper⟩ := six_sqrt_double j
    change 2*K j ≤ K (j+1) at lower
    change K (j+1) < 2*K j+2 at upper
    obtain ⟨r, hr⟩ := odd_late (j+1) (by omega)
    omega
  have growth (t : ℕ) : K (B+t)+1 = 2^t*(K B+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show B+(t+1) = (B+t)+1 by omega, double (B+t) (by omega), ih]
      rw [pow_succ]
      ring
  let t := 12*(K B+1)
  let L := 2^t
  have hL : 12*(K B+1) < L := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hfour : 4^t = L^2 := by
    dsimp [L]
    calc
      4^t = ((2 : ℕ)^2)^t := by norm_num
      _ = (2^t)^2 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul]
  have hbottom := (bounds (B+t)).1
  rw [pow_add, hfour] at hbottom
  have hgrowth : K (B+t)+1 = L*(K B+1) := growth t
  have hsq := congrArg (fun z : ℕ => z^2) hgrowth
  have hdefect := Nat.mul_le_mul_right (L^2)
    (show 4^B+1 ≤ 6*(K B+1)^2 by have := (bounds B).2; omega)
  have hlarge := Nat.mul_le_mul_left L (show 12*(K B+1)+1 ≤ L by omega)
  nlinarith

lemma unbounded_even_odd_six_sqrt :
    ∀ B : ℕ, ∃ j : ℕ, B ≤ j ∧ Even (Nat.sqrt (4^j/6)) ∧
      Odd (Nat.sqrt (4^(j+1)/6)) := by
  intro B
  classical
  by_contra none
  obtain ⟨j, hj, heven⟩ := unbounded_even_six_sqrt B
  have stays_even (n : ℕ) (hn : j ≤ n) (he : Even (Nat.sqrt (4^n/6))) :
      Even (Nat.sqrt (4^(n+1)/6)) := by
    rcases Nat.even_or_odd (Nat.sqrt (4^(n+1)/6)) with he' | ho'
    · exact he'
    · exact (none ⟨n, by omega, he, ho'⟩).elim
  have all_even (t : ℕ) : Even (Nat.sqrt (4^(j+t)/6)) := by
    induction t with
    | zero => simpa using heven
    | succ t ih =>
      rw [show j+(t+1) = (j+t)+1 by omega]
      exact stays_even (j+t) (by omega) ih
  obtain ⟨n, k, hn, hodd, low, high⟩ := unbounded_odd_dyadic_scales j
  have hunique := six_sqrt_unique low high
  have he := all_even (n-j)
  rw [show j+(n-j) = n by omega, ← hunique] at he
  exact (Nat.not_even_iff_odd.mpr hodd) he

/-- Arithmetic rounding input for the improved exact consecutive-gap bound. -/
theorem unbounded_transition_dyadic_scales :
    ∀ B : ℕ, ∃ j K : ℕ, B ≤ j ∧ Even K ∧
      6*K^2+6*K+2 ≤ 4^j ∧ 4^j ≤ 6*K*(K+2) := by
  intro B
  obtain ⟨j, hj, heven, hodd⟩ := unbounded_even_odd_six_sqrt (max B 2)
  let K := Nat.sqrt (4^j/6)
  have hjB : B ≤ j := by omega
  have hj2 : 2 ≤ j := by omega
  change Even K at heven
  have hnext : Nat.sqrt (4^(j+1)/6) = 2*K+1 := by
    obtain ⟨hl, hh⟩ := six_sqrt_double j
    change 2*K ≤ Nat.sqrt (4^(j+1)/6) at hl
    change Nat.sqrt (4^(j+1)/6) < 2*K+2 at hh
    obtain ⟨r, hr⟩ := hodd
    omega
  obtain ⟨nextlow, _⟩ := six_sqrt_bounds (4^(j+1))
  rw [hnext, pow_succ 4 j] at nextlow
  have low : 6*K^2+6*K+2 ≤ 4^j := by nlinarith
  have high := (six_sqrt_bounds (4^j)).2
  change 4^j < 6*(K+1)^2 at high
  obtain ⟨u, hu⟩ := heven
  have xmod : 4^j % 8 = 0 := by
    rw [show j = (j-2)+2 by omega, pow_add]
    norm_num [Nat.mul_mod]
  have kmod : (6*(K+1)^2) % 8 = 6 := by
    rw [show 6*(K+1)^2 = 8*(3*u^2+3*u)+6 by rw [hu]; ring]
    omega
  have gap : 4^j+6 ≤ 6*(K+1)^2 := by omega
  refine ⟨j, K, hjB, ⟨u, hu⟩, low, ?_⟩
  nlinarith

/-- The arithmetic input is unconditional. -/
theorem arithmeticStep : H2 := unbounded_transition_dyadic_scales

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3
