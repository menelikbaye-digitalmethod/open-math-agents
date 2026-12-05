import OMAReductions.R_OeisA219023_conjecture_4_R1
import Mathlib

/-!
# Certified finite range and common trial-division cutoff for A219023

The finite certificates cover 20001 through 20158, including 128 cases
beyond the previously proposed cutoff. The three primality certificates
for each center use the Lucas criterion and binary modular exponentiation.
Beyond this range a single common trial-division cutoff suffices, with
an additional forced residue class when three does not divide the center.
-/

namespace OMA.R_OeisA219023_conjecture_4_R1_H2_R2

private theorem no_small_divisor {q p : ℕ} (hq : 1 < q) (hqp : q < p) (hp : p.Prime) :
    (p : ZMod q) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff p q).mp hz
  rcases (Nat.dvd_prime hp).mp hd with he | he <;> omega

/-- A prime witness forces the three indicated residues to be nonzero
at every modulus between two and n (including composite moduli). -/
theorem half_square_residues {n p q : ℕ} (hn : 5 ≤ n) (hp : p.Prime)
    (hl : n < p) (hu : p < 2*n) (hm : (n^2-n-p).Prime) (ha : (n^2+n+p).Prime)
    (hq : 1 < q) (hqn : q ≤ n) :
    let x : ZMod q := n
    let y : ZMod q := p
    y ≠ 0 ∧ x^2 - x - y ≠ 0 ∧ x^2 + x + y ≠ 0 := by
  have hs : 4*n ≤ n^2 := by nlinarith
  have h₁ : n ≤ n^2 := by omega
  have h₂ : p ≤ n^2-n := by omega
  have hmp : q < n^2-n-p := by omega
  have hap : q < n^2+n+p := by omega
  have hx := no_small_divisor hq hmp hm
  rw [Nat.cast_sub h₂, Nat.cast_sub h₁, Nat.cast_pow] at hx
  have hy := no_small_divisor hq hap ha
  push_cast at hy
  exact ⟨no_small_divisor hq (by omega) hp,hx,hy⟩

theorem half_square_mod_three {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime)
    (hl : n < p) (hu : p < 2*n) (hm : (n^2-n-p).Prime) (ha : (n^2+n+p).Prime)
    (h₃ : ¬ 3 ∣ n) : 3 ∣ n+p := by
  have h := half_square_residues (q:=3) hn hp hl hu hm ha (by decide) (by omega)
  have h₀ : (n : ZMod 3) ≠ 0 := fun hz => h₃ ((ZMod.natCast_eq_zero_iff n 3).mp hz)
  have table : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 →
      x^2-x-y ≠ 0 → x^2+x+y ≠ 0 → x+y=0 := by decide
  rcases h with ⟨h₁,h₂,h₄⟩
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  exact table _ _ h₀ h₁ h₂ h₄

private theorem prime_of_no_divisor_below {r b : ℕ} (hr : 1 < r)
    (hs : r < (b+1)^2) (h : ∀ q : ℕ, 1 < q → q ≤ b → ¬ q ∣ r) : r.Prime := by
  by_contra hp
  have hd : r.minFac ≤ b := by
    by_contra! hlt
    have hle := Nat.pow_le_pow_left (show b+1 ≤ r.minFac by omega) 2
    exact (not_le_of_gt hs) (hle.trans (Nat.minFac_sq_le_self (by omega) hp))
  exact h _ (Nat.minFac_prime (by omega : r ≠ 1)).one_lt hd (Nat.minFac_dvd r)

/-- All three candidate primes survive the same trial division cutoff. -/
private def admissible (n p : ℕ) : Prop :=
  ∀ q : ℕ, 1 < q → q ≤ n →
    let x : ZMod q := n
    let y : ZMod q := p
    y ≠ 0 ∧ x^2-x-y ≠ 0 ∧ x^2+x+y ≠ 0

/-- The original three primality tests are equivalent to a common cutoff at n.
The omitted divisor n+1 of the upper expression is excluded by p ≠ n+1. -/
theorem half_square_witness_iff {n p : ℕ} (hn : 5 ≤ n) (hl : n < p) (hu : p < 2*n) :
    (p.Prime ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime) ↔ n+1 < p ∧ admissible n p := by
  have hs : 4*n ≤ n^2 := by nlinarith
  have h₁ : n ≤ n^2 := by omega
  have h₂ : p ≤ n^2-n := by omega
  constructor
  · rintro ⟨hp,hm,ha⟩
    refine ⟨?_,fun q hq hqn => half_square_residues hn hp hl hu hm ha hq hqn⟩
    by_contra! hle
    have he : p = n+1 := by omega
    subst p
    have hpow : n^2+n+(n+1)=(n+1)^2 := by ring
    rw [hpow] at ha
    have hlt : n+1 < (n+1)^2 := by nlinarith
    have hne := no_small_divisor (q:=n+1) (by omega) hlt ha
    exact hne ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self _ (by decide)))
  · rintro ⟨hgap, h⟩
    have hnp : p.Prime := by
      apply prime_of_no_divisor_below (b:=n) (by omega) (by nlinarith)
      intro q hq hqn hd
      exact (h q hq hqn).1 ((ZMod.natCast_eq_zero_iff p q).mpr hd)
    refine ⟨hnp,?_,?_⟩
    · apply prime_of_no_divisor_below (b:=n) (by omega) (by exact lt_of_le_of_lt (by omega : n^2-n-p ≤ n^2) (by nlinarith))
      intro q hq hqn hd
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub h₂,Nat.cast_sub h₁,Nat.cast_pow] at hz
      exact (h q hq hqn).2.1 hz
    · apply prime_of_no_divisor_below (b:=n+1) (by omega) (by nlinarith)
      intro q hq hqn hd
      by_cases hb : q ≤ n
      · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
        push_cast at hz
        exact (h q hq hb).2.2 hz
      · have he : q=n+1 := by omega
        subst q
        have hl : n^2+n+p=n*(n+1)+p := by ring
        rw [hl] at hd
        have hpdiv : n+1 ∣ p := by simpa using Nat.dvd_sub hd (dvd_mul_left (n+1) n)
        exact no_small_divisor (q:=n+1) (by omega) hgap hnp
          ((ZMod.natCast_eq_zero_iff p (n+1)).mpr hpdiv)


private def modularPower (m a e : ℕ) : ℕ :=
  if h : e=0 then 1 % m else
    let t := modularPower m a (e/2)
    if e%2=0 then (t*t)%m else (t*t*a)%m
termination_by e
decreasing_by omega

private theorem modularPower_cast (m a e : ℕ) :
    ((modularPower m a e : ℕ) : ZMod m) = (a:ZMod m)^e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modularPower]
    split
    · rename_i h
      simp [h, ZMod.natCast_mod]
    · rename_i h
      have hsmall : e/2 < e := by omega
      by_cases hp : e%2=0
      · simp only [hp, if_true, ZMod.natCast_mod, Nat.cast_mul, ih _ hsmall, ← pow_add]
        congr 1
        omega
      · simp only [hp, if_false, ZMod.natCast_mod, Nat.cast_mul, ih _ hsmall, ← pow_add]
        rw [← pow_succ]
        congr 1
        omega

private theorem modularPower_lt (m a e : ℕ) (hm : 0 < m) : modularPower m a e < m := by
  rw [modularPower]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

private theorem prime_dvd_prod_mem {q : ℕ} (hq : q.Prime) {fs : List ℕ}
    (hfs : ∀ p ∈ fs, Nat.Prime p) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons p ps ih =>
    simp only [List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with he|he
    · rcases (Nat.dvd_prime (hfs p (by simp))).mp he with h|h
      · exact (hq.ne_one h).elim
      · subst p
        simp
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hfs t (List.mem_cons_of_mem _ ht)) he)

private theorem prime_by_checked_lucas {p a : ℕ} {fs : List ℕ} (hp : 1 < p)
    (hfs : fs.prod=p-1) (hpr : ∀ q ∈ fs, Nat.Prime q)
    (hu : modularPower p a (p-1)=1)
    (hd : ∀ q ∈ fs, modularPower p a ((p-1)/q) ≠ 1) : p.Prime := by
  have : NeZero p := ⟨by omega⟩
  apply lucas_primality p (a:ZMod p)
  · rw [← modularPower_cast, hu, Nat.cast_one]
  · intro q hq hdiv
    rw [← modularPower_cast]
    intro he
    have he' : (modularPower p a ((p-1)/q) : ZMod p) = (1:ℕ) := by simpa only [Nat.cast_one] using he
    have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mp he'
    change modularPower p a ((p-1)/q) % p = 1 % p at eq
    rw [Nat.mod_eq_of_lt (modularPower_lt _ _ _ (by omega)), Nat.mod_eq_of_lt hp] at eq
    exact hd q (prime_dvd_prod_mem hq hpr (hfs ▸ hdiv)) eq


private theorem cert_20001_20347 : Nat.Prime 20347 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3391])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20001_399999653 : Nat.Prime 399999653 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 13, 7692301])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20001_400080349 : Nat.Prime 400080349 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 11113343])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20002_22271 : Nat.Prime 22271 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 5, 17, 131])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20002_400037731 : Nat.Prime 400037731 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 3, 5, 3413, 3907])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20002_400122277 : Nat.Prime 400122277 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 33343523])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20003_20509 : Nat.Prime 20509 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 1709])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20003_400079497 : Nat.Prime 400079497 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 17, 980587])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20003_400160521 : Nat.Prime 400160521 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 2, 3, 3, 3, 5, 19, 19501])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20004_20021 : Nat.Prime 20021 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 5, 7, 11, 13])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20004_400119991 : Nat.Prime 400119991 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 17, 79, 9931])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20004_400200041 : Nat.Prime 400200041 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 19, 109, 4831])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20005_20177 : Nat.Prime 20177 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 13, 97])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20005_400159843 : Nat.Prime 400159843 := by
  apply prime_by_checked_lucas (a:=12) (fs:=[2, 3, 23, 31, 89, 1051])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20005_400240207 : Nat.Prime 400240207 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 3, 3, 19, 53, 71, 311])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20006_20107 : Nat.Prime 20107 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 1117])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20006_400199923 : Nat.Prime 400199923 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 251, 283, 313])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20006_400280149 : Nat.Prime 400280149 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 11118893])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20007_20663 : Nat.Prime 20663 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 10331])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20007_400239379 : Nat.Prime 400239379 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 7, 11, 288773])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20007_400320719 : Nat.Prime 400320719 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 7, 28594337])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20008_23117 : Nat.Prime 23117 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5779])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20008_400276939 : Nat.Prime 400276939 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 43, 101, 15361])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20008_400363189 : Nat.Prime 400363189 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 157, 212507])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20009_20641 : Nat.Prime 20641 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 3, 5, 43])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20009_400319431 : Nat.Prime 400319431 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 7, 31, 61493])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20009_400400731 : Nat.Prime 400400731 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 5, 277, 16061])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20010_20129 : Nat.Prime 20129 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 17, 37])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20010_400359961 : Nat.Prime 400359961 := by
  apply prime_by_checked_lucas (a:=29) (fs:=[2, 2, 2, 3, 3, 5, 7, 11, 11, 13, 101])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20010_400440239 : Nat.Prime 400440239 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 11, 19, 957991])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20011_20771 : Nat.Prime 20771 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5, 31, 67])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20011_400399339 : Nat.Prime 400399339 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 3, 66733223])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20011_400480903 : Nat.Prime 400480903 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 3, 7416313])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20012_21211 : Nat.Prime 21211 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 5, 7, 101])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20012_400438921 : Nat.Prime 400438921 := by
  apply prime_by_checked_lucas (a:=31) (fs:=[2, 2, 2, 3, 5, 7, 476713])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20012_400521367 : Nat.Prime 400521367 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 7, 71, 44771])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20013_20357 : Nat.Prime 20357 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 7, 727])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20013_400479799 : Nat.Prime 400479799 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 4243, 15731])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20013_400560539 : Nat.Prime 400560539 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 7, 53, 539839])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20014_20849 : Nat.Prime 20849 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 1303])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20014_400519333 : Nat.Prime 400519333 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 23, 483719])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20014_400601059 : Nat.Prime 400601059 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 11, 13, 139, 3359])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20015_21193 : Nat.Prime 21193 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 3, 883])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20015_400559017 : Nat.Prime 400559017 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 11, 13, 127, 919])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20015_400641433 : Nat.Prime 400641433 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 3, 821, 20333])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20016_20627 : Nat.Prime 20627 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 10313])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20016_400599613 : Nat.Prime 400599613 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 7, 47, 149, 227])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20016_400680899 : Nat.Prime 400680899 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5867, 34147])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20017_20051 : Nat.Prime 20051 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5, 5, 401])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20017_400640221 : Nat.Prime 400640221 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 5, 23, 29, 47, 71])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20017_400720357 : Nat.Prime 400720357 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 601, 18521])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20018_20857 : Nat.Prime 20857 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 2, 3, 11, 79])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20018_400679449 : Nat.Prime 400679449 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 2, 2, 3, 13, 19, 257, 263])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20018_400761199 : Nat.Prime 400761199 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 47, 47, 10079])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20019_20149 : Nat.Prime 20149 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 23, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20019_400720193 : Nat.Prime 400720193 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 2, 17, 97, 3797])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20019_400800529 : Nat.Prime 400800529 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 3, 3, 3, 927779])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20020_20063 : Nat.Prime 20063 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 7, 1433])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20020_400760317 : Nat.Prime 400760317 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 11, 359, 2819])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20020_400840483 : Nat.Prime 400840483 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 7, 7, 1363403])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20021_20089 : Nat.Prime 20089 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 3, 3, 3, 3, 31])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20021_400800331 : Nat.Prime 400800331 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 5, 7, 17, 37423])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20021_400880551 : Nat.Prime 400880551 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 5, 5, 7, 381791])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20022_20551 : Nat.Prime 20551 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 5, 137])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20022_400839911 : Nat.Prime 400839911 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 5, 40083991])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20022_400921057 : Nat.Prime 400921057 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 2, 3, 3, 3, 29, 16001])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20023_22697 : Nat.Prime 22697 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2837])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20023_400877809 : Nat.Prime 400877809 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 2, 3, 19, 439559])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20023_400963249 : Nat.Prime 400963249 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 2, 2, 3, 3, 7, 61, 6521])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20024_20029 : Nat.Prime 20029 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 1669])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20024_400920523 : Nat.Prime 400920523 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 131, 510077])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20024_401000629 : Nat.Prime 401000629 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 7, 43, 67, 1657])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20025_20479 : Nat.Prime 20479 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3413])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20025_400960121 : Nat.Prime 400960121 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 11, 11, 37, 2239])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20025_401041129 : Nat.Prime 401041129 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 3, 3371, 4957])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20026_20507 : Nat.Prime 20507 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 10253])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20026_401000143 : Nat.Prime 401000143 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 66833357])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20026_401081209 : Nat.Prime 401081209 := by
  apply prime_by_checked_lucas (a:=34) (fs:=[2, 2, 2, 3, 11, 719, 2113])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20027_20323 : Nat.Prime 20323 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 1129])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20027_401040379 : Nat.Prime 401040379 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 47, 474043])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20027_401121079 : Nat.Prime 401121079 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 79, 846247])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20028_20177 : Nat.Prime 20177 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 13, 97])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20028_401080579 : Nat.Prime 401080579 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 3, 23, 2906381])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20028_401160989 : Nat.Prime 401160989 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 73, 1373839])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20029_20759 : Nat.Prime 20759 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 97, 107])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20029_401120053 : Nat.Prime 401120053 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 33426671])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20029_401201629 : Nat.Prime 401201629 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 31, 67, 16097])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20030_20233 : Nat.Prime 20233 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 3, 281])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20030_401160637 : Nat.Prime 401160637 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 3, 11143351])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20030_401241163 : Nat.Prime 401241163 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 7, 47, 181, 1123])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20031_20101 : Nat.Prime 20101 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 5, 5, 67])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20031_401200829 : Nat.Prime 401200829 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 7, 7, 2046943])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20031_401281093 : Nat.Prime 401281093 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 3, 23, 484639])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20032_20261 : Nat.Prime 20261 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5, 1013])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20032_401240731 : Nat.Prime 401240731 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 11, 1215881])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20032_401321317 : Nat.Prime 401321317 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 11, 3040313])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20033_20389 : Nat.Prime 20389 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 1699])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20033_401280667 : Nat.Prime 401280667 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 109, 263, 2333])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20033_401361511 : Nat.Prime 401361511 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 11, 19, 64013])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20034_20143 : Nat.Prime 20143 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 3, 373])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20034_401320979 : Nat.Prime 401320979 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 31, 43, 150533])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20034_401401333 : Nat.Prime 401401333 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 3, 3, 3, 1238893])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20035_20147 : Nat.Prime 20147 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 7, 1439])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20035_401361043 : Nat.Prime 401361043 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 66893507])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20035_401441407 : Nat.Prime 401441407 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 66906901])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20036_20479 : Nat.Prime 20479 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3413])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20036_401400781 : Nat.Prime 401400781 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 5, 11, 409, 1487])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20036_401481811 : Nat.Prime 401481811 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 5, 4460909])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20037_20543 : Nat.Prime 20543 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 10271])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20037_401440789 : Nat.Prime 401440789 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 3, 3, 7, 17, 83, 1129])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20037_401521949 : Nat.Prime 401521949 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 23, 823, 5303])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20038_20219 : Nat.Prime 20219 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 11, 919])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20038_401481187 : Nat.Prime 401481187 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 31, 2158501])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20038_401561701 : Nat.Prime 401561701 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 5, 5, 1338539])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20039_20143 : Nat.Prime 20143 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 3, 373])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20039_401521339 : Nat.Prime 401521339 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 19, 109, 10771])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20039_401601703 : Nat.Prime 401601703 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 71, 942727])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20040_20047 : Nat.Prime 20047 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 13, 257])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20040_401561513 : Nat.Prime 401561513 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 11, 911, 5009])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20040_401641687 : Nat.Prime 401641687 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 3, 23, 323383])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20041_21017 : Nat.Prime 21017 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 37, 71])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20041_401600623 : Nat.Prime 401600623 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 17, 3937261])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20041_401682739 : Nat.Prime 401682739 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 59, 1134697])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20042_20563 : Nat.Prime 20563 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 23, 149])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20042_401641159 : Nat.Prime 401641159 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 89, 752137])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20042_401722369 : Nat.Prime 401722369 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 130769])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20043_20047 : Nat.Prime 20047 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 13, 257])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20043_401681759 : Nat.Prime 401681759 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 337, 595967])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20043_401761939 : Nat.Prime 401761939 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 7643, 8761])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20044_20063 : Nat.Prime 20063 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 7, 1433])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20044_401721829 : Nat.Prime 401721829 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 127, 263597])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20044_401802043 : Nat.Prime 401802043 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 23, 149, 19541])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20045_20593 : Nat.Prime 20593 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 3, 3, 11, 13])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20045_401761387 : Nat.Prime 401761387 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 13, 439, 3911])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20045_401842663 : Nat.Prime 401842663 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 3, 13, 73, 70573])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20046_20161 : Nat.Prime 20161 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 2, 2, 2, 2, 3, 3, 5, 7])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20046_401801909 : Nat.Prime 401801909 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 1741, 57697])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20046_401882323 : Nat.Prime 401882323 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 79, 847853])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20047_20063 : Nat.Prime 20063 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 7, 1433])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20047_401842099 : Nat.Prime 401842099 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 7, 137, 23279])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20047_401922319 : Nat.Prime 401922319 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 797, 12007])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20048_20929 : Nat.Prime 20929 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 2, 3, 109])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20048_401881327 : Nat.Prime 401881327 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 11, 17, 51169])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20048_401963281 : Nat.Prime 401963281 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 3, 5, 1674847])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20049_20231 : Nat.Prime 20231 := by
  apply prime_by_checked_lucas (a:=29) (fs:=[2, 5, 7, 17, 17])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20049_401922121 : Nat.Prime 401922121 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 3, 5, 37, 90523])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20049_402002681 : Nat.Prime 402002681 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 67, 150001])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20050_20177 : Nat.Prime 20177 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 13, 97])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20050_401962273 : Nat.Prime 401962273 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 2, 3, 29, 144383])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20050_402042727 : Nat.Prime 402042727 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 89, 250963])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20051_20641 : Nat.Prime 20641 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 3, 5, 43])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20051_402001909 : Nat.Prime 402001909 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 7, 11, 337, 1291])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20051_402083293 : Nat.Prime 402083293 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 13, 37, 69661])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20052_21011 : Nat.Prime 21011 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5, 11, 191])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20052_402041641 : Nat.Prime 402041641 := by
  apply prime_by_checked_lucas (a:=31) (fs:=[2, 2, 2, 3, 5, 7, 11, 13, 3347])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20052_402123767 : Nat.Prime 402123767 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 11, 23, 794711])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20053_21737 : Nat.Prime 21737 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 2, 11, 13, 19])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20053_402081019 : Nat.Prime 402081019 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 3, 1553, 43151])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20053_402164599 : Nat.Prime 402164599 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 11, 6093403])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20054_20899 : Nat.Prime 20899 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 3, 3, 3, 43])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20054_402121963 : Nat.Prime 402121963 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 3, 11, 11, 61543])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20054_402203869 : Nat.Prime 402203869 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 11, 197, 15467])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20055_20101 : Nat.Prime 20101 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 5, 5, 67])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20055_402162869 : Nat.Prime 402162869 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 100540717])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20055_402243181 : Nat.Prime 402243181 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 5, 1301, 5153])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20056_20441 : Nat.Prime 20441 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 7, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20056_402202639 : Nat.Prime 402202639 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 3, 3, 509, 14633])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20056_402283633 : Nat.Prime 402283633 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 3, 1499, 5591])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20057_23173 : Nat.Prime 23173 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 1931])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20057_402240019 : Nat.Prime 402240019 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 461, 145423])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20057_402326479 : Nat.Prime 402326479 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 619, 36109])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20058_21577 : Nat.Prime 21577 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 29, 31])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20058_402281729 : Nat.Prime 402281729 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 2, 2, 2, 157, 10009])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20058_402364999 : Nat.Prime 402364999 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 7, 109, 29297])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20059_20681 : Nat.Prime 20681 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 11, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20059_402322741 : Nat.Prime 402322741 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 5, 2347, 2857])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20059_402404221 : Nat.Prime 402404221 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 3, 5, 433, 1721])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20060_20149 : Nat.Prime 20149 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 23, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20060_402363391 : Nat.Prime 402363391 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 11, 13, 71, 1321])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20060_402443809 : Nat.Prime 402443809 := by
  apply prime_by_checked_lucas (a:=14) (fs:=[2, 2, 2, 2, 2, 3, 13, 67, 4813])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20061_20129 : Nat.Prime 20129 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 17, 37])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20061_402403531 : Nat.Prime 402403531 := by
  apply prime_by_checked_lucas (a:=23) (fs:=[2, 3, 5, 97, 138283])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20061_402483911 : Nat.Prime 402483911 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 5, 40248391])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20062_20693 : Nat.Prime 20693 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 7, 739])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20062_402443089 : Nat.Prime 402443089 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 3, 163, 51437])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20062_402524599 : Nat.Prime 402524599 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 9583919])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20063_21997 : Nat.Prime 21997 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 3, 3, 13, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20063_402481909 : Nat.Prime 402481909 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 1117, 10009])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20063_402566029 : Nat.Prime 402566029 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 33547169])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20064_20479 : Nat.Prime 20479 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3413])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20064_402523553 : Nat.Prime 402523553 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 17, 23, 53, 607])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20064_402604639 : Nat.Prime 402604639 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 67100773])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20065_20129 : Nat.Prime 20129 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 17, 37])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20065_402564031 : Nat.Prime 402564031 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 11, 1219891])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20065_402644419 : Nat.Prime 402644419 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 11, 6100673])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20066_21577 : Nat.Prime 21577 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 29, 31])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20066_402602713 : Nat.Prime 402602713 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 509, 32957])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20066_402685999 : Nat.Prime 402685999 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 11, 13, 469331])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20067_20231 : Nat.Prime 20231 := by
  apply prime_by_checked_lucas (a:=29) (fs:=[2, 5, 7, 17, 17])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20067_402644191 : Nat.Prime 402644191 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 5, 13, 13, 13, 41, 149])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20067_402724787 : Nat.Prime 402724787 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 227, 887059])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20068_21647 : Nat.Prime 21647 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 79, 137])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20068_402682909 : Nat.Prime 402682909 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 79, 424771])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20068_402766339 : Nat.Prime 402766339 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 13, 5163671])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20069_20113 : Nat.Prime 20113 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 2, 2, 3, 419])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20069_402724579 : Nat.Prime 402724579 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 67120763])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20069_402804943 : Nat.Prime 402804943 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 5233, 12829])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20070_20233 : Nat.Prime 20233 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 3, 281])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20070_402764597 : Nat.Prime 402764597 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 13, 53, 146141])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20070_402845203 : Nat.Prime 402845203 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 22380289])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20071_20717 : Nat.Prime 20717 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5179])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20071_402804253 : Nat.Prime 402804253 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 3, 3, 79, 15737])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20071_402885829 : Nat.Prime 402885829 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 3, 11191273])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20072_21613 : Nat.Prime 21613 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 1801])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20072_402843499 : Nat.Prime 402843499 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 2591, 25913])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20072_402926869 : Nat.Prime 402926869 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 11192413])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20073_20149 : Nat.Prime 20149 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 23, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20073_402885107 : Nat.Prime 402885107 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 13, 41, 139, 2719])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20073_402965551 : Nat.Prime 402965551 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 3, 3, 5, 5, 13, 22961])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20074_20393 : Nat.Prime 20393 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2549])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20074_402925009 : Nat.Prime 402925009 := by
  apply prime_by_checked_lucas (a:=19) (fs:=[2, 2, 2, 2, 3, 61, 241, 571])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20074_403005943 : Nat.Prime 403005943 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 3, 3, 2487691])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20075_21193 : Nat.Prime 21193 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 3, 883])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20075_402964357 : Nat.Prime 402964357 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 1907, 17609])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20075_403046893 : Nat.Prime 403046893 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 41, 273067])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20076_20129 : Nat.Prime 20129 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 17, 37])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20076_403005571 : Nat.Prime 403005571 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 11, 17, 71837])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20076_403085981 : Nat.Prime 403085981 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5, 11, 17, 107777])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20077_23561 : Nat.Prime 23561 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 19, 31])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20077_403042291 : Nat.Prime 403042291 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 3, 5, 7, 17, 17, 29, 229])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20077_403129567 : Nat.Prime 403129567 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 7, 7, 191, 2393])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20078_20269 : Nat.Prime 20269 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 563])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20078_403085737 : Nat.Prime 403085737 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 3, 1721, 3253])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20078_403166431 : Nat.Prime 403166431 := by
  apply prime_by_checked_lucas (a:=15) (fs:=[2, 3, 3, 3, 5, 37, 40357])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20079_20443 : Nat.Prime 20443 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3407])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20079_403125719 : Nat.Prime 403125719 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 373, 540383])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20079_403206763 : Nat.Prime 403206763 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 9600161])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20080_20759 : Nat.Prime 20759 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 97, 107])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20080_403165561 : Nat.Prime 403165561 := by
  apply prime_by_checked_lucas (a:=22) (fs:=[2, 2, 2, 3, 5, 7, 19, 25261])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20080_403247239 : Nat.Prime 403247239 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 37, 1816429])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20081_20899 : Nat.Prime 20899 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 3, 3, 3, 43])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20081_403205581 : Nat.Prime 403205581 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 3, 3, 3, 5, 746677])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20081_403287541 : Nat.Prime 403287541 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 3, 5, 19, 19, 43, 433])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20082_20143 : Nat.Prime 20143 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 3, 373])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20082_403246499 : Nat.Prime 403246499 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 37, 563, 9679])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20082_403326949 : Nat.Prime 403326949 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 33610579])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20083_20939 : Nat.Prime 20939 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 19, 19, 29])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20083_403285867 : Nat.Prime 403285867 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 17, 37, 106859])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20083_403367911 : Nat.Prime 403367911 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 11, 19, 64333])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20084_20959 : Nat.Prime 20959 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 3, 7, 499])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20084_403326013 : Nat.Prime 403326013 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 33610501])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20084_403408099 : Nat.Prime 403408099 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 22411561])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20085_20261 : Nat.Prime 20261 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5, 1013])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20085_403366879 : Nat.Prime 403366879 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 3, 3, 3, 47, 17659])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20085_403447571 : Nat.Prime 403447571 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 5, 17, 2373221])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20086_20231 : Nat.Prime 20231 := by
  apply prime_by_checked_lucas (a:=29) (fs:=[2, 5, 7, 17, 17])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20086_403407079 : Nat.Prime 403407079 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 37, 1817149])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20086_403487713 : Nat.Prime 403487713 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 2, 3, 3, 23, 60913])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20087_20233 : Nat.Prime 20233 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 3, 281])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20087_403447249 : Nat.Prime 403447249 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 2, 3, 3, 47, 59611])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20087_403527889 : Nat.Prime 403527889 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 2, 3, 3, 2802277])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20088_21317 : Nat.Prime 21317 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 73, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20088_403486339 : Nat.Prime 403486339 := by
  apply prime_by_checked_lucas (a:=12) (fs:=[2, 3, 29, 79, 149, 197])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20088_403569149 : Nat.Prime 403569149 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 100892287])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20089_20333 : Nat.Prime 20333 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 13, 17, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20089_403527499 : Nat.Prime 403527499 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 11, 11, 555823])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20089_403608343 : Nat.Prime 403608343 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 3, 2579, 26083])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20090_20551 : Nat.Prime 20551 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 5, 137])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20090_403567459 : Nat.Prime 403567459 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 9608749])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20090_403648741 : Nat.Prime 403648741 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 5, 11, 11, 43, 431])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20091_20731 : Nat.Prime 20731 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 5, 691])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20091_403607459 : Nat.Prime 403607459 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 13523, 14923])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20091_403689103 : Nat.Prime 403689103 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 71, 947627])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20092_22091 : Nat.Prime 22091 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5, 47, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20092_403646281 : Nat.Prime 403646281 := by
  apply prime_by_checked_lucas (a:=28) (fs:=[2, 2, 2, 3, 5, 1019, 3301])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20092_403730647 : Nat.Prime 403730647 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 11, 6117131])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20093_20599 : Nat.Prime 20599 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3433])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20093_403687957 : Nat.Prime 403687957 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 7, 43, 73, 1531])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20093_403769341 : Nat.Prime 403769341 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 3, 3, 5, 13, 113, 509])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20094_20173 : Nat.Prime 20173 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 41, 41])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20094_403728569 : Nat.Prime 403728569 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 2, 19, 23, 23, 5021])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20094_403809103 : Nat.Prime 403809103 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 22433839])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20095_21347 : Nat.Prime 21347 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 13, 821])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20095_403767583 : Nat.Prime 403767583 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 67294597])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20095_403850467 : Nat.Prime 403850467 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 251, 89387])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20096_21169 : Nat.Prime 21169 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 2, 2, 3, 3, 3, 7, 7])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20096_403807951 : Nat.Prime 403807951 := by
  apply prime_by_checked_lucas (a:=19) (fs:=[2, 3, 3, 3, 5, 5, 7, 13, 19, 173])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20096_403890481 : Nat.Prime 403890481 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 2, 2, 3, 3, 5, 7, 127, 631])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20097_20333 : Nat.Prime 20333 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 13, 17, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20097_403848979 : Nat.Prime 403848979 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 13, 5177551])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20097_403929839 : Nat.Prime 403929839 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 13, 839, 18517])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20098_20747 : Nat.Prime 20747 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 11, 23, 41])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20098_403888759 : Nat.Prime 403888759 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 13, 739723])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20098_403970449 : Nat.Prime 403970449 := by
  apply prime_by_checked_lucas (a:=29) (fs:=[2, 2, 2, 2, 3, 7, 1202293])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20099_20521 : Nat.Prime 20521 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 3, 3, 3, 5, 19])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20099_403929181 : Nat.Prime 403929181 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 3, 3, 3, 3, 5, 17, 4889])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20099_404010421 : Nat.Prime 404010421 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 5, 11, 612137])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20100_20333 : Nat.Prime 20333 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 13, 17, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20100_403969567 : Nat.Prime 403969567 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 7, 11, 13, 67261])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20100_404050433 : Nat.Prime 404050433 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 2, 2, 2, 2, 431, 1831])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20101_20789 : Nat.Prime 20789 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5197])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20101_404009311 : Nat.Prime 404009311 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 5, 13466977])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20101_404091091 : Nat.Prime 404091091 := by
  apply prime_by_checked_lucas (a:=15) (fs:=[2, 3, 3, 5, 13, 137, 2521])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20102_20323 : Nat.Prime 20323 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 1129])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20102_404049979 : Nat.Prime 404049979 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 3, 7482407])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20102_404130829 : Nat.Prime 404130829 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 281, 119849])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20103_20219 : Nat.Prime 20219 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 11, 919])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20103_404090287 : Nat.Prime 404090287 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 173, 389297])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20103_404170931 : Nat.Prime 404170931 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5, 571, 70783])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20104_20333 : Nat.Prime 20333 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 13, 17, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20104_404130379 : Nat.Prime 404130379 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 23, 2928481])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20104_404211253 : Nat.Prime 404211253 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 2797, 12043])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20105_20479 : Nat.Prime 20479 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3413])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20105_404170441 : Nat.Prime 404170441 := by
  apply prime_by_checked_lucas (a:=14) (fs:=[2, 2, 2, 3, 5, 1783, 1889])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20105_404251609 : Nat.Prime 404251609 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 3, 16843817])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20106_21529 : Nat.Prime 21529 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 3, 3, 13, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20106_404209601 : Nat.Prime 404209601 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 2, 5, 5, 257, 983])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20106_404292871 : Nat.Prime 404292871 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 3, 3, 5, 499127])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20107_21911 : Nat.Prime 21911 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 5, 7, 313])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20107_404249431 : Nat.Prime 404249431 := by
  apply prime_by_checked_lucas (a:=15) (fs:=[2, 3, 5, 13, 1036537])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20107_404333467 : Nat.Prime 404333467 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 2683, 25117])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20108_22189 : Nat.Prime 22189 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 43, 43])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20108_404289367 : Nat.Prime 404289367 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 13, 113, 45869])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20108_404373961 : Nat.Prime 404373961 := by
  apply prime_by_checked_lucas (a:=21) (fs:=[2, 2, 2, 3, 3, 5, 19, 59119])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20109_21169 : Nat.Prime 21169 := by
  apply prime_by_checked_lucas (a:=13) (fs:=[2, 2, 2, 2, 3, 3, 3, 7, 7])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20109_404330603 : Nat.Prime 404330603 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 13, 19, 41, 19963])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20109_404413159 : Nat.Prime 404413159 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 857, 78649])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20110_20117 : Nat.Prime 20117 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 47, 107])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20110_404371873 : Nat.Prime 404371873 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 2, 3, 3, 3, 419, 1117])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20110_404452327 : Nat.Prime 404452327 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 61, 1105061])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20111_20359 : Nat.Prime 20359 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 3, 3, 3, 13, 29])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20111_404411851 : Nat.Prime 404411851 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 5, 5, 37, 107, 227])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20111_404492791 : Nat.Prime 404492791 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 3, 5, 13, 59, 17579])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20112_22751 : Nat.Prime 22751 := by
  apply prime_by_checked_lucas (a:=21) (fs:=[2, 5, 5, 5, 7, 13])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20112_404449681 : Nat.Prime 404449681 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 3, 5, 1685207])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20112_404535407 : Nat.Prime 404535407 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 11, 109, 168697])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20113_22067 : Nat.Prime 22067 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 11, 17, 59])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20113_404490589 : Nat.Prime 404490589 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 3, 17, 1982797])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20113_404574949 : Nat.Prime 404574949 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 541, 20773])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20114_20563 : Nat.Prime 20563 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 23, 149])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20114_404532319 : Nat.Prime 404532319 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 3, 149, 452497])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20114_404613673 : Nat.Prime 404613673 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 3, 149, 113147])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20115_20681 : Nat.Prime 20681 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 11, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20115_404572429 : Nat.Prime 404572429 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 3, 13, 47, 6131])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20115_404654021 : Nat.Prime 404654021 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5, 19, 47, 139, 163])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20116_20849 : Nat.Prime 20849 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 1303])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20116_404612491 : Nat.Prime 404612491 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 5, 191, 241, 293])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20116_404694421 : Nat.Prime 404694421 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 5, 13, 29, 17891])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20117_21523 : Nat.Prime 21523 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 17, 211])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20117_404652049 : Nat.Prime 404652049 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 2, 2, 2, 3, 8430251])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20117_404735329 : Nat.Prime 404735329 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 3, 3, 79, 17789])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20118_20147 : Nat.Prime 20147 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 7, 1439])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20118_404693659 : Nat.Prime 404693659 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 3, 3, 3, 832703])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20118_404774189 : Nat.Prime 404774189 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 7, 13, 1112017])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20119_20183 : Nat.Prime 20183 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 10091])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20119_404733859 : Nat.Prime 404733859 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 17, 19, 97, 2153])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20119_404814463 : Nat.Prime 404814463 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 13, 5189929])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20120_20173 : Nat.Prime 20173 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 41, 41])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20120_404774107 : Nat.Prime 404774107 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 11, 509, 12049])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20120_404854693 : Nat.Prime 404854693 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 11, 3067081])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20121_20219 : Nat.Prime 20219 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 11, 919])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20121_404814301 : Nat.Prime 404814301 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 5, 5, 11, 61, 2011])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20121_404894981 : Nat.Prime 404894981 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5, 7, 2892107])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20122_21191 : Nat.Prime 21191 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 5, 13, 163])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20122_404853571 : Nat.Prime 404853571 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 5, 11, 408943])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20122_404936197 : Nat.Prime 404936197 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 7, 7, 7, 131, 751])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20123_22807 : Nat.Prime 22807 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 7, 181])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20123_404892199 : Nat.Prime 404892199 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 22494011])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20123_404978059 : Nat.Prime 404978059 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 22498781])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20124_20389 : Nat.Prime 20389 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 1699])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20124_404934863 : Nat.Prime 404934863 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3797, 53323])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20124_405015889 : Nat.Prime 405015889 := by
  apply prime_by_checked_lucas (a:=14) (fs:=[2, 2, 2, 2, 3, 17, 496343])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20125_20129 : Nat.Prime 20129 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 2, 17, 37])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20125_404975371 : Nat.Prime 404975371 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 5, 13499179])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20125_405055879 : Nat.Prime 405055879 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 179, 377147])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20126_20731 : Nat.Prime 20731 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 5, 691])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20126_405015019 : Nat.Prime 405015019 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 137, 492719])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20126_405096733 : Nat.Prime 405096733 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 1657, 6791])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20127_20753 : Nat.Prime 20753 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 1297])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20127_405055249 : Nat.Prime 405055249 := by
  apply prime_by_checked_lucas (a:=17) (fs:=[2, 2, 2, 2, 3, 13, 101, 6427])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20127_405137009 : Nat.Prime 405137009 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 617, 41039])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20128_20399 : Nat.Prime 20399 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 7, 31, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20128_405095857 : Nat.Prime 405095857 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 3, 11, 17, 45131])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20128_405176911 : Nat.Prime 405176911 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 13505897])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20129_20929 : Nat.Prime 20929 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 2, 3, 109])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20129_405135583 : Nat.Prime 405135583 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 47, 1436651])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20129_405217699 : Nat.Prime 405217699 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 67536283])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20130_20177 : Nat.Prime 20177 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 13, 97])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20130_405176593 : Nat.Prime 405176593 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 2, 2, 3, 839, 10061])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20130_405257207 : Nat.Prime 405257207 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 5309, 38167])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20131_20327 : Nat.Prime 20327 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 10163])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20131_405216703 : Nat.Prime 405216703 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 3, 11, 682183])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20131_405297619 : Nat.Prime 405297619 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 11, 43, 142811])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20132_20731 : Nat.Prime 20731 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 5, 691])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20132_405256561 : Nat.Prime 405256561 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 3, 5, 37, 47, 971])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20132_405338287 : Nat.Prime 405338287 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 19, 3555599])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20133_20399 : Nat.Prime 20399 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 7, 31, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20133_405297157 : Nat.Prime 405297157 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 11, 29, 239, 443])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20133_405378221 : Nat.Prime 405378221 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 5, 13, 23, 67789])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20134_22271 : Nat.Prime 22271 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 5, 17, 131])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20134_405335551 : Nat.Prime 405335551 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 3, 5, 5, 19, 142223])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20134_405420361 : Nat.Prime 405420361 := by
  apply prime_by_checked_lucas (a:=19) (fs:=[2, 2, 2, 3, 5, 103, 32801])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20135_20431 : Nat.Prime 20431 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 5, 227])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20135_405377659 : Nat.Prime 405377659 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 3, 3, 7, 1049, 3067])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20135_405458791 : Nat.Prime 405458791 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 5, 11, 73, 16831])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20136_20771 : Nat.Prime 20771 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 5, 31, 67])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20136_405417589 : Nat.Prime 405417589 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 43, 785693])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20136_405499403 : Nat.Prime 405499403 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 7, 7, 7, 11, 17, 29, 109])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20137_21023 : Nat.Prime 21023 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 23, 457])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20137_405457609 : Nat.Prime 405457609 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 3, 149, 113383])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20137_405539929 : Nat.Prime 405539929 := by
  apply prime_by_checked_lucas (a:=23) (fs:=[2, 2, 2, 3, 3, 97, 58067])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20138_20599 : Nat.Prime 20599 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3433])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20138_405498307 : Nat.Prime 405498307 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 139, 601, 809])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20138_405579781 : Nat.Prime 405579781 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 5, 2253221])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20139_20231 : Nat.Prime 20231 := by
  apply prime_by_checked_lucas (a:=29) (fs:=[2, 5, 7, 17, 17])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20139_405538951 : Nat.Prime 405538951 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 3, 5, 5, 2703593])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20139_405619691 : Nat.Prime 405619691 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 5, 7, 59, 98213])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20140_20183 : Nat.Prime 20183 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 10091])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20140_405579277 : Nat.Prime 405579277 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 3, 11266091])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20140_405659923 : Nat.Prime 405659923 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 4463, 15149])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20141_20479 : Nat.Prime 20479 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3413])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20141_405619261 : Nat.Prime 405619261 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 5, 23, 173, 1699])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20141_405700501 : Nat.Prime 405700501 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 3, 5, 5, 5, 307, 881])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20142_20681 : Nat.Prime 20681 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 5, 11, 47])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20142_405659341 : Nat.Prime 405659341 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 3, 3, 3, 3, 5, 27823])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20142_405740987 : Nat.Prime 405740987 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 7, 28981499])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20143_20327 : Nat.Prime 20327 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 10163])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20143_405699979 : Nat.Prime 405699979 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 97, 697079])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20143_405780919 : Nat.Prime 405780919 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 1567, 43159])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20144_20149 : Nat.Prime 20149 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 23, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20144_405740443 : Nat.Prime 405740443 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 67623407])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20144_405821029 : Nat.Prime 405821029 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 3, 33818419])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20145_20147 : Nat.Prime 20147 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 7, 1439])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20145_405780733 : Nat.Prime 405780733 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 3, 3, 3, 7, 373, 1439])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20145_405861317 : Nat.Prime 405861317 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 7, 7, 1439, 1439])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20146_20297 : Nat.Prime 20297 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 43, 59])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20146_405820873 : Nat.Prime 405820873 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 2, 3, 3, 17, 331553])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20146_405901759 : Nat.Prime 405901759 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 3, 17, 1237, 3217])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20147_21121 : Nat.Prime 21121 := by
  apply prime_by_checked_lucas (a:=19) (fs:=[2, 2, 2, 2, 2, 2, 2, 3, 5, 11])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20147_405860341 : Nat.Prime 405860341 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 5, 6764339])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20147_405942877 : Nat.Prime 405942877 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 3, 43, 262237])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20148_21277 : Nat.Prime 21277 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 3, 3, 197])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20148_405900479 : Nat.Prime 405900479 := by
  apply prime_by_checked_lucas (a:=37) (fs:=[2, 43, 359, 13147])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20148_405983329 : Nat.Prime 405983329 := by
  apply prime_by_checked_lucas (a:=7) (fs:=[2, 2, 2, 2, 2, 3, 4228993])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20149_20249 : Nat.Prime 20249 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2531])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20149_405941803 : Nat.Prime 405941803 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 7, 19, 307, 1657])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20149_406022599 : Nat.Prime 406022599 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 3, 43, 174859])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20150_20611 : Nat.Prime 20611 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 5, 229])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20150_405981739 : Nat.Prime 405981739 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 22554541])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20150_406063261 : Nat.Prime 406063261 := by
  apply prime_by_checked_lucas (a:=10) (fs:=[2, 2, 3, 3, 3, 5, 751969])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20151_20287 : Nat.Prime 20287 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 7, 7, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20151_406022363 : Nat.Prime 406022363 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 19, 10684799])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20151_406103239 : Nat.Prime 406103239 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 3, 3, 331, 68161])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20152_20333 : Nat.Prime 20333 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 13, 17, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20152_406062619 : Nat.Prime 406062619 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 13, 5205931])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20152_406143589 : Nat.Prime 406143589 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 33845299])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20153_20707 : Nat.Prime 20707 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 7, 17, 29])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20153_406102549 : Nat.Prime 406102549 := by
  apply prime_by_checked_lucas (a:=6) (fs:=[2, 2, 3, 33841879])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20153_406184269 : Nat.Prime 406184269 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 3, 7, 4835527])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20154_20219 : Nat.Prime 20219 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 11, 919])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20154_406143343 : Nat.Prime 406143343 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 3, 3, 11, 43, 15901])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20154_406224089 : Nat.Prime 406224089 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 317, 160183])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20155_20879 : Nat.Prime 20879 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 11, 13, 73])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20155_406182991 : Nat.Prime 406182991 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 5, 23, 29, 53, 383])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20155_406265059 : Nat.Prime 406265059 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3, 3, 3, 113, 22193])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20156_20287 : Nat.Prime 20287 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 3, 3, 7, 7, 23])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20156_406223893 : Nat.Prime 406223893 := by
  apply prime_by_checked_lucas (a:=5) (fs:=[2, 2, 3, 3, 701, 16097])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20156_406304779 : Nat.Prime 406304779 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 11, 19, 19, 17053])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20157_20443 : Nat.Prime 20443 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 3, 3407])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20157_406264049 : Nat.Prime 406264049 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 2, 2, 2, 431, 58913])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20157_406345249 : Nat.Prime 406345249 := by
  apply prime_by_checked_lucas (a:=11) (fs:=[2, 2, 2, 2, 2, 3, 3, 3, 3, 19, 37, 223])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20158_21107 : Nat.Prime 21107 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 61, 173])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20158_406303699 : Nat.Prime 406303699 := by
  apply prime_by_checked_lucas (a:=3) (fs:=[2, 3, 67717283])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem cert_20158_406386229 : Nat.Prime 406386229 := by
  apply prime_by_checked_lucas (a:=2) (fs:=[2, 2, 3, 33865519])
  · decide
  · decide
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> norm_num
  · decide +kernel
  · decide +kernel

private theorem check_20001_20016 (n : ℕ) (hl : 20001 ≤ n) (hh : n ≤ 20016) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20347, cert_20001_20347, by decide, by decide, cert_20001_399999653, cert_20001_400080349⟩
  · exact ⟨22271, cert_20002_22271, by decide, by decide, cert_20002_400037731, cert_20002_400122277⟩
  · exact ⟨20509, cert_20003_20509, by decide, by decide, cert_20003_400079497, cert_20003_400160521⟩
  · exact ⟨20021, cert_20004_20021, by decide, by decide, cert_20004_400119991, cert_20004_400200041⟩
  · exact ⟨20177, cert_20005_20177, by decide, by decide, cert_20005_400159843, cert_20005_400240207⟩
  · exact ⟨20107, cert_20006_20107, by decide, by decide, cert_20006_400199923, cert_20006_400280149⟩
  · exact ⟨20663, cert_20007_20663, by decide, by decide, cert_20007_400239379, cert_20007_400320719⟩
  · exact ⟨23117, cert_20008_23117, by decide, by decide, cert_20008_400276939, cert_20008_400363189⟩
  · exact ⟨20641, cert_20009_20641, by decide, by decide, cert_20009_400319431, cert_20009_400400731⟩
  · exact ⟨20129, cert_20010_20129, by decide, by decide, cert_20010_400359961, cert_20010_400440239⟩
  · exact ⟨20771, cert_20011_20771, by decide, by decide, cert_20011_400399339, cert_20011_400480903⟩
  · exact ⟨21211, cert_20012_21211, by decide, by decide, cert_20012_400438921, cert_20012_400521367⟩
  · exact ⟨20357, cert_20013_20357, by decide, by decide, cert_20013_400479799, cert_20013_400560539⟩
  · exact ⟨20849, cert_20014_20849, by decide, by decide, cert_20014_400519333, cert_20014_400601059⟩
  · exact ⟨21193, cert_20015_21193, by decide, by decide, cert_20015_400559017, cert_20015_400641433⟩
  · exact ⟨20627, cert_20016_20627, by decide, by decide, cert_20016_400599613, cert_20016_400680899⟩

private theorem check_20017_20032 (n : ℕ) (hl : 20017 ≤ n) (hh : n ≤ 20032) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20051, cert_20017_20051, by decide, by decide, cert_20017_400640221, cert_20017_400720357⟩
  · exact ⟨20857, cert_20018_20857, by decide, by decide, cert_20018_400679449, cert_20018_400761199⟩
  · exact ⟨20149, cert_20019_20149, by decide, by decide, cert_20019_400720193, cert_20019_400800529⟩
  · exact ⟨20063, cert_20020_20063, by decide, by decide, cert_20020_400760317, cert_20020_400840483⟩
  · exact ⟨20089, cert_20021_20089, by decide, by decide, cert_20021_400800331, cert_20021_400880551⟩
  · exact ⟨20551, cert_20022_20551, by decide, by decide, cert_20022_400839911, cert_20022_400921057⟩
  · exact ⟨22697, cert_20023_22697, by decide, by decide, cert_20023_400877809, cert_20023_400963249⟩
  · exact ⟨20029, cert_20024_20029, by decide, by decide, cert_20024_400920523, cert_20024_401000629⟩
  · exact ⟨20479, cert_20025_20479, by decide, by decide, cert_20025_400960121, cert_20025_401041129⟩
  · exact ⟨20507, cert_20026_20507, by decide, by decide, cert_20026_401000143, cert_20026_401081209⟩
  · exact ⟨20323, cert_20027_20323, by decide, by decide, cert_20027_401040379, cert_20027_401121079⟩
  · exact ⟨20177, cert_20028_20177, by decide, by decide, cert_20028_401080579, cert_20028_401160989⟩
  · exact ⟨20759, cert_20029_20759, by decide, by decide, cert_20029_401120053, cert_20029_401201629⟩
  · exact ⟨20233, cert_20030_20233, by decide, by decide, cert_20030_401160637, cert_20030_401241163⟩
  · exact ⟨20101, cert_20031_20101, by decide, by decide, cert_20031_401200829, cert_20031_401281093⟩
  · exact ⟨20261, cert_20032_20261, by decide, by decide, cert_20032_401240731, cert_20032_401321317⟩

private theorem check_20033_20048 (n : ℕ) (hl : 20033 ≤ n) (hh : n ≤ 20048) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20389, cert_20033_20389, by decide, by decide, cert_20033_401280667, cert_20033_401361511⟩
  · exact ⟨20143, cert_20034_20143, by decide, by decide, cert_20034_401320979, cert_20034_401401333⟩
  · exact ⟨20147, cert_20035_20147, by decide, by decide, cert_20035_401361043, cert_20035_401441407⟩
  · exact ⟨20479, cert_20036_20479, by decide, by decide, cert_20036_401400781, cert_20036_401481811⟩
  · exact ⟨20543, cert_20037_20543, by decide, by decide, cert_20037_401440789, cert_20037_401521949⟩
  · exact ⟨20219, cert_20038_20219, by decide, by decide, cert_20038_401481187, cert_20038_401561701⟩
  · exact ⟨20143, cert_20039_20143, by decide, by decide, cert_20039_401521339, cert_20039_401601703⟩
  · exact ⟨20047, cert_20040_20047, by decide, by decide, cert_20040_401561513, cert_20040_401641687⟩
  · exact ⟨21017, cert_20041_21017, by decide, by decide, cert_20041_401600623, cert_20041_401682739⟩
  · exact ⟨20563, cert_20042_20563, by decide, by decide, cert_20042_401641159, cert_20042_401722369⟩
  · exact ⟨20047, cert_20043_20047, by decide, by decide, cert_20043_401681759, cert_20043_401761939⟩
  · exact ⟨20063, cert_20044_20063, by decide, by decide, cert_20044_401721829, cert_20044_401802043⟩
  · exact ⟨20593, cert_20045_20593, by decide, by decide, cert_20045_401761387, cert_20045_401842663⟩
  · exact ⟨20161, cert_20046_20161, by decide, by decide, cert_20046_401801909, cert_20046_401882323⟩
  · exact ⟨20063, cert_20047_20063, by decide, by decide, cert_20047_401842099, cert_20047_401922319⟩
  · exact ⟨20929, cert_20048_20929, by decide, by decide, cert_20048_401881327, cert_20048_401963281⟩

private theorem check_20049_20064 (n : ℕ) (hl : 20049 ≤ n) (hh : n ≤ 20064) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20231, cert_20049_20231, by decide, by decide, cert_20049_401922121, cert_20049_402002681⟩
  · exact ⟨20177, cert_20050_20177, by decide, by decide, cert_20050_401962273, cert_20050_402042727⟩
  · exact ⟨20641, cert_20051_20641, by decide, by decide, cert_20051_402001909, cert_20051_402083293⟩
  · exact ⟨21011, cert_20052_21011, by decide, by decide, cert_20052_402041641, cert_20052_402123767⟩
  · exact ⟨21737, cert_20053_21737, by decide, by decide, cert_20053_402081019, cert_20053_402164599⟩
  · exact ⟨20899, cert_20054_20899, by decide, by decide, cert_20054_402121963, cert_20054_402203869⟩
  · exact ⟨20101, cert_20055_20101, by decide, by decide, cert_20055_402162869, cert_20055_402243181⟩
  · exact ⟨20441, cert_20056_20441, by decide, by decide, cert_20056_402202639, cert_20056_402283633⟩
  · exact ⟨23173, cert_20057_23173, by decide, by decide, cert_20057_402240019, cert_20057_402326479⟩
  · exact ⟨21577, cert_20058_21577, by decide, by decide, cert_20058_402281729, cert_20058_402364999⟩
  · exact ⟨20681, cert_20059_20681, by decide, by decide, cert_20059_402322741, cert_20059_402404221⟩
  · exact ⟨20149, cert_20060_20149, by decide, by decide, cert_20060_402363391, cert_20060_402443809⟩
  · exact ⟨20129, cert_20061_20129, by decide, by decide, cert_20061_402403531, cert_20061_402483911⟩
  · exact ⟨20693, cert_20062_20693, by decide, by decide, cert_20062_402443089, cert_20062_402524599⟩
  · exact ⟨21997, cert_20063_21997, by decide, by decide, cert_20063_402481909, cert_20063_402566029⟩
  · exact ⟨20479, cert_20064_20479, by decide, by decide, cert_20064_402523553, cert_20064_402604639⟩

private theorem check_20065_20080 (n : ℕ) (hl : 20065 ≤ n) (hh : n ≤ 20080) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20129, cert_20065_20129, by decide, by decide, cert_20065_402564031, cert_20065_402644419⟩
  · exact ⟨21577, cert_20066_21577, by decide, by decide, cert_20066_402602713, cert_20066_402685999⟩
  · exact ⟨20231, cert_20067_20231, by decide, by decide, cert_20067_402644191, cert_20067_402724787⟩
  · exact ⟨21647, cert_20068_21647, by decide, by decide, cert_20068_402682909, cert_20068_402766339⟩
  · exact ⟨20113, cert_20069_20113, by decide, by decide, cert_20069_402724579, cert_20069_402804943⟩
  · exact ⟨20233, cert_20070_20233, by decide, by decide, cert_20070_402764597, cert_20070_402845203⟩
  · exact ⟨20717, cert_20071_20717, by decide, by decide, cert_20071_402804253, cert_20071_402885829⟩
  · exact ⟨21613, cert_20072_21613, by decide, by decide, cert_20072_402843499, cert_20072_402926869⟩
  · exact ⟨20149, cert_20073_20149, by decide, by decide, cert_20073_402885107, cert_20073_402965551⟩
  · exact ⟨20393, cert_20074_20393, by decide, by decide, cert_20074_402925009, cert_20074_403005943⟩
  · exact ⟨21193, cert_20075_21193, by decide, by decide, cert_20075_402964357, cert_20075_403046893⟩
  · exact ⟨20129, cert_20076_20129, by decide, by decide, cert_20076_403005571, cert_20076_403085981⟩
  · exact ⟨23561, cert_20077_23561, by decide, by decide, cert_20077_403042291, cert_20077_403129567⟩
  · exact ⟨20269, cert_20078_20269, by decide, by decide, cert_20078_403085737, cert_20078_403166431⟩
  · exact ⟨20443, cert_20079_20443, by decide, by decide, cert_20079_403125719, cert_20079_403206763⟩
  · exact ⟨20759, cert_20080_20759, by decide, by decide, cert_20080_403165561, cert_20080_403247239⟩

private theorem check_20081_20096 (n : ℕ) (hl : 20081 ≤ n) (hh : n ≤ 20096) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20899, cert_20081_20899, by decide, by decide, cert_20081_403205581, cert_20081_403287541⟩
  · exact ⟨20143, cert_20082_20143, by decide, by decide, cert_20082_403246499, cert_20082_403326949⟩
  · exact ⟨20939, cert_20083_20939, by decide, by decide, cert_20083_403285867, cert_20083_403367911⟩
  · exact ⟨20959, cert_20084_20959, by decide, by decide, cert_20084_403326013, cert_20084_403408099⟩
  · exact ⟨20261, cert_20085_20261, by decide, by decide, cert_20085_403366879, cert_20085_403447571⟩
  · exact ⟨20231, cert_20086_20231, by decide, by decide, cert_20086_403407079, cert_20086_403487713⟩
  · exact ⟨20233, cert_20087_20233, by decide, by decide, cert_20087_403447249, cert_20087_403527889⟩
  · exact ⟨21317, cert_20088_21317, by decide, by decide, cert_20088_403486339, cert_20088_403569149⟩
  · exact ⟨20333, cert_20089_20333, by decide, by decide, cert_20089_403527499, cert_20089_403608343⟩
  · exact ⟨20551, cert_20090_20551, by decide, by decide, cert_20090_403567459, cert_20090_403648741⟩
  · exact ⟨20731, cert_20091_20731, by decide, by decide, cert_20091_403607459, cert_20091_403689103⟩
  · exact ⟨22091, cert_20092_22091, by decide, by decide, cert_20092_403646281, cert_20092_403730647⟩
  · exact ⟨20599, cert_20093_20599, by decide, by decide, cert_20093_403687957, cert_20093_403769341⟩
  · exact ⟨20173, cert_20094_20173, by decide, by decide, cert_20094_403728569, cert_20094_403809103⟩
  · exact ⟨21347, cert_20095_21347, by decide, by decide, cert_20095_403767583, cert_20095_403850467⟩
  · exact ⟨21169, cert_20096_21169, by decide, by decide, cert_20096_403807951, cert_20096_403890481⟩

private theorem check_20097_20112 (n : ℕ) (hl : 20097 ≤ n) (hh : n ≤ 20112) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20333, cert_20097_20333, by decide, by decide, cert_20097_403848979, cert_20097_403929839⟩
  · exact ⟨20747, cert_20098_20747, by decide, by decide, cert_20098_403888759, cert_20098_403970449⟩
  · exact ⟨20521, cert_20099_20521, by decide, by decide, cert_20099_403929181, cert_20099_404010421⟩
  · exact ⟨20333, cert_20100_20333, by decide, by decide, cert_20100_403969567, cert_20100_404050433⟩
  · exact ⟨20789, cert_20101_20789, by decide, by decide, cert_20101_404009311, cert_20101_404091091⟩
  · exact ⟨20323, cert_20102_20323, by decide, by decide, cert_20102_404049979, cert_20102_404130829⟩
  · exact ⟨20219, cert_20103_20219, by decide, by decide, cert_20103_404090287, cert_20103_404170931⟩
  · exact ⟨20333, cert_20104_20333, by decide, by decide, cert_20104_404130379, cert_20104_404211253⟩
  · exact ⟨20479, cert_20105_20479, by decide, by decide, cert_20105_404170441, cert_20105_404251609⟩
  · exact ⟨21529, cert_20106_21529, by decide, by decide, cert_20106_404209601, cert_20106_404292871⟩
  · exact ⟨21911, cert_20107_21911, by decide, by decide, cert_20107_404249431, cert_20107_404333467⟩
  · exact ⟨22189, cert_20108_22189, by decide, by decide, cert_20108_404289367, cert_20108_404373961⟩
  · exact ⟨21169, cert_20109_21169, by decide, by decide, cert_20109_404330603, cert_20109_404413159⟩
  · exact ⟨20117, cert_20110_20117, by decide, by decide, cert_20110_404371873, cert_20110_404452327⟩
  · exact ⟨20359, cert_20111_20359, by decide, by decide, cert_20111_404411851, cert_20111_404492791⟩
  · exact ⟨22751, cert_20112_22751, by decide, by decide, cert_20112_404449681, cert_20112_404535407⟩

private theorem check_20113_20128 (n : ℕ) (hl : 20113 ≤ n) (hh : n ≤ 20128) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨22067, cert_20113_22067, by decide, by decide, cert_20113_404490589, cert_20113_404574949⟩
  · exact ⟨20563, cert_20114_20563, by decide, by decide, cert_20114_404532319, cert_20114_404613673⟩
  · exact ⟨20681, cert_20115_20681, by decide, by decide, cert_20115_404572429, cert_20115_404654021⟩
  · exact ⟨20849, cert_20116_20849, by decide, by decide, cert_20116_404612491, cert_20116_404694421⟩
  · exact ⟨21523, cert_20117_21523, by decide, by decide, cert_20117_404652049, cert_20117_404735329⟩
  · exact ⟨20147, cert_20118_20147, by decide, by decide, cert_20118_404693659, cert_20118_404774189⟩
  · exact ⟨20183, cert_20119_20183, by decide, by decide, cert_20119_404733859, cert_20119_404814463⟩
  · exact ⟨20173, cert_20120_20173, by decide, by decide, cert_20120_404774107, cert_20120_404854693⟩
  · exact ⟨20219, cert_20121_20219, by decide, by decide, cert_20121_404814301, cert_20121_404894981⟩
  · exact ⟨21191, cert_20122_21191, by decide, by decide, cert_20122_404853571, cert_20122_404936197⟩
  · exact ⟨22807, cert_20123_22807, by decide, by decide, cert_20123_404892199, cert_20123_404978059⟩
  · exact ⟨20389, cert_20124_20389, by decide, by decide, cert_20124_404934863, cert_20124_405015889⟩
  · exact ⟨20129, cert_20125_20129, by decide, by decide, cert_20125_404975371, cert_20125_405055879⟩
  · exact ⟨20731, cert_20126_20731, by decide, by decide, cert_20126_405015019, cert_20126_405096733⟩
  · exact ⟨20753, cert_20127_20753, by decide, by decide, cert_20127_405055249, cert_20127_405137009⟩
  · exact ⟨20399, cert_20128_20399, by decide, by decide, cert_20128_405095857, cert_20128_405176911⟩

private theorem check_20129_20144 (n : ℕ) (hl : 20129 ≤ n) (hh : n ≤ 20144) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20929, cert_20129_20929, by decide, by decide, cert_20129_405135583, cert_20129_405217699⟩
  · exact ⟨20177, cert_20130_20177, by decide, by decide, cert_20130_405176593, cert_20130_405257207⟩
  · exact ⟨20327, cert_20131_20327, by decide, by decide, cert_20131_405216703, cert_20131_405297619⟩
  · exact ⟨20731, cert_20132_20731, by decide, by decide, cert_20132_405256561, cert_20132_405338287⟩
  · exact ⟨20399, cert_20133_20399, by decide, by decide, cert_20133_405297157, cert_20133_405378221⟩
  · exact ⟨22271, cert_20134_22271, by decide, by decide, cert_20134_405335551, cert_20134_405420361⟩
  · exact ⟨20431, cert_20135_20431, by decide, by decide, cert_20135_405377659, cert_20135_405458791⟩
  · exact ⟨20771, cert_20136_20771, by decide, by decide, cert_20136_405417589, cert_20136_405499403⟩
  · exact ⟨21023, cert_20137_21023, by decide, by decide, cert_20137_405457609, cert_20137_405539929⟩
  · exact ⟨20599, cert_20138_20599, by decide, by decide, cert_20138_405498307, cert_20138_405579781⟩
  · exact ⟨20231, cert_20139_20231, by decide, by decide, cert_20139_405538951, cert_20139_405619691⟩
  · exact ⟨20183, cert_20140_20183, by decide, by decide, cert_20140_405579277, cert_20140_405659923⟩
  · exact ⟨20479, cert_20141_20479, by decide, by decide, cert_20141_405619261, cert_20141_405700501⟩
  · exact ⟨20681, cert_20142_20681, by decide, by decide, cert_20142_405659341, cert_20142_405740987⟩
  · exact ⟨20327, cert_20143_20327, by decide, by decide, cert_20143_405699979, cert_20143_405780919⟩
  · exact ⟨20149, cert_20144_20149, by decide, by decide, cert_20144_405740443, cert_20144_405821029⟩

private theorem check_20145_20158 (n : ℕ) (hl : 20145 ≤ n) (hh : n ≤ 20158) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  interval_cases n
  · exact ⟨20147, cert_20145_20147, by decide, by decide, cert_20145_405780733, cert_20145_405861317⟩
  · exact ⟨20297, cert_20146_20297, by decide, by decide, cert_20146_405820873, cert_20146_405901759⟩
  · exact ⟨21121, cert_20147_21121, by decide, by decide, cert_20147_405860341, cert_20147_405942877⟩
  · exact ⟨21277, cert_20148_21277, by decide, by decide, cert_20148_405900479, cert_20148_405983329⟩
  · exact ⟨20249, cert_20149_20249, by decide, by decide, cert_20149_405941803, cert_20149_406022599⟩
  · exact ⟨20611, cert_20150_20611, by decide, by decide, cert_20150_405981739, cert_20150_406063261⟩
  · exact ⟨20287, cert_20151_20287, by decide, by decide, cert_20151_406022363, cert_20151_406103239⟩
  · exact ⟨20333, cert_20152_20333, by decide, by decide, cert_20152_406062619, cert_20152_406143589⟩
  · exact ⟨20707, cert_20153_20707, by decide, by decide, cert_20153_406102549, cert_20153_406184269⟩
  · exact ⟨20219, cert_20154_20219, by decide, by decide, cert_20154_406143343, cert_20154_406224089⟩
  · exact ⟨20879, cert_20155_20879, by decide, by decide, cert_20155_406182991, cert_20155_406265059⟩
  · exact ⟨20287, cert_20156_20287, by decide, by decide, cert_20156_406223893, cert_20156_406304779⟩
  · exact ⟨20443, cert_20157_20443, by decide, by decide, cert_20157_406264049, cert_20157_406345249⟩
  · exact ⟨21107, cert_20158_21107, by decide, by decide, cert_20158_406303699, cert_20158_406386229⟩

/-- Checked witnesses in the finite range immediately below the open tail. -/
theorem finite_half_square_witnesses (n : ℕ) (hn : 20000 < n) (hu : n ≤ 20158) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (n^2-n-p).Prime ∧ (n^2+n+p).Prime := by
  by_cases h20016 : n ≤ 20016
  · exact check_20001_20016 n (by omega) h20016
  by_cases h20032 : n ≤ 20032
  · exact check_20017_20032 n (by omega) h20032
  by_cases h20048 : n ≤ 20048
  · exact check_20033_20048 n (by omega) h20048
  by_cases h20064 : n ≤ 20064
  · exact check_20049_20064 n (by omega) h20064
  by_cases h20080 : n ≤ 20080
  · exact check_20065_20080 n (by omega) h20080
  by_cases h20096 : n ≤ 20096
  · exact check_20081_20096 n (by omega) h20096
  by_cases h20112 : n ≤ 20112
  · exact check_20097_20112 n (by omega) h20112
  by_cases h20128 : n ≤ 20128
  · exact check_20113_20128 n (by omega) h20128
  by_cases h20144 : n ≤ 20144
  · exact check_20129_20144 n (by omega) h20144
  exact check_20145_20158 n (by omega) hu


/-- When three divides n, the witness only needs the common trial division test. -/
def H1 : Prop := ∀ n : ℕ, 20158 < n → 3 ∣ n →
    ∃ p : ℕ, n + 1 < p ∧ p < 2 * n ∧ (∀ q : ℕ, 1 < q → q ≤ n →
        let x : ZMod q := n
        let y : ZMod q := p
        y ≠ 0 ∧ x^2-x-y ≠ 0 ∧ x^2+x+y ≠ 0)

/-- Otherwise candidates lie in the single residue class p ≡ -n modulo three. -/
def H2 : Prop := ∀ n : ℕ, 20158 < n → ¬ 3 ∣ n →
    ∃ p : ℕ, n + 1 < p ∧ p < 2 * n ∧ 3 ∣ n + p ∧ (∀ q : ℕ, 1 < q → q ≤ n →
        let x : ZMod q := n
        let y : ZMod q := p
        y ≠ 0 ∧ x^2-x-y ≠ 0 ∧ x^2+x+y ≠ 0)

theorem main : H1 → H2 → OMA.R_OeisA219023_conjecture_4_R1.H2 := by
  intro h1 h2 n hn
  by_cases hu : n ≤ 20158
  · exact finite_half_square_witnesses n hn hu
  have ht : 20158 < n := by omega
  have hw : ∃ p : ℕ, n + 1 < p ∧ p < 2 * n ∧ admissible n p := by
    by_cases h : 3 ∣ n
    · exact h1 n ht h
    · obtain ⟨p, hp, hu, _, ha⟩ := h2 n ht h
      exact ⟨p, hp, hu, ha⟩
  obtain ⟨p, hp, hu, ha⟩ := hw
  have hl : n < p := by omega
  obtain ⟨hp', hm, ha'⟩ := (half_square_witness_iff (by omega) hl hu).mpr ⟨hp, ha⟩
  exact ⟨p, hp', hl, hu, hm, ha'⟩

end OMA.R_OeisA219023_conjecture_4_R1_H2_R2
