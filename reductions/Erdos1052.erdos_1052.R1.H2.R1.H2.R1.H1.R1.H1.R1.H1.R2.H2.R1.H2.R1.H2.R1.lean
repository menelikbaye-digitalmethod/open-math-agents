import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2
-- Credit: @sarrazola

/-!
Seed purity, unique suppliers and the 2-adic balance, for the unmarked primes of t
that are 1 modulo 3.

Write a for the exponent of two in n and t = a/2^r for its odd part. The first
step is a lifting-the-exponent fact. A simple odd prime p of a unitary perfect
number that divides 2^a+1 cannot divide a. If p divided a, Fermat would put p
into 2^(a/p)+1 and lifting the exponent would put p^2 into 2^a+1, which divides
n. So every prime of t that divides the seed is repeated, that is, lies in S.

The second step is the unique-supplier principle. If an odd prime r divides n
exactly once and a simple prime s of n has r dividing s+1, then r divides no
other factor 1+b^e of the unitary divisor sum, since r^2 would then divide 2n.
In this branch 3, 5, 7 and 19 are simple and are supplied by the simple primes
5, 19, 223 and 607.

The third step is the 2-adic balance of the unitary divisor sum. Every odd
factor 1+b^e is even and 1+2^a is odd, so a+1 is the sum of the 2-adic
valuations of the odd factors. The seven simple primes 3, 5, 7, 19, 31, 223 and
607 contribute 2+1+3+2+5+5+5 = 23, the repeated primes contribute their own
terms, and every other odd prime is simple.

The fourth step keeps the bound on the unmarked part of t that is 1 modulo 3,
with these restrictions added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

/-- The seed 2^a+1 divides a unitary perfect number with a positive exponent of two. -/
theorem seed_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (pos : 0 < padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have prod := prod_eq_two_mul h
  have two : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat pos, h.2.ne'⟩
  have d : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    prod ▸ Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) two
  rw [Nat.factorization_def n Nat.prime_two, Nat.add_comm] at d
  have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
  have cop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h2 => by
      have := (Nat.dvd_add_right even).mp h2
      omega)).symm
  exact cop.dvd_of_dvd_mul_left d

/-- Seed purity: a simple odd prime dividing the seed does not divide the exponent of two. -/
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p.Prime → p ≠ 2 → n.factorization p = 1 →
    p ∣ 2 ^ padicValNat 2 n + 1 → ¬ p ∣ padicValNat 2 n

/-- Unique supplier: a simple odd prime supplied by one simple prime divides no other factor. -/
def H2 : Prop :=
  ∀ n r s : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r = 1 →
    s ∈ n.primeFactors → n.factorization s = 1 → r ∣ s + 1 →
    ∀ b ∈ n.primeFactors, b ≠ s → ¬ r ∣ 1 + b ^ n.factorization b

/-- The 2-adic balance of the unitary divisor sum when every repeated prime is at least 2100. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2

/-- The unmarked primes of t that are 1 modulo 3, with purity, the unique suppliers and the
2-adic balance. -/
def H4 : Prop :=
  ∀ z r p : ℕ, ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    ¬ Squarefree (n/2^a) → (∀ q ∈ S, 128 ≤ q ∧ S.card+3 ≤ q) →
    (∏ q ∈ S, (((q:ℚ)+1)/((q:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    16 ∣ a → a%64 ≠ 32 → 48 ≤ a → padicValNat 2 a = r →
    5001/5000 < (∏ q ∈ S, (1+5/(q:ℚ))) → S.card ≤ 44 →
    z ∈ S → (∀ w ∈ S, z ≤ w) → 2100 ≤ z → z < 1100108 →
    p ∈ S → p ≤ 2000000 → ¬ p ∣ Nat.fermatNumber r →
    ¬ p ∣ 2^a+1 →
    p^n.factorization p ∣ ∏ b ∈ (n.primeFactors.erase 2).erase p, (1+b^n.factorization b) →
    (∀ q : ℕ, q.Prime → q ∣ a/2^r → q ∣ 2^a+1 → q ∈ S) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
      let t := a/2^r
      let T := t.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3=1), q^t.factorization q) ≤ U

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 z r p
  obtain ⟨U, bound⟩ := h4 z r p
  refine ⟨U, ?_⟩
  intro n hn a S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf miss supply
  have pos : 0 < padicValNat 2 n := lt_of_lt_of_le (by decide) age
  have n0 : n ≠ 0 := hn.2.ne'
  have notS (x : ℕ) (hx : x < 2100) : x ∉ S := fun xm =>
    absurd hx (not_lt.mpr (zlo.trans (zm x xm)))
  have simple (x : ℕ) (hx : x.Prime) (x2 : x ≠ 2) (lo : x < 2100) (hd : x ∣ n) :
      n.factorization x = 1 := by
    have nsq : ¬ x ^ 2 ∣ n := fun sq => notS x lo ((hS x).mpr ⟨hx, x2, sq⟩)
    have lo1 := hx.factorization_pos_of_dvd n0 hd
    have hi : ¬ 2 ≤ n.factorization x := fun le =>
      nsq ((hx.pow_dvd_iff_le_factorization n0).mpr le)
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
  have mem (x : ℕ) (hx : x.Prime) (hd : x ∣ n) : x ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hx, hd, n0⟩
  have pure : ∀ q : ℕ, q.Prime → q ∣ padicValNat 2 n / 2 ^ r →
      q ∣ 2 ^ padicValNat 2 n + 1 → q ∈ S := by
    intro q hq ht hs
    by_contra out
    have q2 : q ≠ 2 := by
      rintro rfl
      have even : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 pos.ne'
      exact absurd ((Nat.dvd_add_right even).mp hs) (by decide)
    have qn : q ∣ n := hs.trans (seed_dvd hn pos)
    have nsq : ¬ q ^ 2 ∣ n := fun sq => out ((hS q).mpr ⟨hq, q2, sq⟩)
    have lo1 := hq.factorization_pos_of_dvd n0 qn
    have hi : ¬ 2 ≤ n.factorization q := fun le =>
      nsq ((hq.pow_dvd_iff_le_factorization n0).mpr le)
    have one : n.factorization q = 1 := le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hi)) lo1
    have ra : 2 ^ r ∣ padicValNat 2 n := by
      rw [← rank]
      exact pow_padicValNat_dvd
    exact h1 n q hn hq q2 one hs (ht.trans (Nat.div_dvd_of_dvd ra))
  have p223 : Nat.Prime 223 := by norm_num
  have p607 : Nat.Prime 607 := by norm_num
  have p19 : Nat.Prime 19 := by norm_num
  have p7 : Nat.Prime 7 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have e3 := simple 3 Nat.prime_three (by decide) (by decide) h3'
  have e5 := simple 5 p5 (by decide) (by decide) h5
  have e7 := simple 7 p7 (by decide) (by decide) h7
  have e19 := simple 19 p19 (by decide) (by decide) h19
  have e223 := simple 223 p223 (by decide) (by decide) h223
  have e607 := simple 607 p607 (by decide) (by decide) h607
  exact bound n hn S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf miss supply pure
    (h2 n 3 5 hn Nat.prime_three (by decide) e3 (mem 5 p5 h5) e5 (by decide))
    (h2 n 5 19 hn p5 (by decide) e5 (mem 19 p19 h19) e19 (by decide))
    (h2 n 7 223 hn p7 (by decide) e7 (mem 223 p223 h223) e223 (by decide))
    (h2 n 19 607 hn p19 (by decide) e19 (mem 607 p607 h607) e607 (by decide))
    (h3 n hn S hS (fun w hw => zlo.trans (zm w hw)) h3' h5 h7 h19 h31 h223 h607
      (le_trans (by norm_num) age))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H2_R1
