import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H4
-- Credit: @sarrazola
-- Original reduction prepared by the owner’s Claude Code team; reviewed and submitted with Codex.

/-!
The sources of 31, 223 and 607 and the abundancy budget, for the part of k that is
1 modulo 3.

The primes 31, 223 and 607 divide n exactly once, so each of them divides exactly one
factor 1+b^e of the unitary divisor sum 2n. The first step says where that factor comes
from. It is not 1+2^a, because 2 has odd order 5, 37 and 303 modulo these primes, and it
is not 1+p for one of the small simple primes, by inspection. Every other prime of n is
at least 2100, so the source is a prime of n that is at least 2100.

The second step is uniqueness: an odd prime that divides n at most once divides at most
one factor 1+b^e of the unitary divisor sum, since r^2 would otherwise divide 2n.

The third step is the abundancy budget. Dividing the unitary divisor sum 2n by n gives the product of
1+1/b^e over the prime powers of n, which is 2. The seven simple primes 3, 5, 7, 19, 31,
223 and 607 contribute 2^23/(31*223*607), so the seed 1+1/2^a, the repeated primes and
the other simple primes together contribute exactly 31*223*607/2^22 = 4196191/4194304.

The fourth step keeps the bound with these facts added.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

/-- The sources of 31, 223 and 607 are primes of n that are at least 2100. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ)) →
    ∀ s ∈ ({31, 223, 607} : Finset ℕ), s ∣ n →
      ∃ b ∈ n.primeFactors, 2100 ≤ b ∧ s ∣ 1 + b ^ n.factorization b

/-- Unique source: an odd prime dividing n at most once divides at most one factor. -/
def H2 : Prop :=
  ∀ n r : ℕ, Erdos1052.IsUnitaryPerfect n → r.Prime → r ≠ 2 → n.factorization r ≤ 1 →
    ∀ b ∈ n.primeFactors, ∀ c ∈ n.primeFactors, b ≠ c →
      r ∣ 1 + b ^ n.factorization b → ¬ r ∣ 1 + c ^ n.factorization c

/-- The abundancy budget left by the seven small simple primes. -/
def H3 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → (∀ q ∈ S, 2100 ≤ q) →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 1 ≤ padicValNat 2 n →
    (1 + 1 / (2 : ℚ) ^ padicValNat 2 n) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z)) *
      ∏ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 + 1 / (p : ℚ)) =
      4196191 / 4194304

/-- The part of k that is 1 modulo 3, with the sources of 31, 223 and 607 and the
abundancy budget. -/
def H4 : Prop :=
  ∀ z r p : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    p ∣ 2^a+1 → r ≤ 19 →
    let d := orderOf (-((2 : ZMod p)^(2^r)))
    1 < d → Odd d → d ∣ p-1 → d ∣ a/2^r →
    (∀ q : ℕ, q.Prime → q ∣ (a/2^r)/d → q ∣ 2^a+1 → q ∈ S) →
    (∀ b ∈ n.primeFactors, b ≠ 5 → ¬ 3 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 19 → ¬ 5 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 223 → ¬ 7 ∣ 1+b^n.factorization b) →
    (∀ b ∈ n.primeFactors, b ≠ 607 → ¬ 19 ∣ 1+b^n.factorization b) →
    a + 1 = 23 + ∑ z ∈ S, (1 + z ^ n.factorization z).factorization 2 +
      ∑ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S),
        (1 + p).factorization 2 →
    (∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c) →
    (1 + 1 / (2 : ℚ) ^ a) * (∏ z ∈ S, (1 + 1 / (z : ℚ) ^ n.factorization z)) *
      ∏ p ∈ n.primeFactors \ insert 2 ({3, 5, 7, 19, 31, 223, 607} ∪ S), (1 + 1 / (p : ℚ)) =
      4196191 / 4194304 →
      let k := (a/2^r)/d
      let T := k.primeFactors.filter (fun q => ¬(q%3=2 ∧ q ∣ 2^a+1))
      (∏ q ∈ T.filter (fun q => q%3=1), q^k.factorization q) ≤ K

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 z r p
  obtain ⟨K, bound⟩ := h4 z r p
  refine ⟨K, ?_⟩
  intro n hn a S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf seedp r19 d d1 dodd dp1 ddiv pure sup3 sup5 sup7 sup19 bal
  have n0 : n ≠ 0 := hn.2.ne'
  have big : ∀ q ∈ S, 2100 ≤ q := fun w hw => zlo.trans (zm w hw)
  have small (x : ℕ) (hx : x < 2100) : x ∉ S := fun xm => absurd hx (not_lt.mpr (big x xm))
  have once (x : ℕ) (hx : x.Prime) (x2 : x ≠ 2) (lo : x < 2100) : n.factorization x ≤ 1 := by
    have nsq : ¬ x ^ 2 ∣ n := fun sq => small x lo ((hS x).mpr ⟨hx, x2, sq⟩)
    by_contra hi
    push Not at hi
    exact nsq ((hx.pow_dvd_iff_le_factorization n0).mpr hi)
  have src : ∀ s ∈ ({31, 223, 607} : Finset ℕ), ∃ b ∈ n.primeFactors, 2100 ≤ b ∧
      s ∣ 1 + b ^ n.factorization b ∧
      ∀ c ∈ n.primeFactors, c ≠ b → ¬ s ∣ 1 + c ^ n.factorization c := by
    intro s hs
    have sp : s.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> norm_num
    have s2 : s ≠ 2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    have slo : s < 2100 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> decide
    have sn : s ∣ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact h31
      · exact h223
      · exact h607
    obtain ⟨b, bm, blo, bd⟩ := h1 n hn S hS big excl s hs sn
    exact ⟨b, bm, blo, bd, fun c cm cb =>
      h2 n s hn sp s2 (once s sp s2 slo) b bm c cm (Ne.symm cb) bd⟩
  exact bound n hn S hS ns low rat h3' h5 h7 h19 h31 h223 h607 excl h16 rem age rank mass card
    zin zm zlo zhi pin phi nf seedp r19 d1 dodd dp1 ddiv pure sup3 sup5 sup7 sup19 bal src
    (h3 n hn S hS big h3' h5 h7 h19 h31 h223 h607 (le_trans (by norm_num) age))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
