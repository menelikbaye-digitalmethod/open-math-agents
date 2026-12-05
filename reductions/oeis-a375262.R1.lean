import OMAStatements.S_oeis_a375262
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a375262_R1

/-!
# Reduction of `oeis-a375262` (Range of `σ(m) / φ(m)` on Positive Integers)

We formalize a multiplicative squarefree prime-product reduction (`H1 → H2 → main`) of
Zhi-Wei Sun's conjecture (`∀ r : ℚ, 1 ≤ r → ∃ m > 0, r = σ(m) / φ(m)`), building on
`@studer`'s formalization note `#155104` and Max Alekseyev's squarefree strengthening on MO 476578:
1. **Coprime Multiplicativity (`sum_divisors_mul_of_coprime`, `sigma_div_totient_mul`):**
   Proves `σ(a * b) = σ(a) * σ(b)` and `σ(a * b) / φ(a * b) = (σ(a) / φ(a)) * (σ(b) / φ(b))`
   for coprime positive integers `a, b`.
2. **Exact Squarefree Prime-Product Formula (`sigma_div_totient_prod_primes`):**
   For every finite set `s` of primes, `m = ∏ p ∈ s, p` satisfies `0 < m` and
   `σ(m) / φ(m) = ∏ p ∈ s, (p + 1) / (p - 1)`.
3. **Greedy Prime-Prefix Reduction (`H1 → H2 → main`):**
   Completely eliminates `Nat.divisors` and `Nat.totient` from both hypotheses, reducing `main` to:
   - `H1`: Euler's 1737 divergence of `∏_{k < N} (p_k + 1) / (p_k - 1)` (provable classical theorem).
   - `H2`: Open large-prime squarefree representation of small rationals `1 < r < (P + 1) / (P - 1)`
     using only primes `q ≥ P`.
-/

/-- Coprime multiplicativity of the sum-of-divisors function `σ`. -/
lemma sum_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, d) = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hbij : (∑ p ∈ a.divisors ×ˢ b.divisors, p.1 * p.2) = ∑ d ∈ (a * b).divisors, d := by
    refine Finset.sum_nbij' (fun p => p.1 * p.2) (fun d => (Nat.gcd d a, Nat.gcd d b))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨d₁, d₂⟩ hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      simp only [Nat.mem_divisors]
      exact ⟨mul_dvd_mul hp.1.1 hp.2.1, mul_ne_zero ha hb⟩
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      simp only [Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right d a, ha⟩, ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · rintro ⟨d₁, d₂⟩ hp
      simp only [Finset.mem_product, Nat.mem_divisors] at hp
      have hcop2a : Nat.Coprime d₂ a := (hcop.symm.coprime_dvd_left hp.2.1)
      have hcop1b : Nat.Coprime d₁ b := (hcop.coprime_dvd_left hp.1.1)
      ext
      · dsimp only
        rw [hcop2a.gcd_mul_right_cancel d₁, Nat.gcd_eq_left hp.1.1]
      · dsimp only
        rw [mul_comm d₁ d₂, hcop1b.gcd_mul_right_cancel d₂, Nat.gcd_eq_left hp.2.1]
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      dsimp only
      rw [← hcop.gcd_mul d, Nat.gcd_eq_left hd.1]
  rw [← hbij, Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.mul_sum]

/-- Coprime multiplicativity of the rational ratio `σ(m) / φ(m)`. -/
lemma sigma_div_totient_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    ((∑ d ∈ (a * b).divisors, d : ℕ) : ℚ) / ((a * b).totient : ℚ) =
      (((∑ d ∈ a.divisors, d : ℕ) : ℚ) / (a.totient : ℚ)) *
      (((∑ d ∈ b.divisors, d : ℕ) : ℚ) / (b.totient : ℚ)) := by
  rw [sum_divisors_mul_of_coprime hcop, Nat.totient_mul hcop]
  push_cast
  ring

/-- Value of `σ(p) / φ(p)` at a prime `p`. -/
lemma sigma_div_totient_prime {p : ℕ} (hp : p.Prime) :
    ((∑ d ∈ p.divisors, d : ℕ) : ℚ) / (p.totient : ℚ) = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hdiv : (∑ d ∈ p.divisors, d) = p + 1 := by
    rw [hp.divisors, Finset.sum_pair hp.ne_one.symm]
    omega
  have htot : p.totient = p - 1 := Nat.totient_prime hp
  have hp1 : 1 ≤ p := hp.one_le
  rw [hdiv, htot, Nat.cast_sub hp1]
  push_cast
  rfl

/-- Exact squarefree prime-product formula: for any finite set `s` of primes, `m = ∏ p ∈ s, p`
is positive and satisfies `σ(m) / φ(m) = ∏ p ∈ s, (p + 1) / (p - 1)`. -/
lemma sigma_div_totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    0 < ∏ p ∈ s, p ∧
      ((∑ d ∈ (∏ p ∈ s, p).divisors, d : ℕ) : ℚ) / ((∏ p ∈ s, p).totient : ℚ) =
        ∏ p ∈ s, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | @insert p s hp_not_mem ih =>
    have hp : p.Prime := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    obtain ⟨hprod_pos, hprod_eq⟩ := ih hs'
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      have haux : ∀ t : Finset ℕ, p ∉ t → (∀ q ∈ t, q.Prime) → Nat.Coprime p (∏ q ∈ t, q) := by
        intro t
        induction t using Finset.induction with
        | empty => intro _ _; simp
        | @insert q t hq_not_mem ih_t =>
          intro hp_not ht_prime
          rw [Finset.prod_insert hq_not_mem]
          have hq_prime : q.Prime := ht_prime q (Finset.mem_insert_self q t)
          have hpq : p ≠ q := fun h => hp_not (h ▸ Finset.mem_insert_self q t)
          have hcop_q : Nat.Coprime p q := (Nat.coprime_primes hp hq_prime).mpr hpq
          have hcop_t : Nat.Coprime p (∏ r ∈ t, r) := ih_t
            (fun h => hp_not (Finset.mem_insert_of_mem h))
            (fun r hr => ht_prime r (Finset.mem_insert_of_mem hr))
          exact hcop_q.mul_right hcop_t
      exact haux s hp_not_mem hs'
    rw [Finset.prod_insert hp_not_mem, Finset.prod_insert hp_not_mem]
    refine ⟨Nat.mul_pos hp.pos hprod_pos, ?_⟩
    rw [sigma_div_totient_mul hcop, sigma_div_totient_prime hp, hprod_eq]

/-- For every prime `p`, `1 < (p + 1 : ℚ) / (p - 1 : ℚ)`. -/
lemma one_lt_prime_ratio {p : ℕ} (hp : p.Prime) :
    (1 : ℚ) < ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hden : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [lt_div_iff₀ hden]
  linarith

/-- Hypothesis `H1` (Euler's 1737 Divergence of `∏_{k < N} (p_k + 1) / (p_k - 1)` —
provable classical theorem): the partial products over the first `N` primes are unbounded. -/
def H1 : Prop :=
  ∀ R : ℚ, ∃ N : ℕ,
    R ≤ ∏ k ∈ Finset.range N, (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1))

/-- Hypothesis `H2` (Open Large-Prime Squarefree Representation of Small Rationals):
for every prime `P` and every rational `r ∈ (1, (P + 1) / (P - 1))`, `r` is a finite product
of `(q + 1) / (q - 1)` over distinct primes `q ≥ P`. -/
def H2 : Prop :=
  ∀ (P : ℕ), P.Prime → ∀ r : ℚ, 1 < r → r < ((P : ℚ) + 1) / ((P : ℚ) - 1) →
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ P ≤ q) ∧
      r = ∏ q ∈ s, (((q : ℚ) + 1) / ((q : ℚ) - 1))

/-- Main reduction theorem: Euler's product divergence `H1` and large-prime small-interval
representation `H2` together imply `OMA.S_oeis_a375262.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a375262.main := by
  intro h1 h2 r hr
  classical
  rcases eq_or_lt_of_le hr with rfl | hr_gt1
  · exact ⟨1, by decide, by simp⟩
  let P_prod : ℕ → ℚ := fun N =>
    ∏ k ∈ Finset.range N, (((Nat.nth Nat.Prime k : ℚ) + 1) / ((Nat.nth Nat.Prime k : ℚ) - 1))
  have hP_pos : ∀ N : ℕ, 0 < P_prod N := by
    intro N
    refine Finset.prod_pos fun k _ => ?_
    have hk : (Nat.nth Nat.Prime k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    linarith [one_lt_prime_ratio hk]
  have hex : ∃ M : ℕ, r < P_prod M := by
    obtain ⟨M, hM⟩ := h1 (r + 1)
    exact ⟨M, by linarith⟩
  let M : ℕ := Nat.find hex
  have hM_gt : r < P_prod M := Nat.find_spec hex
  have hM_ne0 : M ≠ 0 := by
    intro h0
    have hP0 : P_prod 0 = 1 := by simp [P_prod]
    rw [h0, hP0] at hM_gt
    linarith
  let N : ℕ := M - 1
  have hM_eq : M = N + 1 := by omega
  have hPN_le : P_prod N ≤ r := by
    have hlt : N < M := by omega
    exact le_of_not_gt (Nat.find_min hex hlt)
  have hPN_succ : P_prod (N + 1) =
      P_prod N * (((Nat.nth Nat.Prime N : ℚ) + 1) / ((Nat.nth Nat.Prime N : ℚ) - 1)) := by
    dsimp only [P_prod]
    rw [Finset.prod_range_succ]
  have hlt_succ : r < P_prod N * (((Nat.nth Nat.Prime N : ℚ) + 1) / ((Nat.nth Nat.Prime N : ℚ) - 1)) := by
    rw [← hPN_succ, ← hM_eq]
    exact hM_gt
  have hnth_mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let s₁ : Finset ℕ := (Finset.range N).image (Nat.nth Nat.Prime)
  have hs₁_prime : ∀ p ∈ s₁, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have hs₁_lt : ∀ p ∈ s₁, p < Nat.nth Nat.Prime N := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    exact hnth_mono (Finset.mem_range.mp hk)
  have hs₁_prod : ∏ p ∈ s₁, (((p : ℚ) + 1) / ((p : ℚ) - 1)) = P_prod N := by
    dsimp only [s₁, P_prod]
    rw [Finset.prod_image (fun a _ b _ h => hnth_mono.injective h)]
  rcases eq_or_lt_of_le hPN_le with hreq | hPN_lt
  · obtain ⟨hm_pos, hm_eq⟩ := sigma_div_totient_prod_primes s₁ hs₁_prime
    exact ⟨∏ p ∈ s₁, p, hm_pos, by rw [hm_eq, hs₁_prod, hreq]⟩
  · let r' : ℚ := r / P_prod N
    have hPN_pos : 0 < P_prod N := hP_pos N
    have hr'_gt1 : 1 < r' := by
      dsimp only [r']
      rw [lt_div_iff₀ hPN_pos]
      linarith
    have hr'_lt : r' < ((Nat.nth Nat.Prime N : ℚ) + 1) / ((Nat.nth Nat.Prime N : ℚ) - 1) := by
      dsimp only [r']
      rw [div_lt_iff₀ hPN_pos]
      linarith
    have hpN_prime : (Nat.nth Nat.Prime N).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime N
    obtain ⟨s₂, hs₂_spec, hs₂_eq⟩ := h2 (Nat.nth Nat.Prime N) hpN_prime r' hr'_gt1 hr'_lt
    have hdisj : Disjoint s₁ s₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hlt := hs₁_lt p hp1
      have hge := (hs₂_spec p hp2).2
      omega
    have hs_prime : ∀ p ∈ s₁ ∪ s₂, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp1 | hp2
      · exact hs₁_prime p hp1
      · exact (hs₂_spec p hp2).1
    obtain ⟨hm_pos, hm_eq⟩ := sigma_div_totient_prod_primes (s₁ ∪ s₂) hs_prime
    refine ⟨∏ p ∈ s₁ ∪ s₂, p, hm_pos, ?_⟩
    rw [hm_eq, Finset.prod_union hdisj, hs₁_prod, ← hs₂_eq]
    dsimp only [r']
    field_simp

end OMA.R_oeis_a375262_R1
