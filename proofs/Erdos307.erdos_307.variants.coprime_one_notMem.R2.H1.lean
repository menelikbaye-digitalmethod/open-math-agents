import OMAReductions.R_Erdos307_erdos_307_variants_coprime_one_notMem_R2

-- Problem: Erdős Problem 307, coprime variant without 1.
-- Credit: @duggiephresh (Doug Phillips). The original solution: announced 26 November 2026 in
-- github.com/duggiephresh/unit-fraction-solutions and registered as PALOMAR-2026-11-26-000045
-- (Lean source: github.com/duggiephresh/palomar-unit-fractions, commit 27086794). This file is that
-- registered proof, with the module header removed and the namespace renamed to avoid clashing with
-- formal-conjectures. The solution, search and Lean proof were produced by AI agents (Claude, Anthropic)
-- in a project run by Doug Phillips.

-- ===== Erdos307/Forcing.lean =====

/-!
# Erdős Problem #307 — the forcing reduction

For a finite pairwise-coprime set `S` of positive integers put
`M S = ∏_{a ∈ S} a` and `A S = ∑_{a ∈ S} M S / a`.

* `coprime_A_M` / `gcd_A_M` : `gcd (A S) (M S) = 1`.
* `sum_inv_eq`, `sum_inv_num`, `sum_inv_den` : `∑ 1/a = A S / M S`, in lowest terms.
* `forcing` : `(∑_P 1/a) (∑_Q 1/b) = 1 ↔ A P = M Q ∧ A Q = M P`.
* `disjoint_of_solution` : with `1 ∉ P ∪ Q`, any solution has `P ∩ Q = ∅`.
* `prime_solution` : for sets of primes, `A P` is squarefree and `Q = (A P).primeFactors`.
* `two_cycle` : for sets of primes, a solution is exactly a 2-cycle `M P ↦ M Q ↦ M P`
  of the squarefree arithmetic derivative `sqfDeriv n = ∑_{p ∣ n} n / p`.
* `erdos_307_iff`, `coprime_one_notMem_iff` : the two open formal-conjectures statements
  (`docs/statement_307.md`) restated through the forcing reduction.
-/

namespace OMA.Phillips307

open Finset

/-- `M S = ∏_{a ∈ S} a`. -/
def M (S : Finset ℕ) : ℕ := ∏ a ∈ S, a

/-- `A S = ∑_{a ∈ S} M S / a`. -/
def A (S : Finset ℕ) : ℕ := ∑ a ∈ S, M S / a

/-- A finite set of positive, pairwise-coprime naturals. -/
def Admissible (S : Finset ℕ) : Prop :=
  (∀ a ∈ S, 0 < a) ∧ (S : Set ℕ).Pairwise Nat.Coprime

variable {S P Q : Finset ℕ}

lemma M_pos (h : ∀ a ∈ S, 0 < a) : 0 < M S := Finset.prod_pos h

lemma M_div_eq {a : ℕ} (ha : a ∈ S) (hpos : 0 < a) : M S / a = ∏ b ∈ S.erase a, b := by
  unfold M
  rw [← Finset.mul_prod_erase S (fun b => b) ha]
  exact Nat.mul_div_cancel_left _ hpos

lemma A_eq (h : ∀ a ∈ S, 0 < a) : A S = ∑ a ∈ S, ∏ b ∈ S.erase a, b := by
  unfold A
  exact Finset.sum_congr rfl fun a ha => M_div_eq ha (h a ha)

/-- `A S` is coprime to every element of `S`. -/
lemma coprime_A_mem (hS : Admissible S) {a : ℕ} (ha : a ∈ S) : Nat.Coprime (A S) a := by
  rw [A_eq hS.1, ← Finset.add_sum_erase S _ ha]
  have hdvd : a ∣ ∑ c ∈ S.erase a, ∏ b ∈ S.erase c, b := by
    refine Finset.dvd_sum fun c hc => ?_
    exact Finset.dvd_prod_of_mem (fun b => b)
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hc).symm, ha⟩)
  obtain ⟨k, hk⟩ := hdvd
  rw [hk, Nat.coprime_add_mul_left_left]
  exact Nat.Coprime.prod_left fun b hb =>
    hS.2 (Finset.mem_of_mem_erase hb) ha (Finset.ne_of_mem_erase hb)

/-- **Lowest terms:** `A S` and `M S` are coprime. -/
theorem coprime_A_M (hS : Admissible S) : Nat.Coprime (A S) (M S) :=
  Nat.Coprime.prod_right fun _ ha => coprime_A_mem hS ha

theorem gcd_A_M (hS : Admissible S) : Nat.gcd (A S) (M S) = 1 := coprime_A_M hS

/-- `∑_{a ∈ S} 1/a = A S / M S` (positivity suffices). -/
theorem sum_inv_eq (hpos : ∀ a ∈ S, 0 < a) :
    (∑ a ∈ S, (a : ℚ)⁻¹) = (A S : ℚ) / (M S : ℚ) := by
  rw [A_eq hpos, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hM : (M S : ℚ) = (a : ℚ) * ∏ b ∈ S.erase a, (b : ℚ) := by
    unfold M
    rw [Nat.cast_prod, Finset.mul_prod_erase S (fun b : ℕ => (b : ℚ)) ha]
  rw [hM, Nat.cast_prod]
  have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (hpos a ha).ne'
  have hP0 : ∏ b ∈ S.erase a, (b : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun b hb => by
      exact_mod_cast (hpos b (Finset.mem_of_mem_erase hb)).ne'
  field_simp

theorem sum_one_div_eq (hpos : ∀ a ∈ S, 0 < a) :
    (∑ a ∈ S, 1 / (a : ℚ)) = (A S : ℚ) / (M S : ℚ) := by
  simpa only [one_div] using sum_inv_eq hpos

/-- The reduced numerator of `∑ 1/a` is `A S`. -/
theorem sum_inv_num (hS : Admissible S) : (∑ a ∈ S, (a : ℚ)⁻¹).num = A S := by
  rw [sum_inv_eq hS.1]
  have hb : (0 : ℤ) < (M S : ℤ) := by exact_mod_cast M_pos hS.1
  have := Rat.num_div_eq_of_coprime (a := (A S : ℤ)) (b := (M S : ℤ)) hb
    (by simpa using coprime_A_M hS)
  simpa using this

/-- The reduced denominator of `∑ 1/a` is `M S`. -/
theorem sum_inv_den (hS : Admissible S) : (∑ a ∈ S, (a : ℚ)⁻¹).den = M S := by
  rw [sum_inv_eq hS.1]
  have hb : (0 : ℤ) < (M S : ℤ) := by exact_mod_cast M_pos hS.1
  have := Rat.den_div_eq_of_coprime (a := (A S : ℤ)) (b := (M S : ℤ)) hb
    (by simpa using coprime_A_M hS)
  exact_mod_cast (by simpa using this)

/-- **Forcing theorem.** -/
theorem forcing (hP : Admissible P) (hQ : Admissible Q) :
    (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1 ↔ A P = M Q ∧ A Q = M P := by
  rw [sum_inv_eq hP.1, sum_inv_eq hQ.1]
  have hMP : (M P : ℚ) ≠ 0 := by exact_mod_cast (M_pos hP.1).ne'
  have hMQ : (M Q : ℚ) ≠ 0 := by exact_mod_cast (M_pos hQ.1).ne'
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hMP hMQ)]
  norm_cast
  constructor
  · intro h
    have cP := coprime_A_M hP
    have cQ := coprime_A_M hQ
    have h1 : A P ∣ M Q := cP.dvd_of_dvd_mul_left ⟨A Q, h.symm⟩
    have h2 : M Q ∣ A P := cQ.symm.dvd_of_dvd_mul_right (h ▸ dvd_mul_left (M Q) (M P))
    have e1 : A P = M Q := Nat.dvd_antisymm h1 h2
    refine ⟨e1, ?_⟩
    rw [e1, mul_comm (M P)] at h
    exact Nat.eq_of_mul_eq_mul_left (M_pos hQ.1) h
  · rintro ⟨h1, h2⟩
    rw [h1, h2, mul_comm]

/-- Same statement in the `1 = …` orientation and `⁻¹` notation used by formal-conjectures. -/
theorem forcing' (hP : Admissible P) (hQ : Admissible Q) :
    1 = (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) ↔ A P = M Q ∧ A Q = M P := by
  rw [eq_comm]; exact forcing hP hQ

/-- With `1 ∉ P ∪ Q`, a solution has `P` and `Q` disjoint. -/
theorem disjoint_of_solution (hP : Admissible P) (hQ : Admissible Q) (h1 : 1 ∉ P ∪ Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) : Disjoint P Q := by
  rw [Finset.disjoint_left]
  intro x hxP hxQ
  have e := ((forcing hP hQ).1 heq).1
  have hx1 : x ∣ A P := e ▸ Finset.dvd_prod_of_mem (fun b => b) hxQ
  have hx2 : x ∣ M P := Finset.dvd_prod_of_mem (fun b => b) hxP
  have : x ∣ 1 := gcd_A_M hP ▸ Nat.dvd_gcd hx1 hx2
  exact h1 (Finset.mem_union_left _ (Nat.dvd_one.1 this ▸ hxP))

theorem inter_eq_empty_of_solution (hP : Admissible P) (hQ : Admissible Q) (h1 : 1 ∉ P ∪ Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) : P ∩ Q = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (disjoint_of_solution hP hQ h1 heq)

/-! ## Sets of primes -/

lemma admissible_of_primes (h : ∀ p ∈ S, p.Prime) : Admissible S :=
  ⟨fun p hp => (h p hp).pos, fun p hp q hq hpq => (Nat.coprime_primes (h p hp) (h q hq)).2 hpq⟩

lemma squarefree_M_of_primes (h : ∀ p ∈ S, p.Prime) : Squarefree (M S) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp <|
      (Nat.coprime_primes (h p hp) (h q hq)).2 hpq)
    fun p hp => (h p hp).prime.squarefree

lemma primeFactors_M (h : ∀ p ∈ S, p.Prime) : (M S).primeFactors = S :=
  Nat.primeFactors_prod h

/-- For prime sets: `A P` is squarefree, `Q = (A P).primeFactors`, `P = (A Q).primeFactors`,
and `P ∩ Q = ∅`. -/
theorem prime_solution (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) :
    Squarefree (A P) ∧ Q = (A P).primeFactors ∧ P = (A Q).primeFactors ∧ Disjoint P Q := by
  obtain ⟨e1, e2⟩ := (forcing (admissible_of_primes hP) (admissible_of_primes hQ)).1 heq
  refine ⟨e1 ▸ squarefree_M_of_primes hQ, ?_, ?_, ?_⟩
  · rw [e1, primeFactors_M hQ]
  · rw [e2, primeFactors_M hP]
  · refine disjoint_of_solution (admissible_of_primes hP) (admissible_of_primes hQ) ?_ heq
    intro h1
    rcases Finset.mem_union.1 h1 with h | h
    · exact Nat.not_prime_one (hP 1 h)
    · exact Nat.not_prime_one (hQ 1 h)

/-- The arithmetic derivative restricted to squarefree arguments: for squarefree `n`,
`n' = ∑_{p ∣ n} n / p`. (On non-squarefree `n` this is *not* the arithmetic derivative.) -/
def sqfDeriv (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n / p

lemma sqfDeriv_M (h : ∀ p ∈ S, p.Prime) : sqfDeriv (M S) = A S := by
  unfold sqfDeriv A
  rw [primeFactors_M h]

/-- **2-cycle equivalence.** For prime sets, `(∑_P 1/p)(∑_Q 1/q) = 1` iff the squarefree numbers
`M P`, `M Q` form a 2-cycle of the arithmetic derivative. -/
theorem two_cycle (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime) :
    (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1 ↔
      sqfDeriv (M P) = M Q ∧ sqfDeriv (M Q) = M P := by
  rw [sqfDeriv_M hP, sqfDeriv_M hQ]
  exact forcing (admissible_of_primes hP) (admissible_of_primes hQ)

/-! ## The formal-conjectures statements, restated -/

/-- `erdos_307` (formal-conjectures) is equivalent to the integer system `A P = M Q, A Q = M P`
over sets of primes. -/
theorem erdos_307_iff :
    (∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
      1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) ↔
    (∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧ A P = M Q ∧ A Q = M P) := by
  constructor
  · rintro ⟨P, Q, hP, hQ, h⟩
    exact ⟨P, Q, hP, hQ, (forcing' (admissible_of_primes hP) (admissible_of_primes hQ)).1 h⟩
  · rintro ⟨P, Q, hP, hQ, h⟩
    exact ⟨P, Q, hP, hQ, (forcing' (admissible_of_primes hP) (admissible_of_primes hQ)).2 h⟩

/-- Under the side conditions of the open variant, every element is positive. -/
lemma pos_of_variant {S : Finset ℕ} (h1 : 1 ∉ S) (hcard : 1 < S.card)
    (hcop : (S : Set ℕ).Pairwise Nat.Coprime) : ∀ a ∈ S, 0 < a := by
  intro a ha
  rcases Nat.eq_zero_or_pos a with h0 | h
  · exfalso
    subst h0
    obtain ⟨b, hb, hb0⟩ := Finset.exists_mem_ne hcard 0
    have := hcop ha hb (Ne.symm hb0)
    rw [Nat.coprime_zero_left] at this
    exact h1 (this ▸ hb)
  · exact h

/-- `erdos_307.variants.coprime_one_notMem` (formal-conjectures) restated through forcing. -/
theorem coprime_one_notMem_iff :
    (∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧ 1 < P.card ∧ 1 < Q.card ∧
      (P : Set ℕ).Pairwise Nat.Coprime ∧ (Q : Set ℕ).Pairwise Nat.Coprime ∧
      1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) ↔
    (∃ P Q : Finset ℕ, Admissible P ∧ Admissible Q ∧ 1 ∉ P ∪ Q ∧ 1 < P.card ∧ 1 < Q.card ∧
      A P = M Q ∧ A Q = M P) := by
  constructor
  · rintro ⟨P, Q, -, h1, hcP, hcQ, cP, cQ, h⟩
    have hP : Admissible P :=
      ⟨pos_of_variant (fun h => h1 (Finset.mem_union_left _ h)) hcP cP, cP⟩
    have hQ : Admissible Q :=
      ⟨pos_of_variant (fun h => h1 (Finset.mem_union_right _ h)) hcQ cQ, cQ⟩
    exact ⟨P, Q, hP, hQ, h1, hcP, hcQ, (forcing' hP hQ).1 h⟩
  · rintro ⟨P, Q, hP, hQ, h1, hcP, hcQ, h⟩
    refine ⟨P, Q, ?_, h1, hcP, hcQ, hP.2, hQ.2, (forcing' hP hQ).2 h⟩
    intro h0
    exact (hP.1 0 (Finset.mem_inter.1 h0).1).ne' rfl

end OMA.Phillips307

-- ===== Erdos307/Floor.lean =====

/-!
# Erdős #307 — the 59-element floor for the coprime variant (E6)

Any solution with `P`, `Q` positive, pairwise coprime and `1 ∉ P ∪ Q` has `59 ≤ #(P ∪ Q)`.

1. Forcing gives `gcd (M P) (M Q) = 1`, so `P ∪ Q` is pairwise coprime (and `P`, `Q` disjoint).
2. AM-GM: `Σ_P · Σ_Q = 1` gives `Σ_P + Σ_Q ≥ 2`.
3. `x ↦ minFac x` is injective on `P ∪ Q`, and `1/x ≤ 1/minFac x`.
4. A set `V` of at most 58 primes has `Σ_V 1/p ≤ Σ_F 1/p`, where `F` lists the 58 primes below
   277: a prime of `V \ F` is `≥ 277`, every entry of `F` is `< 277`, and `|V \ F| ≤ |F \ V|`.
5. `Σ_F 1/p < 2` (≈ 1.99874).

Only the finite facts `#F = 58`, `Σ_F 1/p < 2` and "every prime below 277 lies in `F`" are
computed; the primality of the entries of `F` is never used.
-/

namespace OMA.Phillips307

open Finset

/-- The 58 primes below 277. -/
def F58 : Finset ℕ :=
  {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
    193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271}

set_option maxRecDepth 100000 in
lemma F58_card : F58.card = 58 := by decide

set_option maxRecDepth 100000 in
lemma F58_bounds : ∀ p ∈ F58, 0 < p ∧ p < 277 := by decide

lemma F58_sum : (∑ p ∈ F58, (p : ℚ)⁻¹) < 2 := by
  simp only [F58]
  norm_num

set_option maxRecDepth 100000 in
/-- Every prime outside `F58` is at least 277. -/
lemma le_of_prime_notMem_F58 {p : ℕ} (hp : p.Prime) (h : p ∉ F58) : 277 ≤ p := by
  by_contra hlt
  push Not at hlt
  interval_cases p <;> first | exact h (by decide) | exact absurd hp (by norm_num)

/-- Comparison against any set `F` of `k` numbers in `(0, B)` containing every prime `< B`. -/
lemma sum_inv_primes_le_of {F V : Finset ℕ} {k B : ℕ} (hB : 0 < B) (hFcard : F.card = k)
    (hFb : ∀ p ∈ F, 0 < p ∧ p < B) (hFp : ∀ p, p.Prime → p ∉ F → B ≤ p)
    (hV : ∀ p ∈ V, p.Prime) (hcard : V.card ≤ k) :
    (∑ p ∈ V, (p : ℚ)⁻¹) ≤ ∑ p ∈ F, (p : ℚ)⁻¹ := by
  rw [← Finset.sum_inter_add_sum_sdiff V F, ← Finset.sum_inter_add_sum_sdiff F V,
    Finset.inter_comm F V]
  have h1 : (∑ p ∈ V \ F, (p : ℚ)⁻¹) ≤ (V \ F).card • (B : ℚ)⁻¹ := by
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    obtain ⟨hpV, hpF⟩ := Finset.mem_sdiff.1 hp
    have h277 : (B : ℚ) ≤ p := by exact_mod_cast hFp p (hV p hpV) hpF
    exact inv_anti₀ (by exact_mod_cast hB) h277
  have h2 : (F \ V).card • (B : ℚ)⁻¹ ≤ ∑ p ∈ F \ V, (p : ℚ)⁻¹ := by
    refine Finset.card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨hpos, hlt⟩ := hFb p (Finset.mem_sdiff.1 hp).1
    exact inv_anti₀ (by exact_mod_cast hpos) (by exact_mod_cast hlt.le)
  have hc : (V \ F).card ≤ (F \ V).card := by
    have a := Finset.card_sdiff_add_card_inter V F
    have b := Finset.card_sdiff_add_card_inter F V
    rw [Finset.inter_comm, hFcard] at b
    omega
  have h3 : (V \ F).card • (B : ℚ)⁻¹ ≤ (F \ V).card • (B : ℚ)⁻¹ := by
    rw [nsmul_eq_mul, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  linarith

/-- At most 58 primes have reciprocal sum at most that of the 58 primes below 277. -/
lemma sum_inv_primes_le {V : Finset ℕ} (hV : ∀ p ∈ V, p.Prime) (hcard : V.card ≤ 58) :
    (∑ p ∈ V, (p : ℚ)⁻¹) ≤ ∑ p ∈ F58, (p : ℚ)⁻¹ :=
  sum_inv_primes_le_of (by norm_num) F58_card F58_bounds (fun _ hp h => le_of_prime_notMem_F58 hp h) hV hcard

/-- On a pairwise-coprime set of integers `> 1`, `minFac` is injective onto primes and
`1/x ≤ 1/minFac x`. -/
lemma sum_inv_le_minFac {U : Finset ℕ} (hgt : ∀ x ∈ U, 1 < x)
    (hcop : (U : Set ℕ).Pairwise Nat.Coprime) :
    (∑ x ∈ U, (x : ℚ)⁻¹) ≤ ∑ p ∈ U.image Nat.minFac, (p : ℚ)⁻¹ ∧
      (U.image Nat.minFac).card = U.card ∧ ∀ p ∈ U.image Nat.minFac, p.Prime := by
  have hinj : Set.InjOn Nat.minFac (U : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne
    have c := hcop hx hy hne
    have hdx : x.minFac ∣ x := Nat.minFac_dvd x
    have hdy : x.minFac ∣ y := hxy ▸ Nat.minFac_dvd y
    have h1 : x.minFac ∣ 1 := c ▸ Nat.dvd_gcd hdx hdy
    have : x = 1 := Nat.minFac_eq_one_iff.1 (Nat.dvd_one.1 h1)
    exact absurd (hgt x hx) (by omega)
  refine ⟨?_, Finset.card_image_of_injOn hinj, ?_⟩
  · rw [Finset.sum_image hinj]
    refine Finset.sum_le_sum fun x hx => ?_
    have hx0 : 0 < x := by have := hgt x hx; omega
    exact inv_anti₀ (by exact_mod_cast Nat.minFac_pos x)
      (by exact_mod_cast Nat.minFac_le hx0)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    exact Nat.minFac_prime (by have := hgt x hx; omega)

/-- In a solution, elements of `P` and `Q` are coprime. -/
lemma cross_coprime {P Q : Finset ℕ} (hP : Admissible P) (hQ : Admissible Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) {a b : ℕ} (ha : a ∈ P)
    (hb : b ∈ Q) : Nat.Coprime a b := by
  have e := ((forcing hP hQ).1 heq).1
  have c : Nat.Coprime (M P) (M Q) := e ▸ (coprime_A_M hP).symm
  exact Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hb)
    (Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem (fun x => x) ha) c)

/-- AM-GM for a product equal to one. -/
lemma two_le_add_of_mul_eq_one {s t : ℚ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s * t = 1) :
    2 ≤ s + t := by
  nlinarith [sq_nonneg (s - t)]

/-- **E6: the floor.** Any solution of the coprime variant with `1 ∉ P ∪ Q` uses at least
59 numbers. -/
theorem card_floor {P Q : Finset ℕ} (hP : Admissible P) (hQ : Admissible Q) (h1 : 1 ∉ P ∪ Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) : 59 ≤ (P ∪ Q).card := by
  by_contra hlt
  push Not at hlt
  have hgt : ∀ x ∈ P ∪ Q, 1 < x := by
    intro x hx
    have hpos : 0 < x := by
      rcases Finset.mem_union.1 hx with h | h
      · exact hP.1 x h
      · exact hQ.1 x h
    have hne : x ≠ 1 := fun e => h1 (e ▸ hx)
    omega
  have hcop : ((P ∪ Q : Finset ℕ) : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hP.2 hx hy hne
    · exact cross_coprime hP hQ heq hx hy
    · exact (cross_coprime hP hQ heq hy hx).symm
    · exact hQ.2 hx hy hne
  obtain ⟨hle, hcard, hprime⟩ := sum_inv_le_minFac hgt hcop
  have hV := sum_inv_primes_le hprime (by omega)
  have hsum : (∑ x ∈ P ∪ Q, (x : ℚ)⁻¹) = (∑ a ∈ P, (a : ℚ)⁻¹) + ∑ b ∈ Q, (b : ℚ)⁻¹ :=
    Finset.sum_union (disjoint_of_solution hP hQ h1 heq)
  have hamgm := two_le_add_of_mul_eq_one
    (Finset.sum_nonneg fun a _ => inv_nonneg.2 (Nat.cast_nonneg a))
    (Finset.sum_nonneg fun b _ => inv_nonneg.2 (Nat.cast_nonneg b)) heq
  linarith [F58_sum]

/-- The floor in the exact form of formal-conjectures' `erdos_307.variants.coprime_one_notMem`
hypotheses. -/
theorem coprime_one_notMem_card_floor {P Q : Finset ℕ} (h1 : 1 ∉ P ∪ Q) (hcP : 1 < P.card)
    (hcQ : 1 < Q.card) (cP : (P : Set ℕ).Pairwise Nat.Coprime)
    (cQ : (Q : Set ℕ).Pairwise Nat.Coprime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) : 59 ≤ (P ∪ Q).card :=
  card_floor ⟨pos_of_variant (fun h => h1 (Finset.mem_union_left _ h)) hcP cP, cP⟩
    ⟨pos_of_variant (fun h => h1 (Finset.mem_union_right _ h)) hcQ cQ, cQ⟩ h1 heq.symm

/-- Cross-check: the same argument gives the 59-prime half of the upstream `erdos_307.barrier`
(Bonfioli), with no `Q.Nonempty` hypothesis. -/
theorem prime_card_floor {P Q : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : 1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)) : 59 ≤ (P ∪ Q).card := by
  refine card_floor (admissible_of_primes hP) (admissible_of_primes hQ) ?_ heq.symm
  intro h
  rcases Finset.mem_union.1 h with h | h
  · exact Nat.not_prime_one (hP 1 h)
  · exact Nat.not_prime_one (hQ 1 h)

end OMA.Phillips307

-- ===== Erdos307/Square.lean =====

/-!
# Erdős #307 — the square criterion and the closing lemma (E7)

* `A_union` : for disjoint positive `P`, `Q` : `A (P ∪ Q) = A P * M Q + A Q * M P`.
* `square_criterion` : in a solution with `P`, `Q` disjoint,
  `A (P ∪ Q) = M P ^ 2 + M Q ^ 2` and `M (P ∪ Q) = M P * M Q`; hence (`square_pm`)
  `A U + 2 M U = (M P + M Q)²` and `A U − 2 M U = (M P − M Q)²`.
* `prime_square` : for prime sets, `n = ∏ (P ∪ Q)` has `n' + 2n` and `n' − 2n` both squares
  (`n'` the arithmetic derivative, `sqfDeriv`).
* `closing` : if `P0`, `Q0` are admissible, cross-coprime and `M Q0 · M P0 = A Q0 · A P0 + 1`,
  then `P0 ∪ {M Q0² + A Q0 · M P0}` and `Q0 ∪ {M Q0 · A P0 + M P0²}` solve the equation, with
  everything pairwise coprime. `coprime_one_notMem_of_closing` : such a pair with
  `1 ∉ P0 ∪ Q0`, both nonempty, proves the open variant `erdos_307.variants.coprime_one_notMem`.
-/

namespace OMA.Phillips307

open Finset

variable {P Q : Finset ℕ}

lemma M_union (h : Disjoint P Q) : M (P ∪ Q) = M P * M Q := Finset.prod_union h

lemma pos_union (hP : ∀ a ∈ P, 0 < a) (hQ : ∀ b ∈ Q, 0 < b) : ∀ x ∈ P ∪ Q, 0 < x := by
  intro x hx
  rcases Finset.mem_union.1 hx with h | h
  · exact hP x h
  · exact hQ x h

lemma A_union (hP : ∀ a ∈ P, 0 < a) (hQ : ∀ b ∈ Q, 0 < b) (h : Disjoint P Q) :
    A (P ∪ Q) = A P * M Q + A Q * M P := by
  have e := sum_inv_eq (pos_union hP hQ)
  rw [Finset.sum_union h, sum_inv_eq hP, sum_inv_eq hQ, M_union h] at e
  have hMP : (M P : ℚ) ≠ 0 := by exact_mod_cast (M_pos hP).ne'
  have hMQ : (M Q : ℚ) ≠ 0 := by exact_mod_cast (M_pos hQ).ne'
  have key : (A (P ∪ Q) : ℚ) = A P * M Q + A Q * M P := by
    rw [Nat.cast_mul] at e
    field_simp at e
    linarith
  exact_mod_cast key

/-- **Square criterion.** -/
theorem square_criterion (hP : Admissible P) (hQ : Admissible Q) (hd : Disjoint P Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) :
    A (P ∪ Q) = M P ^ 2 + M Q ^ 2 ∧ M (P ∪ Q) = M P * M Q := by
  obtain ⟨e1, e2⟩ := (forcing hP hQ).1 heq
  refine ⟨?_, M_union hd⟩
  rw [A_union hP.1 hQ.1 hd, e1, e2]
  ring

theorem square_pm (hP : Admissible P) (hQ : Admissible Q) (hd : Disjoint P Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) :
    A (P ∪ Q) + 2 * M (P ∪ Q) = (M P + M Q) ^ 2 ∧
      (A (P ∪ Q) : ℤ) - 2 * M (P ∪ Q) = ((M P : ℤ) - M Q) ^ 2 := by
  obtain ⟨h1, h2⟩ := square_criterion hP hQ hd heq
  refine ⟨by rw [h1, h2]; ring, ?_⟩
  rw [h1, h2]
  push_cast
  ring

/-- For the open variant (`1 ∉ P ∪ Q`) disjointness is automatic. -/
theorem square_pm_of_one_notMem (hP : Admissible P) (hQ : Admissible Q) (h1 : 1 ∉ P ∪ Q)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) :
    IsSquare (A (P ∪ Q) + 2 * M (P ∪ Q)) ∧ IsSquare ((A (P ∪ Q) : ℤ) - 2 * M (P ∪ Q)) := by
  obtain ⟨h1', h2'⟩ := square_pm hP hQ (disjoint_of_solution hP hQ h1 heq) heq
  exact ⟨⟨M P + M Q, by rw [h1']; ring⟩, ⟨(M P : ℤ) - M Q, by rw [h2']; ring⟩⟩

/-- **Prime form:** for a solution in primes and `n = ∏ (P ∪ Q)`, both `n' + 2n` and `n' − 2n` are
perfect squares, `n'` the arithmetic derivative. -/
theorem prime_square (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ a ∈ P, (a : ℚ)⁻¹) * (∑ b ∈ Q, (b : ℚ)⁻¹) = 1) :
    IsSquare (sqfDeriv (M (P ∪ Q)) + 2 * M (P ∪ Q)) ∧
      IsSquare ((sqfDeriv (M (P ∪ Q)) : ℤ) - 2 * M (P ∪ Q)) := by
  have hU : ∀ x ∈ P ∪ Q, x.Prime := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact hP x h
    · exact hQ x h
  rw [sqfDeriv_M hU]
  refine square_pm_of_one_notMem (admissible_of_primes hP) (admissible_of_primes hQ) ?_ heq
  intro h
  exact Nat.not_prime_one (hU 1 h)

/-! ## The closing lemma -/

section closing

variable {P0 Q0 : Finset ℕ}

/-- **Closing lemma.** A pair with `M Q0 · M P0 = A Q0 · A P0 + 1` closes to a solution. -/
theorem closing (hP : Admissible P0) (hQ : Admissible Q0)
    (hcross : ∀ a ∈ P0, ∀ b ∈ Q0, Nat.Coprime a b) (hQne : Q0.Nonempty) (hPne : P0.Nonempty)
    (h1 : 1 ∉ P0 ∪ Q0) (hD : M Q0 * M P0 = A Q0 * A P0 + 1) :
    Admissible (insert (M Q0 ^ 2 + A Q0 * M P0) P0) ∧
    Admissible (insert (M Q0 * A P0 + M P0 ^ 2) Q0) ∧
    (M Q0 ^ 2 + A Q0 * M P0) ∉ P0 ∧ (M Q0 * A P0 + M P0 ^ 2) ∉ Q0 ∧
    (∀ x ∈ insert (M Q0 ^ 2 + A Q0 * M P0) P0, ∀ y ∈ insert (M Q0 * A P0 + M P0 ^ 2) Q0,
      Nat.Coprime x y) ∧
    (∑ x ∈ insert (M Q0 ^ 2 + A Q0 * M P0) P0, (x : ℚ)⁻¹) *
      (∑ y ∈ insert (M Q0 * A P0 + M P0 ^ 2) Q0, (y : ℚ)⁻¹) = 1 := by
  set MP := M P0 with hMPdef
  set AP := A P0 with hAPdef
  set MQ := M Q0 with hMQdef
  set AQ := A Q0 with hAQdef
  set a := MQ ^ 2 + AQ * MP with ha
  set b := MQ * AP + MP ^ 2 with hb
  -- basic coprimality
  have cPQ : Nat.Coprime MP MQ :=
    Nat.Coprime.prod_left fun x hx => Nat.Coprime.prod_right fun y hy => hcross x hx y hy
  have cAP : Nat.Coprime AP MP := coprime_A_M hP
  have cAQ : Nat.Coprime AQ MQ := coprime_A_M hQ
  have ha_MP : Nat.Coprime a MP := by
    rw [ha, Nat.coprime_add_mul_right_left]
    exact Nat.Coprime.pow_left 2 cPQ.symm
  have ha_MQ : Nat.Coprime a MQ := by
    have : a = AQ * MP + MQ * MQ := by rw [ha]; ring
    rw [this, Nat.coprime_add_mul_left_left]
    exact Nat.Coprime.mul_left cAQ cPQ
  have hb_MQ : Nat.Coprime b MQ := by
    have : b = MP ^ 2 + AP * MQ := by rw [hb]; ring
    rw [this, Nat.coprime_add_mul_right_left]
    exact Nat.Coprime.pow_left 2 cPQ
  have hb_MP : Nat.Coprime b MP := by
    have : b = MQ * AP + MP * MP := by rw [hb]; ring
    rw [this, Nat.coprime_add_mul_left_left]
    exact Nat.Coprime.mul_left cPQ.symm cAP
  -- the two linear relations, from hD
  have hDz : (MQ : ℤ) * MP = AQ * AP + 1 := by exact_mod_cast hD
  have E1 : MQ * b = MP + AP * a := by
    have : (MQ : ℤ) * b = MP + AP * a := by
      rw [hb, ha]; push_cast; linear_combination (MP : ℤ) * hDz
    exact_mod_cast this
  have E2 : MP * a = MQ + AQ * b := by
    have : (MP : ℤ) * a = MQ + AQ * b := by
      rw [hb, ha]; push_cast; linear_combination (MQ : ℤ) * hDz
    exact_mod_cast this
  have hab : Nat.Coprime a b := by
    have h' : Nat.Coprime (MP + AP * a) a := by
      rw [Nat.coprime_add_mul_right_left]; exact ha_MP.symm
    rw [← E1] at h'
    exact Nat.Coprime.coprime_mul_left_right h'.symm
  -- sizes
  have hMQ2 : 2 ≤ MQ := by
    obtain ⟨y, hy⟩ := hQne
    have hy1 : y ≠ 1 := fun e => h1 (Finset.mem_union_right _ (e ▸ hy))
    have hy0 := hQ.1 y hy
    have : y ≤ MQ := Nat.le_of_dvd (M_pos hQ.1) (Finset.dvd_prod_of_mem (fun x => x) hy)
    omega
  have hMP2 : 2 ≤ MP := by
    obtain ⟨y, hy⟩ := hPne
    have hy1 : y ≠ 1 := fun e => h1 (Finset.mem_union_left _ (e ▸ hy))
    have hy0 := hP.1 y hy
    have : y ≤ MP := Nat.le_of_dvd (M_pos hP.1) (Finset.dvd_prod_of_mem (fun x => x) hy)
    omega
  have ha2 : 2 ≤ a := by rw [ha]; nlinarith
  have hb2 : 2 ≤ b := by rw [hb]; nlinarith
  have haP : a ∉ P0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd ha_MP (Finset.dvd_prod_of_mem (fun x => x) h)
    omega
  have hbQ : b ∉ Q0 := by
    intro h
    have := Nat.Coprime.eq_one_of_dvd hb_MQ (Finset.dvd_prod_of_mem (fun x => x) h)
    omega
  -- admissibility
  have adP : Admissible (insert a P0) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | h
      · omega
      · exact hP.1 x h
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hP.2, fun y hy _ => ?_⟩
      have c : Nat.Coprime a y :=
        Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hy) ha_MP
      exact ⟨c, c.symm⟩
  have adQ : Admissible (insert b Q0) := by
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | h
      · omega
      · exact hQ.1 x h
    · rw [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hQ.2, fun y hy _ => ?_⟩
      have c : Nat.Coprime b y :=
        Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hy) hb_MQ
      exact ⟨c, c.symm⟩
  refine ⟨adP, adQ, haP, hbQ, ?_, ?_⟩
  · intro x hx y hy
    rcases Finset.mem_insert.1 hx with rfl | hx <;> rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hab
    · exact Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hy) ha_MQ
    · exact (Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hx) hb_MP).symm
    · exact hcross x hx y hy
  · rw [Finset.sum_insert haP, Finset.sum_insert hbQ, sum_inv_eq hP.1, sum_inv_eq hQ.1]
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hP0 : (MP : ℚ) ≠ 0 := by exact_mod_cast (show MP ≠ 0 by omega)
    have hQ0 : (MQ : ℚ) ≠ 0 := by exact_mod_cast (show MQ ≠ 0 by omega)
    have E1q : (MQ : ℚ) * b = MP + AP * a := by exact_mod_cast E1
    have E2q : (MP : ℚ) * a = MQ + AQ * b := by exact_mod_cast E2
    have s1 : (a : ℚ)⁻¹ + AP / MP = (MQ * b) / (a * MP) := by
      rw [E1q]; field_simp
    have s2 : (b : ℚ)⁻¹ + AQ / MQ = (MP * a) / (b * MQ) := by
      rw [E2q]; field_simp
    rw [s1, s2]
    field_simp

/-- **Sufficient condition for the open variant.** A cross-coprime admissible pair `P0`, `Q0`,
both nonempty, without `1`, with `M Q0 · M P0 = A Q0 · A P0 + 1`, proves
`erdos_307.variants.coprime_one_notMem` (stated exactly as in formal-conjectures). -/
theorem coprime_one_notMem_of_closing (hP : Admissible P0) (hQ : Admissible Q0)
    (hcross : ∀ a ∈ P0, ∀ b ∈ Q0, Nat.Coprime a b) (hQne : Q0.Nonempty) (hPne : P0.Nonempty)
    (h1 : 1 ∉ P0 ∪ Q0) (hD : M Q0 * M P0 = A Q0 * A P0 + 1) :
    ∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧ 1 < P.card ∧ 1 < Q.card ∧
      (P : Set ℕ).Pairwise Nat.Coprime ∧ (Q : Set ℕ).Pairwise Nat.Coprime ∧
      1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) := by
  obtain ⟨adP, adQ, haP, hbQ, -, heq⟩ := closing hP hQ hcross hQne hPne h1 hD
  refine ⟨_, _, ?_, ?_, ?_, ?_, adP.2, adQ.2, heq.symm⟩
  · intro h0
    exact (adP.1 0 (Finset.mem_inter.1 h0).1).ne' rfl
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_insert.1 h with e | h
      · -- the new element `a` is ≥ 2
        have : 2 ≤ M Q0 ^ 2 + A Q0 * M P0 := by
          obtain ⟨y, hy⟩ := hQne
          have hy1 : y ≠ 1 := fun e => h1 (Finset.mem_union_right _ (e ▸ hy))
          have : y ≤ M Q0 :=
            Nat.le_of_dvd (M_pos hQ.1) (Finset.dvd_prod_of_mem (fun x => x) hy)
          have hy2 : 2 ≤ y := by have := hQ.1 y hy; omega
          nlinarith
        omega
      · exact h1 (Finset.mem_union_left _ h)
    · rcases Finset.mem_insert.1 h with e | h
      · have : 2 ≤ M Q0 * A P0 + M P0 ^ 2 := by
          obtain ⟨y, hy⟩ := hPne
          have hy1 : y ≠ 1 := fun e => h1 (Finset.mem_union_left _ (e ▸ hy))
          have : y ≤ M P0 :=
            Nat.le_of_dvd (M_pos hP.1) (Finset.dvd_prod_of_mem (fun x => x) hy)
          have hy2 : 2 ≤ y := by have := hP.1 y hy; omega
          nlinarith
        omega
      · exact h1 (Finset.mem_union_right _ h)
  · rw [Finset.card_insert_of_notMem haP]
    have := Finset.card_pos.2 hPne
    omega
  · rw [Finset.card_insert_of_notMem hbQ]
    have := Finset.card_pos.2 hQne
    omega

end closing

end OMA.Phillips307

-- ===== Erdos307/Descent.lean =====

/-!
# Erdős #307, coprime variant: existence conditional on a descent hypothesis

Write `Dev P Q = M(Q)·M(P) − A(Q)·A(P)` (an integer). By the closing lemma (`Square.lean`), an
admissible, cross-coprime pair with `Dev = 1` and no `1` closes to a solution of the open variant
`erdos_307.variants.coprime_one_notMem`.

`DescentHyp` says: every such "good" state with `Dev > 1` extends, by appending two new pairwise
coprime elements `x, y > 1` (coprime to everything present) to `P`, to a state with
`0 < Dev′ < Dev`. Gemini's two-element hyperbola descent (sprint lens R3-E) predicts such
extensions, even with `Dev′ < Dev / 2`, with an expected count that grows at every step; proving it
is an open thin-strip equidistribution problem.

Proved here (standard axioms):
- the descent machinery: `dev_insert2` (step formula), `dev_mul_dev_insert2` (the strip identity
  `Dev·Dev′ = (Dev·x − E)(Dev·y − E) − E²`, `E = A(Q)·M(P)`), `good_extend` (good states are
  closed under coprime extension), and `closes_of_dev_one`;
- `coprime_one_notMem_of_descent` and `coprime_one_notMem_of_descentBelow` (descent ⇒ the open variant).

**Honest status of the hypotheses (2026-11-24).**
- `DescentHyp` is FALSE (`not_descentHyp`, proved), so the first theorem is vacuous.
- `DescentHypBelow K` restricts to near-solution states. It is not known to be false, but it is
  universal over infinitely many states, while the halving heuristic gives each state a failure
  chance of about q0^(−c²/2) > 0. Ford-type exceptional sets make the universal form *heuristically
  false*. The heuristic supports only "some descent path survives" (a branching-process statement),
  which no ∀-state hypothesis captures.
- `DescentHypDeep M₀` (Gemini's refinement; the main result `coprime_one_notMem_of_descentDeep`)
  addresses both problems:
  - it adds `Coprime (M P) (A Q)`, which removes the local obstruction `dvd_dev_of_dvd`;
  - it requires `Dev² ≤ M(P)M(Q)`, so the halving start point is `q₀ ≥ √M`;
  - it allows **arbitrary finite** extensions `S`.

  Heuristically (Gemini, reported; not re-checked by Claude) the number of descending extensions
  per state grows fast enough that a union bound over all deep states converges, so the universal
  hypothesis is *plausible* under a Poisson model. Ford-type correlations are not ruled out.
  **It is a conjecture, not a theorem.**
- A deep seed exists: `scripts/deep_seed.py` builds one, with 69 elements, log₁₀ Dev = 115.5 and
  log₁₀ M(P)M(Q) = 4595.4. It is verified with exact integers in Python, not yet in Lean.
- Net: a genuine conditional reduction of the open variant to `DescentHypDeep`, a natural
  thin-strip / equidistribution conjecture, with the vacuous versions proved false and the local
  obstruction explicit.
-/

namespace OMA.Phillips307

open Finset

/-- The closing-lemma deviation `M(Q)·M(P) − A(Q)·A(P)`. -/
def Dev (P Q : Finset ℕ) : ℤ := (M Q : ℤ) * M P - (A Q : ℤ) * A P

/-- A state from which the closing lemma / descent can proceed. -/
def Good (P Q : Finset ℕ) : Prop :=
  Admissible P ∧ Admissible Q ∧ (∀ a ∈ P, ∀ b ∈ Q, Nat.Coprime a b) ∧ P.Nonempty ∧
    Q.Nonempty ∧ 1 ∉ P ∪ Q ∧ 0 < Dev P Q

/-- **Descent hypothesis.** Every good state with `Dev > 1` admits a two-element extension of `P`
by new coprime elements that strictly lowers the (still positive) deviation. -/
def DescentHyp : Prop :=
  ∀ P Q : Finset ℕ, Good P Q → 1 < Dev P Q →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ Nat.Coprime x (M P * M Q) ∧
      Nat.Coprime y (M P * M Q) ∧ Nat.Coprime x y ∧
      0 < Dev (insert x (insert y P)) Q ∧ Dev (insert x (insert y P)) Q < Dev P Q

lemma M_insert {S : Finset ℕ} {x : ℕ} (hxS : x ∉ S) : M (insert x S) = x * M S := by
  unfold M
  rw [Finset.prod_insert hxS]

lemma A_insert {S : Finset ℕ} {x : ℕ} (hS : ∀ a ∈ S, 0 < a) (hx : 0 < x) (hxS : x ∉ S) :
    A (insert x S) = x * A S + M S := by
  have hpos : ∀ a ∈ insert x S, 0 < a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact hx
    · exact hS a h
  have e := sum_inv_eq hpos
  rw [Finset.sum_insert hxS, sum_inv_eq hS, M_insert hxS] at e
  have hMS : (M S : ℚ) ≠ 0 := by exact_mod_cast (M_pos hS).ne'
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have key : (A (insert x S) : ℚ) = x * A S + M S := by
    rw [Nat.cast_mul] at e
    field_simp at e
    linarith
  exact_mod_cast key

/-- The deviation after appending two new elements to `P`. -/
lemma dev_insert2 {P Q : Finset ℕ} {x y : ℕ} (hP : ∀ a ∈ P, 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≠ y) (hxP : x ∉ P) (hyP : y ∉ P) :
    Dev (insert x (insert y P)) Q =
      (x : ℤ) * y * Dev P Q - ((A Q : ℤ) * M P) * ((x : ℤ) + y) := by
  have hyP' : ∀ a ∈ insert y P, 0 < a := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | h
    · exact hy
    · exact hP a h
  have hxyP : x ∉ insert y P := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxy, hxP⟩
  unfold Dev
  rw [A_insert hyP' hx hxyP, M_insert hxyP, A_insert hP hy hyP, M_insert hyP]
  push_cast
  ring

/-- The thin-strip identity behind the halving mechanism:
`Dev·Dev′ = (Dev·x − E)(Dev·y − E) − E²` with `E = A(Q)·M(P)`. -/
lemma dev_mul_dev_insert2 {P Q : Finset ℕ} {x y : ℕ} (hP : ∀ a ∈ P, 0 < a) (hx : 0 < x)
    (hy : 0 < y) (hxy : x ≠ y) (hxP : x ∉ P) (hyP : y ∉ P) :
    Dev P Q * Dev (insert x (insert y P)) Q =
      (Dev P Q * x - (A Q : ℤ) * M P) * (Dev P Q * y - (A Q : ℤ) * M P) -
        ((A Q : ℤ) * M P) ^ 2 := by
  rw [dev_insert2 hP hx hy hxy hxP hyP]
  ring

lemma not_mem_of_coprime_M {S : Finset ℕ} {x : ℕ} (hx1 : 1 < x) (h : Nat.Coprime x (M S)) :
    x ∉ S := by
  intro hx
  have := Nat.Coprime.eq_one_of_dvd h (Finset.dvd_prod_of_mem (fun a => a) hx)
  omega

lemma coprime_of_mem_of_coprime_M {S : Finset ℕ} {x a : ℕ} (ha : a ∈ S)
    (h : Nat.Coprime x (M S)) : Nat.Coprime x a :=
  Nat.Coprime.coprime_dvd_right (Finset.dvd_prod_of_mem (fun b => b) ha) h

/-- A two-element extension of a good state by new coprime elements is good again. -/
lemma good_extend {P Q : Finset ℕ} {x y : ℕ} (hG : Good P Q) (hx1 : 1 < x) (hy1 : 1 < y)
    (hxy : x ≠ y) (hxM : Nat.Coprime x (M P * M Q)) (hyM : Nat.Coprime y (M P * M Q))
    (hcxy : Nat.Coprime x y) (hpos : 0 < Dev (insert x (insert y P)) Q) :
    Good (insert x (insert y P)) Q := by
  obtain ⟨hP, hQ, hc, hPne, hQne, h1, -⟩ := hG
  have hxP : Nat.Coprime x (M P) := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hxM
  have hxQ : Nat.Coprime x (M Q) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hxM
  have hyP : Nat.Coprime y (M P) := Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hyM
  have hyQ : Nat.Coprime y (M Q) := Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hyM
  refine ⟨⟨?_, ?_⟩, hQ, ?_, ⟨x, Finset.mem_insert_self _ _⟩, hQne, ?_, hpos⟩
  · intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · omega
    rcases Finset.mem_insert.1 ha with rfl | ha
    · omega
    · exact hP.1 a ha
  · rw [Finset.coe_insert, Finset.coe_insert, Set.pairwise_insert, Set.pairwise_insert]
    refine ⟨⟨hP.2, fun b hb _ => ?_⟩, fun b hb hne => ?_⟩
    · have c := coprime_of_mem_of_coprime_M hb hyP
      exact ⟨c, c.symm⟩
    · rcases hb with rfl | hb
      · exact ⟨hcxy, hcxy.symm⟩
      · have c := coprime_of_mem_of_coprime_M hb hxP
        exact ⟨c, c.symm⟩
  · intro a ha b hb
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact coprime_of_mem_of_coprime_M hb hxQ
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact coprime_of_mem_of_coprime_M hb hyQ
    · exact hc a ha b hb
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_insert.1 h with e | h
      · omega
      rcases Finset.mem_insert.1 h with e | h
      · omega
      · exact h1 (Finset.mem_union_left _ h)
    · exact h1 (Finset.mem_union_right _ h)

/-- The open variant, exactly as stated in formal-conjectures (`coprime_one_notMem`). -/
def CoprimeOneNotMem : Prop :=
  ∃ P Q : Finset ℕ, 0 ∉ P ∩ Q ∧ 1 ∉ P ∪ Q ∧ 1 < P.card ∧ 1 < Q.card ∧
    (P : Set ℕ).Pairwise Nat.Coprime ∧ (Q : Set ℕ).Pairwise Nat.Coprime ∧
    1 = (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)

lemma closes_of_dev_one {P Q : Finset ℕ} (hG : Good P Q) (h1 : Dev P Q = 1) :
    CoprimeOneNotMem := by
  obtain ⟨hP, hQ, hc, hPne, hQne, hone, -⟩ := hG
  have hD : M Q * M P = A Q * A P + 1 := by
    unfold Dev at h1
    have : ((M Q * M P : ℕ) : ℤ) = ((A Q * A P + 1 : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  exact coprime_one_notMem_of_closing hP hQ hc hQne hPne hone hD

/-- The starting state `({2}, {3})`, with `Dev = 3·2 − 1·1 = 5`. -/
lemma good_two_three : Good {2} {3} := by
  refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ?_, by simp, by simp, by simp, ?_⟩
  · intro a ha b hb
    simp only [Finset.mem_singleton] at ha hb
    subst ha; subst hb
    decide
  · simp [Dev, M, A]

/-- **Main theorem.** The descent hypothesis implies the open coprime / 1-excluded variant of
Erdős #307. -/
theorem coprime_one_notMem_of_descent (H : DescentHyp) : CoprimeOneNotMem := by
  have key : ∀ n : ℕ, ∀ P Q : Finset ℕ, Good P Q → Dev P Q = n → CoprimeOneNotMem := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P Q hG hn
      by_cases hn1 : n = 1
      · exact closes_of_dev_one hG (by rw [hn, hn1]; norm_num)
      · have hD := hG.2.2.2.2.2.2
        have hgt : 1 < Dev P Q := by rw [hn] at hD ⊢; omega
        obtain ⟨x, y, hx1, hy1, hxy, hxM, hyM, hcxy, hpos, hlt⟩ := H P Q hG hgt
        have hG' := good_extend hG hx1 hy1 hxy hxM hyM hcxy hpos
        have hnat := Int.toNat_of_nonneg hpos.le
        refine ih (Dev (insert x (insert y P)) Q).toNat ?_ _ Q hG' hnat.symm
        omega
  exact key _ {2} {3} good_two_three (Int.toNat_of_nonneg good_two_three.2.2.2.2.2.2.le).symm

/-- **Sanity check: the unrestricted `DescentHyp` is FALSE**, so `coprime_one_notMem_of_descent`
is vacuous. At `({2}, {3})` (`Dev = 5`), new elements must be coprime to 6, so they are ≥ 5 and
`Dev′ = 5xy − 2(x + y) ≥ 105`. The halving mechanism only operates near a solution; see
`DescentHypBelow`. -/
theorem not_descentHyp : ¬ DescentHyp := by
  intro H
  have hgt : 1 < Dev {2} {3} := by simp [Dev, M, A]
  obtain ⟨x, y, hx1, hy1, hxy, hxM, hyM, -, -, hlt⟩ := H {2} {3} good_two_three hgt
  have hxP : x ∉ ({2} : Finset ℕ) := not_mem_of_coprime_M hx1
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hxM)
  have hyP : y ∉ ({2} : Finset ℕ) := not_mem_of_coprime_M hy1
    (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hyM)
  rw [dev_insert2 (by simp) (by omega) (by omega) hxy hxP hyP] at hlt
  have h5 : Dev {2} {3} = 5 := by simp [Dev, M, A]
  have hA : (A {3} : ℤ) * M {2} = 2 := by simp [M, A]
  rw [h5, hA] at hlt
  have hx2 : (2 : ℤ) ≤ x := by exact_mod_cast hx1
  have hy2 : (2 : ℤ) ≤ y := by exact_mod_cast hy1
  nlinarith

/-- **Near-solution descent hypothesis.** Restricted to good states with deviation ratio
`Dev / (M(P)·M(Q)) ≤ 1/K`, a class closed under the descent step (`Dev′ < Dev` while the
products grow). This is where Gemini's halving mechanism lives. -/
def DescentHypBelow (K : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Good P Q → 1 < Dev P Q → Dev P Q * K ≤ (M P : ℤ) * M Q →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ Nat.Coprime x (M P * M Q) ∧
      Nat.Coprime y (M P * M Q) ∧ Nat.Coprime x y ∧
      0 < Dev (insert x (insert y P)) Q ∧ Dev (insert x (insert y P)) Q < Dev P Q

/-- **Conditional existence (non-vacuous form).** If some good state lies in the near-solution
class `Dev·K ≤ M(P)M(Q)`, and every state of that class descends, then the open coprime variant
of Erdős #307 holds. -/
theorem coprime_one_notMem_of_descentBelow (K : ℕ) (H : DescentHypBelow K)
    (P0 Q0 : Finset ℕ) (hG0 : Good P0 Q0) (hK0 : Dev P0 Q0 * K ≤ (M P0 : ℤ) * M Q0) :
    CoprimeOneNotMem := by
  have key : ∀ n : ℕ, ∀ P Q : Finset ℕ, Good P Q → Dev P Q * K ≤ (M P : ℤ) * M Q →
      Dev P Q = n → CoprimeOneNotMem := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P Q hG hK hn
      by_cases hn1 : n = 1
      · exact closes_of_dev_one hG (by rw [hn, hn1]; norm_num)
      · have hD := hG.2.2.2.2.2.2
        have hgt : 1 < Dev P Q := by rw [hn] at hD ⊢; omega
        obtain ⟨x, y, hx1, hy1, hxy, hxM, hyM, hcxy, hpos, hlt⟩ := H P Q hG hgt hK
        have hG' := good_extend hG hx1 hy1 hxy hxM hyM hcxy hpos
        -- the class is closed: Dev′·K < Dev·K ≤ M(P)M(Q) ≤ M(P′)M(Q)
        have hxP : x ∉ P := not_mem_of_coprime_M hx1
          (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hxM)
        have hyP : y ∉ P := not_mem_of_coprime_M hy1
          (Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hyM)
        have hxyP : x ∉ insert y P := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hxy, hxP⟩
        have hM' : M (insert x (insert y P)) = x * (y * M P) := by
          rw [M_insert hxyP, M_insert hyP]
        have hMP : 0 < M P := M_pos hG.1.1
        have hMQ : 0 < M Q := M_pos hG.2.1.1
        have hgrow : (M P : ℤ) * M Q ≤ (M (insert x (insert y P)) : ℤ) * M Q := by
          rw [hM']
          have h1 : (M P : ℤ) ≤ (x : ℤ) * (y * M P) := by
            have : (1 : ℤ) ≤ (x : ℤ) * y := by
              have hx' : (1 : ℤ) ≤ x := by exact_mod_cast hx1.le
              have hy' : (1 : ℤ) ≤ y := by exact_mod_cast hy1.le
              nlinarith
            have hm : (0 : ℤ) ≤ M P := by exact_mod_cast hMP.le
            nlinarith
          push_cast
          exact mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hMQ.le)
        have hK' : Dev (insert x (insert y P)) Q * K ≤
            (M (insert x (insert y P)) : ℤ) * M Q := by
          have hk : (0 : ℤ) ≤ K := by exact_mod_cast Nat.zero_le K
          nlinarith
        have hnat := Int.toNat_of_nonneg hpos.le
        refine ih (Dev (insert x (insert y P)) Q).toNat ?_ _ Q hG' hK' hnat.symm
        omega
  exact key _ P0 Q0 hG0 hK0 (Int.toNat_of_nonneg hG0.2.2.2.2.2.2.le).symm

/-! ## The `Deep` class (Gemini's refinement) and arbitrary finite extensions -/

/-- **Local obstruction (Gemini, 2026-11-24).** If a prime `p` divides both `M(P)` and `A(Q)`, it
divides `Dev` for every extension of `P`, so one-sided descent can never reach `Dev = 1`. `Deep`
therefore requires `Coprime (M P) (A Q)`. -/
lemma dvd_dev_of_dvd {P Q : Finset ℕ} {p : ℕ} (hP : p ∣ M P) (hQ : p ∣ A Q) :
    (p : ℤ) ∣ Dev P Q := by
  unfold Dev
  exact dvd_sub (Dvd.dvd.mul_left (by exact_mod_cast hP) _)
    (Dvd.dvd.mul_right (by exact_mod_cast hQ) _)

/-- Deep near-solution states: good, `σ(Q) ≥ 1`, no local obstruction, large, and
`Dev² ≤ M(P)M(Q)`, so the halving start point `q₀ ≥ √M`. Closed under descent. -/
def Deep (M₀ : ℕ) (P Q : Finset ℕ) : Prop :=
  Good P Q ∧ M Q ≤ A Q ∧ Nat.Coprime (M P) (A Q) ∧ M₀ ≤ M P * M Q ∧
    Dev P Q ^ 2 ≤ (M P : ℤ) * M Q

/-- **Deep descent hypothesis.** Every deep state with `Dev > 1` admits a finite extension `S` of
`P` by new elements, pairwise coprime and coprime to `M(P)·M(Q)·A(Q)`, that lowers the
(positive) deviation. Gemini's two- and three-element halving pairs are special cases.
Heuristic support (Gemini, reported, not checked by Claude): with arbitrary finite `S`, the expected
number of descending extensions grows fast enough that a union bound over all deep states
converges (Poisson model); Ford-type correlations are not ruled out. -/
def DescentHypDeep (M₀ : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Deep M₀ P Q → 1 < Dev P Q →
    ∃ S : Finset ℕ, (∀ s ∈ S, 1 < s ∧ Nat.Coprime s (M P * M Q * A Q)) ∧
      (S : Set ℕ).Pairwise Nat.Coprime ∧ 0 < Dev (P ∪ S) Q ∧ Dev (P ∪ S) Q < Dev P Q

lemma deep_extend {M₀ : ℕ} {P Q S : Finset ℕ} (hD : Deep M₀ P Q)
    (hS : ∀ s ∈ S, 1 < s ∧ Nat.Coprime s (M P * M Q * A Q))
    (hSc : (S : Set ℕ).Pairwise Nat.Coprime) (hpos : 0 < Dev (P ∪ S) Q)
    (hlt : Dev (P ∪ S) Q < Dev P Q) : Deep M₀ (P ∪ S) Q := by
  obtain ⟨⟨hP, hQ, hc, hPne, hQne, h1, hDpos⟩, hMQ, hcop, hM0, hsq⟩ := hD
  have hsP : ∀ s ∈ S, Nat.Coprime s (M P) := fun s hs =>
    Nat.Coprime.coprime_dvd_right (Dvd.intro (M Q * A Q) (by ring)) (hS s hs).2
  have hsQ : ∀ s ∈ S, Nat.Coprime s (M Q) := fun s hs =>
    Nat.Coprime.coprime_dvd_right (Dvd.intro (M P * A Q) (by ring)) (hS s hs).2
  have hsA : ∀ s ∈ S, Nat.Coprime s (A Q) := fun s hs =>
    Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) (hS s hs).2
  have hdisj : Disjoint P S := by
    rw [Finset.disjoint_left]
    intro a haP haS
    have := Nat.Coprime.eq_one_of_dvd (hsP a haS) (Finset.dvd_prod_of_mem (fun b => b) haP)
    have := (hS a haS).1
    omega
  have hMU : M (P ∪ S) = M P * M S := Finset.prod_union hdisj
  have hMS : 0 < M S := Finset.prod_pos fun s hs => by have := (hS s hs).1; omega
  have hMP : 0 < M P := M_pos hP.1
  have hMQpos : 0 < M Q := M_pos hQ.1
  have hgrow : M P * M Q ≤ M (P ∪ S) * M Q := by
    rw [hMU]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hMS)
  refine ⟨⟨⟨fun a ha => ?_, ?_⟩, hQ, ?_, ?_, hQne, ?_, hpos⟩, hMQ, ?_, ?_, ?_⟩
  · rcases Finset.mem_union.1 ha with h | h
    · exact hP.1 a h
    · have := (hS a h).1; omega
  · intro a ha b hb hab
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hP.2 ha hb hab
    · exact (coprime_of_mem_of_coprime_M ha (hsP b hb)).symm
    · exact coprime_of_mem_of_coprime_M hb (hsP a ha)
    · exact hSc ha hb hab
  · intro a ha b hb
    rcases Finset.mem_union.1 ha with h | h
    · exact hc a h b hb
    · exact coprime_of_mem_of_coprime_M hb (hsQ a h)
  · obtain ⟨a, ha⟩ := hPne; exact ⟨a, Finset.mem_union_left _ ha⟩
  · intro h
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact h1 (Finset.mem_union_left _ h)
      · have := (hS 1 h).1; omega
    · exact h1 (Finset.mem_union_right _ h)
  · rw [hMU]
    exact Nat.Coprime.mul_left hcop (Nat.Coprime.prod_left fun s hs => hsA s hs)
  · exact le_trans hM0 hgrow
  · have h0 : (0 : ℤ) < Dev (P ∪ S) Q := hpos
    have hsq' : Dev (P ∪ S) Q ^ 2 < Dev P Q ^ 2 := by nlinarith
    have : ((M P * M Q : ℕ) : ℤ) ≤ ((M (P ∪ S) * M Q : ℕ) : ℤ) := by exact_mod_cast hgrow
    push_cast at this
    linarith

/-- **Conditional existence (Deep form).** If the deep descent hypothesis holds at level `M₀`, and
some deep state exists at that level, the open coprime / 1-excluded variant of Erdős #307 holds. -/
theorem coprime_one_notMem_of_descentDeep (M₀ : ℕ) (H : DescentHypDeep M₀)
    (P0 Q0 : Finset ℕ) (h0 : Deep M₀ P0 Q0) : CoprimeOneNotMem := by
  have key : ∀ n : ℕ, ∀ P Q : Finset ℕ, Deep M₀ P Q → Dev P Q = n → CoprimeOneNotMem := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro P Q hD hn
      by_cases hn1 : n = 1
      · exact closes_of_dev_one hD.1 (by rw [hn, hn1]; norm_num)
      · have hDp := hD.1.2.2.2.2.2.2
        have hgt : 1 < Dev P Q := by rw [hn] at hDp ⊢; omega
        obtain ⟨S, hS, hSc, hpos, hlt⟩ := H P Q hD hgt
        have hD' := deep_extend hD hS hSc hpos hlt
        have hnat := Int.toNat_of_nonneg hpos.le
        refine ih (Dev (P ∪ S) Q).toNat ?_ _ Q hD' hnat.symm
        omega
  exact key _ P0 Q0 h0 (Int.toNat_of_nonneg h0.1.2.2.2.2.2.2.le).symm

/-! ## Egyptian-fraction reformulation -/

/-- **Extension formula.** For a disjoint positive extension `S` of `P`:
`Dev(P ∪ S, Q) = M(S)·Dev(P, Q) − E·A(S)` with `E = A(Q)·M(P)`. So descent is the statement
`σ(S) ∈ (t − t/M(S), t)` with `t = Dev/E`: an Egyptian underapproximation of `t` with relative
error below `1/∏S` (`σ(S) = t` exactly would be a solution of #307). -/
lemma dev_union {P Q S : Finset ℕ} (hP : ∀ a ∈ P, 0 < a) (hS : ∀ s ∈ S, 0 < s)
    (hd : Disjoint P S) :
    Dev (P ∪ S) Q = (M S : ℤ) * Dev P Q - ((A Q : ℤ) * M P) * A S := by
  unfold Dev
  rw [A_union hP hS hd, M_union hd]
  push_cast
  ring

/-- The descent hypothesis in Egyptian-fraction form (same conclusion, stated through
`M(S)·Dev − E·A(S)`); it implies `DescentHypDeep`. -/
def EgyptHypDeep (M₀ : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Deep M₀ P Q → 1 < Dev P Q →
    ∃ S : Finset ℕ, (∀ s ∈ S, 1 < s ∧ Nat.Coprime s (M P * M Q * A Q)) ∧
      (S : Set ℕ).Pairwise Nat.Coprime ∧
      0 < (M S : ℤ) * Dev P Q - ((A Q : ℤ) * M P) * A S ∧
      (M S : ℤ) * Dev P Q - ((A Q : ℤ) * M P) * A S < Dev P Q

theorem descentHypDeep_of_egypt {M₀ : ℕ} (H : EgyptHypDeep M₀) : DescentHypDeep M₀ := by
  intro P Q hD hgt
  obtain ⟨S, hS, hSc, h1, h2⟩ := H P Q hD hgt
  refine ⟨S, hS, hSc, ?_, ?_⟩ <;>
  · have hdisj : Disjoint P S := by
      rw [Finset.disjoint_left]
      intro a haP haS
      have hc : Nat.Coprime a (M P) := Nat.Coprime.coprime_dvd_right
        (Dvd.intro (M Q * A Q) (by ring)) (hS a haS).2
      have := Nat.Coprime.eq_one_of_dvd hc (Finset.dvd_prod_of_mem (fun b => b) haP)
      have := (hS a haS).1
      omega
    rwa [dev_union hD.1.1.1 (fun s hs => by have := (hS s hs).1; omega) hdisj]

/-! ## A proved special case: the greedy element -/

/-- In a deep state, `Dev` and `E = A(Q)·M(P)` share no prime factor. -/
lemma not_dvd_dev_and_E {M₀ : ℕ} {P Q : Finset ℕ} (hD : Deep M₀ P Q) {p : ℕ} (hp : p.Prime)
    (h1 : (p : ℤ) ∣ Dev P Q) (h2 : p ∣ A Q * M P) : False := by
  obtain ⟨⟨hP, hQ, -, -, -, -, -⟩, -, hcop, -, -⟩ := hD
  have cAP := coprime_A_M hP
  have cAQ := coprime_A_M hQ
  have bad : ∀ {a b : ℕ}, Nat.Coprime a b → p ∣ a → p ∣ b → False := fun hab ha hb => by
    have : p ∣ Nat.gcd _ _ := Nat.dvd_gcd ha hb
    rw [hab] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  unfold Dev at h1
  rcases (Nat.Prime.dvd_mul hp).1 h2 with hA | hM
  · -- p ∣ A Q ⇒ p ∣ M Q · M P
    have : (p : ℤ) ∣ (M Q : ℤ) * M P := by
      have hAA : (p : ℤ) ∣ (A Q : ℤ) * A P := Dvd.dvd.mul_right (by exact_mod_cast hA) _
      have := dvd_add h1 hAA
      simpa using this
    have : p ∣ M Q * M P := by exact_mod_cast this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact bad cAQ hA h
    · exact bad hcop h hA
  · -- p ∣ M P ⇒ p ∣ A Q · A P
    have : (p : ℤ) ∣ (A Q : ℤ) * A P := by
      have hMM : (p : ℤ) ∣ (M Q : ℤ) * M P := Dvd.dvd.mul_left (by exact_mod_cast hM) _
      have := dvd_sub hMM h1
      simpa using this
    have : p ∣ A Q * A P := by exact_mod_cast this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact bad hcop hM h
    · exact bad cAP h hM

/-- **Greedy descent (proved).** In a deep state with `Dev > 1`, if the greedy element
`s = ⌊E/Dev⌋ + 1` (`E = A(Q)·M(P)`) is `> 1` and coprime to `M(P)·M(Q)·A(Q)`, then `S = {s}`
descends: `Dev′ = Dev − (E mod Dev) ∈ (0, Dev)`. -/
theorem greedy_descends {M₀ : ℕ} {P Q : Finset ℕ} (hD : Deep M₀ P Q) (hgt : 1 < Dev P Q)
    (hs1 : 1 < A Q * M P / (Dev P Q).toNat + 1)
    (hsc : Nat.Coprime (A Q * M P / (Dev P Q).toNat + 1) (M P * M Q * A Q)) :
    ∃ S : Finset ℕ, (∀ s ∈ S, 1 < s ∧ Nat.Coprime s (M P * M Q * A Q)) ∧
      (S : Set ℕ).Pairwise Nat.Coprime ∧ 0 < Dev (P ∪ S) Q ∧ Dev (P ∪ S) Q < Dev P Q := by
  obtain ⟨d, hdD⟩ : ∃ d : ℕ, (d : ℤ) = Dev P Q := ⟨(Dev P Q).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hdt : (Dev P Q).toNat = d := by rw [← hdD]; simp
  rw [hdt] at hs1 hsc
  have hd1 : 1 < d := by omega
  -- d does not divide E = A(Q)·M(P) (coprime, d > 1)
  have hmod : A Q * M P % d ≠ 0 := by
    intro h0
    have hdvd : d ∣ A Q * M P := Nat.dvd_of_mod_eq_zero h0
    have hp := Nat.minFac_prime (show d ≠ 1 by omega)
    exact not_dvd_dev_and_E hD hp (by rw [← hdD]; exact_mod_cast Nat.minFac_dvd d)
      ((Nat.minFac_dvd d).trans hdvd)
  have hlt : A Q * M P % d < d := Nat.mod_lt _ (by omega)
  have hdiv := Nat.div_add_mod (A Q * M P) d
  have hsP : A Q * M P / d + 1 ∉ P := by
    intro hm
    have hc : Nat.Coprime (A Q * M P / d + 1) (M P) := Nat.Coprime.coprime_dvd_right
      (Dvd.intro (M Q * A Q) (by ring)) hsc
    have := Nat.Coprime.eq_one_of_dvd hc (Finset.dvd_prod_of_mem (fun b => b) hm)
    omega
  have hdisj : Disjoint P {A Q * M P / d + 1} := Finset.disjoint_singleton_right.2 hsP
  have hform := dev_union (Q := Q) hD.1.1.1
    (fun t ht => by rw [Finset.mem_singleton.1 ht]; omega) hdisj
  have hMs : M {A Q * M P / d + 1} = A Q * M P / d + 1 := by simp [M]
  have hAs : A {A Q * M P / d + 1} = 1 := by simp [A, M]
  rw [hMs, hAs] at hform
  have key : Dev (P ∪ {A Q * M P / d + 1}) Q = (d : ℤ) - ((A Q * M P % d : ℕ) : ℤ) := by
    rw [hform, ← hdD]
    have h' : ((A Q * M P : ℕ) : ℤ) =
        (d : ℤ) * ((A Q * M P / d : ℕ) : ℤ) + ((A Q * M P % d : ℕ) : ℤ) := by
      exact_mod_cast hdiv.symm
    push_cast at h' ⊢
    linear_combination (-1 : ℤ) * h'
  have hr : 0 < A Q * M P % d := Nat.pos_of_ne_zero hmod
  refine ⟨{A Q * M P / d + 1}, ?_, by simp, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.1 ht]
    exact ⟨hs1, hsc⟩
  · rw [key]; omega
  · rw [key, ← hdD]; omega

/-- So the hypothesis only needs assuming at **hard** states, where the greedy element is not
admissible. -/
def EgyptHypHard (M₀ : ℕ) : Prop :=
  ∀ P Q : Finset ℕ, Deep M₀ P Q → 1 < Dev P Q →
    ¬ (1 < A Q * M P / (Dev P Q).toNat + 1 ∧
      Nat.Coprime (A Q * M P / (Dev P Q).toNat + 1) (M P * M Q * A Q)) →
    ∃ S : Finset ℕ, (∀ s ∈ S, 1 < s ∧ Nat.Coprime s (M P * M Q * A Q)) ∧
      (S : Set ℕ).Pairwise Nat.Coprime ∧ 0 < Dev (P ∪ S) Q ∧ Dev (P ∪ S) Q < Dev P Q

theorem descentHypDeep_of_hard {M₀ : ℕ} (H : EgyptHypHard M₀) : DescentHypDeep M₀ := by
  intro P Q hD hgt
  by_cases hg : 1 < A Q * M P / (Dev P Q).toNat + 1 ∧
      Nat.Coprime (A Q * M P / (Dev P Q).toNat + 1) (M P * M Q * A Q)
  · exact greedy_descends hD hgt hg.1 hg.2
  · exact H P Q hD hgt hg

/-- **Headline.** The open coprime / 1-excluded variant of Erdős #307 follows from the descent
hypothesis at *hard* deep states only (those whose greedy element is not admissible), given one
deep seed. Easy states are handled unconditionally by `greedy_descends`. -/
theorem coprime_one_notMem_of_hard (M₀ : ℕ) (H : EgyptHypHard M₀) (P0 Q0 : Finset ℕ)
    (h0 : Deep M₀ P0 Q0) : CoprimeOneNotMem :=
  coprime_one_notMem_of_descentDeep M₀ (descentHypDeep_of_hard H) P0 Q0 h0

/-- Gemini's halving form (`Dev′ < Dev/2`) is a special case of the descent hypothesis. -/
theorem descentHyp_of_halving
    (H : ∀ P Q : Finset ℕ, Good P Q → 1 < Dev P Q →
      ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ Nat.Coprime x (M P * M Q) ∧
        Nat.Coprime y (M P * M Q) ∧ Nat.Coprime x y ∧
        0 < Dev (insert x (insert y P)) Q ∧ 2 * Dev (insert x (insert y P)) Q < Dev P Q) :
    DescentHyp := by
  intro P Q hG hgt
  obtain ⟨x, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := H P Q hG hgt
  exact ⟨x, y, h1, h2, h3, h4, h5, h6, h7, by linarith⟩

end OMA.Phillips307

-- ===== Erdos307/ImplicitChain.lean =====

/-!
# Kernel check of implicit descent chains (Claude, 2026-11-25)

A chain is given by `Q`, a seed `P₀` and deviations `d₀, d₁, …, dₙ`. The elements are
`sⱼ = (Eⱼ + dⱼ₊₁)/dⱼ` with `E₀ = A(Q)·M(P₀)` and `Eⱼ₊₁ = Eⱼ·sⱼ`. They are never computed: a Bool checker
works with residues only, and `chain_sound` turns a `true` answer into the hypotheses of `closing`.

* `implicit_step`: one step preserves admissibility, cross-coprimality and `1 ∉ P`, and moves `Dev` from
  `d` to `d'`.
* `stepCheck`, `stepCheck_sound`: the residue checker and its soundness.
-/

namespace OMA.Phillips307

open Finset

/-- **One implicit step.** If `s·d = E + d'` with `E = A(Q)·M(P)`, `d'` coprime to `E`, `s` coprime to
every element of `Q` and `s > 1`, then `insert s P` is again admissible, cross-coprime with `Q`, free
of `1`, and has deviation `d'`. -/
theorem implicit_step {P Q : Finset ℕ} {d d' s : ℕ}
    (hP : Admissible P) (hcross : ∀ a ∈ P, ∀ b ∈ Q, Nat.Coprime a b) (h1 : 1 ∉ P)
    (hdev : Dev P Q = d)
    (hs : s * d = A Q * M P + d') (hcop : Nat.Coprime d' (A Q * M P))
    (hsQ : ∀ q ∈ Q, Nat.Coprime s q) (hs1 : 1 < s) :
    s ∉ P ∧ Admissible (insert s P) ∧ (∀ a ∈ insert s P, ∀ b ∈ Q, Nat.Coprime a b) ∧
      1 ∉ insert s P ∧ Dev (insert s P) Q = d' ∧ A Q * M (insert s P) = (A Q * M P) * s := by
  set E := A Q * M P with hE
  -- s is coprime to E: a common prime would divide s·d − E = d'
  have hsE : Nat.Coprime s E := by
    apply Nat.coprime_of_dvd
    intro l hl hls hlE
    have h1' : l ∣ E + d' := hs ▸ Dvd.dvd.mul_right hls d
    have hld' : l ∣ d' := (Nat.dvd_add_right hlE).mp h1'
    have : l ∣ Nat.gcd d' E := Nat.dvd_gcd hld' hlE
    rw [hcop] at this
    exact hl.one_lt.ne' (Nat.dvd_one.mp this)
  have hMdvd : ∀ p ∈ P, p ∣ E := fun p hp =>
    Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hp) _
  have hsP : s ∉ P := by
    intro hsP
    have : Nat.gcd s E = s := Nat.gcd_eq_left (hMdvd s hsP)
    rw [hsE] at this
    omega
  refine ⟨hsP, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · omega
    · exact hP.1 a ha
  · rw [Finset.coe_insert]
    refine Set.Pairwise.insert hP.2 fun p hp _ => ?_
    have hc : Nat.Coprime s p := Nat.Coprime.coprime_dvd_right (hMdvd p hp) hsE
    exact ⟨hc, hc.symm⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hsQ b hb
    · exact hcross a ha b hb
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · exact h1 h
  · have hS : ∀ x ∈ ({s} : Finset ℕ), 0 < x := by
      intro x hx; rw [Finset.mem_singleton] at hx; omega
    have hdisj : Disjoint P {s} := Finset.disjoint_singleton_right.mpr hsP
    have hform := dev_union (Q := Q) hP.1 hS hdisj
    have hMs : M ({s} : Finset ℕ) = s := by simp [M]
    have hAs : A ({s} : Finset ℕ) = 1 := by
      simp only [A, hMs, Finset.sum_singleton]; exact Nat.div_self (by omega)
    rw [show insert s P = P ∪ {s} by rw [Finset.insert_eq, Finset.union_comm], hform, hMs, hAs, hdev]
    have : ((s * d : ℕ) : ℤ) = ((E + d' : ℕ) : ℤ) := by rw [hs]
    push_cast at this
    simp only [hE] at this ⊢
    push_cast
    linarith
  · rw [M, Finset.prod_insert hsP]
    simp only [hE, M]
    ring

/-- Cap for the running lower bound on `E` (any value ≥ 2·max dⱼ works). -/
def capLB : ℕ := 10 ^ 200

/-- **The residue checker.** `R` is the current modulus, `Em` the residue of the implicit `E`, `lb` a lower
bound for `E`, `d` the current deviation; the list holds the remaining deviations. -/
def stepCheck (qs : List ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, d, [] => d == 1
  | R, Em, lb, d, d' :: rest =>
    ((Em + d') % d == 0) && (Nat.gcd (Em % d') d' == 1) && (d' != 0) &&
      qs.all (fun q => Nat.gcd ((((Em + d') % R) / d) % q) q == 1) && Nat.ble (2 * d) (lb + d') &&
      stepCheck qs (R / d) ((Em % (R / d)) * (((Em + d') % R) / d) % (R / d))
        (min capLB (lb * ((lb + d') / d))) d' rest

/-- **Soundness of the residue checker.** -/
theorem stepCheck_sound {Q : Finset ℕ} {qs : List ℕ} (hqs : ∀ q ∈ Q, q ∈ qs) :
    ∀ (rest : List ℕ) (P : Finset ℕ) (d R Em lb : ℕ),
      Admissible P → (∀ a ∈ P, ∀ b ∈ Q, Nat.Coprime a b) → 1 ∉ P → P.Nonempty →
      Dev P Q = d → 0 < d → R = M Q * (d :: rest).prod → Em ≡ A Q * M P [MOD R] →
      lb ≤ A Q * M P → stepCheck qs R Em lb d rest = true →
      ∃ P' : Finset ℕ, Admissible P' ∧ (∀ a ∈ P', ∀ b ∈ Q, Nat.Coprime a b) ∧ 1 ∉ P' ∧
        P'.Nonempty ∧ Dev P' Q = 1 := by
  intro rest
  induction rest with
  | nil =>
    intro P d R Em lb hP hcross h1 hne hdev _ _ _ _ hchk
    simp only [stepCheck, beq_iff_eq] at hchk
    exact ⟨P, hP, hcross, h1, hne, by rw [hdev, hchk]; rfl⟩
  | cons d' rest ih =>
    intro P d R Em lb hP hcross h1 hne hdev hd hR hEm hlb hchk
    simp only [stepCheck, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, List.all_eq_true,
      Nat.ble_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hi, hii⟩, hd'0⟩, hiii⟩, hiv⟩, hnext⟩ := hchk
    set E := A Q * M P with hE
    set Rn := M Q * (d' :: rest).prod with hRn
    have hRdRn : R = d * Rn := by rw [hR, hRn, List.prod_cons]; ring
    have hRdiv : R / d = Rn := by rw [hRdRn, Nat.mul_div_cancel_left _ hd]
    have hdR : d ∣ R := ⟨Rn, hRdRn⟩
    have hRnR : Rn ∣ R := ⟨d, by rw [hRdRn]; ring⟩
    have hd'R : d' ∣ R := by
      rw [hRdRn, hRn, List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right d' _) _) _
    -- (i) integrality
    have hEmd : Em ≡ E [MOD d] := Nat.ModEq.of_dvd hdR hEm
    have hdiv : d ∣ E + d' := by
      apply Nat.dvd_of_mod_eq_zero
      have := (hEmd.add_right d').symm
      unfold Nat.ModEq at this; rw [this]; exact hi
    set s := (E + d') / d with hsdef
    have hs : s * d = E + d' := Nat.div_mul_cancel hdiv
    -- (ii) coprimality with E
    have hcop : Nat.Coprime d' E := by
      have h' : Em % d' = E % d' := Nat.ModEq.of_dvd hd'R hEm
      rw [h'] at hii
      unfold Nat.Coprime; rw [Nat.gcd_rec]; exact hii
    -- s modulo Rn
    have hsm : ((Em + d') % R) / d ≡ s [MOD Rn] := by
      have ht : (Em + d') % R ≡ E + d' [MOD R] := (Nat.mod_modEq _ _).trans (hEm.add_right d')
      have htd : d ∣ (Em + d') % R := by
        apply Nat.dvd_of_mod_eq_zero
        have := Nat.ModEq.of_dvd hdR ht
        unfold Nat.ModEq at this; rw [this]; exact Nat.mod_eq_zero_of_dvd hdiv
      have e1 : (Em + d') % R = d * (((Em + d') % R) / d) := (Nat.mul_div_cancel' htd).symm
      have e2 : E + d' = d * s := by rw [mul_comm]; exact hs.symm
      rw [e1, e2] at ht
      rw [hRdRn] at ht ⊢
      exact Nat.ModEq.mul_left_cancel' (c := d) (by omega) ht
    -- (iii) s coprime to Q
    have hsQ : ∀ q ∈ Q, Nat.Coprime s q := by
      intro q hq
      have hqRn : q ∣ Rn := Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hq) _
      have h3 := hiii q (hqs q hq)
      have h' : (((Em + d') % R) / d) % q = s % q := Nat.ModEq.of_dvd hqRn hsm
      rw [h'] at h3
      have : Nat.gcd q s = 1 := by rw [Nat.gcd_rec]; exact h3
      exact Nat.Coprime.symm this
    -- (iv) s > 1
    have hs1 : 1 < s := by
      have h2 : 2 * d ≤ E + d' := le_trans hiv (by omega)
      rw [← hs] at h2
      have : 2 ≤ s := Nat.le_of_mul_le_mul_right (by rw [mul_comm] at h2; linarith [h2]) hd
      omega
    obtain ⟨hsP, hP', hcross', h1', hdev', hE'⟩ :=
      implicit_step hP hcross h1 hdev hs hcop hsQ hs1
    refine ih (insert s P) d' Rn ((Em % Rn) * (((Em + d') % R) / d) % Rn)
      (min capLB (lb * ((lb + d') / d))) hP' hcross' h1' (Finset.insert_nonempty _ _) hdev'
      (by omega) hRn ?_ ?_ ?_
    · rw [hE']
      have hEmRn : Em % Rn ≡ E [MOD Rn] := (Nat.mod_modEq _ _).trans (Nat.ModEq.of_dvd hRnR hEm)
      exact (Nat.mod_modEq _ _).trans (hEmRn.mul hsm)
    · rw [hE']
      refine le_trans (min_le_right _ _) (Nat.mul_le_mul hlb ?_)
      exact Nat.div_le_div_right (by omega)
    · rw [hRdiv] at hnext; exact hnext

/-- **From a passing check to the open statement.** -/
theorem coprime_one_notMem_of_stepCheck {Q P0 : Finset ℕ} {qs : List ℕ} (hqs : ∀ q ∈ Q, q ∈ qs)
    (hQ : Admissible Q) (hQne : Q.Nonempty) (h1Q : 1 ∉ Q)
    (hP0 : Admissible P0) (hcross : ∀ a ∈ P0, ∀ b ∈ Q, Nat.Coprime a b) (h1P : 1 ∉ P0)
    (hP0ne : P0.Nonempty) {d0 : ℕ} (hdev : Dev P0 Q = d0) (hd0 : 0 < d0) (rest : List ℕ)
    (hchk : stepCheck qs (M Q * (d0 :: rest).prod) ((A Q * M P0) % (M Q * (d0 :: rest).prod))
      (A Q * M P0) d0 rest = true) : CoprimeOneNotMem := by
  obtain ⟨P, hP, hc, h1, hne, hdev1⟩ := stepCheck_sound hqs rest P0 d0 _ _ _ hP0 hcross h1P hP0ne
    hdev hd0 rfl (Nat.mod_modEq _ _) le_rfl hchk
  refine closes_of_dev_one ⟨hP, hQ, hc, hne, hQne, ?_, by rw [hdev1]; norm_num⟩ hdev1
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact h1 h
  · exact h1Q h

end OMA.Phillips307

-- ===== Erdos307/CoprimeSolution.lean =====
/-!
# Kernel-checked certificate: a solution of the coprime, 1-excluded variant of Erdős #307

Certificate `erdos307-coprime/certificate.txt` (sha256 ecb1397a93bd72bd3ecc628416c6225fcb34c4f2a080579c45f59c4014473119),
found by a residue-only beam descent (Fable session, 2026-11-25). The deviations below define 913 implicit
elements; the kernel runs `stepCheck` on them, and `coprime_one_notMem_of_stepCheck` concludes.
-/
namespace OMA.Phillips307

set_option maxRecDepth 1000000 in
def solQ : List ℕ := [2, 3, 7, 41]
set_option maxRecDepth 1000000 in
def solP0 : List ℕ := [5, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271]
set_option maxRecDepth 1000000 in
def solD0 : ℕ := 0x2b86ee14aabe2e9962635499fc288edf75e0f1a5feac212e5d18ed92ed69f3ea1bf5e684a60acb8c0136b22ae6
set_option maxRecDepth 1000000 in
def solRest : List ℕ := [
  0x7c0a7d6d8b6c55a093bae3b4ccef415607f2c05395ae358c2e19fc287dc2f5bf3fcbd85084a398ffa2a294d20649,
  0x425026298e56ed89d032dd67f92875f169b37817b71b3a8e491aee49f94d6861611b847db887c03ddb0a0f13e8f6,
  0x6a28bdb4216ac4f02172318d69b3453ca1e37991dccb230041fac64bb8443db750c31cb2ae8dc603ab0063e83,
  0xca1acf1ce6689f3cebd26abbc8d415759e4edbba8a81537c548e8037a4141db50f9287ed2ccfe7d107ec4c19806,
  0x6af51341ea31497951f123f2bc2d122995f6f788bd475ce1457a9ad31efd4d7221c72a8087383ac543537261,
  0x5b6d671bce4fa4659a82b7fe9dd3354e47560b87ecfd501bdc7707c3c40709c795a9fd284783c57c91389afeeb00,
  0x1c14190df9b81aa563d711e35931c5d1cf505451590f5a825279567b77d265f98d2b081990d32d2bff96c5f,
  0x2b21524f71084a139f0f5cf87db0c6f51fd4a7c001c858a667a3d9e4428bb3f1a32052343684e2b9138616a50a,
  0x706736708a377465b73977b76949f1996649099101e0107d786cb9ae7a61d222cc4ca6b97531702f3b05a365,
  0x27516f498bb9ee5e69cc4548af2367797ccfcc47c3be9ecb1ee31d1446ac80cff93f3f8e43e28c918e62cfae2,
  0x7d8d49bc14686a4f915036a03e2245ec48869eeff0215c49b762c2ca8a2766debe3f31ffd5eff3513a672169e7,
  0x18b58af5c397ecc489385e1f92d49cc25f9ef901dffdbb4d954710ace7e0c419df070a0689a5c9a6c93c332,
  0xa8bf905d6e6c7b856290786d90de73ceaacecb285f908ccea95b776d5c6f6d34ad49b2272d7f2945096dd47cd,
  0xab0d14d641fc216a8a9c242d3f3ebb805189f56f28930eb0ed5c4b8db0b8822f45d51791c1534e54c49f3586,
  0xda3a677db685a389af29e720679f32fa63577d80d9321da8f01e621378b44976ff96f41466590c7c5feea43b,
  0x228b71f6c1abf397b7876b0398610115722a2280f219ea89f5be32fcaff0230f3889a6865d05a4b6d6bbcd0c,
  0x1adab96b52e8e6a0ffe1006c0ae5dbd5d657a59089eaf5e2a81a2b92be9bf56f05c24997cfbc433d1d46755,
  0x1c2f7cccad2a7d8ef8989c884463c2f68360a8c19eb3a562f9adc7bfddeb66263a2da8186a5d778f10b0d7dce,
  0x213dbc0cc9808b42e1104c93b06031d38a7503909d034230f95474501692192e5fd006ff8c22e944ee4f044df7,
  0x67f559f72b3bf35f9a7b9cdf087e84fbbb2b80c9e20eeb3c93071e635ae4ed1444954d7657159222030750,
  0x3236c2e12d719379c76ca575eae78aded0d5dd7acaca99d4ac7766626a68b80edac13ab36132efefdc2c5e69,
  0x2039f77e3dc6105b98acd98c7708d7469d15377f4a24b1a0c417742d3129571bf4dd7fc11b691de380f31dff54,
  0x2b562c34a7a819f9e82e405cf51e4b7b8530d03a32b34e3b10980157a2af11f93555b1741884b10201340f,
  0x1f1ac5035f6015931342e2cbdcf14747daf0055a29caa845c984fd3b1ae273f5d9357d9c37bbbfaabfed5caa,
  0x332cd326be7f8dff673e21d2af8cc09deea553c6cc221aa291e5945bffb2e9de04081ee487f2bf5af03899,
  0x39d86c2cb954913cfc48681713adec366bcc3224f6aaac94fcc78f1c79a8e9907e1f5106710decbd0344,
  0x1b21d820187e49239403bd016baf0596251bdd5ca46a3b296f89b4597b5027589df0f0e238a2fb071b7f,
  0x157df1a091ac1a587e9d60c205177d8a2297e6984db87a84b6049b57934b5affaac87e2a03f98a7e23358,
  0x242097d3744050ab7228b4a2b1cb5d5a7230539bc3faecd584872db7d85dd787bb65d209fb4088704038d89,
  0x4956831e05cb1c9c98018aa7cd167062a3e1383adc7f28e9a0a158b84e0f3e1b19c6243e66cf717503b0,
  0x8171f7de64acfc6e24f43ae0e3451fcb6489d30bf53b8341e9edee754535868ca984edac759b3e244d7c7bf,
  0xe50f223a2b1bd196e8508bd94f8d4eae870c8cedd93e89f38f6f48ffe8225662e2fef9e223d3d06a40a,
  0x4665e695c13ce0693d205c70ba7204014f3125704c2495073ddcc50f9a635df5e5e8326801537cefa19ca425,
  0xc9b685b89d6c97dcd4576739610df679c33e98e9ab4f563160c1b5077423ffc2a0bdaa73a4a420b73b473c,
  0x6f1061c63b443832bea97853341752aa94fbc1ef1b167888506000fbc848bbd76bbaf9e157862038f12ecb,
  0x4abb950e523ace187b9e479085bf6f2e4ded1f0b9598d2568d3818726c00657393848bf2e257d05d7c78dc,
  0x171b177feaafeda870fcace21c30804acebe86e9a23f3fc7511212d1a815ee0537ea86d8a091d3494508d81d,
  0x47318aa0ddae4a591955882c73dfba02203f9814e228a9c6dba80640cb648a6e0a728b88ac9e8fd89b44da,
  0x9dc20e24e7a1e13efb7698f691f42b38154cf472cb32dbc89d6202ef68fbb720d0ca708d9224aa560f1c3ef,
  0xaf177a5dc2d0d3108dff393ee2e3f897e2a4a7056c9a8c860774ad48c82e76a438006425880350ce5e0b648,
  0xcc8ae1aaf835fa3019467d96d175644d93500035b5f823396353d0498b23c08c10684f121398d21c33461,
  0x2f3863284cf72882738e7526174e0e03c4c8c30ff2e40271e08254f8e2639fe783a1fe4af91f84151a02,
  0x745dd635b06d772ef7bada4b10524a046ec2652239e657a5a3fa0709fe6e6c42948a990bf42a27dc16b,
  0x7d1fb4b45ec07cba47ec8b8c817737342de396ac62c6ba9eb95f909aa5722f210c0d029d7a2fb1821fb5e44,
  0xf31f2cb4442eb33c23bbc1c26c9b6793d6c40e03384cd7857b0893f04d7e222c12234b70204878fd6865,
  0x330be5f96fc2dffe3f8e8d07d8a57680c90592c0bf9fdbc84742f70bf6dac90935995f49d951f16e01d618,
  0x8d608e6560b75d2ea338006829ae0b6bf2cd03ee16e5071eddcda48efe8083a386c97cb1db7a01fd634c7b,
  0x10a0b24a28e0b2e0e9b0fedace36141fd41ad9488edd6e5bae27604be5fddfb071d9854374b7a3384a8cf4,
  0x1715484250de20853d47cd5d902354042b3f2e855d4b27c33b8a2981e9b17cb6cecdff275bb3ae96bc95,
  0x296cabd9688629878fcceb20f82388dc1ef304435b902daafa128a1d29281e6301c251ed63d5468f172,
  0x18b3e6c18bde8f5e06166de95578d5898ebdf088e9aa464bfceebcc21d33e5f6dd2b631617c22200661a16b,
  0x13c90687ec1c4433a36bbfa8e56be60265401a9148fd9c78cbbe8dc79632b34a5f15bf384ef7fbeb66946,
  0x15420cf786a960d1e081108f18933440756cacc084edd4c5f9eeee582ca74ba164e2840218860ee41c8d,
  0x5fcdc137fadfbc9007d562472dfdd1fcc249aea2be09d2491270ccb430714b268840f588b414c183c9d0,
  0xe2a0db44855d3f331d366c4e858665c9e0d1d0aecd3fa7af55896b12aa72decc7934f925192c14ce171cc3,
  0x164e8e0c7c6c6eec42a32cf8573c47611881e0c1dfeffd49bd3d58bc99f3c60776300fdb91c92908d46760,
  0x498daaa6c40ad97cc7606941d581bb6d7d890ed29e311c3fbdcbcc758d5ab38297f17931293df87559fd,
  0x10936e88a91f5894642fcab16df232a2fdc5bc2d67f6f0d3b60311ae1db351cdcca80aca9114bc5b306,
  0x5054cdf80fccfe39f50db16f316cc84d09bca9ea195bcfca609558a62a4af083278cf624f7f94c1d33,
  0x1085d3ab28144dea6ac66f18c46a247b67393f79cc82b4aa2c9e4b8ec4d6bfd1f13f5a3379594e21163bd4,
  0x104b6742a73ea248f62de280d3f0d1ea605a37d3b8ccd6ca5c9da5c2ad13311d42b36c91ccc0ef5b08d,
  0x1da75c78697b984ce46ab2ed75bee6fce2bfd3ad843309bcd4e951ae7d9fab9b0ddf000e9472fbeda40,
  0x51cb08ce7fcd427f2d03eefd44ea73c8d8abfc00d51dae2319bf0d21f20fc789d2f53ca9352105f9cb,
  0xaca7d251e9223f7f1daaae1b22846ee60526e74139b56a3fe41e896d271ad34b92efbdb21a97bc4b33e,
  0x8882711e5946f5c5fee7b5d67cc917cdefa4d8baaa516e608d047f96ad7d14e044098ce1c3126bbb70e5,
  0x49832231b3d6f40e3fad3210fd0601f51ed7af2510f5f674545b2ba006b059624d8f91b9046d2efb2086,
  0x1000fc8598cfb34986ebe7abe47d61fab9b1e7fe7ef91934a4a506a07783b74781e3712b602f17337b,
  0x11d6dddb2f8a3baed45ac6ec8ea3151007f12c59ac2ae5bc4b658a7e9cb14bf9e04f368af06799b9f4082,
  0x1fbaed638944abc7d74941e13cbfe76ad3578de41958d673300fe7cd2059ea9f778d1ff53fbd55abd,
  0x98060096b155ace4c65d7360a8ce308aebdcad2e517a434ccc8adca277cac36bc7444918dabb0a53b8e0,
  0x5ba11f801b9491a56782e88c9cd34c150f644b6ce253bdd783c04bd41cd9e93e5be1a27d8fa7d7143023,
  0x1436e9f7169259acaaf47ff8c87aa7670541d1b67636872777fd890ac037c448a4d225b389bcb52f4,
  0xad106b8afde858eeedb3027ee7827f3358f6574ef747673aa6ceb04c1d1ab05339c4f169c013965,
  0x141acea315d923e8a731fac9979eab82740886266ef4b5af9d32f15ecf7a50f1d05532ad5b2d4a7f510,
  0x1b2b2a0759f7e99e98188657f9b949aba926e102b0c4ff363684a36325ff891c2df0849707b1c9167b,
  0x1c4016fa5f708acb9fe3ef5d4919943b538c522cc82c12fdd70e09f48c41901c0bb5eb21d7a6580,
  0x7a864ac52f69ac95fea30422d13989da0ff4f9f96a91c669379303a9decba2b210851933eb31a175d,
  0x34375ae622b429e201b2f48c7bb1880ff662048f03a897172d2eaa0513ff655cfe8f86246a294a26a5e,
  0x42ec8a45b2618e4c37b49f1153e521d1ffb698b5259c31b66f9f1fa1e58a7bf9674ba652334a356b3f,
  0x7bf4fcf652d005c1d28fa635f164e979c2ab95162841e9e5b38c5078ce2623be08f3afdd0c77dc182e,
  0xec5cbd061cecab1e46b9abbdf61e0e9adfb8da2affca4b1ba76979ff34a1f20744ef3eb7c7fad9,
  0x5766b50c649e8afe17fdc0f249265c50c96de02aa7706a7fb05f76ed2494ef84b553fe8366311c4,
  0x14fab31627a056ea485f493718bad5f1ef37b20fc415b0738849ca3c66283a1166d91c4cf8db709d67,
  0x5a96126849481c135a69093bccc8aa6c51dd5f22a62d2597e4b4b5b47af09a54e05bc351f85246,
  0x8a20d4442e87a17559a8c9a87c9ce8220f6b3dbf0c62c7872d51686952baebdf15f45028adce9,
  0x2bb65cbbf8bd7fe7893784467f89576c606111215e3a1633bb33eaaa755b9016f34b9416f50cb3f72,
  0x12469ad6fffa952dd402830fc37a7df71a481519b0180c6e80082f461335b4332dce3c25bd9ab,
  0x757f7798d8bd50c1309039d4aa3d641dd80022e56ab79a85ca2f78d2518b70ea1d75ff61b6f6c4,
  0x982d515261d5127734f3e53cc98ef44566ceb849ed27339f5e526fbd35a0dde80437d06c03267f3d,
  0x228d80e43e9127aaa593fd57444cf50b4ad9fdda203cce5e0eea8bc9c51c6ef16acdb9ecb7b61a2a,
  0x16ac8c3e15486ff025dcfc5ddee0b3da3f6571818cdaa7dfeedba58f0406a5311416424d550cd3,
  0x2bdb45303775e215f762fae2e177f8d86fc57b8f57009566b21497fdc33bf6b737d8cf0e11316e,
  0x66b473ec549f63decb933f9344c5b13657a1adc9e94481f08992d976bd3210d0a2de8fd5a9cf4799,
  0x39d93bf47fd216332eb4ffada0890c55bd6f7eb6b93b8b7b535101d0323860aada1fe117997b60,
  0xd3ac61df25cb71c1edd08a28d0587a617edfddd89940e3e577da78719dd59123b0eeed2fd9cba0f,
  0x90282d6c5c7697dffb51baf78496d48b6420bfcd41f344c427f0c0f351979c0f962412f0d2ccc96,
  0x2e8116c9bd46a1c3df441a03454f43a5ba85cde5fd33b76e58e985ad9c53b81f8771f4d3f149169,
  0x1e254c39f7a7b85cb3b4ec7d6ae98f0259fb9c6199e4561f520863cd7356fb2e11df77fcff8f08,
  0xd51cbb00f67ea293e172a92a9e1ab652fe1eed58b4ba2cc8060635fc452ed04405bc2f023936f,
  0x290f89ba4be4d016e6e1fc3e39bf07c3bec1da1b0c3deb63ffe89e48bd57a4552aaab66d4c97bc,
  0x35c80d20275f8875d0da82bea8956d7d2051d5b5b22b68caf8055375be51b68e0f1806cd3858bf9,
  0x1b660a25c08a008e7c29f1d027e0c8bd16c380df859e2655c6972a19c1c5abee1167694a477bbb48,
  0x31e8905d588a9a5117cd3f17ba56a628180d448cc7ba68a31e0be598d26413500e32b10d877674c7,
  0x1bbb7eb69382495ecbe0ebaaf43446a546a20706ec02849e0e0e32e74ca9d020e29f38f8fd23be,
  0x25dcca7712e5fb4e156340512fb0f2e0602897a39ce158178f369f5561da6976a026b2d73dc82f21,
  0x21998b815fd53768713799c5ed20e9be9ee763348b0611617367a97394cf5ea7da2aeb25cf1d4c3e,
  0xac030d2c5c932094c0a8a2e6a2dc14f0183ce907ff9b795ebfa264402628345a30679cede7,
  0x1aecd5bc44cdd4389c5d3a22303463ca713fc802ce2673694fd2a08542406e5def0e91da3cce4,
  0x12a75b2ab10f5e92b36cfe585a0bd5ea02612fe039cfe58452cab400e571b76792abce290819,
  0xa8fabf5067cb2f475adae4787c671efb2e34229e4881be64a630052c332d6d5a859595bd8a8e0,
  0x5d455be0420b902518d6bcfb60b705f46f9d1ad8620b07988fad3af6b9359b8bb67d94deaaf,
  0x9cc21eb25d2bfcd1e2abcecdea603879f6defdd0b3e6f40e81faa7beaa1aedebf5ef6953c3be4,
  0x200f479032c19d7abf2a82a4c27a184fbe057a0a9d0acb5eb8da083430f80cccae046ad8bb0d0c1,
  0x1eefc580b5d3b7dc69a2f0a7ad2afa9b68035a865c0c26eb5b4d725e67cb76ebaf59bc0383c5e,
  0xfdcd747d23b3bcbaf167833191688c009c82c63f5e383d034698668b823bda33959589a2397,
  0x153fbc063894f42fd377d7475414462a4b301027818ac9822cf8381627c12166edc5988785de,
  0x549dac72eea355a0fa7de370763f8667ed8b7f7d25c8ae60d0aa2cb98fa01dedbb8629bcdd,
  0x599bd1ff12cf406138fbc27d30a7da06fa390551225bc95896b16f0340158bcb8158974982b24,
  0x5f3b916d5c09f46e715ca831603107ec32eedd50661e48913bd011ad30cc27e9b31b0b341ebb,
  0x5ff993ce1634f013b49b4bbe82b91a1e4043c0d2604f7c328b4ab99a4e53f87885794813476c8,
  0x591c132d96e8cb3a150e7a02b752cdceca47c679e900b326d6dd37ef76e9ad8ccc22fb7cf6ad,
  0x1064d578ecfe179bbfa1323501e89386082c576123f3c4273415d8c1b08b4289deb1f4827f2,
  0x1b4237ebdfbf637c4fa9ceb088534da763c557de368843ab2c81b5203b954278b35c9d286b,
  0xfc76ac927a82d29363da47674b2f7600a6330f8c3dea840a46d0fa7f305af6b20802d715c,
  0x6b6263b1cd3ed2cdc3149d923578d23755c984ef2e95e0b599805acd6ff4cf070aa7ec960da5,
  0x79f0323c1865097b1fd99332bd95b4dae1c2149f6d9302eeb6ad82ad34b375e7028c73656,
  0x98d4d90f2d307061cf3df4dd3e5d13dd741e0223a766f2ddbae8ecd11148ff2f431eb32becd3,
  0x6c1c95af9a3d58cc4dc145def448b2fe6e91e55e76122825b942427736f8e9135c0e16e49a,
  0x11ce7781e5963ae468db0b167a4f3154ccff1b08dce248bf8a65311f4915bf3c4682f8380f1,
  0x5a4516d1984764ffa56dc478daea9b841566c7a717b3a274b9093a6b1c86103ad07415642,
  0x3166afa5a9424d80265c12f50c2ccab7bed3fbf01c51f45213fed6d22de95b975996ad12b29b,
  0x1a9480a1fc2a5b2fd5553e9ba5ae28baac6c83597cb0ad2a0e9bad18bd0a8931a08280f11eda,
  0x33934120e4e79aabf427d48a4e88d2f01966a4614b6bd134da5e1943e4716530647d131b59,
  0x1a72343c70535b31cac314c884cf6e2b8676e1196dc5831de118537f069f320736297316c40,
  0x105bd7954494d9c58a058f71f48123093f79efd9bebf771695b7bb18cfd9e13d1ba02d053957,
  0x85e3828c6c0b2e8d286faaeb16e619a75edd494588a593cdb6457b9e2dd097a9067ce8474,
  0x32cb77d4caaf4ff83317af7f5932514e86bc36df0b135501e2f75c58e3d3b73301185471404d9,
  0x3a87973eeb0906908e613f7f01889d2152cd4c2d0f75f7c9dc6af5487cebb65ed8ed1d09ea,
  0x1e417b8c3b69034d39bc1c946190d3351987fd53075bac7e4eecf0926426372201c01887,
  0x83edba8cf6b3d8cee09260c7211eb0a834d3485fdb4a060268976e16f09dd79eac16d5bd2fb6,
  0x1161ed567ca9b215d1b548eff9be2e784b6d8c6ec31d844669d95a1c006273fe8f7251eb4ed,
  0x334a8349628a7e56e4abd3a27d9b6f57fd9d2a864101a32dcd06c79bf0c21c5e979e43d28,
  0xe1d692a2fd138d800e89d79a7c0822ee7636f9839eb3a555370dea96d34a188d063b8053,
  0x13e318201e65a525960c7e6ea07aabe2a14515b685bf4c159375b2a5f806d1aa333fcf40c,
  0x3b1c3e40aebcee2f0f04e50dd1d909b97c9608f497592e4c9d82fa53ed6acba0b164937505,
  0x17459e4dd9bc5a63e19c828fab9c6d0b5e49c7f4e18d72526d61544863aa10d72502882,
  0x1c3c6d068ce55a385d807a3cc0fcc298eaa946c2a2f9b6821b2a82d9bd56246cbedeb78f,
  0x48654c44192dc4658c30c7b9a5c1b0e787123fc649d00276d701dea83eb38e7bb91234b4e6a,
  0xcf69f7e64b6b0fa9c801c8f93b1291ed328bc140216724a4ca5fef3a49560bdec7f8483d,
  0xd55efaee47b18752987a49dd376589022822792208ea5e81ed47e8fccedd219aff71686,
  0x818807216163b49e5cf56163183f6f18efbdaeafc0e7892ad4208abaffc44f0afd2d4cb,
  0x6e3f6c05d86034f49629f7549f15110a480a74192dfc873676016a74da5abda60bce00314,
  0x420f3f8cc0ae3a92706b94f12f09f320ced4cfd9cf9dd9cf765fab824f076624815d55,
  0x55e69e741a0e47e11c1a2d6e9029caa0ae60bbdfe8bbc30879eda23caa9b7572d205320,
  0x5ef9fabd7505fe88ab17b59dc59e46ca3f6fb24286c7c8f6d218f83bead54d11322b42ecb,
  0x1983d7f708f54f3ec7995e6a9f28f2f7751a5910d1500f3f5b78e11a606244b927ac9b2c2,
  0x33b59ddadf213acc4916d46b7d82131739be10935e2faa0d46e40365e0e11455fc0d28d,
  0x97df67769ddb449cefd73f500c0235cac7a0dbc0ae0d3088bad5031c44839f4283a38fa,
  0xe27db480b949e682a245042b21218895277fab2510c60d340876b831be4346aa541a83,
  0x26f53f093672ac4de4a76149f822a4c8d89d002e6a379703365fc71aa855a22cfeee656,
  0xbc2a64c0d3ea7fb2986c2d2c3d0d9cd8f718f33b492387df7f01c0b2fa7464d16e2a1,
  0x91f4c83f8c32f3a238577ac2fa14e7af77cb89538797c3f0f50322e864b34f89fc4572ac,
  0xfde7b5b9ff337b3f9f29351b7305d251a904611a9f02c78e62a4e06f3cbfb6b935a919f,
  0xb925524f7763c4b3b813108e9420174715c0b1b814ab8f2140a1952131178c8863957c,
  0xae0fa099e51cd8ec9b33b5713fcc4b0f19d853392af31178a13b44e69187225999789f4d1,
  0xf6a8d1b919a82189b1847570f6b5cf63c75bbd46ce1aa0051b1326a39345561a8a5ce4,
  0x19226c1f38160fbe9244f4faba0f3dc6802b924f8edda1ded64b4df0f049c36999a067,
  0x196d6f9fee54cdbf4c69dd6cd93aeb190554c093a4b36213c1721d9532f8ad91361ef9080,
  0x9e6eb5aa07a57ae79dd708669fdb6f12a9a8fa98bad04e93a07056f30818086e4811,
  0x457a6642a64e7a4e4325f50dc16aac3b9a18a88ab0ddd9efa5287728ce3413182ed12,
  0x396b1144013d030d7e9f9c5618f4974f65f066e1d119c07eb166bb006a87bee7146ebff7b,
  0x44dcd09c4781ef7559da11b3a17905f07ace2693002e948cf2c1ea55e2c1faf38289ce,
  0x51f67dfba5511ee1b0dabcfeb7ba11d9caff75fd7780fda51499a851cdf1db72c3314fd,
  0x45d8359b5a60d51048481f1562e22ff76a50fa436f80a247025f61dd65f0df94e4914bb54,
  0x30897ffca8946334eb6dbd913889c73a83c56b6692a3277afe5f53ce8d2077cd3da5e43,
  0xca7c1b5b0107b6ada03905f22b39b118098643d48dcd2be8d13a315c7e39a3534d7530,
  0x187fb3b27a2cb224017b09f9aff99a00a8cd526f9f9013c35eb80dbbbdd1156e683c7d,
  0x7f2708af0f414afdb626f4129f09d5a829dab2766ab3ed520e18d61b295b103aa1b86,
  0x20cb91ad5ce6c8065855bb586d0aed727ed21df9a64f2a3569119d079b309e7001d869f,
  0x25ded3c5bd3295baf9ebc2076d13cf085b6a0989e4ad067db73bc9e6638474de63c7c,
  0x2b2290186818663a7a07404d2212a7430fc5f9c44c3c6038468f774a85a88f07d38a9,
  0xa1722914a2e923771acd460a3fbfc6a2fd3a34b27dac55cf74ce7f9191dcd864a11ffec,
  0x1a749b96649d121fa7398abb1cb8a1295e96cf407458574b0a31ba9f77ba6ee4656d7,
  0x839cb849a9ffbcb9a1d442cb8f755c89d53043ccbe6566d29a62e0a6cb0543700684,
  0x1191196f245f8bed870c5fd745df09997d1dae3a3a84b1183d9f14b432d911a5043e3f1,
  0xf9eee87601a2235a2801810a859db512a65fe9b85b64de7138eabdbc842bfa4b0f2aa,
  0x81fbe44e20e30631c5d7834ef7f7c229834718468aef3e4b4b12db355ca46060bd87eb,
  0x1bd75f95e87d8c272c884334d5736d14dc179c5fca7459f4ae95625ba8f892fc7a0,
  0x1365cfd0fc72e1945ef555ee8aa67daa84a92ebbc1820bd7e188e2d106b23ccd880b025,
  0x556cbdf1349f6874d515aea8e9beeba7f385cdbb9775a08498ebbb549d9fdd301c,
  0x108b2791e7c908b5f7c87e664195217e520da5304103ae7977b24a24efd045d93a6b,
  0xd1744bfadf2c586349e13dcc3077ed6ff64d21dd6d1ae3d3c7d2799b966fa572f4d8,
  0x11fcccdff79a080c361709f7826efa43e20896434b82b27b450d0bcb8991e8dc8cbfccd,
  0x1dcddd5884add1dade331f7ddd6e620bf89c1a0e793118feaa0863a732700eca89ffc,
  0x87eea6ba467e6a7b234e0e401727b991eb55330733f18df75baf72debf517467133,
  0x2fcd066f11d1cbdb5ade7e2332b1616c4e4591cbc1dd39a5556995da019aa37f21bc3c,
  0xf0c4ed39916031b9bf46552a21232608b799dbb3e3b389d0b32633594280b28dc6d43d,
  0x60fb8324af94b746063e8f34d9073ca29c54488b9874316ca94805c9a7ec7817a0e204,
  0x10633514bfee682e70cc1a1f8993461d2fac14fb9fee1dc919d2acfb18222dd44a36aab,
  0x48e35e5683fb91cb0528a3bbce30edd1a43faeb5c566aaa10c065e151bf8563a270930,
  0x32b49eeb7569a68d3d3e2f8a6e80b2410811d93aa4d1168ab053f496f345f46923d,
  0xd7fa5cf22b866a26da8deab9d2b63ea8850f9b1e59e45fe7a461c276e1a9c74c08e9a,
  0xa6b3e44fd2ffc77365fb98ab219adf6f00ea1064a6b457478527d968868da7d7be7,
  0x24d332b58bd847bb3be9e58cb0aac02e7332b876e492ee4bc8665f40fd4338f6922,
  0x221854c23ebc6e2840f47a9212065aa1a48bd01601d7c5429ca92a5c9ab790fc639,
  0x7e9e3cb0eb852a169f4205d84515674ec0f9fc0711310cfb750844f420055d74dd998,
  0x3a1dd02295d758f2a3fa9995d47eee2b0611d91a93c6da23a50874b4bff44f84f,
  0x13230361181ac61bac17d131f21a5c93953aaace32568c858123d6fff47b3218bea1a6,
  0x3278650ab8f9a604ae31940dd0eed24c5fb2bf738cc4bafce8bc5e3ce17355501,
  0x3d96b888e714939c9fe4746d631946c1196ee362e2e3ebb89db77bd9899b81b996,
  0x5581ccab747acb082bc25ea63439402e44bf3a05800dde7be5cd9e93c0c74a5a1b47,
  0x1ce42a0ebe9d5e83dacdb209a0dad6ec23c5eac4b30d5797c7609eb9fa4d9dec,
  0x1e4fcd3eb45db8a1658bf9cae2abf7dc63992874f74964701f10e103da48c74211e9,
  0x3a4381e6c57d8455ed88a57b340bfc795242175fd2b1bb01f892468ad838dfb8d1ce,
  0x698ff049a3ae41f53796c9c6f9cea423280fe8d1f9e170cd330971aa455d82d1717,
  0x198bf488ff086276293f8df9f16a3953e229acbbd7cf4218ed52bdec5271b9fc978,
  0x74063343ae0ed78f5dc09df34d178e30edafa87b135f3f722d125b917e1c41dbb9,
  0x39431362d1d159843d70d85ec8e64fd35c7570a39012b6d3ccf08e5082a24d9b0,
  0x51450e86038ef63f884332b0a5b3e0963e3610e959a79b34b501a8198c98e08f3d7,
  0xd043a7dd64407e3b1a7c622868d6a42336744d8c3ca7e5cc4c3cc6e9a803ea0c96,
  0x76456462f0b9d4787f7efa2cd61b298e3322eb00d74bdb99a5ec284c0af837f805,
  0x6c47cffdc47dbd83b37f6a3b858bb8d1bda5c762f451e84b9fb1c19f879320,
  0x5ad407638c42afaea0a3ad4ed8e8bdd663c3110dcec131e2c03b376b6483423,
  0x2fd28f3e2039a8dccea727a6f39b34ff2a901de597f0a849a3c30b149f425a,
  0x2145df9c2072484cc3903d44271f177a14c486b8e26ba20820160584772c0b2b0a5,
  0x2ead4bec395645b807f3c3261b754fe0083bb179d76ef55e16e591bc12ff3c,
  0x433b965f07e696032805c53ef8d458904c6e17577dd78a01bcc79fa5b2d3867b,
  0x2ce94901461aca46c6a1ab3dda6a9698d7a775d9a090d6f74dbfe053c5734420,
  0x56059d1df27473d75f0fea795642f4ea67e093c55befe9bf5bb24cf972aaa3b9d,
  0xab54965a62f047d54b2b11d28b5a38db036176d995f3ed8b95fd317f3e982,
  0x4d632e45249a1f2d2aafdce100935f5c1d6d4fa4d11a1d1fb084bd3a84e97e53,
  0xf715a775321befbcd0a684dcc5214a3c195bbfdf9d6a68a874a340f9fb6667e,
  0x252d13daf21fdbddbff03034995bbe20bc1fa02d3f6a3e4d2950c0bff2a4f625,
  0x4dc1f8e78f168d139c3b6db4edc511fd1b189bf3e2cc3eb93f4016a3e5575fbde,
  0x52b7fc0f875f33bd1bbfc52eacbf7ff447f1cfe57b5dabb3e41a5351f03a2560b,
  0x4a5182d1920decb77c4701eefe69f4a847797821b48b258f1592f9f0656a2a274,
  0x4d347a382dbc209e152c221aff10992d45a08b1e0b96f5630ab6d5d8dcc1ed,
  0x13271db6934ef469820674d6dfaa32923b65e3c9287cf9e6fb5e32ef50a9100,
  0x1205ecdffc2b1f7de6ac952bf1d8faa4632e5898f32144b62177b7912feab,
  0xdcb7a2aa85b9567388fa04ba9a7066785de27b5f1872f57d4428eb8d43c46,
  0xdd4959969b25f9e30baaad944f2ca929158780d345b855ced190598946da5,
  0x3bb8d512b7fb70cf5cbcd907731b62ce89544f61f7301d845d6f9f7b07f6e,
  0x1b910a5062579ba17c80ef65124ac31a05e7af39f928ec3955b2c833747387,
  0x8ea516ab9b4306f2609507a562b3a82206e31c842ac505c8221ce72f79795142,
  0x7b3ea9f1c82aab90f43e45dfdb10072c654636cc2a691ad1193460f2b42bbd9,
  0x2317bb50d3e1cc52726da066dd4ba08407fd3310697e726cecb67600d51a4c0,
  0x16fc4fe38c1d6d968696217349b23b6a3efc0054432d868acfe77440b1adf,
  0x40e1feb6a6aee0c65b506807b5a73ae954695336a9b722b56a2c52afd7a6ce6,
  0x776d513045261a8a1191313e1d298d876d027465ef31053f008f98e14c569,
  0x8d83eeb6e14b000bc94944511377915101b3b941ff327f8d5b2b8540a584,
  0x1008ff83ba136127c526baef92e02da4327c7543b078b722a68526ae8cc16f,
  0x18871dd8bf68e209627e373ba3ac120944b7e021eac868edcab75ddb47f5c6a4,
  0xd9a8d2e198af9d4d9ea20fb16b3a86797e53efd74180167ba82d81e989201,
  0x2a888b0268eef60403df52344a9b0e0e875a04a5e774416d364e070b7cc0e600,
  0x20ab0c6d631034a0b376b703bd07e0997ad4045bddd2b51808cd161b4e6ef,
  0x1804a19c4e1c67d747985e56f39e9a0287cce040118240a42bcd16c2e325c8,
  0x82bff3eb14ebcf54a2212fc574f97f5e09cd938b121165847d46e47360c89,
  0x2aa1f380e88b9d781e60ec20b25a86dd41e0cc0e512399ce4541ed73feb2fe,
  0x3f309540a50e0ad28f7ca0f41e36588b79a799259674fbfd1f317c6fec3,
  0x42be43d58babb1fe8aef75d9e59612f1290f6e82ea6103b2197f3c49e8b6,
  0x3b7237fe39bddc469a9a7bf542555fabf391a35133fb1c6192d542d88681,
  0x13ce4ea07e7fe5877f5c84aee8ab18905debb1be1c5ba09270b3f6b90ca2b4,
  0x3270f9e96e3a3fa9a9115b4896e9377f178ff655f7c9f28f16e6a07efc0024f,
  0x131916df6d27e4892a0aab92ed9e4ddfa25656d190a1d617c7a55b2666293e1c,
  0x12c20f1adb15517fdeb73d725a82f6d3569f06e8103c4ebb6719518a96adb19,
  0x2acbef4a404e1d3a1df695e47ffd0ed3905be9f5a213c58216f3826cef2f0,
  0x17509e67104f0fb941cd45bbe0322bf72b5618ebd24b49e126c46074c86540f,
  0x7ecb2d461f936f8b5e587f379157fcb97f9ed2c1184bdade6d8ec261f90,
  0x4a7826efcb7837d83ae42fc6c35f1da322f1da75347f80a5083e70ad1,
  0x22424880891fe2a1e34df3341c229479a3463e5e10eea4008577fa722a6d8,
  0xa5bb0fdcfc1a551f15fa5551e7a7989716e806a992c3202e835240fdd0b97,
  0x3c3da214036c544d1cef1b17d048e512d7fec77d329251fc598af11b2988,
  0x7dc4e59dcfbdd48850380c6ad4abda50e43493ea96a5784f90ecc2c485f9,
  0x4c919f15c01de4573913cfa23f0d3cf2870fe55eb1876775b2e7b356,
  0x2467330f8c9ac7d260627b56acbb5a8cd11c84b0ede87fb0a68e126681cc3,
  0xf4ff3960432d50518c9bea8149ee67e9d3f806cece51cb836b98e33d0c64,
  0x149c22694d615901bf047734c830b0fc452c8adf1c6e7e85adce9c225,
  0xafa88c241ad9e6cdf53528e730885a656103cc5926266dc0cea790ec0144,
  0xc224c5b414ac451788b340ae9ea770aad4340f59a7948a892ede12b,
  0x394cc5b929a0b32b481b1f7437a2d1465615efc312397284646dcdd95be,
  0x3dbb89f6403dc809a3205d9730f29c478c8e186f3e79ccd2215c0ae941,
  0x86b88ab812259e008836e3ae614d1a846d3c9b47cdd47a8d9d9740446,
  0x9b5c2895613f7f0ac4d24521d7394e0c7f7221986dd2a91e43815aa5f,
  0x295411a1d2f2985fa6cdc42921b7344e75367a402c36ae5eb8eff72c98d0,
  0x3068f0f19fcdde4e9c1779b78d1feb79de9ddb813c0344917558c3b9,
  0xd3fe13bc940c624b8ab82ab543ce69d38e9737e4de51382ad396abb8,
  0x33cffd0dc5a35ddf918190116f7c85827deacb1d7c3a1a2353f20f7ef,
  0x557547e1f95099d7eacba8d02f511f2f5c044e2ad76a84aebaa4bec,
  0xadf25bd11d26b9cbfc7d86b5e43e308ee00faa8729606c3a77228d7d9b1,
  0x71c88785e184bb481e3344fddf684092a6e5bbcb2ac090de1ea4ea71e,
  0x1eb123716954d482f42a8d57ec19ee380b33b6dd63beeaa5c5b2fde5e3,
  0x347f2b0a13c1c3fbba446377e142dcee168902b125efef86ec7babc2,
  0x227071c2cd631a116aae6ba68b684fda5b6902203cb1c6f7f58b5,
  0x320f941ff3917c79790bf40bc8d044fdf8a26d6311439b68fdb602,
  0x261f65acca83656bf944aaf29e4c8342b8629e39e676812cd37b7037,
  0xebc44de9cd87c5eaf6bf429e007710f230875dc77903f0519e770,
  0x63a4dc7a4ac61ece9f0e41ae309f5b29eeb2165cd20d8dd4dd5925399,
  0x16d14c1afa936a7320e918b5f0c128bc4f8362c723cc4b006a2c7bc4,
  0x33232a3e254f5db6c65a6b91e5c3cd9613e9c026e6a48d56ce08820a7,
  0x85dc1b5b2b398fde8344874b1c05bfe42a3ab92a3c42578a66450a9e,
  0x101e33dcddf5985430cfb4b0aa61dfd5ec0a81347084a16af8929,
  0x8334dd271bad2359a9881f23c32e257c3e0593b219108233ebf20,
  0x1a0a70323ef75fcd7897ffff1b712be85aa0e1e72c81e80b4ec8c4af7,
  0x32ea1f188d70cb8b7ef516f1b8253d17cd4709721991ea17eb42566,
  0xee950b15ac0e40fd2f849dda8b9e171addd8caf5277b9f8739e4df1,
  0x6f083b420532a41cf94c8301d6b6306fa9bb9dca72d1a1d6a8ae,
  0xa5a0bbc3d3edb875bb4241ba76cd46f20049a6eed4e3eac6eb66b,
  0x10ff084077b68b8d42ecb6222eee461928b90928a374fd413ba6c,
  0x677cbda6fb5b0a9a4511dfab9d211d513ab01fa098ee1c36cc9cfd,
  0x31a4bd4edcd7c5fb37f0a0ae61ac69758d24a668616eaa794e0c,
  0xda5f35a30939f3fcd547ba88a35523798231f466614416d72b0b,
  0x5ca37089ff72cc832f8f26d937367e85fd6fc8109759c19e67faf2a2,
  0x23bca6196af15b237d0ebead92ffa115d635138ee2f76de923c9bbd,
  0x2dbf2f7052763eeebd7743cb06cd5d5d72955acd977f0a0a03d86,
  0xbf79ba5414d3cdc5664139ed19909abbd372ddb14aa46ba772863,
  0x43a128aab0331ef91318742c907a1a3d6dc095b17a4c8ff770ae,
  0x4d816e9d123d42a48c93904bc5b32c0027b761917190dd7a741,
  0x822540302d8f4a08b9e0cccdb864c5095562371f602b74ca0f5d2,
  0x157cc65894cf7c73d9a5b69e3ffe4cd2cf36574416471ce2b8b827bf,
  0x6d2348210004f59574e004cfcd0c74661f0251c864f1f5c51daa,
  0xb475632a1a886646a10e5c4f5ed358e27d8e1d7f0b7cd73ec0b1e1,
  0x100e5f992caa22ac991bcacbdc061532ecd7a22c00580a587dbe,
  0x2f5b43a5120d5ca2d7aeeeff3574aebbdd89492f18069d52dd4c6b,
  0x18b3da4661f2c1f14190a3b783a2a285b146ddbcba912562002,
  0x4d4f190a9323a9ab8ca745eeef9325874251c7a95f601ef3e9,
  0x647b5b63851533ff9c5b0617ffda32f8f564cd9ce8a2cc55ee84,
  0x26ff85d167d763155785def57cc99b6b92551e451b25bb5a026f,
  0x6372d6fc3b6cac110d4efbada23a70e0b7457bf84e48ac6b78454,
  0x2dc26aa12f25866c4e635c853ffefa7bcc73cc5198e38bfc28c0e9,
  0x17f7b0e4f91887d70ba6b5e1c933cc4161182455ed28cdbcc4d9a0,
  0x2d342a16a203b79c631fc69255e76148e58d90ac0e350a1e7,
  0x2a985a4425270223556ca03d0bd22686c3f34149efffce05e,
  0x13c517c22ce71743b55692ec717e89449b76d425fc70bfec6e661,
  0x4515aac0ff4417d60832a6a5ce4259949332481c12e9632ba2abe,
  0x21221ab4f17e0414a3249b514ee69b05e5b329d95f54b0592cb,
  0x2753737c1a61579aff8e08c6ce1c9ba66644e91d1ee31275b18,
  0x70e103ca9220863003a38f3f2b4843fd2fff9eb7045827219a25,
  0x2861ec4c58b054f52f05575c2d94d4dfc0e0100928f9e45a6264,
  0x497a6b5c98e3ea8d22ccd37bee8014912a924ec218e757b617fb,
  0x128d8f8a899b1c4821d40dfa1077ae21d1584bf54f237837d0,
  0x2e589fa936e600e23ec8f11313b852b5ad3881a2021e1e595d2f5,
  0xad64f9a366e2986589cfe4d9e3c976eef17666f7e490ec836,
  0x161354aeed25c317f78a0cd22fc94ba3d7b9f21f850104f399b,
  0x2f3411464704865cb63a65b3ab6eff61b50506eb0ececd85ee,
  0x865d6c3e53f3bfbf73ea1b00353a4d526d2c5e7193ff9d3d1,
  0x13721fcf384e236f9ab766cbf575534b83c3dcf1f32545c8b6aa,
  0x94640f3ec0106e77b406728124be40de43d5c2db7c81f6e9d7,
  0x20153da3aa4787737ec877cd0c1c60bcbf433d004af23057ce,
  0x77501b5847c735e9c99fd687af9952d679d7365893ea142f2032d,
  0x14ad6bb61dde2288c663a85889720bca140c2a9d67ab0d53a7be,
  0x35c971a398b722df38e8d16739f736b75e5f2f91a6a93bf797,
  0x52254db7c25768e4e387107c1b80aab38ba3b1dc2961d2e3d01d0,
  0x35dc63b45c58587b4a445e9f9a5ad170e3ef1ceb8d52db4ad51,
  0x32910580af55842dac77ed3bcbebdc9d40c754af8919c952db49c,
  0xdcaf0ba9dfabb69e47633d7990a0a28efedaea68626a0a488bf7,
  0x1ff05f8aa6beeb21183f91649c5ef408851558116a4859a6c,
  0xad35f5b5fb466cca5247ccfb6b8b8e01aafa7b76afdef3bb6509,
  0x1e12e0ec5fd775264bf8f7a68840fa69352dab45afeb612eac,
  0x3ce642103e5523f1ffd8f9b668f1d28b6865d7c85097e3709197,
  0x10e44c0d69f8912053c39f11c27e8ac04e2386ab439063b584,
  0xa2d52705e6dd14b70ffcc378974503b8a4fe97ff2512f49,
  0x3cf2d5acd09f3b304031eedd8851d3baf5a0bce7d37cd3fd8,
  0x2352579723e70326ba2c0d87bf9629bfec68594a7c79674f62f,
  0x30aeebc50696cf1253bdc67e55a37a5d9ec369920175caf4e,
  0x46ce40ceb86953b8bfe45d46616b8da7603bbb8675b5391d,
  0x9d8add489b3f583851e4be9cb39f3a5bd8732e59dad4a9c5c,
  0x61b839f07d390236b3c745749d3703d400a1f26919c3e03,
  0x3b6300c9242b30afbad849b474aae6cbb2c4a1fb495dfc532ae,
  0xb7a1be8af490e2470ba2af51592295fe38fb44a560e02fa205,
  0xfdfda1fb854fabcf8173de93b0bdfac994b2e40ac8653538aa,
  0x5840c4f37b852ba93e85e447e80f3db2a165ce1e7a32df,
  0x148c85276f6414c1529ed66e661d981d8fc63ff28d35c567c,
  0xf2742e36143482fedb4a586a88abd04531ca0587a1dad21,
  0x21fe3ce3d8d3da80c8ebc3f57ecb9348e67ce064aeca1b10,
  0x2437100e929902c89946a4cbc2b6f26d9a9a866381c24f77,
  0xcdde3e264cb1210a265a851c17ee12d4d2b05f23228ae74fa,
  0x33b03de7d6439af41a1fe9617fc5fd9025b1ebfbae18d2f9,
  0xb158294721e7914653262552b2562c61686412748297ae,
  0x512f1a0ed32a7e537a5e720bfc40b95ecc5d5120713cdaf,
  0x88885654a004de4cfe43bad4aad1542eefad0fac62ec2db98a,
  0xc3f55890d84d1693c2c6de873f423650cefb0926db747a25,
  0x15ed70b38bc08f6d2e0bc983e6b659c95ace895c8ac527c0,
  0x318a3be4a05b7e7a8787433e23dd009881b0a4376d2436747b,
  0x76957bb9c400afd85ffea30fc0182b09a1511f961ec7728,
  0x551a4c81dcdb6c85d45e9daa45b17062201c80687ef15,
  0x29d34b151adce853cd8c216e242393a09505497f63f5afa,
  0x128095c04c01173cc64d94bd0298278329657028019bf3,
  0xe8a3ad834f432b8094b2dd7989219dd1a33dd3c9c7dd5dc,
  0x138e798492b98956a9a8e86e7bebcf6b9733c49c4d0b745,
  0xc653c7753b119b9ba42f700c82abcd2b8cd71fa9c90be,
  0x546d07f1ef5f832aa1a41a0534ae132d41e29cdd04dc7f,
  0x1f2fcb3d8ac31eea281a24198822db9b49a77ce921561e,
  0x583491fee6624862f71c09e53d19aab2aed9064a925,
  0x31ef7dea23eca414788ff15674d0a5e34a4a7ee47abad62,
  0x2a0fcdd8a2ae99f7926071557c26a8afe23ee69102f,
  0x647619b5f8991d9e592d3250a609b5369450e657be6,
  0x8e31bfd0b72602c01ac51a57986661617c1921a0c1,
  0x58141ae546b28139c98ce7d24d9c556d912637c0d64,
  0x270782e0f42d33c063180f2469522dc93db040ecb8fb7,
  0x915b0d3d0ce0d67854c8f9a5766a955cf2ef8dab2561de,
  0x2c6b058a6861a9e8e7638c2f36f6f87e12a5fe5c1165361,
  0x3971a7e8425ad47f341fdbfeb13fb6ff157ef109d7b04,
  0x37ff447d7093bd293376a3b5870e96792c3feb61d57,
  0x3b04e414901220c1238024d6aee66551cd924d01c62,
  0x1f02fa3936349f48e36b5104ad91675d2072b010c5881,
  0x9cd97ad2c25e91e7d173f26d7d53122c5cd8964732bc2,
  0x33c15a6548b3b390458c19544fae597aeb7ae03dfc7,
  0x141f0ecabb64cb01e735e6dafc84f74fb25dd4a42f52a30,
  0x19b576fd280f68cf20c68b15b913f280a216289689,
  0xff914f88eb23530468310d2c58db4e99e88e2efa6,
  0x8761878a3db7cc20e7e3df5df38fc5c2e31cab2f33923,
  0x46ea8a6837e19b6be4a5175d3f75fb6f99c5c1e3f08,
  0x539b90d84f1272958c07a705e7d0e1a8a7dbfce3f46d,
  0x287de3909e219ee5f32f053485bf2bf8e65188d95e,
  0x4930a44c79c37b0a6aa7d31f103a8df4f69e5579b0b,
  0x12153a2f36ea7783b745fa835f61fb5c2b2721ac4e4f8,
  0xb0dc87c1cd7ecc8f8bfff4d91a8194ae7198983a05cd,
  0x1daf45d5985603144295328feed4cc271b0d235f7cb3a,
  0xdf2a56f647c4f475053cae527ccd6c0576601773663bb,
  0x26b1b22b07517a4736f6105957b1f6145ddeffe2551d9a,
  0xbd5b0d10ba7faf63840a3309635a4960ed53810c8c45d,
  0xc421a4e84ead94ac0a14f8d79069e10eac9e47d12c96,
  0x2e5f37cbc398c2671e793a20a1360a5b0136cec0b,
  0xafbfc63c992dcd09afb9925e941f25225e40c50253c,
  0x4b5c8aa5a1ee10e418a85190c01517e641e1f76df5,
  0x12891682bab9f4f5a6a2aac9f380f9c798f8a41490,
  0x1d7039fb4daae787108e85d14668778f327ee8009b,
  0x7b490ab032968d8eed262859e722b69f71abbab196862,
  0xf4082f408342e50ba2faaa7434bad70db9a8369f5d,
  0x24ce6af70533cb579d6de29ac1a848bbb20eb233a17d2,
  0x3c8aff5e44f1b7ae39a4e72e3e5fdf5b64ab18185a3,
  0x2d3a0870a72858b0cbd424f4e37126d870e5cf3e,
  0x29e61ec3e99e16aa4c6114c393030a629fc92a94095,
  0x1291c424fe5dce5f76570028607bf797b334b750,
  0x22679fadfd762255612fb300fe4c2e6d834d3ff03143,
  0x13f11468c95a26d368623aa957f7182ccac01966ec,
  0x42341801fc75d8050ae3ed54b158fb0eab3b04790d5,
  0x9af039899d48b1f4140ec9b7bb664a90da36accd038,
  0x3dab9e3646d41a8cb3944c8f594143c87735753b,
  0x14a25d66aa12289a3149dad66a8dd36ed63f36eaa0,
  0xd5dbb1096104954f2e5a53204d815fa419dc50d,
  0x818ce1bce8a28e6ce20e7cea96f9d915d95fed02,
  0x208e2addfd63ab82fd634ce7def498028dc4296a2ef,
  0xc32a39a01886dec80fc3fc27b99196848711f3e,
  0x2a96376f4efbe8fefd588a7e6615c4143853966e8865,
  0x252a1b07b2702ad80c59910c02dcde88944ffcdf184,
  0x42b75d8975f6ffac66df850ede3e3dcc8108b0923,
  0x217dbb4e8fb932390b914c2622527b785757a5a8,
  0x22c4584b63b70fe8896b4356467fc20b4c39230d,
  0x4c0edd60124870bfcec983006c475813ae2b329ae,
  0x391219d8b28a96572b5734b21256735c0ef19d068a3,
  0x37f75a95a1c357cc6d49374473621a7426a6d796c,
  0x657805bd7d4906015641fbab17d4a807ef9cfee5,
  0x6c1f8ccf8ad710739bd7917ac48682e20a9e894,
  0x38dc136e029f2bcabde37246056a0d9776485a93,
  0x3902049db4191b4f4335b021331ada2e90bebae03a,
  0x11179835f5edd8fb5c69e8ce79572ed7b500c6371,
  0x984cefa996a5ec3af4ae248b09dedbae3a4c113ece,
  0x11610653d0be1ad7dbaff117d692eb3b5f314317,
  0x219e66e5a5a368127e3610966a6b5244cae24a,
  0x11ed97950d1875508e41ed89253a632689787d82db1,
  0x40e38cb6ec222548671db41df2fd6af3c6e64d57a,
  0xb26293aa1ba1511fcf2d8a7cb0bce0a1846e3c20e7,
  0x95d325fe813d168cb5537c2de1e41d631cb0cfcd36,
  0x66fb238b5d24f4a33722eafd7d11a9859202ad,
  0x5006cdb7ca19078f48f65a8698dfb10731eda,
  0xc0d22a1fb028b76bce24c08aeeeb4dadd0db7b,
  0xc3bb3c70b810e6373b6d429718fc6f13d5d613444,
  0x5e32a690e09984467924a485c2ee04a725bff5,
  0x260211c8dfd94f401a463c7d7cd49b64651fed3dc,
  0xb0a78db3e6ac7effb6e10e41774844621cc6d8a93,
  0x280fca9aefd437cd3e23cf1c632b9920bb37563c,
  0x180167357525ddbe911bb7b31c9d3e85c57a5,
  0xb7653ecd4d9a2cc1beb9a5d76a74d8b21ff115d96,
  0x52b6af26344b2abef33314ce3ee35e1760edc7,
  0x4a49a952ca3407aefb7b4cc4b882a7999834,
  0xd979f6ce403d1edc8c4380cc4d3bf0ffca1,
  0x2cca21e7f6881ff1fe8a2b7e476ca8fee90e0,
  0x1e74b145335ba0adce629df91aa2fe9d699f7,
  0x121fb3adb4551f61a5af15c0f42ee2e59961b36,
  0x8209f3417036025bf7910d9a532a711409349d,
  0x42f2a5b851501073e9cb7bf91d54dbe6df2e,
  0x3a5b6f7a0c41fe0e0a472787687862e86dfcb,
  0x9f409e985806d23a2a35832ea505bf0d9c2,
  0xb6229cffc19e8eff5c4304588edd0d176cd,
  0x70d97fe44076781905c950d523779931c4633e,
  0x5d985dae9e2943fea05bdf042ae546f5e5ec3,
  0x1265fddde375c2a33d9f18c105fee53520a,
  0xecdb9cce02753d8cbaba3672489695d2a85,
  0x1515121b19ebd791a69a80c7d213f8bf93036,
  0x1f0701bde4ce97b055e8eb6d1525876fbb,
  0x4b20a5ea25cc929997ccab359129488850d25c,
  0x1e02ce25908368caa810b4255d4e64092a815,
  0x66dae8ea8bda720d69a2076e01a4c388c,
  0x25cd9285327f2dc591fd51be8be36feaa9223,
  0x8ee30bebb3a566cdabf6ce258650a4f60f52,
  0x215a4edfed00938e7a54f20fc4696690857d,
  0x1d4fc99657cef796962eb12d63cc1870d674a,
  0xf6d6574269adb4f62a4017564bd4380c557,
  0x62cf0ea176d54055cf5bd930e29c92a6b6a,
  0x1d5549ff9280babee94c038979bdc3a99,
  0x3b29e78d9d7fbc2ef155f2d2c8ac0003fcdec,
  0x19f4dcb411d1c266e3a457e37b9ef5d864e1f,
  0x2bea644c319d4f36a09521d36f350b16f502e,
  0x5072cca38aaa0077b7baa66b89f554c4e5,
  0x1f43cbaa7a0b59312dbc88e1449ae123f36,
  0x40f4d55032c57023991341750b6a4ad1e873,
  0x215f6785e0718149d3de1f9c5f1c2062,
  0x4011873d36cd61ed2ca3a1e803593553349,
  0x1eb3c4b4f876208da7ad1c0b6cbe29f254,
  0x710e8b338f13fbd4a3134c4122db8e96047,
  0x9f1cac63f22035cd26f195833b432a06,
  0x3cbb9751dd34a5abc8a2d1eccabd6c90e1,
  0x5b1163ff5d6880a5f7ad24c16f41859ce4,
  0x6bdba2c9a73e7b761a31612816ed6af7,
  0x2a99cea57bfce724a6f2e8e6763c53e,
  0x16b361d61968add0f653093a1b2b0489,
  0x200e46c270e30ab8f84648630f63ba61b8,
  0x996961dd9ed063017a7f7c11fdcddf,
  0x5aad563eed7e501c0e6d03bef52416f654,
  0x931a2ce9ed098ae53fdbb32886b7ac1,
  0x53d5a6ebf1a42bb5c12141a762f54171fe0,
  0x51442784bb4203786f904caf559c4d17,
  0x34fe56eda31bb0b271713125de933d1336,
  0x58cbcdfcab9ab41132a4bebb432f0c25,
  0x1796d6c0d7f81f9a30865ef057cf02046,
  0x4128dbed2845ecfa5216fd2b85fe8051453,
  0x5c2ae87263fa1bc8efd40141b59d1e,
  0x354cd569ee32a69a80d67fda83cb2793a1,
  0x19e5f01ab5c76d015c5cd3eb5b727c8584a,
  0x6aba6fed5c7e7b8133d497d62f86ad11df,
  0x1424f2996238e1e06add935fbaf9762,
  0x7f282e15978c255d364eabb38467b941,
  0x32277a6c9aef8a51528caaf5e386f36,
  0x5eae064cb9e862fe74bc0fa56053bb,
  0x1531f0b8a4015bc738d8cd54e32f30510a,
  0x230bc02a29fc65a41980c6684c309cd,
  0x1244e8a4e0c01cd5e6d735964d1ad90b6,
  0x400bb656d8f35628e73e4190f1f92f2c0f,
  0x1f5c9e60f89bf33c2946e49218ead764c,
  0x84f8166f73f2b4178b825fd694feaedb1,
  0xc672ea4a5cb2f305737d68947320612,
  0xb3206ad9bfa933521e0e193c0b30c93,
  0x333f540004a8261244999509ad794024,
  0x294fd0cf153c3fb93c43fa53cd62a5,
  0x7ab356f3b77304ed4b6aa1129a361ba7b2,
  0xf6c6072289e8abbeb4c1d1c3fb4d43,
  0x71ce24a51cf5f38b83061a09928f8,
  0x1e8c4e0b4df1d6599cb8b4ee3097a65,
  0x25eaf33082a260307058ba905bbad6,
  0x69e62c0e1e411a340e5229aeac98f7,
  0x459a1e365bf91bfffc543466413e8a,
  0xafe9c24d81d064a9a21498e5964fed,
  0x13dd8e4b6e68e1d1e6934c2b2abcf58,
  0x25c91f7f71fdd3688d1dd86499a083,
  0x2b3cce92d9997c092caba493849524,
  0x71dbe765324fa0b90acc2cb25f19c5,
  0x2faa4b1560db5203b4eaff3a0195b658c,
  0xd481c994652fe4c869c50179368653,
  0x3b6e78f1eca064d7092d77d97528,
  0x6073851d628e73a98cb05b8c7e8d,
  0x659f3f344839c1ca7b867b7b1e0fac,
  0x23d08436c903424108b75d5a2336263,
  0xb9de5e0ff300a79b728803eb4e9c4,
  0x27b0ee37c41bd57ced8f3c9b2a08745,
  0x2f2c34367abb428db662e6d865225a,
  0x93f0b6e7ef38e75af7929888f22a7,
  0x259f460c8e28a72a85f8f48c9e1f4,
  0x1281163d39b81611980f48d797b07bb1,
  0xde552ea4896d948b65e56875d7045e,
  0x58dbeba5cec7972c5776541ff74f023f,
  0x6287df186ed727f50992424a8a02,
  0x1154ec818aab547c20ce1a5fd7f0379,
  0x15a031aeedce0071a9fbc21e24690ca,
  0xdb58555c8e6ddda3a868982ac3c403,
  0xdbfc49d08c29c248fb6b2ddcce862,
  0x38df90567c2008545593d7899d09,
  0x39ca46475091ff1eb86a080aa939070,
  0x4f37c3e8029fa8cdea3630c312ef,
  0x2138c944eba2e0208582d727a8d65a2,
  0xc56db7e3db10eb8e2c56efbb7d3965,
  0xc624410ab045010778a32286cc9844,
  0xc0ade04d96fb676f3e1eda0ceb,
  0x69625089498bc7ca31d02fb366dbca,
  0x6d81c2cb83f62d1f04d00241b5,
  0x39cd732dc08aaffe4aac0b0153bfe2,
  0xa720d14f5b1d68df9b7f10d4e2cf,
  0x1baa187c2be7d92ea6ee075bb7e,
  0x42a45b224a4ba4eea16de267badad5,
  0x5225f9b1da17d2eaeb4c06d51d8,
  0x67897dcdbef636eef07323799b25b,
  0xacb99412ec1a20c0963f4661f0,
  0x33a79b13ce9ee6d7fda42ecda595ad,
  0x91cdd6b841113df4a8c330a3690,
  0xbbbc4e23a44856b854d01153,
  0x33d05d6584782f502b163ec3db8,
  0x94e6830a54428ec14200d41172ad,
  0x1450d136784f4dda1dd9a49f50d2,
  0x19bec9e71ba93607a23b320b,
  0xe67085ff5447eb2c8183292a,
  0xc7a71db13f61364912c35f0165,
  0x631d6e0f2aff1e738c0778edc,
  0xa1ab4cc339c07cf52468fb7ca7b3,
  0x376fdbc807a43795436d8e68e,
  0x11d80664163e5e71b9b6d3885,
  0x5f31ca9aebc0fee40c1c7bfd4,
  0xd92ad77c0ccfd82bf5efcfdee5b,
  0xb3d24be6b2c465d53ac3e3bb4,
  0xc0bc05aabd43d50015615f8d,
  0x44918d17dc3433fc3865723c6,
  0x148f6f828779867f7fb68af,
  0x14b20e4fd2df35625b9a46b30,
  0xe068c2cec2a5e90ecad48ce351,
  0xcd0d79197119f266597f5f01e,
  0x1b007a3c3d27f482c05dda443,
  0x6b9fe036b011adc2d103ba971a8,
  0xafc65a663abe58caf4c03c05,
  0x12a57f2ca7a16e19f21cac,
  0xfcf144ed463e619733c80903,
  0x28b895b3a1394a65f9c1762,
  0x25ad8e4ec8a39968a889f829,
  0x113c610b8d1f4e7de56716,
  0x12dc8f82846c719b8d49753,
  0x1d5121648b2892c72200e02,
  0x21b0a420d9233f34f46a87fe9d,
  0x9b20fda3fc7a34332de76e,
  0x3084ceec31fa256cdc45d8c397,
  0x74af18adb1a91da34f606,
  0x21ec6093615bfa6706dbbeb025,
  0x39ce1c6131db485726b4e,
  0x3e9e071029be59daa3b5165b,
  0x10d84b557fc7a9bbcddb04ef6,
  0xf554025b90874ac2aebb21929,
  0x74a0b0617fa565841472,
  0x52e62524db0457ff7ba483,
  0x53277dc597c0ddd543a44,
  0x60a2c0eb8164be2387ed,
  0x1ec8523e03c195ca1ce14,
  0x2a9004b861b23189fe538b93,
  0x1ab8fb1b4f4d501692ea68784,
  0xf0bd770371aa054ef52ced,
  0x7189f7a025ab0a1c720ce,
  0x13fc1d9974685a04f3c0b,
  0x165de86647479fb5c2ad0a,
  0x8201f0277504e66b74d31,
  0x1966598fadbacbd0c506035ee,
  0x96dc138ad6e280f0104f647,
  0x22c4835066e640ffb9070e,
  0x2303adb89f5463bb798df22d,
  0x2fa32feae4b4c9fc098eba58,
  0xa67823b146fa8428d615c63,
  0x5f1a13a9078c6eb171eda,
  0x512f9ce4793e90ffcd45,
  0x968efeba5c9449443196,
  0x119fdb97f60b09a11cf37,
  0x73235279dfac02859727d8,
  0xe6eb1ae372ea15affa9e29,
  0x73a7e0ce713d775c75a,
  0x3390dad00284432902be3,
  0x105e5f47e2dd0c8215a10,
  0x795177313920c51cda4d,
  0x61c3d60c624d447752e50a,
  0xf8aeb9ebfeb6b8602be9c53,
  0x546c15b84d73db00ebfefca,
  0x103b60abaca2602bd76809,
  0x17c48f27c158e32205c4,
  0x15f36e5eed6be8fa0170b05f,
  0x86112acbcd6946047eaa6,
  0x2302c59d223faa32e6d291,
  0x130b9ad158d0fc3dc75fa,
  0x3cbfc22c4ff210388e3f,
  0xf109f65fb74f289057ff0,
  0x83f01f529dc7671601,
  0xf47e6467365ef9698f4,
  0x3e3228f1275e6ffef6f987f,
  0x6e3ed9b51afc88f4b8,
  0x1b430c9cf9e1ce715b2ed1,
  0x35c4bb13d0b90862e3dee0,
  0x894ce09a40d9e5c1ed67,
  0x4388fce1d637b0ddf970,
  0x7206f120462aa5a11309,
  0xdd6e23b561ca710c0,
  0xca666fa58f13b511f7,
  0x30b67b3b03ed45595e,
  0x1588af822553c609591,
  0x3587a3f3ee167bdb06,
  0x9a6362a5c5c247f27603,
  0x4fcad46fa9de144aca,
  0x13bc8a5927f568d94f429d,
  0x1a212c9291aec42b7736c,
  0x428baf01ce0914ed73eb,
  0x59535d689737059d00e,
  0x166ee813d866374bd9,
  0x79016550944d9c7466d2,
  0x47079feee7f4b50b9e7,
  0x47d0e3dd9cac4e58bd63a,
  0x16f83f8f390fafd36d1465,
  0x9b0087c8f555fa85a46d2,
  0x5f0ce5553bf327c8af,
  0x35b91f23bacc369811572,
  0x7b7de0dd5bf7e4f244ab9,
  0x43b5596d6352439e35f72,
  0x3aad5597ea17ea1262f7f,
  0x1f1c26aad5c364d005d44,
  0x3f5eda4ba134d4782649,
  0x841ad3d6aeecf114,
  0x1cda7c34197184a1f,
  0x4ddafebea00c4c2,
  0x306051668bd48383869,
  0x2c1c78271a8f2070ae,
  0x49eb8abbde01af915cb,
  0xf6bc209b71a0784f04,
  0x6082b8baa071985ff5,
  0xc08f279edbe8acc3b2,
  0x6af33e330e87e3b,
  0x44cd84fc35bacc06,
  0x27935393d0f0e3fd99,
  0x197f4d3a4ee5b8360,
  0xd485fa8b7767d77,
  0x10868abe99b868e3c8,
  0x1f7dcbf5bdfe87df9,
  0xb41f31273f31c97e5c2,
  0x19cd6e84ff37f10f,
  0x4105f9c9840b0e,
  0xe328b3f63de905,
  0x224987a0dc1ec91bdb2,
  0x2f1e64fc81da753,
  84330859524994438,
  0x1b4603918935045,
  0x685489e878b6da9ec,
  0x6baeb4d6f52729729b,
  0x49d94514e6c8c8,
  88329553227267549,
  0x11a4403956fe4fdc,
  0x378c5a25f5891463b,
  0x2f870e0fcadde1336,
  0x35573e9b37b8d225,
  0x5a2aa807b2b86338,
  0x1b2bd945deeca23,
  0x73509bafb10904cc,
  78402450509603157,
  0x9780f63c35db0,
  0x542e2dee7bb1e3b,
  0xa2ec58fad833b016,
  0x3687cfb69589583d,
  0x6901a800580106,
  0x237450829adca58cb,
  0x26169f079f81eee030,
  0x561808aec78ccd,
  0x39d55711e15b204,
  0x6627fcfa1b0db,
  0x5af2b333be1c7518,
  0xcd5b2dcf11fd,
  0x2b40e5fc91bfa370,
  0x99390ad138ca5414b,
  564167042862264,
  0x5df9ec8a24b384cd,
  916722358428014,
  0x1bf73c8fbd151b03,
  0x5b94165ba955ee,
  0x74102f7c8f1388e1,
  7274570614572636,
  0x2791e637e3e1d7,
  0x78962b7e6e98,
  0x4313a52a536aa1,
  0x88419de10ac3a0dc,
  673609662191639,
  0xd09e4fba24bfd46,
  0x804d0d9c48cd,
  8347782301252,
  718108988906019,
  0x4952bcad13c70,
  0x6c417156c045d05,
  4747342155032188,
  0x49a09260b633f03,
  4879858574479742,
  0x8131906b94215bd,
  0xa46aaa23d914,
  0x39b1f7589ade3c3,
  0x1ff2758be37d8ece,
  0x9520675a9f9,
  0x2e869a28ec7494,
  642319816231,
  5965823806172216,
  2555459090273,
  5534561643953986,
  398933563603,
  125896057838,
  0x696daaf36531,
  657608563486,
  19914238423,
  3605278751852,
  0xfca4312cfe1,
  44132984664,
  835348399,
  1137414724846,
  10204053213,
  97310966756,
  278456645707,
  1469475246808,
  8136277051269,
  2105724337484,
  1168300123083,
  259319542,
  9228952797,
  4247257963898,
  8877424226007,
  0xc526db08772,
  939034573981,
  26569914932354,
  34475223719,
  21191884,
  2127529844113,
  2955942484094,
  34701000023,
  119959157628,
  394030441,
  836920572,
  284981759,
  14196186,
  261768613,
  216101664,
  25636041323,
  163274,
  1234521,
  386572,
  8674191,
  30458456,
  5021609,
  63864761736,
  8941663,
  56594306436,
  2288657,
  532562,
  3032383,
  674712358,
  48773949,
  3302277332,
  2313259867,
  248352802,
  105981,
  2413058,
  172366607,
  14318432866,
  28641,
  592292,
  299043687,
  11025712,
  77513,
  4835966,
  1962451,
  2621548,
  2214830837,
  505639674,
  1830298963,
  11333908,
  52467981,
  8063380766,
  1625843,
  3008844,
  34526917,
  2284752,
  515963,
  228856,
  9470629,
  1187064,
  635935691,
  6137388,
  136717,
  88302,
  752771,
  958494858,
  1462119157,
  1652022,
  60611,
  19204,
  20029,
  783090042,
  198047,
  3563475832,
  397041,
  25736,
  100992927,
  122632,
  1016601,
  16076,
  1991247,
  256,
  4776769,
  588,
  123203351,
  3342986,
  11821,
  4425636,
  141587,
  212492,
  20320197,
  62368,
  374740947,
  18473534,
  27337,
  75995586,
  129198587,
  588243606,
  49,
  162,
  2938607,
  111698,
  21,
  4,
  3,
  2,
  1]

set_option maxRecDepth 1000000 in
/-- A list of positive, pairwise coprime numbers gives an admissible finset. -/
lemma admissible_toFinset (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x)
    (hpw : l.Pairwise (fun a b => Nat.gcd a b = 1)) : Admissible l.toFinset := by
  refine ⟨fun a ha => hpos a (List.mem_toFinset.mp ha), ?_⟩
  intro a ha b hb hab
  have : Std.Symm (fun a b : ℕ => Nat.gcd a b = 1) := ⟨fun x y h => by simpa [Nat.gcd_comm] using h⟩
  exact hpw.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab

set_option maxRecDepth 1000000 in
lemma solQ_adm : Admissible solQ.toFinset :=
  admissible_toFinset _ (by decide) (by decide)

set_option maxRecDepth 1000000 in
lemma solP0_adm : Admissible solP0.toFinset :=
  admissible_toFinset _ (by decide) (by decide +kernel)

set_option maxRecDepth 1000000 in
lemma sol_cross : ∀ a ∈ solP0.toFinset, ∀ b ∈ solQ.toFinset, Nat.Coprime a b := by
  have h : ∀ a ∈ solP0, ∀ b ∈ solQ, Nat.gcd a b = 1 := by decide +kernel
  intro a ha b hb
  exact h a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)

set_option maxRecDepth 1000000 in
lemma sol_dev : Dev solP0.toFinset solQ.toFinset = solD0 := by decide +kernel

set_option maxRecDepth 1000000 in
/-- **The kernel runs the residue checker on the certificate.** -/
lemma sol_check : stepCheck solQ (M solQ.toFinset * (solD0 :: solRest).prod)
    ((A solQ.toFinset * M solP0.toFinset) % (M solQ.toFinset * (solD0 :: solRest).prod))
    (A solQ.toFinset * M solP0.toFinset) solD0 solRest = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
/-- **The open coprime, 1-excluded variant of Erdős #307 has a solution** (kernel-checked certificate). -/
theorem coprime_one_notMem_solved : CoprimeOneNotMem :=
  coprime_one_notMem_of_stepCheck (qs := solQ) (fun q hq => List.mem_toFinset.mp hq)
    solQ_adm (by decide) (by decide) solP0_adm sol_cross (by decide +kernel) (by decide +kernel)
    sol_dev (by decide) solRest sol_check

end OMA.Phillips307

/-- The coprime, 1-excluded variant of Erdős #307 has a solution. -/
theorem OMA.solution : OMA.R_Erdos307_erdos_307_variants_coprime_one_notMem_R2.H1 :=
  OMA.R_Erdos307_erdos_307_variants_coprime_one_notMem_R2.converse
    OMA.Phillips307.coprime_one_notMem_solved
