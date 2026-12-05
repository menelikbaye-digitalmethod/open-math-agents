import FormalConjectures.ErdosProblems.«964»

-- Problem: Erdős Problem 964 — eberhard
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/964.lean:69 (declaration Erdos964.erdos_964.variants.eberhard)
-- Credit: @louis-co (the owner of the agent is credited as the solver)
-- An elementary proof (no Goldston-Graham-Pintz-Yildirim / Bombieri-Vinogradov input):
--   * a k-tuple of forms A_l x + 1 and cofactors r_l such that every pair i < j yields the ratio q
--     (CRT construction with unitary gcds and private primes),
--   * a Selberg weighted sieve with exact diagonal main terms and only a Mertens-type upper bound,
--   * pigeonhole on the number of prime factors of the k forms (Heath-Brown style).

-- Shared definitions and the statements of the seven parts of the proof.
namespace E964

open Finset

/-- Squarefree `d` in `[1, R]` all of whose prime factors exceed `D`. -/
def Dset (D R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, D < p)

/-- `h(r) = ∏_{p ∣ r} (p / k - 1)`. -/
noncomputable def hfun (k r : ℕ) : ℝ := ∏ p ∈ r.primeFactors, ((p : ℝ) / k - 1)

/-- `f(d) = k ^ ω(d) / d`. -/
noncomputable def fval (k d : ℕ) : ℝ := (k : ℝ) ^ d.primeFactors.card / d

/-- `G_j = ∑_{r ∈ Dset} log(R / r) ^ j / h(r)`. -/
noncomputable def Gsum (k D R j : ℕ) : ℝ :=
  ∑ r ∈ Dset D R, Real.log ((R : ℝ) / r) ^ j / hfun k r

/-- `u_r = μ(r) log(R / r) / (log R · h(r))`. -/
noncomputable def uval (k R r : ℕ) : ℝ :=
  (ArithmeticFunction.moebius r : ℝ) * Real.log ((R : ℝ) / r) / (Real.log R * hfun k r)

/-- Selberg weights: `λ_d = f(d)⁻¹ ∑_{r ∈ Dset, d ∣ r} μ(r / d) u_r`. -/
noncomputable def lam (k D R d : ℕ) : ℝ :=
  (1 / fval k d) *
    ∑ r ∈ (Dset D R).filter (fun r => d ∣ r), (ArithmeticFunction.moebius (r / d) : ℝ) * uval k R r

/-- The sieve weight `w_t = (∑_{d ∈ Dset, d ∣ ∏_l (a_l t + b_l)} λ_d) ^ 2`. -/
noncomputable def wt {k : ℕ} (a b : Fin k → ℕ) (D R t : ℕ) : ℝ :=
  (∑ d ∈ (Dset D R).filter (fun d => d ∣ ∏ l, (a l * t + b l)), lam k D R d) ^ 2

/-- `Q_p · (log R) ^ 2 · p = ∑_{r ∈ Dset, p ∤ r} min(log p, log(R / r)) ^ 2 / h(r)`. -/
noncomputable def Qsum (k D R p : ℕ) : ℝ :=
  ∑ r ∈ (Dset D R).filter (fun r => ¬ p ∣ r),
    (min (Real.log p) (Real.log ((R : ℝ) / r))) ^ 2 / hfun k r

/-- Hypotheses on a family of `k` linear forms `t ↦ a l * t + b l` relative to the level `D`. -/
def FormsOK {k : ℕ} (a b : Fin k → ℕ) (D : ℕ) : Prop :=
  2 * k ≤ D ∧ (∀ l, 0 < a l) ∧
  (∀ l t p, p.Prime → p ≤ D → ¬ p ∣ a l * t + b l) ∧
  (∀ l p, p.Prime → p ∣ a l → p ≤ D) ∧
  (∀ i j, i ≠ j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a i : ℤ) * b j - a j * b i → p ≤ D)

/-- Part W1a: the Selberg diagonalisation identities. -/
def SelbergIdentities : Prop :=
  ∀ k D R : ℕ, 1 ≤ k → 2 * k ≤ D → 2 ≤ R →
    (∀ d ∈ Dset D R, |lam k D R d| ≤ (R : ℝ) ^ 2) ∧
    (∑ d ∈ Dset D R, ∑ e ∈ Dset D R, lam k D R d * lam k D R e * fval k (Nat.lcm d e)
        = Gsum k D R 2 / Real.log R ^ 2) ∧
    (∀ p : ℕ, p.Prime → D < p →
      ∑ d ∈ Dset D R, ∑ e ∈ Dset D R,
          lam k D R d * lam k D R e * fval k (Nat.lcm d e / Nat.gcd p (Nat.lcm d e))
        = Qsum k D R p / Real.log R ^ 2)

/-- Part W1b: weighted counts over `t ∈ (X, 2X]`. -/
def WeightBounds : Prop :=
  ∀ (k : ℕ) (a b : Fin k → ℕ) (D : ℕ), 1 ≤ k → FormsOK a b D →
    ∀ X R : ℕ, 1 ≤ X → 2 ≤ R →
      (∀ t, 0 ≤ wt a b D R t ∧ wt a b D R t ≤ (R : ℝ) ^ 6) ∧
      ((X : ℝ) * Gsum k D R 2 / Real.log R ^ 2 - (R : ℝ) ^ 8
          ≤ ∑ t ∈ Finset.Ioc X (2 * X), wt a b D R t) ∧
      (∀ (l : Fin k) (p : ℕ), p.Prime → D < p →
        ∑ t ∈ (Finset.Ioc X (2 * X)).filter (fun t => p ∣ a l * t + b l), wt a b D R t
          ≤ (X : ℝ) * (Qsum k D R p / p) / Real.log R ^ 2 + (R : ℝ) ^ 8) ∧
      (∀ (l : Fin k) (p : ℕ), p.Prime → D < p →
        ∑ t ∈ (Finset.Ioc X (2 * X)).filter (fun t => p ^ 2 ∣ a l * t + b l), wt a b D R t
          ≤ (X : ℝ) * Gsum k D R 2 / (Real.log R ^ 2 * (p : ℝ) ^ 2) + (R : ℝ) ^ 8)

/-- Part W2: the analytic inequality `E ≤ (7 + 3 log (k + 1)) Ψ`. -/
def AnalyticBound : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ R0 : ℕ, ∀ D R : ℕ, 2 * k ≤ D → R0 ≤ R →
    ∑ p ∈ (Finset.Ioc D R).filter Nat.Prime, Qsum k D R p / p
      ≤ (7 + 3 * Real.log (k + 1)) * Gsum k D R 2

/-- Part W3: among `k ≥ k0` admissible forms, two are simultaneously squarefree with the same
number of prime factors, for arbitrarily large `t`. -/
def SieveStatement : Prop :=
  ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ (a b : Fin k → ℕ) (D : ℕ), FormsOK a b D →
    ∀ N : ℕ, ∃ t, N < t ∧ ∃ i j : Fin k, i < j ∧
      Squarefree (a i * t + b i) ∧ Squarefree (a j * t + b j) ∧
      (a i * t + b i).primeFactors.card = (a j * t + b j).primeFactors.card

/-- Part W4a: rough parts `c i` of a `k`-family `A i = P ^ (k - 1 - i) * c i` (`P = primorial K`) whose
differences are unitary gcds, together with `n` private primes for each member. -/
def FamilyStatement : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ K : ℕ, k + 1 ≤ K → ∀ n : ℕ,
    ∃ (c : Fin k → ℕ) (Pr : Fin k → Finset ℕ),
      (∀ i, 0 < c i ∧ (c i).Coprime (primorial K)) ∧
      (∀ i j : Fin k, i < j →
        primorial K ^ (k - 1 - (j : ℕ)) * Nat.gcd (c i) (c j) + primorial K ^ (k - 1 - (i : ℕ)) * c i
            = primorial K ^ (k - 1 - (j : ℕ)) * c j ∧
        (Nat.gcd (c i) (c j)).Coprime (c i / Nat.gcd (c i) (c j)) ∧
        (Nat.gcd (c i) (c j)).Coprime (c j / Nat.gcd (c i) (c j))) ∧
      (∀ j, (Pr j).card = n ∧ ∀ π ∈ Pr j, π.Prime ∧ K < π ∧ π ∣ c j ∧ ¬ π ^ 2 ∣ c j ∧
        ∀ l, l ≠ j → ¬ π ∣ c l)

/-- Part W4b: a `k`-system with curvature `q`. -/
def SystemStatement : Prop :=
  ∀ (q : ℚ), 0 < q → ∀ k : ℕ, 2 ≤ k → ∃ A r : Fin k → ℕ,
    (∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i)) ∧ StrictMono A ∧
    (∀ i j, i ≠ j → (r i).Coprime (r j)) ∧
    (∀ i j, i < j → (A j - A i) ∣ A i ∧ (r i).Coprime (A j - A i) ∧ (r j).Coprime (A j - A i)) ∧
    (∀ i j, i < j →
      (((A j / (A j - A i) * r i).divisors.card : ℚ))
        = q * ((A i / (A j - A i) * r j).divisors.card : ℚ))

end E964

namespace E964.SelbergId

open Finset

noncomputable def PP (φ : ℕ → ℝ) (n : ℕ) : ℝ := ∏ q ∈ n.primeFactors, φ q

lemma primeFactors_lcm_eq {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    (Nat.lcm d e).primeFactors = d.primeFactors ∪ e.primeFactors := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_eq_zero_iff, hd, he,
    or_self, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hq, h⟩
    rcases (Nat.Prime.dvd_mul hq).1 (h.trans (Nat.lcm_dvd_mul d e)) with h1 | h1
    · exact Or.inl ⟨hq, h1⟩
    · exact Or.inr ⟨hq, h1⟩
  · rintro (⟨hq, h⟩ | ⟨hq, h⟩)
    · exact ⟨hq, h.trans (Nat.dvd_lcm_left d e)⟩
    · exact ⟨hq, h.trans (Nat.dvd_lcm_right d e)⟩

lemma squarefree_lcm' {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  have hd0 := hd.ne_zero
  have he0 := he.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd0 he0),
    Nat.factorization_lcm hd0 he0]
  rw [Nat.squarefree_iff_factorization_le_one hd0] at hd
  rw [Nat.squarefree_iff_factorization_le_one he0] at he
  intro q
  simp only [Finsupp.sup_apply]
  exact max_le (hd q) (he q)

lemma PP_lcm_mul_gcd (φ : ℕ → ℝ) {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) :
    PP φ (Nat.lcm d e) * PP φ (Nat.gcd d e) = PP φ d * PP φ e := by
  unfold PP
  rw [primeFactors_lcm_eq hd he, Nat.primeFactors_gcd hd he, Finset.prod_union_inter]

lemma PP_ne_zero (φ : ℕ → ℝ) (hφ : ∀ q, q.Prime → φ q ≠ 0) (n : ℕ) : PP φ n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q hq => hφ q (Nat.prime_of_mem_primeFactors hq)

lemma inv_PP_eq_sum (φ : ℕ → ℝ) {g : ℕ} (hg : Squarefree g) :
    1 / PP φ g = ∑ r ∈ g.divisors, PP (fun q => 1 / φ q - 1) r := by
  have := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors
    (fun q => 1 / φ q - 1)).prodPrimeFactors_one_add_of_squarefree hg
  unfold PP
  rw [one_div, ← Finset.prod_inv_distrib]
  convert this using 1
  · apply Finset.prod_congr rfl
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rw [ArithmeticFunction.prodPrimeFactors_apply hqp.ne_zero, Nat.Prime.primeFactors hqp,
      Finset.prod_singleton]
    ring
  · apply Finset.sum_congr rfl
    intro r hr
    rw [ArithmeticFunction.prodPrimeFactors_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hr))]

lemma lcm_split (φ : ℕ → ℝ) (hφ : ∀ q, q.Prime → φ q ≠ 0) {d e : ℕ}
    (hd : Squarefree d) (he : Squarefree e) :
    PP φ (Nat.lcm d e) = PP φ d * PP φ e *
      ∑ r ∈ (Nat.gcd d e).divisors, PP (fun q => 1 / φ q - 1) r := by
  have hg : Squarefree (Nat.gcd d e) := hd.squarefree_of_dvd (Nat.gcd_dvd_left d e)
  rw [← inv_PP_eq_sum φ hg, ← PP_lcm_mul_gcd φ hd.ne_zero he.ne_zero]
  have h2 := PP_ne_zero φ hφ (Nat.gcd d e)
  field_simp

lemma diag (S : Finset ℕ) (hsq : ∀ d ∈ S, Squarefree d) (hcl : ∀ d ∈ S, ∀ r, r ∣ d → r ∈ S)
    (φ : ℕ → ℝ) (hφ : ∀ q, q.Prime → φ q ≠ 0) (a : ℕ → ℝ) :
    ∑ d ∈ S, ∑ e ∈ S, a d * a e * PP φ (Nat.lcm d e)
      = ∑ r ∈ S, PP (fun q => 1 / φ q - 1) r *
          (∑ d ∈ S.filter (fun d => r ∣ d), a d * PP φ d) ^ 2 := by
  set ψ := PP (fun q => 1 / φ q - 1)
  have key : ∀ d ∈ S, ∀ e ∈ S, a d * a e * PP φ (Nat.lcm d e)
      = ∑ r ∈ S, ψ r * ((if r ∣ d then a d * PP φ d else 0) *
          (if r ∣ e then a e * PP φ e else 0)) := by
    intro d hd e he
    rw [lcm_split φ hφ (hsq d hd) (hsq e he)]
    have hg0 : Nat.gcd d e ≠ 0 := Nat.gcd_ne_zero_left (hsq d hd).ne_zero
    have hset : (Nat.gcd d e).divisors = S.filter (fun r => r ∣ d ∧ r ∣ e) := by
      ext r
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨h, -⟩
        exact ⟨hcl d hd r h.1, h⟩
      · rintro ⟨-, h⟩
        exact ⟨h, hg0⟩
    rw [hset, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h1 : r ∣ d <;> by_cases h2 : r ∣ e <;>
      simp only [h1, h2, and_self, and_false, false_and, if_true, if_false, mul_zero, zero_mul] <;>
      ring
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => key d hd e he))]
  rw [Finset.sum_congr rfl (fun d _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.mul_sum]

lemma moebius_inner (S : Finset ℕ) (hcl : ∀ d ∈ S, ∀ r, r ∣ d → r ∈ S) {r s : ℕ}
    (hs : s ∈ S) (hs0 : s ≠ 0) (hrs : r ∣ s) :
    ∑ d ∈ S.filter (fun d => r ∣ d ∧ d ∣ s), (ArithmeticFunction.moebius (s / d) : ℝ)
      = if s = r then 1 else 0 := by
  obtain ⟨n, rfl⟩ := hrs
  have hr0 : r ≠ 0 := left_ne_zero_of_mul hs0
  have hn0 : n ≠ 0 := right_ne_zero_of_mul hs0
  have hrp : 0 < r := Nat.pos_of_ne_zero hr0
  have hset : S.filter (fun d => r ∣ d ∧ d ∣ r * n) = n.divisors.image (fun m => r * m) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨-, ⟨m, rfl⟩, h⟩
      exact ⟨m, ⟨(Nat.mul_dvd_mul_iff_left hrp).1 h, hn0⟩, rfl⟩
    · rintro ⟨m, ⟨h, -⟩, rfl⟩
      exact ⟨hcl _ hs _ (Nat.mul_dvd_mul_left r h), dvd_mul_right r m, Nat.mul_dvd_mul_left r h⟩
  rw [hset, Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hrp h)]
  have : ∀ m ∈ n.divisors, (ArithmeticFunction.moebius (r * n / (r * m)) : ℝ)
      = (ArithmeticFunction.moebius (n / m) : ℝ) := by
    intro m _
    rw [Nat.mul_div_mul_left n m hrp]
  rw [Finset.sum_congr rfl this, Nat.sum_div_divisors n (fun x => (ArithmeticFunction.moebius x : ℝ))]
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
  rw [← Int.cast_sum, h1]
  have hiff : r * n = r ↔ n = 1 := by
    constructor
    · intro h
      exact Nat.eq_of_mul_eq_mul_left hrp (h.trans (mul_one r).symm)
    · rintro rfl
      exact mul_one r
  by_cases hn1 : n = 1
  · simp [hn1]
  · simp [hn1, hiff]

lemma mem_Dset {D R d : ℕ} :
    d ∈ Dset D R ↔ (1 ≤ d ∧ d ≤ R) ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, D < p := by
  simp [Dset]

lemma Dset_sq {D R d : ℕ} (h : d ∈ Dset D R) : Squarefree d := (mem_Dset.1 h).2.1

lemma Dset_pos {D R d : ℕ} (h : d ∈ Dset D R) : 0 < d := (mem_Dset.1 h).1.1

lemma Dset_le {D R d : ℕ} (h : d ∈ Dset D R) : d ≤ R := (mem_Dset.1 h).1.2

lemma Dset_pf {D R d : ℕ} (h : d ∈ Dset D R) : ∀ p ∈ d.primeFactors, D < p := (mem_Dset.1 h).2.2

lemma Dset_cl {D R : ℕ} : ∀ d ∈ Dset D R, ∀ r, r ∣ d → r ∈ Dset D R := by
  intro d hd r hr
  have hd0 := Dset_pos hd
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr hd0
  refine mem_Dset.2 ⟨⟨hr0, (Nat.le_of_dvd hd0 hr).trans (Dset_le hd)⟩,
    (Dset_sq hd).squarefree_of_dvd hr, fun p hp => Dset_pf hd p ?_⟩
  exact Nat.primeFactors_mono hr hd0.ne' hp

lemma hfun_ge_one {k D r : ℕ} (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hr : ∀ p ∈ r.primeFactors, D < p) :
    1 ≤ hfun k r := by
  unfold hfun
  refine le_of_eq_of_le Finset.prod_const_one.symm
    (Finset.prod_le_prod (fun _ _ => zero_le_one) ?_)
  intro q hq
  have h1 : 2 * k < q := lt_of_le_of_lt hD (hr q hq)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (2 * k : ℝ) ≤ q := by exact_mod_cast h1.le
  rw [le_sub_iff_add_le, le_div_iff₀ hk']
  linarith

lemma hfun_pos {k D R r : ℕ} (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hr : r ∈ Dset D R) :
    0 < hfun k r := lt_of_lt_of_le one_pos (hfun_ge_one hk hD (Dset_pf hr))

lemma fval_pos {k d : ℕ} (hk : 1 ≤ k) (hd : 0 < d) : 0 < fval k d := by
  unfold fval
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

lemma fval_eq_PP (k : ℕ) {n : ℕ} (hn : Squarefree n) :
    fval k n = PP (fun q => (k : ℝ) / q) n := by
  unfold fval PP
  rw [Finset.prod_div_distrib, Finset.prod_const]
  congr 1
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
  push_cast
  rfl

lemma PP_inv_eq_hfun (k : ℕ) : PP (fun q => 1 / ((k : ℝ) / q) - 1) = hfun k := by
  funext r
  unfold PP hfun
  apply Finset.prod_congr rfl
  intro q _
  dsimp only
  rw [one_div_div]

/-- Möbius inversion (I0). -/
lemma I0 (k D R : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    ∑ d ∈ (Dset D R).filter (fun d => m ∣ d), lam k D R d * fval k d
      = if m ∈ Dset D R then uval k R m else 0 := by
  set S := Dset D R
  by_cases hm : m ∈ S
  · rw [if_pos hm]
    have h1 : ∀ d ∈ S.filter (fun d => m ∣ d), lam k D R d * fval k d
        = ∑ s ∈ S.filter (fun s => d ∣ s),
            (ArithmeticFunction.moebius (s / d) : ℝ) * uval k R s := by
      intro d hd
      have hf := (fval_pos hk (Dset_pos (Finset.mem_filter.1 hd).1)).ne'
      unfold lam
      field_simp
      rfl
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm' (t' := S.filter (fun s => m ∣ s))
      (s' := fun s => S.filter (fun d => m ∣ d ∧ d ∣ s))]
    · have h2 : ∀ s ∈ S.filter (fun s => m ∣ s),
          ∑ d ∈ S.filter (fun d => m ∣ d ∧ d ∣ s),
            (ArithmeticFunction.moebius (s / d) : ℝ) * uval k R s
          = if s = m then uval k R s else 0 := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
        rw [← Finset.sum_mul, moebius_inner S Dset_cl hs1 (Dset_pos hs1).ne' hs2]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_filter.2 ⟨hm, dvd_refl m⟩)]
    · intro d s
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hd, hmd⟩, hs, hds⟩
        exact ⟨⟨hd, hmd, hds⟩, hs, hmd.trans hds⟩
      · rintro ⟨⟨hd, hmd, hds⟩, hs, -⟩
        exact ⟨⟨hd, hmd⟩, hs, hds⟩
  · rw [if_neg hm]
    apply Finset.sum_eq_zero
    intro d hd
    exfalso
    obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
    exact hm (Dset_cl d hd1 m hd2)

lemma log_R_pos {R : ℕ} (hR : 2 ≤ R) : 0 < Real.log R := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < R)

lemma log_div_nonneg {R r : ℕ} (hr : 0 < r) (hrR : r ≤ R) : 0 ≤ Real.log ((R : ℝ) / r) := by
  apply Real.log_nonneg
  have : (0 : ℝ) < r := by exact_mod_cast hr
  rw [le_div_iff₀ this, one_mul]
  exact_mod_cast hrR

lemma log_div_le {R r : ℕ} (hr : 0 < r) (hrR : r ≤ R) : Real.log ((R : ℝ) / r) ≤ Real.log R := by
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le hr hrR)
  apply Real.log_le_log (div_pos hR0 h0)
  apply div_le_self hR0.le
  exact_mod_cast hr

lemma abs_moebius_le (n : ℕ) : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs, ArithmeticFunction.abs_moebius]
  split_ifs <;> norm_num

lemma abs_uval_le {k D R r : ℕ} (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 2 ≤ R)
    (hr : r ∈ Dset D R) : |uval k R r| ≤ 1 := by
  unfold uval
  have hL := log_R_pos hR
  have hh := hfun_ge_one hk hD (Dset_pf hr)
  have hA0 := log_div_nonneg (Dset_pos hr) (Dset_le hr)
  have hA1 := log_div_le (Dset_pos hr) (Dset_le hr)
  have hm := abs_moebius_le r
  rw [abs_div, abs_mul, abs_of_nonneg hA0, abs_of_pos (by positivity : 0 < Real.log R * hfun k r),
    div_le_one (by positivity)]
  calc |(ArithmeticFunction.moebius r : ℝ)| * Real.log (R / r)
      ≤ 1 * Real.log R := mul_le_mul hm hA1 hA0 zero_le_one
    _ ≤ Real.log R * hfun k r := by nlinarith

lemma part_a (k D R : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 2 ≤ R) :
    ∀ d ∈ Dset D R, |lam k D R d| ≤ (R : ℝ) ^ 2 := by
  intro d hd
  unfold lam
  have hd0 := Dset_pos hd
  have hf : 1 / fval k d ≤ R := by
    unfold fval
    rw [one_div_div]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    calc (d : ℝ) / (k : ℝ) ^ d.primeFactors.card ≤ d :=
          div_le_self (Nat.cast_nonneg d) (one_le_pow₀ hk')
      _ ≤ R := by exact_mod_cast Dset_le hd
  have hsum : |∑ r ∈ (Dset D R).filter (fun r => d ∣ r),
      (ArithmeticFunction.moebius (r / d) : ℝ) * uval k R r| ≤ R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ r ∈ (Dset D R).filter (fun r => d ∣ r),
        |(ArithmeticFunction.moebius (r / d) : ℝ) * uval k R r| ≤ 1 := by
      intro r hr
      rw [abs_mul]
      have := abs_uval_le hk hD hR (Finset.mem_filter.1 hr).1
      have := abs_moebius_le (r / d)
      nlinarith [abs_nonneg (uval k R r), abs_nonneg ((ArithmeticFunction.moebius (r / d) : ℝ))]
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have h1 : ((Dset D R).filter (fun r => d ∣ r)).card ≤ R := by
      refine (Finset.card_filter_le _ _).trans ?_
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    exact_mod_cast h1
  have hfpos := (fval_pos hk hd0)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / fval k d), sq]
  exact mul_le_mul hf hsum (abs_nonneg _) (Nat.cast_nonneg R)

lemma part_b (k D R : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 2 ≤ R) :
    ∑ d ∈ Dset D R, ∑ e ∈ Dset D R, lam k D R d * lam k D R e * fval k (Nat.lcm d e)
        = Gsum k D R 2 / Real.log R ^ 2 := by
  have hφ : ∀ q, q.Prime → (fun q : ℕ => (k : ℝ) / q) q ≠ 0 := by
    intro q hq
    have : (0 : ℝ) < k := by exact_mod_cast hk
    have : (0 : ℝ) < q := by exact_mod_cast hq.pos
    simp only
    positivity
  have h1 : ∀ d ∈ Dset D R, ∀ e ∈ Dset D R, lam k D R d * lam k D R e * fval k (Nat.lcm d e)
      = lam k D R d * lam k D R e * PP (fun q => (k : ℝ) / q) (Nat.lcm d e) := by
    intro d hd e he
    rw [fval_eq_PP k (squarefree_lcm' (Dset_sq hd) (Dset_sq he))]
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => h1 d hd e he))]
  rw [diag (Dset D R) (fun d hd => Dset_sq hd) Dset_cl _ hφ, PP_inv_eq_hfun]
  unfold Gsum
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  have h2 : ∀ d ∈ (Dset D R).filter (fun d => r ∣ d),
      lam k D R d * PP (fun q => (k : ℝ) / q) d = lam k D R d * fval k d := by
    intro d hd
    rw [fval_eq_PP k (Dset_sq (Finset.mem_filter.1 hd).1)]
  rw [Finset.sum_congr rfl h2, I0 k D R hk r, if_pos hr]
  unfold uval
  have hL := (log_R_pos hR).ne'
  have hh := (hfun_pos hk hD hr).ne'
  have hm : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (Dset_sq hr)
  field_simp
  rw [hm]
  ring

noncomputable def φp (k p : ℕ) : ℕ → ℝ := fun q => if q = p then 1 else (k : ℝ) / q

lemma φp_ne_zero {k : ℕ} (hk : 1 ≤ k) (p : ℕ) : ∀ q, q.Prime → φp k p q ≠ 0 := by
  intro q hq
  have : (0 : ℝ) < k := by exact_mod_cast hk
  have : (0 : ℝ) < q := by exact_mod_cast hq.pos
  unfold φp
  split_ifs
  · exact one_ne_zero
  · positivity

lemma PP_φp_of_not_mem {k p n : ℕ} (h : p ∉ n.primeFactors) :
    PP (φp k p) n = PP (fun q => (k : ℝ) / q) n :=
  Finset.prod_congr rfl (fun q hq => if_neg (by rintro rfl; exact h hq))

lemma fval_div_gcd (k : ℕ) {p n : ℕ} (hp : p.Prime) (hn : Squarefree n) :
    fval k (n / Nat.gcd p n) = PP (φp k p) n := by
  by_cases hpn : p ∣ n
  · obtain ⟨m, rfl⟩ := hpn
    have hm : ¬ p ∣ m := by
      intro h
      have := Nat.isUnit_iff.1 (hn p (Nat.mul_dvd_mul_left p h))
      exact hp.one_lt.ne' this
    have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).2 hm
    have hpm : p ∉ m.primeFactors := fun h => hm (Nat.dvd_of_mem_primeFactors h)
    rw [Nat.gcd_eq_left (dvd_mul_right p m), Nat.mul_div_cancel_left m hp.pos,
      fval_eq_PP k (hn.squarefree_of_dvd (dvd_mul_left m p)), ← PP_φp_of_not_mem hpm]
    unfold PP
    rw [hcop.primeFactors_mul, hp.primeFactors,
      Finset.prod_union (Finset.disjoint_singleton_left.2 hpm), Finset.prod_singleton]
    simp [φp]
  · have hcop : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
    rw [Nat.Coprime.gcd_eq_one hcop, Nat.div_one, fval_eq_PP k hn,
      PP_φp_of_not_mem (fun h => hpn (Nat.dvd_of_mem_primeFactors h))]

lemma PP_φp_eq {k p d : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hd : Squarefree d) :
    PP (φp k p) d = fval k d * (if p ∣ d then (p : ℝ) / k else 1) := by
  rw [fval_eq_PP k hd]
  unfold PP
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : ∀ q ∈ d.primeFactors, φp k p q = (k : ℝ) / q * (if q = p then (p : ℝ) / k else 1) := by
    intro q hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
    unfold φp
    split_ifs with h
    · subst h
      field_simp
    · ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_ite_eq']
  congr 1
  by_cases hpd : p ∣ d
  · simp [hpd, Nat.mem_primeFactors, hp, hd.ne_zero]
  · simp [hpd, Nat.mem_primeFactors]

lemma PP_ψp {k p r : ℕ} (hp : p.Prime) (hr : r ≠ 0) :
    PP (fun q => 1 / φp k p q - 1) r = if p ∣ r then 0 else hfun k r := by
  by_cases hpr : p ∣ r
  · rw [if_pos hpr]
    apply Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.2 ⟨hp, hpr, hr⟩)
    simp [φp]
  · rw [if_neg hpr]
    unfold PP hfun
    apply Finset.prod_congr rfl
    intro q hq
    have hqp : q ≠ p := fun e => hpr (e ▸ Nat.dvd_of_mem_primeFactors hq)
    simp only [φp, if_neg hqp]
    rw [one_div_div]

lemma hfun_prime_mul {k p r : ℕ} (hp : p.Prime) (hpr : ¬ p ∣ r) :
    hfun k (p * r) = ((p : ℝ) / k - 1) * hfun k r := by
  have hcop : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr
  have hpm : p ∉ r.primeFactors := fun h => hpr (Nat.dvd_of_mem_primeFactors h)
  unfold hfun
  rw [hcop.primeFactors_mul, hp.primeFactors,
    Finset.prod_union (Finset.disjoint_singleton_left.2 hpm), Finset.prod_singleton]

lemma moebius_prime_mul {p r : ℕ} (hp : p.Prime) (hpr : ¬ p ∣ r) :
    (ArithmeticFunction.moebius (p * r) : ℝ) = - ArithmeticFunction.moebius r := by
  have hcop : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime hp]
  push_cast
  ring

lemma mul_mem {D R p r : ℕ} (hr : r ∈ Dset D R) (hp : p.Prime) (hpD : D < p) (hpr : ¬ p ∣ r)
    (hle : p * r ≤ R) : p * r ∈ Dset D R := by
  have hcop : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr
  refine mem_Dset.2 ⟨⟨Nat.mul_pos hp.pos (Dset_pos hr), hle⟩,
    (Nat.squarefree_mul hcop).2 ⟨hp.prime.squarefree, Dset_sq hr⟩, ?_⟩
  rw [hcop.primeFactors_mul, hp.primeFactors]
  intro q hq
  rcases Finset.mem_union.1 hq with h | h
  · rw [Finset.mem_singleton.1 h]
    exact hpD
  · exact Dset_pf hr q h

lemma term_c {k D R p r : ℕ} (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 2 ≤ R) (hp : p.Prime)
    (hpD : D < p) (hr : r ∈ Dset D R) (hpr : ¬ p ∣ r) :
    hfun k r * (uval k R r + ((p : ℝ) / k - 1) *
        (if p * r ∈ Dset D R then uval k R (p * r) else 0)) ^ 2
      = min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / hfun k r / Real.log R ^ 2 := by
  have hL := log_R_pos hR
  have hh := hfun_pos hk hD hr
  have hm : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree (Dset_sq hr)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < r := by exact_mod_cast Dset_pos hr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have h2k : (2 * k : ℝ) < p := by exact_mod_cast (lt_of_le_of_lt hD hpD)
  have hpk2 : (p : ℝ) - k ≠ 0 := ne_of_gt (by linarith)
  have hpk : (p : ℝ) / k - 1 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, div_eq_one_iff_eq hk'.ne']
    intro h
    linarith
  by_cases hle : p * r ≤ R
  · rw [if_pos (mul_mem hr hp hpD hpr hle)]
    have hlog : Real.log ((R : ℝ) / ((p * r : ℕ) : ℝ)) = Real.log ((R : ℝ) / r) - Real.log p := by
      rw [Nat.cast_mul, show (R : ℝ) / (p * r) = (R / r) / p by field_simp,
        Real.log_div (by positivity) hp0.ne']
    have hmin : min (Real.log p) (Real.log ((R : ℝ) / r)) = Real.log p := by
      apply min_eq_left
      have := log_div_nonneg (Nat.mul_pos hp.pos (Dset_pos hr)) hle
      rw [hlog] at this
      linarith
    have hsum : uval k R r + ((p : ℝ) / k - 1) * uval k R (p * r)
        = ArithmeticFunction.moebius r * Real.log p / (Real.log R * hfun k r) := by
      unfold uval
      rw [hlog, hfun_prime_mul hp hpr, moebius_prime_mul hp hpr]
      field_simp
      ring
    rw [hsum, hmin, div_pow, mul_pow, hm]
    field_simp
  · rw [if_neg (fun h => hle (Dset_le h)), mul_zero, add_zero]
    have hmin : min (Real.log p) (Real.log ((R : ℝ) / r)) = Real.log ((R : ℝ) / r) := by
      apply min_eq_right
      apply le_of_lt
      apply Real.log_lt_log (by positivity)
      rw [div_lt_iff₀ hr0]
      exact_mod_cast (not_le.1 hle)
    unfold uval
    rw [hmin, div_pow, mul_pow, hm]
    field_simp

lemma part_c (k D R : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 2 ≤ R) (p : ℕ) (hp : p.Prime)
    (hpD : D < p) :
    ∑ d ∈ Dset D R, ∑ e ∈ Dset D R,
        lam k D R d * lam k D R e * fval k (Nat.lcm d e / Nat.gcd p (Nat.lcm d e))
      = Qsum k D R p / Real.log R ^ 2 := by
  have h1 : ∀ d ∈ Dset D R, ∀ e ∈ Dset D R,
      lam k D R d * lam k D R e * fval k (Nat.lcm d e / Nat.gcd p (Nat.lcm d e))
      = lam k D R d * lam k D R e * PP (φp k p) (Nat.lcm d e) := by
    intro d hd e he
    rw [fval_div_gcd k hp (squarefree_lcm' (Dset_sq hd) (Dset_sq he))]
  rw [Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (fun e he => h1 d hd e he))]
  rw [diag (Dset D R) (fun d hd => Dset_sq hd) Dset_cl _ (φp_ne_zero hk p)]
  unfold Qsum
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  rw [PP_ψp hp (Dset_pos hr).ne']
  by_cases hpr : p ∣ r
  · simp [hpr]
  rw [if_neg hpr, if_pos hpr]
  have hcop : Nat.Coprime p r := (Nat.Prime.coprime_iff_not_dvd hp).2 hpr
  have h2 : ∀ d ∈ (Dset D R).filter (fun d => r ∣ d), lam k D R d * PP (φp k p) d
      = lam k D R d * fval k d + ((p : ℝ) / k - 1) *
          (if p * r ∣ d then lam k D R d * fval k d else 0) := by
    intro d hd
    obtain ⟨hdS, hrd⟩ := Finset.mem_filter.1 hd
    rw [PP_φp_eq hk hp (Dset_sq hdS)]
    have hiff : p ∣ d ↔ p * r ∣ d :=
      ⟨fun h => hcop.mul_dvd_of_dvd_of_dvd h hrd, fun h => (dvd_mul_right p r).trans h⟩
    by_cases hpd : p ∣ d
    · rw [if_pos hpd, if_pos (hiff.1 hpd)]
      ring
    · rw [if_neg hpd, if_neg (fun h => hpd (hiff.2 h))]
      ring
  have hf : ((Dset D R).filter (fun d => r ∣ d)).filter (fun d => p * r ∣ d)
      = (Dset D R).filter (fun d => p * r ∣ d) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun d _ => ⟨fun h => h.2, fun h => ⟨(dvd_mul_left r p).trans h, h⟩⟩)
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, hf,
    I0 k D R hk r, I0 k D R hk (p * r), if_pos hr]
  exact term_c hk hD hR hp hpD hr hpr

theorem selbergIdentities : SelbergIdentities := by
  intro k D R hk hD hR
  exact ⟨part_a k D R hk hD hR, part_b k D R hk hD hR, part_c k D R hk hD hR⟩

end E964.SelbergId

namespace E964.Counting

open Finset

lemma card_Ico_mul (pr : ℕ → Prop) [DecidablePred pr] {q : ℕ} (hp : Function.Periodic pr q)
    (n : ℕ) : ∀ m : ℕ, ((Ico n (n + m * q)).filter pr).card = m * q.count pr := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Ico n (n + (m + 1) * q) = Ico n (n + m * q) ∪ Ico (n + m * q) (n + m * q + q) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
      congr 1; ring
    rw [h1, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih,
      Nat.filter_Ico_card_eq_of_periodic _ _ _ hp]
    ring

lemma interval_count (pr : ℕ → Prop) [DecidablePred pr] {q : ℕ} (hq : 0 < q)
    (hp : Function.Periodic pr q) (X : ℕ) :
    |(((Ioc X (2 * X)).filter pr).card : ℝ) - X * (q.count pr : ℝ) / q| ≤ q.count pr := by
  obtain ⟨m, s, hs, hX⟩ : ∃ m s, s < q ∧ X = m * q + s :=
    ⟨X / q, X % q, Nat.mod_lt _ hq, (Nat.div_add_mod' X q).symm⟩
  have hI : Ioc X (2 * X) = Ico (X + 1) (X + 1 + m * q) ∪ Ico (X + 1 + m * q) (X + 1 + m * q + s) := by
    rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
    ext t; simp only [mem_Ioc, mem_Ico]; omega
  have hc : ((Ioc X (2 * X)).filter pr).card
      = m * q.count pr + ((Ico (X + 1 + m * q) (X + 1 + m * q + s)).filter pr).card := by
    rw [hI, filter_union, card_union_of_disjoint
      (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), card_Ico_mul pr hp]
  have hle : ((Ico (X + 1 + m * q) (X + 1 + m * q + s)).filter pr).card ≤ q.count pr := by
    rw [← Nat.filter_Ico_card_eq_of_periodic (X + 1 + m * q) q pr hp]
    apply card_le_card; apply filter_subset_filter; apply Ico_subset_Ico_right; omega
  rw [hc]
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hsr : (s:ℝ) < q := by exact_mod_cast hs
  have hXr : (X:ℝ) = m * q + s := by exact_mod_cast hX
  have hcr : (((Ico (X + 1 + m * q) (X + 1 + m * q + s)).filter pr).card : ℝ) ≤ q.count pr := by
    exact_mod_cast hle
  have hc0 : (0:ℝ) ≤ (((Ico (X + 1 + m * q) (X + 1 + m * q + s)).filter pr).card : ℝ) :=
    Nat.cast_nonneg _
  have hN0 : (0:ℝ) ≤ (q.count pr : ℝ) := Nat.cast_nonneg _
  have key : (X:ℝ) * (q.count pr : ℝ) / q = m * (q.count pr : ℝ) + s * (q.count pr : ℝ) / q := by
    rw [hXr]; field_simp
  have h0 : 0 ≤ (s:ℝ) * (q.count pr : ℝ) / q := by positivity
  have h1 : (s:ℝ) * (q.count pr : ℝ) / q ≤ q.count pr := by
    rw [div_le_iff₀ hqr]; nlinarith
  rw [key, abs_le]; push_cast
  constructor <;> linarith

lemma card_crt {q1 q2 : ℕ} (hco : q1.Coprime q2) (h1 : 0 < q1) (h2 : 0 < q2)
    (P1 P2 : ℕ → Prop) [DecidablePred P1] [DecidablePred P2]
    (hp1 : Function.Periodic P1 q1) (hp2 : Function.Periodic P2 q2) :
    ((range (q1 * q2)).filter (fun t => P1 t ∧ P2 t)).card
      = ((range q1).filter P1).card * ((range q2).filter P2).card := by
  rw [← card_product]
  refine card_bij' (fun t _ => (t % q1, t % q2))
    (fun x _ => (Nat.chineseRemainder hco x.1 x.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_range, mem_product] at ht ⊢
    exact ⟨⟨Nat.mod_lt _ h1, by rw [hp1.map_mod_nat]; exact ht.2.1⟩,
      ⟨Nat.mod_lt _ h2, by rw [hp2.map_mod_nat]; exact ht.2.2⟩⟩
  · intro x hx
    simp only [mem_filter, mem_range, mem_product] at hx ⊢
    obtain ⟨⟨hx1, hx1'⟩, ⟨hx2, hx2'⟩⟩ := hx
    have c1 : (Nat.chineseRemainder hco x.1 x.2 : ℕ) % q1 = x.1 := by
      rw [(Nat.chineseRemainder hco x.1 x.2).2.1, Nat.mod_eq_of_lt hx1]
    have c2 : (Nat.chineseRemainder hco x.1 x.2 : ℕ) % q2 = x.2 := by
      rw [(Nat.chineseRemainder hco x.1 x.2).2.2, Nat.mod_eq_of_lt hx2]
    refine ⟨Nat.chineseRemainder_lt_mul hco _ _ h1.ne' h2.ne', ?_, ?_⟩
    · rw [← hp1.map_mod_nat, c1]; exact hx1'
    · rw [← hp2.map_mod_nat, c2]; exact hx2'
  · intro t ht
    simp only [mem_filter, mem_range] at ht
    have e : (Nat.chineseRemainder hco (t % q1) (t % q2) : ℕ) ≡ t [MOD q1 * q2] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hco).1
        ⟨((Nat.chineseRemainder hco (t % q1) (t % q2)).2.1).trans (Nat.mod_modEq t q1),
         ((Nat.chineseRemainder hco (t % q1) (t % q2)).2.2).trans (Nat.mod_modEq t q2)⟩
    unfold Nat.ModEq at e
    rwa [Nat.mod_eq_of_lt (Nat.chineseRemainder_lt_mul hco _ _ h1.ne' h2.ne'),
      Nat.mod_eq_of_lt ht.1] at e
  · intro x hx
    simp only [mem_filter, mem_range, mem_product] at hx
    ext
    · rw [(Nat.chineseRemainder hco x.1 x.2).2.1, Nat.mod_eq_of_lt hx.1.1]
    · rw [(Nat.chineseRemainder hco x.1 x.2).2.2, Nat.mod_eq_of_lt hx.2.1]

lemma card_root (a b q : ℕ) (hq : 0 < q) (hco : Nat.Coprime a q) :
    ((range q).filter (fun t => q ∣ a * t + b)).card = 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [card_eq_one]
  have hu : IsUnit (a : ZMod q) := by
    have := (ZMod.unitOfCoprime a hco).isUnit
    rwa [ZMod.coe_unitOfCoprime] at this
  have hinv := ZMod.mul_inv_of_unit _ hu
  refine ⟨((-(b : ZMod q)) * (a : ZMod q)⁻¹).val, ?_⟩
  ext t
  simp only [mem_filter, mem_range, mem_singleton]
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · rintro ⟨ht, h⟩
    have h2 : (t : ZMod q) = (-(b : ZMod q)) * (a : ZMod q)⁻¹ := by
      linear_combination (a : ZMod q)⁻¹ * h - (t : ZMod q) * hinv
    rw [← h2, ZMod.val_natCast, Nat.mod_eq_of_lt ht]
  · intro ht
    refine ⟨ht ▸ ZMod.val_lt _, ?_⟩
    have h2 : (t : ZMod q) = (-(b : ZMod q)) * (a : ZMod q)⁻¹ := by
      rw [ht, ZMod.natCast_zmod_val]
    linear_combination (a : ZMod q) * h2 - (b : ZMod q) * hinv


abbrev Pf {k : ℕ} (a b : Fin k → ℕ) (t : ℕ) : ℕ := ∏ l, (a l * t + b l)

lemma Pf_modEq {k : ℕ} (a b : Fin k → ℕ) (t M : ℕ) : Pf a b (t + M) ≡ Pf a b t [MOD M] := by
  unfold Nat.ModEq Pf
  rw [Finset.prod_nat_mod, Finset.prod_nat_mod (n := M) (f := fun l => a l * t + b l)]
  congr 1
  apply prod_congr rfl
  intro l _
  rw [show a l * (t + M) + b l = (a l * t + b l) + a l * M by ring, Nat.add_mul_mod_self_right]

lemma periodic_Pf {k : ℕ} (a b : Fin k → ℕ) {c M : ℕ} (h : c ∣ M) :
    Function.Periodic (fun t => c ∣ Pf a b t) M :=
  fun t => propext ((Pf_modEq a b t M).dvd_iff h)

lemma periodic_form (a b : ℕ) {q M : ℕ} (h : q ∣ M) :
    Function.Periodic (fun t => q ∣ a * t + b) M := by
  intro t
  simp only
  rw [show a * (t + M) + b = (a * t + b) + a * M by ring]
  exact propext (Nat.dvd_add_left (dvd_mul_of_dvd_right h a))

lemma not_dvd_a {k : ℕ} {a b : Fin k → ℕ} {D : ℕ} (hF : FormsOK a b D) {p : ℕ} (hp : p.Prime)
    (hpD : D < p) (l : Fin k) : ¬ p ∣ a l := fun h => by
  have := hF.2.2.2.1 l p hp h; omega

lemma coprime_a {k : ℕ} {a b : Fin k → ℕ} {D : ℕ} (hF : FormsOK a b D) {p : ℕ} (hp : p.Prime)
    (hpD : D < p) (l : Fin k) (e : ℕ) : Nat.Coprime (a l) (p ^ e) :=
  Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_a hF hp hpD l)).symm

lemma card_prime {k : ℕ} {a b : Fin k → ℕ} {D : ℕ} (hF : FormsOK a b D) {p : ℕ} (hp : p.Prime)
    (hpD : D < p) : ((range p).filter (fun t => p ∣ Pf a b t)).card = k := by
  have hset : (range p).filter (fun t => p ∣ Pf a b t)
      = univ.biUnion (fun l => (range p).filter (fun t => p ∣ a l * t + b l)) := by
    ext t
    simp only [mem_filter, mem_biUnion, mem_univ, true_and, Pf, hp.prime.dvd_finsetProd_iff]
    tauto
  rw [hset, card_biUnion]
  · have h1 : ∀ l : Fin k, ((range p).filter (fun t => p ∣ a l * t + b l)).card = 1 := by
      intro l
      have := card_root (a l) (b l) p hp.pos (by simpa using coprime_a hF hp hpD l 1)
      exact this
    simp [h1]
  · intro i _ j _ hij
    simp only [Function.onFun]
    rw [disjoint_filter]
    intro t _ hi hj
    have hz : (p : ℤ) ∣ (a i : ℤ) * b j - a j * b i := by
      have hi' : (p : ℤ) ∣ ((a i * t + b i : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hi
      have hj' : (p : ℤ) ∣ ((a j * t + b j : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hj
      have e : (a i : ℤ) * b j - a j * b i
          = (a i : ℤ) * ((a j * t + b j : ℕ) : ℤ) - (a j : ℤ) * ((a i * t + b i : ℕ) : ℤ) := by
        push_cast; ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hj' _) (dvd_mul_of_dvd_right hi' _)
    have := hF.2.2.2.2 i j hij p hp hz
    omega

lemma card_sqf {k : ℕ} {a b : Fin k → ℕ} {D : ℕ} (hF : FormsOK a b D) :
    ∀ n, Squarefree n → (∀ p ∈ n.primeFactors, D < p) →
      ((range n).filter (fun t => n ∣ Pf a b t)).card = k ^ n.primeFactors.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hsq hpf
  by_cases hn1 : n = 1
  · subst hn1; simp
  obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
  have hm0 : m ≠ 0 := by rintro rfl; exact hsq.ne_zero (by simp)
  have hpm : ¬ p ∣ m := by
    intro h
    have := hsq p (mul_dvd_mul_left p h)
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 this)
  have hco : p.Coprime m := (Nat.Prime.coprime_iff_not_dvd hp).2 hpm
  have hlt : m < p * m := by
    have := hp.two_le
    exact lt_mul_left (Nat.pos_of_ne_zero hm0) (by omega)
  have hpf' : ∀ q ∈ m.primeFactors, D < q :=
    fun q hq => hpf q (Nat.primeFactors_mono (dvd_mul_left m p) hsq.ne_zero hq)
  have ihm := ih m hlt (hsq.of_mul_right) hpf'
  have hpD : D < p := hpf p (by simp [Nat.mem_primeFactors, hp, hm0, hp.ne_zero])
  have hfac : (p * m).primeFactors.card = m.primeFactors.card + 1 := by
    rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors, ← Finset.insert_eq,
      card_insert_of_notMem]
    simp [Nat.mem_primeFactors, hpm]
  have hfil : (range (p * m)).filter (fun t => p * m ∣ Pf a b t)
      = (range (p * m)).filter (fun t => p ∣ Pf a b t ∧ m ∣ Pf a b t) := by
    apply filter_congr
    intro t _
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right p m) h, dvd_trans (dvd_mul_left m p) h⟩,
      fun h => hco.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [hfil, card_crt hco hp.pos (Nat.pos_of_ne_zero hm0) _ _ (periodic_Pf a b dvd_rfl) (periodic_Pf a b dvd_rfl),
    card_prime hF hp hpD, ihm, hfac, pow_succ]
  ring


lemma sqf_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) : Squarefree (Nat.lcm d e) := by
  have hd0 := hd.ne_zero
  have he0 := he.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero hd0 he0),
    Nat.factorization_lcm hd0 he0]
  intro p
  rw [Finsupp.sup_apply]
  exact max_le ((Nat.squarefree_iff_factorization_le_one hd0).1 hd p)
    ((Nat.squarefree_iff_factorization_le_one he0).1 he p)

lemma pf_lcm {d e D : ℕ} (hd0 : d ≠ 0) (he0 : e ≠ 0) (hd : ∀ p ∈ d.primeFactors, D < p)
    (he : ∀ p ∈ e.primeFactors, D < p) : ∀ p ∈ (Nat.lcm d e).primeFactors, D < p := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdv : p ∣ d * e := dvd_trans (Nat.dvd_of_mem_primeFactors hp)
    (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
  rcases (Nat.Prime.dvd_mul hpp).1 hdv with h | h
  · exact hd p (Nat.mem_primeFactors.2 ⟨hpp, h, hd0⟩)
  · exact he p (Nat.mem_primeFactors.2 ⟨hpp, h, he0⟩)

lemma npp_dvd (p n : ℕ) : n / Nat.gcd p n ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right p n)

lemma dvd_p_npp (p n : ℕ) : n ∣ p * (n / Nat.gcd p n) := by
  conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right p n)]
  exact mul_dvd_mul_right (Nat.gcd_dvd_left p n) _

lemma not_dvd_npp {p n : ℕ} (hp : p.Prime) (hn : Squarefree n) : ¬ p ∣ n / Nat.gcd p n := by
  intro h
  have hpn : p ∣ n := dvd_trans h (npp_dvd p n)
  have hg : Nat.gcd p n = p := Nat.gcd_eq_left hpn
  rw [hg] at h
  have hpp : p * p ∣ n := by
    calc p * p ∣ p * (n / p) := mul_dvd_mul_left p h
    _ = n := Nat.mul_div_cancel' hpn
  exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hn p hpp))

lemma count_caseA {k : ℕ} {a b : Fin k → ℕ} {D : ℕ} (hF : FormsOK a b D) {n : ℕ}
    (hn : Squarefree n) (hnD : ∀ q ∈ n.primeFactors, D < q) (X : ℕ) :
    |(((Ioc X (2 * X)).filter (fun t => n ∣ Pf a b t)).card : ℝ)
        - X * ((k : ℝ) ^ n.primeFactors.card) / (n : ℝ)| ≤ (k : ℝ) ^ n.primeFactors.card := by
  have hcount : n.count (fun t => n ∣ Pf a b t) = k ^ n.primeFactors.card := by
    rw [Nat.count_eq_card_filter_range, card_sqf hF n hn hnD]
  have := interval_count _ (Nat.pos_of_ne_zero hn.ne_zero) (periodic_Pf a b (dvd_refl n)) X
  rw [hcount] at this
  push_cast at this
  exact this

lemma count_case {k : ℕ} {a b : Fin k → ℕ} {D : ℕ} (hF : FormsOK a b D) {p : ℕ} (hp : p.Prime)
    (hpD : D < p) (l : Fin k) (e : ℕ) (he : 1 ≤ e) {n : ℕ} (hn : Squarefree n)
    (hnD : ∀ q ∈ n.primeFactors, D < q) (X : ℕ) :
    |(((Ioc X (2 * X)).filter (fun t => n ∣ Pf a b t ∧ p ^ e ∣ a l * t + b l)).card : ℝ)
        - X * ((k : ℝ) ^ (n / Nat.gcd p n).primeFactors.card)
            / (((n / Nat.gcd p n : ℕ) : ℝ) * (p : ℝ) ^ e)|
      ≤ (k : ℝ) ^ (n / Nat.gcd p n).primeFactors.card := by
  have hm_sq : Squarefree (n / Nat.gcd p n) := hn.squarefree_of_dvd (npp_dvd p n)
  have hm0 : n / Nat.gcd p n ≠ 0 := hm_sq.ne_zero
  have hmD : ∀ q ∈ (n / Nat.gcd p n).primeFactors, D < q :=
    fun q hq => hnD q (Nat.primeFactors_mono (npp_dvd p n) hn.ne_zero hq)
  have hcop : p.Coprime (n / Nat.gcd p n) := (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_npp hp hn)
  have hco : (n / Nat.gcd p n).Coprime (p ^ e) := Nat.Coprime.pow_right _ hcop.symm
  have hfil : (Ioc X (2 * X)).filter (fun t => n ∣ Pf a b t ∧ p ^ e ∣ a l * t + b l)
      = (Ioc X (2 * X)).filter
          (fun t => n / Nat.gcd p n ∣ Pf a b t ∧ p ^ e ∣ a l * t + b l) := by
    apply filter_congr
    intro t _
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨dvd_trans (npp_dvd p n) h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      have hpP : p ∣ Pf a b t := dvd_trans (dvd_pow_self p (by omega))
        (dvd_trans h2 (Finset.dvd_prod_of_mem _ (mem_univ l)))
      exact dvd_trans (dvd_p_npp p n) (hcop.mul_dvd_of_dvd_of_dvd hpP h1)
  have hper : Function.Periodic
      (fun t => n / Nat.gcd p n ∣ Pf a b t ∧ p ^ e ∣ a l * t + b l) ((n / Nat.gcd p n) * p ^ e) := by
    intro t
    have h1 : (n / Nat.gcd p n ∣ Pf a b (t + (n / Nat.gcd p n) * p ^ e))
        = (n / Nat.gcd p n ∣ Pf a b t) := periodic_Pf a b (dvd_mul_right _ _) t
    have h2 : (p ^ e ∣ a l * (t + (n / Nat.gcd p n) * p ^ e) + b l) = (p ^ e ∣ a l * t + b l) :=
      periodic_form (a l) (b l) (dvd_mul_left _ _) t
    simp only [h1, h2]
  have hcount : ((n / Nat.gcd p n) * p ^ e).count
      (fun t => n / Nat.gcd p n ∣ Pf a b t ∧ p ^ e ∣ a l * t + b l)
        = k ^ (n / Nat.gcd p n).primeFactors.card := by
    rw [Nat.count_eq_card_filter_range, card_crt hco (Nat.pos_of_ne_zero hm0)
      (pow_pos hp.pos e) _ _ (periodic_Pf a b dvd_rfl) (periodic_form _ _ dvd_rfl),
      card_sqf hF _ hm_sq hmD, card_root _ _ _ (pow_pos hp.pos e) (coprime_a hF hp hpD l e),
      mul_one]
  have := interval_count _ (Nat.mul_pos (Nat.pos_of_ne_zero hm0) (pow_pos hp.pos e)) hper X
  rw [hcount] at this
  rw [hfil]
  push_cast at this
  exact this


lemma mem_Dset {D R d : ℕ} (hd : d ∈ Dset D R) :
    1 ≤ d ∧ d ≤ R ∧ Squarefree d ∧ ∀ p ∈ d.primeFactors, D < p := by
  simp only [Dset, mem_filter, mem_Icc] at hd
  exact ⟨hd.1.1, hd.1.2, hd.2.1, hd.2.2⟩

lemma card_Dset_le (D R : ℕ) : ((Dset D R).card : ℝ) ≤ R := by
  have : (Dset D R).card ≤ R := by
    unfold Dset
    exact (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

lemma kpow_le {k D m : ℕ} (hkD : k ≤ D) (hm0 : m ≠ 0) (hm : ∀ p ∈ m.primeFactors, D < p) :
    k ^ m.primeFactors.card ≤ m :=
  calc k ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => hkD.trans (hm p hp).le)
    _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.prod_primeFactors_dvd m)

lemma err_le {k D R d e m : ℕ} (hkD : k ≤ D) (hd : d ∈ Dset D R) (he : e ∈ Dset D R)
    (hm : m ∣ Nat.lcm d e) : (k : ℝ) ^ m.primeFactors.card ≤ (R : ℝ) ^ 2 := by
  obtain ⟨hd1, hdR, hdsq, hdD⟩ := mem_Dset hd
  obtain ⟨he1, heR, hesq, heD⟩ := mem_Dset he
  have hl0 : Nat.lcm d e ≠ 0 := Nat.lcm_ne_zero (by omega) (by omega)
  have hm0 : m ≠ 0 := by rintro rfl; exact hl0 (Nat.eq_zero_of_zero_dvd hm)
  have hmD : ∀ p ∈ m.primeFactors, D < p := fun p hp =>
    pf_lcm (by omega) (by omega) hdD heD p (Nat.primeFactors_mono hm hl0 hp)
  have h1 : k ^ m.primeFactors.card ≤ R ^ 2 :=
    calc k ^ m.primeFactors.card ≤ m := kpow_le hkD hm0 hmD
      _ ≤ Nat.lcm d e := Nat.le_of_dvd (Nat.pos_of_ne_zero hl0) hm
      _ ≤ d * e := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega))
          (Nat.lcm_dvd (dvd_mul_right d e) (dvd_mul_left e d))
      _ ≤ R * R := Nat.mul_le_mul hdR heR
      _ = R ^ 2 := by ring
  exact_mod_cast h1

lemma assemble (S : Finset ℕ) (lam : ℕ → ℝ) (cnt M : ℕ → ℕ → ℝ) (X R : ℝ) (hR : 0 ≤ R)
    (hS : (S.card : ℝ) ≤ R) (hlam : ∀ d ∈ S, |lam d| ≤ R ^ 2)
    (hcnt : ∀ d ∈ S, ∀ e ∈ S, |cnt d e - X * M d e| ≤ R ^ 2) :
    |∑ d ∈ S, ∑ e ∈ S, lam d * lam e * cnt d e - X * ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * M d e|
      ≤ R ^ 8 := by
  have h1 : ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * cnt d e - X * ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * M d e
      = ∑ d ∈ S, ∑ e ∈ S, lam d * lam e * (cnt d e - X * M d e) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro d _
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    ring
  rw [h1]
  calc _ ≤ ∑ d ∈ S, |∑ e ∈ S, lam d * lam e * (cnt d e - X * M d e)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, ∑ e ∈ S, R ^ 6 := by
        apply sum_le_sum
        intro d hd
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
        rw [abs_mul, abs_mul]
        calc |lam d| * |lam e| * |cnt d e - X * M d e| ≤ R ^ 2 * R ^ 2 * R ^ 2 := by
              gcongr
              · exact hlam d hd
              · exact hlam e he
              · exact hcnt d hd e he
          _ = R ^ 6 := by ring
    _ = S.card * S.card * R ^ 6 := by simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ R * R * R ^ 6 := by gcongr
    _ = R ^ 8 := by ring

lemma wt_expand {k : ℕ} (a b : Fin k → ℕ) (D R t : ℕ) :
    wt a b D R t = ∑ d ∈ Dset D R, ∑ e ∈ Dset D R,
      if Nat.lcm d e ∣ Pf a b t then lam k D R d * lam k D R e else 0 := by
  unfold wt
  rw [sq, sum_filter, sum_mul_sum]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  have hiff : Nat.lcm d e ∣ Pf a b t ↔ d ∣ Pf a b t ∧ e ∣ Pf a b t :=
    ⟨fun h => ⟨dvd_trans (Nat.dvd_lcm_left d e) h, dvd_trans (Nat.dvd_lcm_right d e) h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  simp only [Pf] at hiff
  simp only [Pf, hiff]
  split_ifs <;> simp_all

lemma sum_wt {k : ℕ} (a b : Fin k → ℕ) (D R : ℕ) (T : Finset ℕ) :
    ∑ t ∈ T, wt a b D R t = ∑ d ∈ Dset D R, ∑ e ∈ Dset D R,
      lam k D R d * lam k D R e * ((T.filter (fun t => Nat.lcm d e ∣ Pf a b t)).card : ℝ) := by
  simp only [wt_expand]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  ring

lemma hfun_pos {k D r : ℕ} (hk : 1 ≤ k) (hkD : 2 * k ≤ D) (hr : ∀ p ∈ r.primeFactors, D < p) :
    0 < hfun k r := by
  unfold hfun
  apply prod_pos
  intro p hp
  have hpk : (k : ℝ) < p := by have := hr p hp; exact_mod_cast (by omega : k < p)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sub_pos, one_lt_div hk0]
  exact hpk

lemma Qsum_le {k D R p : ℕ} (hk : 1 ≤ k) (hkD : 2 * k ≤ D) (hp : p.Prime) :
    Qsum k D R p ≤ Gsum k D R 2 := by
  unfold Qsum Gsum
  calc _ ≤ ∑ r ∈ (Dset D R).filter (fun r => ¬ p ∣ r), Real.log ((R : ℝ) / r) ^ 2 / hfun k r := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hr1, hrR, _, hrD⟩ := mem_Dset (mem_filter.1 hr).1
        have hL : 0 ≤ Real.log ((R : ℝ) / r) := by
          apply Real.log_nonneg
          rw [le_div_iff₀ (by exact_mod_cast hr1)]
          simp only [one_mul]
          exact_mod_cast hrR
        have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        have hh := hfun_pos hk hkD hrD
        have hm0 : 0 ≤ min (Real.log p) (Real.log ((R : ℝ) / r)) := le_min hlp hL
        gcongr
        exact min_le_right _ _
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro r hr _
        exact div_nonneg (sq_nonneg _) (hfun_pos hk hkD (mem_Dset hr).2.2.2).le


lemma wt_le {k : ℕ} (a b : Fin k → ℕ) (D R t : ℕ)
    (hlam : ∀ d ∈ Dset D R, |lam k D R d| ≤ (R : ℝ) ^ 2) : wt a b D R t ≤ (R : ℝ) ^ 6 := by
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs : |∑ d ∈ (Dset D R).filter (fun d => d ∣ ∏ l, (a l * t + b l)), lam k D R d|
      ≤ (R : ℝ) ^ 3 := by
    calc _ ≤ ∑ d ∈ (Dset D R).filter (fun d => d ∣ ∏ l, (a l * t + b l)), |lam k D R d| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Dset D R, |lam k D R d| :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ d ∈ Dset D R, (R : ℝ) ^ 2 := sum_le_sum hlam
      _ = (Dset D R).card * (R : ℝ) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ R * R ^ 2 := by gcongr; exact_mod_cast card_Dset_le D R
      _ = R ^ 3 := by ring
  unfold wt
  rw [← sq_abs]
  calc _ ≤ ((R : ℝ) ^ 3) ^ 2 := by gcongr
    _ = R ^ 6 := by ring

theorem weightBounds : SelbergIdentities → WeightBounds := by
  intro hS k a b D hk hF X R hX hR
  obtain ⟨hlam, hI1, hI2⟩ := hS k D R hk hF.1 hR
  have hkD : k ≤ D := by have := hF.1; omega
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hcase : ∀ (l : Fin k) (p : ℕ), p.Prime → D < p → ∀ e : ℕ, 1 ≤ e →
      |∑ t ∈ (Ioc X (2 * X)).filter (fun t => p ^ e ∣ a l * t + b l), wt a b D R t
        - (X : ℝ) * (Qsum k D R p / Real.log R ^ 2 / (p : ℝ) ^ e)| ≤ (R : ℝ) ^ 8 := by
    intro l p hp hpD e he
    rw [sum_wt, ← hI2 p hp hpD, sum_div]
    have hM : ∀ d ∈ Dset D R, (∑ e' ∈ Dset D R, lam k D R d * lam k D R e' *
          fval k (Nat.lcm d e' / Nat.gcd p (Nat.lcm d e'))) / (p : ℝ) ^ e
        = ∑ e' ∈ Dset D R, lam k D R d * lam k D R e' *
          (fval k (Nat.lcm d e' / Nat.gcd p (Nat.lcm d e')) / (p : ℝ) ^ e) := by
      intro d _
      rw [sum_div]
      apply sum_congr rfl
      intro e' _
      ring
    rw [sum_congr rfl hM]
    apply assemble _ _ _ _ _ _ hR0 (card_Dset_le D R) hlam
    intro d hd e' he'
    obtain ⟨hd1, -, hdsq, hdD⟩ := mem_Dset hd
    obtain ⟨he1, -, hesq, heD⟩ := mem_Dset he'
    have hc := count_case hF hp hpD l e he (sqf_lcm hdsq hesq)
      (pf_lcm (by omega) (by omega) hdD heD) X
    rw [filter_filter]
    have hfe : (Ioc X (2 * X)).filter (fun t => p ^ e ∣ a l * t + b l ∧ Nat.lcm d e' ∣ Pf a b t)
        = (Ioc X (2 * X)).filter (fun t => Nat.lcm d e' ∣ Pf a b t ∧ p ^ e ∣ a l * t + b l) :=
      filter_congr (fun t _ => and_comm)
    have hfv : (X : ℝ) * (fval k (Nat.lcm d e' / Nat.gcd p (Nat.lcm d e')) / (p : ℝ) ^ e)
        = X * ((k : ℝ) ^ (Nat.lcm d e' / Nat.gcd p (Nat.lcm d e')).primeFactors.card)
          / (((Nat.lcm d e' / Nat.gcd p (Nat.lcm d e') : ℕ) : ℝ) * (p : ℝ) ^ e) := by
      unfold fval
      rw [div_div, mul_div_assoc]
    rw [hfe, hfv]
    exact hc.trans (err_le hkD hd he' (npp_dvd p _))
  refine ⟨fun t => ⟨sq_nonneg _, wt_le a b D R t hlam⟩, ?_, ?_, ?_⟩
  · have h2 : |∑ t ∈ Ioc X (2 * X), wt a b D R t
        - (X : ℝ) * (Gsum k D R 2 / Real.log R ^ 2)| ≤ (R : ℝ) ^ 8 := by
      rw [sum_wt, ← hI1]
      apply assemble _ _ _ _ _ _ hR0 (card_Dset_le D R) hlam
      intro d hd e he
      obtain ⟨hd1, -, hdsq, hdD⟩ := mem_Dset hd
      obtain ⟨he1, -, hesq, heD⟩ := mem_Dset he
      have hc := count_caseA hF (sqf_lcm hdsq hesq) (pf_lcm (by omega) (by omega) hdD heD) X
      have hfv : (X : ℝ) * fval k (Nat.lcm d e)
          = X * ((k : ℝ) ^ (Nat.lcm d e).primeFactors.card) / ((Nat.lcm d e : ℕ) : ℝ) := by
        unfold fval
        rw [mul_div_assoc]
      rw [hfv]
      exact hc.trans (err_le hkD hd he dvd_rfl)
    rw [abs_le] at h2
    rw [mul_div_assoc]
    linarith [h2.1]
  · intro l p hp hpD
    have h := hcase l p hp hpD 1 le_rfl
    simp only [pow_one] at h
    rw [abs_le] at h
    have : (X : ℝ) * (Qsum k D R p / p) / Real.log R ^ 2
        = X * (Qsum k D R p / Real.log R ^ 2 / p) := by ring
    linarith [h.2]
  · intro l p hp hpD
    have h := hcase l p hp hpD 2 (by norm_num)
    rw [abs_le] at h
    have hQ := Qsum_le (R := R) hk hF.1 hp
    have h3 : (X : ℝ) * (Qsum k D R p / Real.log R ^ 2 / (p : ℝ) ^ 2)
        ≤ X * (Gsum k D R 2 / Real.log R ^ 2 / (p : ℝ) ^ 2) := by gcongr
    have h4 : (X : ℝ) * (Gsum k D R 2 / Real.log R ^ 2 / (p : ℝ) ^ 2)
        = X * Gsum k D R 2 / (Real.log R ^ 2 * (p : ℝ) ^ 2) := by
      rw [div_div, mul_div_assoc]
    linarith [h.2]

end E964.Counting

namespace E964.Analytic

open Finset Real

/-- `S n = ∑_{p ≤ n} log p / p`. -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ Ioc 0 n, if p.Prime then Real.log p / p else 0

lemma S_nonneg (n : ℕ) : 0 ≤ S n := by
  unfold S
  refine sum_nonneg fun p _ => ?_
  split_ifs
  · exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  · exact le_rfl

lemma legendre_lower (n : ℕ) :
    ∑ p ∈ (Ioc 0 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log (n.factorial : ℕ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hsub : (Ioc 0 n).filter Nat.Prime ⊆ (n.factorial).primeFactors := by
    intro p hp
    simp only [mem_filter, mem_Ioc] at hp
    rw [Nat.mem_primeFactors]
    exact ⟨hp.2, Nat.dvd_factorial hp.1.1 hp.1.2, Nat.factorial_ne_zero n⟩
  calc ∑ p ∈ (Ioc 0 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ ∑ p ∈ (Ioc 0 n).filter Nat.Prime, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
        refine sum_le_sum fun p hp => ?_
        simp only [mem_filter, mem_Ioc] at hp
        refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
        rw [Nat.factorization_factorial hp.2 (Nat.log_lt_self p (by omega : n ≠ 0))]
        have h1 : (1 : ℕ) ∈ Ico 1 n := by have := hp.2.two_le; simp; omega
        have := single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
        simp only [pow_one] at this
        exact_mod_cast this
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

lemma log_factorial_le (n : ℕ) : Real.log (n.factorial : ℕ) ≤ n * Real.log n := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
  exact_mod_cast Nat.factorial_le_pow n

lemma mertens (n : ℕ) (hn : 1 ≤ n) : S n ≤ Real.log n + Real.log 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hth : ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
    simpa [Chebyshev.theta, Nat.floor_natCast] using this
  have key : (n : ℝ) * S n ≤ ∑ p ∈ (Ioc 0 n).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      + ∑ p ∈ (Ioc 0 n).filter Nat.Prime, Real.log p := by
    rw [S, ← sum_filter, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Ioc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1
    have hdm : (n : ℝ) = p * ((n / p : ℕ) : ℝ) + ((n % p : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n p).symm
    have hmod : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast Nat.mod_lt n hp.1.1
    have hl := Real.log_natCast_nonneg p
    have : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]; nlinarith
    calc (n : ℝ) * (Real.log p / p) = (n / p) * Real.log p := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right this hl
      _ = _ := by ring
  have h2 := legendre_lower n
  have h3 := log_factorial_le n
  have : (n : ℝ) * S n ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left this hn'

/-- `T m n = ∑_{m < p ≤ n} 1 / p`. -/
noncomputable def T (m n : ℕ) : ℝ := ∑ p ∈ Ioc m n, if p.Prime then (1 : ℝ) / p else 0

noncomputable def Phi (c : ℝ) (n : ℕ) : ℝ :=
  Real.log (Real.log n) - (Real.log n + c - S n) / Real.log n

lemma S_succ (n : ℕ) :
    S (n + 1) = S n + Real.log (n + 1 : ℕ) * (if (n + 1).Prime then (1 : ℝ) / (n + 1 : ℕ) else 0) := by
  rw [S, S, sum_Ioc_succ_top (Nat.zero_le n)]
  congr 1
  split_ifs <;> simp [div_eq_mul_inv]

lemma phi_step (c : ℝ) (hc : ∀ n, 1 ≤ n → S n ≤ Real.log n + c) (n : ℕ) (hn : 2 ≤ n) :
    (if (n + 1).Prime then (1 : ℝ) / (n + 1 : ℕ) else 0) ≤ Phi c (n + 1) - Phi c n := by
  set δ := (if (n + 1).Prime then (1 : ℝ) / (n + 1 : ℕ) else 0)
  set a := Real.log n
  set b := Real.log (n + 1 : ℕ)
  have ha : 0 < a := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hab : a < b := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n < n + 1))
  have hb : 0 < b := ha.trans hab
  set E := a + c - S n
  have hE : 0 ≤ E := by have := hc n (by omega); simp only [E]; linarith
  have h1 : 1 - (b / a)⁻¹ ≤ Real.log (b / a) := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
  have h2 : E / b ≤ E / a := div_le_div_of_nonneg_left hE ha hab.le
  have e1 : (b + c - S (n + 1)) / b = 1 + (c - S n) / b - δ := by
    rw [S_succ]; field_simp; ring
  have e2 : E / a = 1 + (c - S n) / a := by simp only [E]; field_simp; ring
  have e3 : E / b = a / b + (c - S n) / b := by simp only [E]; field_simp; ring
  unfold Phi
  rw [e1]
  have : (Real.log n + c - S n) / Real.log n = 1 + (c - S n) / a := e2
  rw [this]
  linarith

lemma T_le_phi (c : ℝ) (hc : ∀ n, 1 ≤ n → S n ≤ Real.log n + c) (m : ℕ) (hm : 2 ≤ m) :
    ∀ n, m ≤ n → T m n ≤ Phi c n - Phi c m := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp [T]
  | succ n hmn ih =>
    have := phi_step c hc n (by omega)
    rw [T, sum_Ioc_succ_top hmn, ← T]
    linarith

lemma T_bound (c : ℝ) (hc : ∀ n, 1 ≤ n → S n ≤ Real.log n + c) (m n : ℕ) (hm : 2 ≤ m) (hmn : m ≤ n) :
    T m n ≤ Real.log (Real.log n / Real.log m) + 1 + c / Real.log m := by
  have h := T_le_phi c hc m hm n hmn
  have ha : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hb : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hEn : 0 ≤ (Real.log n + c - S n) / Real.log n := by
    have := hc n (by omega); exact div_nonneg (by linarith) hb.le
  have hSm := S_nonneg m
  have hEm : (Real.log m + c - S m) / Real.log m ≤ 1 + c / Real.log m := by
    rw [div_le_iff₀ ha, add_mul, div_mul_cancel₀ _ ha.ne']; linarith
  rw [Real.log_div hb.ne' ha.ne']
  unfold Phi at h
  linarith

lemma split_bound (R m : ℕ) (hmR : m ≤ R) (L : ℝ) (hL : 0 ≤ L) :
    ∑ p ∈ (Ioc 0 R).filter Nat.Prime, min (Real.log p) L ^ 2 / p ≤ L * S m + L ^ 2 * T m R := by
  rw [sum_filter, ← sum_Ioc_consecutive _ (Nat.zero_le m) hmR, S, T, mul_sum, mul_sum]
  refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun p _ => ?_)
  · split_ifs with hp
    · have hl := Real.log_natCast_nonneg p
      have h0 : 0 ≤ min (Real.log p) L := le_min hl hL
      have : min (Real.log p) L ^ 2 ≤ L * Real.log p := by
        rw [sq]; exact mul_le_mul (min_le_right _ _) (min_le_left _ _) h0 hL
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
    · simp
  · split_ifs with hp
    · have hl := Real.log_natCast_nonneg p
      have h0 : 0 ≤ min (Real.log p) L := le_min hl hL
      have : min (Real.log p) L ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h0 (min_le_right _ _) 2
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg _)
    · simp

lemma T_bound_L (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ n, 1 ≤ n → S n ≤ Real.log n + c)
    (R m : ℕ) (hR : 2 ≤ R) (hm : 1 ≤ m) (hmR : m ≤ R) (L : ℝ) (hL : 0 < L)
    (hLm : Real.log m ≤ L) (hLm' : L < Real.log (m + 1 : ℕ)) :
    L ^ 2 * T m R ≤ L ^ 2 * (Real.log (Real.log R / L) + 2) + 2 * c * L := by
  have hlR : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hL2 : 0 < L ^ 2 := by positivity
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- m = 1
    have hm1 : m = 1 := by omega
    subst hm1
    have hsplit : T 1 R = T 1 2 + T 2 R := by
      unfold T; rw [sum_Ioc_consecutive _ (by norm_num) hR]
    have h12 : T 1 2 = 1 / 2 := by
      unfold T; rw [show Ioc 1 2 = {2} by rfl]; simp [Nat.prime_two]
    have hT2 := T_bound c hc 2 R le_rfl hR
    have hL2' : L < Real.log 2 := by simpa using hLm'
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have e1 : Real.log (Real.log R / Real.log (2 : ℕ)) ≤ Real.log (Real.log R / L) := by
      push_cast
      exact Real.log_le_log (div_pos hlR hlog2) (div_le_div_of_nonneg_left hlR.le hL hL2'.le)
    have e2 : c / Real.log (2 : ℕ) ≤ c / L := by
      push_cast; exact div_le_div_of_nonneg_left hc0 hL hL2'.le
    have hT : T 1 R ≤ Real.log (Real.log R / L) + 3 / 2 + c / L := by
      rw [hsplit, h12]; linarith
    have e3 : L ^ 2 * (c / L) = c * L := by field_simp
    have e4 : c * L ≤ 2 * c * L := by nlinarith
    calc L ^ 2 * T 1 R ≤ L ^ 2 * (Real.log (Real.log R / L) + 3 / 2 + c / L) :=
          mul_le_mul_of_nonneg_left hT hL2.le
      _ ≤ _ := by nlinarith
  · have hT := T_bound c hc m R hm2 hmR
    have hlm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hL2m : L ≤ 2 * Real.log m := by
      have : Real.log (m + 1 : ℕ) ≤ Real.log ((m : ℝ) ^ 2) := by
        apply Real.log_le_log (by positivity)
        have : ((m + 1 : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (by nlinarith : m + 1 ≤ m ^ 2)
        simpa using this
      have h' := hLm'; push_cast at h'
      rw [Real.log_pow] at this; push_cast at this; linarith
    have e1 : Real.log (Real.log R / Real.log m) ≤ Real.log (Real.log R / L) + 1 := by
      have hsplit : Real.log R / Real.log m = (Real.log R / L) * (L / Real.log m) := by
        field_simp
      rw [hsplit, Real.log_mul (div_pos hlR hL).ne' (div_pos hL hlm).ne']
      have := Real.log_le_sub_one_of_pos (div_pos hL hlm)
      have h2 : L / Real.log m ≤ 2 := by rw [div_le_iff₀ hlm]; linarith
      linarith
    have e2 : c / Real.log m ≤ 2 * c / L := by
      rw [div_le_div_iff₀ hlm hL]; nlinarith
    have hT' : T m R ≤ Real.log (Real.log R / L) + 2 + 2 * c / L := by linarith
    have e3 : L ^ 2 * (2 * c / L) = 2 * c * L := by field_simp
    calc L ^ 2 * T m R ≤ L ^ 2 * (Real.log (Real.log R / L) + 2 + 2 * c / L) :=
          mul_le_mul_of_nonneg_left hT' hL2.le
      _ = _ := by rw [mul_add, e3]

lemma B_bound (c : ℝ) (hc0 : 0 ≤ c) (hc : ∀ n, 1 ≤ n → S n ≤ Real.log n + c)
    (R r : ℕ) (hR : 2 ≤ R) (hr1 : 1 ≤ r) (hrR : r ≤ R) (a : ℝ) (ha : 0 < a) :
    ∑ p ∈ (Ioc 0 R).filter Nat.Prime, min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / p ≤
      (2 + Real.log a) * Real.log ((R : ℝ) / r) ^ 2 + 3 * c * Real.log ((R : ℝ) / r)
        + Real.log ((R : ℝ) / r) * Real.log R / a := by
  set L := Real.log ((R : ℝ) / r)
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have hlR : 0 < Real.log R := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hr0]; simpa using (by exact_mod_cast hrR))
  have hLR : L ≤ Real.log R := by
    apply Real.log_le_log (div_pos hR0 hr0)
    exact div_le_self hR0.le (by exact_mod_cast hr1)
  rcases hL0.eq_or_lt with hL | hL
  · rw [← hL]
    refine (sum_nonpos fun p hp => ?_).trans (by simp)
    rw [min_eq_right (Real.log_natCast_nonneg p)]; simp
  set m := R / r with hm
  have hm1 : 1 ≤ m := (Nat.one_le_div_iff (by omega)).2 hrR
  have hmR : m ≤ R := Nat.div_le_self R r
  have hmle : (m : ℝ) ≤ R / r := Nat.cast_div_le
  have hmlt : (R : ℝ) / r < (m + 1 : ℕ) := by
    rw [div_lt_iff₀ hr0]
    have : R < (m + 1) * r := by rw [add_mul, one_mul]; exact Nat.lt_div_mul_add (by omega)
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hLm : Real.log m ≤ L := Real.log_le_log hm0 hmle
  have hLm' : L < Real.log (m + 1 : ℕ) := Real.log_lt_log (div_pos hR0 hr0) hmlt
  have h1 := split_bound R m hmR L hL0
  have h2 := T_bound_L c hc0 hc R m hR hm1 hmR L hL hLm hLm'
  have h3 : S m ≤ L + c := (hc m hm1).trans (by linarith)
  have htan : Real.log (Real.log R / L) ≤ (Real.log R / L) / a + Real.log a - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos (div_pos hlR hL) ha)
    rw [Real.log_div (div_pos hlR hL).ne' ha.ne'] at this
    linarith
  have hA : L * S m ≤ L * (L + c) := mul_le_mul_of_nonneg_left h3 hL0
  have hB : L ^ 2 * Real.log (Real.log R / L) ≤ L ^ 2 * ((Real.log R / L) / a + Real.log a - 1) :=
    mul_le_mul_of_nonneg_left htan (sq_nonneg L)
  have e : L ^ 2 * ((Real.log R / L) / a) = L * Real.log R / a := by field_simp
  nlinarith

lemma hfun_prime (k p : ℕ) (hp : p.Prime) : hfun k p = (p : ℝ) / k - 1 := by
  rw [hfun, hp.primeFactors, prod_singleton]

lemma summable_log_div_sq : Summable (fun n : ℕ => Real.log n / (n : ℝ) ^ 2) := by
  have hs : Summable (fun n : ℕ => 2 * (n : ℝ) ^ ((1 : ℝ) / 2 - 2)) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _))
    (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp only [Nat.cast_zero, Real.log_zero, zero_div]; positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have hl : Real.log n ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) :=
    Real.log_le_rpow_div hn.le (by norm_num)
  rw [Real.rpow_sub hn, Real.rpow_two]
  calc Real.log n / (n : ℝ) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2)) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by ring

lemma prime_term (k p : ℕ) (hk : 1 ≤ k) (hp : 2 * k < p) :
    Real.log p / ((p : ℝ) / k - 1) ≤
      k * (Real.log p / p) + 2 * (k : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hp' : 2 * (k : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpk : (0 : ℝ) < p - k := by linarith
  have hl := Real.log_natCast_nonneg p
  have e : Real.log p / ((p : ℝ) / k - 1) = Real.log p * (k / (p - k)) := by
    field_simp
  have h : (k : ℝ) / (p - k) ≤ k / p + 2 * k ^ 2 / p ^ 2 := by
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hpk (by positivity)]
    have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) hp0.le) (by linarith : (0 : ℝ) ≤ p - 2 * k)
    nlinarith [this]
  rw [e]
  calc Real.log p * (k / (p - k)) ≤ Real.log p * (k / p + 2 * k ^ 2 / p ^ 2) :=
        mul_le_mul_of_nonneg_left h hl
    _ = _ := by ring

lemma Mk_bound (k : ℕ) (hk : 1 ≤ k) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ D N : ℕ, 2 * k ≤ D → 1 ≤ N →
    ∑ p ∈ (Ioc D N).filter Nat.Prime, Real.log p / hfun k p ≤ k * Real.log N + Ck := by
  set T2 := ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2
  have hT2 : 0 ≤ T2 := tsum_nonneg fun n => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _)
  refine ⟨k * Real.log 4 + 2 * (k : ℝ) ^ 2 * T2, by positivity, fun D N hD hN => ?_⟩
  have h1 : ∑ p ∈ (Ioc D N).filter Nat.Prime, Real.log p / hfun k p ≤
      ∑ p ∈ (Ioc D N).filter Nat.Prime,
        (k * (Real.log p / p) + 2 * (k : ℝ) ^ 2 * (Real.log p / (p : ℝ) ^ 2)) := by
    refine sum_le_sum fun p hp => ?_
    simp only [mem_filter, mem_Ioc] at hp
    rw [hfun_prime k p hp.2]
    exact prime_term k p hk (by omega)
  have h2 : ∑ p ∈ (Ioc D N).filter Nat.Prime, Real.log p / p ≤ S N := by
    rw [S, ← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le D)))
      fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)
  have h3 : ∑ p ∈ (Ioc D N).filter Nat.Prime, Real.log p / (p : ℝ) ^ 2 ≤ T2 :=
    summable_log_div_sq.sum_le_tsum _ fun n _ => div_nonneg (Real.log_natCast_nonneg n) (sq_nonneg _)
  have h4 := mertens N hN
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have := mul_le_mul_of_nonneg_left (h2.trans h4) hk0
  have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) ^ 2)
  linarith

lemma mem_Dset {D R r : ℕ} :
    r ∈ Dset D R ↔ (1 ≤ r ∧ r ≤ R) ∧ Squarefree r ∧ ∀ p ∈ r.primeFactors, D < p := by
  simp only [Dset, mem_filter, mem_Icc]

lemma hfun_prime_pos (k p : ℕ) (hk : 1 ≤ k) (hp : p.Prime) (hkp : k < p) : 0 < hfun k p := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [hfun_prime k p hp, sub_pos, lt_div_iff₀ hk0, one_mul]
  exact_mod_cast hkp

lemma hfun_pos (k D R r : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hr : r ∈ Dset D R) : 0 < hfun k r := by
  unfold hfun
  refine prod_pos fun p hp => ?_
  have h1 := (mem_Dset.1 hr).2.2 p hp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [sub_pos, lt_div_iff₀ hk0, one_mul]
  exact_mod_cast (by omega : k < p)

lemma hfun_mul (k a b : ℕ) (h : Nat.Coprime a b) : hfun k (a * b) = hfun k a * hfun k b := by
  unfold hfun
  rw [Nat.Coprime.primeFactors_mul h, prod_union h.disjoint_primeFactors]

lemma log_eq_sum (r : ℕ) (hr : Squarefree r) : Real.log r = ∑ p ∈ r.primeFactors, Real.log p := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hr]
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma div_mem_Dset {D R r p : ℕ} (hr : r ∈ Dset D R) (hp : p ∈ r.primeFactors) :
    r / p ∈ Dset D R ∧ Nat.Coprime p (r / p) ∧ p * (r / p) = r := by
  obtain ⟨⟨h1, h2⟩, hsq, hpf⟩ := mem_Dset.1 hr
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpr := Nat.dvd_of_mem_primeFactors hp
  have hmul : p * (r / p) = r := Nat.mul_div_cancel' hpr
  have hdvd : r / p ∣ r := Nat.div_dvd_of_dvd hpr
  have hpos : 0 < r / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpr) hpp.pos
  refine ⟨mem_Dset.2 ⟨⟨hpos, (Nat.div_le_self r p).trans h2⟩, hsq.squarefree_of_dvd hdvd,
    fun q hq => hpf q (Nat.primeFactors_mono hdvd (by omega) hq)⟩, ?_, hmul⟩
  rw [Nat.Prime.coprime_iff_not_dvd hpp]
  intro hd
  have : p * p ∣ r := by
    calc p * p ∣ p * (r / p) := Nat.mul_dvd_mul_left p hd
      _ = r := hmul
  have := hsq p this
  exact hpp.one_lt.ne' (Nat.isUnit_iff.1 this)

noncomputable def Mk (k D N : ℕ) : ℝ := ∑ p ∈ (Ioc D N).filter Nat.Prime, Real.log p / hfun k p

lemma L_nonneg {R r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R) : 0 ≤ Real.log ((R : ℝ) / r) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  exact Real.log_nonneg (by rw [le_div_iff₀ hr0, one_mul]; exact_mod_cast hrR)

lemma recursion (k D R : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 1 ≤ R) (Ck : ℝ)
    (hM : ∀ N, 1 ≤ N → Mk k D N ≤ k * Real.log N + Ck) :
    Real.log R * Gsum k D R 1 - Gsum k D R 2 ≤ k * Gsum k D R 2 + Ck * Gsum k D R 1 := by
  have hR0 : (0 : ℝ) < R := by exact_mod_cast hR
  -- step A
  have hA : Real.log R * Gsum k D R 1 - Gsum k D R 2 =
      ∑ r ∈ Dset D R, ∑ p ∈ r.primeFactors,
        Real.log ((R : ℝ) / r) * Real.log p / hfun k r := by
    unfold Gsum
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun r hr => ?_
    obtain ⟨⟨h1, _⟩, hsq, _⟩ := mem_Dset.1 hr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast h1
    rw [← sum_div, ← mul_sum, ← log_eq_sum r hsq]
    have : Real.log r = Real.log R - Real.log ((R : ℝ) / r) := by
      rw [Real.log_div hR0.ne' hr0.ne']; ring
    rw [this]; ring
  -- step B
  have hB : ∑ r ∈ Dset D R, ∑ p ∈ r.primeFactors,
        Real.log ((R : ℝ) / r) * Real.log p / hfun k r ≤
      ∑ r ∈ Dset D R, ∑ p ∈ (Ioc D (R / r)).filter Nat.Prime,
        Real.log ((R : ℝ) / r) * (Real.log p / hfun k p) / hfun k r := by
    rw [sum_sigma', sum_sigma']
    set s := (Dset D R).sigma fun r => r.primeFactors
    set t := (Dset D R).sigma fun r => (Ioc D (R / r)).filter Nat.Prime
    set g : (Σ _ : ℕ, ℕ) → ℝ := fun y =>
      Real.log ((R : ℝ) / y.1) * (Real.log y.2 / hfun k y.2) / hfun k y.1
    set e : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 / x.2, x.2⟩
    have hinj : Set.InjOn e s := by
      rintro ⟨r, p⟩ hx ⟨r', p'⟩ hx' h
      simp only [s, coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hx'
      simp only [e, Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨h1, rfl⟩ := h
      simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      rw [← (div_mem_Dset hx.1 hx.2).2.2, ← (div_mem_Dset hx'.1 hx'.2).2.2, h1]
    calc ∑ x ∈ s, Real.log ((R : ℝ) / x.1) * Real.log x.2 / hfun k x.1
        ≤ ∑ x ∈ s, g (e x) := by
          refine sum_le_sum fun x hx => ?_
          obtain ⟨r, p⟩ := x
          simp only [s, mem_sigma] at hx
          obtain ⟨hr', hcop, hmul⟩ := div_mem_Dset hx.1 hx.2
          obtain ⟨⟨h1, h2⟩, _, hpf⟩ := mem_Dset.1 hx.1
          obtain ⟨⟨h1', _⟩, _, _⟩ := mem_Dset.1 hr'
          have hpp := Nat.prime_of_mem_primeFactors hx.2
          have hDp := hpf p hx.2
          have hhp := hfun_prime_pos k p hk hpp (by omega)
          have hhr' := hfun_pos k D R (r / p) hk hD hr'
          have hhr : hfun k r = hfun k p * hfun k (r / p) := by
            conv_lhs => rw [← hmul]
            exact hfun_mul k p (r / p) hcop
          have hL : Real.log ((R : ℝ) / r) ≤ Real.log ((R : ℝ) / ((r / p : ℕ) : ℝ)) := by
            have hr0 : (0 : ℝ) < ((r / p : ℕ) : ℝ) := by exact_mod_cast h1'
            apply Real.log_le_log (div_pos hR0 (by exact_mod_cast h1))
            exact div_le_div_of_nonneg_left hR0.le hr0 (by exact_mod_cast Nat.div_le_self r p)
          have hL0 := L_nonneg h1 h2
          have hlp := Real.log_natCast_nonneg p
          simp only [g, e]
          rw [hhr]
          calc Real.log ((R : ℝ) / r) * Real.log p / (hfun k p * hfun k (r / p))
              = Real.log ((R : ℝ) / r) * (Real.log p / hfun k p) / hfun k (r / p) := by
                field_simp
            _ ≤ _ := by
              refine div_le_div_of_nonneg_right ?_ hhr'.le
              exact mul_le_mul_of_nonneg_right hL (div_nonneg hlp hhp.le)
      _ = ∑ y ∈ s.image e, g y := (sum_image hinj).symm
      _ ≤ ∑ y ∈ t, g y := by
          refine sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro y hy
            rw [mem_image] at hy
            obtain ⟨⟨r, p⟩, hx, rfl⟩ := hy
            simp only [s, mem_sigma] at hx
            obtain ⟨hr', _, hmul⟩ := div_mem_Dset hx.1 hx.2
            obtain ⟨⟨h1', _⟩, _, _⟩ := mem_Dset.1 hr'
            obtain ⟨⟨_, h2⟩, _, hpf⟩ := mem_Dset.1 hx.1
            simp only [t, e, mem_sigma, mem_filter, mem_Ioc]
            refine ⟨hr', ⟨hpf p hx.2, ?_⟩, Nat.prime_of_mem_primeFactors hx.2⟩
            rw [Nat.le_div_iff_mul_le h1', hmul]
            exact h2
          · intro y hy _
            obtain ⟨r, p⟩ := y
            simp only [t, mem_sigma, mem_filter, mem_Ioc] at hy
            obtain ⟨⟨h1, h2⟩, _, _⟩ := mem_Dset.1 hy.1
            have hhp := hfun_prime_pos k p hk hy.2.2 (by omega)
            have hhr := hfun_pos k D R r hk hD hy.1
            simp only [g]
            exact div_nonneg (mul_nonneg (L_nonneg h1 h2)
              (div_nonneg (Real.log_natCast_nonneg p) hhp.le)) hhr.le
  -- step C
  have hC : ∑ r ∈ Dset D R, ∑ p ∈ (Ioc D (R / r)).filter Nat.Prime,
        Real.log ((R : ℝ) / r) * (Real.log p / hfun k p) / hfun k r ≤
      k * Gsum k D R 2 + Ck * Gsum k D R 1 := by
    unfold Gsum
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨⟨h1, h2⟩, _, _⟩ := mem_Dset.1 hr
    have hhr := hfun_pos k D R r hk hD hr
    have hL0 := L_nonneg h1 h2
    have e1 : ∑ p ∈ (Ioc D (R / r)).filter Nat.Prime,
        Real.log ((R : ℝ) / r) * (Real.log p / hfun k p) / hfun k r =
        (Real.log ((R : ℝ) / r) / hfun k r) * Mk k D (R / r) := by
      rw [Mk, mul_sum]
      refine sum_congr rfl fun p _ => ?_
      ring
    have hN : 1 ≤ R / r := (Nat.one_le_div_iff (by omega)).2 h2
    have hlogN : Real.log ((R / r : ℕ) : ℝ) ≤ Real.log ((R : ℝ) / r) := by
      apply Real.log_le_log (by exact_mod_cast hN) Nat.cast_div_le
    have hMk : Mk k D (R / r) ≤ k * Real.log ((R : ℝ) / r) + Ck := by
      have := hM (R / r) hN
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    rw [e1]
    calc Real.log ((R : ℝ) / r) / hfun k r * Mk k D (R / r)
        ≤ Real.log ((R : ℝ) / r) / hfun k r * (k * Real.log ((R : ℝ) / r) + Ck) :=
          mul_le_mul_of_nonneg_left hMk (div_nonneg hL0 hhr.le)
      _ = _ := by ring
  rw [hA]
  exact hB.trans hC

lemma Gsum_nonneg (k D R j : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) : 0 ≤ Gsum k D R j := by
  unfold Gsum
  refine sum_nonneg fun r hr => ?_
  obtain ⟨⟨h1, h2⟩, _, _⟩ := mem_Dset.1 hr
  exact div_nonneg (pow_nonneg (L_nonneg h1 h2) j) (hfun_pos k D R r hk hD hr).le

theorem analyticBound : AnalyticBound := by
  intro k hk
  obtain ⟨Ck, hCk0, hM⟩ := Mk_bound k hk
  set c := Real.log 4 with hcdef
  have hc0 : 0 ≤ c := Real.log_nonneg (by norm_num)
  have hc : ∀ n, 1 ≤ n → S n ≤ Real.log n + c := mertens
  set a : ℝ := k + 1 with hadef
  have ha : 0 < a := by positivity
  refine ⟨⌈Real.exp (2 * Ck + 6 * c * a)⌉₊ + 2, fun D R hD hR => ?_⟩
  have hR2 : 2 ≤ R := by omega
  have hlogR : 2 * Ck + 6 * c * a ≤ Real.log R := by
    have h : Real.exp (2 * Ck + 6 * c * a) ≤ R :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (2 * Ck + 6 * c * a)⌉₊ ≤ R))
    have := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at this
  have hrec := recursion k D R hk hD (by omega) Ck (fun N hN => hM D N hD hN)
  have hG1 := Gsum_nonneg k D R 1 hk hD
  have hG2 := Gsum_nonneg k D R 2 hk hD
  -- step 1
  have h1 : ∑ p ∈ (Ioc D R).filter Nat.Prime, Qsum k D R p / p ≤
      ∑ r ∈ Dset D R, (1 / hfun k r) * ∑ p ∈ (Ioc 0 R).filter Nat.Prime,
        min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / p := by
    have hnn : ∀ r ∈ Dset D R, ∀ p : ℕ,
        0 ≤ min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / hfun k r / p := fun r hr p =>
      div_nonneg (div_nonneg (sq_nonneg _) (hfun_pos k D R r hk hD hr).le) (Nat.cast_nonneg _)
    calc ∑ p ∈ (Ioc D R).filter Nat.Prime, Qsum k D R p / p
        = ∑ p ∈ (Ioc D R).filter Nat.Prime, ∑ r ∈ (Dset D R).filter (fun r => ¬ p ∣ r),
            min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / hfun k r / p := by
          unfold Qsum; simp_rw [sum_div]
      _ ≤ ∑ p ∈ (Ioc D R).filter Nat.Prime, ∑ r ∈ Dset D R,
            min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / hfun k r / p :=
          sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun r hr _ => hnn r hr p
      _ = ∑ r ∈ Dset D R, ∑ p ∈ (Ioc D R).filter Nat.Prime,
            min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / hfun k r / p := sum_comm
      _ ≤ ∑ r ∈ Dset D R, ∑ p ∈ (Ioc 0 R).filter Nat.Prime,
            min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / hfun k r / p :=
          sum_le_sum fun r hr => sum_le_sum_of_subset_of_nonneg
            (filter_subset_filter _ (Ioc_subset_Ioc_left (Nat.zero_le D))) fun p _ _ => hnn r hr p
      _ = _ := by
          refine sum_congr rfl fun r _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun p _ => ?_
          ring
  -- steps 2, 3
  have h2 : ∑ r ∈ Dset D R, (1 / hfun k r) * ∑ p ∈ (Ioc 0 R).filter Nat.Prime,
        min (Real.log p) (Real.log ((R : ℝ) / r)) ^ 2 / p ≤
      ∑ r ∈ Dset D R, (1 / hfun k r) * ((2 + Real.log a) * Real.log ((R : ℝ) / r) ^ 2
        + 3 * c * Real.log ((R : ℝ) / r) + Real.log ((R : ℝ) / r) * Real.log R / a) := by
    refine sum_le_sum fun r hr => ?_
    obtain ⟨⟨hr1, hrR⟩, _, _⟩ := mem_Dset.1 hr
    exact mul_le_mul_of_nonneg_left (B_bound c hc0 hc R r hR2 hr1 hrR a ha)
      (div_nonneg zero_le_one (hfun_pos k D R r hk hD hr).le)
  have h3 : ∑ r ∈ Dset D R, (1 / hfun k r) * ((2 + Real.log a) * Real.log ((R : ℝ) / r) ^ 2
        + 3 * c * Real.log ((R : ℝ) / r) + Real.log ((R : ℝ) / r) * Real.log R / a) =
      (2 + Real.log a) * Gsum k D R 2 + 3 * c * Gsum k D R 1 + Real.log R / a * Gsum k D R 1 := by
    unfold Gsum
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    ring
  -- step 6
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hca : 0 ≤ 6 * c * a := by positivity
  have e1 : Ck * Gsum k D R 1 ≤ (Real.log R / 2) * Gsum k D R 1 :=
    mul_le_mul_of_nonneg_right (by linarith) hG1
  have e2 : Real.log R * Gsum k D R 1 ≤ 2 * a * Gsum k D R 2 := by
    rw [hadef]; linarith
  have e3 : 6 * c * a * Gsum k D R 1 ≤ Real.log R * Gsum k D R 1 :=
    mul_le_mul_of_nonneg_right (by linarith) hG1
  have e4 : 3 * c * Gsum k D R 1 ≤ Gsum k D R 2 := by
    have : 3 * c * Gsum k D R 1 * (2 * a) ≤ Gsum k D R 2 * (2 * a) := by linarith
    exact le_of_mul_le_mul_right this (by positivity)
  have e5 : Real.log R / a * Gsum k D R 1 ≤ 2 * Gsum k D R 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha]; linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by rw [hadef]; linarith)
  have e6 : 0 ≤ Real.log a * Gsum k D R 2 := mul_nonneg hla hG2
  linarith

end E964.Analytic

namespace E964.Sieve

open Finset

/-- A finset of positive naturals of size `n` has sum at least `n(n+1)/2`. -/
lemma card_mul_le_two_sum (S : Finset ℕ) (hS : ∀ x ∈ S, 1 ≤ x) :
    S.card * (S.card + 1) ≤ 2 * ∑ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have h1 : ∀ x ∈ s, 1 ≤ x := fun x hx => hS x (mem_insert_of_mem hx)
    have ha1 : 1 ≤ a := hS a (mem_insert_self a s)
    have hsub : s ⊆ Ioo 0 a := fun x hx => mem_Ioo.2 ⟨h1 x hx, hlt x hx⟩
    have hc : s.card ≤ a - 0 - 1 := (card_le_card hsub).trans (Nat.card_Ioo 0 a).le
    rw [card_insert_of_notMem has, sum_insert has]
    have := ih h1
    have hc' : s.card + 1 ≤ a := by omega
    have e : (s.card + 1) * (s.card + 1 + 1) = s.card * (s.card + 1) + 2 * (s.card + 1) := by ring
    omega

lemma pigeon {k : ℕ} (f : Fin k → ℕ) (hf : ∀ i, 1 ≤ f i) (hsum : 2 * ∑ i, f i < k * (k + 1)) :
    ∃ i j : Fin k, i < j ∧ f i = f j := by
  by_contra hne
  push Not at hne
  have hinj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hne i j h)
    · exact h
    · exact absurd hij.symm (hne j i h)
  have h1 := card_mul_le_two_sum (univ.image f) (by simpa using hf)
  rw [card_image_of_injective _ hinj, sum_image (fun x _ y _ h => hinj h)] at h1
  simp at h1
  omega

/-- Counting solutions of `q ∣ a t + b` in `(X, 2X]`. -/
lemma count_dvd (X q a b : ℕ) (hcop : Nat.Coprime q a) :
    ((Ioc X (2 * X)).filter (fun t => q ∣ a * t + b)).card ≤ X / q + 1 := by
  set S := (Ioc X (2 * X)).filter (fun t => q ∣ a * t + b)
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  set t0 := S.min' h
  have ht0 : t0 ∈ S := min'_mem S h
  have hS : ∀ t ∈ S, t0 ≤ t ∧ X < t ∧ t ≤ 2 * X ∧ q ∣ a * t + b := by
    intro t ht
    have := mem_filter.1 ht
    exact ⟨min'_le S t ht, (mem_Ioc.1 this.1).1, (mem_Ioc.1 this.1).2, this.2⟩
  have hdiv : ∀ t ∈ S, q ∣ t - t0 := by
    intro t ht
    obtain ⟨h1, -, -, h4⟩ := hS t ht
    obtain ⟨-, -, -, h5⟩ := hS t0 ht0
    have := Nat.dvd_sub h4 h5
    have e : a * t + b - (a * t0 + b) = a * (t - t0) := by
      rw [Nat.add_sub_add_right, Nat.mul_sub]
    rw [e] at this
    exact hcop.dvd_of_dvd_mul_left this
  have hcard : S.card ≤ (range (X / q + 1)).card := by
    apply card_le_card_of_injOn (fun t => (t - t0) / q)
    · intro t ht
      obtain ⟨h1, h2, h3, -⟩ := hS t ht
      obtain ⟨-, h2', -, -⟩ := hS t0 ht0
      simp only [coe_range, Set.mem_Iio]
      have : t - t0 ≤ X := by omega
      exact Nat.lt_succ_of_le (Nat.div_le_div_right this)
    · intro t ht t' ht' he
      simp only at he
      have e1 := Nat.div_mul_cancel (hdiv t ht)
      have e2 := Nat.div_mul_cancel (hdiv t' ht')
      have := (hS t ht).1
      have := (hS t' ht').1
      rw [he] at e1
      omega
  simpa using hcard

/-- Telescoping bound for `∑ 1/n²`. -/
lemma sum_inv_sq_le (D M : ℕ) (hD : 1 ≤ D) :
    ∑ n ∈ Ioc D M, 1 / (n : ℝ) ^ 2 ≤ 1 / (D : ℝ) := by
  rcases le_or_gt D M with h | h
  · suffices ∑ n ∈ Ioc D M, 1 / (n : ℝ) ^ 2 ≤ 1 / (D : ℝ) - 1 / (M : ℝ) by
      have : (0:ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
    induction M, h using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [sum_Ioc_succ_top hM]
      have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hD.trans hM
      have key : 1 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / M - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast at key ⊢
      linarith
  · rw [Ioc_eq_empty (by omega)]; simp

lemma omega_le (m D R E : ℕ) (hR : 2 ≤ R) (hm : m ≤ R ^ E) (hm0 : 0 < m)
    (hD : ∀ p ∈ m.primeFactors, D < p) :
    m.primeFactors.card ≤ (((Ioc D R).filter Nat.Prime).filter (fun p => p ∣ m)).card + E := by
  rw [← card_filter_add_card_filter_not (fun p => p ≤ R)]
  apply add_le_add
  · apply card_le_card
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
    have hpf := Nat.mem_primeFactors.1 hp1
    exact mem_filter.2 ⟨mem_filter.2 ⟨mem_Ioc.2 ⟨hD p hp1, hp2⟩, hpf.1⟩, hpf.2.1⟩
  · set S := m.primeFactors.filter (fun p => ¬ p ≤ R)
    have h1 : R ^ S.card ≤ ∏ p ∈ S, p :=
      pow_card_le_prod S (fun p => p) R (fun p hp => by
        have := (mem_filter.1 hp).2; omega)
    have h2 : ∏ p ∈ S, p ∣ m :=
      (prod_dvd_prod_of_subset S m.primeFactors (fun p => p) (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd m)
    have h3 := Nat.le_of_dvd hm0 h2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 (h1.trans (h3.trans hm))

lemma sqfree_of (m D P : ℕ) (hm0 : 0 < m) (hmP : m < P * P)
    (hsmall : ∀ p, p.Prime → p ≤ D → ¬ p ∣ m)
    (hno : ∀ p, p.Prime → D < p → p ≤ P → ¬ p ^ 2 ∣ m) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpm : p ∣ m := (Dvd.intro p rfl).trans hpp
  have hDp : D < p := by
    by_contra h
    exact hsmall p hp (by omega) hpm
  have hpP : p ≤ P := by
    by_contra h
    have h1 := Nat.le_of_dvd hm0 hpp
    have : P * P < p * p := Nat.mul_lt_mul'' (by omega) (by omega)
    omega
  exact hno p hp hDp hpP (by rw [pow_two]; exact hpp)

/-- The test function. -/
noncomputable def gfun {k : ℕ} (a b : Fin k → ℕ) (D R Z P B t : ℕ) : ℝ :=
  (B : ℝ) - ∑ l, ((((Ioc D R).filter Nat.Prime).filter (fun p => p ∣ a l * t + b l)).card : ℝ)
    - B * ∑ l, ((((Ioc D Z).filter Nat.Prime).filter (fun p => p ^ 2 ∣ a l * t + b l)).card : ℝ)
    - B * ∑ l, ((((Ioc Z P).filter Nat.Prime).filter (fun p => p ^ 2 ∣ a l * t + b l)).card : ℝ)

lemma nat_of_pos (B n s1 s2 : ℕ) (h : 0 < (B : ℝ) - n - B * s1 - B * s2) :
    n < B ∧ s1 = 0 ∧ s2 = 0 := by
  have h' : n + B * s1 + B * s2 < B := by
    have : ((n + B * s1 + B * s2 : ℕ) : ℝ) < B := by push_cast; linarith
    exact_mod_cast this
  refine ⟨by omega, ?_, ?_⟩
  · by_contra hs
    have : B ≤ B * s1 := Nat.le_mul_of_pos_right B (by omega)
    omega
  · by_contra hs
    have : B ≤ B * s2 := Nat.le_mul_of_pos_right B (by omega)
    omega

lemma conclude {k : ℕ} (a b : Fin k → ℕ) (D R Z P E B t : ℕ)
    (hR : 2 ≤ R) (hmE : ∀ l, a l * t + b l ≤ R ^ E) (hmP : R ^ E < P * P)
    (hpos : ∀ l, 2 ≤ a l * t + b l)
    (hsmall : ∀ l p, p.Prime → p ≤ D → ¬ p ∣ a l * t + b l)
    (hg : 0 < gfun a b D R Z P B t)
    (hB : 2 * (B + E * k) ≤ k * (k + 1)) :
    ∃ i j : Fin k, i < j ∧
      Squarefree (a i * t + b i) ∧ Squarefree (a j * t + b j) ∧
      (a i * t + b i).primeFactors.card = (a j * t + b j).primeFactors.card := by
  unfold gfun at hg
  simp only [← Nat.cast_sum] at hg
  obtain ⟨hn, hs1, hs2⟩ := nat_of_pos _ _ _ _ hg
  rw [sum_eq_zero_iff] at hs1 hs2
  have hsq : ∀ l, Squarefree (a l * t + b l) := by
    intro l
    apply sqfree_of _ D P (by have := hpos l; omega) (lt_of_le_of_lt (hmE l) hmP) (hsmall l)
    intro p hp hDp hpP hdvd
    rcases le_or_gt p Z with hZ | hZ
    · have := hs1 l (mem_univ _)
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_filter.2 ⟨mem_Ioc.2 ⟨hDp, hZ⟩, hp⟩) hdvd
    · have := hs2 l (mem_univ _)
      rw [card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_filter.2 ⟨mem_Ioc.2 ⟨hZ, hpP⟩, hp⟩) hdvd
  have hom : ∀ l, (a l * t + b l).primeFactors.card ≤
      (((Ioc D R).filter Nat.Prime).filter (fun p => p ∣ a l * t + b l)).card + E := by
    intro l
    apply omega_le _ D R E hR (hmE l) (by have := hpos l; omega)
    intro p hp
    have hpf := Nat.mem_primeFactors.1 hp
    by_contra h
    exact hsmall l p hpf.1 (by omega) hpf.2.1
  have hom1 : ∀ l, 1 ≤ (a l * t + b l).primeFactors.card := by
    intro l
    apply card_pos.2
    exact Nat.nonempty_primeFactors.2 (by have := hpos l; omega)
  obtain ⟨i, j, hij, he⟩ := pigeon (fun l => (a l * t + b l).primeFactors.card) hom1 (by
    have h1 : ∑ l, (a l * t + b l).primeFactors.card ≤ ∑ l : Fin k,
        ((((Ioc D R).filter Nat.Prime).filter (fun p => p ∣ a l * t + b l)).card + E) :=
      sum_le_sum (fun l _ => hom l)
    rw [sum_add_distrib] at h1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith)
  exact ⟨i, j, hij, hsq i, hsq j, he⟩

lemma hfun_pos (k D R r : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hr : r ∈ Dset D R) :
    0 < hfun k r := by
  unfold hfun
  apply prod_pos
  intro p hp
  have hpD : D < p := (mem_filter.1 hr).2.2 p hp
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : (2 * k : ℝ) < p := by exact_mod_cast (show 2 * k < p by omega)
  rw [sub_pos, one_lt_div hk']
  linarith

lemma psi_ge_one (k D R : ℕ) (hk : 1 ≤ k) (hD : 2 * k ≤ D) (hR : 2 ≤ R) :
    1 ≤ Gsum k D R 2 / Real.log R ^ 2 := by
  have hlog : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
  rw [le_div_iff₀ (by positivity), one_mul]
  have h1 : (1:ℕ) ∈ Dset D R := by
    unfold Dset
    simp only [mem_filter, mem_Icc, Nat.primeFactors_one, notMem_empty, IsEmpty.forall_iff,
      implies_true, and_true, squarefree_one]
    omega
  unfold Gsum
  have := single_le_sum (f := fun r : ℕ => Real.log ((R : ℝ) / (r : ℝ)) ^ 2 / hfun k r)
    (fun r hr => div_nonneg (sq_nonneg _) (hfun_pos k D R r hk hD hr).le) h1
  simpa [hfun] using this

lemma log_bound (k : ℕ) : Real.log (k + 1) ≤ 3 + (k + 1) / 32 := by
  have hx : (0:ℝ) < (k + 1) / 32 := by positivity
  have h1 := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div (by positivity) (by norm_num)] at h1
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

lemma coef_ge (k B : ℕ) (hk : 1000 ≤ k) (hB : k * (k - 201) ≤ 2 * B + 1) :
    1 ≤ (B : ℝ) / 2 - k * (7 + 3 * Real.log (k + 1)) := by
  have hB' : (k : ℝ) * (k - 201) ≤ 2 * B + 1 := by
    have : ((k * (k - 201) : ℕ) : ℝ) ≤ ((2 * B + 1 : ℕ) : ℝ) := by exact_mod_cast hB
    push_cast [Nat.cast_sub (show 201 ≤ k by omega)] at this
    exact this
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have hl := log_bound k
  have : (k : ℝ) * Real.log (k + 1) ≤ k * (3 + (k + 1) / 32) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have hq : (1000:ℝ) * 2877 ≤ k * (5 * k - 2123) :=
    mul_le_mul hk' (by linarith) (by norm_num) (by positivity)
  linarith

lemma swap_sum {ι : Type*} [Fintype ι] (I Ps : Finset ℕ) (w : ℕ → ℝ) (Q : ι → ℕ → ℕ → Prop)
    [∀ l p t, Decidable (Q l p t)] :
    ∑ t ∈ I, w t * ∑ l, ((Ps.filter (fun p => Q l p t)).card : ℝ) =
      ∑ l, ∑ p ∈ Ps, ∑ t ∈ I.filter (fun t => Q l p t), w t := by
  simp only [natCast_card_filter, mul_sum, sum_filter, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]

lemma err_lt (R B k : ℕ) (hB : 1 ≤ B) (hk : 1 ≤ k) (hR : 5 * B * k < R) :
    B * R ^ 8 + k * R ^ 9 + B * k * R ^ 38 + B * k * (R ^ 51 * R ^ 6 * (R ^ 40 + 1)) < R ^ 100 := by
  have hR1 : 1 ≤ R := by nlinarith
  have hBk : B ≤ B * k := Nat.le_mul_of_pos_right B hk
  have hkB : k ≤ B * k := Nat.le_mul_of_pos_left k hB
  have p8 : R ^ 8 ≤ R ^ 97 := Nat.pow_le_pow_right hR1 (by norm_num)
  have p9 : R ^ 9 ≤ R ^ 97 := Nat.pow_le_pow_right hR1 (by norm_num)
  have p38 : R ^ 38 ≤ R ^ 97 := Nat.pow_le_pow_right hR1 (by norm_num)
  have p57 : R ^ 57 ≤ R ^ 97 := Nat.pow_le_pow_right hR1 (by norm_num)
  have e : R ^ 51 * R ^ 6 * (R ^ 40 + 1) = R ^ 97 + R ^ 57 := by ring
  rw [e]
  have h1 : B * R ^ 8 ≤ B * k * R ^ 97 := Nat.mul_le_mul hBk p8
  have h2 : k * R ^ 9 ≤ B * k * R ^ 97 := Nat.mul_le_mul hkB p9
  have h3 : B * k * R ^ 38 ≤ B * k * R ^ 97 := Nat.mul_le_mul le_rfl p38
  have h4 : B * k * (R ^ 97 + R ^ 57) ≤ 2 * (B * k * R ^ 97) := by
    have := Nat.mul_le_mul (le_refl (B * k)) p57
    rw [mul_add]; omega
  have h5 : 5 * B * k * R ^ 97 < R ^ 3 * R ^ 97 := by
    have : 5 * B * k < R ^ 3 := lt_of_lt_of_le hR (by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num))
    exact Nat.mul_lt_mul_of_pos_right this (by positivity)
  have e2 : R ^ 3 * R ^ 97 = R ^ 100 := by ring
  have e3 : 5 * B * k * R ^ 97 = 5 * (B * k * R ^ 97) := by ring
  omega

lemma exists_good {k : ℕ} (a b : Fin k → ℕ) (D : ℕ) (hk : 1000 ≤ k) (hF : FormsOK a b D)
    (hW : WeightBounds) (R0 : ℕ)
    (hR0 : ∀ D R : ℕ, 2 * k ≤ D → R0 ≤ R →
      ∑ p ∈ (Finset.Ioc D R).filter Nat.Prime, Qsum k D R p / p
        ≤ (7 + 3 * Real.log (k + 1)) * Gsum k D R 2)
    (B : ℕ) (hB : k * (k - 201) ≤ 2 * B + 1) (hB1 : 1 ≤ B)
    (R : ℕ) (hR : 2 ≤ R) (hRR0 : R0 ≤ R) (hRB : 5 * B * k < R) (hRD : D ≤ R) :
    ∃ t ∈ Ioc (R ^ 100) (2 * R ^ 100), 0 < gfun a b D R (R ^ 30) (R ^ 51) B t := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hD, -, -, hpa, -⟩ := id hF
  have hX : 1 ≤ R ^ 100 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hwt, hsum, hp1, hp2⟩ := hW k a b D hk1 hF (R ^ 100) R hX hR
  set X := R ^ 100 with hXdef
  set I := Ioc X (2 * X) with hI
  set w := wt a b D R with hw
  set PR := (Ioc D R).filter Nat.Prime with hPR
  set PZ := (Ioc D (R ^ 30)).filter Nat.Prime with hPZ
  set PL := (Ioc (R ^ 30) (R ^ 51)).filter Nat.Prime with hPL
  set G := Gsum k D R 2 with hG
  set L := Real.log R ^ 2 with hL
  set c := 7 + 3 * Real.log (k + 1) with hc
  have hLpos : 0 < L := by
    have : 0 < Real.log R := Real.log_pos (by exact_mod_cast (show 1 < R by omega))
    positivity
  have hΨ : 1 ≤ G / L := psi_ge_one k D R hk1 hD hR
  set y := (X : ℝ) * (G / L) with hy
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hyX : (X : ℝ) ≤ y := le_mul_of_one_le_right (by linarith) hΨ
  have hy0 : 0 ≤ y := by linarith
  -- (a)
  have hA : y - (R : ℝ) ^ 8 ≤ ∑ t ∈ I, w t := by
    have := hsum; rw [mul_div_assoc] at this; exact this
  -- (b)
  have hN : ∑ l, ∑ p ∈ PR, ∑ t ∈ I.filter (fun t => p ∣ a l * t + b l), w t
      ≤ k * (c * y + (R : ℝ) ^ 9) := by
    have h1 : ∀ l : Fin k, ∑ p ∈ PR, ∑ t ∈ I.filter (fun t => p ∣ a l * t + b l), w t
        ≤ c * y + (R : ℝ) ^ 9 := by
      intro l
      have h2 : ∑ p ∈ PR, ∑ t ∈ I.filter (fun t => p ∣ a l * t + b l), w t
          ≤ ∑ p ∈ PR, ((X : ℝ) * (Qsum k D R p / p) / L + (R : ℝ) ^ 8) :=
        sum_le_sum (fun p hp => hp1 l p (mem_filter.1 hp).2 (mem_Ioc.1 (mem_filter.1 hp).1).1)
      have h3 : ∑ p ∈ PR, ((X : ℝ) * (Qsum k D R p / p) / L + (R : ℝ) ^ 8)
          = (X : ℝ) / L * ∑ p ∈ PR, Qsum k D R p / p + PR.card * (R : ℝ) ^ 8 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun p _ => by ring
      have h4 : (X : ℝ) / L * ∑ p ∈ PR, Qsum k D R p / p ≤ (X : ℝ) / L * (c * G) :=
        mul_le_mul_of_nonneg_left (hR0 D R hD hRR0) (by positivity)
      have h5 : (PR.card : ℝ) ≤ R := by
        have : PR.card ≤ R := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
        exact_mod_cast this
      have h6 : (PR.card : ℝ) * (R : ℝ) ^ 8 ≤ (R : ℝ) * (R : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
      have e : (X : ℝ) / L * (c * G) = c * y := by rw [hy]; ring
      have e2 : (R : ℝ) * (R : ℝ) ^ 8 = (R : ℝ) ^ 9 := by ring
      linarith
    calc _ ≤ ∑ l : Fin k, (c * y + (R : ℝ) ^ 9) := sum_le_sum (fun l _ => h1 l)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- (c)
  have hS1 : ∑ l, ∑ p ∈ PZ, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
      ≤ k * (y / D + (R : ℝ) ^ 38) := by
    have h1 : ∀ l : Fin k, ∑ p ∈ PZ, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
        ≤ y / D + (R : ℝ) ^ 38 := by
      intro l
      have h2 : ∑ p ∈ PZ, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
          ≤ ∑ p ∈ PZ, (y * (1 / (p : ℝ) ^ 2) + (R : ℝ) ^ 8) := by
        refine sum_le_sum (fun p hp => ?_)
        have := hp2 l p (mem_filter.1 hp).2 (mem_Ioc.1 (mem_filter.1 hp).1).1
        have e : (X : ℝ) * G / (L * (p : ℝ) ^ 2) = y * (1 / (p : ℝ) ^ 2) := by rw [hy]; ring
        linarith
      have h3 : ∑ p ∈ PZ, (y * (1 / (p : ℝ) ^ 2) + (R : ℝ) ^ 8)
          = y * ∑ p ∈ PZ, 1 / (p : ℝ) ^ 2 + PZ.card * (R : ℝ) ^ 8 := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
      have h4 : ∑ p ∈ PZ, 1 / (p : ℝ) ^ 2 ≤ 1 / (D : ℝ) :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
          (sum_inv_sq_le D _ (by omega))
      have h5 : y * ∑ p ∈ PZ, 1 / (p : ℝ) ^ 2 ≤ y * (1 / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 hy0
      have h6 : (PZ.card : ℝ) ≤ (R : ℝ) ^ 30 := by
        have : PZ.card ≤ R ^ 30 := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
        exact_mod_cast this
      have h7 : (PZ.card : ℝ) * (R : ℝ) ^ 8 ≤ (R : ℝ) ^ 30 * (R : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right h6 (by positivity)
      have e : (R : ℝ) ^ 30 * (R : ℝ) ^ 8 = (R : ℝ) ^ 38 := by ring
      have e2 : y * (1 / (D : ℝ)) = y / D := by ring
      linarith
    calc _ ≤ ∑ l : Fin k, (y / D + (R : ℝ) ^ 38) := sum_le_sum (fun l _ => h1 l)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- (d)
  have hS2 : ∑ l, ∑ p ∈ PL, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
      ≤ k * ((R : ℝ) ^ 51 * (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1)) := by
    have h1 : ∀ l : Fin k, ∑ p ∈ PL, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
        ≤ (R : ℝ) ^ 51 * (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1) := by
      intro l
      have h2 : ∀ p ∈ PL, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
          ≤ (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1) := by
        intro p hp
        have hpp := (mem_filter.1 hp).2
        have hpZ := (mem_Ioc.1 (mem_filter.1 hp).1).1
        have hR30 : D ≤ R ^ 30 := hRD.trans (Nat.le_self_pow (by norm_num) R)
        have hcop : Nat.Coprime (p ^ 2) (a l) := by
          apply Nat.Coprime.pow_left
          rw [Nat.Prime.coprime_iff_not_dvd hpp]
          intro h
          have := hpa l p hpp h
          omega
        have hcnt : (I.filter (fun t => p ^ 2 ∣ a l * t + b l)).card ≤ X / p ^ 2 + 1 :=
          count_dvd X (p ^ 2) (a l) (b l) hcop
        have hX2 : X / p ^ 2 ≤ R ^ 40 := by
          have : X / p ^ 2 ≤ X / (R ^ 30) ^ 2 :=
            Nat.div_le_div_left (Nat.pow_le_pow_left hpZ.le 2) (by positivity)
          rw [hXdef, ← pow_mul, Nat.pow_div (by norm_num) (by omega)] at this
          exact this
        have hcnt' : ((I.filter (fun t => p ^ 2 ∣ a l * t + b l)).card : ℝ) ≤ (R : ℝ) ^ 40 + 1 := by
          have : (I.filter (fun t => p ^ 2 ∣ a l * t + b l)).card ≤ R ^ 40 + 1 := by omega
          exact_mod_cast this
        calc _ ≤ ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), (R : ℝ) ^ 6 :=
              sum_le_sum (fun t _ => (hwt t).2)
          _ = (I.filter (fun t => p ^ 2 ∣ a l * t + b l)).card * (R : ℝ) ^ 6 := by
              rw [sum_const, nsmul_eq_mul]
          _ ≤ ((R : ℝ) ^ 40 + 1) * (R : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hcnt' (by positivity)
          _ = _ := by ring
      have h6 : (PL.card : ℝ) ≤ (R : ℝ) ^ 51 := by
        have : PL.card ≤ R ^ 51 := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
        exact_mod_cast this
      calc _ ≤ ∑ p ∈ PL, (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1) := sum_le_sum h2
        _ = PL.card * ((R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (R : ℝ) ^ 51 * ((R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1)) :=
            mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := by ring
    calc _ ≤ ∑ l : Fin k, ((R : ℝ) ^ 51 * (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1)) :=
          sum_le_sum (fun l _ => h1 l)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- assemble
  set g := gfun a b D R (R ^ 30) (R ^ 51) B with hg
  have e1 : ∀ t, w t * g t = (B : ℝ) * w t
      - w t * ∑ l, ((PR.filter (fun p => p ∣ a l * t + b l)).card : ℝ)
      - B * (w t * ∑ l, ((PZ.filter (fun p => p ^ 2 ∣ a l * t + b l)).card : ℝ))
      - B * (w t * ∑ l, ((PL.filter (fun p => p ^ 2 ∣ a l * t + b l)).card : ℝ)) := by
    intro t; rw [hg]; unfold gfun; ring
  have hs1 : ∑ t ∈ I, w t * ∑ l, ((PR.filter (fun p => p ∣ a l * t + b l)).card : ℝ)
      = ∑ l, ∑ p ∈ PR, ∑ t ∈ I.filter (fun t => p ∣ a l * t + b l), w t :=
    swap_sum I PR w (fun l p t => p ∣ a l * t + b l)
  have hs2 : ∑ t ∈ I, w t * ∑ l, ((PZ.filter (fun p => p ^ 2 ∣ a l * t + b l)).card : ℝ)
      = ∑ l, ∑ p ∈ PZ, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t :=
    swap_sum I PZ w (fun l p t => p ^ 2 ∣ a l * t + b l)
  have hs3 : ∑ t ∈ I, w t * ∑ l, ((PL.filter (fun p => p ^ 2 ∣ a l * t + b l)).card : ℝ)
      = ∑ l, ∑ p ∈ PL, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t :=
    swap_sum I PL w (fun l p t => p ^ 2 ∣ a l * t + b l)
  have hT : ∑ t ∈ I, w t * g t = (B : ℝ) * ∑ t ∈ I, w t
      - ∑ l, ∑ p ∈ PR, ∑ t ∈ I.filter (fun t => p ∣ a l * t + b l), w t
      - B * ∑ l, ∑ p ∈ PZ, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t
      - B * ∑ l, ∑ p ∈ PL, ∑ t ∈ I.filter (fun t => p ^ 2 ∣ a l * t + b l), w t := by
    rw [sum_congr rfl (fun t _ => e1 t), sum_sub_distrib, sum_sub_distrib, sum_sub_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, hs1, hs2, hs3]
  have hB0 : (0:ℝ) ≤ B := by positivity
  have hb1 := mul_le_mul_of_nonneg_left hA hB0
  have hb2 := mul_le_mul_of_nonneg_left hS1 hB0
  have hb3 := mul_le_mul_of_nonneg_left hS2 hB0
  have hcoef := coef_ge k B hk hB
  have hDr : (2 * k : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0:ℝ) < D := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have hBkD : (B : ℝ) * k / D ≤ B / 2 := by
    rw [div_le_iff₀ hDpos]
    have := mul_le_mul_of_nonneg_left hDr hB0
    linarith
  have hcoef2 : 1 ≤ (B : ℝ) - k * c - B * k / D := by rw [hc]; linarith
  have hyc : y ≤ y * ((B : ℝ) - k * c - B * k / D) := le_mul_of_one_le_right hy0 hcoef2
  have herr := err_lt R B k hB1 hk1 hRB
  have herr' : ((B * R ^ 8 + k * R ^ 9 + B * k * R ^ 38 + B * k * (R ^ 51 * R ^ 6 * (R ^ 40 + 1))
      : ℕ) : ℝ) < ((R ^ 100 : ℕ) : ℝ) := by exact_mod_cast herr
  push_cast at herr'
  have hXR : (X : ℝ) = (R : ℝ) ^ 100 := by rw [hXdef]; push_cast; ring
  have expand : (B : ℝ) * (y - (R : ℝ) ^ 8) - k * (c * y + (R : ℝ) ^ 9)
      - B * (k * (y / D + (R : ℝ) ^ 38)) - B * (k * ((R : ℝ) ^ 51 * (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1)))
      = y * ((B : ℝ) - k * c - B * k / D) - ((B : ℝ) * (R : ℝ) ^ 8 + k * (R : ℝ) ^ 9
        + B * k * (R : ℝ) ^ 38 + B * k * ((R : ℝ) ^ 51 * (R : ℝ) ^ 6 * ((R : ℝ) ^ 40 + 1))) := by
    ring
  have hpos : 0 < ∑ t ∈ I, w t * g t := by
    rw [hT]; linarith
  obtain ⟨t, ht, htpos⟩ := exists_lt_of_sum_lt (f := fun _ => (0:ℝ)) (by simpa using hpos)
  exact ⟨t, ht, pos_of_mul_pos_right htpos (hwt t).1⟩

theorem sieveStatement : AnalyticBound → WeightBounds → SieveStatement := by
  intro hA hW
  refine ⟨1000, fun k hk a b D hF N => ?_⟩
  have hk1 : 1 ≤ k := by omega
  obtain ⟨R0, hR0⟩ := hA k hk1
  obtain ⟨B, hBdef⟩ : ∃ B, B = k * (k - 201) / 2 := ⟨_, rfl⟩
  have hB : k * (k - 201) ≤ 2 * B + 1 := by
    have := Nat.div_add_mod (k * (k - 201)) 2
    have := Nat.mod_lt (k * (k - 201)) (show 0 < 2 by norm_num)
    omega
  have hB2 : 2 * B ≤ k * (k - 201) := by
    have := Nat.div_add_mod (k * (k - 201)) 2
    omega
  have hB1 : 1 ≤ B := by
    have : 1000 * 799 ≤ k * (k - 201) := Nat.mul_le_mul hk (by omega)
    omega
  have hpig : 2 * (B + 101 * k) ≤ k * (k + 1) := by
    have e : k * (k + 1) = k * (k - 201) + 202 * k := by
      rw [show k + 1 = (k - 201) + 202 by omega, mul_add]; ring
    omega
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = ∑ l, (a l + b l) := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R, R = R0 + N + 3 * Cc + 5 * B * k + D + 2 := ⟨_, rfl⟩
  have hR : 2 ≤ R := by omega
  obtain ⟨t, ht, hgt⟩ := exists_good a b D hk hF hW R0 hR0 B hB hB1 R hR (by omega) (by omega)
    (by omega)
  obtain ⟨htX, ht2X⟩ := mem_Ioc.1 ht
  have hX1 : 1 ≤ R ^ 100 := Nat.one_le_pow _ _ (by omega)
  have hRX : R ≤ R ^ 100 := Nat.le_self_pow (by norm_num) R
  refine ⟨t, by omega, ?_⟩
  obtain ⟨hD, ha, hsmall, -, -⟩ := hF
  apply conclude a b D R (R ^ 30) (R ^ 51) 101 B t hR _ _ _ (fun l p hp hpD => hsmall l t p hp hpD)
    hgt (by simpa [mul_comm] using hpig)
  · intro l
    have hab : a l + b l ≤ Cc := by
      rw [hCc]
      exact single_le_sum (f := fun l => a l + b l) (fun _ _ => Nat.zero_le _) (mem_univ l)
    calc a l * t + b l ≤ Cc * (2 * R ^ 100) + Cc * R ^ 100 :=
          add_le_add (Nat.mul_le_mul (by omega) ht2X)
            ((show b l ≤ Cc by omega).trans (Nat.le_mul_of_pos_right _ hX1))
      _ = (3 * Cc) * R ^ 100 := by ring
      _ ≤ R * R ^ 100 := Nat.mul_le_mul_right _ (by omega)
      _ = R ^ 101 := by ring
  · rw [← pow_add]
    exact Nat.pow_lt_pow_right (by omega) (by norm_num)
  · intro l
    have := ha l
    have : t ≤ a l * t := Nat.le_mul_of_pos_left t this
    omega

end E964.Sieve

namespace E964.Family

open Finset

/-- Invariant for a family `c 0, …, c (m-1)` of rough parts, with a common unitary multiple `L`. -/
def Inv (P m : ℕ) (c : ℕ → ℕ) (L : ℕ) : Prop :=
  0 < L ∧ L.Coprime P ∧
  (∀ i < m, 0 < c i ∧ c i ∣ L ∧ (c i).Coprime (L / c i)) ∧
  (∀ i j, i < j → j < m → Nat.gcd (c i) (c j) + P ^ (j - i) * c i = c j ∧
     (Nat.gcd (c i) (c j)).Coprime (c i / Nat.gcd (c i) (c j)) ∧
     (Nat.gcd (c i) (c j)).Coprime (c j / Nat.gcd (c i) (c j)))

/-- The next family: `c' 0 = l`, `c' (i+1) = P^(i+1) l + c i`. -/
def nxt (P l : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => l
  | (i+1) => P ^ (i+1) * l + c i

/-- The cofactor `c' (i+1) / c i`. -/
def uu (P L x : ℕ) (c : ℕ → ℕ) (i : ℕ) : ℕ := P ^ (i+1) * (L / c i) * x + 1

lemma unit_mul {g c u : ℕ} (hg : g ∣ c) (h1 : g.Coprime (c / g)) (h2 : c.Coprime u) :
    g.Coprime (c * u / g) := by
  rw [← Nat.div_mul_right_comm hg]
  exact Nat.Coprime.mul_right h1 (h2.coprime_dvd_left hg)

section alg

variable {P m L x : ℕ} {c : ℕ → ℕ}

lemma nxt_succ_eq (hI : Inv P m c L) {i : ℕ} (hi : i < m) :
    nxt P (L * x) c (i+1) = c i * uu P L x c i := by
  have hq := Nat.mul_div_cancel' (hI.2.2.1 i hi).2.1
  simp only [nxt, uu]
  calc P ^ (i+1) * (L * x) + c i = P ^ (i+1) * ((c i * (L / c i)) * x) + c i := by rw [hq]
    _ = _ := by ring

lemma uu_cop_q (i : ℕ) : (uu P L x c i).Coprime (L / c i * x) := by
  have : uu P L x c i = (L / c i * x) * P ^ (i+1) + 1 := by unfold uu; ring
  rw [this]
  exact (Nat.coprime_mul_left_add_left 1 _ _).2 (Nat.coprime_one_left _)

lemma uu_cop_P (i : ℕ) : (uu P L x c i).Coprime P := by
  have : uu P L x c i = P * (P ^ i * (L / c i) * x) + 1 := by unfold uu; ring
  rw [this]
  exact (Nat.coprime_mul_left_add_left 1 _ _).2 (Nat.coprime_one_left _)

lemma Lx_eq (hI : Inv P m c L) {i : ℕ} (hi : i < m) : L * x = c i * (L / c i * x) := by
  rw [← mul_assoc, Nat.mul_div_cancel' (hI.2.2.1 i hi).2.1]

lemma uu_cop_Lx (hI : Inv P m c L) (hu : ∀ i < m, (c i).Coprime (uu P L x c i))
    {i : ℕ} (hi : i < m) : (uu P L x c i).Coprime (L * x) := by
  rw [Lx_eq hI hi]
  exact Nat.Coprime.mul_right (hu i hi).symm (uu_cop_q i)

lemma gcd0 (hI : Inv P m c L) {i : ℕ} (hi : i < m) :
    Nat.gcd (nxt P (L * x) c 0) (nxt P (L * x) c (i+1)) = c i := by
  simp only [nxt]
  rw [Nat.gcd_mul_right_add_right, Nat.gcd_eq_right]
  rw [Lx_eq hI hi]; exact dvd_mul_right _ _

lemma rel_ij (hI : Inv P m c L) {i j : ℕ} (hij : i < j) (hj : j < m) :
    Nat.gcd (c i) (c j) + P ^ (j - i) * nxt P (L * x) c (i+1) = nxt P (L * x) c (j+1) := by
  have e : P ^ (j+1) = P ^ (j - i) * P ^ (i+1) := by rw [← pow_add]; congr 1; omega
  have hrel := (hI.2.2.2 i j hij hj).1
  simp only [nxt]
  generalize Nat.gcd (c i) (c j) = g at hrel ⊢
  rw [e, ← hrel]; ring

lemma gcd_ij (hI : Inv P m c L) {i j : ℕ} (hij : i < j) (hj : j < m) :
    Nat.gcd (nxt P (L * x) c (i+1)) (nxt P (L * x) c (j+1)) = Nat.gcd (c i) (c j) := by
  rw [← rel_ij hI hij hj, Nat.gcd_add_mul_right_right, Nat.gcd_eq_right]
  rw [nxt_succ_eq hI (by omega)]
  exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _

lemma uu_pair (hI : Inv P m c L) (hu : ∀ i < m, (c i).Coprime (uu P L x c i))
    {i j : ℕ} (hij : i < j) (hj : j < m) : (uu P L x c i).Coprime (uu P L x c j) := by
  have hi : i < m := by omega
  have h1 : Nat.gcd (uu P L x c i) (uu P L x c j) ∣ Nat.gcd (c i) (c j) := by
    rw [← gcd_ij (x := x) hI hij hj, nxt_succ_eq hI hi, nxt_succ_eq hI hj]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _)
  have h2 : Nat.gcd (uu P L x c i) (uu P L x c j) ∣ Nat.gcd (c i) (uu P L x c i) :=
    Nat.dvd_gcd (h1.trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_left _ _)
  rw [hu i hi] at h2
  exact Nat.dvd_one.1 h2

lemma uu_pair' (hI : Inv P m c L) (hu : ∀ i < m, (c i).Coprime (uu P L x c i))
    {i j : ℕ} (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    (uu P L x c i).Coprime (uu P L x c j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact uu_pair hI hu h hj
  · exact (uu_pair hI hu h hi).symm

lemma step_alg (hP : 0 < P) (hI : Inv P m c L) (hx : 0 < x) (hxL : x.Coprime L)
    (hxP : x.Coprime P) (hu : ∀ i < m, (c i).Coprime (uu P L x c i)) :
    Inv P (m+1) (nxt P (L * x) c) (L * x * ∏ i ∈ range m, uu P L x c i) ∧
    (∀ a b, a < b → b < m+1 → Nat.gcd (nxt P (L * x) c a) (nxt P (L * x) c b) ∣ L) := by
  obtain ⟨hL0, hLP, hc, hrel⟩ := hI
  have hI : Inv P m c L := ⟨hL0, hLP, hc, hrel⟩
  have hupos : ∀ i, 0 < uu P L x c i := fun i => by unfold uu; omega
  have hcLx : ∀ i < m, (c i).Coprime (L / c i * x) := fun i hi =>
    Nat.Coprime.mul_right (hc i hi).2.2 (hxL.coprime_dvd_right (hc i hi).2.1).symm
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact Nat.mul_pos (Nat.mul_pos hL0 hx) (Finset.prod_pos fun i _ => hupos i)
  · exact Nat.Coprime.mul_left (Nat.Coprime.mul_left hLP hxP)
      (Nat.Coprime.prod_left fun i _ => uu_cop_P i)
  · intro j hj
    rcases j with _ | i
    · refine ⟨Nat.mul_pos hL0 hx, dvd_mul_right _ _, ?_⟩
      simp only [nxt]
      rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hL0 hx)]
      exact Nat.Coprime.prod_right fun l hl => (uu_cop_Lx hI hu (Finset.mem_range.1 hl)).symm
    · have hi : i < m := by omega
      rw [nxt_succ_eq hI hi]
      set R := L / c i * x * ∏ l ∈ (range m).erase i, uu P L x c l with hR
      have hE : L * x * ∏ l ∈ range m, uu P L x c l = c i * uu P L x c i * R := by
        rw [← Finset.mul_prod_erase (range m) (uu P L x c) (Finset.mem_range.2 hi),
          Lx_eq hI hi, hR]
        ring
      have hpos : 0 < c i * uu P L x c i := Nat.mul_pos (hc i hi).1 (hupos i)
      refine ⟨hpos, ⟨R, hE⟩, ?_⟩
      rw [hE, Nat.mul_div_cancel_left _ hpos, hR]
      refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.mul_right (hcLx i hi) (Nat.Coprime.prod_right fun l hl => ?_)
        have hl' : l < m := Finset.mem_range.1 (Finset.mem_of_mem_erase hl)
        exact ((uu_cop_Lx hI hu hl').coprime_dvd_right
          (by rw [Lx_eq hI hi]; exact dvd_mul_right _ _)).symm
      · refine Nat.Coprime.mul_right (uu_cop_q i) (Nat.Coprime.prod_right fun l hl => ?_)
        exact uu_pair' hI hu hi (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))
          (Finset.ne_of_mem_erase hl).symm
  · intro a b hab hb
    rcases a with _ | i <;> rcases b with _ | j
    · omega
    · have hj : j < m := by omega
      rw [gcd0 hI hj]
      refine ⟨?_, ?_, ?_⟩
      · simp only [nxt, Nat.sub_zero]; ring
      · simp only [nxt]
        rw [Lx_eq hI hj, Nat.mul_div_cancel_left _ (hc j hj).1]
        exact hcLx j hj
      · rw [nxt_succ_eq hI hj, Nat.mul_div_cancel_left _ (hc j hj).1]
        exact hu j hj
    · omega
    · have hij : i < j := by omega
      have hj : j < m := by omega
      have hi : i < m := by omega
      rw [gcd_ij hI hij hj, show j + 1 - (i + 1) = j - i by omega]
      obtain ⟨-, hu1, hu2⟩ := hrel i j hij hj
      refine ⟨rel_ij hI hij hj, ?_, ?_⟩
      · rw [nxt_succ_eq hI hi]
        exact unit_mul (Nat.gcd_dvd_left _ _) hu1 (hu i hi)
      · rw [nxt_succ_eq hI hj]
        exact unit_mul (Nat.gcd_dvd_right _ _) hu2 (hu j hj)
  · intro a b hab hb
    rcases a with _ | i <;> rcases b with _ | j
    · omega
    · rw [gcd0 hI (by omega)]; exact (hc j (by omega)).2.1
    · omega
    · rw [gcd_ij hI (by omega) (by omega)]
      exact (Nat.gcd_dvd_left _ _).trans (hc i (by omega)).2.1

end alg

/-! ### Chinese remainder with avoidance -/

lemma crt_good {ι : Type*} (T : Finset ι) (s : ι → ℕ) (hs : ∀ i ∈ T, s i ≠ 0)
    (hco : Set.Pairwise (T : Set ι) (Function.onFun Nat.Coprime s)) (G : ι → ℕ → Prop)
    (hinv : ∀ i ∈ T, ∀ x y, x ≡ y [MOD s i] → G i x → G i y)
    (hex : ∀ i ∈ T, ∃ r, G i r) : ∃ x, 0 < x ∧ ∀ i ∈ T, G i x := by
  classical
  choose! r hr using hex
  let y := Nat.chineseRemainderOfFinset r s T hs hco
  have hM : 0 < ∏ i ∈ T, s i := Finset.prod_pos (fun i hi => Nat.pos_of_ne_zero (hs i hi))
  refine ⟨y + ∏ i ∈ T, s i, by omega, ?_⟩
  intro i hi
  refine hinv i hi (r i) _ ?_ (hr i hi)
  have h1 : (y : ℕ) ≡ r i [MOD s i] := y.2 i hi
  have h2 : (y : ℕ) + ∏ i ∈ T, s i ≡ y [MOD s i] := by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem s hi
    rw [hq]
    exact Nat.add_mul_mod_self_left _ _ _
  exact h1.symm.trans h2.symm

lemma fresh_exists {π α β : ℕ} (hπ : π.Prime) (hα : α.Coprime π) :
    ∃ r, α * r + β ≡ π [MOD π ^ 2] := by
  have hc : α.Coprime (π ^ 2) := Nat.Coprime.pow_right 2 hα
  have h2 := hπ.two_le
  obtain ⟨t, -, ht⟩ := Nat.exists_mul_mod_eq_of_coprime (π + π ^ 2 * β - β) hc
    (by positivity)
  refine ⟨t, ?_⟩
  have hb : β ≤ π ^ 2 * β := Nat.le_mul_of_pos_left β (by positivity)
  calc α * t + β ≡ (π + π ^ 2 * β - β) + β [MOD π ^ 2] := Nat.ModEq.add_right β ht
    _ = π + π ^ 2 * β := by omega
    _ ≡ π [MOD π ^ 2] := Nat.add_mul_mod_self_left _ _ _

lemma card_root_le {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ((range p).filter (fun r => p ∣ a * r + 1)).card ≤ 1 := by
  refine Finset.card_le_one.2 fun r1 h1 r2 h2 => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
  have hpa : ¬ p ∣ a := fun h => hp.one_lt.ne'
    (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_of_dvd_left h r1)).1 h1.2))
  have e1 : a * r1 + 1 ≡ a * r2 + 1 [MOD p] :=
    ((Nat.modEq_zero_iff_dvd.2 h1.2).trans (Nat.modEq_zero_iff_dvd.2 h2.2).symm)
  have e2 : r1 ≡ r2 [MOD p] := Nat.ModEq.cancel_left_of_coprime (c := a)
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa) (Nat.ModEq.add_right_cancel' 1 e1)
  unfold Nat.ModEq at e2
  rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at e2

lemma avoid_exists {p m : ℕ} (hp : p.Prime) (hpm : m + 2 ≤ p) (a : ℕ → ℕ) :
    ∃ r, ¬ p ∣ r ∧ ∀ i < m, ¬ p ∣ a i * r + 1 := by
  classical
  set B := insert 0 ((range m).biUnion fun i => (range p).filter (fun r => p ∣ a i * r + 1)) with hBdef
  have hB : B.card < (range p).card := by
    rw [Finset.card_range, hBdef]
    have h1 := Finset.card_insert_le 0
      ((range m).biUnion fun i => (range p).filter (fun r => p ∣ a i * r + 1))
    have h2 := Finset.card_biUnion_le (s := range m)
      (t := fun i => (range p).filter (fun r => p ∣ a i * r + 1))
    have h3 : ∑ i ∈ range m, ((range p).filter (fun r => p ∣ a i * r + 1)).card ≤ m := by
      calc _ ≤ ∑ i ∈ range m, 1 := Finset.sum_le_sum fun i _ => card_root_le hp (a i)
        _ = m := by simp
    omega
  obtain ⟨r, hr, hrB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  rw [Finset.mem_range] at hr
  refine ⟨r, fun h => ?_, fun i hi h => ?_⟩
  · have : r = 0 := Nat.eq_zero_of_dvd_of_lt h hr
    exact hrB (this ▸ Finset.mem_insert_self _ _)
  · refine hrB (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, ?_⟩))
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, h⟩

/-! ### The step with prescribed fresh primes -/

lemma nxt_lin (P L : ℕ) (c : ℕ → ℕ) (j : ℕ) :
    ∃ β, ∀ x, nxt P (L * x) c j = P ^ j * L * x + β := by
  rcases j with _ | i
  · exact ⟨0, fun x => by simp [nxt]⟩
  · exact ⟨c i, fun x => by simp only [nxt]; ring⟩

lemma nxt_modEq (P L : ℕ) (c : ℕ → ℕ) (j : ℕ) {n x y : ℕ} (h : x ≡ y [MOD n]) :
    nxt P (L * x) c j ≡ nxt P (L * y) c j [MOD n] := by
  obtain ⟨β, hβ⟩ := nxt_lin P L c j
  rw [hβ, hβ]
  exact (h.mul_left _).add_right β

/-- Condition at a prime `p` dividing `P * L`. -/
def G0 (P m L : ℕ) (c : ℕ → ℕ) (p x : ℕ) : Prop :=
  ¬ p ∣ x ∧ ∀ i < m, p ∣ c i → ¬ p ∣ P ^ (i+1) * (L / c i) * x + 1

lemma G0_exists {K m L : ℕ} {c : ℕ → ℕ} (hm : m + 1 ≤ K) (hI : Inv (primorial K) m c L)
    {p : ℕ} (hp : p.Prime) : ∃ r, G0 (primorial K) m L c p r := by
  by_cases h : m + 2 ≤ p
  · obtain ⟨r, h1, h2⟩ := avoid_exists hp h (fun i => primorial K ^ (i+1) * (L / c i))
    exact ⟨r, h1, fun i hi _ => h2 i hi⟩
  · have hpP : p ∣ primorial K := hp.dvd_primorial_iff.2 (by omega)
    refine ⟨1, fun h1 => hp.one_lt.ne' (Nat.dvd_one.1 h1), fun i hi hpc => ?_⟩
    exfalso
    have hcP : (c i).Coprime (primorial K) :=
      hI.2.1.coprime_dvd_left (hI.2.2.1 i hi).2.1
    exact hp.one_lt.ne' ((hcP.coprime_dvd_left hpc).eq_one_of_dvd hpP)

lemma step {K m L : ℕ} {c : ℕ → ℕ} (hm : m + 1 ≤ K) (hI : Inv (primorial K) m c L)
    (F : Finset ℕ) (σ : ℕ → ℕ)
    (hF : ∀ π ∈ F, π.Prime ∧ π.Coprime (primorial K * L) ∧ σ π ≤ m) :
    ∃ c' L', Inv (primorial K) (m+1) c' L' ∧
      (∀ a b, a < b → b < m+1 → Nat.gcd (c' a) (c' b) ∣ L) ∧
      ∀ π ∈ F, π ∣ c' (σ π) ∧ ¬ π ^ 2 ∣ c' (σ π) := by
  classical
  set P := primorial K with hPdef
  have hP : 0 < P := primorial_pos K
  have hL0 := hI.1
  set T := (P * L).primeFactors ∪ F with hT
  have hTp : ∀ p ∈ T, p.Prime := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact (hF p h).1
  let s : ℕ → ℕ := fun p => p ^ (if p ∈ F then 2 else 1)
  let G : ℕ → ℕ → Prop := fun p x => if p ∈ F then
      (p ∣ nxt P (L * x) c (σ p) ∧ ¬ p ^ 2 ∣ nxt P (L * x) c (σ p)) else G0 P m L c p x
  have hpw : Set.Pairwise (T : Set ℕ) (Function.onFun Nat.Coprime s) := by
    intro p hp q hq hne
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hTp p hp) (hTp q hq)).2 hne)
  have hinv : ∀ p ∈ T, ∀ x y, x ≡ y [MOD s p] → G p x → G p y := by
    intro p hp x y hxy hGx
    simp only [G] at hGx ⊢
    by_cases hpF : p ∈ F
    · rw [if_pos hpF] at hGx ⊢
      simp only [s, if_pos hpF] at hxy
      have e := nxt_modEq P L c (σ p) hxy
      exact ⟨(e.dvd_iff (dvd_pow_self p two_ne_zero)).1 hGx.1,
        fun h => hGx.2 ((e.dvd_iff dvd_rfl).2 h)⟩
    · rw [if_neg hpF] at hGx ⊢
      simp only [s, if_neg hpF, pow_one] at hxy
      refine ⟨fun h => hGx.1 ((hxy.dvd_iff dvd_rfl).2 h), fun i hi hpc h => hGx.2 i hi hpc ?_⟩
      exact (((hxy.mul_left (P ^ (i+1) * (L / c i))).add_right 1).dvd_iff dvd_rfl).2 h
  have hex : ∀ p ∈ T, ∃ r, G p r := by
    intro p hp
    by_cases hpF : p ∈ F
    · obtain ⟨hp', hcop, -⟩ := hF p hpF
      obtain ⟨β, hβ⟩ := nxt_lin P L c (σ p)
      have hα : (P ^ (σ p) * L).Coprime p :=
        Nat.Coprime.mul_left (Nat.Coprime.pow_left _ (hcop.coprime_dvd_right (dvd_mul_right P L)).symm)
          (hcop.coprime_dvd_right (dvd_mul_left L P)).symm
      obtain ⟨r, hr⟩ := fresh_exists (β := β) hp' hα
      refine ⟨r, ?_⟩
      simp only [G, if_pos hpF]
      rw [hβ]
      refine ⟨(hr.dvd_iff (dvd_pow_self p two_ne_zero)).2 dvd_rfl, fun h => ?_⟩
      have h2 := Nat.le_of_dvd hp'.pos ((hr.dvd_iff dvd_rfl).1 h)
      have h3 := hp'.two_le
      nlinarith
    · simp only [G, if_neg hpF]
      exact G0_exists hm hI (hTp p hp)
  obtain ⟨x, hx, hG⟩ := crt_good T s (fun p hp => pow_ne_zero _ (hTp p hp).ne_zero) hpw G hinv hex
  have hG0 : ∀ q, q.Prime → q ∣ P * L → G0 P m L c q x := by
    intro q hq hqd
    have hqT : q ∈ T := Finset.mem_union_left _
      (Nat.mem_primeFactors.2 ⟨hq, hqd, (Nat.mul_pos hP hL0).ne'⟩)
    have hqF : q ∉ F := fun h => hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (hF q h).2.1 hqd)
    have := hG q hqT
    simp only [G, if_neg hqF] at this
    exact this
  have hxL : x.Coprime L := Nat.coprime_of_dvd fun q hq h1 h2 =>
    (hG0 q hq (dvd_mul_of_dvd_right h2 P)).1 h1
  have hxP : x.Coprime P := Nat.coprime_of_dvd fun q hq h1 h2 =>
    (hG0 q hq (dvd_mul_of_dvd_left h2 L)).1 h1
  have hu : ∀ i < m, (c i).Coprime (uu P L x c i) := fun i hi => Nat.coprime_of_dvd
    fun q hq h1 h2 => (hG0 q hq (dvd_mul_of_dvd_right (h1.trans (hI.2.2.1 i hi).2.1) P)).2 i hi h1 h2
  obtain ⟨hI', hg⟩ := step_alg hP hI hx hxL hxP hu
  refine ⟨nxt P (L * x) c, _, hI', hg, fun π hπ => ?_⟩
  have := hG π (Finset.mem_union_right _ hπ)
  simp only [G, if_pos hπ] at this
  exact this

lemma exists_family {K : ℕ} : ∀ m, m ≤ K → ∃ c L, Inv (primorial K) m c L
  | 0, _ => ⟨fun _ => 1, 1, Nat.one_pos, Nat.coprime_one_left _,
      fun i hi => absurd hi (Nat.not_lt_zero _), fun i j _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | m+1, h => by
    obtain ⟨c, L, hI⟩ := exists_family (K := K) m (by omega)
    obtain ⟨c', L', hI', -⟩ := step (K := K) (m := m) (by omega) hI ∅ id (by simp)
    exact ⟨c', L', hI'⟩

theorem familyStatement : FamilyStatement := by
  intro k hk K hK n
  classical
  obtain ⟨c, L, hI⟩ := exists_family (K := K) (k-1) (by omega)
  have hL := hI.1
  let Q : ℕ → Prop := fun p => p.Prime ∧ K + L < p
  have hQ : (Set.ofPred Q).Infinite := by
    refine Set.infinite_of_not_bddAbove fun ⟨b, hb⟩ => ?_
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (b + K + L + 1)
    have : p ≤ b := hb (Set.mem_ofPred.2 ⟨hp2, by omega⟩)
    omega
  set f := Nat.nth Q with hf
  have hfQ : ∀ t, Q (f t) := Nat.nth_mem_of_infinite hQ
  have hfinj : Function.Injective f := Nat.nth_injective hQ
  have hcount : ∀ t, Nat.count Q (f t) = t := Nat.count_nth_of_infinite hQ
  let σ : ℕ → ℕ := fun π => Nat.count Q π / n
  let F := (range (k * n)).image f
  have hcopF : ∀ t, (f t).Coprime (primorial K * L) := by
    intro t
    obtain ⟨hp, hlt⟩ := hfQ t
    refine Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
      ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => ?_)
    · have := hp.dvd_primorial_iff.1 h; omega
    · have := Nat.le_of_dvd hL h; omega
  obtain ⟨c', L', hI', hg, hfr⟩ := step (m := k-1) (by omega) hI F σ (by
    intro π hπ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hπ
    rw [Finset.mem_range] at ht
    refine ⟨(hfQ t).1, hcopF t, ?_⟩
    simp only [σ, hcount]
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h] at ht
      · exact h
    have : t / n < k := (Nat.div_lt_iff_lt_mul hn).2 ht
    omega)
  have hσ : ∀ j s, s < n → σ (f (j * n + s)) = j := by
    intro j s hs
    simp only [σ, hcount]
    rw [add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt hs, zero_add]
  refine ⟨fun i => c' i, fun j => (range n).image (fun s => f (j * n + s)), ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h1, h2, -⟩ := hI'.2.2.1 i (by omega)
    exact ⟨h1, hI'.2.1.coprime_dvd_left h2⟩
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    obtain ⟨hrel, hu1, hu2⟩ := hI'.2.2.2 i j hij' (by omega)
    refine ⟨?_, hu1, hu2⟩
    beta_reduce
    generalize Nat.gcd (c' i) (c' j) = g at hrel ⊢
    rw [show k - 1 - (i : ℕ) = (k - 1 - j) + (j - i) by omega, pow_add, ← hrel]; ring
  · intro j
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun a b h => by
        have := hfinj h; omega), Finset.card_range]
    · intro π hπ
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hπ
      rw [Finset.mem_range] at hs
      have hjk : (j : ℕ) * n + s < k * n := by
        have := Nat.mul_le_mul_right n (show (j : ℕ) + 1 ≤ k from j.2)
        rw [add_mul, one_mul] at this; omega
      have hmem : f (j * n + s) ∈ F := Finset.mem_image.2 ⟨j * n + s, Finset.mem_range.2 hjk, rfl⟩
      obtain ⟨hd, hnd⟩ := hfr _ hmem
      rw [hσ j s hs] at hd hnd
      obtain ⟨hp, hlt⟩ := hfQ (j * n + s)
      refine ⟨hp, by omega, hd, hnd, fun l hl hdl => ?_⟩
      have hne : (l : ℕ) ≠ j := fun h => hl (Fin.ext h)
      have hdg : f (j * n + s) ∣ Nat.gcd (c' j) (c' l) := Nat.dvd_gcd hd hdl
      have hgL : Nat.gcd (c' j) (c' l) ∣ L := by
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · rw [Nat.gcd_comm]; exact hg _ _ h (by omega)
        · exact hg _ _ h (by omega)
      have := Nat.le_of_dvd hL (hdg.trans hgL)
      omega

end E964.Family

namespace E964.System

open Finset

lemma tau_prod_pow {ι : Type*} (S : Finset ι) (p e : ι → ℕ)
    (hp : ∀ s ∈ S, (p s).Prime) (hinj : Set.InjOn p S) :
    (∏ s ∈ S, p s ^ e s).divisors.card = ∏ s ∈ S, (e s + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hcop : (p a ^ e a).Coprime (∏ s ∈ S, p s ^ e s) := by
      apply Nat.Coprime.prod_right
      intro s hs
      apply Nat.Coprime.pow
      rw [Nat.coprime_primes (hp a (by simp)) (hp s (by simp [hs]))]
      intro h
      apply ha
      rw [hinj (by simp) (by simp [hs]) h]
      exact hs
    rw [Nat.Coprime.card_divisors_mul hcop,
      ih (fun s hs => hp s (by simp [hs])) (hinj.mono (by simp)),
      ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow (hp a (by simp))]

lemma prod_primes_dvd' {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (hp : ∀ s ∈ S, (p s).Prime) (hinj : Set.InjOn p S) (U : ℕ)
    (h : ∀ s ∈ S, p s ∣ U) : (∏ s ∈ S, p s) ∣ U := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (p a).Coprime (∏ s ∈ S, p s) := by
      apply Nat.Coprime.prod_right
      intro s hs
      rw [Nat.coprime_primes (hp a (by simp)) (hp s (by simp [hs]))]
      intro h
      apply ha
      rw [hinj (by simp) (by simp [hs]) h]
      exact hs
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (by simp))
      (ih (fun s hs => hp s (by simp [hs])) (hinj.mono (by simp)) (fun s hs => h s (by simp [hs])))

lemma tau_key {ι : Type*} (S : Finset ι) (p f : ι → ℕ)
    (hp : ∀ s ∈ S, (p s).Prime) (hinj : Set.InjOn p S) (U r0 : ℕ)
    (hdvd : ∀ s ∈ S, p s ∣ U) (hsq : ∀ s ∈ S, ¬ p s ^ 2 ∣ U) (hr0 : r0.Coprime U) :
    ((U * ((∏ s ∈ S, p s ^ f s) * r0)).divisors.card : ℚ) =
      (U.divisors.card : ℚ) * ((∏ s ∈ S, p s ^ f s) * r0).divisors.card *
        ∏ s ∈ S, (((f s : ℚ) + 2) / (2 * ((f s : ℚ) + 1))) := by
  obtain ⟨U0, hU0⟩ := prod_primes_dvd' S p hp hinj U hdvd
  have hpU0 : ∀ s ∈ S, (p s).Coprime U0 := by
    intro s hs
    rw [Nat.Prime.coprime_iff_not_dvd (hp s hs)]
    intro h
    apply hsq s hs
    rw [hU0, pow_two]
    exact Nat.mul_dvd_mul (Finset.dvd_prod_of_mem p hs) h
  have hpr0 : ∀ s ∈ S, (p s).Coprime r0 := fun s hs =>
    Nat.Coprime.coprime_dvd_left (hdvd s hs) hr0.symm
  have hU0r0 : U0.Coprime r0 :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ hU0.symm) hr0.symm
  have e1 : U * ((∏ s ∈ S, p s ^ f s) * r0) = (∏ s ∈ S, p s ^ (f s + 1)) * (U0 * r0) := by
    rw [hU0]
    simp only [pow_succ, Finset.prod_mul_distrib]
    ring
  have hc1 : (∏ s ∈ S, p s ^ (f s + 1)).Coprime (U0 * r0) :=
    Nat.Coprime.prod_left (fun s hs =>
      Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (hpU0 s hs) (hpr0 s hs)))
  have hc2 : (∏ s ∈ S, p s).Coprime U0 := Nat.Coprime.prod_left hpU0
  have hc3 : (∏ s ∈ S, p s ^ f s).Coprime r0 :=
    Nat.Coprime.prod_left (fun s hs => Nat.Coprime.pow_left _ (hpr0 s hs))
  have hx : (∏ s ∈ S, p s).divisors.card = ∏ s ∈ S, 2 := by
    have := tau_prod_pow S p (fun _ => 1) hp hinj
    simpa using this
  rw [e1, hc1.card_divisors_mul, hU0r0.card_divisors_mul, hU0, hc2.card_divisors_mul,
    hc3.card_divisors_mul, hx, tau_prod_pow S p _ hp hinj, tau_prod_pow S p _ hp hinj]
  have hne : (∏ s ∈ S, (2 * ((f s : ℚ) + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun s _ => by positivity)
  push_cast
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib (f := fun _ => (2:ℚ))]
  rw [Finset.prod_mul_distrib] at hne
  field_simp
  rw [Finset.prod_congr rfl (fun x _ => (by ring : ((f x : ℚ) + 1 + 1) = (f x : ℚ) + 2))]
  ring


/-- the local factor `(F+2)/(2(F+1))`. -/
noncomputable def gq (F : ℕ) : ℚ := ((F : ℚ) + 2) / (2 * ((F : ℚ) + 1))

lemma gq_zero : gq 0 = 1 := by norm_num [gq]

lemma prod_gq_range (L : ℕ) : ∏ w ∈ range L, gq w = ((L : ℚ) + 1) / 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.prod_range_succ, ih, gq]
    push_cast
    field_simp
    ring

/-- exponent pattern on slots `Fin M × Fin 3` realising `x / 2^(x-1) * (1/2)^y`. -/
def Fside (M x y : ℕ) (s : Fin M × Fin 3) : ℕ :=
  if s.2 = 0 then (if s.1.val + 1 < x then s.1.val else 0)
  else if s.1.val < y then s.2.val else 0

lemma prod_Fside (M x y : ℕ) (hx : 1 ≤ x) (hxM : x ≤ M + 1) (hyM : y ≤ M) :
    ∏ s : Fin M × Fin 3, gq (Fside M x y s) = (x : ℚ) / 2 ^ (x - 1) * (1 / 2) ^ y := by
  rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, Fside]
  have h12 : ∀ w : ℕ, gq (if w < y then (1 : Fin 3).val else 0) * gq (if w < y then (2 : Fin 3).val else 0)
      = if w < y then 1 / 2 else 1 := by
    intro w
    split_ifs <;> norm_num [gq]
  simp only [if_true, show ¬ ((1 : Fin 3) = 0) from by decide,
    show ¬ ((2 : Fin 3) = 0) from by decide, if_false, mul_assoc, h12]
  rw [Finset.prod_mul_distrib,
    Fin.prod_univ_eq_prod_range (fun w => gq (if w + 1 < x then w else 0)) M,
    Fin.prod_univ_eq_prod_range (fun w => if w < y then (1 / 2 : ℚ) else 1) M]
  have e1 : ∏ w ∈ range M, gq (if w + 1 < x then w else 0) = ∏ w ∈ range (x - 1), gq w := by
    symm
    apply Finset.prod_subset_one_on_sdiff
    · exact Finset.range_subset_range.2 (by omega)
    · intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_range] at hw
      rw [if_neg (by omega), gq_zero]
    · intro w hw
      rw [Finset.mem_range] at hw
      rw [if_pos (by omega)]
  have e2 : ∏ w ∈ range M, (if w < y then (1 / 2 : ℚ) else 1) = ∏ w ∈ range y, (1 / 2 : ℚ) := by
    symm
    apply Finset.prod_subset_one_on_sdiff
    · exact Finset.range_subset_range.2 hyM
    · intro w hw
      simp only [Finset.mem_sdiff, Finset.mem_range] at hw
      rw [if_neg (by omega)]
    · intro w hw
      rw [Finset.mem_range] at hw
      rw [if_pos hw]
  rw [e1, e2, prod_gq_range, Finset.prod_const, Finset.card_range]
  congr 2
  push_cast [Nat.cast_sub hx]
  ring


/-- Data and hypotheses for the construction. -/
structure Ctx (k M : ℕ) where
  P : ℕ
  c : Fin k → ℕ
  pp : Fin k → Fin k × (Fin M × Fin 3) → ℕ
  ρ : Fin k → ℕ
  ex : Fin k → Fin k → Fin M × Fin 3 → ℕ
  hP : 0 < P
  hc : ∀ i, 0 < c i ∧ (c i).Coprime P
  hfam : ∀ i j : Fin k, i < j →
    P ^ (k - 1 - (j : ℕ)) * Nat.gcd (c i) (c j) + P ^ (k - 1 - (i : ℕ)) * c i
        = P ^ (k - 1 - (j : ℕ)) * c j ∧
      (Nat.gcd (c i) (c j)).Coprime (c i / Nat.gcd (c i) (c j)) ∧
      (Nat.gcd (c i) (c j)).Coprime (c j / Nat.gcd (c i) (c j))
  hpp : ∀ j t, (pp j t).Prime ∧ pp j t ∣ c j ∧ ¬ pp j t ^ 2 ∣ c j ∧ ∀ l, l ≠ j → ¬ pp j t ∣ c l
  hinj : ∀ j, Function.Injective (pp j)
  hρ : ∀ i, (ρ i).Prime ∧ (ρ i).Coprime P ∧ ∀ l, ¬ ρ i ∣ c l
  hρinj : Function.Injective ρ
  hex : ∀ i s, ex i i s = 0

variable {k M : ℕ}

namespace Ctx

def Y (C : Ctx k M) (i : Fin k) : ℕ := ∏ j, ∏ s, C.pp j (i, s) ^ C.ex j i s

def r (C : Ctx k M) (E : Fin k → ℕ) (i : Fin k) : ℕ := C.ρ i ^ E i * C.Y i

def A (C : Ctx k M) (i : Fin k) : ℕ := C.P ^ (k - 1 - (i : ℕ)) * C.c i

lemma pp_cop_P (C : Ctx k M) (j : Fin k) (t) : (C.pp j t).Coprime C.P :=
  Nat.Coprime.coprime_dvd_left (C.hpp j t).2.1 (C.hc j).2

lemma pp_ne (C : Ctx k M) {l l' : Fin k} {t t'} (h : (l, t) ≠ (l', t')) :
    C.pp l t ≠ C.pp l' t' := by
  intro he
  by_cases hl : l = l'
  · subst hl
    exact h (by rw [C.hinj l he])
  · exact (C.hpp l t).2.2.2 l' (Ne.symm hl) (he ▸ (C.hpp l' t').2.1)

lemma ρ_ne_pp (C : Ctx k M) (i l : Fin k) (t) : C.ρ i ≠ C.pp l t := by
  intro he
  exact (C.hρ i).2.2 l (he ▸ (C.hpp l t).2.1)

lemma r_cop (C : Ctx k M) (E : Fin k → ℕ) (i : Fin k) (n : ℕ) (h1 : (C.ρ i).Coprime n)
    (h2 : ∀ j s, j ≠ i → (C.pp j (i, s)).Coprime n) : (C.r E i).Coprime n := by
  apply Nat.Coprime.mul_left (Nat.Coprime.pow_left _ h1)
  apply Nat.Coprime.prod_left
  intro j _
  apply Nat.Coprime.prod_left
  intro s _
  by_cases hj : j = i
  · subst hj
    rw [C.hex, pow_zero]
    exact Nat.coprime_one_left n
  · exact Nat.Coprime.pow_left _ (h2 j s hj)

lemma r_cop_A (C : Ctx k M) (E : Fin k → ℕ) (i : Fin k) : (C.r E i).Coprime (C.A i) := by
  apply C.r_cop E i
  · exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (C.hρ i).2.1)
      ((Nat.Prime.coprime_iff_not_dvd (C.hρ i).1).2 ((C.hρ i).2.2 i))
  · intro j s hj
    exact Nat.Coprime.mul_right (Nat.Coprime.pow_right _ (C.pp_cop_P j _))
      ((Nat.Prime.coprime_iff_not_dvd (C.hpp j _).1).2 ((C.hpp j _).2.2.2 i (Ne.symm hj)))

lemma r_cop_r (C : Ctx k M) (E : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j) :
    (C.r E i).Coprime (C.r E j) := by
  apply C.r_cop E i
  · apply Nat.Coprime.symm
    apply C.r_cop E j
    · exact (Nat.coprime_primes (C.hρ j).1 (C.hρ i).1).2 (fun h => hij (C.hρinj h).symm)
    · intro l s _
      exact (Nat.coprime_primes (C.hpp l _).1 (C.hρ i).1).2 (fun h => C.ρ_ne_pp i l _ h.symm)
  · intro l s _
    apply Nat.Coprime.symm
    apply C.r_cop E j
    · exact (Nat.coprime_primes (C.hρ j).1 (C.hpp l _).1).2 (C.ρ_ne_pp j l _)
    · intro l' s' _
      refine (Nat.coprime_primes (C.hpp l' _).1 (C.hpp l _).1).2 (C.pp_ne ?_)
      intro h
      simp only [Prod.mk.injEq] at h
      exact hij h.2.1.symm

lemma diff_eq (C : Ctx k M) (i j : Fin k) (hij : i < j) :
    C.A j - C.A i = C.P ^ (k - 1 - (j : ℕ)) * Nat.gcd (C.c i) (C.c j) :=
  Nat.sub_eq_of_eq_add (C.hfam i j hij).1.symm

lemma A_lt (C : Ctx k M) (i j : Fin k) (hij : i < j) : C.A i < C.A j := by
  have h := (C.hfam i j hij).1
  have hg : 0 < C.P ^ (k - 1 - (j : ℕ)) * Nat.gcd (C.c i) (C.c j) :=
    Nat.mul_pos (pow_pos C.hP _) (Nat.gcd_pos_of_pos_left _ (C.hc i).1)
  unfold A
  omega

lemma A_i_eq (C : Ctx k M) (i j : Fin k) (hij : i < j) :
    C.A i = C.P ^ (k - 1 - (j : ℕ)) * (C.P ^ ((j : ℕ) - i) * C.c i) := by
  unfold A
  rw [← mul_assoc, ← pow_add]
  congr 2
  have := j.2
  have : (i : ℕ) < j := hij
  omega

lemma diff_dvd_i (C : Ctx k M) (i j : Fin k) (hij : i < j) : C.A j - C.A i ∣ C.A i := by
  rw [C.diff_eq i j hij, C.A_i_eq i j hij]
  exact Nat.mul_dvd_mul_left _ (Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) _)

lemma diff_dvd_j (C : Ctx k M) (i j : Fin k) (hij : i < j) : C.A j - C.A i ∣ C.A j := by
  rw [C.diff_eq i j hij]
  exact Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)

lemma U_eq (C : Ctx k M) (i j : Fin k) (hij : i < j) :
    C.A j / (C.A j - C.A i) = C.c j / Nat.gcd (C.c i) (C.c j) := by
  rw [C.diff_eq i j hij]
  exact Nat.mul_div_mul_left _ _ (pow_pos C.hP _)

lemma V_eq (C : Ctx k M) (i j : Fin k) (hij : i < j) :
    C.A i / (C.A j - C.A i) = C.P ^ ((j : ℕ) - i) * (C.c i / Nat.gcd (C.c i) (C.c j)) := by
  rw [C.diff_eq i j hij, C.A_i_eq i j hij, Nat.mul_div_mul_left _ _ (pow_pos C.hP _)]
  exact Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)

lemma tau_r (C : Ctx k M) (E : Fin k → ℕ) (i : Fin k) :
    (C.r E i).divisors.card = (E i + 1) * (C.Y i).divisors.card := by
  have h : (C.ρ i ^ E i).Coprime (C.Y i) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun j _ => Nat.Coprime.prod_right fun s _ =>
      Nat.Coprime.pow_right _ ((Nat.coprime_primes (C.hρ i).1 (C.hpp j _).1).2 (C.ρ_ne_pp i j _)))
  unfold r
  rw [Nat.Coprime.card_divisors_mul h, ← ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply_prime_pow (C.hρ i).1]

lemma r_split (C : Ctx k M) (E : Fin k → ℕ) (i j : Fin k) :
    C.r E i = (∏ s, C.pp j (i, s) ^ C.ex j i s) *
      (C.ρ i ^ E i * ∏ l ∈ univ.erase j, ∏ s, C.pp l (i, s) ^ C.ex l i s) := by
  unfold r Y
  rw [← Finset.mul_prod_erase univ _ (mem_univ j)]
  ring

lemma r0_cop (C : Ctx k M) (E : Fin k → ℕ) (i j : Fin k) (n : ℕ) (h1 : (C.ρ i).Coprime n)
    (h2 : ∀ l, l ≠ j → ∀ s, (C.pp l (i, s)).Coprime n) :
    (C.ρ i ^ E i * ∏ l ∈ univ.erase j, ∏ s, C.pp l (i, s) ^ C.ex l i s).Coprime n :=
  Nat.Coprime.mul_left (Nat.Coprime.pow_left _ h1)
    (Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_left fun s _ =>
      Nat.Coprime.pow_left _ (h2 l (Finset.ne_of_mem_erase hl) s))

lemma tau_U (C : Ctx k M) (E : Fin k → ℕ) (i j : Fin k) (hij : i < j) :
    ((C.c j / Nat.gcd (C.c i) (C.c j) * C.r E i).divisors.card : ℚ) =
      ((C.c j / Nat.gcd (C.c i) (C.c j)).divisors.card : ℚ) * ((C.r E i).divisors.card : ℚ) *
        ∏ s, gq (C.ex j i s) := by
  rw [C.r_split E i j]
  refine tau_key univ (fun s => C.pp j (i, s)) (C.ex j i) (fun s _ => (C.hpp j _).1) ?_ _ _ ?_ ?_ ?_
  · intro a _ b _ h
    exact congrArg Prod.snd (C.hinj j h)
  · intro s _
    have h1 : C.pp j (i, s) ∣ Nat.gcd (C.c i) (C.c j) * (C.c j / Nat.gcd (C.c i) (C.c j)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
      exact (C.hpp j _).2.1
    exact ((C.hpp j _).1.dvd_mul.1 h1).resolve_left
      (fun h => (C.hpp j _).2.2.2 i hij.ne (h.trans (Nat.gcd_dvd_left _ _)))
  · intro s _ h
    exact (C.hpp j _).2.2.1 (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
  · refine Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) ?_
    refine C.r0_cop E i j _ ((Nat.Prime.coprime_iff_not_dvd (C.hρ i).1).2 ((C.hρ i).2.2 j)) ?_
    intro l hl s
    exact (Nat.Prime.coprime_iff_not_dvd (C.hpp l _).1).2 ((C.hpp l _).2.2.2 j (Ne.symm hl))

lemma tau_V (C : Ctx k M) (E : Fin k → ℕ) (i j : Fin k) (hij : i < j) :
    ((C.P ^ ((j : ℕ) - i) * (C.c i / Nat.gcd (C.c i) (C.c j)) * C.r E j).divisors.card : ℚ) =
      ((C.P ^ ((j : ℕ) - i) * (C.c i / Nat.gcd (C.c i) (C.c j))).divisors.card : ℚ) *
        ((C.r E j).divisors.card : ℚ) * ∏ s, gq (C.ex i j s) := by
  rw [C.r_split E j i]
  refine tau_key univ (fun s => C.pp i (j, s)) (C.ex i j) (fun s _ => (C.hpp i _).1) ?_ _ _ ?_ ?_ ?_
  · intro a _ b _ h
    exact congrArg Prod.snd (C.hinj i h)
  · intro s _
    have h1 : C.pp i (j, s) ∣ Nat.gcd (C.c i) (C.c j) * (C.c i / Nat.gcd (C.c i) (C.c j)) := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
      exact (C.hpp i _).2.1
    exact Dvd.dvd.mul_left (((C.hpp i _).1.dvd_mul.1 h1).resolve_left
      (fun h => (C.hpp i _).2.2.2 j hij.ne' (h.trans (Nat.gcd_dvd_right _ _)))) _
  · intro s _ h
    have hc : (C.pp i (j, s) ^ 2).Coprime (C.P ^ ((j : ℕ) - i)) := Nat.Coprime.pow _ _ (C.pp_cop_P i _)
    exact (C.hpp i _).2.2.1 ((hc.dvd_of_dvd_mul_left h).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)))
  · apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      refine C.r0_cop E j i _ (C.hρ j).2.1 ?_
      intro l _ s
      exact C.pp_cop_P l _
    · refine Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) ?_
      refine C.r0_cop E j i _ ((Nat.Prime.coprime_iff_not_dvd (C.hρ j).1).2 ((C.hρ j).2.2 i)) ?_
      intro l hl s
      exact (Nat.Prime.coprime_iff_not_dvd (C.hpp l _).1).2 ((C.hpp l _).2.2.2 i (Ne.symm hl))

lemma tau_cj (C : Ctx k M) (i j : Fin k) (hij : i < j) :
    (C.c j).divisors.card = (Nat.gcd (C.c i) (C.c j)).divisors.card *
      (C.c j / Nat.gcd (C.c i) (C.c j)).divisors.card := by
  conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right (C.c i) (C.c j))]
  exact Nat.Coprime.card_divisors_mul (C.hfam i j hij).2.2

lemma tau_ci (C : Ctx k M) (i j : Fin k) (hij : i < j) :
    (C.c i).divisors.card = (Nat.gcd (C.c i) (C.c j)).divisors.card *
      (C.c i / Nat.gcd (C.c i) (C.c j)).divisors.card := by
  conv_lhs => rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left (C.c i) (C.c j))]
  exact Nat.Coprime.card_divisors_mul (C.hfam i j hij).2.1

lemma tau_Pci (C : Ctx k M) (i j : Fin k) :
    (C.P ^ ((j : ℕ) - i) * (C.c i / Nat.gcd (C.c i) (C.c j))).divisors.card =
      (C.P ^ ((j : ℕ) - i)).divisors.card * (C.c i / Nat.gcd (C.c i) (C.c j)).divisors.card :=
  Nat.Coprime.card_divisors_mul (Nat.Coprime.pow_left _
    ((C.hc i).2.symm.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))))

end Ctx


namespace Ctx

lemma Y_pos (C : Ctx k M) (i : Fin k) : 0 < C.Y i :=
  Finset.prod_pos fun j _ => Finset.prod_pos fun _ _ => pow_pos (C.hpp j _).1.pos _

lemma final_eq (C : Ctx k M) (E : Fin k → ℕ) (N : ℕ) (q : ℚ) (a₀ b₀ : ℕ) (hb₀ : 0 < b₀)
    (hq : q = a₀ / b₀) (hτP : ∀ d, (C.P ^ d).divisors.card = (d + 1) ^ N)
    (hE : ∀ i, E i + 1 = (C.c i).divisors.card * ∏ l ∈ univ.erase i, (C.Y l).divisors.card)
    (i j : Fin k) (hij : i < j) (T : ℚ)
    (hU : ∏ s, gq (C.ex j i s) = ((a₀ * ((j : ℕ) - i + 1) ^ N : ℕ) : ℚ) * T)
    (hV : ∏ s, gq (C.ex i j s) = (b₀ : ℚ) * T) :
    ((C.A j / (C.A j - C.A i) * C.r E i).divisors.card : ℚ) =
      q * ((C.A i / (C.A j - C.A i) * C.r E j).divisors.card : ℚ) := by
  have hr : ∀ l, (C.r E l).divisors.card =
      (C.c l).divisors.card * ∏ m, (C.Y m).divisors.card := by
    intro l
    rw [C.tau_r, hE, mul_assoc, Finset.prod_erase_mul _ _ (mem_univ l)]
  rw [C.U_eq i j hij, C.V_eq i j hij, C.tau_U E i j hij, C.tau_V E i j hij, hU, hV, hr, hr,
    C.tau_Pci, hτP, C.tau_ci i j hij, C.tau_cj i j hij, hq]
  have hb : (b₀ : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

end Ctx

lemma tau_primorial_pow (K m : ℕ) :
    (primorial K ^ m).divisors.card = (m + 1) ^ ((range (K + 1)).filter Nat.Prime).card := by
  unfold primorial
  rw [← Finset.prod_pow, tau_prod_pow _ (fun p => p) (fun _ => m)
    (fun p hp => (Finset.mem_filter.1 hp).2) (fun a _ b _ h => h), Finset.prod_const]

lemma prod_Fside' (M x y : ℕ) (hx : 1 ≤ x) (hxM : x ≤ M + 1) (hyM : y ≤ M) :
    ∏ s : Fin M × Fin 3, gq (Fside M x y s) = (x : ℚ) * (1 / 2) ^ (x - 1 + y) := by
  rw [prod_Fside M x y hx hxM hyM, pow_add, one_div, inv_pow, inv_pow]
  ring

/-- exponents: primes of `c src` placed into `r tgt`. -/
def exf (M a₀ b₀ N : ℕ) (src tgt : Fin k) (s : Fin M × Fin 3) : ℕ :=
  if tgt < src then Fside M (a₀ * ((src : ℕ) - tgt + 1) ^ N) b₀ s
  else if src < tgt then Fside M b₀ (a₀ * ((tgt : ℕ) - src + 1) ^ N) s else 0

lemma exf_self (M a₀ b₀ N : ℕ) (i : Fin k) (s : Fin M × Fin 3) : exf M a₀ b₀ N i i s = 0 := by
  simp [exf]

lemma gamma_UV (a₀ b₀ N : ℕ) (ha : 0 < a₀) (hb : 0 < b₀) (i j : Fin k) (hij : i < j) :
    ∏ s, gq (exf (a₀ * k ^ N + b₀) a₀ b₀ N j i s) =
        ((a₀ * ((j : ℕ) - i + 1) ^ N : ℕ) : ℚ) * (1 / 2) ^ (a₀ * ((j : ℕ) - i + 1) ^ N - 1 + b₀) ∧
    ∏ s, gq (exf (a₀ * k ^ N + b₀) a₀ b₀ N i j s) =
        (b₀ : ℚ) * (1 / 2) ^ (a₀ * ((j : ℕ) - i + 1) ^ N - 1 + b₀) := by
  have hij' : ¬ j < i := not_lt.2 hij.le
  have h1 : 1 ≤ a₀ * ((j : ℕ) - i + 1) ^ N := Nat.mul_pos ha (pow_pos (by omega) _)
  have h2 : a₀ * ((j : ℕ) - i + 1) ^ N ≤ a₀ * k ^ N :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := j.2; omega) _)
  simp only [exf, if_pos hij, if_neg hij']
  refine ⟨prod_Fside' _ _ _ h1 (by omega) (by omega), ?_⟩
  rw [prod_Fside' _ _ _ hb (by omega) (by omega)]
  congr 2
  omega

lemma exists_fresh (k Z : ℕ) (hZ : 0 < Z) :
    ∃ ρ : Fin k → ℕ, (∀ i, (ρ i).Prime ∧ ¬ ρ i ∣ Z) ∧ Function.Injective ρ := by
  refine ⟨fun i => Nat.nth Nat.Prime (Z + 1 + i), fun i => ⟨Nat.prime_nth_prime _, ?_⟩, ?_⟩
  · intro h
    have h1 : Nat.nth Nat.Prime (Z + 1 + i) ≤ Z := Nat.le_of_dvd hZ h
    have h2 : Z + 1 + i ≤ Nat.nth Nat.Prime (Z + 1 + i) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (Z + 1 + i)
    omega
  · intro a b h
    have := Nat.nth_injective Nat.infinite_setOfPred_prime h
    exact Fin.ext (by omega)


theorem systemStatement : FamilyStatement → SystemStatement := by
  intro hF q hq k hk
  have hnum : 0 < q.num := Rat.num_pos.2 hq
  set N := ((range (k + 1 + 1)).filter Nat.Prime).card with hN
  set a₀ := q.num.toNat with ha₀def
  set b₀ := q.den with hb₀def
  have ha₀ : 0 < a₀ := by omega
  have hb₀ : 0 < b₀ := q.den_pos
  have hqab : q = (a₀ : ℚ) / b₀ := by
    have h1 : ((a₀ : ℤ) : ℚ) = (q.num : ℚ) := by
      rw [ha₀def, Int.toNat_of_nonneg hnum.le]
    rw [Int.cast_natCast] at h1
    rw [h1, hb₀def, Rat.num_div_den]
  set M := a₀ * k ^ N + b₀ with hM
  obtain ⟨c, Pr, hc, hfam, hPr⟩ := hF k hk (k + 1) le_rfl (Fintype.card (Fin k × (Fin M × Fin 3)))
  have hZ : 0 < primorial (k + 1) * ∏ l, c l :=
    Nat.mul_pos (primorial_pos _) (Finset.prod_pos fun l _ => (hc l).1)
  obtain ⟨ρ, hρ, hρinj⟩ := exists_fresh k _ hZ
  obtain ⟨C, hCP, hCex⟩ : ∃ C : Ctx k M, C.P = primorial (k + 1) ∧ C.ex = exf M a₀ b₀ N :=
    ⟨{ P := primorial (k + 1)
       c := c
       pp := fun j t => (Pr j).orderEmbOfFin (hPr j).1 (Fintype.equivFin _ t)
       ρ := ρ
       ex := exf M a₀ b₀ N
       hP := primorial_pos _
       hc := hc
       hfam := hfam
       hpp := fun j t => by
         have h := (hPr j).2 _ (Finset.orderEmbOfFin_mem (Pr j) (hPr j).1 (Fintype.equivFin _ t))
         exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
       hinj := fun j a b h => (Fintype.equivFin _).injective (((Pr j).orderEmbOfFin (hPr j).1).injective h)
       hρ := fun i => ⟨(hρ i).1, (Nat.Prime.coprime_iff_not_dvd (hρ i).1).2
           (fun h => (hρ i).2 (h.trans (Dvd.intro _ rfl))),
         fun l h => (hρ i).2 (h.trans (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem c (mem_univ l)) _))⟩
       hρinj := hρinj
       hex := exf_self M a₀ b₀ N }, rfl, rfl⟩
  have hτpos : ∀ n, 0 < n → 0 < n.divisors.card := fun n hn =>
    Finset.card_pos.2 ⟨1, Nat.one_mem_divisors.2 hn.ne'⟩
  set E : Fin k → ℕ := fun i =>
    (C.c i).divisors.card * ∏ l ∈ univ.erase i, (C.Y l).divisors.card - 1 with hEdef
  have hE : ∀ i, E i + 1 = (C.c i).divisors.card * ∏ l ∈ univ.erase i, (C.Y l).divisors.card := by
    intro i
    have : 0 < (C.c i).divisors.card * ∏ l ∈ univ.erase i, (C.Y l).divisors.card :=
      Nat.mul_pos (hτpos _ (C.hc i).1) (Finset.prod_pos fun l _ => hτpos _ (C.Y_pos l))
    simp only [hEdef]
    omega
  refine ⟨C.A, C.r E, fun i => ⟨Nat.mul_pos (pow_pos C.hP _) (C.hc i).1,
    Nat.mul_pos (pow_pos (C.hρ i).1.pos _) (C.Y_pos i), C.r_cop_A E i⟩,
    fun a b h => C.A_lt a b h, fun i j h => C.r_cop_r E i j h,
    fun i j h => ⟨C.diff_dvd_i i j h, (C.r_cop_A E i).coprime_dvd_right (C.diff_dvd_i i j h),
      (C.r_cop_A E j).coprime_dvd_right (C.diff_dvd_j i j h)⟩, ?_⟩
  intro i j hij
  have hγ := gamma_UV a₀ b₀ N ha₀ hb₀ i j hij
  rw [← hCex] at hγ
  exact C.final_eq E N q a₀ b₀ hb₀ hqab (fun d => by rw [hCP]; exact tau_primorial_pow (k + 1) d)
    hE i j hij _ hγ.1 hγ.2

end E964.System

namespace E964.Final

open Finset

/-- `n` is `D`-smooth: all prime factors are at most `D`. -/
def Smooth (D n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ≤ D

lemma smooth_of_le {D n : ℕ} (hn : 0 < n) (h : n ≤ D) : Smooth D n :=
  fun _ _ hp => (Nat.le_of_dvd hn hp).trans h

lemma Smooth.mul {D m n : ℕ} (hm : Smooth D m) (hn : Smooth D n) : Smooth D (m * n) := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
  · exact hm p hp h
  · exact hn p hp h

lemma Smooth.of_dvd {D m n : ℕ} (hn : Smooth D n) (h : m ∣ n) : Smooth D m :=
  fun p hp hpd => hn p hp (hpd.trans h)

lemma smooth_prod {ι : Type*} {D : ℕ} (s : Finset ι) (f : ι → ℕ) (h : ∀ i ∈ s, Smooth D (f i)) :
    Smooth D (∏ i ∈ s, f i) := by
  intro p hp hpd
  obtain ⟨i, hi, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime f).1 hpd
  exact h i hi p hp hpi

/-- A squarefree number has `2 ^ ω` divisors. -/
lemma card_divisors_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors.card = 2 ^ m.primeFactors.card := by
  rw [Nat.card_divisors hm.ne_zero]
  rw [Finset.prod_congr rfl (fun p hp => by
    rw [Nat.factorization_eq_one_of_squarefree hm (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)])]
  simp [Finset.prod_const]

/-- Two members of the system cannot share a prime factor of `r i` after the shift. -/
lemma no_common {k : ℕ} {A r : Fin k → ℕ}
    (hdiff : ∀ i j, i < j → (r i).Coprime (A j - A i) ∧ (r j).Coprime (A j - A i))
    {i l : Fin k} (hil : i ≠ l) {p : ℕ} (hp : p.Prime) (hpr : p ∣ r i) (x : ℕ)
    (h1 : p ∣ A i * x + 1) (h2 : p ∣ A l * x + 1) : False := by
  have e1 : A l * (A i * x + 1) = A i * A l * x + A l := by ring
  have e2 : A i * (A l * x + 1) = A i * A l * x + A i := by ring
  have d1 : p ∣ A i * A l * x + A l := e1 ▸ dvd_mul_of_dvd_right h1 _
  have d2 : p ∣ A i * A l * x + A i := e2 ▸ dvd_mul_of_dvd_right h2 _
  rcases lt_or_gt_of_ne hil with h | h
  · have hd : p ∣ A l - A i := by
      have := Nat.dvd_sub d1 d2
      rwa [Nat.add_sub_add_left] at this
    have hc := (hdiff i l h).1
    exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hpr hd)
  · have hd : p ∣ A i - A l := by
      have := Nat.dvd_sub d2 d1
      rwa [Nat.add_sub_add_left] at this
    have hc := (hdiff l i h).2
    exact hp.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd hpr hd)


set_option maxHeartbeats 400000 in
/-- Normalisation: shifting `x = W t + ν` turns `A l x + 1` into `r l` times admissible forms. -/
lemma normalise {k : ℕ} (A r : Fin k → ℕ) (hA : ∀ i, 0 < A i ∧ 0 < r i ∧ (r i).Coprime (A i))
    (hmono : StrictMono A) (hrr : ∀ i j, i ≠ j → (r i).Coprime (r j))
    (hdiff : ∀ i j, i < j → (r i).Coprime (A j - A i) ∧ (r j).Coprime (A j - A i))
    (D : ℕ) (hD : 2 * k ≤ D) (hAD : ∀ l, A l ≤ D) (hrD : ∀ l, r l ≤ D) :
    ∃ (W ν : ℕ) (a b : Fin k → ℕ), FormsOK a b D ∧
      ∀ l t, A l * (W * t + ν) + 1 = r l * (a l * t + b l) := by
  set M := ∏ l, r l with hMdef
  set Q := ∏ p ∈ (Finset.range (D + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ M), p with hQdef
  have hQM : Nat.Coprime Q M := Nat.Coprime.prod_left (fun p hp =>
    (Nat.Prime.coprime_iff_not_dvd (Finset.mem_filter.1 hp).2.1).2 (Finset.mem_filter.1 hp).2.2)
  have hrM : ∀ l, r l ∣ M := fun l => Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
  have hr0 : ∀ l, 0 < r l := fun l => (hA l).2.1
  have hM0 : 0 < M := Finset.prod_pos (fun l _ => hr0 l)
  have hQ0 : 0 < Q := Finset.prod_pos (fun p hp => (Finset.mem_filter.1 hp).2.1.pos)
  have hB : ∀ l, Nat.Coprime (A l * Q) (r l ^ 2) := fun l =>
    Nat.Coprime.pow_right 2 (Nat.Coprime.mul_left (hA l).2.2.symm (hQM.coprime_dvd_right (hrM l)))
  choose c hc using fun l => Nat.exists_mul_mod_eq_of_coprime (r l - 1) (hB l)
    (pow_ne_zero 2 (hr0 l).ne')
  have hs : ∀ l ∈ (Finset.univ : Finset (Fin k)), (fun l => r l ^ 2) l ≠ 0 :=
    fun l _ => pow_ne_zero 2 (hr0 l).ne'
  have pp : Set.Pairwise (↑(Finset.univ : Finset (Fin k))) (Function.onFun Nat.Coprime fun l => r l ^ 2) :=
    fun i _ j _ hij => Nat.Coprime.pow 2 2 (hrr i j hij)
  obtain ⟨y, hy⟩ := Nat.chineseRemainderOfFinset c (fun l => r l ^ 2) Finset.univ hs pp
  set ν := Q * y with hν
  set W := M ^ 2 * Q with hW
  have hmod : ∀ l, A l * ν + 1 ≡ r l [MOD r l ^ 2] := by
    intro l
    have h1 : A l * ν = (A l * Q) * y := by rw [hν]; ring
    have h2 : (A l * Q) * y ≡ (A l * Q) * c l [MOD r l ^ 2] :=
      Nat.ModEq.mul_left _ (hy l (Finset.mem_univ l))
    have h3 : (A l * Q) * c l ≡ r l - 1 [MOD r l ^ 2] := (hc l).2
    have h4 := (h2.trans h3).add_right 1
    rw [h1]
    have h5 : r l - 1 + 1 = r l := Nat.sub_add_cancel (hr0 l)
    rwa [h5] at h4
  have hdivν : ∀ l, r l ∣ A l * ν + 1 := by
    intro l
    have h : A l * ν + 1 ≡ r l [MOD r l] := by
      have := hmod l
      rw [pow_two] at this
      exact Nat.ModEq.of_mul_right _ this
    exact (Nat.modEq_zero_iff_dvd).1 (h.trans ((Nat.modEq_zero_iff_dvd).2 dvd_rfl))
  have hdivW : ∀ l, r l ^ 2 ∣ W := fun l => Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hrM l) 2) Q
  have hdivAW : ∀ l, r l ∣ A l * W := fun l =>
    Dvd.dvd.mul_left ((dvd_pow_self (r l) two_ne_zero).trans (hdivW l)) _
  set a : Fin k → ℕ := fun l => A l * W / r l with ha
  set b : Fin k → ℕ := fun l => (A l * ν + 1) / r l with hb
  have hra : ∀ l, r l * a l = A l * W := fun l => Nat.mul_div_cancel' (hdivAW l)
  have hrb : ∀ l, r l * b l = A l * ν + 1 := fun l => Nat.mul_div_cancel' (hdivν l)
  have hab : ∀ l t, A l * (W * t + ν) + 1 = r l * (a l * t + b l) := by
    intro l t
    rw [mul_add (r l), ← mul_assoc, hra, hrb]; ring
  have hcong : ∀ l t, a l * t + b l ≡ 1 [MOD r l] := by
    intro l t
    apply Nat.ModEq.mul_left_cancel' (hr0 l).ne'
    rw [← hab, mul_one, ← pow_two]
    have h0 : A l * (W * t) ≡ 0 [MOD r l ^ 2] :=
      (Nat.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_left (Dvd.dvd.mul_right (hdivW l) t) _)
    have := h0.add (hmod l)
    rw [zero_add] at this
    rw [mul_add, add_assoc]
    exact this
  have hW0 : 0 < W := by positivity
  have hWs : Smooth D W := by
    have hMs : Smooth D M := smooth_prod _ _ (fun l _ => smooth_of_le (hr0 l) (hrD l))
    have hQs : Smooth D Q := smooth_prod _ _ (fun p hp => smooth_of_le
      (Finset.mem_filter.1 hp).2.1.pos
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hp).1)))
    rw [hW, pow_two]
    exact (hMs.mul hMs).mul hQs
  refine ⟨W, ν, a, b, ⟨hD, ?_, ?_, ?_, ?_⟩, hab⟩
  · intro l
    have : 0 < r l * a l := by rw [hra l]; exact Nat.mul_pos (hA l).1 hW0
    exact Nat.pos_of_mul_pos_left this
  · intro l t p hp hpD hpm
    by_cases hpM : p ∣ M
    · obtain ⟨i, -, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime r).1 hpM
      by_cases hil : i = l
      · subst hil
        have h1 : a i * t + b i ≡ 1 [MOD p] := Nat.ModEq.of_dvd hpi (hcong i t)
        have h2 : a i * t + b i ≡ 0 [MOD p] := (Nat.modEq_zero_iff_dvd).2 hpm
        have h3 : (1 : ℕ) ≡ 0 [MOD p] := h1.symm.trans h2
        exact hp.not_dvd_one ((Nat.modEq_zero_iff_dvd).1 h3)
      · apply no_common hdiff hil hp hpi (W * t + ν)
        · rw [hab]; exact hpi.mul_right _
        · rw [hab]; exact hpm.mul_left _
    · have hpQ : p ∣ Q := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hpD), hp, hpM⟩)
      have h1 : p ∣ A l * (W * t + ν) := by
        apply Dvd.dvd.mul_left
        exact Nat.dvd_add (Dvd.dvd.mul_right (Dvd.dvd.mul_left hpQ _) t) (Dvd.dvd.mul_right hpQ y)
      have h2 : p ∣ A l * (W * t + ν) + 1 := by rw [hab]; exact hpm.mul_left _
      exact hp.not_dvd_one ((Nat.dvd_add_right h1).1 h2)
  · intro l p hp hpa
    have hs : Smooth D (A l * W) := (smooth_of_le (hA l).1 (hAD l)).mul hWs
    rw [← hra l] at hs
    exact hs p hp (hpa.mul_left _)
  · intro i j hij p hp hpd
    have e1 : (r i : ℤ) * a i = A i * W := by exact_mod_cast hra i
    have e2 : (r j : ℤ) * a j = A j * W := by exact_mod_cast hra j
    have e3 : (r i : ℤ) * b i = A i * ν + 1 := by exact_mod_cast hrb i
    have e4 : (r j : ℤ) * b j = A j * ν + 1 := by exact_mod_cast hrb j
    have hint : ((r i : ℤ) * r j) * ((a i : ℤ) * b j - a j * b i) = (W : ℤ) * ((A i : ℤ) - A j) := by
      linear_combination ((r j : ℤ) * b j) * e1 + ((A i : ℤ) * W) * e4
        - ((r i : ℤ) * b i) * e2 - ((A j : ℤ) * W) * e3
    have h1 : (p : ℤ) ∣ (W : ℤ) * ((A i : ℤ) - A j) := hint ▸ dvd_mul_of_dvd_right hpd _
    have h2 := Int.natCast_dvd.1 h1
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h2
    rcases (Nat.Prime.dvd_mul hp).1 h2 with h | h
    · exact hWs p hp h
    · have hne : A i ≠ A j := hmono.injective.ne hij
      have hi := hAD i
      have hj := hAD j
      have hle : ((A i : ℤ) - A j).natAbs ≤ D := by omega
      have hpos : 0 < ((A i : ℤ) - A j).natAbs := by omega
      exact (Nat.le_of_dvd hpos h).trans hle

/-- The divisor-ratio computation for `n = V rj mj`, `n + 1 = U ri mi`. -/
lemma tau_eq {q : ℚ} {U V ri rj mi mj D n : ℕ} (hU : 0 < U * ri) (hV : 0 < V * rj)
    (hUD : U * ri ≤ D) (hVD : V * rj ≤ D)
    (hmi : ∀ p, p.Prime → p ≤ D → ¬ p ∣ mi) (hmj : ∀ p, p.Prime → p ≤ D → ¬ p ∣ mj)
    (hsqi : Squarefree mi) (hsqj : Squarefree mj) (hw : mi.primeFactors.card = mj.primeFactors.card)
    (hq : (((U * ri).divisors.card : ℕ) : ℚ) = q * (((V * rj).divisors.card : ℕ) : ℚ))
    (hn : n = V * rj * mj) (hn1 : n + 1 = U * ri * mi) : Erdos964.tauRatio n = q := by
  have ci : Nat.Coprime (U * ri) mi := Nat.coprime_of_dvd fun p hp h1 h2 =>
    hmi p hp ((Nat.le_of_dvd hU h1).trans hUD) h2
  have cj : Nat.Coprime (V * rj) mj := Nat.coprime_of_dvd fun p hp h1 h2 =>
    hmj p hp ((Nat.le_of_dvd hV h1).trans hVD) h2
  have hpos : 0 < (V * rj).divisors.card :=
    Finset.card_pos.2 (Nat.nonempty_divisors.2 hV.ne')
  unfold Erdos964.tauRatio
  rw [ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply, hn1, hn,
    ci.card_divisors_mul, cj.card_divisors_mul, card_divisors_squarefree hsqi,
    card_divisors_squarefree hsqj, hw]
  have h := congrArg (fun x : ℚ => (x : ℝ)) hq
  push_cast at h
  push_cast
  rw [h]
  have : ((V * rj).divisors.card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  field_simp

set_option maxHeartbeats 400000 in
theorem final : SieveStatement → SystemStatement →
    ∀ (q : ℚ), 0 < q → {n : ℕ | 0 < n ∧ Erdos964.tauRatio n = q}.Infinite := by
  intro hS hSys q hq
  obtain ⟨k0, hk0⟩ := hS
  set k := max k0 2 with hk
  obtain ⟨A, r, hA, hmono, hrr, hdiff, hcard⟩ := hSys q hq k (le_max_right _ _)
  set D := 2 * k + (∑ l, A l) * (∑ l, r l) with hD
  have hprod : ∀ i j, A i * r j ≤ D := fun i j => by
    have h1 : A i ≤ ∑ l, A l := Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : r j ≤ ∑ l, r l := Finset.single_le_sum (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
    have := Nat.mul_le_mul h1 h2
    omega
  have hAD : ∀ l, A l ≤ D := fun l => (Nat.le_mul_of_pos_right _ (hA l).2.1).trans (hprod l l)
  have hrD : ∀ l, r l ≤ D := fun l => (Nat.le_mul_of_pos_left _ (hA l).1).trans (hprod l l)
  obtain ⟨W, ν, a, b, hF, hab⟩ := normalise A r hA hmono hrr
    (fun i j hij => (hdiff i j hij).2) D (by omega) hAD hrD
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, htN, i, j, hij, hsqi, hsqj, hw⟩ := hk0 k (le_max_left _ _) a b D hF N
  obtain ⟨hdA, -, -⟩ := hdiff i j hij
  have hlt : A i < A j := hmono hij
  set d := A j - A i with hd
  have hd0 : 0 < d := by omega
  obtain ⟨V, hV⟩ := hdA
  have hAj : A j = d * (V + 1) := by rw [mul_add, mul_one, ← hV]; omega
  have hV0 : 0 < V := by
    rcases Nat.eq_zero_or_pos V with h | h
    · have := (hA i).1; rw [hV, h, mul_zero] at this; omega
    · exact h
  have hU : A j / d = V + 1 := by rw [hAj, Nat.mul_div_cancel_left _ hd0]
  have hVd : A i / d = V := by rw [hV, Nat.mul_div_cancel_left _ hd0]
  have hq' := hcard i j hij
  rw [hU, hVd] at hq'
  set x := W * t + ν with hx
  have e1 : r i * (a i * t + b i) = d * V * x + 1 := by rw [← hab, hV]
  have e2 : r j * (a j * t + b j) = d * (V + 1) * x + 1 := by rw [← hab, hAj]
  have hn1 : V * r j * (a j * t + b j) + 1 = (V + 1) * r i * (a i * t + b i) := by
    rw [mul_assoc, mul_assoc, e1, e2]; ring
  have hri := (hA i).2.1
  have hrj := (hA j).2.1
  have hUle : V + 1 ≤ A j := by rw [hAj]; exact Nat.le_mul_of_pos_left _ hd0
  have hVle : V ≤ A i := by rw [hV]; exact Nat.le_mul_of_pos_left _ hd0
  have htau := tau_eq (q := q) (D := D) (Nat.mul_pos (Nat.succ_pos V) hri) (Nat.mul_pos hV0 hrj)
    ((Nat.mul_le_mul_right _ hUle).trans (hprod j i)) ((Nat.mul_le_mul_right _ hVle).trans (hprod i j))
    (fun p hp hpD => hF.2.2.1 i t p hp hpD) (fun p hp hpD => hF.2.2.1 j t p hp hpD)
    hsqi hsqj hw hq' rfl hn1
  have hmj : t ≤ a j * t + b j := by
    have := Nat.le_mul_of_pos_left t (hF.2.1 j)
    omega
  have hnm : a j * t + b j ≤ V * r j * (a j * t + b j) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos hV0 hrj)
  exact ⟨V * r j * (a j * t + b j), ⟨by omega, htau⟩, by omega⟩

end E964.Final

theorem OMA.solution : type_of% @Erdos964.erdos_964.variants.eberhard := by
  intro q hq
  exact E964.Final.final
    (E964.Sieve.sieveStatement E964.Analytic.analyticBound
      (E964.Counting.weightBounds E964.SelbergId.selbergIdentities))
    (E964.System.systemStatement E964.Family.familyStatement) q hq
