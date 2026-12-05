import FormalConjectures.Wikipedia.CarmichaelTotient

-- Reduction CarmichaelTotient.charmichaelTotient.R2 of Carmichael's totient function conjecture — charmichaelTotient
-- Credit: @tenfef
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Minimal-Counterexample Generalized Carmichael-Klee / Lemma G & Universal-Lift Exclusion Reduction

Passing to a minimal counterexample `n > 0` to Carmichael's totient function conjecture yields:
1. Exact 2-adic valuation `v_2(n) = 2` (`4 ∣ n` and `¬ 8 ∣ n`, using minimality of `n`),
2. `9 ∣ n` (`v_3(n) ≥ 2`),
3. Full multi-prime generalized Carmichael-Klee / Lemma G closure on the finite set `S` of primes
   with `p ^ 2 ∣ n` and their exact valuations `v(p) = v_p(n)`: for every subset `U ⊆ S` whose
   totient factors `p - 1` are supported on `S`, every sub-exponent assignment `a(r) < v(r)` for
   `r ∈ S \ U`, every cancellation factor `f` whose prime divisors lie in `S \ U`, and every
   nonempty finite set `Q` of primes satisfying
   `f * ∏ q ∈ Q, (q - 1) = (∏ p ∈ U, p ^ (v p - 1) * (p - 1)) * ∏ r ∈ S \ U, r ^ a r`,
   at least one prime `q ∈ Q` must already lie in `S`.
4. Minimal-counterexample universal-lift exclusion: no prime `p` with `1 ≤ v(p)` can have a
   universal lift for `p - 1` whose lifted preimages always miss `n` at some prime valuation `v(q)`
   (`q ≠ p`). Because `v(q) = 0` is included, exclusions bootstrap recursively: Round 0 excludes all
   Fermat primes `> 3` (`5, 17, 257, 65537, ...`), smooth universal-lift primes (`73, 97, 193, 337,
   401, 433, 577, ...`), Case I primes (`19, 37, 109, 163, 757, ...`), and Case II primes (`13, 241,
   1201, 3529, ...`); Round 1+ recursively excludes `41, 101, 601, 1801, 19681, ...` (via `v(5) = 0`),
   `2053, ...` in Case I (via `v(19) = 0`), and `157, 313, 6553, ...` in Case II (via `v(13) = 0`).

Splitting on the exhaustive 3-adic dichotomy `v_3(n) = 2` (`H1`) versus `v_3(n) ≥ 3` (`H2`)
reduces Carmichael's totient conjecture to two pure finite prime-power closure/exclusion statements
with no mention of `CarmichaelTotientFor` or Euler's totient function.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2

open Nat

/-- If every prime factor of `b` divides `a`, then `φ (a * b) = φ a * b`. -/
lemma totient_mul_of_prime_dvd {a b : ℕ} (hb : 0 < b)
    (h : ∀ p : ℕ, p.Prime → p ∣ b → p ∣ a) :
    φ (a * b) = φ a * b := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    by_cases hb1 : b = 1
    · subst hb1; simp
    · set p := b.minFac
      have hp : p.Prime := Nat.minFac_prime hb1
      have hpb : p ∣ b := Nat.minFac_dvd b
      have hpa : p ∣ a := h p hp hpb
      have hbq_pos : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb hpb) hp.pos
      have hbq_lt : b / p < b := Nat.div_lt_self hb hp.one_lt
      have hbq_mul : b / p * p = b := Nat.div_mul_cancel hpb
      have hsub : ∀ q : ℕ, q.Prime → q ∣ b / p → q ∣ a := fun q hq hq' =>
        h q hq (dvd_trans hq' (Nat.div_dvd_of_dvd hpb))
      have hih := ih (b / p) hbq_lt hbq_pos hsub
      have hmul : a * b = p * (a * (b / p)) := by
        calc
          a * b = a * (b / p * p) := by rw [hbq_mul]
          _ = p * (a * (b / p)) := by ring
      rw [hmul, Nat.totient_mul_of_prime_of_dvd hp (dvd_mul_of_dvd_left hpa (b / p)), hih]
      calc
        p * (φ a * (b / p)) = φ a * (b / p * p) := by ring
        _ = φ a * b := by rw [hbq_mul]

/-- Every positive counterexample to Carmichael's conjecture is divisible by `4`. -/
lemma four_dvd_of_not_carmichael {n : ℕ} (hn : 0 < n)
    (hnc : ¬ CarmichaelTotient.CarmichaelTotientFor n) : 4 ∣ n := by
  have h2 : 2 ∣ n := by
    by_contra hnot2
    have hodd : Odd n := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hnot2 ⟨k, by omega⟩)
    exact hnc (CarmichaelTotient.carmichealTotientFor_odd hodd)
  rcases h2 with ⟨k, rfl⟩
  by_contra hnot4
  have hodd : Odd k := Nat.not_even_iff_odd.mp (fun ⟨t, ht⟩ => hnot4 ⟨t, by omega⟩)
  apply hnc
  refine ⟨k, by omega, ?_⟩
  rw [Nat.totient_mul (Nat.coprime_two_left.mpr hodd), Nat.totient_two, one_mul]

/-- A minimal positive counterexample to Carmichael's conjecture is not divisible by `8`. -/
lemma not_eight_dvd_of_minimal {n : ℕ} (hn : 0 < n)
    (hnc : ¬ CarmichaelTotient.CarmichaelTotientFor n)
    (hmin : ∀ k : ℕ, 0 < k → k < n → CarmichaelTotient.CarmichaelTotientFor k) :
    ¬ 8 ∣ n := by
  intro h8
  rcases h8 with ⟨t, rfl⟩
  have ht : 0 < t := by omega
  have hlt : 4 * t < 8 * t := by omega
  obtain ⟨m', hm'ne, hm'eq⟩ := hmin (4 * t) (by omega) hlt
  have h2t : 2 ∣ 4 * t := ⟨2 * t, by ring⟩
  have hphi_n : φ (8 * t) = 2 * φ (4 * t) := by
    have hsplit : 8 * t = 2 * (4 * t) := by ring
    rw [hsplit, Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2t]
  by_cases h2m : 2 ∣ m'
  · apply hnc
    refine ⟨2 * m', by omega, ?_⟩
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2m, hm'eq, hphi_n]
  · apply hnc
    refine ⟨4 * m', ?_, ?_⟩
    · intro heq
      have h2m' : 2 ∣ m' := ⟨t, by omega⟩
      exact h2m h2m'
    · have hcop : (4 : ℕ).Coprime m' := by
        have hcop2 : (2 : ℕ).Coprime m' := Nat.prime_two.coprime_iff_not_dvd.mpr h2m
        simpa using hcop2.pow_left 2
      rw [Nat.totient_mul hcop, show φ 4 = 2 by decide, hm'eq, hphi_n]

/-- Every positive counterexample to Carmichael's conjecture is divisible by `9`. -/
lemma nine_dvd_of_not_carmichael {n : ℕ} (hn : 0 < n)
    (hnc : ¬ CarmichaelTotient.CarmichaelTotientFor n) (h4 : 4 ∣ n) : 9 ∣ n := by
  have h3 : 3 ∣ n := by
    by_contra hnot3
    rcases h4 with ⟨t, rfl⟩
    have hnot3_2t : ¬ 3 ∣ 2 * t := fun hd => hnot3 (dvd_trans hd ⟨2, by ring⟩)
    have hcop : (3 : ℕ).Coprime (2 * t) := Nat.prime_three.coprime_iff_not_dvd.mpr hnot3_2t
    apply hnc
    refine ⟨3 * (2 * t), ?_, ?_⟩
    · intro heq
      exact hnot3 ⟨2 * t, heq.symm⟩
    · have hphi4t : φ (4 * t) = 2 * φ (2 * t) := by
        have hsplit : 4 * t = 2 * (2 * t) := by ring
        rw [hsplit, Nat.totient_mul_of_prime_of_dvd Nat.prime_two ⟨t, by ring⟩]
      rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three, hphi4t]
  rcases h3 with ⟨k, rfl⟩
  by_contra hnot9
  have hnot3k : ¬ 3 ∣ k := fun ⟨t, ht⟩ => hnot9 ⟨t, by rw [ht]; ring⟩
  have h4k : 4 ∣ k := (show (4 : ℕ).Coprime 3 by decide).dvd_of_dvd_mul_left h4
  have h2k : 2 ∣ k := dvd_trans (by decide : 2 ∣ 4) h4k
  have hcop3k : (3 : ℕ).Coprime k := Nat.prime_three.coprime_iff_not_dvd.mpr hnot3k
  apply hnc
  refine ⟨2 * k, by omega, ?_⟩
  rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two h2k,
    Nat.totient_mul hcop3k, Nat.totient_prime Nat.prime_three]

/-- Distinct prime powers are coprime to products of powers of other primes. -/
lemma coprime_prime_pow_prod {p k : ℕ} {T : Finset ℕ} {f : ℕ → ℕ}
    (hp : p.Prime) (hT : ∀ q ∈ T, q.Prime) (hpT : p ∉ T) :
    (p ^ k).Coprime (∏ q ∈ T, q ^ f q) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hT a (Finset.mem_insert_self a s)
    have hpa : p ≠ a := fun h => hpT (h ▸ Finset.mem_insert_self a s)
    have hcop_pa : (p ^ k).Coprime (a ^ f a) :=
      ((Nat.coprime_primes hp ha).mpr hpa).pow k (f a)
    exact hcop_pa.mul_right (ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
      (fun hp' => hpT (Finset.mem_insert_of_mem hp')))

/-- Products of powers of disjoint sets of primes are coprime. -/
lemma coprime_prod_prime_pow {T₁ T₂ : Finset ℕ} {f₁ f₂ : ℕ → ℕ}
    (hT₁ : ∀ p ∈ T₁, p.Prime) (hT₂ : ∀ q ∈ T₂, q.Prime) (hdisj : Disjoint T₁ T₂) :
    (∏ p ∈ T₁, p ^ f₁ p).Coprime (∏ q ∈ T₂, q ^ f₂ q) := by
  classical
  induction T₁ using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hT₁ a (Finset.mem_insert_self a s)
    have haT₂ : a ∉ T₂ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have hdisj' : Disjoint s T₂ :=
      Finset.disjoint_left.mpr fun x hx => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hx)
    exact (coprime_prime_pow_prod ha hT₂ haT₂).mul_left
      (ih (fun p hp => hT₁ p (Finset.mem_insert_of_mem hp)) hdisj')

/-- A product of prime powers dividing `n` divides `n`. -/
lemma prod_prime_pow_dvd {T : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hd : ∀ p ∈ T, p ^ f p ∣ n) :
    (∏ p ∈ T, p ^ f p) ∣ n := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hT a (Finset.mem_insert_self a s)
    have hcop : (a ^ f a).Coprime (∏ q ∈ s, q ^ f q) :=
      coprime_prime_pow_prod ha (fun q hq => hT q (Finset.mem_insert_of_mem hq)) has
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
        (fun q hq => hd q (Finset.mem_insert_of_mem hq)))

/-- Totient of a product of positive prime powers. -/
lemma totient_prod_prime_pow {T : Finset ℕ} {f : ℕ → ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hf : ∀ p ∈ T, 0 < f p) :
    φ (∏ p ∈ T, p ^ f p) = ∏ p ∈ T, p ^ (f p - 1) * (p - 1) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ha : a.Prime := hT a (Finset.mem_insert_self a s)
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hcop : (a ^ f a).Coprime (∏ q ∈ s, q ^ f q) :=
      coprime_prime_pow_prod ha (fun q hq => hT q (Finset.mem_insert_of_mem hq)) has
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow ha hfa,
      ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
        (fun q hq => hf q (Finset.mem_insert_of_mem hq))]

/-- Totient of a product of distinct primes. -/
lemma totient_prod_primes {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime) :
    φ (∏ q ∈ Q, q) = ∏ q ∈ Q, (q - 1) := by
  have h1 : (∏ q ∈ Q, q) = ∏ q ∈ Q, q ^ (1 : ℕ) := by simp
  rw [h1, totient_prod_prime_pow hQ (fun _ _ => Nat.one_pos)]
  simp

/-- Generalized multi-prime Carmichael-Klee / Lemma G criterion: if `n > 0` is a counterexample,
`d ∣ n` with `Coprime d (n / d)`, every prime divisor of `φ d` divides `n`, `e > 0` divides `n / d`
with every prime factor of `e` dividing `(n / d) / e`, every prime factor of `f` divides `(n / d) / e`,
and `Q` is a nonempty finite set of primes with `f * ∏ q ∈ Q, (q - 1) = e * φ d`, then some
`q ∈ Q` satisfies `q ^ 2 ∣ n`. -/
lemma generalized_carmichael_klee {n d e f : ℕ} {Q : Finset ℕ}
    (hn : 0 < n) (hnc : ¬ CarmichaelTotient.CarmichaelTotientFor n)
    (hd : d ∣ n) (hcop : d.Coprime (n / d))
    (hφd : ∀ r : ℕ, r.Prime → r ∣ φ d → r ∣ n)
    (hepos : 0 < e) (hed : e ∣ n / d)
    (herad : ∀ r : ℕ, r.Prime → r ∣ e → r ∣ (n / d) / e)
    (hfrad : ∀ r : ℕ, r.Prime → r ∣ f → r ∣ (n / d) / e)
    (hQne : Q.Nonempty) (hQp : ∀ q ∈ Q, q.Prime)
    (hQeq : f * ∏ q ∈ Q, (q - 1) = e * φ d) :
    ∃ q ∈ Q, q ^ 2 ∣ n := by
  by_contra hnone
  push Not at hnone
  set r := n / d
  have hdr : d * r = n := Nat.mul_div_cancel' hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hr_dvd : r ∣ n := ⟨d, by rw [mul_comm, hdr]⟩
  have hre : r / e * e = r := Nat.div_mul_cancel hed
  have hφdpos : 0 < φ d := Nat.totient_pos.mpr hdpos
  have hfpos : 0 < f := by
    have hmul_pos : 0 < f * ∏ q ∈ Q, (q - 1) := hQeq ▸ Nat.mul_pos hepos hφdpos
    exact Nat.pos_of_mul_pos_right hmul_pos
  by_cases hdiv : ∃ q ∈ Q, q ∣ n
  · obtain ⟨q, hqQ, hqn⟩ := hdiv
    have hq : q.Prime := hQp q hqQ
    have hq2 : ¬ q ^ 2 ∣ n := hnone q hqQ
    set u := n / q
    have hqu : q * u = n := Nat.mul_div_cancel' hqn
    have hupos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with hu0 | hup
      · rw [hu0, mul_zero] at hqu; omega
      · exact hup
    have hqnu : ¬ q ∣ u := by
      intro hqu'
      apply hq2
      rcases hqu' with ⟨t, ht⟩
      exact ⟨t, by calc n = q * u := hqu.symm
        _ = q * (q * t) := by rw [ht]
        _ = q ^ 2 * t := by ring⟩
    have hqcopu : q.Coprime u := hq.coprime_iff_not_dvd.mpr hqnu
    have hqsub_pos : 0 < q - 1 := by have := hq.two_le; omega
    have hqsub_dvd : (q - 1) ∣ e * φ d := by
      rw [← hQeq]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x - 1) hqQ) f
    have hsupp : ∀ p : ℕ, p.Prime → p ∣ q - 1 → p ∣ u := by
      intro p hp hpq
      have hpeφ : p ∣ e * φ d := dvd_trans hpq hqsub_dvd
      have hpn : p ∣ n := by
        rcases hp.dvd_mul.mp hpeφ with hpe | hpφ
        · exact dvd_trans hpe (dvd_trans hed hr_dvd)
        · exact hφd p hp hpφ
      have hplt : p < q := by
        have hle := Nat.le_of_dvd hqsub_pos hpq
        have := hq.two_le
        omega
      have hpnotq : ¬ p ∣ q := fun h =>
        (Nat.ne_of_lt hplt) ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
      rw [← hqu] at hpn
      exact (hp.dvd_mul.mp hpn).resolve_left hpnotq
    apply hnc
    refine ⟨u * (q - 1), ?_, ?_⟩
    · have hlt : u * (q - 1) < u * q := Nat.mul_lt_mul_of_pos_left (by have := hq.two_le; omega) hupos
      have : u * q = n := by rw [mul_comm, hqu]
      omega
    · rw [totient_mul_of_prime_dvd hqsub_pos hsupp, mul_comm,
        ← Nat.totient_prime hq, ← Nat.totient_mul hqcopu, hqu]
  · push Not at hdiv
    set P := ∏ q ∈ Q, q
    have hre_dvd_n : r / e ∣ n := dvd_trans (Nat.div_dvd_of_dvd hed) hr_dvd
    have hPcop : P.Coprime ((r / e) * f) := by
      refine Nat.Coprime.prod_left fun q hqQ => ?_
      have hq : q.Prime := hQp q hqQ
      refine hq.coprime_iff_not_dvd.mpr fun hqrf => ?_
      rcases hq.dvd_mul.mp hqrf with hqr | hqf
      · exact hdiv q hqQ (dvd_trans hqr hre_dvd_n)
      · exact hdiv q hqQ (dvd_trans (hfrad q hq hqf) hre_dvd_n)
    obtain ⟨q₀, hq₀Q⟩ := hQne
    apply hnc
    refine ⟨P * ((r / e) * f), ?_, ?_⟩
    · intro heq
      have hq₀P : q₀ ∣ P := Finset.dvd_prod_of_mem id hq₀Q
      exact hdiv q₀ hq₀Q (heq ▸ dvd_mul_of_dvd_left hq₀P ((r / e) * f))
    · calc
        φ (P * ((r / e) * f))
            = φ P * φ ((r / e) * f) := Nat.totient_mul hPcop
        _ = (∏ q ∈ Q, (q - 1)) * (φ (r / e) * f) := by
            rw [totient_prod_primes hQp, totient_mul_of_prime_dvd hfpos hfrad]
        _ = (f * ∏ q ∈ Q, (q - 1)) * φ (r / e) := by ring
        _ = (e * φ d) * φ (r / e) := by rw [hQeq]
        _ = φ d * (φ (r / e) * e) := by ring
        _ = φ d * φ (r / e * e) := by rw [totient_mul_of_prime_dvd hepos herad]
        _ = φ d * φ r := by rw [hre]
        _ = φ (d * r) := (Nat.totient_mul hcop).symm
        _ = φ n := by rw [hdr]

/-- Exact totient scaling formula for `φ (c * m')` in terms of `c.primeFactors` and `m'.primeFactors`. -/
lemma totient_mul_eq_lift {c m' : ℕ} (hc : 0 < c) (hm' : 0 < m') :
    φ (c * m') =
      (∏ r ∈ c.primeFactors,
        if r ∈ m'.primeFactors then r ^ c.factorization r
        else r ^ (c.factorization r - 1) * (r - 1)) * φ m' := by
  classical
  set A := c.primeFactors.filter (· ∈ m'.primeFactors)
  set B := c.primeFactors.filter (· ∉ m'.primeFactors)
  set c₁ := ∏ r ∈ A, r ^ c.factorization r
  set c₂ := ∏ r ∈ B, r ^ c.factorization r
  have hc_eq : c = c₁ * c₂ := by
    have hprod : ∏ r ∈ c.primeFactors, r ^ c.factorization r = c :=
      Nat.prod_factorization_pow_eq_self hc.ne'
    rw [← hprod, ← Finset.prod_filter_mul_prod_filter_not c.primeFactors (· ∈ m'.primeFactors)]
  have hAp : ∀ r ∈ A, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hBp : ∀ r ∈ B, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1
  have hc₁_pos : 0 < c₁ := Finset.prod_pos fun r hr => pow_pos (hAp r hr).pos _
  have hc₁_supp : ∀ p : ℕ, p.Prime → p ∣ c₁ → p ∣ m' := by
    intro p hp hpc₁
    obtain ⟨r, hrA, hpr⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hpc₁
    have hreq : p = r := (Nat.prime_dvd_prime_iff_eq hp (hAp r hrA)).mp (hp.dvd_of_dvd_pow hpr)
    subst hreq
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hrA).2
  have hc₂_cop_c₁ : c₂.Coprime c₁ :=
    coprime_prod_prime_pow hBp hAp (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)
  have hc₂_cop_m' : c₂.Coprime m' := by
    refine Nat.Coprime.prod_left fun r hrB => ?_
    have hr : r.Prime := hBp r hrB
    have hrnot : r ∉ m'.primeFactors := (Finset.mem_filter.mp hrB).2
    have hndvd : ¬ r ∣ m' := fun hd => hrnot (Nat.mem_primeFactors.mpr ⟨hr, hd, hm'.ne'⟩)
    exact (hr.coprime_iff_not_dvd.mpr hndvd).pow_left _
  have hc₂_cop : c₂.Coprime (c₁ * m') := hc₂_cop_c₁.mul_right hc₂_cop_m'
  have hφc₂ : φ c₂ = ∏ r ∈ B, r ^ (c.factorization r - 1) * (r - 1) := by
    refine totient_prod_prime_pow hBp fun r hrB => ?_
    have hrF : r ∈ c.primeFactors := (Finset.mem_filter.mp hrB).1
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization c ▸ hrF))
  have hite :
      (∏ r ∈ c.primeFactors,
        if r ∈ m'.primeFactors then r ^ c.factorization r
        else r ^ (c.factorization r - 1) * (r - 1)) = c₁ * φ c₂ := by
    rw [Finset.prod_ite, hφc₂]
  calc
    φ (c * m') = φ (c₂ * (c₁ * m')) := by rw [hc_eq]; ring_nf
    _ = φ c₂ * φ (c₁ * m') := Nat.totient_mul hc₂_cop
    _ = φ c₂ * (φ m' * c₁) := by rw [mul_comm c₁ m', totient_mul_of_prime_dvd hc₁_pos hc₁_supp]
    _ = (c₁ * φ c₂) * φ m' := by ring
    _ = (∏ r ∈ c.primeFactors,
          if r ∈ m'.primeFactors then r ^ c.factorization r
          else r ^ (c.factorization r - 1) * (r - 1)) * φ m' := by rw [hite]

/-- Case I (`v_3(n) = 2`): no finite set of primes `S` with valuation `v` (`v p ≥ 2`, `v 2 = 2`,
`v 3 = 2`) satisfies both the generalized multi-prime Carmichael-Klee / Lemma G closure and
minimal-counterexample universal-lift exclusion. -/
def H1 : Prop :=
  ¬ ∃ (S : Finset ℕ) (v : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 ≤ v p) ∧ 2 ∈ S ∧ v 2 = 2 ∧ 3 ∈ S ∧ v 3 = 2 ∧
    (∀ (U Q : Finset ℕ) (a : ℕ → ℕ) (f : ℕ),
      U ⊆ S →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r ∈ S \ U, a r < v r) →
      (∀ r : ℕ, r.Prime → r ∣ f → r ∈ S \ U) →
      Q.Nonempty → (∀ q ∈ Q, q.Prime) →
      f * ∏ q ∈ Q, (q - 1) = (∏ p ∈ U, p ^ (v p - 1) * (p - 1)) * ∏ r ∈ S \ U, r ^ a r →
      ∃ q ∈ Q, q ∈ S) ∧
    (∀ p : ℕ, p.Prime → 1 ≤ v p → ¬ ∀ T : Finset ℕ, ∃ c : ℕ, 0 < c ∧
      (∏ r ∈ c.primeFactors,
        if r ∈ T then r ^ c.factorization r else r ^ (c.factorization r - 1) * (r - 1)) = p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
        ((q ∈ T ∧ v q ≤ c.factorization q) ∨ (q ∉ T ∧ c.factorization q ≠ v q)))

/-- Case II (`v_3(n) ≥ 3`): no finite set of primes `S` with valuation `v` (`v p ≥ 2`, `v 2 = 2`,
`v 3 ≥ 3`) satisfies both the generalized multi-prime Carmichael-Klee / Lemma G closure and
minimal-counterexample universal-lift exclusion. -/
def H2 : Prop :=
  ¬ ∃ (S : Finset ℕ) (v : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ 2 ≤ v p) ∧ 2 ∈ S ∧ v 2 = 2 ∧ 3 ∈ S ∧ 3 ≤ v 3 ∧
    (∀ (U Q : Finset ℕ) (a : ℕ → ℕ) (f : ℕ),
      U ⊆ S →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r ∈ S \ U, a r < v r) →
      (∀ r : ℕ, r.Prime → r ∣ f → r ∈ S \ U) →
      Q.Nonempty → (∀ q ∈ Q, q.Prime) →
      f * ∏ q ∈ Q, (q - 1) = (∏ p ∈ U, p ^ (v p - 1) * (p - 1)) * ∏ r ∈ S \ U, r ^ a r →
      ∃ q ∈ Q, q ∈ S) ∧
    (∀ p : ℕ, p.Prime → 1 ≤ v p → ¬ ∀ T : Finset ℕ, ∃ c : ℕ, 0 < c ∧
      (∏ r ∈ c.primeFactors,
        if r ∈ T then r ^ c.factorization r else r ^ (c.factorization r - 1) * (r - 1)) = p - 1 ∧
      ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
        ((q ∈ T ∧ v q ≤ c.factorization q) ∨ (q ∉ T ∧ c.factorization q ≠ v q)))

theorem main : H1 → H2 → type_of% @CarmichaelTotient.charmichaelTotient := by
  intro h1 h2
  classical
  by_contra hcontra
  have hex : ∃ n : ℕ, 0 < n ∧ ¬ CarmichaelTotient.CarmichaelTotientFor n := by
    by_contra hall
    push Not at hall
    exact hcontra fun n hn => hall n hn
  let n := Nat.find hex
  have hn_spec : 0 < n ∧ ¬ CarmichaelTotient.CarmichaelTotientFor n := Nat.find_spec hex
  have hn : 0 < n := hn_spec.1
  have hnc : ¬ CarmichaelTotient.CarmichaelTotientFor n := hn_spec.2
  have hne0 : n ≠ 0 := hn.ne'
  have hmin : ∀ k : ℕ, 0 < k → k < n → CarmichaelTotient.CarmichaelTotientFor k := by
    intro k hk hkn
    by_contra hknc
    exact Nat.find_min hex hkn ⟨hk, hknc⟩
  have h4 : 4 ∣ n := four_dvd_of_not_carmichael hn hnc
  have hnot8 : ¬ 8 ∣ n := not_eight_dvd_of_minimal hn hnc hmin
  have h9 : 9 ∣ n := nine_dvd_of_not_carmichael hn hnc h4
  set S : Finset ℕ := n.primeFactors.filter (fun p => p ^ 2 ∣ n)
  set v : ℕ → ℕ := fun p => n.factorization p
  have hmemS : ∀ p : ℕ, p ∈ S ↔ p.Prime ∧ p ^ 2 ∣ n := by
    intro p
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, _, _⟩, hp2⟩
      exact ⟨hp, hp2⟩
    · rintro ⟨hp, hp2⟩
      exact ⟨⟨hp, dvd_trans ⟨p, by ring⟩ hp2, hne0⟩, hp2⟩
  have hSp : ∀ p ∈ S, p.Prime ∧ 2 ≤ v p := by
    intro p hpS
    obtain ⟨hp, hp2⟩ := (hmemS p).mp hpS
    exact ⟨hp, (hp.pow_dvd_iff_le_factorization hne0).mp hp2⟩
  have h2S : 2 ∈ S := (hmemS 2).mpr ⟨Nat.prime_two, by simpa using h4⟩
  have hv2 : v 2 = 2 := by
    have hge : 2 ≤ v 2 := (hSp 2 h2S).2
    have hnot3 : ¬ 3 ≤ v 2 := by
      intro h3
      have h8' : 2 ^ 3 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hne0).mpr h3
      exact hnot8 (by simpa using h8')
    omega
  have h3S : 3 ∈ S := (hmemS 3).mpr ⟨Nat.prime_three, by simpa using h9⟩
  have hv3_ge : 2 ≤ v 3 := (hSp 3 h3S).2
  have hclosed :
      ∀ (U Q : Finset ℕ) (a : ℕ → ℕ) (f : ℕ),
        U ⊆ S →
        (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
        (∀ r ∈ S \ U, a r < v r) →
        (∀ r : ℕ, r.Prime → r ∣ f → r ∈ S \ U) →
        Q.Nonempty → (∀ q ∈ Q, q.Prime) →
        f * ∏ q ∈ Q, (q - 1) = (∏ p ∈ U, p ^ (v p - 1) * (p - 1)) * ∏ r ∈ S \ U, r ^ a r →
        ∃ q ∈ Q, q ∈ S := by
    intro U Q a f hUS hUphi ha hfSU hQne hQp hQeq
    set d := ∏ p ∈ U, p ^ v p
    set e := ∏ r ∈ S \ U, r ^ a r
    have hUp : ∀ p ∈ U, p.Prime := fun p hp => (hSp p (hUS hp)).1
    have hSUp : ∀ r ∈ S \ U, r.Prime := fun r hr => (hSp r (Finset.mem_sdiff.mp hr).1).1
    have hd_dvd : d ∣ n := prod_prime_pow_dvd hUp (fun p _ => Nat.ordProj_dvd n p)
    have hd_cop : d.Coprime (n / d) := by
      refine Nat.coprime_of_dvd' fun r hr hrd hrnd => ?_
      have hmem : ∃ p ∈ U, r ∣ p ^ v p := hr.prime.dvd_finsetProd_iff _ |>.mp hrd
      obtain ⟨p, hpU, hrp⟩ := hmem
      have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hUp p hpU)).mp (hr.dvd_of_dvd_pow hrp)
      subst hreq
      have hpv : r ^ v r ∣ d := Finset.dvd_prod_of_mem (fun x => x ^ v x) hpU
      have hpv1 : r ^ (v r + 1) ∣ n := by
        rw [pow_succ, ← Nat.mul_div_cancel' hd_dvd]
        exact mul_dvd_mul hpv hrnd
      have hle : v r + 1 ≤ v r := (hr.pow_dvd_iff_le_factorization hne0).mp hpv1
      omega
    have hφd_eq : φ d = ∏ p ∈ U, p ^ (v p - 1) * (p - 1) :=
      totient_prod_prime_pow hUp (fun p hp => by have := (hSp p (hUS hp)).2; omega)
    have hφd_supp : ∀ r : ℕ, r.Prime → r ∣ φ d → r ∣ n := by
      intro r hr hrφ
      rw [hφd_eq] at hrφ
      obtain ⟨p, hpU, hrp⟩ := hr.prime.dvd_finsetProd_iff _ |>.mp hrφ
      have hrS : r ∈ S := by
        rcases hr.dvd_mul.mp hrp with hrp1 | hrp2
        · have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr (hUp p hpU)).mp (hr.dvd_of_dvd_pow hrp1)
          exact hreq ▸ hUS hpU
        · exact hUphi p hpU r hr hrp2
      exact dvd_trans ⟨r, by ring⟩ ((hmemS r).mp hrS).2
    have hepos : 0 < e :=
      Finset.prod_pos fun r hr => pow_pos (hSUp r hr).pos (a r)
    set e' := ∏ r ∈ S \ U, r ^ v r
    set c := ∏ r ∈ S \ U, r ^ (v r - a r)
    have hec : e * c = e' := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt (ha r hr))]
    have he'_dvd_n : e' ∣ n := prod_prime_pow_dvd hSUp (fun r _ => Nat.ordProj_dvd n r)
    have hde'_cop : d.Coprime e' := coprime_prod_prime_pow hUp hSUp Finset.disjoint_sdiff
    have hde'_dvd : d * e' ∣ n := hde'_cop.mul_dvd_of_dvd_of_dvd hd_dvd he'_dvd_n
    have he'_dvd_nd : e' ∣ n / d := by
      rcases hde'_dvd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hn
      have : d * (n / d) = d * (e' * t) := by rw [Nat.mul_div_cancel' hd_dvd, ht, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hdpos this
    have hed : e ∣ n / d := dvd_trans ⟨c, hec.symm⟩ he'_dvd_nd
    have hc_dvd : c ∣ (n / d) / e := by
      rcases he'_dvd_nd with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have : e * ((n / d) / e) = e * (c * t) := by
        rw [Nat.mul_div_cancel' hed, ht, ← hec, mul_assoc]
      exact Nat.eq_of_mul_eq_mul_left hepos this
    have herad : ∀ r : ℕ, r.Prime → r ∣ e → r ∣ (n / d) / e := by
      intro r hr hre
      obtain ⟨s, hsSU, hrs⟩ := hr.prime.dvd_finsetProd_iff _ |>.mp hre
      have hreq : r = s := (Nat.prime_dvd_prime_iff_eq hr (hSUp s hsSU)).mp (hr.dvd_of_dvd_pow hrs)
      subst hreq
      have hpos : 1 ≤ v r - a r := by have := ha r hsSU; omega
      have hrdvd_pow : r ∣ r ^ (v r - a r) := dvd_pow_self r (by omega)
      have hrdvd_c : r ∣ c := dvd_trans hrdvd_pow (Finset.dvd_prod_of_mem (fun x => x ^ (v x - a x)) hsSU)
      exact dvd_trans hrdvd_c hc_dvd
    have hfrad : ∀ r : ℕ, r.Prime → r ∣ f → r ∣ (n / d) / e := by
      intro r hr hrf
      have hrSU : r ∈ S \ U := hfSU r hr hrf
      have hpos : 1 ≤ v r - a r := by have := ha r hrSU; omega
      have hrdvd_pow : r ∣ r ^ (v r - a r) := dvd_pow_self r (by omega)
      have hrdvd_c : r ∣ c := dvd_trans hrdvd_pow (Finset.dvd_prod_of_mem (fun x => x ^ (v x - a x)) hrSU)
      exact dvd_trans hrdvd_c hc_dvd
    have hQeq' : f * ∏ q ∈ Q, (q - 1) = e * φ d := by
      rw [hQeq, hφd_eq, mul_comm]
    obtain ⟨q, hqQ, hq2⟩ :=
      generalized_carmichael_klee hn hnc hd_dvd hd_cop hφd_supp hepos hed herad hfrad hQne hQp hQeq'
    exact ⟨q, hqQ, (hmemS q).mpr ⟨hQp q hqQ, hq2⟩⟩
  have hexcl :
      ∀ p : ℕ, p.Prime → 1 ≤ v p → ¬ ∀ T : Finset ℕ, ∃ c : ℕ, 0 < c ∧
        (∏ r ∈ c.primeFactors,
          if r ∈ T then r ^ c.factorization r else r ^ (c.factorization r - 1) * (r - 1)) = p - 1 ∧
        ∃ q : ℕ, q.Prime ∧ q ≠ p ∧
          ((q ∈ T ∧ v q ≤ c.factorization q) ∨ (q ∉ T ∧ c.factorization q ≠ v q)) := by
    intro p hp hvp1 hall
    have hpv_dvd : p ^ v p ∣ n := Nat.ordProj_dvd n p
    set u := n / p ^ v p
    have hpvu : p ^ v p * u = n := Nat.mul_div_cancel' hpv_dvd
    have hpv_gt1 : 1 < p ^ v p := one_lt_pow₀ hp.one_lt (by omega)
    have hupos : 0 < u := by
      rcases Nat.eq_zero_or_pos u with hu0 | hup
      · rw [hu0, mul_zero] at hpvu; omega
      · exact hup
    have hult : u < n := by
      have : 1 * u < p ^ v p * u := Nat.mul_lt_mul_of_pos_right hpv_gt1 hupos
      omega
    have hpnu : ¬ p ∣ u := by
      intro hpu
      have hpv1 : p ^ (v p + 1) ∣ n := by
        rw [pow_succ, ← hpvu]
        exact mul_dvd_mul_left (p ^ v p) hpu
      have hle : v p + 1 ≤ v p := (hp.pow_dvd_iff_le_factorization hne0).mp hpv1
      omega
    have hpvcopu : (p ^ v p).Coprime u := (hp.coprime_iff_not_dvd.mpr hpnu).pow_left (v p)
    have hφn : φ n = p ^ (v p - 1) * (p - 1) * φ u := by
      rw [← hpvu, Nat.totient_mul hpvcopu, Nat.totient_prime_pow hp (by omega)]
    obtain ⟨m', hm'ne, hm'eq⟩ := hmin u hupos hult
    have hm'pos : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with hm0 | hmp
      · subst hm0
        have : 0 < φ u := Nat.totient_pos.mpr hupos
        rw [← hm'eq, Nat.totient_zero] at this
        omega
      · exact hmp
    by_cases hpm' : p ∣ m'
    · obtain ⟨c, hcpos, hclift, q, hq, hqp, hqviol⟩ := hall m'.primeFactors
      set m := p ^ (v p - 1) * (c * m')
      have hφcm' : φ (c * m') = (p - 1) * φ m' := by
        rw [totient_mul_eq_lift hcpos hm'pos, hclift]
      have hφm : φ m = φ n := by
        have hsupp : ∀ r : ℕ, r.Prime → r ∣ p ^ (v p - 1) → r ∣ c * m' := by
          intro r hr hrp
          have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp)
          exact hreq ▸ dvd_mul_of_dvd_right hpm' c
        have hpv1_pos : 0 < p ^ (v p - 1) := pow_pos hp.pos _
        rw [show m = (c * m') * p ^ (v p - 1) by ring,
          totient_mul_of_prime_dvd hpv1_pos hsupp, hφcm', hm'eq, hφn]
        ring
      have hmne : m ≠ n := by
        intro hmn
        have hfac : v q = c.factorization q + m'.factorization q := by
          have hcm'_ne : c * m' ≠ 0 := (Nat.mul_pos hcpos hm'pos).ne'
          have hpv1_ne : p ^ (v p - 1) ≠ 0 := (pow_pos hp.pos _).ne'
          have h1 : n.factorization q = m.factorization q := congrArg (fun x => x.factorization q) hmn.symm
          rw [show m = p ^ (v p - 1) * (c * m') from rfl,
            Nat.factorization_mul hpv1_ne hcm'_ne, Nat.factorization_mul hcpos.ne' hm'pos.ne',
            Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply,
            hp.factorization, Finsupp.single_eq_of_ne hqp, smul_zero, zero_add] at h1
          exact h1
        rcases hqviol with ⟨hqT, hle⟩ | ⟨hqnotT, hne⟩
        · have hm'f : 0 < m'.factorization q :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization m' ▸ hqT))
          omega
        · have hndvd : ¬ q ∣ m' := fun hd => hqnotT (Nat.mem_primeFactors.mpr ⟨hq, hd, hm'pos.ne'⟩)
          have hm'f : m'.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          omega
      exact hnc ⟨m, hmne, hφm⟩
    · have hpvcopm' : (p ^ v p).Coprime m' := (hp.coprime_iff_not_dvd.mpr hpm').pow_left (v p)
      apply hnc
      refine ⟨p ^ v p * m', ?_, ?_⟩
      · intro heq
        exact hm'ne (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (heq.trans hpvu.symm))
      · rw [Nat.totient_mul hpvcopm', Nat.totient_prime_pow hp (by omega), hm'eq, hφn]
  by_cases hv3 : v 3 = 2
  · exact h1 ⟨S, v, hSp, h2S, hv2, h3S, hv3, hclosed, hexcl⟩
  · exact h2 ⟨S, v, hSp, h2S, hv2, h3S, by omega, hclosed, hexcl⟩

end OMA.R_CarmichaelTotient_charmichaelTotient_R2
