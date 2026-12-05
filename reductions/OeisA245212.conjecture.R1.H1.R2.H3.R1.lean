import OMAReductions.R_OeisA245212_conjecture_R1_H1_R2

/-! Reduction of the odd resonant extension in A245212. Full-support tails
are excluded using a bound for the prefix divisor sum. For a proper resonant
set, stripping one outside prime power leaves an explicit finite range for
that prime power at each fixed cofactor. Credit: @avatarneil. -/

namespace OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A bound on the sum of divisors when the divisor moment lies below twice
the weighted divisor count. It controls both the full prime set and the
possible zero in the one-prime removal identity. -/
def H1 : Prop :=
  ∀ h : ℕ, 0 < h → (∑ d ∈ h.divisors, d * d.divisors.card) < 2 * (h * σ 0 h) →
    σ 1 h < 4 * h

/-- The arithmetic test for a prime q outside the resonant set. For a fixed
cofactor m, q ranges over the divisors of a positive integer and q^e is
bounded by the absolute value of an explicit integer. -/
def H2 : Prop :=
  let moment := fun h : ℕ => ∑ d ∈ h.divisors, d * d.divisors.card
  let budget := fun A : ℕ => Nat.rec (motive := fun _ => ℕ) 1
    (fun j b => max (2*b) ((2 + 2*A*2^j*b)^(j+1)))
  let ceiling := Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h) (fun k next h =>
    let r := k+1
    let A := moment h
    let D := 2 * (h * σ 0 h)
    let E := budget A r * (2*A*r*2^r + 2*σ 1 h)
    let P := max (E+1) (r*D*(σ 1 h+1)/(D-A))
    ((range (P+1)).product (range (E+1))).sup (fun b => next (h*b.1^b.2)))
  ∀ u w q e : ℕ, 1 < u → q.Prime → 0 < e →
    let m := u*w
    let n := m*q^e
    let B := ceiling n.primeFactors.card 1
    Odd n → u.Coprime (w*q^e) → w.Coprime q → u ≤ B → B < n →
    u ∣ moment u → moment u < 2*(u*σ 0 u) →
    ∀ T ⊆ w.primeFactors, ∀ non : T.Nonempty,
      moment u * (∏ p ∈ T, p) = 2*(u*σ 0 u) * (∏ p ∈ T, (p-1)) →
      T.max' non ∣ σ 0 u →
      let K := (moment m : ℤ) - ((q : ℤ)-1) * (σ 1 m : ℤ)
      let D := (q : ℤ) * (moment m : ℤ) - 2*((q : ℤ)-1) * ((m*σ 0 m : ℕ) : ℤ)
      q ∣ moment m + σ 1 m → q^e ≤ K.natAbs →
      (σ 1 (q^e) : ℤ) * K ≠ (q : ℤ)^e * ((e : ℤ)+1) * D

open scoped ArithmeticFunction.zeta

/-- `M` as the multiplicative arithmetic function `(id · τ) * ζ`. -/
lemma moment_apply (n : ℕ) :
    (ArithmeticFunction.id.pmul (σ 0) * ζ) n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  rw [mul_zeta_apply]
  simp [pmul_apply, id_apply, sigma_zero_apply]

lemma moment_mult : (ArithmeticFunction.id.pmul (σ 0) * ζ).IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

/-- `M(p^k) = ∑_{i≤k} p^i (i+1)`. -/
lemma moment_prime_pow {q : ℕ} (hq : q.Prime) (c : ℕ) :
    ∑ d ∈ (q ^ c).divisors, d * d.divisors.card = ∑ j ∈ range (c + 1), q ^ j * (j + 1) := by
  rw [Nat.sum_divisors_prime_pow hq]
  refine sum_congr rfl fun j _ => ?_
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hq]

theorem a_eq (n : ℕ) : OeisA245212.a n = 2 * ((n * n.divisors.card : ℕ) : ℤ)
    - ((∑ d ∈ n.divisors, d * d.divisors.card : ℕ) : ℤ) := by
  unfold OeisA245212.a
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : ∑ d ∈ n.divisors, ((d * d.divisors.card : ℕ) : ℤ)
      = ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)
        + (n : ℤ) * (n.divisors.card : ℤ) := by
    conv_lhs => rw [← Nat.insert_self_properDivisors hn.ne']
    rw [sum_insert Nat.self_notMem_properDivisors, add_comm]
    push_cast; rfl
  rw [Nat.cast_sum, hs]
  push_cast
  ring

lemma M_mul {m k : ℕ} (h : m.Coprime k) :
    ∑ d ∈ (m * k).divisors, d * d.divisors.card
      = (∑ d ∈ m.divisors, d * d.divisors.card) * ∑ d ∈ k.divisors, d * d.divisors.card := by
  simp only [← moment_apply]
  exact moment_mult.map_mul_of_coprime h

lemma N_mul {m k : ℕ} (h : m.Coprime k) :
    m * k * (m * k).divisors.card = m * m.divisors.card * (k * k.divisors.card) := by
  simp only [Nat.Coprime.card_divisors_mul h]
  ring

/-- `(q-1) M(q^c) = q N(q^c) - σ(q^c)` in `ℤ`. -/
lemma telescope_M {q : ℕ} (hq : q.Prime) (c : ℕ) :
    ((q : ℤ) - 1) * ((∑ d ∈ (q ^ c).divisors, d * d.divisors.card : ℕ) : ℤ)
      = q * ((q ^ c * (q ^ c).divisors.card : ℕ) : ℤ) - (σ 1 (q ^ c) : ℤ) := by
  rw [moment_prime_pow hq, ← sigma_zero_apply, sigma_zero_apply_prime_pow hq,
    sigma_one_apply_prime_pow hq]
  push_cast
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, sum_range_succ (fun j => (q : ℤ) ^ j), mul_add, ih]
    push_cast
    ring

/-- A multiplicative `ℕ`-valued function is the product of its prime-power values. -/
lemma mult_prod {g : ArithmeticFunction ℕ} (hg : g.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    g n = ∏ p ∈ n.primeFactors, g (p ^ n.factorization p) := by
  rw [hg.multiplicative_factorization _ hn, Finsupp.prod, Nat.support_factorization]

/- ## The normalized product identity -/

theorem product_identity {u v : ℕ} (hu : 0 < u) (hv : v ≠ 0) (hcop : u.Coprime v)
    (h : OeisA245212.a (u * v) = (σ 1 (u * v) : ℤ))
    (hres : (∑ d ∈ u.divisors, d * d.divisors.card) * ∏ p ∈ v.primeFactors, p
      = 2 * (u * σ 0 u) * ∏ p ∈ v.primeFactors, (p - 1)) :
    ((σ 1 u : ℚ) / u) * ∏ p ∈ v.primeFactors,
        (p : ℚ) * ((σ 1 (p ^ v.factorization p) : ℚ) / (p : ℚ) ^ (v.factorization p + 1)) =
      2 * (σ 0 u : ℚ) * ((∏ p ∈ v.primeFactors, ((v.factorization p : ℚ) + 1)) -
        ∏ p ∈ v.primeFactors, (((v.factorization p : ℚ) + 1) -
          (σ 1 (p ^ v.factorization p) : ℚ) / (p : ℚ) ^ (v.factorization p + 1))) := by
  set s := v.primeFactors
  set e : ℕ → ℕ := fun p => v.factorization p
  set E : ℕ → ℚ := fun p => (p : ℚ) ^ e p
  set d : ℕ → ℚ := fun p => (e p : ℚ) + 1
  set x : ℕ → ℚ := fun p => (σ 1 (p ^ e p) : ℚ) / (p : ℚ) ^ (e p + 1)
  set m : ℕ → ℚ := fun p => (p : ℚ) * (d p - x p) / ((p : ℚ) - 1)
  change ((σ 1 u : ℚ) / u) * ∏ p ∈ s, (p : ℚ) * x p = 2 * (σ 0 u : ℚ) *
    ((∏ p ∈ s, d p) - ∏ p ∈ s, (d p - x p))
  rw [a_eq, M_mul hcop, N_mul hcop, isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have hQ : 2 * (((u * u.divisors.card : ℕ) : ℚ) * ((v * v.divisors.card : ℕ) : ℚ))
      - ((∑ d ∈ u.divisors, d * d.divisors.card : ℕ) : ℚ)
        * ((∑ d ∈ v.divisors, d * d.divisors.card : ℕ) : ℚ)
      = (σ 1 u : ℚ) * (σ 1 v : ℚ) := by
    exact_mod_cast h
  have pp : ∀ p ∈ s, (1 : ℚ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hEne : ∀ p ∈ s, E p ≠ 0 := fun p hp => pow_ne_zero _ (by linarith [pp p hp])
  have hN : ∀ p ∈ s, ((p ^ e p * (p ^ e p).divisors.card : ℕ) : ℚ) = E p * d p := fun p hp => by
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    push_cast; rfl
  have hS : ∀ p ∈ s, (σ 1 (p ^ e p) : ℚ) = E p * ((p : ℚ) * x p) := fun p hp => by
    have h1 : (p : ℚ) ^ (e p + 1) ≠ 0 := pow_ne_zero _ (by linarith [pp p hp])
    simp only [E, x]
    field_simp
    ring
  have hM : ∀ p ∈ s, ((∑ d ∈ (p ^ e p).divisors, d * d.divisors.card : ℕ) : ℚ) = E p * m p :=
    fun p hp => by
      have ht := telescope_M (Nat.prime_of_mem_primeFactors hp) (e p)
      have ht' : ((p : ℚ) - 1) * ((∑ d ∈ (p ^ e p).divisors, d * d.divisors.card : ℕ) : ℚ) =
          p * ((p ^ e p * (p ^ e p).divisors.card : ℕ) : ℚ) - (σ 1 (p ^ e p) : ℚ) := by
        exact_mod_cast ht
      rw [hN p hp, hS p hp] at ht'
      have h1 : (p : ℚ) - 1 ≠ 0 := by linarith [pp p hp]
      simp only [m]
      field_simp
      linear_combination ht'
  have hNv : ((v * v.divisors.card : ℕ) : ℚ) = (∏ p ∈ s, E p) * ∏ p ∈ s, d p := by
    have hf : ∀ n, n * n.divisors.card = (ArithmeticFunction.id.pmul (σ 0)) n := fun n => by
      simp [pmul_apply, sigma_zero_apply]
    rw [hf, mult_prod (isMultiplicative_id.pmul isMultiplicative_sigma) hv, ← prod_mul_distrib]
    push_cast
    exact prod_congr rfl fun p hp => by rw [← hf]; exact hN p hp
  have hMv : ((∑ d ∈ v.divisors, d * d.divisors.card : ℕ) : ℚ)
      = (∏ p ∈ s, E p) * ∏ p ∈ s, m p := by
    rw [← moment_apply, mult_prod moment_mult hv, ← prod_mul_distrib]
    push_cast
    exact prod_congr rfl fun p hp => by rw [moment_apply]; exact hM p hp
  have hSv : (σ 1 v : ℚ) = (∏ p ∈ s, E p) * ∏ p ∈ s, (p : ℚ) * x p := by
    rw [mult_prod isMultiplicative_sigma hv, ← prod_mul_distrib]; push_cast
    exact prod_congr rfl hS
  have hm : ∏ p ∈ s, m p = (∏ p ∈ s, (p : ℚ)) * (∏ p ∈ s, (d p - x p)) /
      ∏ p ∈ s, ((p : ℚ) - 1) := by
    simp only [m]; rw [prod_div_distrib, prod_mul_distrib]
  have hNu : ((u * u.divisors.card : ℕ) : ℚ) = (u : ℚ) * (σ 0 u : ℚ) := by
    rw [sigma_zero_apply]; push_cast; ring
  have hres' : ((∑ d ∈ u.divisors, d * d.divisors.card : ℕ) : ℚ) * ∏ p ∈ s, (p : ℚ)
      = 2 * ((u * u.divisors.card : ℕ) : ℚ) * ∏ p ∈ s, ((p : ℚ) - 1) := by
    have : (((∑ d ∈ u.divisors, d * d.divisors.card) * ∏ p ∈ s, p : ℕ) : ℚ)
        = ((2 * (u * σ 0 u) * ∏ p ∈ s, (p - 1) : ℕ) : ℚ) := by
      rw [hres]
    push_cast at this
    rw [prod_congr rfl fun p hp => Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le] at this
    push_cast at this
    rw [hNu]
    push_cast
    exact this
  have hP1 : ∏ p ∈ s, ((p : ℚ) - 1) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => by linarith [pp p hp]
  have key : ((∑ d ∈ u.divisors, d * d.divisors.card : ℕ) : ℚ) * ∏ p ∈ s, m p
      = 2 * ((u * u.divisors.card : ℕ) : ℚ) * ∏ p ∈ s, (d p - x p) := by
    rw [hm, mul_div_assoc', div_eq_iff hP1, ← mul_assoc, hres']; ring
  have hV : ∏ p ∈ s, E p ≠ 0 := prod_ne_zero_iff.mpr hEne
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  rw [hNv, hMv, hSv] at hQ
  rw [div_mul_eq_mul_div, div_eq_iff hu']
  apply mul_left_cancel₀ hV
  set V := ∏ p ∈ s, E p
  set D := ∏ p ∈ s, d p
  set L := ∏ p ∈ s, (d p - x p)
  linear_combination (-1 : ℚ) * hQ - V * key + 2 * V * (D - L) * hNu

/- ## Local facts and the largest-prime argument -/

/-- Local bound `p x ≤ d - x` for an odd prime `p ≥ 3` with exponent `e ≥ 1`. -/
lemma local_le {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) :
    (p : ℚ) * ((σ 1 (p ^ e) : ℚ) / (p : ℚ) ^ (e + 1)) ≤
      ((e : ℚ) + 1) - (σ 1 (p ^ e) : ℚ) / (p : ℚ) ^ (e + 1) := by
  have hP3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have he' : (1 : ℚ) ≤ e := by exact_mod_cast he
  have hS : (σ 1 (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [sigma_one_apply_prime_pow hp]; push_cast; exact geom_sum_mul _ _
  have hQ1 : (1 : ℚ) ≤ (p : ℚ) ^ (e + 1) := one_le_pow₀ (by linarith)
  have hQ0 : (0 : ℚ) < (p : ℚ) ^ (e + 1) := by linarith
  set S := (σ 1 (p ^ e) : ℚ)
  set Q := (p : ℚ) ^ (e + 1)
  have hS0 : 0 ≤ S := by positivity
  rw [← sub_nonneg]
  have : ((e : ℚ) + 1) - S / Q - p * (S / Q) = (((e : ℚ) + 1) * Q - (p + 1) * S) / Q := by
    field_simp; ring
  rw [this]
  apply div_nonneg _ hQ0.le
  have h2 : ((p : ℚ) + 1) * S * ((p : ℚ) - 1) ≤ ((e : ℚ) + 1) * Q * ((p : ℚ) - 1) := by
    rw [mul_assoc, hS]
    nlinarith [mul_le_mul_of_nonneg_right he' (mul_nonneg (by linarith) hQ0.le : (0 : ℚ) ≤ ((p : ℚ) - 1) * Q)]
  have := le_of_mul_le_mul_right h2 (by linarith : (0 : ℚ) < (p : ℚ) - 1)
  linarith

/-- When the resonant set exhausts the tail, its largest prime exceeds `τ/2`. -/
theorem fullSupportBound {s : Finset ℕ} {q : ℕ} (hq : q ∈ s)
    (d x : ℕ → ℚ) (τ ρ : ℚ) (hτ : 0 < τ) (hρ : ρ < 4)
    (hx : ∀ p ∈ s, 0 < x p) (hp : ∀ p ∈ s, 0 < p)
    (hd : ∀ p ∈ s, p * x p ≤ d p - x p)
    (eqn : ρ * (∏ p ∈ s, p * x p) =
      2 * τ * ((∏ p ∈ s, d p) - (∏ p ∈ s, (d p - x p)))) :
    τ / 2 < q := by
  let r := s.erase q
  let D := ∏ p ∈ r, d p
  let L := ∏ p ∈ r, (d p - x p)
  let P := ∏ p ∈ r, p * x p
  have sub : r ⊆ s := erase_subset q s
  have pp (p) (h : p ∈ s) : (0 : ℚ) < p := by exact_mod_cast hp p h
  have px (p) (h : p ∈ s) : 0 < (p : ℚ) * x p := mul_pos (pp p h) (hx p h)
  have hl (p) (h : p ∈ s) : 0 ≤ d p - x p := (px p h).le.trans (hd p h)
  have ppos : 0 < P := prod_pos fun p h => px p (sub h)
  have p_le : P ≤ L := prod_le_prod (fun p h => (px p (sub h)).le) (fun p h => hd p (sub h))
  have l_le : L ≤ D := prod_le_prod (fun p h => hl p (sub h))
    (fun p h => sub_le_self _ (hx p (sub h)).le)
  have splitEq : ρ * ((q * x q) * P) =
      2 * τ * (d q * D - (d q - x q) * L) := by
    dsimp only [P,D,L,r]
    rw [mul_prod_erase _ (fun p : ℕ => (p : ℚ) * x p) hq, mul_prod_erase _ d hq, mul_prod_erase _ (fun p => d p - x p) hq]
    exact eqn
  have dq : 0 ≤ d q := by linarith [hl q hq, hx q hq]
  have bound : x q * P ≤ d q * D - (d q - x q) * L := by
    nlinarith only [mul_nonneg dq (sub_nonneg.mpr l_le),
      mul_nonneg (hx q hq).le (sub_nonneg.mpr p_le)]
  have t := mul_le_mul_of_nonneg_left bound (by linarith : 0 ≤ 2 * τ)
  rw [← splitEq] at t
  have key : 2 * τ ≤ ρ * q := by
    apply le_of_mul_le_mul_right _ (mul_pos (hx q hq) ppos)
    linarith only [show (2 * τ) * (x q * P) ≤ (ρ * q) * (x q * P) by linarith only [t,show ρ * ((q * x q) * P) = (ρ * q) * (x q * P) by ring]]
  linarith [mul_lt_mul_of_pos_right hρ (pp q hq)]

/-- `r ∤ M(r^k)`, so `r^k ∤ M(r^k)` for `k ≥ 1`. -/
lemma not_prime_pow_dvd {r k : ℕ} (hr : r.Prime) (hk : 1 ≤ k) :
    ¬ r ^ k ∣ ∑ d ∈ (r ^ k).divisors, d * d.divisors.card := by
  intro h
  have h' : r ∣ ∑ d ∈ (r ^ k).divisors, d * d.divisors.card :=
    (dvd_pow_self r (by omega)).trans h
  rw [moment_prime_pow hr, sum_range_succ'] at h'
  simp only [pow_zero, zero_add, one_mul] at h'
  have : r ∣ ∑ j ∈ range k, r ^ (j + 1) * (j + 1 + 1) :=
    dvd_sum fun j _ => (dvd_pow_self r (by omega)).mul_right _
  have := (Nat.dvd_add_right this).mp h'
  exact hr.one_lt.ne' (Nat.dvd_one.mp this)

/-- If `τ(u)` is prime then `u = r^k` with `r` prime and `k ≥ 1`. -/
lemma prime_pow_of_card_prime {u : ℕ} (hu : 1 < u) (hq : (σ 0 u).Prime) :
    ∃ r k, r.Prime ∧ 1 ≤ k ∧ u = r ^ k := by
  have hu0 : u ≠ 0 := by omega
  set r := u.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  set k := u.factorization r
  have hk : 1 ≤ k := hr.factorization_pos_of_dvd hu0 (Nat.minFac_dvd u)
  set m := u / r ^ k
  have hum : r ^ k * m = u := Nat.ordProj_mul_ordCompl_eq_self u r
  have hcop : (r ^ k).Coprime m := (Nat.coprime_ordCompl hr hu0).pow_left k
  have hm0 : m ≠ 0 := by rintro h; rw [h, mul_zero] at hum; omega
  have hτ : σ 0 u = (k + 1) * σ 0 m := by
    rw [← hum, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_zero_apply_prime_pow hr]
  rw [hτ] at hq
  rcases Nat.prime_mul_iff.mp hq with ⟨_, h1⟩ | ⟨_, h1⟩
  · refine ⟨r, k, hr, hk, ?_⟩
    rw [sigma_zero_apply, Finset.card_eq_one] at h1
    obtain ⟨a, ha⟩ := h1
    have h1m : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm0
    have hmm : m ∈ m.divisors := Nat.mem_divisors_self m hm0
    rw [ha, mem_singleton] at h1m hmm
    rw [← hum, hmm, ← h1m, mul_one]
  · omega

theorem full_support_with_bound {u v : ℕ} (hu : 1 < u) (hv : 1 < v) (hodd : Odd (u * v))
    (hcop : u.Coprime v) (hdiv : u ∣ ∑ d ∈ u.divisors, d * d.divisors.card)
    (hfour : σ 1 u < 4 * u)
    (non : v.primeFactors.Nonempty)
    (hres : (∑ d ∈ u.divisors, d * d.divisors.card) * ∏ p ∈ v.primeFactors, p
      = 2 * (u * σ 0 u) * ∏ p ∈ v.primeFactors, (p - 1))
    (hmax : v.primeFactors.max' non ∣ σ 0 u) :
    OeisA245212.a (u * v) ≠ (σ 1 (u * v) : ℤ) := by
  intro h
  have hu0 : 0 < u := by omega
  have hv0 : v ≠ 0 := by omega
  have hvodd : Odd v := Nat.Odd.of_mul_right hodd
  set s := v.primeFactors
  set q := s.max' non
  have hqs : q ∈ s := max'_mem s non
  have hp3 : ∀ p ∈ s, 3 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpo : Odd p := Odd.of_dvd_nat hvodd (Nat.dvd_of_mem_primeFactors hp)
    have := hpr.two_le
    rcases hpo with ⟨k, hk⟩; omega
  have hτ0 : 0 < σ 0 u := by
    rw [sigma_zero_apply]; exact card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu0.ne'⟩
  have hbound := fullSupportBound hqs
    (fun p => ((v.factorization p : ℚ) + 1))
    (fun p => (σ 1 (p ^ v.factorization p) : ℚ) / (p : ℚ) ^ (v.factorization p + 1))
    (σ 0 u : ℚ) ((σ 1 u : ℚ) / u)
    (by exact_mod_cast hτ0)
    (by
      rw [div_lt_iff₀ (by exact_mod_cast hu0)]
      exact_mod_cast hfour)
    (fun p hp => by
      have : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have : (0 : ℕ) < σ 1 (p ^ v.factorization p) := by
        rw [sigma_one_apply]; exact sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)⟩
      positivity)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    (fun p hp => local_le (Nat.prime_of_mem_primeFactors hp) (hp3 p hp)
      ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hv0
        (Nat.dvd_of_mem_primeFactors hp)))
    (product_identity hu0 hv0 hcop h hres)
  obtain ⟨k, hk⟩ := hmax
  have hk1 : k = 1 := by
    have hq0 : 0 < q := (Nat.prime_of_mem_primeFactors hqs).pos
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0, mul_zero] at hk; omega
      · exact h0
    have : ((q * k : ℕ) : ℚ) / 2 < q := by rw [← hk]; exact hbound
    push_cast at this
    have : (q : ℚ) * k < 2 * q := by linarith
    have : q * k < 2 * q := by exact_mod_cast this
    have : k < 2 := by nlinarith
    omega
  rw [hk1, mul_one] at hk
  have hqp : (σ 0 u).Prime := hk ▸ Nat.prime_of_mem_primeFactors hqs
  obtain ⟨r, j, hr, hj, rfl⟩ := prime_pow_of_card_prime hu hqp
  exact not_prime_pow_dvd hr hj hdiv

lemma ext_telescope (q : ℤ) (c : ℕ) :
    (q - 1) * ∑ j ∈ range (c + 1), q ^ j * ((j : ℤ) + 1)
      = q * (q ^ c * ((c : ℤ) + 1)) - ∑ j ∈ range (c + 1), q ^ j := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, sum_range_succ (fun j => q ^ j), mul_add, ih]
    push_cast
    ring

lemma ext_sigma_prime_pow_coprime {q : ℕ} (hq : q.Prime) (c : ℕ) :
    (q ^ c).Coprime (σ 1 (q ^ c)) := by
  apply Nat.Coprime.pow_left
  rw [sigma_one_apply_prime_pow hq, sum_range_succ']
  simp only [pow_zero]
  have : ∑ j ∈ range c, q ^ (j + 1) = q * ∑ j ∈ range c, q ^ j := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => pow_succ' q j
  rw [this, Nat.coprime_comm, Nat.coprime_mul_left_add_left]
  exact Nat.coprime_one_left q

/-- **Extension identity.** For `q` prime, `m` coprime to `q`, `a(m q^c) = σ(m q^c)`:
the integer identity `σ(q^c) K = q^c (c+1) (q M(m) - 2(q-1) m τ(m))` with
`K = M(m) - (q-1) σ(m)`, plus `q^c ∣ K` and (for `c > 0`) `q ∣ M(m) + σ(m)`. -/
theorem extension_identity {m q c : ℕ} (hq : q.Prime) (hmq : m.Coprime q)
    (h : OeisA245212.a (m * q ^ c) = (σ 1 (m * q ^ c) : ℤ)) :
    let Mm : ℤ := ((∑ d ∈ m.divisors, d * d.divisors.card : ℕ) : ℤ)
    (σ 1 (q ^ c) : ℤ) * (Mm - ((q : ℤ) - 1) * (σ 1 m : ℤ))
        = (q : ℤ) ^ c * ((c : ℤ) + 1)
            * ((q : ℤ) * Mm - 2 * ((q : ℤ) - 1) * (m : ℤ) * (m.divisors.card : ℤ)) ∧
      (q : ℤ) ^ c ∣ Mm - ((q : ℤ) - 1) * (σ 1 m : ℤ) ∧
      (0 < c → (q : ℤ) ∣ Mm + (σ 1 m : ℤ)) := by
  intro Mm
  have hcop : m.Coprime (q ^ c) := hmq.pow_right c
  rw [a_eq, M_mul hcop, Nat.Coprime.card_divisors_mul hcop,
    isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have hMq : ((∑ d ∈ (q ^ c).divisors, d * d.divisors.card : ℕ) : ℤ)
      = ∑ j ∈ range (c + 1), (q : ℤ) ^ j * ((j : ℤ) + 1) := by
    rw [Nat.sum_divisors_prime_pow hq]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hq]
    push_cast; ring
  have hτq : ((q ^ c).divisors.card : ℤ) = (c : ℤ) + 1 := by
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hq]; push_cast; ring
  have hSq : ((σ 1 (q ^ c) : ℕ) : ℤ) = ∑ j ∈ range (c + 1), (q : ℤ) ^ j := by
    rw [sigma_one_apply_prime_pow hq]; push_cast; rfl
  have hT := ext_telescope (q : ℤ) c
  push_cast at h hMq
  rw [hMq, hτq, hSq] at h
  have key : (σ 1 (q ^ c) : ℤ) * (Mm - ((q : ℤ) - 1) * (σ 1 m : ℤ))
      = (q : ℤ) ^ c * ((c : ℤ) + 1)
          * ((q : ℤ) * Mm - 2 * ((q : ℤ) - 1) * (m : ℤ) * (m.divisors.card : ℤ)) := by
    simp only [Mm]
    rw [hSq]
    push_cast
    linear_combination ((q : ℤ) - 1) * h
      + (∑ x ∈ m.divisors, (x : ℤ) * (x.divisors.card : ℤ)) * hT
  have hdvd : (q : ℤ) ^ c ∣ Mm - ((q : ℤ) - 1) * (σ 1 m : ℤ) := by
    have hc : IsCoprime ((q : ℤ) ^ c) (σ 1 (q ^ c) : ℤ) := by
      have := Nat.isCoprime_iff_coprime.mpr (ext_sigma_prime_pow_coprime hq c)
      simpa using this
    exact hc.dvd_of_dvd_mul_left ⟨((c : ℤ) + 1)
      * ((q : ℤ) * Mm - 2 * ((q : ℤ) - 1) * (m : ℤ) * (m.divisors.card : ℤ)), by rw [key]; ring⟩
  refine ⟨key, hdvd, fun hc => ?_⟩
  have h1 : (q : ℤ) ∣ Mm - ((q : ℤ) - 1) * (σ 1 m : ℤ) :=
    (dvd_pow_self (q : ℤ) hc.ne').trans hdvd
  have : Mm + (σ 1 m : ℤ) = (Mm - ((q : ℤ) - 1) * (σ 1 m : ℤ)) + (q : ℤ) * (σ 1 m : ℤ) := by ring
  rw [this]
  exact h1.add (dvd_mul_right _ _)

lemma removal_certificate {m q c : ℕ} (hq : q.Prime) (hc : 0 < c) (hmq : m.Coprime q)
    (h : OeisA245212.a (m*q^c) = (σ 1 (m*q^c) : ℤ)) :
    let A := ∑ d ∈ m.divisors, d*d.divisors.card
    let K := (A : ℤ) - ((q : ℤ)-1) * (σ 1 m : ℤ)
    let D := (q : ℤ) * A - 2*((q : ℤ)-1) * ((m*σ 0 m : ℕ) : ℤ)
    (σ 1 (q^c) : ℤ)*K = (q : ℤ)^c*((c : ℤ)+1)*D ∧ (q : ℤ)^c ∣ K ∧ q ∣ A + σ 1 m := by
  dsimp only
  obtain ⟨key, power, prime⟩ := extension_identity hq hmq h
  refine ⟨?_, power, ?_⟩
  · simpa only [sigma_zero_apply, Nat.cast_mul, mul_assoc] using key
  · exact_mod_cast prime hc

theorem exists_prime_outside_extract {v : ℕ} (hv : 0 < v) {T : Finset ℕ}
    (hT : T ⊆ v.primeFactors) (hne : T ≠ v.primeFactors) :
    ∃ q e w : ℕ, q.Prime ∧ q ∉ T ∧ 0 < e ∧ v = w * q ^ e ∧ w.Coprime q ∧
      T ⊆ w.primeFactors := by
  obtain ⟨q, hqv, hqT⟩ : ∃ q ∈ v.primeFactors, q ∉ T := by
    by_contra h
    push Not at h
    exact hne (Finset.Subset.antisymm hT h)
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqv
  have hqd : q ∣ v := Nat.dvd_of_mem_primeFactors hqv
  have hv0 : v ≠ 0 := hv.ne'
  refine ⟨q, v.factorization q, v / q ^ v.factorization q, hq, hqT, ?_, ?_, ?_, ?_⟩
  · exact hq.factorization_pos_of_dvd hv0 hqd
  · exact (Nat.div_mul_cancel (Nat.ordProj_dvd v q)).symm
  · exact (Nat.coprime_ordCompl hq hv0).symm
  · intro p hp
    have hpv := hT hp
    have hpq : p ≠ q := fun h => hqT (h ▸ hp)
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hpv
    rw [Nat.mem_primeFactors]
    refine ⟨hp', ?_, (Nat.ordCompl_pos q hv0).ne'⟩
    have hpd : p ∣ v := Nat.dvd_of_mem_primeFactors hpv
    have hcop : p.Coprime (q ^ v.factorization q) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp' hq).mpr hpq)
    have : p ∣ v / q ^ v.factorization q * q ^ v.factorization q := by
      rwa [Nat.div_mul_cancel (Nat.ordProj_dvd v q)]
    exact hcop.dvd_of_dvd_mul_right this
lemma odd_sigma_iff {m : ℕ} (hm : Odd m) :
    Odd (σ 1 m) ↔ Odd m.divisors.card := by
  rw [sigma_one_apply, Finset.odd_sum_iff_odd_card_odd (fun i : ℕ => i)]
  rw [Finset.filter_true_of_mem (fun d hd => hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd))]

/-- If both coefficients in the removal identity vanished, sigma would be
less than four times m and the odd prime q would exhaust its divisor count.
The resulting parity of the divisor sum contradicts the same identity. -/
lemma nonzero_coefficient {m q c A : ℕ} (hm : Odd m) (hq : q.Prime) (ho : Odd q)
    (hcop : m.Coprime q)
    (bound : A < 2 * (m * m.divisors.card) → σ 1 m < 4 * m)
    (key : (σ 1 (q^c) : ℤ) * ((A : ℤ) - ((q : ℤ)-1)*(σ 1 m : ℤ)) =
      (q : ℤ)^c*((c : ℤ)+1)*((q : ℤ)*A - 2*((q : ℤ)-1)*((m*m.divisors.card : ℕ) : ℤ))) :
    (A : ℤ) - ((q : ℤ)-1) * (σ 1 m : ℤ) ≠ 0 := by
  intro hz
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hs := sigma_pos 1 m hm0
  have ht : 0 < m.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℤ) < q := by exact_mod_cast hq.one_lt
  have hmult : (0 : ℤ) < (q : ℤ)^c*((c : ℤ)+1) := by positivity
  rw [hz, mul_zero] at key
  have hD := (mul_eq_zero.mp key.symm).resolve_left hmult.ne'
  have hz' := sub_eq_zero.mp hz
  have eq1 : (q : ℤ) * (σ 1 m : ℤ) = 2 * ((m*m.divisors.card : ℕ) : ℤ) := by
    apply mul_left_cancel₀ (sub_pos.mpr hq1).ne' (a := (q : ℤ) - 1)
    rw [hz'] at hD
    linear_combination hD
  have eqn : q * σ 1 m = 2 * (m * m.divisors.card) := by exact_mod_cast eq1
  have hsum : A + σ 1 m = 2 * (m * m.divisors.card) := by
    exact_mod_cast (show (A : ℤ) + σ 1 m = 2 * ((m*m.divisors.card : ℕ) : ℤ) by
      rw [hz', ← eq1]; ring)
  have hslt := bound (by omega)
  have hq2 : q.Coprime 2 := by
    rw [Nat.coprime_comm, Nat.coprime_two_left]; exact ho
  have hd : q ∣ m.divisors.card :=
    hcop.symm.dvd_of_dvd_mul_left (hq2.dvd_of_dvd_mul_left ⟨_, eqn.symm⟩)
  have htlt : m.divisors.card < q * 2 := by
    have h := Nat.mul_lt_mul_of_pos_left hslt hq.pos
    rw [eqn] at h
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * m)
    nlinarith only [h]
  obtain ⟨k, hk⟩ := hd
  have hk1 : k = 1 := by
    rw [hk] at ht htlt
    have := Nat.lt_of_mul_lt_mul_left htlt
    rcases k with _ | k
    · simp at ht
    · omega
  rw [hk1, mul_one] at hk
  have hso : Odd (σ 1 m) := (odd_sigma_iff hm).mpr (hk ▸ ho)
  have := ho.mul hso
  rw [eqn] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two.mul_right _)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H1_R2.H3 := by
  intro growth exclude
  unfold OMA.R_OeisA245212_conjecture_R1_H1_R2.H3
  intro moment budget ceiling u v hu hv odd cop B small large dvd lt T sub non hit divides eqn
  by_cases full : T = v.primeFactors
  · subst T
    exact full_support_with_bound hu hv odd cop dvd (growth u (by omega) lt) non hit divides eqn
  obtain ⟨q, e, w, hq, _, he, hw, hwq, tw⟩ :=
    exists_prime_outside_extract (by omega : 0 < v) sub full
  subst v
  let m := u * w
  have qdw : q ∣ w * q ^ e := dvd_mul_of_dvd_right (dvd_pow_self q he.ne') w
  have mq : m.Coprime q := Nat.coprime_mul_iff_left.mpr ⟨cop.coprime_dvd_right qdw, hwq⟩
  have oq : Odd q := (Nat.Odd.of_mul_right odd).of_dvd_nat qdw
  have on : Odd (m * q ^ e) := by simpa only [m, Nat.mul_assoc] using odd
  have om := Nat.Odd.of_mul_left on
  have sol : OeisA245212.a (m*q^e) = (σ 1 (m*q^e) : ℤ) := by
    simpa only [m, Nat.mul_assoc] using eqn
  obtain ⟨eq, power, prime⟩ := removal_certificate hq he mq sol
  have hb : moment m < 2*(m*m.divisors.card) → σ 1 m < 4*m := by
    intro h
    exact growth m (by exact Nat.pos_of_ne_zero (fun z => by rw [z] at om; simp at om))
      (by simpa only [sigma_zero_apply] using h)
  have nz := nonzero_coefficient om hq oq mq hb (by simpa only [sigma_zero_apply] using eq)
  have absbound := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr power)
  have mag : q^e ≤ ((moment m : ℤ) - ((q : ℤ)-1) * (σ 1 m : ℤ)).natAbs := by
    simpa using absbound
  have n_eq : (u*w)*q^e = u*(w*q^e) := Nat.mul_assoc _ _ _
  apply exclude u w q e hu hq he on cop hwq
    (by change u ≤ ceiling ((u*w)*q^e).primeFactors.card 1; rw [n_eq]; exact small)
    (by change ceiling ((u*w)*q^e).primeFactors.card 1 < (u*w)*q^e; rw [n_eq]; exact large)
    dvd lt T tw non hit divides prime mag
  exact eq

end OMA.R_OeisA245212_conjecture_R1_H1_R2_H3_R1
