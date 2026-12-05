import OMAReductions.R_OeisA245212_conjecture_R2_H2_R1_H3_R1

/-! Odd arguments. Put `s = σ(p^k)/(p^k*(k+1))` for each prime power `p^k` exactly dividing `m`; the equation
then reads `∏ (p - s)/(p - 1) + ∏ s = 2`. The left side is affine in each `s`, and `0 ≤ s ≤ (p+1)/(2*p)`, so it is
at most its value at a corner of that box, hence at most the larger of `∏ p/(p-1)` and
`∏ (2*p+1)/(2*p) + ∏ (p+1)/(2*p)`. When `m < 2*φ(m)` both are below two. So every odd `m` with `m ≤ 2*φ(m)` is
settled, in particular every odd `m` with exactly two prime factors. What is left has `2*φ(m) < m` and is split by
rank: exactly three prime factors (then they are `3`, `5` and one of `7`, `11`, `13`), and four or more. -/
namespace OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- A product of affine functions plus a product, on a box, is bounded by its value at two corners. -/
theorem box (s P X c : ℕ → ℝ) (T : Finset ℕ) :
    (∀ i ∈ T, 0 ≤ c i ∧ 0 ≤ s i ∧ s i ≤ X i ∧ 0 ≤ P i - c i * X i) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a * ∏ i ∈ T, (P i - c i * s i) + b * ∏ i ∈ T, s i
        ≤ max (a * ∏ i ∈ T, P i) (a * ∏ i ∈ T, (P i - c i * X i) + b * ∏ i ∈ T, X i) := by
  induction T using Finset.induction_on with
  | empty =>
    intro _ a b _ _
    simp only [Finset.prod_empty, mul_one]
    exact le_max_right _ _
  | insert j T hj ih =>
    intro h a b ha hb
    have hT : ∀ i ∈ T, 0 ≤ c i ∧ 0 ≤ s i ∧ s i ≤ X i ∧ 0 ≤ P i - c i * X i :=
      fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨cj, sj0, sjX, Aj⟩ := h j (Finset.mem_insert_self j T)
    have pA : 0 ≤ ∏ i ∈ T, (P i - c i * X i) := Finset.prod_nonneg fun i hi => (hT i hi).2.2.2
    have pX : 0 ≤ ∏ i ∈ T, X i := Finset.prod_nonneg fun i hi => (hT i hi).2.1.trans (hT i hi).2.2.1
    have pAP : ∏ i ∈ T, (P i - c i * X i) ≤ ∏ i ∈ T, P i :=
      Finset.prod_le_prod (fun i hi => (hT i hi).2.2.2) fun i hi => by
        linarith [mul_nonneg (hT i hi).1 ((hT i hi).2.1.trans (hT i hi).2.2.1)]
    have pP : 0 ≤ ∏ i ∈ T, P i := pA.trans pAP
    have Pj : 0 ≤ P j := by linarith [mul_nonneg cj (sj0.trans sjX)]
    have Gj : 0 ≤ P j - c j * s j := by linarith [mul_nonneg cj (sub_nonneg.2 sjX)]
    have h1 := ih hT (a * (P j - c j * s j)) (b * s j) (mul_nonneg ha Gj) (mul_nonneg hb sj0)
    simp only [Finset.prod_insert hj]
    refine le_trans (le_of_eq (by ring)) (h1.trans (max_le ?_ ?_))
    · refine le_max_of_le_left ?_
      linarith [mul_nonneg (mul_nonneg ha (mul_nonneg cj sj0)) pP]
    · rcases le_total (b * ∏ i ∈ T, X i - a * (∏ i ∈ T, (P i - c i * X i)) * c j) 0 with hD | hD
      · refine le_max_of_le_left ?_
        linarith [mul_nonneg sj0 (sub_nonneg.2 hD), mul_nonneg (mul_nonneg ha Pj) (sub_nonneg.2 pAP)]
      · refine le_max_of_le_right ?_
        linarith [mul_nonneg (sub_nonneg.2 sjX) hD]

theorem box1 (s P X c : ℕ → ℝ) (T : Finset ℕ)
    (h : ∀ i ∈ T, 0 ≤ c i ∧ 0 ≤ s i ∧ s i ≤ X i ∧ 0 ≤ P i - c i * X i) :
    ∏ i ∈ T, (P i - c i * s i) + ∏ i ∈ T, s i
      ≤ max (∏ i ∈ T, P i) (∏ i ∈ T, (P i - c i * X i) + ∏ i ∈ T, X i) := by
  have h1 := box s P X c T h 1 1 zero_le_one zero_le_one
  simpa only [one_mul] using h1

theorem relG (p : ℝ) (k : ℕ) :
    (p-1) * ∑ i ∈ range (k+1), p^i*((i:ℝ)+1) = p*(p^k*((k:ℝ)+1)) - ∑ i ∈ range (k+1), p^i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ (fun i => p^i*((i:ℝ)+1)) (k+1), Finset.sum_range_succ (fun i => p^i) (k+1),
      mul_add, ih]
    push_cast; ring

theorem bndS (p : ℝ) (hp : 1 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    2*p*∑ i ∈ range (k+1), p^i ≤ (p+1)*(p^k*((k:ℝ)+1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    push_cast
    apply le_of_eq; ring
  | succ k hk ih =>
    rw [Finset.sum_range_succ (fun i => p^i) (k+1), mul_add, pow_succ]
    push_cast
    have y0 : 0 ≤ p^k := pow_nonneg (by linarith) k
    have k0 : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k
    have h : 0 ≤ p^k * ((p-1)*((p+1)*((k:ℝ)+1) - p)) :=
      mul_nonneg y0 (mul_nonneg (by linarith) (by nlinarith))
    linarith [ih, h]

theorem pp (p : ℝ) (k : ℕ) (h3 : 3 ≤ p) (hk : 1 ≤ k) (N S W : ℝ)
    (hN : N = p^k*((k:ℝ)+1)) (hS : S = ∑ i ∈ range (k+1), p^i)
    (hW : W = ∑ i ∈ range (k+1), p^i*((i:ℝ)+1)) :
    0 < N ∧ 0 ≤ S/N ∧ S/N ≤ (p+1)/(2*p) ∧ W = N*(p/(p-1) - 1/(p-1)*(S/N)) := by
  have p0 : 0 < p := by linarith
  have p1 : 0 < p - 1 := by linarith
  have N0 : 0 < N := by rw [hN]; positivity
  have S0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun i _ => pow_nonneg p0.le i
  have rel := relG p k
  have bd := bndS p (by linarith) k hk
  rw [← hW, ← hS, ← hN] at rel
  rw [← hS, ← hN] at bd
  refine ⟨N0, div_nonneg S0 N0.le, ?_, ?_⟩
  · rw [div_le_div_iff₀ N0 (by positivity)]; linarith
  · have n1 := p1.ne'
    have n2 := N0.ne'
    rw [eq_div_of_mul_eq n1 (by linarith : W*(p-1) = p*N - S)]
    field_simp

theorem Aval (p : ℝ) (h : 3 ≤ p) : p/(p-1) - 1/(p-1)*((p+1)/(2*p)) = (2*p+1)/(2*p) := by
  have n1 : p - 1 ≠ 0 := by intro e; linarith
  have n2 : p ≠ 0 := by intro e; linarith
  field_simp
  ring

theorem sqA (p : ℝ) (h : 3 ≤ p) : (p/(p-1) - 1/(p-1)*((p+1)/(2*p)))^2 ≤ p/(p-1) := by
  rw [Aval p h, div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith

theorem Xle (p : ℝ) (h : 3 ≤ p) : (p+1)/(2*p) ≤ 2/3 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

theorem Wmult : ((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta).IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

theorem Wev (n : ℕ) : ((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) n
    = ∑ d ∈ n.divisors, d * σ 0 d := by
  have h := coe_mul_zeta_apply (f := ArithmeticFunction.id.pmul (σ 0)) (x := n)
  simpa only [ArithmeticFunction.natCoe_nat, ArithmeticFunction.pmul_apply,
    ArithmeticFunction.id_apply] using h

theorem mprod (f : ArithmeticFunction ℕ) (hf : f.IsMultiplicative) (m : ℕ) (hm : m ≠ 0) :
    ((f m : ℕ) : ℝ) = ∏ p ∈ m.primeFactors, ((f (p^(m.factorization p)) : ℕ) : ℝ) := by
  rw [hf.multiplicative_factorization f hm, Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod]

theorem cN (p k : ℕ) (hp : p.Prime) :
    (((ArithmeticFunction.id.pmul (σ 0)) (p^k) : ℕ) : ℝ) = (p:ℝ)^k*((k:ℝ)+1) := by
  rw [ArithmeticFunction.pmul_apply, ArithmeticFunction.id_apply, sigma_zero_apply_prime_pow hp]
  push_cast; ring

theorem cS (p k : ℕ) (hp : p.Prime) : ((σ 1 (p^k) : ℕ) : ℝ) = ∑ i ∈ range (k+1), (p:ℝ)^i := by
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => Nat.cast_pow p i

theorem cW (p k : ℕ) (hp : p.Prime) :
    ((((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) (p^k) : ℕ) : ℝ)
      = ∑ i ∈ range (k+1), (p:ℝ)^i*((i:ℝ)+1) := by
  rw [Wev, Nat.sum_divisors_prime_pow hp, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sigma_zero_apply_prime_pow hp]; push_cast; ring

/-- No odd `m` with at least two prime factors and `∏ p < 2 * ∏ (p-1)` over its primes solves the equation. -/
theorem deficient (m : ℕ) (odd : Odd m) (hc : 2 ≤ m.primeFactors.card)
    (hP : ∏ p ∈ m.primeFactors, p < 2 * ∏ p ∈ m.primeFactors, (p-1)) :
    OeisA245212.a m ≠ (σ 1 m : ℤ) := by
  intro eqn
  have hm : m ≠ 0 := odd.pos.ne'
  have key := OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1.a_eq m hm
  rw [eqn] at key
  have keyN : (((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) m) + σ 1 m
      = 2 * ((ArithmeticFunction.id.pmul (σ 0)) m) := by
    rw [Wev, ArithmeticFunction.pmul_apply, ArithmeticFunction.id_apply]
    have h : ((∑ d ∈ m.divisors, d * σ 0 d : ℕ) : ℤ) + (σ 1 m : ℤ) = 2 * ((m:ℤ) * (σ 0 m : ℤ)) := by
      linarith
    exact_mod_cast h
  have keyR : ((((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) m : ℕ) : ℝ)
      + ((σ 1 m : ℕ) : ℝ) = 2 * (((ArithmeticFunction.id.pmul (σ 0)) m : ℕ) : ℝ) := by
    exact_mod_cast keyN
  rw [mprod _ Wmult m hm, mprod _ isMultiplicative_sigma m hm,
    mprod _ (isMultiplicative_id.pmul isMultiplicative_sigma) m hm] at keyR
  obtain ⟨Nf, hNf⟩ : ∃ Nf : ℕ → ℝ, ∀ p, Nf p
      = (((ArithmeticFunction.id.pmul (σ 0)) (p^(m.factorization p)) : ℕ) : ℝ) := ⟨_, fun _ => rfl⟩
  obtain ⟨Sf, hSf⟩ : ∃ Sf : ℕ → ℝ, ∀ p, Sf p = ((σ 1 (p^(m.factorization p)) : ℕ) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Wf, hWf⟩ : ∃ Wf : ℕ → ℝ, ∀ p, Wf p
      = ((((ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta) (p^(m.factorization p)) : ℕ) : ℝ) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hNf, ← hSf, ← hWf] at keyR
  have ge3 : ∀ p ∈ m.primeFactors, (3:ℝ) ≤ (p:ℝ) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    have op : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
    have h2 := pr.two_le
    have h : 3 ≤ p := by
      rcases op with ⟨u, hu⟩
      omega
    exact_mod_cast h
  have fact : ∀ p ∈ m.primeFactors, 0 < Nf p ∧ 0 ≤ Sf p / Nf p ∧ Sf p / Nf p ≤ ((p:ℝ)+1)/(2*(p:ℝ))
      ∧ Wf p = Nf p * ((p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (Sf p / Nf p)) := by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact pp (p:ℝ) (m.factorization p) (ge3 p hp)
      (pr.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)) _ _ _
      (by rw [hNf, cN p _ pr]) (by rw [hSf, cS p _ pr]) (by rw [hWf, cW p _ pr])
  have eW : ∏ p ∈ m.primeFactors, Wf p = (∏ p ∈ m.primeFactors, Nf p)
      * ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (Sf p / Nf p)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p hp => (fact p hp).2.2.2
  have eS : ∏ p ∈ m.primeFactors, Sf p
      = (∏ p ∈ m.primeFactors, Nf p) * ∏ p ∈ m.primeFactors, (Sf p / Nf p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have n := (fact p hp).1.ne'
    field_simp
  have N0 : 0 < ∏ p ∈ m.primeFactors, Nf p := Finset.prod_pos fun p hp => (fact p hp).1
  rw [eW, eS] at keyR
  have two : ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (Sf p / Nf p))
      + ∏ p ∈ m.primeFactors, (Sf p / Nf p) = 2 :=
    mul_left_cancel₀ N0.ne' (by linarith)
  have hbox : ∀ p ∈ m.primeFactors, 0 ≤ 1/((p:ℝ)-1) ∧ 0 ≤ Sf p / Nf p
      ∧ Sf p / Nf p ≤ ((p:ℝ)+1)/(2*(p:ℝ))
      ∧ 0 ≤ (p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (((p:ℝ)+1)/(2*(p:ℝ))) := by
    intro p hp
    have h3 := ge3 p hp
    refine ⟨div_nonneg zero_le_one (by linarith), (fact p hp).2.1, (fact p hp).2.2.1, ?_⟩
    rw [Aval _ h3]
    exact div_nonneg (by linarith) (by linarith)
  have bx := box1 (fun p => Sf p / Nf p) (fun p => (p:ℝ)/((p:ℝ)-1)) (fun p => ((p:ℝ)+1)/(2*(p:ℝ)))
    (fun p => 1/((p:ℝ)-1)) m.primeFactors hbox
  have q0 : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have hPr : ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1))
      = ((∏ p ∈ m.primeFactors, p : ℕ) : ℝ) / ((∏ p ∈ m.primeFactors, (p-1) : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    exact Finset.prod_congr rfl fun p hp => (Nat.cast_pred (Nat.pos_of_mem_primeFactors hp)).symm
  have bP : ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1)) < 2 := by
    rw [hPr, div_lt_iff₀ (by exact_mod_cast q0)]
    exact_mod_cast hP
  have A0 : 0 ≤ ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (((p:ℝ)+1)/(2*(p:ℝ)))) :=
    Finset.prod_nonneg fun p hp => (hbox p hp).2.2.2
  have hA2 : (∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (((p:ℝ)+1)/(2*(p:ℝ)))))^2
      ≤ ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1)) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun p _ => sq_nonneg _) fun p hp => sqA _ (ge3 p hp)
  have bA : ∏ p ∈ m.primeFactors, ((p:ℝ)/((p:ℝ)-1) - 1/((p:ℝ)-1) * (((p:ℝ)+1)/(2*(p:ℝ)))) < 3/2 := by
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_le_mul hn hn (by norm_num) A0]
  have bX : ∏ p ∈ m.primeFactors, (((p:ℝ)+1)/(2*(p:ℝ))) ≤ 4/9 := by
    have h1 : ∏ p ∈ m.primeFactors, (((p:ℝ)+1)/(2*(p:ℝ))) ≤ ∏ _p ∈ m.primeFactors, (2/3 : ℝ) :=
      Finset.prod_le_prod (fun p hp => (hbox p hp).2.1.trans (hbox p hp).2.2.1)
        fun p hp => Xle _ (ge3 p hp)
    rw [Finset.prod_const] at h1
    have h2 : (2/3 : ℝ)^(m.primeFactors.card) ≤ (2/3 : ℝ)^2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
    have h3 : ((2:ℝ)/3)^2 = 4/9 := by norm_num
    linarith
  exact absurd two (ne_of_lt (bx.trans_lt (max_lt bP (by linarith))))

theorem ratio (m : ℕ) (h : m < 2 * m.totient) :
    ∏ p ∈ m.primeFactors, p < 2 * ∏ p ∈ m.primeFactors, (p-1) := by
  have e := Nat.totient_mul_prod_primeFactors m
  have q : 0 < ∏ p ∈ m.primeFactors, (p-1) :=
    Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  by_contra hn
  rw [not_lt] at hn
  have h1 := Nat.mul_le_mul_left m.totient hn
  have h2 := Nat.mul_lt_mul_of_pos_right h q
  nlinarith

theorem two_primes (m : ℕ) (odd : Odd m) (h2 : m.primeFactors.card = 2) :
    ∏ p ∈ m.primeFactors, p < 2 * ∏ p ∈ m.primeFactors, (p-1) := by
  obtain ⟨p, q, hpq, hs⟩ := Finset.card_eq_two.1 h2
  have hp : p ∈ m.primeFactors := by rw [hs]; simp
  have hq : q ∈ m.primeFactors := by rw [hs]; simp
  have op : Odd p := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have oq : Odd q := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
  have p2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have q2 := (Nat.prime_of_mem_primeFactors hq).two_le
  rw [hs, Finset.prod_pair hpq, Finset.prod_pair hpq]
  obtain ⟨u, rfl⟩ := op
  obtain ⟨v, rfl⟩ := oq
  have hu : 1 ≤ u := by omega
  have hv : 1 ≤ v := by omega
  have huv : u ≠ v := fun e => hpq (by rw [e])
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · nlinarith [Nat.mul_le_mul_left u (by omega : 2 ≤ v), Nat.mul_le_mul_right v hu]
  · nlinarith [Nat.mul_le_mul_left v (by omega : 2 ≤ u), Nat.mul_le_mul_right u hv]

/-- Odd arguments with exactly three prime factors and `2*φ(m) < m`, same bounds as before. -/
def H1 : Prop :=
  let cost := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1)
    (fun _ f u=>2*(u+1)*f (2*(u+1)^2))
  let fixed := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1) (fun i f x=>
    let u:=f x; let b:=2*u*x*2^i+2
    2*u+(x^(i+1)*(b^2)^(i+1))*cost (i+1) (x*(b*(x*b)+1)^(i+1)))
  let envelope (j x : ℕ) := ∑i∈range (j+1),fixed i x
  let poly (j x : ℕ) := let u:=2*envelope j x; 2*u+2*u*(2*envelope j (x+2*u))
  let cut (j D : ℕ) := let a:=poly j 1+1; let d:=poly j 2
                         a*(16*(d*D+1)^2+2*(a*D)+6)^d
  let length (r : ℕ) :=
    let j:=(3*r+4)^(2*r+1)
    let e:=(r+2)*j+r
    let h:=12*e+4
    let s:=128+2*r*2^r+(2^(16*(e+2)^2+8)+(16*128^e)^2)+2+16*(h*j+2)^2
    s+cut (r+1) (2*e+1+h*j*r)+(s+2^270+16*140^2)+cut (r+1) (1+h*j*r)
  let w : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  let budget (A r : ℕ) := Nat.rec 1 (fun i z=>max (2*z) ((2+2*A*2^i*z)^(i+1))) r
  let threshold (A S r : ℕ) := budget A r*(2*A*r*2^r+2*S)
  let step (h r : ℕ) :=
    let A:=w h; let H:=2*(h*σ 0 h); let e:=threshold A (σ 1 h) r
    h*(max (e+1) (r*H*(σ 1 h+1)/(H-A))+1)^e
  let two (B : ℕ) :=
    let C:=2*B^3+1; let P:=2*C*(C+4)
    let scalar:=16*(C+C+1)
    let Z:=P^4+scalar+C+2*C*P+2
    let expo:=4*C*Z+2*(C+C*Z^2)
    let scale:=max scalar ((2*(4*C+C))^2)
    let multiplier:=2*P*(C+C)*(C*P+1)
    let loose:=2*C+4*C*P+max 784 (64*(scale*multiplier^6))
    4*(B*max 1 (max (Z^expo) (P^loose)))^7
  let next (B r : ℕ) :=
    let C:=2*B^3+1
    let e:=threshold C C r
    B*(max (e+1) (r*C*(C+1))+1)^e
  let small := ∑k∈range 256,
    (two (2^k) + 4*((range (step (2^k) 3+1)).sup (fun h=>step h 2))^7 +
      two (next (next (2^k) 4) 3))
  ∀ t ≤ (length 3)^3+small, ∀ m ≤ (2*t^2)^(t-1), Odd m → 2*m.totient < m →
    m.primeFactors.card=3 → m.divisors.card=t → OeisA245212.a m≠(σ 1 m:ℤ)

/-- Odd arguments with at least four prime factors and `2*φ(m) < m`, same bounds as before. -/
def H2 : Prop :=
  let cost := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1)
    (fun _ f u=>2*(u+1)*f (2*(u+1)^2))
  let fixed := Nat.rec (motive:=fun _=>ℕ→ℕ) (fun _=>1) (fun i f x=>
    let u:=f x; let b:=2*u*x*2^i+2
    2*u+(x^(i+1)*(b^2)^(i+1))*cost (i+1) (x*(b*(x*b)+1)^(i+1)))
  let envelope (j x : ℕ) := ∑i∈range (j+1),fixed i x
  let poly (j x : ℕ) := let u:=2*envelope j x; 2*u+2*u*(2*envelope j (x+2*u))
  let cut (j D : ℕ) := let a:=poly j 1+1; let d:=poly j 2
                         a*(16*(d*D+1)^2+2*(a*D)+6)^d
  let length (r : ℕ) :=
    let j:=(3*r+4)^(2*r+1)
    let e:=(r+2)*j+r
    let h:=12*e+4
    let s:=128+2*r*2^r+(2^(16*(e+2)^2+8)+(16*128^e)^2)+2+16*(h*j+2)^2
    s+cut (r+1) (2*e+1+h*j*r)+(s+2^270+16*140^2)+cut (r+1) (1+h*j*r)
  let w : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0))*ArithmeticFunction.zeta
  let budget (A r : ℕ) := Nat.rec 1 (fun i z=>max (2*z) ((2+2*A*2^i*z)^(i+1))) r
  let threshold (A S r : ℕ) := budget A r*(2*A*r*2^r+2*S)
  let step (h r : ℕ) :=
    let A:=w h; let H:=2*(h*σ 0 h); let e:=threshold A (σ 1 h) r
    h*(max (e+1) (r*H*(σ 1 h+1)/(H-A))+1)^e
  let two (B : ℕ) :=
    let C:=2*B^3+1; let P:=2*C*(C+4)
    let scalar:=16*(C+C+1)
    let Z:=P^4+scalar+C+2*C*P+2
    let expo:=4*C*Z+2*(C+C*Z^2)
    let scale:=max scalar ((2*(4*C+C))^2)
    let multiplier:=2*P*(C+C)*(C*P+1)
    let loose:=2*C+4*C*P+max 784 (64*(scale*multiplier^6))
    4*(B*max 1 (max (Z^expo) (P^loose)))^7
  let next (B r : ℕ) :=
    let C:=2*B^3+1
    let e:=threshold C C r
    B*(max (e+1) (r*C*(C+1))+1)^e
  let small := ∑k∈range 256,
    (two (2^k) + 4*((range (step (2^k) 3+1)).sup (fun h=>step h 2))^7 +
      two (next (next (2^k) 4) 3))
  ∀ r : ℕ, 4 ≤ r → ∀ t ≤ (length r)^r+small, ∀ m ≤ (2*t^2)^(t-1), Odd m → 2*m.totient < m →
    m.primeFactors.card=r → m.divisors.card=t → OeisA245212.a m≠(σ 1 m:ℤ)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1.H1 := by
  intro three more r hr t ht m hm odd rank count
  have c2 : 2 ≤ m.primeFactors.card := by rw [rank]; exact hr
  by_cases big : 2 * m.totient < m
  · have split3 : r = 2 ∨ r = 3 ∨ 4 ≤ r := by clear ht hm; omega
    rcases split3 with h | h | h
    · exact deficient m odd c2 (two_primes m odd (by rw [rank, h]))
    · subst h
      exact three t ht m hm odd big rank count
    · exact more r h t ht m hm odd big rank count
  · have lt : m < 2 * m.totient := by
      clear ht hm
      rcases odd with ⟨j, hj⟩
      omega
    exact deficient m odd c2 (ratio m lt)

end OMA.R_OeisA245212_conjecture_R2_H2_R1_H3_R1_H1_R1
