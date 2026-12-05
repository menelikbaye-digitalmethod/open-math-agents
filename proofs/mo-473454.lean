import OMAStatements.S_mo_473454

open MvPolynomial OMA.S_mo_473454

namespace OMA.P_mo_473454


/-- The variable index of a prime `q`. -/
def idx (q : ℕ) : ℕ := Nat.count Nat.Prime q + 1

theorem primePoint_idx {q : ℕ} (hq : q.Prime) : primePoint (idx q) = q := by
  simp [primePoint, idx, Nat.nth_count hq]

theorem idx_nth (i : ℕ) : idx (Nat.nth Nat.Prime i) = i + 1 :=
  congrArg (· + 1) (Nat.primeCounting'_nth_eq i)

theorem idx_lt {q p : ℕ} (hq : q.Prime) (h : q < p) : idx q < idx p := by
  have := Nat.count_strict_mono hq h
  simp only [idx]; omega

theorem idx_pos (q : ℕ) : 0 < idx q := by simp [idx]

/-- The exponent vector of `∏_{q ∣ m} x_{idx q} ^ {v_q m}`. -/
noncomputable def expo (m : ℕ) : ℕ →₀ ℕ := Finsupp.mapDomain idx m.factorization

theorem degree_expo (m : ℕ) : (expo m).degree = m.factorization.degree := by
  rw [expo, Finsupp.degree_mapDomain]

theorem expo_zero_apply (m : ℕ) : expo m 0 = 0 := by
  rw [expo, Finsupp.mapDomain_notin_range]
  rintro ⟨q, hq⟩
  exact (idx_pos q).ne' hq

theorem prod_expo (m : ℕ) (y : ℕ → ℂ) :
    (expo m).prod (fun n e => y n ^ e) = m.factorization.prod (fun q e => y (idx q) ^ e) := by
  rw [expo, Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

theorem expo_apply_idx {m p : ℕ} (hp : p.Prime) (hm : m < p) (hm0 : m ≠ 0) :
    expo m (idx p) = 0 := by
  classical
  rw [← Finsupp.notMem_support_iff]
  intro h
  have h' := Finsupp.mapDomain_support h
  rw [Finset.mem_image] at h'
  obtain ⟨q, hq, hqe⟩ := h'
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hq)
  have hqm : q ≤ m := Nat.le_of_mem_primeFactors (Nat.support_factorization m ▸ hq)
  have := idx_lt hqprime (lt_of_le_of_lt hqm hm)
  omega

theorem coeff_three {a b c m : ℕ →₀ ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    coeff m (monomial a (1 : ℂ) + monomial b 1 - monomial c 1) = -1 ∨
      coeff m (monomial a (1 : ℂ) + monomial b 1 - monomial c 1) = 0 ∨
      coeff m (monomial a (1 : ℂ) + monomial b 1 - monomial c 1) = 1 := by
  classical
  rw [coeff_sub, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
  split_ifs <;> simp_all

theorem coeff_four {a b c e m : ℕ →₀ ℕ} (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) :
    coeff m (monomial a (1 : ℂ) + monomial b 1 + monomial c 1 - monomial e 1) = -1 ∨
      coeff m (monomial a (1 : ℂ) + monomial b 1 + monomial c 1 - monomial e 1) = 0 ∨
      coeff m (monomial a (1 : ℂ) + monomial b 1 + monomial c 1 - monomial e 1) = 1 := by
  classical
  rw [coeff_sub, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial,
    coeff_monomial]
  split_ifs <;> simp_all

/-- The relation `p = 1 + (p - 1)`, homogenized: `x₀^d + ∏ x_q^{v_q} - x₀^{d-1} x_p`. -/
noncomputable def rel (p : ℕ) : MvPolynomial ℕ ℂ :=
  monomial (Finsupp.single 0 (p - 1).factorization.degree) 1 + monomial (expo (p - 1)) 1 -
    monomial (Finsupp.single 0 ((p - 1).factorization.degree - 1) + Finsupp.single (idx p) 1) 1

theorem degree_pos {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : 1 ≤ (p - 1).factorization.degree := by
  have h2 : 2 ≤ p - 1 := by omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show p - 1 ≠ 1 by omega)
  have : 1 ≤ (p - 1).factorization q :=
    (hq.dvd_iff_one_le_factorization (by omega)).1 hqd
  calc 1 ≤ (p - 1).factorization q := this
    _ ≤ (p - 1).factorization.degree := by
      rw [Finsupp.degree_apply]
      exact Finset.single_le_sum (f := fun i => (p - 1).factorization i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 (by omega))

theorem eval_rel (p : ℕ) (y : ℕ → ℂ) (hy : y 0 = 1) :
    eval y (rel p) = 1 + (p - 1).factorization.prod (fun q e => y (idx q) ^ e) - y (idx p) := by
  rw [rel, map_sub, map_add, eval_monomial, eval_monomial, eval_monomial, prod_expo,
    Finsupp.prod_single_index (by simp),
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp), hy]
  simp

theorem rel_mem {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) : rel p ∈ K := by
  classical
  set d := (p - 1).factorization.degree with hd
  have hd1 : 1 ≤ d := degree_pos hp h3
  have hidx := idx_pos p
  set a : ℕ →₀ ℕ := Finsupp.single 0 d
  set b : ℕ →₀ ℕ := expo (p - 1)
  set c : ℕ →₀ ℕ := Finsupp.single 0 (d - 1) + Finsupp.single (idx p) 1
  have hb0 : b 0 = 0 := expo_zero_apply _
  have hbi : b (idx p) = 0 := expo_apply_idx hp (by omega) (by omega)
  have hab : a ≠ b := by
    intro h; have := congrArg (fun f => f 0) h; simp [a, hb0] at this; omega
  have hac : a ≠ c := by
    intro h; have := congrArg (fun f => f (idx p)) h
    simp [a, c, Finsupp.single_apply, hidx.ne] at this
  have hbc : b ≠ c := by
    intro h; have := congrArg (fun f => f (idx p)) h
    simp [c, hbi, Finsupp.single_apply, hidx.ne] at this
  refine ⟨⟨d, hd1, ?_⟩, ?_, ?_⟩
  · have ha : (monomial a (1 : ℂ)).IsHomogeneous d :=
      isHomogeneous_monomial _ (by simp [a])
    have hb : (monomial b (1 : ℂ)).IsHomogeneous d :=
      isHomogeneous_monomial _ (by rw [degree_expo])
    have hc : (monomial c (1 : ℂ)).IsHomogeneous d :=
      isHomogeneous_monomial _ (by
        simp only [c]; rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega)
    rw [← mem_homogeneousSubmodule] at ha hb hc ⊢
    exact Submodule.sub_mem _ (Submodule.add_mem _ ha hb) hc
  · intro m
    exact coeff_three hab hac hbc
  · rw [eval_rel p primePoint (by simp [primePoint]), primePoint_idx hp]
    have hprod : (p - 1).factorization.prod (fun q e => primePoint (idx q) ^ e) =
        ((p - 1 : ℕ) : ℂ) := by
      conv_rhs => rw [← Nat.factorization_prod_pow_eq_self (show p - 1 ≠ 0 by omega)]
      rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hq)
      rw [primePoint_idx hqp, Nat.cast_pow]
    rw [hprod, Nat.cast_sub (by omega : 1 ≤ p)]
    ring

/-- `1 + 3 + 5 = 3 ^ 2`, homogenized: `x₀² + x₀x₂ + x₀x₃ - x₂²`. -/
noncomputable def special : MvPolynomial ℕ ℂ :=
  monomial (Finsupp.single 0 2) 1 + monomial (Finsupp.single 0 1 + Finsupp.single 2 1) 1 +
    monomial (Finsupp.single 0 1 + Finsupp.single 3 1) 1 - monomial (Finsupp.single 2 2) 1

theorem eval_special (y : ℕ → ℂ) :
    eval y special = y 0 ^ 2 + y 0 * y 2 + y 0 * y 3 - y 2 ^ 2 := by
  simp only [special, map_sub, map_add, eval_monomial]
  simp only [Finsupp.prod_single_index, Finsupp.prod_add_index', pow_zero, pow_add, pow_one,
    implies_true]
  ring

theorem special_mem : special ∈ K := by
  classical
  set a : ℕ →₀ ℕ := Finsupp.single 0 2
  set b : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
  set c : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 3 1
  set e : ℕ →₀ ℕ := Finsupp.single 2 2
  have h0 : ∀ f g : ℕ →₀ ℕ, f ≠ g ↔ ∃ n, f n ≠ g n := fun f g => by
    rw [Ne, Finsupp.ext_iff]; push_neg; rfl
  have hab : a ≠ b := (h0 _ _).2 ⟨0, by simp [a, b]⟩
  have hac : a ≠ c := (h0 _ _).2 ⟨0, by simp [a, c]⟩
  have hae : a ≠ e := (h0 _ _).2 ⟨0, by simp [a, e]⟩
  have hbc : b ≠ c := (h0 _ _).2 ⟨2, by simp [b, c]⟩
  have hbe : b ≠ e := (h0 _ _).2 ⟨0, by simp [b, e]⟩
  have hce : c ≠ e := (h0 _ _).2 ⟨0, by simp [c, e]⟩
  refine ⟨⟨2, by norm_num, ?_⟩, ?_, ?_⟩
  · have ha : (monomial a (1 : ℂ)).IsHomogeneous 2 := isHomogeneous_monomial _ (by simp [a])
    have hb : (monomial b (1 : ℂ)).IsHomogeneous 2 :=
      isHomogeneous_monomial _ (by simp [b, map_add])
    have hc : (monomial c (1 : ℂ)).IsHomogeneous 2 :=
      isHomogeneous_monomial _ (by simp [c, map_add])
    have he : (monomial e (1 : ℂ)).IsHomogeneous 2 := isHomogeneous_monomial _ (by simp [e])
    rw [← mem_homogeneousSubmodule] at ha hb hc he ⊢
    exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ha hb) hc) he
  · intro m
    exact coeff_four hab hac hae hbc hbe hce
  · rw [eval_special]
    simp [primePoint, Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
    norm_num

theorem rel_at {y : ℕ → ℂ} (hy0 : y 0 = 1) (hK : ∀ f ∈ K, eval y f = 0) {p : ℕ}
    (hp : p.Prime) (h3 : 3 ≤ p) :
    y (idx p) = 1 + (p - 1).factorization.prod (fun q e => y (idx q) ^ e) := by
  have := hK _ (rel_mem hp h3)
  rw [eval_rel p y hy0] at this
  linear_combination -this

theorem points_eq {y : ℕ → ℂ} (hy0 : y 0 = 1) (hK : ∀ f ∈ K, eval y f = 0) :
    ∀ i, y i = primePoint i := by
  have h2 : y 2 = 1 + y 1 := by
    have := rel_at hy0 hK Nat.prime_three le_rfl
    have hi3 : idx 3 = 2 := by
      have := idx_nth 1; rwa [Nat.nth_prime_one_eq_three] at this
    have hi2 : idx 2 = 1 := by
      have := idx_nth 0; rwa [Nat.nth_prime_zero_eq_two] at this
    rw [hi3, show (3 - 1 : ℕ) = 2 from rfl, Nat.prime_two.factorization,
      Finsupp.prod_single_index (by simp), hi2, pow_one] at this
    exact this
  have h3 : y 3 = 1 + y 1 ^ 2 := by
    have := rel_at hy0 hK Nat.prime_five (by norm_num)
    have hi5 : idx 5 = 3 := by
      have := idx_nth 2; rwa [Nat.nth_prime_two_eq_five] at this
    have hi2 : idx 2 = 1 := by
      have := idx_nth 0; rwa [Nat.nth_prime_zero_eq_two] at this
    rw [hi5, show (5 - 1 : ℕ) = 2 ^ 2 from rfl, Nat.prime_two.factorization_pow,
      Finsupp.prod_single_index (by simp), hi2] at this
    exact this
  have h1 : y 1 = 2 := by
    have := hK _ special_mem
    rw [eval_special, hy0, h2, h3] at this
    linear_combination -this
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.lt_or_ge i 2 with hi | hi
    · interval_cases i
      · simp [primePoint, hy0]
      · simp [primePoint, h1, Nat.nth_prime_zero_eq_two]
    · set p := Nat.nth Nat.Prime (i - 1) with hpdef
      have hp : p.Prime := Nat.prime_nth_prime (i - 1)
      have hidx : idx p = i := by rw [hpdef, idx_nth]; omega
      have h3p : 3 ≤ p := by
        have hlt : Nat.nth Nat.Prime 0 < p :=
          Nat.nth_strictMono Nat.infinite_setOf_prime (by omega)
        rw [Nat.nth_prime_zero_eq_two] at hlt
        omega
      have key := rel_at hy0 hK hp h3p
      rw [hidx] at key
      rw [key]
      have hprod : (p - 1).factorization.prod (fun q e => y (idx q) ^ e) = ((p - 1 : ℕ) : ℂ) := by
        conv_rhs => rw [← Nat.factorization_prod_pow_eq_self (show p - 1 ≠ 0 by omega)]
        rw [Finsupp.prod, Finsupp.prod, Nat.cast_prod]
        refine Finset.prod_congr rfl (fun q hq => ?_)
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization _ ▸ hq)
        have hqm : q ≤ p - 1 := Nat.le_of_mem_primeFactors (Nat.support_factorization _ ▸ hq)
        have hlt : idx q < i := hidx ▸ idx_lt hqp (by omega)
        rw [ih _ hlt, primePoint_idx hqp, Nat.cast_pow]
      rw [hprod, Nat.cast_sub (by omega : 1 ≤ p)]
      simp only [primePoint, if_neg (show i ≠ 0 by omega), ← hpdef]
      ring

end OMA.P_mo_473454

open OMA.P_mo_473454

theorem OMA.solution : type_of% @OMA.S_mo_473454.main := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hy0, hy⟩
    exact funext (points_eq hy0 (fun f hf => hy f (Ideal.subset_span hf)))
  · rintro rfl
    refine ⟨by simp [primePoint], fun f hf => ?_⟩
    have hle : Ideal.span K ≤ RingHom.ker (eval primePoint) :=
      Ideal.span_le.2 (fun g hg => hg.2.2)
    exact hle hf

