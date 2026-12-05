import OMAStatements.S_oeis_a287581

namespace OMA.Disproof_oeis_a287581

open OMA.S_oeis_a287581

/-! ## Section 1: Fast binary-exponentiation Pratt primality -/

def powMod (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => (powMod m a f (e / 16)) ^ 16 * a ^ (e % 16) % m

theorem powMod_eq (m a : ℕ) : ∀ (f e : ℕ), e < 16 ^ f → powMod m a f e = a ^ e % m
  | 0, e, he => by
    have : e = 0 := by omega
    subst this; rfl
  | f + 1, e, he => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at he; omega
    unfold powMod
    rw [powMod_eq m a f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, mul_comm 16, pow_mul]
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zmod_pow_eq_one_iff {p a e : ℕ} (hp : 2 ≤ p) (he : e < 16 ^ 15) :
    ((a : ZMod p) ^ e = 1) ↔ powMod p a 15 e = 1 := by
  have : Fact (1 < p) := ⟨by omega⟩
  rw [powMod_eq p a 15 e he]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [← Nat.cast_pow, ZMod.val_natCast, ZMod.val_one] at hval
    exact hval
  · intro h
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h]
    simp

theorem prime_of_lucas {p a : ℕ} (hp : 2 ≤ p) (hlt : p - 1 < 16 ^ 15) (qs : List ℕ)
    (hdvd : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs)
    (ha : powMod p a 15 (p - 1) = 1)
    (hq : ∀ q ∈ qs, powMod p a 15 ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact (zmod_pow_eq_one_iff hp hlt).mpr ha
  · intro q hqp hqd
    have hmem := hdvd q hqp hqd
    have hlt' : (p - 1) / q < 16 ^ 15 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt
    exact mt (zmod_pow_eq_one_iff hp hlt').mp (hq q hmem)

theorem prime_dvd_factors_of_eq {n : ℕ} {fs : List (ℕ × ℕ)}
    (heq : n = (fs.map (fun x => x.1 ^ x.2)).prod)
    (hpr : ∀ x ∈ fs, x.1.Prime) :
    ∀ q : ℕ, q.Prime → q ∣ n → q ∈ fs.map Prod.fst := by
  intro q hq hqn
  rw [heq] at hqn
  clear heq n
  induction fs with
  | nil =>
    simp at hqn
    exact absurd hqn hq.ne_one
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons] at hqn ⊢
    rcases hq.dvd_mul.mp hqn with h1 | h2
    · left
      have hx : x.1.Prime := hpr x List.mem_cons_self
      exact (Nat.prime_dvd_prime_iff_eq hq hx).mp (hq.dvd_of_dvd_pow h1)
    · right
      exact ih (fun y hy => hpr y (List.mem_cons_of_mem _ hy)) h2

private lemma p_5953 : Nat.Prime 5953 :=
  prime_of_lucas (a := 7) (by omega) (by omega) [2, 3, 31]
    (prime_dvd_factors_of_eq (fs := [(2, 6), (3, 1), (31, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_1309661 : Nat.Prime 1309661 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 5, 11, 5953]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (5, 1), (11, 1), (5953, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl; norm_num; norm_num; norm_num; exact p_5953))
    (by decide +kernel) (by decide +kernel)

private lemma p_10477289 : Nat.Prime 10477289 :=
  prime_of_lucas (a := 3) (by omega) (by omega) [2, 1309661]
    (prime_dvd_factors_of_eq (fs := [(2, 3), (1309661, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; norm_num; exact p_1309661))
    (by decide +kernel) (by decide +kernel)

private lemma p_20954579 : Nat.Prime 20954579 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 10477289]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (10477289, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; norm_num; exact p_10477289))
    (by decide +kernel) (by decide +kernel)

private lemma p_41909159 : Nat.Prime 41909159 :=
  prime_of_lucas (a := 13) (by omega) (by omega) [2, 20954579]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (20954579, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; norm_num; exact p_20954579))
    (by decide +kernel) (by decide +kernel)

private lemma p_1844002997 : Nat.Prime 1844002997 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 11, 41909159]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (11, 1), (41909159, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; norm_num; norm_num; exact p_41909159))
    (by decide +kernel) (by decide +kernel)

private lemma p_13451 : Nat.Prime 13451 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 5, 269]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (5, 2), (269, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_26903 : Nat.Prime 26903 :=
  prime_of_lucas (a := 5) (by omega) (by omega) [2, 13451]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (13451, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; norm_num; exact p_13451))
    (by decide +kernel) (by decide +kernel)

private lemma p_14783545363230719 : Nat.Prime 14783545363230719 :=
  prime_of_lucas (a := 11) (by omega) (by omega) [2, 149, 26903, 1844002997]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (149, 1), (26903, 1), (1844002997, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl; norm_num; norm_num; exact p_26903; exact p_1844002997))
    (by decide +kernel) (by decide +kernel)

private lemma p_67969537 : Nat.Prime 67969537 :=
  prime_of_lucas (a := 7) (by omega) (by omega) [2, 3, 17, 19, 137]
    (prime_dvd_factors_of_eq (fs := [(2, 9), (3, 1), (17, 1), (19, 1), (137, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_271878149 : Nat.Prime 271878149 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 67969537]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (67969537, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; norm_num; exact p_67969537))
    (by decide +kernel) (by decide +kernel)

private lemma p_1291 : Nat.Prime 1291 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 3, 5, 43]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (5, 1), (43, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_4993 : Nat.Prime 4993 :=
  prime_of_lucas (a := 5) (by omega) (by omega) [2, 3, 13]
    (prime_dvd_factors_of_eq (fs := [(2, 7), (3, 1), (13, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_29959 : Nat.Prime 29959 :=
  prime_of_lucas (a := 6) (by omega) (by omega) [2, 3, 4993]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (4993, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl; norm_num; norm_num; exact p_4993))
    (by decide +kernel) (by decide +kernel)

private lemma p_116329 : Nat.Prime 116329 :=
  prime_of_lucas (a := 13) (by omega) (by omega) [2, 3, 37, 131]
    (prime_dvd_factors_of_eq (fs := [(2, 3), (3, 1), (37, 1), (131, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_128194559 : Nat.Prime 128194559 :=
  prime_of_lucas (a := 17) (by omega) (by omega) [2, 19, 29, 116329]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (19, 1), (29, 1), (116329, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl; norm_num; norm_num; norm_num; exact p_116329))
    (by decide +kernel) (by decide +kernel)

private lemma p_1627 : Nat.Prime 1627 :=
  prime_of_lucas (a := 3) (by omega) (by omega) [2, 3, 271]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (271, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_32048647 : Nat.Prime 32048647 :=
  prime_of_lucas (a := 3) (by omega) (by omega) [2, 3, 7, 67, 1627]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (7, 2), (67, 1), (1627, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl | rfl; norm_num; norm_num; norm_num; norm_num; exact p_1627))
    (by decide +kernel) (by decide +kernel)

private lemma p_128194589 : Nat.Prime 128194589 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 32048647]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (32048647, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl; norm_num; exact p_32048647))
    (by decide +kernel) (by decide +kernel)

/-! ## Section 2: Squarefree prime-list properties, witnesses, and BddAbove -/

theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (p := p) (i := 1) hp
  simp at h
  omega

theorem list_prod_coprime_of_not_mem {p : ℕ} {l : List ℕ}
    (hp : p.Prime) (hl : ∀ q ∈ l, q.Prime) (hmem : p ∉ l) : Nat.Coprime p l.prod := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
      (fun h => hmem (List.mem_cons_of_mem _ h)))
    exact (Nat.coprime_primes hp (hl q List.mem_cons_self)).mpr (fun h => hmem (h ▸ List.mem_cons_self))

theorem sigma_list_prod : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) → l.Nodup →
    ArithmeticFunction.sigma 1 l.prod = (l.map (· + 1)).prod
  | [], _, _ => by simp [ArithmeticFunction.sigma_one]
  | p :: ps, hpr, hnd => by
    obtain ⟨hp_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hp : p.Prime := hpr p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hcop : Nat.Coprime p ps.prod := list_prod_coprime_of_not_mem hp hps hp_not
    rw [List.prod_cons, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_prime hp, sigma_list_prod ps hps hnd', List.map_cons, List.prod_cons]

theorem squarefree_list_prod : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) → l.Nodup → Squarefree l.prod
  | [], _, _ => squarefree_one
  | p :: ps, hpr, hnd => by
    obtain ⟨hp_not, hnd'⟩ := List.nodup_cons.mp hnd
    have hp : p.Prime := hpr p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    rw [List.prod_cons, Nat.squarefree_mul_iff]
    exact ⟨list_prod_coprime_of_not_mem hp hps hp_not, hp.squarefree, squarefree_list_prod ps hps hnd'⟩

theorem odd_list_prod : ∀ (l : List ℕ), (∀ q ∈ l, Odd q) → Odd l.prod
  | [], _ => odd_one
  | p :: ps, ho => by
    rw [List.prod_cons]
    exact (ho p List.mem_cons_self).mul (odd_list_prod ps (fun q hq => ho q (List.mem_cons_of_mem _ hq)))

theorem primeFactors_list_prod : ∀ (l : List ℕ), (∀ q ∈ l, q.Prime) → l.Nodup →
    l.prod.primeFactors = l.toFinset
  | [], _, _ => by simp
  | p :: ps, hpr, hnd => by
    obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
    have hp : p.Prime := hpr p List.mem_cons_self
    have hps : ∀ q ∈ ps, q.Prime := fun q hq => hpr q (List.mem_cons_of_mem _ hq)
    have hpos : ps.prod ≠ 0 := (List.prod_pos (fun q hq => (hps q hq).pos)).ne'
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero hpos, hp.primeFactors,
      primeFactors_list_prod ps hps hnd', List.toFinset_cons]
    ext x; simp

theorem deficient_iff_sigma_lt {n : ℕ} (hn : n ≠ 0) :
    n.Deficient ↔ ArithmeticFunction.sigma 1 n < 2 * n := by
  rw [Nat.Deficient, ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

theorem abundant_iff_two_mul_lt_sigma {n : ℕ} :
    n.Abundant ↔ 2 * n < ArithmeticFunction.sigma 1 n := by
  rw [Nat.abundant_iff_sum_divisors, ArithmeticFunction.sigma_one_apply]

theorem deficient_iff_abundancyIndex_lt {n : ℕ} (hn : n ≠ 0) :
    n.Deficient ↔ n.abundancyIndex < 2 := by
  rw [deficient_iff_sigma_lt hn, Nat.abundancyIndex, ArithmeticFunction.sigma_one_apply,
    div_lt_iff₀ (by positivity)]
  norm_cast

theorem isSqfOddPrimAbundant_of_list {init : List ℕ} {pmax : ℕ}
    (hpr : ∀ q ∈ pmax :: init, q.Prime ∧ Odd q)
    (hnd : (pmax :: init).Nodup)
    (hmax : ∀ q ∈ init, q ≤ pmax)
    (hdef : (init.map (· + 1)).prod < 2 * init.prod)
    (hab : 2 * (pmax :: init).prod < ((pmax :: init).map (· + 1)).prod) :
    IsSqfOddPrimAbundant (pmax :: init).prod := by
  have hpr' : ∀ q ∈ pmax :: init, q.Prime := fun q hq => (hpr q hq).1
  have hsqf : Squarefree (pmax :: init).prod := squarefree_list_prod _ hpr' hnd
  have hodd : Odd (pmax :: init).prod := odd_list_prod _ (fun q hq => (hpr q hq).2)
  have hsig : ArithmeticFunction.sigma 1 (pmax :: init).prod = ((pmax :: init).map (· + 1)).prod :=
    sigma_list_prod _ hpr' hnd
  have hAb : (pmax :: init).prod.Abundant := by
    rw [abundant_iff_two_mul_lt_sigma, hsig]; exact hab
  refine ⟨hodd, hsqf, hAb, ?_⟩
  intro d hd
  obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd
  have hm0 : (pmax :: init).prod ≠ 0 := (List.prod_pos (fun q hq => (hpr' q hq).pos)).ne'
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hd_dvd
  -- Some prime p ∈ pmax :: init does not divide d
  have hex : ∃ p ∈ pmax :: init, ¬ p ∣ d := by
    by_contra! hall
    have hprod_dvd : (pmax :: init).prod ∣ d := by
      have : ∀ l : List ℕ, (∀ q ∈ l, q.Prime) → l.Nodup → (∀ q ∈ l, q ∣ d) → l.prod ∣ d := by
        intro l hl hln hld
        induction l with
        | nil => simp
        | cons x xs ih =>
          obtain ⟨hxnot, hxs⟩ := List.nodup_cons.mp hln
          have hx := hl x List.mem_cons_self
          have hxs' := fun y hy => hl y (List.mem_cons_of_mem _ hy)
          rw [List.prod_cons]
          exact (list_prod_coprime_of_not_mem hx hxs' hxnot).mul_dvd_of_dvd_of_dvd
            (hld x List.mem_cons_self) (ih hxs' hxs (fun y hy => hld y (List.mem_cons_of_mem _ hy)))
      exact this _ hpr' hnd hall
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hprod_dvd) (not_le_of_gt hd_lt)
  obtain ⟨p, hp_mem, hp_ndvd⟩ := hex
  have hp : p.Prime := hpr' p hp_mem
  have hp_le : p ≤ pmax := by
    rcases List.mem_cons.mp hp_mem with rfl | h
    · exact le_rfl
    · exact hmax p h
  -- d divides m / p
  have hp_dvd_m : p ∣ (pmax :: init).prod := List.dvd_prod hp_mem
  have hd_dvd_div : d ∣ (pmax :: init).prod / p := by
    have hcop : Nat.Coprime p d := (hp.coprime_iff_not_dvd).mpr hp_ndvd
    have h1 : d ∣ p * ((pmax :: init).prod / p) := by rwa [Nat.mul_div_cancel' hp_dvd_m]
    exact hcop.symm.dvd_of_dvd_mul_left h1
  have hdiv0 : (pmax :: init).prod / p ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hp_dvd_m) hp.pos
    omega
  -- Compare abundancyIndex: d <= m/p <= init.prod < 2
  have hle1 : d.abundancyIndex ≤ ((pmax :: init).prod / p).abundancyIndex :=
    Nat.abundancyIndex_le_of_dvd hdiv0 hd_dvd_div
  -- Compute (m / p).abundancyIndex
  have hcop_mp : Nat.Coprime p ((pmax :: init).prod / p) := by
    have hsq := hsqf
    rw [← Nat.mul_div_cancel' hp_dvd_m, Nat.squarefree_mul_iff] at hsq
    exact hsq.1
  have hsig_m : ArithmeticFunction.sigma 1 (pmax :: init).prod =
      (p + 1) * ArithmeticFunction.sigma 1 ((pmax :: init).prod / p) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hp_dvd_m]
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_mp, sigma_one_prime hp]
  have hinit_nd : init.Nodup := (List.nodup_cons.mp hnd).2
  have hinit_pr : ∀ q ∈ init, q.Prime := fun q hq => hpr' q (List.mem_cons_of_mem _ hq)
  have hsig_init : ArithmeticFunction.sigma 1 init.prod = (init.map (· + 1)).prod :=
    sigma_list_prod init hinit_pr hinit_nd
  have hpmax_not : pmax ∉ init := (List.nodup_cons.mp hnd).1
  have hsig_m2 : ArithmeticFunction.sigma 1 (pmax :: init).prod =
      (pmax + 1) * ArithmeticFunction.sigma 1 init.prod := by
    rw [hsig, List.map_cons, List.prod_cons, hsig_init]
  have hm_eq : (pmax :: init).prod = pmax * init.prod := List.prod_cons
  have hm_eq2 : (pmax :: init).prod = p * ((pmax :: init).prod / p) := (Nat.mul_div_cancel' hp_dvd_m).symm
  -- Show (m/p).abundancyIndex <= init.prod.abundancyIndex < 2
  have hinit0 : init.prod ≠ 0 := (List.prod_pos (fun q hq => (hinit_pr q hq).pos)).ne'
  have hle2 : ((pmax :: init).prod / p).abundancyIndex ≤ init.prod.abundancyIndex := by
    rw [Nat.abundancyIndex, Nat.abundancyIndex, ← ArithmeticFunction.sigma_one_apply,
      ← ArithmeticFunction.sigma_one_apply, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_cast
    -- Need: σ(m/p) * init.prod ≤ σ(init.prod) * (m/p)
    -- Multiply both sides by (p + 1) * p * pmax > 0:
    have hmul : (p + 1) * pmax * (ArithmeticFunction.sigma 1 ((pmax :: init).prod / p) * init.prod) ≤
        (p + 1) * pmax * (ArithmeticFunction.sigma 1 init.prod * ((pmax :: init).prod / p)) := by
      have heqL : (p + 1) * pmax * (ArithmeticFunction.sigma 1 ((pmax :: init).prod / p) * init.prod) =
          ArithmeticFunction.sigma 1 (pmax :: init).prod * (pmax * init.prod) := by
        rw [hsig_m]; ring
      have heqR : (p + 1) * pmax * (ArithmeticFunction.sigma 1 init.prod * ((pmax :: init).prod / p)) =
          ((p + 1) * pmax) * (ArithmeticFunction.sigma 1 init.prod * ((pmax :: init).prod / p)) := rfl
      -- Compare σ(m/p) * p * (pmax + 1) vs ...
      have h1 : (p + 1) * ArithmeticFunction.sigma 1 ((pmax :: init).prod / p) =
          (pmax + 1) * ArithmeticFunction.sigma 1 init.prod := by rw [← hsig_m, hsig_m2]
      have h2 : p * ((pmax :: init).prod / p) = pmax * init.prod := by rw [← hm_eq2, hm_eq]
      -- Need: σ(m/p) * init.prod * (p+1)*pmax ≤ σ(init) * (m/p) * (p+1)*pmax
      -- Multiply by p * (pmax + 1) instead!
      have hstep : p * (pmax + 1) * ((p + 1) * ArithmeticFunction.sigma 1 ((pmax :: init).prod / p) * init.prod) ≤
          p * (pmax + 1) * ((p + 1) * ArithmeticFunction.sigma 1 init.prod * ((pmax :: init).prod / p)) := by
        have hL : p * (pmax + 1) * ((p + 1) * ArithmeticFunction.sigma 1 ((pmax :: init).prod / p) * init.prod) =
            (p * (pmax + 1)) * (pmax + 1) * ArithmeticFunction.sigma 1 init.prod * init.prod := by
          rw [h1]; ring
        have hR : p * (pmax + 1) * ((p + 1) * ArithmeticFunction.sigma 1 init.prod * ((pmax :: init).prod / p)) =
            ((p + 1) * pmax) * (pmax + 1) * ArithmeticFunction.sigma 1 init.prod * init.prod := by
          calc p * (pmax + 1) * ((p + 1) * ArithmeticFunction.sigma 1 init.prod * ((pmax :: init).prod / p))
              = (p + 1) * (pmax + 1) * ArithmeticFunction.sigma 1 init.prod * (p * ((pmax :: init).prod / p)) := by ring
            _ = (p + 1) * (pmax + 1) * ArithmeticFunction.sigma 1 init.prod * (pmax * init.prod) := by rw [h2]
            _ = ((p + 1) * pmax) * (pmax + 1) * ArithmeticFunction.sigma 1 init.prod * init.prod := by ring
        rw [hL, hR]
        have hpp : p * (pmax + 1) ≤ (p + 1) * pmax := by nlinarith
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpp))
      have hpos : 0 < p * (pmax + 1) := Nat.mul_pos hp.pos (by omega)
      have h3 := Nat.le_of_mul_le_mul_left hstep hpos
      have h4 := Nat.mul_le_mul_left pmax h3
      linarith
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by have := hp.pos; omega))
  have hlt2 : init.prod.abundancyIndex < 2 := by
    rw [← deficient_iff_abundancyIndex_lt hinit0, deficient_iff_sigma_lt hinit0, hsig_init]
    exact hdef
  rw [deficient_iff_abundancyIndex_lt hd0]
  exact lt_of_le_of_lt (hle1.trans hle2) hlt2

/-- Bernoulli-style integer bound: `(p + 1 - r) * (p + 1)^(r - 1) ≤ p^r` for `1 ≤ r ≤ p + 1`. -/
theorem bernoulli_nat (p : ℕ) : ∀ r : ℕ, 1 ≤ r → r ≤ p + 1 →
    (p + 1 - r) * (p + 1) ^ (r - 1) ≤ p ^ r
  | 0, hr, _ => by omega
  | 1, _, _ => by simp
  | r + 2, _, hrp => by
    have ih := bernoulli_nat p (r + 1) (by omega) (by omega)
    have hstep : (p + 1 - (r + 2)) * (p + 1) ≤ p * (p + 1 - (r + 1)) := by
      have h1 : p + 1 - (r + 1) = (p + 1 - (r + 2)) + 1 := by omega
      have h2 : p + 1 - (r + 2) ≤ p := by omega
      rw [h1]
      nlinarith
    calc (p + 1 - (r + 2)) * (p + 1) ^ (r + 1)
        = (p + 1 - (r + 2)) * (p + 1) * (p + 1) ^ r := by rw [pow_succ']; ring
      _ ≤ p * (p + 1 - (r + 1)) * (p + 1) ^ r := Nat.mul_le_mul_right _ hstep
      _ = p * ((p + 1 - (r + 1)) * (p + 1) ^ r) := by ring
      _ ≤ p * p ^ (r + 1) := Nat.mul_le_mul_left _ ih
      _ = p ^ (r + 2) := by rw [← pow_succ']

/-- For a sorted list `ps` of length `r ≥ 1` with `p_1 ≤ all elements`,
    `∏(p_i + 1) * p_1^r ≤ (p_1 + 1)^r * ∏ p_i`. -/
theorem prod_succ_mul_pow_le {p1 : ℕ} : ∀ (ps : List ℕ), (∀ p ∈ ps, p1 ≤ p) →
    (ps.map (· + 1)).prod * p1 ^ ps.length ≤ (p1 + 1) ^ ps.length * ps.prod
  | [], _ => by simp
  | p :: ps, hle => by
    have hp : p1 ≤ p := hle p List.mem_cons_self
    have ih := prod_succ_mul_pow_le ps (fun q hq => hle q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have h1 : (p + 1) * p1 ≤ (p1 + 1) * p := by nlinarith
    calc (p + 1) * (ps.map (· + 1)).prod * (p1 * p1 ^ ps.length)
        = ((p + 1) * p1) * ((ps.map (· + 1)).prod * p1 ^ ps.length) := by ring
      _ ≤ ((p1 + 1) * p) * ((p1 + 1) ^ ps.length * ps.prod) := Nat.mul_le_mul h1 ih
      _ = (p1 + 1) * (p1 + 1) ^ ps.length * (p * ps.prod) := by ring

/-- Key bound on the smallest remaining prime `p_1`:
    if `r ≥ 2`, `den ≤ num < 2 * den`, `0 < den`, and
    `2 * den * ∏ p_i < num * ∏ (p_i + 1)` for `p_1 ≤ all elements` of `ps` (length `r`),
    then `p_1 ≤ (2 * r * den - 1) / (2 * den - num) - 1`. -/
theorem head_le_pmax {r num den p1 : ℕ} {ps : List ℕ}
    (hr : 2 ≤ r) (hlen : ps.length = r) (hle : ∀ p ∈ ps, p1 ≤ p)
    (hden : 0 < den) (hnd : den ≤ num) (hlt : num < 2 * den)
    (hab : 2 * den * ps.prod < num * (ps.map (· + 1)).prod) :
    p1 ≤ (2 * r * den - 1) / (2 * den - num) - 1 := by
  set gap := 2 * den - num
  have hgap : 1 ≤ gap := by omega
  have hgap_le : gap ≤ den := by omega
  by_cases hsmall : p1 < r
  · have hq : 2 * r - 1 ≤ (2 * r * den - 1) / gap := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      zify [show 1 ≤ 2 * r by omega, show 1 ≤ 2 * r * den by nlinarith]
      nlinarith
    omega
  · have hge_r : r ≤ p1 := by omega
    have hbern := bernoulli_nat p1 r (by omega) (by omega)
    have hmon := prod_succ_mul_pow_le ps hle
    rw [hlen] at hmon
    have hcomb : 2 * den * ((p1 + 1 - r) * (p1 + 1) ^ (r - 1)) * ps.prod <
        num * (p1 + 1) ^ r * ps.prod := by
      have hpos : 0 < p1 ^ r := pow_pos (by omega) r
      have hA : 2 * den * p1 ^ r * ps.prod < num * ((ps.map (· + 1)).prod * p1 ^ r) := by
        have := Nat.mul_lt_mul_of_pos_right hab hpos
        linarith
      have hB : num * ((ps.map (· + 1)).prod * p1 ^ r) ≤ num * (p1 + 1) ^ r * ps.prod := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left num hmon
      have hC : 2 * den * ((p1 + 1 - r) * (p1 + 1) ^ (r - 1)) * ps.prod ≤ 2 * den * p1 ^ r * ps.prod :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbern)
      exact lt_of_le_of_lt hC (lt_of_lt_of_le hA hB)
    have hps_pos : 0 < ps.prod := List.prod_pos (fun q hq => by have := hle q hq; omega)
    have hcancel1 : 2 * den * ((p1 + 1 - r) * (p1 + 1) ^ (r - 1)) < num * (p1 + 1) ^ r :=
      Nat.lt_of_mul_lt_mul_right hcomb
    have hrpow : (p1 + 1) ^ r = (p1 + 1) * (p1 + 1) ^ (r - 1) := by
      cases r with | zero => omega | succ k => simp [pow_succ']
    rw [hrpow] at hcancel1
    have hpow_pos : 0 < (p1 + 1) ^ (r - 1) := pow_pos (by omega) _
    have hcancel2 : 2 * den * (p1 + 1 - r) < num * (p1 + 1) := by
      have : (2 * den * (p1 + 1 - r)) * (p1 + 1) ^ (r - 1) <
          (num * (p1 + 1)) * (p1 + 1) ^ (r - 1) := by linarith
      exact Nat.lt_of_mul_lt_mul_right this
    have hgap_mul : gap * (p1 + 1) ≤ 2 * r * den - 1 := by
      have hsub : 2 * den * (p1 + 1) - 2 * r * den = 2 * den * (p1 + 1 - r) := by
        have : 2 * r * den ≤ 2 * den * (p1 + 1) := by nlinarith
        zify [this, show r ≤ p1 + 1 by omega]; ring
      have hmul : gap * (p1 + 1) + num * (p1 + 1) = 2 * den * (p1 + 1) := by
        dsimp [gap]; zify [show num ≤ 2 * den by omega]; ring
      omega
    have hdiv : p1 + 1 ≤ (2 * r * den - 1) / gap := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      linarith
    omega

/-- Recursive crude upper bound proving `BddAbove` for every `n`. -/
def crudeBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, den => 2 * den
  | r + 2, den =>
    let pmax := 2 * (r + 2) * den
    pmax * crudeBound (r + 1) (den * pmax)

theorem list_prod_le_crudeBound : ∀ (r : ℕ) (ps : List ℕ) (num den : ℕ),
    ps.length = r → ps.Pairwise (· < ·) → (∀ p ∈ ps, 2 ≤ p) →
    0 < den → den ≤ num → num < 2 * den →
    (∀ pre, pre <+: ps → pre.length < r → num * (pre.map (· + 1)).prod < 2 * den * pre.prod) →
    2 * den * ps.prod < num * (ps.map (· + 1)).prod →
    ps.prod ≤ crudeBound r den
  | 0, [], _, _, _, _, _, _, _, _, _, hab => by simp at hab; omega
  | 1, [p], num, den, _, _, _, hden, hnd, hlt, _, hab => by
    simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil, crudeBound] at hab ⊢
    have : (2 * den - num) * p < num := by
      have : (2 * den - num) * p + num * p = 2 * den * p := by zify [show num ≤ 2 * den by omega]; ring
      linarith
    have h1 : 1 ≤ 2 * den - num := by omega
    have hp : p < num := lt_of_le_of_lt (Nat.le_mul_of_pos_left p h1) this
    omega
  | r + 2, p :: ps, num, den, hlen, hpw, hge2, hden, hnd, hlt, hpre, hab => by
    obtain ⟨hp_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hle : ∀ q ∈ p :: ps, p ≤ q := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact le_rfl
      · exact le_of_lt (hp_lt q hq)
    have hp_ub : p ≤ (2 * (r + 2) * den - 1) / (2 * den - num) - 1 :=
      head_le_pmax (by omega) hlen hle hden hnd hlt hab
    have hp_crude : p ≤ 2 * (r + 2) * den := by
      have h1 : (2 * (r + 2) * den - 1) / (2 * den - num) ≤ 2 * (r + 2) * den - 1 := Nat.div_le_self _ _
      omega
    have hpre1 : num * (p + 1) < 2 * den * p := by
      have := hpre [p] ⟨ps, rfl⟩ (by simp)
      simpa using this
    have hden' : 0 < den * p := Nat.mul_pos hden (by have := hge2 p List.mem_cons_self; omega)
    have hnd' : den * p ≤ num * (p + 1) := by nlinarith
    have hpre' : ∀ pre, pre <+: ps → pre.length < r + 1 →
        (num * (p + 1)) * (pre.map (· + 1)).prod < 2 * (den * p) * pre.prod := by
      intro pre hpref hplen
      have := hpre (p :: pre) (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩) (by simp; omega)
      simp only [List.map_cons, List.prod_cons] at this
      linarith
    have hab' : 2 * (den * p) * ps.prod < (num * (p + 1)) * (ps.map (· + 1)).prod := by
      simp only [List.map_cons, List.prod_cons] at hab
      linarith
    have hrec := list_prod_le_crudeBound (r + 1) ps (num * (p + 1)) (den * p)
      (by simp at hlen; omega) hpw' (fun q hq => hge2 q (List.mem_cons_of_mem _ hq))
      hden' hnd' (by linarith) hpre' hab'
    have hmono : ∀ k a b, a ≤ b → crudeBound k a ≤ crudeBound k b := by
      intro k
      induction k with
      | zero => intro _ _ _; exact le_rfl
      | succ k ih =>
        cases k with
        | zero => intro a b hab; dsimp [crudeBound]; omega
        | succ k =>
          intro a b hab
          dsimp [crudeBound]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hab)
            (ih _ _ (Nat.mul_le_mul hab (Nat.mul_le_mul_left _ hab)))
    rw [List.prod_cons, crudeBound]
    exact Nat.mul_le_mul hp_crude (hrec.trans (hmono (r + 1) _ _ (Nat.mul_le_mul_left den hp_crude)))

/-- Every squarefree odd primitive abundant number `m` decomposes into a sorted list `ps`
    of `m.primeFactors.card` odd primes whose product is `m`, with every proper prefix deficient. -/
theorem decomp_sqfOddPrimAbundant {m : ℕ} (hm : IsSqfOddPrimAbundant m) :
    ∃ ps : List ℕ, ps.length = m.primeFactors.card ∧ ps.Pairwise (· < ·) ∧
      (∀ p ∈ ps, p.Prime ∧ Odd p) ∧ ps.prod = m ∧
      (∀ pre, pre <+: ps → pre.length < ps.length → (pre.map (· + 1)).prod < 2 * pre.prod) ∧
      2 * ps.prod < (ps.map (· + 1)).prod := by
  obtain ⟨hodd, hsqf, hab, hprim⟩ := hm
  have hm0 : m ≠ 0 := hsqf.ne_zero
  let ps := m.primeFactors.sort (· ≤ ·)
  have hlen : ps.length = m.primeFactors.card := Finset.length_sort (· ≤ ·)
  have hnd : ps.Nodup := Finset.sort_nodup m.primeFactors (· ≤ ·)
  have hsorted : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort m.primeFactors (· ≤ ·)
  have hpw : ps.Pairwise (· < ·) := by
    have : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := by
      intro l hs hn
      induction l with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx_le, hxs_le⟩ := List.pairwise_cons.mp hs
        obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hn
        refine List.pairwise_cons.mpr ⟨fun y hy => lt_of_le_of_ne (hx_le y hy) ?_, ih hxs_le hxs_nd⟩
        rintro rfl; exact hx_not hy
    exact this ps hsorted hnd
  have hmem_iff : ∀ p, p ∈ ps ↔ p ∈ m.primeFactors := fun p => Finset.mem_sort (· ≤ ·)
  have hpr : ∀ p ∈ ps, p.Prime ∧ Odd p := by
    intro p hp
    have hpm := (hmem_iff p).mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hpdvd := Nat.dvd_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpdvd)
    exact ⟨hpp, hpp.odd_of_ne_two hp2⟩
  have hprod : ps.prod = m := by
    have h1 : ps.prod = ∏ p ∈ m.primeFactors, p := by
      rw [← Finset.prod_toList]
      have hperm : ps.Perm m.primeFactors.toList := by
        rw [List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList _)]
        intro x; simp [ps]
      exact hperm.prod_eq
    rw [h1]
    exact Nat.prod_primeFactors_of_squarefree hsqf
  have hsig_m : ArithmeticFunction.sigma 1 m = (ps.map (· + 1)).prod := by
    rw [← hprod]
    exact sigma_list_prod ps (fun p hp => (hpr p hp).1) hnd
  have hab' : 2 * ps.prod < (ps.map (· + 1)).prod := by
    rw [hprod, ← hsig_m, ← abundant_iff_two_mul_lt_sigma]
    exact hab
  have hpre : ∀ pre, pre <+: ps → pre.length < ps.length →
      (pre.map (· + 1)).prod < 2 * pre.prod := by
    intro pre hpref hlt
    obtain ⟨suf, hsuf⟩ := hpref
    have hpre_sub : ∀ q ∈ pre, q ∈ ps := fun q hq => by rw [← hsuf]; exact List.mem_append_left suf hq
    have hpre_pr : ∀ q ∈ pre, q.Prime := fun q hq => (hpr q (hpre_sub q hq)).1
    have hpre_nd : pre.Nodup := (List.nodup_append.mp (hsuf ▸ hnd)).1
    have hpre_dvd : pre.prod ∣ m := by rw [← hprod, ← hsuf, List.prod_append]; exact dvd_mul_right _ _
    have hsuf_ne : suf ≠ [] := by
      rintro rfl; simp at hsuf; subst hsuf; omega
    have hsuf_gt1 : 1 < suf.prod := by
      cases suf with
      | nil => exact absurd rfl hsuf_ne
      | cons y ys =>
        have hy : 2 ≤ y := (hpr y (by rw [← hsuf]; simp)).1.two_le
        have hys : 1 ≤ ys.prod := List.prod_pos (fun q hq => (hpr q (by rw [← hsuf]; simp [hq])).1.pos)
        rw [List.prod_cons]; nlinarith
    have hpre_pos : 0 < pre.prod := List.prod_pos (fun q hq => (hpre_pr q hq).pos)
    have hpre_lt : pre.prod < m := by
      rw [← hprod, ← hsuf, List.prod_append]
      exact lt_mul_of_one_lt_right hpre_pos hsuf_gt1
    have hdef := hprim pre.prod (Nat.mem_properDivisors.mpr ⟨hpre_dvd, hpre_lt⟩)
    rw [deficient_iff_sigma_lt hpre_pos.ne', sigma_list_prod pre hpre_pr hpre_nd] at hdef
    exact hdef
  exact ⟨ps, hlen, hpw, hpr, hprod, hpre, hab'⟩

theorem bddAbove_abundant (n : ℕ) :
    BddAbove {m : ℕ | IsSqfOddPrimAbundant m ∧ m.primeFactors.card = n} := by
  refine ⟨crudeBound n 1, fun m ⟨hm, hcard⟩ => ?_⟩
  obtain ⟨ps, hlen, hpw, hpr, hprod, hpre, hab⟩ := decomp_sqfOddPrimAbundant hm
  rw [← hprod]
  exact list_prod_le_crudeBound n ps 1 1 (hlen.trans hcard) hpw
    (fun p hp => (hpr p hp).1.two_le) (by omega) le_rfl (by omega)
    (fun pre hp hl => by simpa using hpre pre hp (by omega)) (by simpa using hab)

/-! ## Section 3: Exact upper bound `a 7 ≤ A7` via 587-node explicit kernel certificate -/

def A7 : ℕ := 1725553747427327895
def W : ℕ := 3278298202600507814120339275775985

def smallPrimes : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

def comp (v : ℕ) : Bool :=
  Nat.blt v 3 || Nat.beq (v % 2) 0 ||
    smallPrimes.any (fun q => Nat.beq (v % q) 0 && Nat.blt q v)

theorem comp_false_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) : comp p = false := by
  unfold comp
  have h3 : 3 ≤ p := by
    have := hp.two_le
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hmod2 : p % 2 ≠ 0 := by obtain ⟨k, rfl⟩ := hodd; omega
  rw [Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff,
    ne_eq, ne_eq, Nat.blt_eq, Nat.beq_eq]
  refine ⟨⟨by omega, hmod2⟩, ?_⟩
  rw [List.any_eq_false]
  intro q hq
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, not_and_or]
  by_cases hlt : q < p
  · left
    intro hdvd
    have hq2 : 2 ≤ q := by
      have : ∀ x ∈ smallPrimes, 2 ≤ x := by decide
      exact this q hq
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hdvd) with h1 | h2 <;> omega
  · exact Or.inr hlt

def allCompRange : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, w => comp w && allCompRange k (w + 1)

theorem allCompRange_sound : ∀ (k w x : ℕ), allCompRange k w = true →
    w ≤ x → x < w + k → comp x = true
  | 0, _, _, _, hx1, hx2 => by omega
  | k + 1, w, x, h, hx1, hx2 => by
    unfold allCompRange at h
    rw [Bool.and_eq_true] at h
    by_cases hxw : x = w
    · subst hxw; exact h.1
    · exact allCompRange_sound k (w + 1) x h.2 (by omega) (by omega)

theorem ge_of_allCompRange {lo v p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hlo : lo ≤ p) (hc : allCompRange (v - lo) lo = true) : v ≤ p := by
  by_contra hlt
  have h1 := allCompRange_sound (v - lo) lo p hc hlo (by omega)
  rw [comp_false_of_odd_prime hp hodd] at h1
  exact Bool.false_ne_true h1

def validLower : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, q :: qs => Nat.ble lo q && allCompRange (q - lo) lo && validLower (q + 2) qs

theorem validLower_pw_le : ∀ (lo : ℕ) (qs ps : List ℕ),
    qs.length = ps.length → validLower lo qs = true →
    ps.Pairwise (· < ·) → (∀ p ∈ ps, p.Prime ∧ Odd p) → (∀ p ∈ ps, lo ≤ p) →
    List.Forall₂ (· ≤ ·) qs ps
  | _, [], [], _, _, _, _, _ => List.Forall₂.nil
  | lo, q :: qs, p :: ps, hlen, hv, hpw, hpr, hlo => by
    unfold validLower at hv
    rw [Bool.and_eq_true, Bool.and_eq_true] at hv
    obtain ⟨hp_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    have hpp := (hpr p List.mem_cons_self).1
    have hpo := (hpr p List.mem_cons_self).2
    have hqp : q ≤ p := ge_of_allCompRange hpp hpo (hlo p List.mem_cons_self) hv.1.2
    refine List.Forall₂.cons hqp (validLower_pw_le (q + 2) qs ps (by simp at hlen; omega)
      hv.2 hpw' (fun r hr => hpr r (List.mem_cons_of_mem _ hr)) ?_)
    intro r hr
    have hlt := hp_lt r hr
    have hp2 : p % 2 = 1 := Nat.odd_iff.mp hpo
    have hr2 : r % 2 = 1 := Nat.odd_iff.mp (hpr r (List.mem_cons_of_mem _ hr)).2
    omega

theorem prod_ratio_mono : ∀ {qs ps : List ℕ},
    List.Forall₂ (· ≤ ·) qs ps →
    (ps.map (· + 1)).prod * qs.prod ≤ (qs.map (· + 1)).prod * ps.prod
  | [], [], _ => by simp
  | q :: qs, p :: ps, List.Forall₂.cons hqp hrest => by
    simp only [List.map_cons, List.prod_cons]
    have ih := prod_ratio_mono hrest
    have h1 : (p + 1) * q ≤ (q + 1) * p := by nlinarith
    calc (p + 1) * (ps.map (· + 1)).prod * (q * qs.prod)
        = ((p + 1) * q) * ((ps.map (· + 1)).prod * qs.prod) := by ring
      _ ≤ ((q + 1) * p) * ((qs.map (· + 1)).prod * ps.prod) := Nat.mul_le_mul h1 ih
      _ = (q + 1) * (qs.map (· + 1)).prod * (p * ps.prod) := by ring

inductive Cert
  | done_hi
  | done_empty
  | done_r1
  | done_r2_ub
  | done_r2_low
  | done_comp
  | done_low (qs : List ℕ)
  | done_skip (v0 : ℕ)
  | tight_hi (hi' : ℕ) (c : Cert)
  | tight_lo (lo' : ℕ) (c : Cert)
  | split (mid : ℕ) (l r : Cert)
  | step (v g n1 d1 nh : ℕ) (l r : Cert)

def checkCert : Cert → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | .done_hi, _, _, _, _, num, den => Nat.ble (2 * den) num
  | .done_empty, _, lo, hi, _, _, _ => Nat.blt hi lo
  | .done_r1, r, _, hi, P, _, _ => Nat.beq r 1 && Nat.ble (P * hi) A7
  | .done_r2_ub, r, lo, hi, P, num, den =>
    Nat.beq r 2 && Nat.blt num (2 * den) &&
      Nat.blt num ((2 * den - num) * lo) &&
      Nat.ble (P * hi * ((num * (hi + 1) - 1) / ((2 * den - num) * lo - num))) A7
  | .done_r2_low, r, lo, _, _, num, den =>
    Nat.beq r 2 && Nat.ble 1 lo && Nat.ble (num * (lo + 1) * (lo + 1)) (2 * den * lo * lo)
  | .done_comp, _, lo, hi, _, _, _ => Nat.beq lo hi && comp lo
  | .done_low qs, r, lo, _, _, num, den =>
    Nat.ble 1 lo && Nat.beq qs.length r && validLower lo qs &&
      Nat.ble (num * (qs.map (· + 1)).prod) (2 * den * qs.prod)
  | .done_skip v0, _, lo, hi, _, _, _ =>
    Nat.blt hi v0 && allCompRange (v0 - lo) lo
  | .tight_hi hi' c, r, lo, hi, P, num, den =>
    Nat.blt num (2 * den) && Nat.ble hi' hi &&
      (if Nat.beq r 1 then Nat.beq hi' ((num - 1) / (2 * den - num))
       else Nat.beq hi' ((2 * r * den - 1) / (2 * den - num) - 1)) &&
      checkCert c r lo hi' P num den
  | .tight_lo lo' c, r, lo, hi, P, num, den =>
    Nat.ble 2 r && Nat.blt num (2 * den) && Nat.ble lo lo' &&
      Nat.ble 1 lo' && Nat.ble ((2 * den - num) * (lo' - 1)) num &&
      checkCert c r lo' hi P num den
  | .split mid l rc, r, lo, hi, P, num, den =>
    checkCert l r lo mid P num den && checkCert rc r (mid + 1) hi P num den
  | .step v g n1 d1 nh l rc, r, lo, hi, P, num, den =>
    Nat.ble 2 r && Nat.ble lo v && Nat.beq (v % 2) 1 && allCompRange (v - lo) lo &&
      Nat.ble 1 g && Nat.beq (g * n1) (num * (v + 1)) && Nat.beq (g * d1) (den * v) &&
      (Nat.ble (2 * d1) n1 ||
        (if Nat.beq (r - 1) 1 then Nat.beq nh ((n1 - 1) / (2 * d1 - n1))
         else Nat.beq nh ((2 * (r - 1) * d1 - 1) / (2 * d1 - n1) - 1))) &&
      checkCert l (r - 1) (v + 2) nh (P * v) n1 d1 &&
      checkCert rc r (v + 2) hi P num den

def mainCert : Cert :=
  (.tight_hi 12 (.step 3 1 4 3 16 (.step 5 3 8 5 23 (.step 7 1 64 35 45 (.tight_lo 11 (.step 11 1 768 385 1153
  (.tight_lo 385 (.step 389 5 59904 29953 59904 (.tight_lo 29953 (.split 44928 (.split 37440 (.split 33696
  (.split 31824 (.split 30888 (.split 30420 (.split 30186 (.split 30069 (.split 30011 (.split 29982 (.split
  29967 (.split 29960 (.split 29956 (.split 29954 (.split 29953 .done_comp .done_comp) (.split 29955
  .done_comp .done_comp)) (.split 29958 (.split 29957 .done_comp .done_comp) (.split 29959 .done_r2_ub
  .done_r2_ub))) .done_r2_ub) .done_r2_ub) .done_r2_ub) .done_r2_ub) .done_r2_ub) .done_r2_ub) .done_r2_ub)
  .done_r2_ub) .done_r2_ub) .done_r2_ub) .done_r2_ub) .done_r2_ub)) (.step 397 1 305664 152845 23513
  (.tight_lo 11757 (.split 17635 (.split 14696 .done_r2_ub .done_r2_ub) .done_r2_ub)) (.step 401 1 308736
  154385 18161 (.tight_lo 9081 (.split 13621 .done_r2_ub .done_r2_ub)) (.step 409 5 62976 31493 12596
  (.tight_lo 6298 .done_r2_ub) (.step 419 35 9216 4609 9216 (.tight_lo 4609 .done_r2_ub) (.step 421 1 324096
  162085 8760 (.tight_lo 4380 .done_r2_ub) (.step 431 1 331776 165935 7060 (.tight_lo 3530 .done_r2_ub) (.step
  433 7 47616 23815 6803 (.tight_lo 3402 .done_r2_ub) (.step 439 55 6144 3073 6144 (.tight_lo 3073
  .done_r2_ub) (.step 443 1 340992 170555 5780 (.tight_lo 2890 .done_r2_ub) (.step 449 5 69120 34573 5317
  (.tight_lo 2659 .done_r2_ub) (.step 457 1 351744 175945 4819 (.tight_lo 2410 .done_r2_ub) (.step 461 77 4608
  2305 4608 (.tight_lo 2305 .done_r2_ub) (.step 463 1 356352 178255 4511 (.tight_lo 2256 .done_r2_ub) (.step
  467 1 359424 179795 4331 (.tight_lo 2166 .done_r2_ub) (.step 479 5 73728 36883 3881 (.tight_lo 1941
  .done_r2_ub) (.step 487 1 374784 187495 3639 (.tight_lo 1820 .done_r2_ub) (.step 491 1 377856 189035 3532
  (.tight_lo 1766 .done_r2_ub) (.step 499 5 76800 38423 3340 (.tight_lo 1670 .done_r2_ub) (.step 503 7 55296
  27665 3253 (.tight_lo 1627 .done_r2_ub) (.step 509 5 78336 39193 3134 (.tight_lo 1567 .done_r2_ub) (.step
  521 1 400896 200585 2927 (.tight_lo 1464 .done_r2_ub) (.step 523 1 402432 201355 2896 (.tight_lo 1448
  .done_r2_ub) (.step 541 1 416256 208285 2652 (.tight_lo 1326 .done_r2_ub) (.step 547 1 420864 210595 2582
  (.tight_lo 1291 .done_r2_ub) (.step 557 1 428544 214445 2478 (.tight_lo 1239 .done_r2_ub) (.step 563 1
  433152 216755 2420 (.tight_lo 1210 .done_r2_ub) (.step 569 5 87552 43813 2367 (.tight_lo 1184 .done_r2_ub)
  (.step 571 11 39936 19985 2350 (.tight_lo 1175 .done_r2_ub) (.step 577 1 443904 222145 2301 (.tight_lo 1151
  .done_r2_ub) (.step 587 7 64512 32285 2225 (.tight_lo 1113 .done_r2_ub) (.step 593 11 41472 20755 2183
  (.tight_lo 1092 .done_r2_ub) (.step 599 5 92160 46123 2144 (.tight_lo 1072 .done_r2_ub) (.step 601 7 66048
  33055 2131 (.tight_lo 1066 .done_r2_ub) (.step 607 1 466944 233695 2094 (.tight_lo 1047 .done_r2_ub) (.step
  613 1 471552 236005 2060 (.tight_lo 1030 .done_r2_ub) (.step 617 1 474624 237545 2038 (.tight_lo 1019
  .done_r2_ub) (.step 619 5 95232 47663 2027 (.tight_lo 1014 .done_r2_ub) (.step 631 1 485376 242935 1966
  (.tight_lo 983 .done_r2_ub) (.step 641 1 493056 246785 1919 (.tight_lo 960 .done_r2_ub) (.step 643 7 70656
  35365 1910 (.tight_lo 955 .done_r2_ub) (.step 647 1 497664 249095 1893 (.tight_lo 947 .done_r2_ub) (.step
  653 1 502272 251405 1868 (.tight_lo 934 .done_r2_ub) (.step 659 55 9216 4613 1844 (.tight_lo 922
  .done_r2_ub) (.step 661 1 508416 254485 1836 (.tight_lo 918 .done_r2_ub) (.step 673 1 517632 259105 1792
  (.tight_lo 896 .done_r2_ub) (.step 677 1 520704 260645 1778 (.tight_lo 889 .done_r2_ub) (.step 683 1 525312
  262955 1757 (.tight_lo 879 .done_r2_ub) (.step 691 1 531456 266035 1732 (.tight_lo 866 .done_r2_ub) (.step
  701 1 539136 269885 1701 (.tight_lo 851 .done_r2_ub) (.step 709 5 109056 54593 1678 (.tight_lo 839
  .done_r2_ub) (.step 719 5 110592 55363 1651 (.tight_lo 826 .done_r2_ub) (.step 727 7 79872 39985 1631
  (.tight_lo 816 .done_r2_ub) (.step 733 1 563712 282205 1616 (.tight_lo 808 .done_r2_ub) (.step 739 5 113664
  56903 1601 (.tight_lo 801 .done_r2_ub) (.step 743 1 571392 286055 1592 (.tight_lo 796 .done_r2_ub) (.step
  751 1 577536 289135 1574 (.tight_lo 787 .done_r2_ub) (.step 757 1 582144 291445 1561 (.tight_lo 781
  .done_r2_ub) (.step 761 1 585216 292985 1553 (.tight_lo 777 .done_r2_ub) (.step 769 385 1536 769 1536
  .done_r2_ub (.step 773 1 594432 297605 1529 .done_r2_ub (.step 787 1 605184 302995 1502 .done_r2_ub (.step
  797 7 87552 43835 1484 .done_r2_ub (.step 809 5 124416 62293 1464 .done_r2_ub (.step 811 7 89088 44605 1461
  .done_r2_ub (.step 821 1 631296 316085 1445 .done_r2_ub (.step 823 1 632832 316855 1442 .done_r2_ub (.step
  827 1 635904 318395 1436 .done_r2_ub (.step 829 5 127488 63833 1433 .done_r2_ub (.step 839 35 18432 9229
  1418 .done_r2_ub (.step 853 7 93696 46915 1399 .done_r2_ub (.step 857 11 59904 29995 1394 .done_r2_ub (.step
  859 5 132096 66143 1391 .done_r2_ub (.step 863 1 663552 332255 1386 .done_r2_ub (.step 877 1 674304 337645
  1368 .done_r2_ub (.step 881 7 96768 48455 1363 .done_r2_ub (.step 883 1 678912 339955 1361 .done_r2_ub
  (.step 887 1 681984 341495 1356 .done_r2_ub (.step 907 1 697344 349195 1334 .done_r2_ub (.step 911 1 700416
  350735 1330 .done_r2_ub (.step 919 5 141312 70763 1321 .done_r2_ub (.step 929 5 142848 71533 1311
  .done_r2_ub (.step 937 7 102912 51535 1303 .done_r2_ub (.step 941 1 723456 362285 1299 .done_r2_ub (.step
  947 1 728064 364595 1294 .done_r2_ub (.step 953 1 732672 366905 1288 .done_r2_ub (.step 967 11 67584 33845
  1276 .done_r2_ub (.step 971 1 746496 373835 1272 .done_r2_ub (.step 977 1 751104 376145 1267 .done_r2_ub
  (.step 983 1 755712 378455 1262 .done_r2_ub (.step 991 1 761856 381535 1256 .done_r2_ub (.step 997 1 766464
  383845 1251 .done_r2_ub (.step 1009 5 155136 77693 1242 .done_r2_ub (.step 1013 1 778752 390005 1239
  .done_r2_ub (.step 1019 5 156672 78463 1234 .done_r2_ub (.step 1021 7 112128 56155 1233 .done_r2_ub (.step
  1031 1 792576 396935 1226 .done_r2_ub (.step 1033 11 72192 36155 1224 .done_r2_ub (.step 1039 5 159744 80003
  1220 .done_r2_ub (.step 1049 35 23040 11539 1213 .done_r2_ub (.step 1051 1 807936 404635 1212 .done_r2_ub
  (.step 1061 1 815616 408485 1205 .done_r2_ub (.step 1063 7 116736 58465 1204 .done_r2_ub (.step 1069 5
  164352 82313 1200 .done_r2_ub (.step 1087 1 835584 418495 1189 .done_r2_ub (.step 1091 7 119808 60005 1187
  .done_r2_ub (.step 1093 1 840192 420805 1186 .done_r2_ub (.step 1097 1 843264 422345 1183 .done_r2_ub (.step
  1103 1 847872 424655 1180 .done_r2_ub (.step 1109 5 170496 85393 1176 .done_r2_ub (.step 1117 1 858624
  430045 1172 .done_r2_ub (.step 1123 1 863232 432355 1169 .done_r2_ub (.step 1129 5 173568 86933 1165
  .done_r2_ub (.done_low [1151, 1153,
  1163])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  (.step 13 7 128 65 193 (.tight_lo 65 (.step 67 1 8704 4355 2902 (.tight_lo 1451 .done_r2_ub) (.step 71 1
  9216 4615 1317 (.tight_lo 659 .done_r2_ub) (.step 73 1 9472 4745 1053 (.tight_lo 527 .done_r2_ub) (.step 79
  5 2048 1027 683 (.tight_lo 342 .done_r2_ub) (.step 83 1 10752 5395 566 (.tight_lo 283 .done_r2_ub) (.step 89
  5 2304 1157 461 (.tight_lo 231 .done_r2_ub) (.step 97 1 12544 6305 381 (.tight_lo 191 .done_r2_ub) (.step
  101 1 13056 6565 353 (.tight_lo 177 .done_r2_ub) (.step 103 13 1024 515 342 (.tight_lo 171 .done_r2_ub)
  (.step 107 1 13824 6955 322 (.tight_lo 161 .done_r2_ub) (.step 109 5 2816 1417 313 (.tight_lo 157
  .done_r2_ub) (.step 113 1 14592 7345 298 (.tight_lo 149 .done_r2_ub) (.step 127 1 16384 8255 261 (.tight_lo
  131 .done_r2_ub) (.step 131 1 16896 8515 253 .done_r2_ub (.step 137 1 17664 8905 242 .done_r2_ub (.step 139
  5 3584 1807 239 .done_r2_ub (.step 149 5 3840 1937 226 .done_r2_ub (.step 151 1 19456 9815 224 .done_r2_ub
  (.step 157 1 20224 10205 218 .done_r2_ub (.step 163 1 20992 10595 213 .done_r2_ub (.step 167 1 21504 10855
  209 .done_r2_ub (.step 173 1 22272 11245 205 .done_r2_ub (.step 179 5 4608 2327 201 .done_r2_ub (.step 181
  13 1792 905 200 .done_r2_ub (.done_low [191, 193, 197])))))))))))))))))))))))))) (.step 17 1 1152 595 92
  (.tight_lo 31 (.step 31 1 36864 18445 2836 (.tight_lo 1418 .done_r2_ub) (.step 37 1 43776 22015 345
  (.tight_lo 173 .done_r2_ub) (.step 41 7 6912 3485 239 (.tight_lo 120 .done_r2_ub) (.step 43 1 50688 25585
  211 (.tight_lo 106 .done_r2_ub) (.step 47 1 55296 27965 175 (.tight_lo 88 .done_r2_ub) (.step 53 1 62208
  31535 145 (.tight_lo 73 .done_r2_ub) (.step 59 5 13824 7021 127 (.tight_lo 64 .done_r2_ub) (.step 61 1 71424
  36295 123 .done_r2_ub (.step 67 17 4608 2345 113 .done_r2_ub (.step 71 1 82944 42245 108 .done_r2_ub (.step
  73 1 85248 43435 106 .done_r2_ub (.step 79 5 18432 9401 100 .done_r2_ub (.step 83 7 13824 7055 97
  .done_r2_ub (.done_low [89, 97, 101]))))))))))))))) (.step 19 5 256 133 78 (.tight_lo 26 (.step 29 1 7680
  3857 452 (.tight_lo 226 .done_r2_ub) (.step 31 1 8192 4123 304 (.tight_lo 152 .done_r2_ub) (.step 37 19 512
  259 171 (.tight_lo 86 .done_r2_ub) (.step 41 7 1536 779 140 (.tight_lo 70 .done_r2_ub) (.step 43 1 11264
  5719 130 (.tight_lo 65 .done_r2_ub) (.step 47 1 12288 6251 115 (.tight_lo 58 .done_r2_ub) (.step 53 1 13824
  7049 101 .done_r2_ub (.step 59 1 15360 7847 92 .done_r2_ub (.step 61 1 15872 8113 90 .done_r2_ub (.step 67 1
  17408 8911 85 .done_r2_ub (.step 71 1 18432 9443 82 .done_r2_ub (.done_low [73, 79, 83]))))))))))))) (.step
  23 1 1536 805 64 (.step 29 5 9216 4669 152 (.tight_lo 76 .done_r2_ub) (.step 31 1 49152 24955 130 (.tight_lo
  65 .done_r2_ub) (.step 37 1 58368 29785 98 (.tight_lo 49 .done_r2_ub) (.step 41 7 9216 4715 87 (.tight_lo 44
  .done_r2_ub) (.step 43 1 67584 34615 83 .done_r2_ub (.step 47 1 73728 37835 76 .done_r2_ub (.step 53 1 82944
  42665 70 .done_r2_ub (.step 59 5 18432 9499 66 .done_r2_ub (.done_low [61, 67, 71]))))))))) (.step 29 5 384
  203 54 (.step 31 1 12288 6293 83 (.tight_lo 42 .done_r2_ub) (.step 37 1 14592 7511 68 .done_r2_ub (.step 41
  7 2304 1189 63 .done_r2_ub (.step 43 1 16896 8729 61 .done_r2_ub (.step 47 1 18432 9541 57 .done_r2_ub
  (.done_low [53, 59, 61])))))) (.step 31 1 2048 1085 52 (.step 37 1 77824 40145 64 .done_r2_ub (.step 41 7
  12288 6355 59 .done_r2_ub (.step 43 1 90112 46655 57 .done_r2_ub (.done_low [47, 53, 59])))) (.step 37 1
  2432 1295 48 (.step 41 7 14592 7585 51 .done_r2_ub (.done_low [43, 47, 53])) (.done_low [41, 43, 47,
  53])))))))))) (.step 11 1 96 55 30 (.step 13 1 1344 715 48 (.tight_lo 16 (.step 17 1 24192 12155 411
  (.tight_lo 206 .done_r2_ub) (.step 19 5 5376 2717 186 (.tight_lo 93 .done_r2_ub) (.step 23 1 32256 16445 102
  (.tight_lo 51 .done_r2_ub) (.step 29 5 8064 4147 71 (.tight_lo 36 .done_r2_ub) (.step 31 1 43008 22165 66
  .done_r2_ub (.step 37 1 51072 26455 56 .done_r2_ub (.step 41 1 56448 29315 52 .done_r2_ub (.step 43 11 5376
  2795 51 .done_r2_ub (.done_low [47, 53, 59])))))))))) (.step 17 1 1728 935 38 (.step 19 5 6912 3553 72
  (.tight_lo 36 .done_r2_ub) (.step 23 1 41472 21505 54 (.tight_lo 27 .done_r2_ub) (.step 29 5 10368 5423 44
  .done_r2_ub (.step 31 1 55296 28985 42 .done_r2_ub (.done_low [37, 41, 43]))))) (.step 19 5 384 209 35
  (.step 23 1 9216 4807 47 .done_r2_ub (.step 29 1 11520 6061 39 .done_r2_ub (.done_low [31, 37, 41])))
  (.done_low [23, 29, 31, 37])))) (.step 13 1 112 65 27 (.step 17 1 2016 1105 33 (.step 19 5 8064 4199 49
  (.tight_lo 25 .done_r2_ub) (.step 23 1 48384 25415 40 .done_r2_ub (.step 29 5 12096 6409 34 .done_r2_ub
  (.done_low [31, 37, 41])))) (.step 19 5 448 247 31 (.step 23 1 10752 5681 36 .done_r2_ub (.done_low [29, 31,
  37])) (.done_low [23, 29, 31, 37]))) (.done_low [17, 19, 23, 29, 31])))) (.step 7 1 32 21 19 (.step 11 3 128
  77 22 (.step 13 7 256 143 27 (.step 17 1 4608 2431 37 .done_r2_ub (.step 19 1 5120 2717 33 .done_r2_ub
  (.done_low [23, 29, 31]))) (.done_low [17, 19, 23, 29])) (.done_low [13, 17, 19, 23, 29])) (.done_low [11,
  13, 17, 19, 23, 29]))) (.done_low [5, 7, 11, 13, 17, 19, 23])))

theorem mainCert_ok : checkCert mainCert 7 3 13 1 1 1 = true := by
  decide +kernel

theorem mul_ratio_lt {a b g x y : ℕ} (hg : 0 < g) (ha : g * a = x) (hb : g * b = y)
    (u v : ℕ) : a * u < b * v ↔ x * u < y * v := by
  rw [← ha, ← hb, mul_assoc, mul_assoc]
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h hg, fun h => Nat.lt_of_mul_lt_mul_left h⟩

theorem checkCert_sound : ∀ (c : Cert) (r lo hi P num den : ℕ),
    1 ≤ r → 0 < den → den ≤ num →
    checkCert c r lo hi P num den = true →
    ∀ ps : List ℕ, ps.length = r → ps.Pairwise (· < ·) →
      (∀ p ∈ ps, p.Prime ∧ Odd p) →
      (∀ p ∈ ps, lo ≤ p) →
      (match ps with | [] => True | p1 :: _ => p1 ≤ hi) →
      (∀ pre, pre <+: ps → pre.length < r → num * (pre.map (· + 1)).prod < 2 * den * pre.prod) →
      2 * den * ps.prod < num * (ps.map (· + 1)).prod →
      P * ps.prod ≤ A7
  | .done_hi, r, _, _, _, num, den, hr1, _, _, hok, ps, _, _, _, _, _, hpre, _ => by
    unfold checkCert at hok
    rw [Nat.ble_eq] at hok
    have h0 := hpre [] List.nil_prefix (by simp; omega)
    simp at h0; omega
  | .done_empty, r, lo, hi, _, _, _, hr1, _, _, hok, ps, hlen, _, _, hlo, hhi, _, _ => by
    unfold checkCert at hok
    rw [Nat.blt_eq] at hok
    cases ps with
    | nil => simp at hlen; omega
    | cons p1 _ => have := hlo p1 List.mem_cons_self; simp only at hhi; omega
  | .done_r1, r, _, hi, P, _, _, _, _, _, hok, ps, hlen, _, _, _, hhi, _, _ => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hok
    rcases hok with ⟨rfl, hA⟩
    rcases ps with _ | ⟨p1, _ | ⟨_, _⟩⟩
    · simp at hlen
    · simp only [List.prod_cons, List.prod_nil, mul_one]
      exact le_trans (Nat.mul_le_mul_left P hhi) hA
    · simp at hlen
  | .done_r2_ub, r, lo, hi, P, num, den, _, _, _, hok, ps, hlen, _, _, hlo, hhi, _, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.blt_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨⟨rfl, hlt⟩, hgap_lo⟩, hA⟩
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨_, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hab ⊢
      have hp1_lo : lo ≤ p1 := hlo p1 List.mem_cons_self
      set gap := 2 * den - num
      have hdenom_pos : 0 < gap * lo - num := by omega
      have hdenom_le : gap * lo - num ≤ gap * p1 - num := by
        have := Nat.mul_le_mul_left gap hp1_lo; omega
      have hp2_mul : (gap * lo - num) * p2 ≤ num * (hi + 1) - 1 := by
        have h1 : (gap * p1 - num) * p2 < num * (p1 + 1) := by
          have hsum : (gap * p1 - num) * p2 + num * (p1 + 1) * p2 = 2 * den * (p1 * p2) := by
            have hle_gp : num ≤ gap * p1 := by
              have := Nat.mul_le_mul_left gap hp1_lo; omega
            dsimp [gap] at hle_gp ⊢
            zify [show num ≤ 2 * den by omega, hle_gp]; ring
          nlinarith
        have h2 : (gap * lo - num) * p2 ≤ (gap * p1 - num) * p2 := Nat.mul_le_mul_right p2 hdenom_le
        have h3 : num * (p1 + 1) ≤ num * (hi + 1) := Nat.mul_le_mul_left num (by omega)
        omega
      have hp2_ub : p2 ≤ (num * (hi + 1) - 1) / (gap * lo - num) :=
        (Nat.le_div_iff_mul_le hdenom_pos).mpr (by linarith)
      calc P * (p1 * p2) = P * p1 * p2 := by ring
        _ ≤ P * hi * ((num * (hi + 1) - 1) / (gap * lo - num)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left P hhi) hp2_ub
        _ ≤ A7 := hA
    · simp at hlen
  | .done_r2_low, r, lo, _, _, num, den, _, _, _, hok, ps, hlen, hpw, _, hlo, _, _, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨rfl, hlo1⟩, hlow⟩
    rcases ps with _ | ⟨p1, _ | ⟨p2, _ | ⟨_, _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hab
      have hp1_lo : lo ≤ p1 := hlo p1 List.mem_cons_self
      have hp2_lo : lo ≤ p2 := hlo p2 (List.mem_cons_of_mem _ List.mem_cons_self)
      have h1 : (p1 + 1) * lo ≤ (lo + 1) * p1 := by nlinarith
      have h2 : (p2 + 1) * lo ≤ (lo + 1) * p2 := by nlinarith
      have h3 : num * ((p1 + 1) * (p2 + 1)) * (lo * lo) ≤
          num * ((lo + 1) * (lo + 1)) * (p1 * p2) := by
        have := Nat.mul_le_mul h1 h2; nlinarith
      have h4 : num * ((lo + 1) * (lo + 1)) * (p1 * p2) ≤
          2 * den * (lo * lo) * (p1 * p2) := by
        have := Nat.mul_le_mul_right (p1 * p2) hlow; nlinarith
      have h5 : 2 * den * (p1 * p2) * (lo * lo) < num * ((p1 + 1) * (p2 + 1)) * (lo * lo) :=
        Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
      linarith
    · simp at hlen
  | .done_comp, r, lo, hi, _, _, _, hr1, _, _, hok, ps, hlen, _, hpr, hlo, hhi, _, _ => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Nat.beq_eq] at hok
    cases ps with
    | nil => simp at hlen; omega
    | cons p1 _ =>
      have hp1 : p1 = lo := by have := hlo p1 List.mem_cons_self; simp only at hhi; omega
      subst hp1
      have hcf := comp_false_of_odd_prime (hpr p1 List.mem_cons_self).1 (hpr p1 List.mem_cons_self).2
      rw [hcf] at hok; exact absurd hok.2 Bool.false_ne_true
  | .done_low qs, r, lo, _, _, num, den, _, _, _, hok, ps, hlen, hpw, hpr, hlo, _, _, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨⟨hlo1, hqlen⟩, hval⟩, hlow⟩
    have hpw_le := validLower_pw_le lo qs ps (hqlen.trans hlen.symm) hval hpw hpr hlo
    have hratio := prod_ratio_mono hpw_le
    have hqs_pos : 0 < qs.prod := by
      have : ∀ l x, 1 ≤ l → validLower l x = true → ∀ q ∈ x, 1 ≤ q := by
        intro l x
        induction x generalizing l with
        | nil => intro _ _ _ hq; simp at hq
        | cons y ys ih =>
          intro hl hv q hq
          unfold validLower at hv
          rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at hv
          rcases List.mem_cons.mp hq with rfl | hq
          · omega
          · exact ih (y + 2) (by omega) hv.2 q hq
      exact List.prod_pos (this lo qs hlo1 hval)
    have hA : 2 * den * ps.prod * qs.prod < num * (ps.map (· + 1)).prod * qs.prod :=
      Nat.mul_lt_mul_of_pos_right hab hqs_pos
    have hB : num * ((ps.map (· + 1)).prod * qs.prod) ≤ num * ((qs.map (· + 1)).prod * ps.prod) :=
      Nat.mul_le_mul_left num hratio
    have hC : num * (qs.map (· + 1)).prod * ps.prod ≤ 2 * den * qs.prod * ps.prod :=
      Nat.mul_le_mul_right _ hlow
    linarith
  | .done_skip v0, r, lo, hi, _, _, _, hr1, _, _, hok, ps, hlen, _, hpr, hlo, hhi, _, _ => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Nat.blt_eq] at hok
    cases ps with
    | nil => simp at hlen; omega
    | cons p1 _ =>
      have hv0 := ge_of_allCompRange (hpr p1 List.mem_cons_self).1 (hpr p1 List.mem_cons_self).2
        (hlo p1 List.mem_cons_self) hok.2
      simp only at hhi; omega
  | .tight_hi hi' c, r, lo, hi, P, num, den, hr1, hden, hnd, hok, ps, hlen, hpw, hpr, hlo, hhi, hpre, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨⟨hlt, _⟩, hhi'_eq⟩, hc⟩
    refine checkCert_sound c r lo hi' P num den hr1 hden hnd hc ps hlen hpw hpr hlo ?_ hpre hab
    rcases ps with _ | ⟨p1, rest⟩
    · trivial
    · obtain ⟨hp1_lt, _⟩ := List.pairwise_cons.mp hpw
      have hp1_le : ∀ q ∈ p1 :: rest, p1 ≤ q := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact le_of_lt (hp1_lt q hq)
      split_ifs at hhi'_eq with hr_eq
      · rw [Nat.beq_eq] at hr_eq hhi'_eq
        subst hr_eq hhi'_eq
        have hrest : rest = [] := by cases rest with | nil => rfl | cons _ _ => simp at hlen
        subst hrest
        simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hab
        have h1 : (2 * den - num) * p1 ≤ num - 1 := by
          have : (2 * den - num) * p1 + num * p1 = 2 * den * p1 := by
            zify [show num ≤ 2 * den by omega]; ring
          have : (2 * den - num) * p1 < num := by linarith
          omega
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      · rw [Nat.beq_eq] at hhi'_eq
        have hr2 : 2 ≤ r := by
          have : r ≠ 1 := fun h => hr_eq (Nat.beq_eq.mpr h)
          omega
        rw [hhi'_eq]
        exact head_le_pmax hr2 hlen hp1_le hden hnd hlt hab
  | .tight_lo lo' c, r, lo, hi, P, num, den, hr1, hden, hnd, hok, ps, hlen, hpw, hpr, hlo, hhi, hpre, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.blt_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hr2, hlt⟩, _⟩, hlo'1⟩, hgap_le⟩, hc⟩
    have hlo' : ∀ p ∈ ps, lo' ≤ p := by
      cases ps with
      | nil => intro _ hp; simp at hp
      | cons p1 rest =>
        obtain ⟨hp1_lt, _⟩ := List.pairwise_cons.mp hpw
        have hpre1 : num * (p1 + 1) < 2 * den * p1 := by
          have := hpre [p1] ⟨rest, rfl⟩ (by simp; omega)
          simpa using this
        have hgap_p1 : num < (2 * den - num) * p1 := by
          have : (2 * den - num) * p1 + num * p1 = 2 * den * p1 := by
            zify [show num ≤ 2 * den by omega]; ring
          linarith
        have hp1_ge : lo' ≤ p1 := by
          by_contra hlt'
          have h1 : p1 ≤ lo' - 1 := by omega
          have h2 := Nat.mul_le_mul_left (2 * den - num) h1
          omega
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp1_ge
        · exact le_trans hp1_ge (le_of_lt (hp1_lt q hq))
    exact checkCert_sound c r lo' hi P num den hr1 hden hnd hc ps hlen hpw hpr hlo' hhi hpre hab
  | .split mid l rc, r, lo, hi, P, num, den, hr1, hden, hnd, hok, ps, hlen, hpw, hpr, hlo, hhi, hpre, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true] at hok
    cases ps with
    | nil => simp at hlen; omega
    | cons p1 rest =>
      obtain ⟨hp1_lt, _⟩ := List.pairwise_cons.mp hpw
      by_cases hm : p1 ≤ mid
      · exact checkCert_sound l r lo mid P num den hr1 hden hnd hok.1 (p1 :: rest)
          hlen hpw hpr hlo hm hpre hab
      · refine checkCert_sound rc r (mid + 1) hi P num den hr1 hden hnd hok.2 (p1 :: rest)
          hlen hpw hpr ?_ hhi hpre hab
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · omega
        · have := hp1_lt q hq; omega
  | .step v g n1 d1 nh l rc, r, lo, hi, P, num, den, hr1, hden, hnd, hok, ps, hlen, hpw, hpr, hlo, hhi, hpre, hab => by
    unfold checkCert at hok
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.ble_eq, Nat.ble_eq, Nat.beq_eq, Nat.ble_eq, Nat.beq_eq, Nat.beq_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr2, _⟩, hv_odd⟩, hallc⟩, hg1⟩, hgn1⟩, hgd1⟩, hnh⟩, hleft⟩, hright⟩
    cases ps with
    | nil => simp at hlen; omega
    | cons p1 rest =>
      obtain ⟨hp1_lt, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hv_le : v ≤ p1 := ge_of_allCompRange (hpr p1 List.mem_cons_self).1
        (hpr p1 List.mem_cons_self).2 (hlo p1 List.mem_cons_self) hallc
      by_cases hp1_v : p1 = v
      · subst hp1_v
        have hpre1 : num * (p1 + 1) < 2 * den * p1 := by
          have := hpre [p1] ⟨rest, rfl⟩ (by simp; omega)
          simpa using this
        have hlt_n1 : n1 < 2 * d1 := by
          have := (mul_ratio_lt (by omega : 0 < g) hgn1 hgd1 1 2).mpr (by linarith)
          linarith
        have hd1_pos : 0 < d1 := by
          have : 0 < g * d1 := by rw [hgd1]; exact Nat.mul_pos hden (hpr p1 List.mem_cons_self).1.pos
          by_contra h0; simp [show d1 = 0 by omega] at this
        have hnd1 : d1 ≤ n1 := by
          have : g * d1 ≤ g * n1 := by rw [hgd1, hgn1]; nlinarith
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hrest_pre : ∀ pre, pre <+: rest → pre.length < r - 1 →
            n1 * (pre.map (· + 1)).prod < 2 * d1 * pre.prod := by
          intro pre hpref hplen
          have horig := hpre (p1 :: pre) (List.cons_prefix_cons.mpr ⟨rfl, hpref⟩) (by simp; omega)
          simp only [List.map_cons, List.prod_cons] at horig
          have := (mul_ratio_lt (by omega : 0 < g) hgn1 hgd1 (pre.map (· + 1)).prod (2 * pre.prod)).mpr (by linarith)
          linarith
        have hrest_hab : 2 * d1 * rest.prod < n1 * (rest.map (· + 1)).prod := by
          simp only [List.map_cons, List.prod_cons] at hab
          have := (mul_ratio_lt (by omega : 0 < g) hgd1 hgn1 (2 * rest.prod) (rest.map (· + 1)).prod).mpr (by linarith)
          linarith
        rw [Bool.or_eq_true, Nat.ble_eq] at hnh
        have hnh_eq : (if Nat.beq (r - 1) 1 then Nat.beq nh ((n1 - 1) / (2 * d1 - n1))
                       else Nat.beq nh ((2 * (r - 1) * d1 - 1) / (2 * d1 - n1) - 1)) = true := by
          rcases hnh with hbad | hgood
          · omega
          · exact hgood
        have hrest_lo : ∀ q ∈ rest, p1 + 2 ≤ q := by
          intro q hq
          have hlt2 := hp1_lt q hq
          have ho2 : q % 2 = 1 := Nat.odd_iff.mp (hpr q (List.mem_cons_of_mem _ hq)).2
          omega
        have hrec : (P * p1) * rest.prod ≤ A7 := by
          refine checkCert_sound l (r - 1) (p1 + 2) nh (P * p1) n1 d1
            (by omega) hd1_pos hnd1 hleft rest (by simp at hlen; omega) hpw_rest
            (fun q hq => hpr q (List.mem_cons_of_mem _ hq)) hrest_lo ?_ hrest_pre hrest_hab
          rcases rest with _ | ⟨q1, qs2⟩
          · trivial
          · obtain ⟨hq1_lt, _⟩ := List.pairwise_cons.mp hpw_rest
            have hq1_le : ∀ q ∈ q1 :: qs2, q1 ≤ q := fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hq
              · exact le_rfl
              · exact le_of_lt (hq1_lt q hq)
            split_ifs at hnh_eq with hr1'
            · rw [Nat.beq_eq] at hr1' hnh_eq
              rw [hnh_eq]
              have hqs2 : qs2 = [] := by cases qs2 with | nil => rfl | cons _ _ => simp at hlen; omega
              subst hqs2
              simp only [List.prod_cons, List.prod_nil, mul_one, List.map_cons, List.map_nil] at hrest_hab
              have h1 : (2 * d1 - n1) * q1 ≤ n1 - 1 := by
                have : (2 * d1 - n1) * q1 + n1 * q1 = 2 * d1 * q1 := by
                  zify [show n1 ≤ 2 * d1 by omega]; ring
                have : (2 * d1 - n1) * q1 < n1 := by linarith
                omega
              exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            · rw [Nat.beq_eq] at hnh_eq
              have hr2' : 2 ≤ r - 1 := by
                have : r - 1 ≠ 1 := fun h => hr1' (Nat.beq_eq.mpr h)
                omega
              rw [hnh_eq]
              exact head_le_pmax hr2' (by simp only [List.length_cons] at hlen ⊢; omega) hq1_le hd1_pos hnd1 hlt_n1 hrest_hab
        rw [List.prod_cons]; linarith
      · have hp1_odd : p1 % 2 = 1 := Nat.odd_iff.mp (hpr p1 List.mem_cons_self).2
        have hp1_ge : v + 2 ≤ p1 := by omega
        refine checkCert_sound rc r (v + 2) hi P num den hr1 hden hnd hright (p1 :: rest)
          hlen hpw hpr ?_ hhi hpre hab
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hp1_ge
        · have := hp1_lt q hq; omega

theorem le_A7_of_sqfOddPrimAbundant7 {m : ℕ} (hm : IsSqfOddPrimAbundant m) (hc : m.primeFactors.card = 7) :
    m ≤ A7 := by
  obtain ⟨ps, hlen, hpw, hpr, hprod, hpre, hab⟩ := decomp_sqfOddPrimAbundant hm
  rw [hc] at hlen
  have hlo : ∀ p ∈ ps, 3 ≤ p := fun p hp => by
    have h2 := (hpr p hp).1.two_le
    obtain ⟨k, hk⟩ := (hpr p hp).2
    omega
  have hres : 1 * ps.prod ≤ A7 := by
    refine checkCert_sound mainCert 7 3 13 1 1 1 (by omega) (by omega) le_rfl mainCert_ok
      ps hlen hpw hpr hlo ?_ (fun pre hp hl => by simpa using hpre pre hp (by omega)) (by simpa using hab)
    rcases ps with _ | ⟨p1, rest⟩
    · trivial
    · have hp1_le : ∀ q ∈ p1 :: rest, p1 ≤ q := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw).1 q hq)
      have h := head_le_pmax (r := 7) (num := 1) (den := 1) (by omega) hlen hp1_le
        (by omega) le_rfl (by omega) (by simpa using hab)
      have h12 : p1 ≤ 12 := by simpa using h
      omega
  simpa [hprod] using hres

/-! ## Section 4: Exact `a 7 = A7`, `W ≤ a 8`, `RHS(7) < W`, and Disproof -/

private lemma p_389 : Nat.Prime 389 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 97]
    (prime_dvd_factors_of_eq (fs := [(2, 2), (97, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma p_547 : Nat.Prime 547 :=
  prime_of_lucas (a := 2) (by omega) (by omega) [2, 3, 7, 13]
    (prime_dvd_factors_of_eq (fs := [(2, 1), (3, 1), (7, 1), (13, 1)]) (by norm_num)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> norm_num))
    (by decide +kernel) (by decide +kernel)

private lemma A7_mem : IsSqfOddPrimAbundant A7 ∧ A7.primeFactors.card = 7 := by
  let init : List ℕ := [3, 5, 7, 11, 389, 29959]
  have hpr : ∀ q ∈ (128194559 :: init), q.Prime ∧ Odd q := by
    intro q hq
    simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨p_128194559, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨p_389, by rw [Nat.odd_iff]⟩
    · exact ⟨p_29959, by rw [Nat.odd_iff]⟩
  have hprod : (128194559 :: init).prod = A7 := by decide +kernel
  have hnd : (128194559 :: init).Nodup := by decide +kernel
  have hmax : ∀ q ∈ init, q ≤ 128194559 := by decide +kernel
  have hdef : (init.map (· + 1)).prod < 2 * init.prod := by decide +kernel
  have hab : 2 * (128194559 :: init).prod < ((128194559 :: init).map (· + 1)).prod := by decide +kernel
  refine ⟨hprod ▸ isSqfOddPrimAbundant_of_list hpr hnd hmax hdef hab, ?_⟩
  rw [← hprod, primeFactors_list_prod _ (fun q hq => (hpr q hq).1) hnd, List.toFinset_card_of_nodup hnd]
  rfl

private lemma W_mem : IsSqfOddPrimAbundant W ∧ W.primeFactors.card = 8 := by
  let init : List ℕ := [3, 5, 7, 11, 547, 1291, 271878149]
  have hpr : ∀ q ∈ (14783545363230719 :: init), q.Prime ∧ Odd q := by
    intro q hq
    simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨p_14783545363230719, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨by norm_num, by rw [Nat.odd_iff]⟩
    · exact ⟨p_547, by rw [Nat.odd_iff]⟩
    · exact ⟨p_1291, by rw [Nat.odd_iff]⟩
    · exact ⟨p_271878149, by rw [Nat.odd_iff]⟩
  have hprod : (14783545363230719 :: init).prod = W := by decide +kernel
  have hnd : (14783545363230719 :: init).Nodup := by decide +kernel
  have hmax : ∀ q ∈ init, q ≤ 14783545363230719 := by decide +kernel
  have hdef : (init.map (· + 1)).prod < 2 * init.prod := by decide +kernel
  have hab : 2 * (14783545363230719 :: init).prod < ((14783545363230719 :: init).map (· + 1)).prod := by
    decide +kernel
  refine ⟨hprod ▸ isSqfOddPrimAbundant_of_list hpr hnd hmax hdef hab, ?_⟩
  rw [← hprod, primeFactors_list_prod _ (fun q hq => (hpr q hq).1) hnd, List.toFinset_card_of_nodup hnd]
  rfl

private lemma a_seven_eq : a 7 = A7 := by
  apply le_antisymm
  · exact csSup_le ⟨A7, A7_mem⟩ (fun m ⟨hm, hc⟩ => le_A7_of_sqfOddPrimAbundant7 hm hc)
  · exact le_csSup (bddAbove_abundant 7) A7_mem

private lemma W_le_a_eight : W ≤ a 8 :=
  le_csSup (bddAbove_abundant 8) W_mem

private lemma gpf_A7 : gpf A7 = 128194559 := by
  let l : List ℕ := [3, 5, 7, 11, 389, 29959, 128194559]
  have hpr : ∀ q ∈ l, q.Prime := by
    intro q hq
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_389
    · exact p_29959
    · exact p_128194559
  have hprod : l.prod = A7 := by decide +kernel
  unfold gpf
  rw [← hprod, primeFactors_list_prod l hpr (by decide +kernel)]
  apply le_antisymm
  · refine Finset.sup_le fun q hq => ?_
    simp only [l, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [id] <;> omega
  · exact Finset.le_sup (f := id) (by simp [l] : 128194559 ∈ l.toFinset)

private lemma nextPrimeAfter_128194559 : nextPrimeAfter 128194559 = 128194589 := by
  unfold nextPrimeAfter
  apply le_antisymm
  · exact Nat.sInf_le ⟨p_128194589, by omega⟩
  · refine le_csInf ⟨128194589, p_128194589, by omega⟩ ?_
    rintro r ⟨hrp, hgt⟩
    by_contra hlt
    have hd_le : r - 128194560 ≤ 28 := by omega
    have hr_eq : r = 128194560 + (r - 128194560) := by omega
    generalize r - 128194560 = d at hd_le hr_eq
    subst hr_eq
    have hcomp : ∀ q, 2 ≤ q → q < 128194560 + d → (128194560 + d) % q = 0 → False := fun q hq1 hq2 hqm => by
      rcases hrp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hqm) with h1 | h2 <;> omega
    interval_cases d
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 11 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 3 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 5 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 43 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 3 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 23 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 13 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 3 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 7 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 31 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 3 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 11 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 5 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 3 (by omega) (by omega) (by decide +kernel)
    · exact hcomp 2 (by omega) (by omega) (by decide +kernel)

private lemma abundancy_base7 :
    abundancy (A7 / gpf A7 * nextPrimeAfter (gpf A7)) =
      (3451108302480384000 : ℚ) / 1725554151240195045 := by
  rw [gpf_A7, nextPrimeAfter_128194559]
  let l : List ℕ := [3, 5, 7, 11, 389, 29959, 128194589]
  have hpr : ∀ q ∈ l, q.Prime := by
    intro q hq
    simp only [l, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact p_389
    · exact p_29959
    · exact p_128194589
  have hprod : A7 / 128194559 * 128194589 = l.prod := by decide +kernel
  have hval : l.prod = 1725554151240195045 := by decide +kernel
  have hsval : (l.map (· + 1)).prod = 3451108302480384000 := by decide +kernel
  unfold abundancy
  rw [hprod, sigma_list_prod l hpr (by decide +kernel), hsval, hval]
  push_cast
  rfl

private lemma q_seven_le : q 7 ≤ 566684450325186 := by
  unfold q precprime
  rw [a_seven_eq, abundancy_base7]
  refine le_trans (Nat.findGreatest_le _) ?_
  have hlt : (1 : ℚ) / (2 / ((3451108302480384000 : ℚ) / 1725554151240195045) - 1) <
      ((566684450325186 + 1 : ℕ) : ℚ) := by norm_num
  have hfl := (Nat.floor_lt' (by omega)).mpr hlt
  omega

theorem disproof_main : ¬ (∀ n : ℕ, 5 ≤ n →
    a (n + 1) = a n / gpf (a n) * nextPrimeAfter (gpf (a n)) * q n) := by
  intro hmain
  have h7 := hmain 7 (by omega)
  rw [show 7 + 1 = 8 by rfl, a_seven_eq, gpf_A7, nextPrimeAfter_128194559] at h7
  have hbase : A7 / 128194559 * 128194589 = 1725554151240195045 := by decide +kernel
  rw [hbase] at h7
  have hW : W ≤ a 8 := W_le_a_eight
  have hq : q 7 ≤ 566684450325186 := q_seven_le
  have hub : a 8 ≤ 1725554151240195045 * 566684450325186 := by
    rw [h7]
    exact Nat.mul_le_mul_left _ hq
  have hcontra : 1725554151240195045 * 566684450325186 < W := by decide +kernel
  exact lt_irrefl W (lt_of_le_of_lt (hW.trans hub) hcontra)

end OMA.Disproof_oeis_a287581

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a287581.main) :=
  OMA.Disproof_oeis_a287581.disproof_main
