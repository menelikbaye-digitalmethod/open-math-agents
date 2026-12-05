import OMAStatements.S_oeis_a138320
import Mathlib

open ArithmeticFunction Finset

namespace A138320

noncomputable def iota : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩
noncomputable def muI : ArithmeticFunction ℝ := ⟨fun n => (moebius n : ℝ) / n, by simp⟩
noncomputable def A : ArithmeticFunction ℝ := ⟨fun n => (moebius n : ℝ) ^ 2 / (Nat.totient n : ℝ), by simp⟩
noncomputable def g : ArithmeticFunction ℝ := A * muI

lemma iota_apply (n : ℕ) : iota n = (n : ℝ)⁻¹ := rfl
lemma muI_apply (n : ℕ) : muI n = (moebius n : ℝ) / n := rfl
lemma A_apply (n : ℕ) : A n = (moebius n : ℝ) ^ 2 / (Nat.totient n : ℝ) := rfl

lemma iota_mul_muI : iota * muI = 1 := by
  ext n
  rw [mul_apply]
  have h : ∀ x ∈ n.divisorsAntidiagonal, iota x.1 * muI x.2 = (moebius x.2 : ℝ) / n := by
    intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    rw [iota_apply, muI_apply, ← hx.1]
    have h1 : (x.1 : ℝ) ≠ 0 := by
      have : x.1 ≠ 0 := by rintro h; simp [h] at hx; exact hx.2 hx.1.symm
      exact_mod_cast this
    have h2 : (x.2 : ℝ) ≠ 0 := by
      have : x.2 ≠ 0 := by rintro h; simp [h] at hx; exact hx.2 hx.1.symm
      exact_mod_cast this
    push_cast; field_simp
  rw [sum_congr rfl h, ← sum_div]
  have h3 : ∑ x ∈ n.divisorsAntidiagonal, (moebius x.2 : ℝ) = ((zeta * moebius : ArithmeticFunction ℤ) n : ℝ) := by
    rw [mul_apply]; push_cast
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have : x.1 ≠ 0 := by rintro h; simp [h] at hx; exact hx.2 hx.1.symm
    simp [zeta_apply, this]
  rw [h3, coe_zeta_mul_moebius]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [one_apply_ne hn]

lemma iota_mul_g : iota * g = A := by
  rw [g, ← mul_assoc, mul_comm iota A, mul_assoc, iota_mul_muI, mul_one]

lemma isMult_muI : muI.IsMultiplicative := by
  refine ⟨by simp [muI_apply], fun {m n} h => ?_⟩
  simp only [muI_apply, isMultiplicative_moebius.map_mul_of_coprime h]
  push_cast; ring

lemma isMult_A : A.IsMultiplicative := by
  refine ⟨by simp [A_apply], fun {m n} h => ?_⟩
  simp only [A_apply, isMultiplicative_moebius.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast; ring

lemma isMult_g : g.IsMultiplicative := isMult_A.mul isMult_muI

lemma mu_prime_pow_real {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (moebius (p ^ k) : ℝ) = if k = 0 then 1 else if k = 1 then -1 else 0 := by
  rcases k with _ | _ | k
  · simp
  · simp [moebius_apply_prime hp]
  · rw [moebius_apply_prime_pow hp (by omega)]; simp

lemma g_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p ^ k) = (∑ i ∈ range (k + 1), A (p ^ i) * muI (p ^ (k - i))) := by
  rw [g, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => A a * muI b),
    Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

lemma A_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    A (p ^ k) = if k = 0 then 1 else if k = 1 then 1 / ((p : ℝ) - 1) else 0 := by
  rw [A_apply, mu_prime_pow_real hp]
  rcases k with _ | _ | k
  · simp
  · simp [Nat.totient_prime hp, Nat.cast_sub hp.one_le]
  · simp

lemma muI_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    muI (p ^ k) = if k = 0 then 1 else if k = 1 then -1 / (p : ℝ) else 0 := by
  rw [muI_apply, mu_prime_pow_real hp]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp

noncomputable def c (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))

lemma g_p0 {p : ℕ} (hp : p.Prime) : g (p ^ 0) = 1 := by simp [isMult_g.map_one]
lemma g_p1 {p : ℕ} (hp : p.Prime) : g (p ^ 1) = c p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h4 : (p:ℝ) ≠ 0 := by linarith
  rw [g_prime_pow hp]; simp [sum_range_succ, A_pp hp, muI_pp hp, c]
  field_simp
  ring_nf
lemma g_p2 {p : ℕ} (hp : p.Prime) : g (p ^ 2) = - c p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h3 : (p:ℝ) - 1 ≠ 0 := by linarith
  have h4 : (p:ℝ) ≠ 0 := by linarith
  rw [g_prime_pow hp]; simp [sum_range_succ, A_pp hp, muI_pp hp, c]
  field_simp
lemma g_p3 {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 3 ≤ k) : g (p ^ k) = 0 := by
  rw [g_prime_pow hp]
  refine sum_eq_zero fun i hi => ?_
  rw [A_pp hp, muI_pp hp]
  simp at hi
  split_ifs <;> first | omega | simp


lemma summable_of_mult (f : ℕ → ℝ) (h0 : ∀ n, 0 ≤ f n) (h00 : f 0 = 0) (h1 : f 1 = 1)
    (hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n)
    (hpk : ∀ p : ℕ, p.Prime → ∀ k, 3 ≤ k → f (p ^ k) = 0)
    (x : ℕ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (hx : Summable x)
    (hxp : ∀ p : ℕ, p.Prime → f p + f (p ^ 2) ≤ x p) : Summable f := by
  refine summable_of_sum_range_le h0 (c := Real.exp (∑' n, x n)) fun N => ?_
  have hs : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    apply summable_of_ne_finset_zero (s := range 3)
    intro k hk
    simp at hk
    simp [hpk p hp k hk]
  obtain ⟨-, hS⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    h1 hmul hs (range N)
  have hloc : ∀ p : ℕ, p.Prime → ∑' n : ℕ, f (p ^ n) = 1 + f p + f (p ^ 2) := by
    intro p hp
    rw [tsum_eq_sum (s := range 3)]
    · simp [sum_range_succ, h1]
    · intro k hk; simp at hk; exact hpk p hp k hk
  calc ∑ i ∈ range N, f i
      = ∑ i ∈ (range N).subtype (· ∈ Nat.factoredNumbers (range N)), f i := by
        rw [Finset.sum_subtype_eq_sum_filter]
        symm
        apply Finset.sum_subset (filter_subset _ _)
        intro n hn hn'
        rcases eq_or_ne n 0 with rfl | hn0
        · exact h00
        · exfalso; apply hn'
          rw [mem_filter]
          refine ⟨hn, Nat.mem_factoredNumbers_of_primeFactors_subset hn0 fun p hp => ?_⟩
          simp only [mem_range] at hn ⊢
          exact lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) hn
    _ ≤ ∏ p ∈ range N with p.Prime, ∑' n : ℕ, f (p ^ n) :=
        sum_le_hasSum _ (fun i _ => h0 _) hS
    _ ≤ ∏ p ∈ range N with p.Prime, Real.exp (x p) := by
        apply prod_le_prod
        · intro p hp
          rw [mem_filter] at hp
          rw [hloc p hp.2]; linarith [h0 p, h0 (p ^ 2)]
        · intro p hp
          rw [mem_filter] at hp
          rw [hloc p hp.2]
          linarith [Real.add_one_le_exp (x p), hxp p hp.2]
    _ = Real.exp (∑ p ∈ range N with p.Prime, x p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' n, x n) := by
        gcongr
        exact hx.sum_le_tsum _ (fun i _ => hx0 i)

noncomputable def w (n : ℕ) : ℝ := |g n| * (n : ℝ) ^ (1 / 4 : ℝ)

lemma c_pos {p : ℕ} (hp : p.Prime) : 0 < c p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold c; apply div_pos one_pos; nlinarith

lemma c_le {p : ℕ} (hp : p.Prime) : c p ≤ 2 / (p : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold c
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith

lemma summable_w : Summable w := by
  have hsq : ∀ p : ℕ, ((p : ℝ) ^ 2) ^ (1 / 4 : ℝ) = (p : ℝ) ^ (1 / 2 : ℝ) := by
    intro p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  apply summable_of_mult w (fun n => by unfold w; positivity) (by simp [w])
    (by simp [w, isMult_g.map_one]) (x := fun n => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
  · intro m n h
    simp only [w, isMult_g.map_mul_of_coprime h, Nat.cast_mul, abs_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  · intro p hp k hk
    simp [w, g_p3 hp k hk]
  · exact fun n => by positivity
  · exact (Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 3 / 2)).mul_left 4
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have e1 := g_p1 hp
    rw [pow_one] at e1
    simp only [w, e1, g_p2 hp, abs_neg, abs_of_pos (c_pos hp), Nat.cast_pow, hsq]
    have hq : (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h32 : (p : ℝ) ^ (3 / 2 : ℝ) = (p : ℝ) ^ 2 / (p : ℝ) ^ (1 / 2 : ℝ) := by
      rw [eq_div_iff (by positivity), ← Real.rpow_add hp0, ← Real.rpow_natCast]; norm_num
    rw [h32, inv_div]
    have hs0 : 0 < (p : ℝ) ^ (1 / 2 : ℝ) := by positivity
    have := c_le hp
    calc c p * (p : ℝ) ^ (1 / 4 : ℝ) + c p * (p : ℝ) ^ (1 / 2 : ℝ)
        ≤ 2 / (p : ℝ) ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) + 2 / (p : ℝ) ^ 2 * (p : ℝ) ^ (1 / 2 : ℝ) := by
          gcongr
    _ = 4 * ((p : ℝ) ^ (1 / 2 : ℝ) / (p : ℝ) ^ 2) := by ring

lemma log_bound (n : ℕ) : |g n| * (1 + Real.log n) ≤ 5 * w n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [w]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hl := Real.log_le_rpow_div (x := (n : ℝ)) (by positivity) (by norm_num : (0:ℝ) < 1 / 4)
  have hr : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  unfold w
  have : 1 + Real.log n ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [div_eq_mul_inv] at hl; norm_num at hl; linarith
  nlinarith [abs_nonneg (g n)]

lemma summable_bound : Summable (fun n => |g n| * (1 + Real.log n)) :=
  (summable_w.mul_left 5).of_nonneg_of_le
    (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have := Real.log_nonneg h1
      positivity) log_bound

lemma summable_abs_g : Summable (fun n => |g n|) :=
  summable_bound.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have := Real.log_nonneg h1
    nlinarith [abs_nonneg (g n)])


lemma local_one {p : ℕ} (hp : p.Prime) : ∑' e : ℕ, g (p ^ e) = 1 := by
  rw [tsum_eq_sum (s := range 3)]
  · have e1 := g_p1 hp; rw [pow_one] at e1
    simp [sum_range_succ, isMult_g.map_one, e1, g_p2 hp]
  · intro k hk; simp at hk; exact g_p3 hp k hk

lemma summable_norm_g : Summable (fun n => ‖g n‖) := by
  simpa [Real.norm_eq_abs] using summable_abs_g

lemma tsum_g : ∑' n, g n = 1 := by
  have h := isMult_g.eulerProduct_hasProd summable_norm_g
  have e : (fun q : Nat.Primes => ∑' e : ℕ, g ((q : ℕ) ^ e)) = fun _ => 1 :=
    funext fun q => local_one q.2
  rw [e] at h
  exact h.unique hasProd_one

lemma g_cubefree {n p : ℕ} (hp : p.Prime) (hg : g n ≠ 0) : n.factorization p ≤ 2 := by
  by_contra hc
  push Not at hc
  have hn : n ≠ 0 := by rintro rfl; simp at hg
  apply hg
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p,
    isMult_g.map_mul_of_coprime ((Nat.coprime_ordCompl hp hn).pow_left _),
    g_p3 hp _ (by omega), zero_mul]

noncomputable def gz (p : ℕ) (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => g n * z ^ (n.factorization p), by simp⟩

lemma gz_apply (p : ℕ) (z : ℝ) (n : ℕ) : gz p z n = g n * z ^ (n.factorization p) := rfl

lemma isMult_gz (p : ℕ) (z : ℝ) : (gz p z).IsMultiplicative := by
  refine ⟨by simp [gz_apply, isMult_g.map_one], fun {m n} h => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm
  · simp [gz_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [gz_apply]
  simp only [gz_apply, isMult_g.map_mul_of_coprime h, Nat.factorization_mul hm hn,
    Finsupp.add_apply, pow_add]
  ring

lemma summable_gz {p : ℕ} (hp : p.Prime) (z : ℝ) (hz : |z| ≤ 2) :
    Summable (fun n => ‖gz p z n‖) := by
  refine (summable_abs_g.mul_left 4).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [gz_apply, Real.norm_eq_abs, abs_mul, abs_pow]
  by_cases hg : g n = 0
  · simp [hg]
  have hv := g_cubefree hp hg
  have : |z| ^ (n.factorization p) ≤ 4 := by
    calc |z| ^ (n.factorization p) ≤ 2 ^ (n.factorization p) :=
          pow_le_pow_left₀ (abs_nonneg z) hz _
    _ ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hv
    _ = 4 := by norm_num
  nlinarith [abs_nonneg (g n)]

lemma tsum_gz {p : ℕ} (hp : p.Prime) (z : ℝ) (hz : |z| ≤ 2) :
    ∑' n, gz p z n = 1 + c p * z - c p * z ^ 2 := by
  have hs := summable_gz hp z hz
  have h := (isMult_gz p z).eulerProduct_hasProd hs
  classical
  have e : (fun q : Nat.Primes => ∑' e : ℕ, gz p z ((q : ℕ) ^ e)) =
      fun q => if q = ⟨p, hp⟩ then 1 + c p * z - c p * z ^ 2 else 1 := by
    funext q
    split_ifs with hq
    · subst hq
      rw [tsum_eq_sum (s := range 3)]
      · have e1 := g_p1 hp; rw [pow_one] at e1
        simp [sum_range_succ, gz_apply, isMult_g.map_one, hp.factorization_pow, e1, g_p2 hp]
        ring
      · intro k hk; simp at hk; simp [gz_apply, g_p3 hp k hk]
    · have hqp : (q : ℕ) ≠ p := fun e => hq (Subtype.ext e)
      rw [← local_one q.2]
      congr 1; ext e
      simp [gz_apply, q.2.factorization_pow, Finsupp.single_apply, hqp]
  rw [e] at h
  exact h.unique (hasProd_ite_eq _ _)

lemma tsum_g_val {p : ℕ} (hp : p.Prime) :
    ∑' n, g n * (n.factorization p : ℝ) = - c p := by
  have h2 := (summable_gz hp 2 (by norm_num)).of_norm
  have h0 := (summable_gz hp 0 (by norm_num)).of_norm
  have hpt : ∀ n, g n * (n.factorization p : ℝ) = (gz p 2 n - gz p 0 n) / 2 := by
    intro n
    by_cases hg : g n = 0
    · simp [gz_apply, hg]
    have hv := g_cubefree hp hg
    rw [gz_apply, gz_apply]
    interval_cases (n.factorization p) <;> simp <;> ring
  simp_rw [hpt]
  rw [tsum_div_const, h2.tsum_sub h0, tsum_gz hp 2 (by norm_num), tsum_gz hp 0 (by norm_num)]
  ring


lemma tsum_fact_log (n : ℕ) :
    ∑' p : ℕ, (n.factorization p : ℝ) * Real.log p = Real.log n := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, tsum_eq_sum (s := n.factorization.support)]
  intro p hp
  rw [Finsupp.notMem_support_iff.mp hp]; simp

lemma summable_fact_log (n : ℕ) :
    Summable (fun p : ℕ => (n.factorization p : ℝ) * Real.log p) := by
  apply summable_of_ne_finset_zero (s := n.factorization.support)
  intro p hp
  rw [Finsupp.notMem_support_iff.mp hp]; simp

lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := Real.log_natCast_nonneg n

lemma tsum_g_log :
    ∑' n, g n * Real.log n =
      - ∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1)) := by
  let F : ℕ → ℕ → ℝ := fun n p => g n * ((n.factorization p : ℝ) * Real.log p)
  have hF : F = fun n p => g n * ((n.factorization p : ℝ) * Real.log p) := rfl
  have step1 : ∀ n, ∑' p, F n p = g n * Real.log n := by
    intro n; simp only [hF]; rw [tsum_mul_left, tsum_fact_log]
  have hGs : Summable (fun x : ℕ × ℕ =>
      |g x.1| * ((x.1.factorization x.2 : ℝ) * Real.log x.2)) := by
    have hG0 : 0 ≤ (fun x : ℕ × ℕ =>
        |g x.1| * ((x.1.factorization x.2 : ℝ) * Real.log x.2)) := fun x => by
      have := log_nat_nonneg x.2
      dsimp only [Pi.zero_apply]
      positivity
    rw [summable_prod_of_nonneg hG0]
    refine ⟨fun n => (summable_fact_log n).mul_left |g n|, ?_⟩
    have e : (fun n : ℕ => ∑' p : ℕ, |g n| * ((n.factorization p : ℝ) * Real.log p)) =
        fun n => |g n| * Real.log n := funext fun n => by rw [tsum_mul_left, tsum_fact_log]
    rw [e]
    refine summable_bound.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    · have := log_nat_nonneg n; positivity
    · have := abs_nonneg (g n); nlinarith
  have hFs : Summable (Function.uncurry F) := by
    refine hGs.of_norm_bounded (fun x => ?_)
    have h1 := log_nat_nonneg x.2
    simp only [Function.uncurry, hF, Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_of_nonneg h1,
      le_refl]
  have step4 : ∀ p : ℕ, ∑' n, F n p =
      if p.Prime then -(Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) else 0 := by
    intro p
    have : ∀ n, F n p = Real.log p * (g n * (n.factorization p : ℝ)) := fun n => by
      simp only [hF]; ring
    simp_rw [this]
    rw [tsum_mul_left]
    split_ifs with hp
    · rw [tsum_g_val hp, c]; ring
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  calc ∑' n, g n * Real.log n = ∑' n, ∑' p, F n p := by simp_rw [step1]
    _ = ∑' p, ∑' n, F n p := hFs.tsum_comm.symm
    _ = ∑' p : ℕ, if p.Prime then -(Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) else 0 := by
        simp_rw [step4]
    _ = _ := by
        rw [← tsum_neg]
        have hinj : Function.Injective (fun q : Nat.Primes => (q : ℕ)) := Subtype.val_injective
        rw [← hinj.tsum_eq (f := fun p : ℕ =>
          if p.Prime then -(Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) else 0)]
        · refine tsum_congr fun q => ?_
          simp [q.2]
        · intro p hp
          by_cases h : p.Prime
          · exact ⟨⟨p, h⟩, rfl⟩
          · simp [h] at hp


open Filter Topology

lemma harmonic_mono' {m n : ℕ} (h : m ≤ n) : (harmonic m : ℝ) ≤ harmonic n := by
  have : harmonic m ≤ harmonic n := by
    unfold harmonic
    apply sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr h)
    intro i _ _; positivity
  exact_mod_cast this

lemma lt_mul_div_add_one {n d : ℕ} (hd : 0 < d) : n < d * (n / d + 1) := by
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n hd
  rw [mul_add, mul_one]
  linarith

lemma harm_bound {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    |(harmonic (n / d) : ℝ) - harmonic n| ≤ 1 + Real.log d := by
  have hm : (harmonic (n / d) : ℝ) ≤ harmonic n := harmonic_mono' (Nat.div_le_self n d)
  rw [abs_of_nonpos (by linarith)]
  have h1 := harmonic_le_one_add_log n
  have h2 := log_add_one_le_harmonic (n / d)
  have h3 : Real.log n ≤ Real.log d + Real.log ↑(n / d + 1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by exact_mod_cast hn)
    exact_mod_cast (lt_mul_div_add_one (n := n) hd).le
  linarith

lemma harm_tendsto {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun n : ℕ => (harmonic (n / d) : ℝ) - harmonic n) atTop
      (𝓝 (- Real.log d)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : Tendsto (fun n : ℕ => n / d) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b; refine ⟨b * d, fun n hn => ?_⟩
    rw [Nat.le_div_iff_mul_le hd]; exact hn
  have hA := (Real.tendsto_harmonic_sub_log_add_one).comp hdiv
  have hB := Real.tendsto_harmonic_sub_log_add_one
  set r : ℕ → ℝ := fun n => (((n / d : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) with hr
  have hlim1 : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  have hlim0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlo : Tendsto (fun n : ℕ => (1 / (d : ℝ)) * ((n : ℝ) / (n + 1))) atTop (𝓝 (1 / d)) := by
    simpa using hlim1.const_mul (1 / (d : ℝ))
  have hhi : Tendsto (fun n : ℕ => (1 / (d : ℝ)) * ((n : ℝ) / (n + 1)) + 1 / ((n : ℝ) + 1))
      atTop (𝓝 (1 / d)) := by
    simpa using hlo.add hlim0
  have hrt : Tendsto r atTop (𝓝 (1 / d)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · simp only [hr]
      have : (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
        rw [← Nat.floor_div_eq_div (K := ℝ)]
        exact (Nat.lt_floor_add_one _).le
      rw [show (1 / (d : ℝ)) * ((n : ℝ) / (n + 1)) = ((n : ℝ) / d) / (n + 1) by ring]
      gcongr
    · simp only [hr]
      have : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
      rw [show (1 / (d : ℝ)) * ((n : ℝ) / (n + 1)) + 1 / ((n : ℝ) + 1) =
        ((n : ℝ) / d + 1) / (n + 1) by ring]
      gcongr
  have hlog : Tendsto (fun n => Real.log (r n)) atTop (𝓝 (Real.log (1 / d))) :=
    hrt.log (by positivity)
  rw [one_div, Real.log_inv] at hlog
  have hsum := (hA.sub hB).add hlog
  rw [sub_self, zero_add] at hsum
  refine hsum.congr (fun n => ?_)
  simp only [Function.comp, hr]
  rw [Real.log_div (by positivity) (by positivity)]
  push_cast
  ring

lemma A_eq : g * iota = A := by rw [mul_comm, iota_mul_g]

lemma sum_iota (M : ℕ) : ∑ m ∈ Ioc 0 M, iota m = (harmonic M : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

lemma Icc_one_eq (n : ℕ) : Icc 1 n = Ioc 0 n := by ext k; simp; omega

lemma FH_eq (n : ℕ) :
    ((OMA.S_oeis_a138320.F n - OMA.S_oeis_a138320.H n : ℚ) : ℝ) =
      ∑' d, g d * ((harmonic (n / d) : ℝ) - harmonic n) := by
  have hF : ((OMA.S_oeis_a138320.F n : ℚ) : ℝ) = ∑ d ∈ Ioc 0 n, g d * (harmonic (n / d) : ℝ) := by
    unfold OMA.S_oeis_a138320.F
    push_cast
    rw [Icc_one_eq]
    have : ∀ k ∈ Ioc 0 n, ((moebius k : ℤ) : ℝ) ^ 2 / (Nat.totient k : ℝ) = (g * iota) k := by
      intro k _; rw [A_eq]; rfl
    rw [sum_congr rfl this, sum_Ioc_mul_eq_sum_sum]
    simp_rw [sum_iota]
  have hH : ((OMA.S_oeis_a138320.H n : ℚ) : ℝ) = harmonic n := by
    unfold OMA.S_oeis_a138320.H
    rw [harmonic_eq_sum_Icc]
    simp [one_div]
  have hs1 : Summable (fun d => g d * (harmonic (n / d) : ℝ)) := by
    apply summable_of_ne_finset_zero (s := Ioc 0 n)
    intro d hd
    simp only [mem_Ioc, not_and, not_le] at hd
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp
    · rw [Nat.div_eq_of_lt (hd hd0)]; simp
  have hs2 : Summable (fun d => g d * (harmonic n : ℝ)) :=
    (summable_abs_g.of_abs).mul_right _
  simp_rw [mul_sub]
  rw [hs1.tsum_sub hs2, tsum_mul_right, tsum_g, one_mul, Rat.cast_sub, hF, hH]
  congr 1
  rw [tsum_eq_sum (s := Ioc 0 n)]
  intro d hd
  simp only [mem_Ioc, not_and, not_le] at hd
  rcases Nat.eq_zero_or_pos d with rfl | hd0
  · simp
  · rw [Nat.div_eq_of_lt (hd hd0)]; simp

end A138320

open A138320

theorem OMA.solution : type_of% @OMA.S_oeis_a138320.main := by
  rw [show (∑' p : Nat.Primes, Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) * (((p : ℕ) : ℝ) - 1))) =
      ∑' d, g d * (- Real.log d) by
    simp_rw [mul_neg, tsum_neg, tsum_g_log, neg_neg]]
  simp_rw [FH_eq]
  refine tendsto_tsum_of_dominated_convergence (bound := fun d => |g d| * (1 + Real.log d))
    summable_bound (fun d => ?_) ?_
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact (harm_tendsto hd).const_mul (g d)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (harm_bound hn hd) (abs_nonneg _)
