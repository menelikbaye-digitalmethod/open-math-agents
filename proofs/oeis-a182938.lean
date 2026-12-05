import OMAStatements.S_oeis_a182938

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OEISA182938Proof

open OMA.S_oeis_a182938 Filter Topology BigOperators

/-! ### Part 1: Multiplicative functions `b`, `g` and Möbius convolution -/

private noncomputable def b (n : ℕ) : ℝ :=
  if n = 0 then 0 else (a n : ℝ) / (n : ℝ)

private noncomputable def gpp (p e : ℕ) : ℝ :=
  if e = 0 then 1
  else (Nat.choose p e : ℝ) / (p : ℝ) ^ e - (Nat.choose p (e - 1) : ℝ) / (p : ℝ) ^ (e - 1)

private noncomputable def g (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∏ p ∈ d.primeFactors, gpp p (d.factorization p)

private lemma prod_primeFactors_mul {α : Type*} [CommMonoid α] (f : ℕ → ℕ → α)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : Nat.Coprime m n) :
    (∏ p ∈ (m * n).primeFactors, f p ((m * n).factorization p)) =
    (∏ p ∈ m.primeFactors, f p (m.factorization p)) *
    (∏ p ∈ n.primeFactors, f p (n.factorization p)) := by
  rw [Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpn : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hfn : n.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      by_contra h
      push Not at h
      exact hpn (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfn, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpm : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have hfm : m.factorization p = 0 := by
      rw [Nat.factorization_eq_zero_iff]
      by_contra h
      push Not at h
      exact hpm (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, hfm, zero_add]

private lemma b_one : b 1 = 1 := by
  simp [b, a]

private lemma g_one : g 1 = 1 := by
  simp [g]

private lemma b_mul {m n : ℕ} (hcop : Nat.Coprime m n) : b (m * n) = b m * b n := by
  by_cases hm : m = 0
  · subst hm; simp [b]
  by_cases hn : n = 0
  · subst hn; simp [b]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [b, hm, hn, hmn, ↓reduceIte, a]
  rw [prod_primeFactors_mul (fun p e => Nat.choose p e) hm hn hcop]
  push_cast
  ring

private lemma g_mul {m n : ℕ} (hcop : Nat.Coprime m n) : g (m * n) = g m * g n := by
  by_cases hm : m = 0
  · subst hm; simp [g]
  by_cases hn : n = 0
  · subst hn; simp [g]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  simp only [g, hm, hn, hmn, ↓reduceIte]
  exact prod_primeFactors_mul gpp hm hn hcop

private lemma b_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    b (p ^ k) = (Nat.choose p k : ℝ) / (p : ℝ) ^ k := by
  rcases k with _ | k
  · simp [b_one]
  · have hne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [b, hne, ↓reduceIte, a, Nat.primeFactors_pow p (Nat.succ_ne_zero k),
      hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
    push_cast
    rfl

private lemma g_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    g (p ^ k) = gpp p k := by
  rcases k with _ | k
  · simp [g_one, gpp]
  · have hne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    simp only [g, hne, ↓reduceIte, Nat.primeFactors_pow p (Nat.succ_ne_zero k),
      hp.primeFactors, Finset.prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

private lemma sum_gpp_range {p : ℕ} (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), gpp p j = (Nat.choose p k : ℝ) / (p : ℝ) ^ k := by
  induction k with
  | zero => simp [gpp]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp [gpp]

private lemma sum_divisors_mul_of_coprime (f : ℕ → ℝ) (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    {u v : ℕ} (hcop : Nat.Coprime u v) :
    ∑ d ∈ (u * v).divisors, f d = (∑ d₁ ∈ u.divisors, f d₁) * (∑ d₂ ∈ v.divisors, f d₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_bij (fun x _ => x.1 * x.2) ?_ ?_ ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_product, Nat.mem_divisors] at hx
    rw [Nat.mem_divisors]
    exact ⟨mul_dvd_mul hx.1.1 hx.2.1, mul_ne_zero hx.1.2 hx.2.2⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hx hy
    have hc1 : Nat.Coprime x.1 y.2 := hcop.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hy.2.1
    have hc2 : Nat.Coprime y.1 x.2 := hcop.coprime_dvd_left hy.1.1 |>.coprime_dvd_right hx.2.1
    have h1 : x.1 ∣ y.1 := hc1.dvd_of_dvd_mul_right ⟨x.2, hxy.symm⟩
    have h2 : y.1 ∣ x.1 := hc2.dvd_of_dvd_mul_right ⟨y.2, hxy⟩
    have hx1 : x.1 = y.1 := Nat.dvd_antisymm h1 h2
    have hx1_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 (Nat.pos_of_ne_zero hx.1.2)
    have hx2 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hx1_pos (hx1 ▸ hxy)
    exact Prod.ext hx1 hx2
  · intro d hd
    rw [Nat.mem_divisors] at hd
    have hdu : Nat.gcd d u ∣ u := Nat.gcd_dvd_right d u
    have hdv : Nat.gcd d v ∣ v := Nat.gcd_dvd_right d v
    have hprod : Nat.gcd d u * Nat.gcd d v = d := by
      have h1 : Nat.gcd d (u * v) = d := Nat.gcd_eq_left hd.1
      exact (hcop.gcd_mul d).symm.trans h1
    refine ⟨(Nat.gcd d u, Nat.gcd d v), ?_, hprod⟩
    simp only [Finset.mem_product, Nat.mem_divisors]
    exact ⟨⟨hdu, left_ne_zero_of_mul hd.2⟩, ⟨hdv, right_ne_zero_of_mul hd.2⟩⟩
  · intro x hx
    simp only [Finset.mem_product, Nat.mem_divisors] at hx
    exact (hfmul x.1 x.2 (hcop.coprime_dvd_left hx.1.1 |>.coprime_dvd_right hx.2.1)).symm

private lemma b_eq_sum_divisors_g : ∀ n : ℕ, n ≠ 0 → b n = ∑ d ∈ n.divisors, g d := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp [b_one, g_one]
    have hgt1 : 1 < n := by omega
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    set k := n.factorization p
    have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn hpdvd
    set u := p ^ k
    set v := n / u
    have huv_eq : u * v = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hv_ne : v ≠ 0 := by
      intro hv0; rw [hv0, mul_zero] at huv_eq; exact hn huv_eq.symm
    have hcop : Nat.Coprime u v := (Nat.coprime_ordCompl hp hn).pow_left k
    have hv_lt : v < n := by
      have hu_gt : 1 < u := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos)
      calc v = 1 * v := (one_mul v).symm
        _ < u * v := Nat.mul_lt_mul_of_pos_right hu_gt (Nat.pos_of_ne_zero hv_ne)
        _ = n := huv_eq
    rw [← huv_eq, b_mul hcop, sum_divisors_mul_of_coprime g (fun _ _ => g_mul) hcop, ih v hv_lt hv_ne]
    congr 1
    rw [b_prime_pow hp k, ← sum_gpp_range (p := p) k, Nat.divisors_prime_pow hp]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => (g_prime_pow hp j).symm

private lemma choose_div_pow_le_one {p : ℕ} (hp : p ≠ 0) (e : ℕ) :
    (Nat.choose p e : ℝ) / (p : ℝ) ^ e ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)) e
  rw [div_le_one hp_pos]
  have h1 : Nat.choose p e ≤ p ^ e := by
    calc Nat.choose p e ≤ Nat.choose p e * e.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos e)
      _ = p.descFactorial e := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ p ^ e := Nat.descFactorial_le_pow p e
  exact_mod_cast h1

private lemma abs_gpp_le_one {p : ℕ} (hp : p ≠ 0) (e : ℕ) : |gpp p e| ≤ 1 := by
  rcases e with _ | e
  · simp [gpp]
  · simp only [gpp, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : 0 ≤ (Nat.choose p (e + 1) : ℝ) / (p : ℝ) ^ (e + 1) := by positivity
    have h2 : (Nat.choose p (e + 1) : ℝ) / (p : ℝ) ^ (e + 1) ≤ 1 := choose_div_pow_le_one hp (e + 1)
    have h3 : 0 ≤ (Nat.choose p e : ℝ) / (p : ℝ) ^ e := by positivity
    have h4 : (Nat.choose p e : ℝ) / (p : ℝ) ^ e ≤ 1 := choose_div_pow_le_one hp e
    rw [abs_le]
    constructor <;> linarith

private lemma abs_g_le_one (d : ℕ) : |g d| ≤ 1 := by
  by_cases hd : d = 0
  · subst hd; simp [g]
  simp only [g, hd, ↓reduceIte, Finset.abs_prod]
  refine Finset.prod_le_one (fun p _ => abs_nonneg _) fun p hp => ?_
  exact abs_gpp_le_one (Nat.prime_of_mem_primeFactors hp).ne_zero _

private lemma gpp_one {p : ℕ} (hp : p ≠ 0) : gpp p 1 = 0 := by
  have hpr : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp [gpp, hpr]

private def IsSquarefull (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p

private lemma g_eq_zero_of_not_squarefull {d : ℕ} (h : ¬ IsSquarefull d) : g d = 0 := by
  by_cases hd : d = 0
  · subst hd; simp [g]
  simp only [IsSquarefull, hd, ne_eq, not_false_eq_true, true_and, not_forall, not_le] at h
  rcases h with ⟨p, hp, hlt⟩
  have hpos : 0 < d.factorization p := by
    rw [Nat.pos_iff_ne_zero]
    exact Finsupp.mem_support_iff.mp (Nat.support_factorization d ▸ hp)
  have heq1 : d.factorization p = 1 := by omega
  simp only [g, hd, ↓reduceIte]
  exact Finset.prod_eq_zero hp (by rw [heq1]; exact gpp_one (Nat.prime_of_mem_primeFactors hp).ne_zero)

private lemma squarefull_decomp {d : ℕ} (hd : IsSquarefull d) :
    ∃ u v : ℕ, 1 ≤ u ∧ u ≤ d ∧ 1 ≤ v ∧ v ≤ d ∧ u ^ 2 * v ^ 3 = d := by
  let u := ∏ p ∈ d.primeFactors, p ^ (if d.factorization p % 2 = 0 then d.factorization p / 2 else (d.factorization p - 3) / 2)
  let v := ∏ p ∈ d.primeFactors, p ^ (if d.factorization p % 2 = 0 then 0 else 1)
  have hu_pos : 1 ≤ u := Finset.one_le_prod' fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have hv_pos : 1 ≤ v := Finset.one_le_prod' fun p hp =>
    Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have huv : u ^ 2 * v ^ 3 = d := by
    dsimp only [u, v]
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hEq : (∏ p ∈ d.primeFactors,
        (p ^ (if d.factorization p % 2 = 0 then d.factorization p / 2 else (d.factorization p - 3) / 2)) ^ 2 *
        (p ^ (if d.factorization p % 2 = 0 then 0 else 1)) ^ 3) =
        ∏ p ∈ d.primeFactors, p ^ (d.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have hge2 : 2 ≤ d.factorization p := hd.2 p hp
      split_ifs with h <;> omega
    rw [hEq]
    exact (Nat.prod_primeFactors_pow_factorization hd.1).symm
  have hu_le : u ≤ d := by
    rw [← huv]
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * u := Nat.mul_le_mul_left u hu_pos
      _ = u ^ 2 := (sq u).symm
      _ = u ^ 2 * 1 := (mul_one _).symm
      _ ≤ u ^ 2 * v ^ 3 := Nat.mul_le_mul_left _ (Nat.one_le_pow 3 v hv_pos)
  have hv_le : v ≤ d := by
    rw [← huv]
    calc v ≤ v ^ 3 := by
            calc v = v * 1 := (mul_one v).symm
              _ ≤ v * v ^ 2 := Nat.mul_le_mul_left v (Nat.one_le_pow 2 v hv_pos)
              _ = v ^ 3 := by ring
      _ = 1 * v ^ 3 := (one_mul _).symm
      _ ≤ u ^ 2 * v ^ 3 := Nat.mul_le_mul_right _ (Nat.one_le_pow 2 u hu_pos)
  exact ⟨u, v, hu_pos, hu_le, hv_pos, hv_le, huv⟩

private lemma summable_abs_g_div : Summable (fun d : ℕ => |g d| / (d : ℝ)) := by
  have h2 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h3 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  refine summable_of_sum_le (c := (∑' u : ℕ, (1 : ℝ) / (u : ℝ) ^ 2) * (∑' v : ℕ, (1 : ℝ) / (v : ℝ) ^ 3))
    (fun d => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) fun s => ?_
  classical
  let M := s.sup id + 1
  let s' := s.filter IsSquarefull
  have h1 : ∑ d ∈ s, |g d| / (d : ℝ) ≤ ∑ d ∈ s', (1 : ℝ) / (d : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not s IsSquarefull]
    have hzero : ∑ d ∈ s.filter (fun x => ¬ IsSquarefull x), |g d| / (d : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [Finset.mem_filter] at hd
      rw [g_eq_zero_of_not_squarefull hd.2, abs_zero, zero_div]
    rw [hzero, add_zero]
    refine Finset.sum_le_sum fun d _ => ?_
    exact div_le_div_of_nonneg_right (abs_g_le_one d) (Nat.cast_nonneg d)
  let box := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  have hsub : s' ⊆ box.image (fun uv : ℕ × ℕ => uv.1 ^ 2 * uv.2 ^ 3) := by
    intro d hd
    rw [Finset.mem_filter] at hd
    rcases squarefull_decomp hd.2 with ⟨u, v, hu1, hud, hv1, hvd, huv⟩
    have hdM : d ≤ M := Nat.le_succ_of_le (Finset.le_sup (f := id) hd.1)
    rw [Finset.mem_image]
    refine ⟨(u, v), ?_, huv⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hu1, hud.trans hdM⟩, ⟨hv1, hvd.trans hdM⟩⟩
  have h2' : ∑ d ∈ s', (1 : ℝ) / (d : ℝ) ≤
      ∑ uv ∈ box, (1 : ℝ) / ((uv.1 ^ 2 * uv.2 ^ 3 : ℕ) : ℝ) := by
    calc ∑ d ∈ s', (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ box.image (fun uv : ℕ × ℕ => uv.1 ^ 2 * uv.2 ^ 3), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ uv ∈ box, (1 : ℝ) / ((uv.1 ^ 2 * uv.2 ^ 3 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg fun _ _ => by positivity
  have h3' : ∑ uv ∈ box, (1 : ℝ) / ((uv.1 ^ 2 * uv.2 ^ 3 : ℕ) : ℝ) =
      (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ) ^ 2) *
      (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / (v : ℝ) ^ 3) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun uv _ => ?_
    push_cast
    ring
  have h4' : (∑ u ∈ Finset.Icc 1 M, (1 : ℝ) / (u : ℝ) ^ 2) *
      (∑ v ∈ Finset.Icc 1 M, (1 : ℝ) / (v : ℝ) ^ 3) ≤
      (∑' u : ℕ, (1 : ℝ) / (u : ℝ) ^ 2) * (∑' v : ℕ, (1 : ℝ) / (v : ℝ) ^ 3) := by
    refine mul_le_mul (h2.sum_le_tsum _ fun _ _ => by positivity)
      (h3.sum_le_tsum _ fun _ _ => by positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
      (tsum_nonneg fun _ => by positivity)
  linarith

private lemma summable_g_div : Summable (fun d : ℕ => g d / (d : ℝ)) := by
  refine Summable.of_norm ?_
  have heq : (fun d : ℕ => ‖g d / (d : ℝ)‖) = (fun d : ℕ => |g d| / (d : ℝ)) := by
    ext d
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  rw [heq]
  exact summable_abs_g_div

/-! ### Part 2: Limit of `(∑ k ∈ Icc 1 N, a k) / N ^ 2` -/

private noncomputable def c_lim : ℝ := (1 / 2) * ∑' d : ℕ, g d / (d : ℝ)

private noncomputable def hTerm (N d : ℕ) : ℝ :=
  (g d / (d : ℝ)) * (((d : ℝ) * (N / d : ℕ)) * ((d : ℝ) * ((N / d : ℕ) + 1)) / (2 * (N : ℝ) ^ 2))

private lemma sum_Icc_nat_cast (q : ℕ) :
    ∑ m ∈ Finset.Icc 1 q, (m : ℝ) = (q : ℝ) * ((q : ℝ) + 1) / 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    ring

private lemma sum_a_eq_sum_hTerm {N : ℕ} (hN : 1 ≤ N) :
    (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2 = ∑' d : ℕ, hTerm N d := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep1 : ∑ k ∈ Finset.Icc 1 N, (a k : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (k : ℝ) * g d := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have ha : (a k : ℝ) = (k : ℝ) * b k := by
      simp [b, hk0, mul_div_cancel₀ _ hkr]
    rw [ha, b_eq_sum_divisors_g k hk0, Finset.mul_sum]
  have hstep2 : ∑ k ∈ Finset.Icc 1 N, ∑ d ∈ k.divisors, (k : ℝ) * g d =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), ((d * m : ℕ) : ℝ) * g d := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
      have hdpos : 0 < x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hqpos : 1 ≤ x.1 / x.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hx.2.1) hdpos
      have hqle : x.1 / x.2 ≤ N / x.2 := Nat.div_le_div_right hx.1.2
      have hdle : x.2 ≤ N := (Nat.le_of_dvd (by omega) hx.2.1).trans hx.1.2
      exact ⟨⟨hdpos, hdle⟩, ⟨hqpos, hqle⟩⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx hy
      injection hxy with h2 h1
      have h2' : x.2 = y.2 := h2
      have h1' : x.1 / x.2 = y.1 / y.2 := by simpa [h2'] using h1
      have hfst : x.1 = y.1 := by
        rw [← Nat.mul_div_cancel' hx.2.1, ← Nat.mul_div_cancel' hy.2.1, h1', h2']
      exact Sigma.ext hfst (heq_of_eq h2')
    · intro y hy
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
      have hdm_ge : 1 ≤ y.1 * y.2 := Nat.mul_pos hy.1.1 hy.2.1
      have hdm_le : y.1 * y.2 ≤ N := (Nat.mul_le_mul_left y.1 hy.2.2).trans (Nat.mul_div_le N y.1)
      refine ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨hdm_ge, hdm_le⟩, ⟨dvd_mul_right y.1 y.2, by omega⟩⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left y.2 (by omega)))
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      rw [Nat.mul_div_cancel' hx.2.1]
  have hstep3 : (∑ d ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N / d), ((d * m : ℕ) : ℝ) * g d) / (N : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, hTerm N d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    have hdr : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinner : ∑ m ∈ Finset.Icc 1 (N / d), ((d * m : ℕ) : ℝ) * g d =
        (d : ℝ) * g d * (((N / d : ℕ) : ℝ) * (((N / d : ℕ) : ℝ) + 1) / 2) := by
      have : ∑ m ∈ Finset.Icc 1 (N / d), ((d * m : ℕ) : ℝ) * g d =
          ((d : ℝ) * g d) * ∑ m ∈ Finset.Icc 1 (N / d), (m : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        push_cast; ring
      rw [this, sum_Icc_nat_cast]
    rw [hinner]
    unfold hTerm
    field_simp [hdr, ne_of_gt hNpos]
  rw [hstep1, hstep2, hstep3]
  symm
  refine tsum_eq_sum fun d hd => ?_
  rw [Finset.mem_Icc] at hd
  push Not at hd
  by_cases hd0 : d = 0
  · subst hd0; simp [hTerm, g]
  · have hgt : N < d := hd (Nat.pos_of_ne_zero hd0)
    have hdiv0 : N / d = 0 := Nat.div_eq_of_lt hgt
    simp [hTerm, hdiv0]

private lemma norm_hTerm_le {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    ‖hTerm N d‖ ≤ |g d| / (d : ℝ) := by
  by_cases hd0 : d = 0
  · subst hd0; simp [hTerm, g]
  by_cases hdN : N < d
  · have hdiv0 : N / d = 0 := Nat.div_eq_of_lt hdN
    simp [hTerm, hdiv0]
    positivity
  push Not at hdN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (d : ℝ) * (N / d : ℕ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_div_le N d
  have h2 : (d : ℝ) * ((N / d : ℕ) + 1) ≤ 2 * (N : ℝ) := by
    have : d * (N / d) + d ≤ N + N := Nat.add_le_add (Nat.mul_div_le N d) hdN
    have hcast : ((d * (N / d) + d : ℕ) : ℝ) ≤ ((N + N : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hfac_nonneg : 0 ≤ ((d : ℝ) * (N / d : ℕ)) * ((d : ℝ) * ((N / d : ℕ) + 1)) / (2 * (N : ℝ) ^ 2) := by
    positivity
  have hfac_le_one : ((d : ℝ) * (N / d : ℕ)) * ((d : ℝ) * ((N / d : ℕ) + 1)) / (2 * (N : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hmul : ((d : ℝ) * (N / d : ℕ)) * ((d : ℝ) * ((N / d : ℕ) + 1)) ≤ (N : ℝ) * (2 * (N : ℝ)) :=
      mul_le_mul h1 h2 (by positivity) (le_of_lt hNpos)
    linarith
  rw [hTerm, Real.norm_eq_abs, abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hfac_nonneg]
  calc |g d| / (d : ℝ) * (((d : ℝ) * (N / d : ℕ)) * ((d : ℝ) * ((N / d : ℕ) + 1)) / (2 * (N : ℝ) ^ 2))
      ≤ |g d| / (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hfac_le_one (by positivity)
    _ = |g d| / (d : ℝ) := mul_one _

private lemma tendsto_hTerm (d : ℕ) :
    Tendsto (fun N => hTerm N d) atTop (nhds ((1 / 2) * (g d / (d : ℝ)))) := by
  by_cases hd0 : d = 0
  · subst hd0
    simp only [hTerm, g, ↓reduceIte, zero_div, zero_mul, mul_zero]
    exact tendsto_const_nhds
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hinv : Tendsto (fun N : ℕ => (d : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
  have hq1 : Tendsto (fun N : ℕ => ((d : ℝ) * (N / d : ℕ)) / (N : ℝ)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ => 1 - (d : ℝ) / (N : ℝ))
      (h := fun _ => (1 : ℝ)) ?_ tendsto_const_nhds ?_ ?_
    · simpa using tendsto_const_nhds.sub hinv
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmod : N % d < d := Nat.mod_lt N hd_pos
      have hdiv_add : d * (N / d) + N % d = N := Nat.div_add_mod N d
      have hle : N ≤ d * (N / d) + d := by omega
      have hcast : (N : ℝ) ≤ (d : ℝ) * (N / d : ℕ) + (d : ℝ) := by exact_mod_cast hle
      rw [sub_div' (ne_of_gt hNpos)]
      rw [div_le_div_iff_of_pos_right hNpos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_one hNpos]
      exact_mod_cast Nat.mul_div_le N d
  have hq2 : Tendsto (fun N : ℕ => ((d : ℝ) * ((N / d : ℕ) + 1)) / (N : ℝ)) atTop (nhds 1) := by
    have heq : (fun N : ℕ => ((d : ℝ) * ((N / d : ℕ) + 1)) / (N : ℝ)) =
        (fun N : ℕ => ((d : ℝ) * (N / d : ℕ)) / (N : ℝ) + (d : ℝ) / (N : ℝ)) := by
      ext N; ring
    rw [heq]
    simpa using hq1.add hinv
  have hprod : Tendsto (fun N : ℕ => (g d / (d : ℝ)) *
      ((((d : ℝ) * (N / d : ℕ)) / (N : ℝ)) * (((d : ℝ) * ((N / d : ℕ) + 1)) / (N : ℝ)) / 2))
      atTop (nhds ((g d / (d : ℝ)) * (1 * 1 / 2))) := by
    exact tendsto_const_nhds.mul ((hq1.mul hq2).div_const 2)
  have hfun : (fun N : ℕ => hTerm N d) = (fun N : ℕ => (g d / (d : ℝ)) *
      ((((d : ℝ) * (N / d : ℕ)) / (N : ℝ)) * (((d : ℝ) * ((N / d : ℕ) + 1)) / (N : ℝ)) / 2)) := by
    ext N; unfold hTerm; ring
  rw [hfun]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hprod

private lemma tendsto_partial_sums :
    Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2) atTop (nhds c_lim) := by
  have htsum : Tendsto (fun N : ℕ => ∑' d : ℕ, hTerm N d) atTop
      (nhds (∑' d : ℕ, (1 / 2) * (g d / (d : ℝ)))) := by
    refine tendsto_tsum_of_dominated_convergence summable_abs_g_div tendsto_hTerm ?_
    filter_upwards [eventually_ge_atTop 1] with N hN d
    exact norm_hTerm_le hN d
  rw [tsum_mul_left] at htsum
  refine htsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (sum_a_eq_sum_hTerm hN).symm

private lemma c_lim_nonneg : 0 ≤ c_lim := by
  refine ge_of_tendsto tendsto_partial_sums ?_
  filter_upwards with N
  positivity

/-! ### Part 3: Generic Euler Product & `ζ(2)` Acceleration -/

private def IsSmoothSet (S : Finset ℕ) (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ d.primeFactors, p ∈ S

private instance instDecidableIsSmoothSet (S : Finset ℕ) (d : ℕ) : Decidable (IsSmoothSet S d) :=
  inferInstanceAs (Decidable (d ≠ 0 ∧ ∀ p ∈ d.primeFactors, p ∈ S))

private def primesUpTo (P : ℕ) : Finset ℕ :=
  (Finset.Icc 1 P).filter Nat.Prime

private lemma euler_product_finset (f : ℕ → ℝ) (_hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    (hfabs : Summable (fun d => |f d|)) :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      ∏ p ∈ S, (∑' e : ℕ, f (p ^ e)) = ∑' d : ℕ, if IsSmoothSet S d then f d else 0 := by
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _
    rw [Finset.prod_empty]
    symm
    rw [tsum_eq_single 1]
    · simp [IsSmoothSet, hf1]
    · intro d hd
      have hns : ¬ IsSmoothSet ∅ d := by
        intro h
        have hpf : d.primeFactors = ∅ := by
          ext p; simp only [Finset.notMem_empty, iff_false]
          exact fun hp => Finset.notMem_empty p (h.2 p hp)
        have hd1 : d = 1 := by
          have := Nat.prod_primeFactors_pow_factorization h.1
          rw [hpf, Finset.prod_empty] at this
          exact this
        exact hd hd1
      simp [hns]
  | @insert p S hpS ih =>
    intro hprimes
    have hp : p.Prime := hprimes p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, ih hS]
    have hsum1 : Summable (fun e : ℕ => ‖f (p ^ e)‖) := by
      have hinj : Function.Injective (fun e : ℕ => p ^ e) := Nat.pow_right_injective hp.two_le
      have hcomp : Summable (fun e : ℕ => |f (p ^ e)|) := hfabs.comp_injective hinj
      simpa only [Real.norm_eq_abs] using hcomp
    have hsum2 : Summable (fun m : ℕ => ‖if IsSmoothSet S m then f m else 0‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hfabs
      split_ifs <;> simp [Real.norm_eq_abs]
    rw [tsum_mul_tsum_of_summable_norm hsum1 hsum2]
    symm
    refine tsum_eq_tsum_of_ne_zero_bij (fun x => p ^ x.1.1 * x.1.2) ?_ ?_ ?_
    · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      dsimp only at hxy
      simp only [Function.mem_support, ne_eq, mul_eq_zero, ite_eq_right_iff, not_or] at hx hy
      have hxS : IsSmoothSet S x.2 := by
        by_contra hc; exact hx.2 (fun h => absurd h hc)
      have hyS : IsSmoothSet S y.2 := by
        by_contra hc; exact hy.2 (fun h => absurd h hc)
      have hpx : ¬ p ∣ x.2 := fun hdvd =>
        hpS (hxS.2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hxS.1⟩))
      have hpy : ¬ p ∣ y.2 := fun hdvd =>
        hpS (hyS.2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hyS.1⟩))
      have hcopx : Nat.Coprime (p ^ x.1) x.2 := (hp.coprime_iff_not_dvd.mpr hpx).pow_left _
      have hcopy : Nat.Coprime (p ^ y.1) y.2 := (hp.coprime_iff_not_dvd.mpr hpy).pow_left _
      have hf1eq : (p ^ x.1 * x.2).factorization p = x.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hxS.1, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hpx, add_zero]
      have hf2eq : (p ^ y.1 * y.2).factorization p = y.1 := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hyS.1, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hpy, add_zero]
      have heq1 : x.1 = y.1 := by rw [← hf1eq, ← hf2eq, hxy]
      have heq2 : x.2 = y.2 :=
        Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)) (heq1 ▸ hxy)
      exact Subtype.ext (Prod.ext heq1 heq2)
    · intro d hd
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff] at hd
      have hdS : IsSmoothSet (insert p S) d := by
        by_contra hc; exact hd (fun h => absurd h hc)
      have hfd : f d ≠ 0 := fun h => hd (fun _ => h)
      set e := d.factorization p
      set m := d / p ^ e
      have hdm : p ^ e * m = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      have hm0 : m ≠ 0 := fun h => by rw [h, mul_zero] at hdm; exact hdS.1 hdm.symm
      have hcop : Nat.Coprime (p ^ e) m := (Nat.coprime_ordCompl hp hdS.1).pow_left e
      have hpm : ¬ p ∣ m := hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp hdS.1)
      have hmS : IsSmoothSet S m := by
        refine ⟨hm0, fun q hq => ?_⟩
        have hqd : q ∈ d.primeFactors := by
          rw [← hdm, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0]
          exact Finset.mem_union_right _ hq
        rcases Finset.mem_insert.mp (hdS.2 q hqd) with rfl | hqS
        · exact absurd (Nat.dvd_of_mem_primeFactors hq) hpm
        · exact hqS
      have hmul : f (p ^ e) * f m = f d := by rw [← hfmul _ _ hcop, hdm]
      have hmem : (e, m) ∈ Function.support (fun x : ℕ × ℕ => f (p ^ x.1) * if IsSmoothSet S x.2 then f x.2 else 0) := by
        simp only [Function.mem_support, ne_eq, hmS, ↓reduceIte, hmul]
        exact hfd
      exact ⟨⟨(e, m), hmem⟩, hdm⟩
    · intro ⟨x, hx⟩
      simp only [Function.mem_support, ne_eq, mul_eq_zero, ite_eq_right_iff, not_or] at hx
      have hxS : IsSmoothSet S x.2 := by
        by_contra hc; exact hx.2 (fun h => absurd h hc)
      have hpx : ¬ p ∣ x.2 := fun hdvd =>
        hpS (hxS.2 p (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hxS.1⟩))
      have hcop : Nat.Coprime (p ^ x.1) x.2 := (hp.coprime_iff_not_dvd.mpr hpx).pow_left _
      have hins : IsSmoothSet (insert p S) (p ^ x.1 * x.2) := by
        refine ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) hxS.1, fun q hq => ?_⟩
        rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hxS.1, Finset.mem_union] at hq
        rcases hq with hq | hq
        · rcases hk : x.1 with _ | k
          · rw [hk] at hq; simp at hq
          · rw [hk, Nat.primeFactors_pow p (Nat.succ_ne_zero k), hp.primeFactors, Finset.mem_singleton] at hq
            subst hq; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hxS.2 q hq)
      simp only [hxS, hins, ↓reduceIte]
      exact hfmul _ _ hcop

private lemma euler_product_tendsto (f : ℕ → ℝ) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n)
    (hfabs : Summable (fun d => |f d|)) :
    Tendsto (fun P : ℕ => ∏ p ∈ primesUpTo P, (∑' e : ℕ, f (p ^ e))) atTop (nhds (∑' d : ℕ, f d)) := by
  have hEq : (fun P : ℕ => ∏ p ∈ primesUpTo P, (∑' e : ℕ, f (p ^ e))) =
      (fun P : ℕ => ∑' d : ℕ, if IsSmoothSet (primesUpTo P) d then f d else 0) := by
    ext P
    exact euler_product_finset f hf0 hf1 hfmul hfabs (primesUpTo P)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [hEq]
  refine tendsto_tsum_of_dominated_convergence hfabs ?_ ?_
  · intro d
    by_cases hd : d = 0
    · subst hd
      simp only [IsSmoothSet, ne_eq, not_true_eq_false, false_and, ↓reduceIte, hf0]
      exact tendsto_const_nhds
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop d] with P hP
      have hsm : IsSmoothSet (primesUpTo P) d := by
        refine ⟨hd, fun p hp => ?_⟩
        rw [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.dvd_of_mem_primeFactors hp)
        exact ⟨⟨hpp.pos, hpd.trans hP⟩, hpp⟩
      simp [hsm]
  · filter_upwards with P d
    split_ifs <;> simp [Real.norm_eq_abs]

private noncomputable def E (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ) ^ 2) ^ p

private lemma local_factor_g {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, g (p ^ e) / ((p ^ e : ℕ) : ℝ)) = E p := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htsum : (∑' e : ℕ, g (p ^ e) / ((p ^ e : ℕ) : ℝ)) =
      ∑ e ∈ Finset.range (p + 2), gpp p e / (p : ℝ) ^ e := by
    rw [tsum_eq_sum (s := Finset.range (p + 2))]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [g_prime_pow hp e]; push_cast; rfl
    · intro e he
      rw [Finset.mem_range, not_lt] at he
      rw [g_prime_pow hp e]
      have he0 : e ≠ 0 := by omega
      have hc1 : Nat.choose p e = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hc2 : Nat.choose p (e - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [gpp, he0, hc1, hc2]
  rw [htsum]
  have hsplit : ∑ e ∈ Finset.range (p + 2), gpp p e / (p : ℝ) ^ e =
      ∑ e ∈ Finset.range (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) -
      (1 / (p : ℝ)) * ∑ e ∈ Finset.range (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) := by
    have hc_last : Nat.choose p (p + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_succ_self p)
    have hterms : ∀ k : ℕ, gpp p (k + 1) / (p : ℝ) ^ (k + 1) =
        (Nat.choose p (k + 1) : ℝ) / (p : ℝ) ^ (2 * (k + 1)) -
        (1 / (p : ℝ)) * ((Nat.choose p k : ℝ) / (p : ℝ) ^ (2 * k)) := by
      intro k
      simp only [gpp, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      field_simp [hp0]
      ring
    rw [Finset.sum_range_succ']
    simp_rw [hterms]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hshift : (∑ k ∈ Finset.range (p + 1), (Nat.choose p (k + 1) : ℝ) / (p : ℝ) ^ (2 * (k + 1))) +
        gpp p 0 / (p : ℝ) ^ 0 =
        ∑ e ∈ Finset.range (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) := by
      have h1 := Finset.sum_range_succ' (fun e => (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)) (p + 1)
      have h2 := Finset.sum_range_succ (fun e => (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e)) (p + 1)
      simp only [gpp, ↓reduceIte, pow_zero, div_one, Nat.choose_zero_right, Nat.cast_one, mul_zero,
        hc_last, Nat.cast_zero, zero_div, add_zero] at h1 h2 ⊢
      linarith
    linarith
  rw [hsplit]
  have hbinom : ∑ e ∈ Finset.range (p + 1), (Nat.choose p e : ℝ) / (p : ℝ) ^ (2 * e) =
      (1 + 1 / (p : ℝ) ^ 2) ^ p := by
    rw [add_comm (1 : ℝ), add_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [one_pow, mul_one, div_pow, one_pow, ← pow_mul]
    ring
  rw [hbinom]
  unfold E
  ring

private lemma tendsto_prod_E :
    Tendsto (fun P : ℕ => ∏ p ∈ primesUpTo P, E p) atTop (nhds (2 * c_lim)) := by
  have hf0 : (fun d : ℕ => g d / (d : ℝ)) 0 = 0 := by simp [g]
  have hf1 : (fun d : ℕ => g d / (d : ℝ)) 1 = 1 := by simp [g_one]
  have hfmul : ∀ m n, Nat.Coprime m n →
      g (m * n) / ((m * n : ℕ) : ℝ) = (g m / (m : ℝ)) * (g n / (n : ℝ)) := by
    intro m n hcop
    rw [g_mul hcop]; push_cast; ring
  have h := euler_product_tendsto (fun d : ℕ => g d / (d : ℝ)) hf0 hf1 hfmul
    (by simpa [abs_div, Nat.abs_cast] using summable_abs_g_div)
  have hEq : (fun P : ℕ => ∏ p ∈ primesUpTo P, E p) =
      (fun P : ℕ => ∏ p ∈ primesUpTo P, ∑' e : ℕ, g (p ^ e) / ((p ^ e : ℕ) : ℝ)) := by
    ext P
    refine Finset.prod_congr rfl fun p hp => ?_
    exact (local_factor_g (Finset.mem_filter.mp hp).2).symm
  rw [hEq]
  have h2c : (∑' d : ℕ, g d / (d : ℝ)) = 2 * c_lim := by unfold c_lim; ring
  rwa [h2c] at h

private lemma tendsto_prod_zeta2 :
    Tendsto (fun P : ℕ => ∏ p ∈ primesUpTo P, (1 - 1 / (p : ℝ) ^ 2)) atTop (nhds (6 / Real.pi ^ 2)) := by
  let f₂ : ℕ → ℝ := fun d => if d = 0 then 0 else 1 / (d : ℝ) ^ 2
  have hf0 : f₂ 0 = 0 := rfl
  have hf1 : f₂ 1 = 1 := by simp [f₂]
  have hfmul : ∀ m n, Nat.Coprime m n → f₂ (m * n) = f₂ m * f₂ n := by
    intro m n _
    by_cases hm : m = 0
    · subst hm; simp [f₂]
    by_cases hn : n = 0
    · subst hn; simp [f₂]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [f₂, hm, hn, hmn, ↓reduceIte]
    push_cast; ring
  have hfabs : Summable (fun d : ℕ => |f₂ d|) := by
    have h2 : Summable (fun d : ℕ => (1 : ℝ) / (d : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine h2.congr fun d => ?_
    by_cases hd : d = 0
    · subst hd; simp [f₂]
    · simp only [f₂, hd, ↓reduceIte, abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (d : ℝ) ^ 2)]
  have h := euler_product_tendsto f₂ hf0 hf1 hfmul hfabs
  have htsum_eq : ∑' d : ℕ, f₂ d = Real.pi ^ 2 / 6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    refine tsum_congr fun d => ?_
    by_cases hd : d = 0
    · subst hd; simp [f₂]
    · simp [f₂, hd]
  rw [htsum_eq] at h
  have hinv := h.inv₀ (by positivity : Real.pi ^ 2 / 6 ≠ 0)
  have hEq : (fun P : ℕ => ∏ p ∈ primesUpTo P, (1 - 1 / (p : ℝ) ^ 2)) =
      (fun P : ℕ => (∏ p ∈ primesUpTo P, ∑' e : ℕ, f₂ (p ^ e))⁻¹) := by
    ext P
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpp.pos
    have hlt : 1 / (p : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
      nlinarith
    have hgeom : ∑' e : ℕ, f₂ (p ^ e) = (1 - 1 / (p : ℝ) ^ 2)⁻¹ := by
      have hpow : (fun e : ℕ => f₂ (p ^ e)) = (fun e : ℕ => (1 / (p : ℝ) ^ 2) ^ e) := by
        ext e
        have hne : p ^ e ≠ 0 := pow_ne_zero e hpp.ne_zero
        simp only [f₂, hne, ↓reduceIte, div_pow, one_pow]
        push_cast
        rw [← pow_mul, mul_comm, pow_mul]
      rw [hpow, tsum_geometric_of_lt_one (by positivity) hlt]
    rw [hgeom, inv_inv]
  rw [hEq]
  simpa [inv_div] using hinv

private noncomputable def F (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) / (1 + 1 / (p : ℝ)) * (1 + 1 / (p : ℝ) ^ 2) ^ (2 * p)

private lemma F_eq_E_sq_div {p : ℕ} (hp : p.Prime) :
    F p = E p ^ 2 / (1 - 1 / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have h1 : (p : ℝ) ≠ 0 := by linarith
  have h2 : 1 + 1 / (p : ℝ) ≠ 0 := by positivity
  have h3 : 1 - 1 / (p : ℝ) ≠ 0 := by
    have : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h4 : 1 - 1 / (p : ℝ) ^ 2 = (1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ)) := by ring
  unfold F E
  rw [h4, mul_pow, ← pow_mul, mul_comm p 2]
  field_simp [h2, h3]

private lemma tendsto_prod_F :
    Tendsto (fun P : ℕ => ∏ p ∈ primesUpTo P, F p) atTop (nhds ((2 * Real.pi ^ 2 / 3) * c_lim ^ 2)) := by
  have h1 := (tendsto_prod_E.pow 2).div tendsto_prod_zeta2 (by positivity : 6 / Real.pi ^ 2 ≠ 0)
  have hEq : (fun P : ℕ => ∏ p ∈ primesUpTo P, F p) =
      (fun P : ℕ => (∏ p ∈ primesUpTo P, E p) ^ 2 / (∏ p ∈ primesUpTo P, (1 - 1 / (p : ℝ) ^ 2))) := by
    ext P
    rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun p hp => F_eq_E_sq_div (Finset.mem_filter.mp hp).2
  rw [hEq]
  have hlim : (2 * c_lim) ^ 2 / (6 / Real.pi ^ 2) = (2 * Real.pi ^ 2 / 3) * c_lim ^ 2 := by
    rw [div_div_eq_mul_div]; ring
  rwa [hlim] at h1

/-! ### Part 4: Elementary Polynomial Bounds on `F p` for `p ≥ 13` -/

private lemma choose_two_mul_cast {p : ℕ} (hp : 2 ≤ p) :
    (Nat.choose (2 * p) 0 : ℝ) = 1 ∧
    (Nat.choose (2 * p) 1 : ℝ) = 2 * (p : ℝ) ∧
    (Nat.choose (2 * p) 2 : ℝ) = (p : ℝ) * (2 * (p : ℝ) - 1) ∧
    (Nat.choose (2 * p) 3 : ℝ) = (p : ℝ) * (2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2) / 3 ∧
    (Nat.choose (2 * p) 4 : ℝ) = (p : ℝ) * (2 * (p : ℝ) - 1) * (2 * (p : ℝ) - 2) * (2 * (p : ℝ) - 3) / 12 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · have hcast : (((2 * p).descFactorial 2 : ℕ) : ℝ) = ((Nat.factorial 2 * Nat.choose (2 * p) 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (2 * p) 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_mul, Nat.cast_one, mul_one, Nat.sub_zero,
      Nat.cast_sub (by omega : 1 ≤ 2 * p)] at hcast
    push_cast at hcast
    linarith
  · have hcast : (((2 * p).descFactorial 3 : ℕ) : ℝ) = ((Nat.factorial 3 * Nat.choose (2 * p) 3 : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (2 * p) 3
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_mul, Nat.cast_one, mul_one, Nat.sub_zero,
      Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_sub (by omega : 2 ≤ 2 * p)] at hcast
    push_cast at hcast
    linarith
  · have hcast : (((2 * p).descFactorial 4 : ℕ) : ℝ) = ((Nat.factorial 4 * Nat.choose (2 * p) 4 : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (2 * p) 4
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_mul, Nat.cast_one, mul_one, Nat.sub_zero,
      Nat.cast_sub (by omega : 1 ≤ 2 * p), Nat.cast_sub (by omega : 2 ≤ 2 * p),
      Nat.cast_sub (by omega : 3 ≤ 2 * p)] at hcast
    push_cast at hcast
    linarith

private noncomputable def S4 (p : ℝ) : ℝ :=
  1 + 2 / p + (2 * p - 1) / p ^ 3 + (2 * p - 1) * (2 * p - 2) / (3 * p ^ 5) +
    (2 * p - 1) * (2 * p - 2) * (2 * p - 3) / (12 * p ^ 7)

private lemma pow_bounds_for_large_p {p : ℕ} (hp : 13 ≤ p) :
    S4 (p : ℝ) ≤ (1 + 1 / (p : ℝ) ^ 2) ^ (2 * p) ∧
    (1 + 1 / (p : ℝ) ^ 2) ^ (2 * p) ≤ S4 (p : ℝ) + 4 / (15 * (p : ℝ) ^ 4 * ((p : ℝ) - 2)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hexp : (1 + 1 / (p : ℝ) ^ 2) ^ (2 * p) =
      ∑ k ∈ Finset.range (2 * p + 1), (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k) := by
    rw [add_comm (1 : ℝ), add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, div_pow, one_pow, ← pow_mul]
    ring
  have h5le : 5 ≤ 2 * p + 1 := by omega
  have hsplit : ∑ k ∈ Finset.range (2 * p + 1), (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k) =
      (∑ k ∈ Finset.range 5, (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k)) +
      (∑ k ∈ Finset.Ico 5 (2 * p + 1), (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k)) := by
    rw [← Finset.sum_range_add_sum_Ico _ h5le]
  have hS4 : ∑ k ∈ Finset.range 5, (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k) = S4 (p : ℝ) := by
    rcases choose_two_mul_cast (by omega : 2 ≤ p) with ⟨c0, c1, c2, c3, c4⟩
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [c0, c1, c2, c3, c4]
    unfold S4
    field_simp [hp_ne]
    ring
  rw [hexp, hsplit, hS4]
  constructor
  · linarith [Finset.sum_nonneg (s := Finset.Ico 5 (2 * p + 1))
      (f := fun k => (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k)) (fun k _ => by positivity)]
  · have htail_term : ∀ k ∈ Finset.Ico 5 (2 * p + 1),
        (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k) ≤
        ((2 / (p : ℝ)) ^ 5 / 120) * (2 / (p : ℝ)) ^ (k - 5) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hch : (Nat.choose (2 * p) k : ℝ) * (k.factorial : ℝ) ≤ (2 * (p : ℝ)) ^ k := by
        have h1 : k.factorial * Nat.choose (2 * p) k ≤ (2 * p) ^ k := by
          rw [← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow (2 * p) k
        have hcast : ((k.factorial * Nat.choose (2 * p) k : ℕ) : ℝ) ≤ (((2 * p) ^ k : ℕ) : ℝ) := by
          exact_mod_cast h1
        push_cast at hcast
        linarith
      have hfac : (120 : ℝ) ≤ (k.factorial : ℝ) := by
        have : (5 : ℕ).factorial ≤ k.factorial := Nat.factorial_le hk.1
        exact_mod_cast this
      have hch2 : (Nat.choose (2 * p) k : ℝ) ≤ (2 * (p : ℝ)) ^ k / 120 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 120)]
        calc (Nat.choose (2 * p) k : ℝ) * 120 ≤ (Nat.choose (2 * p) k : ℝ) * (k.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
          _ ≤ (2 * (p : ℝ)) ^ k := hch
      have hpow_eq : ((2 / (p : ℝ)) ^ 5 / 120) * (2 / (p : ℝ)) ^ (k - 5) =
          (2 * (p : ℝ)) ^ k / 120 / (p : ℝ) ^ (2 * k) := by
        have hk5 : 5 + (k - 5) = k := by omega
        calc ((2 / (p : ℝ)) ^ 5 / 120) * (2 / (p : ℝ)) ^ (k - 5)
            = ((2 / (p : ℝ)) ^ 5 * (2 / (p : ℝ)) ^ (k - 5)) / 120 := by ring
          _ = (2 / (p : ℝ)) ^ k / 120 := by rw [← pow_add, hk5]
          _ = (2 * (p : ℝ)) ^ k / 120 / (p : ℝ) ^ (2 * k) := by
              rw [div_pow, mul_pow, pow_mul]
              field_simp [hp_ne]
              ring
      rw [hpow_eq]
      exact div_le_div_of_nonneg_right hch2 (by positivity)
    have htail_sum : ∑ k ∈ Finset.Ico 5 (2 * p + 1),
        (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k) ≤
        4 / (15 * (p : ℝ) ^ 4 * ((p : ℝ) - 2)) := by
      have h1 : ∑ k ∈ Finset.Ico 5 (2 * p + 1), (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k) ≤
          ∑ k ∈ Finset.Ico 5 (2 * p + 1), ((2 / (p : ℝ)) ^ 5 / 120) * (2 / (p : ℝ)) ^ (k - 5) :=
        Finset.sum_le_sum htail_term
      have h2 : ∑ k ∈ Finset.Ico 5 (2 * p + 1), ((2 / (p : ℝ)) ^ 5 / 120) * (2 / (p : ℝ)) ^ (k - 5) =
          ((2 / (p : ℝ)) ^ 5 / 120) * ∑ j ∈ Finset.range (2 * p - 4), (2 / (p : ℝ)) ^ j := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun k _ => k - 5) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ h; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨j + 5, ?_, by omega⟩
          rw [Finset.mem_Ico]; omega
        · intro _ _; rfl
      have hr : 2 / (p : ℝ) < 1 := by
        rw [div_lt_one hp_pos]
        have : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        linarith
      have hgeom : ∑ j ∈ Finset.range (2 * p - 4), (2 / (p : ℝ)) ^ j ≤ (1 - 2 / (p : ℝ))⁻¹ := by
        rw [geom_sum_eq (ne_of_lt hr)]
        have hpos : 0 < 1 - 2 / (p : ℝ) := by linarith
        rw [← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
        exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / (p : ℝ)) (2 * p - 4)])
          (le_of_lt hpos)
      have h3 : ((2 / (p : ℝ)) ^ 5 / 120) * (1 - 2 / (p : ℝ))⁻¹ =
          4 / (15 * (p : ℝ) ^ 4 * ((p : ℝ) - 2)) := by
        have hp2 : (p : ℝ) - 2 ≠ 0 := by
          have : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          linarith
        field_simp [hp_ne, hp2]
        ring
      calc ∑ k ∈ Finset.Ico 5 (2 * p + 1), (Nat.choose (2 * p) k : ℝ) / (p : ℝ) ^ (2 * k)
          ≤ ((2 / (p : ℝ)) ^ 5 / 120) * ∑ j ∈ Finset.range (2 * p - 4), (2 / (p : ℝ)) ^ j := h2 ▸ h1
        _ ≤ ((2 / (p : ℝ)) ^ 5 / 120) * (1 - 2 / (p : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 4 / (15 * (p : ℝ) ^ 4 * ((p : ℝ) - 2)) := h3
    linarith

private lemma F_bounds_large {p : ℕ} (hp : 13 ≤ p) :
    1 - 167 / (100 * (p : ℝ) ^ 3) ≤ F p ∧ F p ≤ 1 - 166 / (100 * (p : ℝ) ^ 3) := by
  set x : ℝ := (p : ℝ)
  have hx13 : 13 ≤ x := by dsimp [x]; exact_mod_cast hp
  have hx_pos : 0 < x := by linarith
  have hx2_pos : 0 < x - 2 := by linarith
  have h1px_pos : 0 < 1 + 1 / x := by positivity
  have h1mx_pos : 0 < 1 - 1 / x := by
    have : 1 / x < 1 := by rw [div_lt_one hx_pos]; linarith
    linarith
  set q : ℝ := x - 13
  have hq : 0 ≤ q := by linarith
  have hxq : x = q + 13 := by ring
  rcases pow_bounds_for_large_p hp with ⟨hpow_lo, hpow_hi⟩
  constructor
  · unfold F
    have hstep : (1 - 1 / x) / (1 + 1 / x) * S4 x ≤ (1 - 1 / x) / (1 + 1 / x) * (1 + 1 / x ^ 2) ^ (2 * p) :=
      mul_le_mul_of_nonneg_left hpow_lo (by positivity)
    refine le_trans ?_ hstep
    rw [div_mul_eq_mul_div, le_div_iff₀ h1px_pos]
    have hpoly : (1 - 167 / (100 * x ^ 3)) * (1 + 1 / x) ≤ (1 - 1 / x) * S4 x := by
      have hdiff : ((1 - 1 / x) * S4 x - (1 - 167 / (100 * x ^ 3)) * (1 + 1 / x)) * (1200 * x ^ 8) =
          2205816 + 702372 * q + 95736 * q ^ 2 + 6968 * q ^ 3 + 264 * q ^ 4 + 4 * q ^ 5 := by
        unfold S4
        rw [hxq]
        field_simp [show q + 13 ≠ 0 by linarith]
        ring
      have hpos : 0 ≤ ((1 - 1 / x) * S4 x - (1 - 167 / (100 * x ^ 3)) * (1 + 1 / x)) * (1200 * x ^ 8) := by
        rw [hdiff]; positivity
      nlinarith [show (0 : ℝ) < 1200 * x ^ 8 by positivity]
    exact hpoly
  · unfold F
    have hstep : (1 - 1 / x) / (1 + 1 / x) * (1 + 1 / x ^ 2) ^ (2 * p) ≤
        (1 - 1 / x) / (1 + 1 / x) * (S4 x + 4 / (15 * x ^ 4 * (x - 2))) :=
      mul_le_mul_of_nonneg_left hpow_hi (by positivity)
    refine le_trans hstep ?_
    have hpoly : (1 - 1 / x) * (S4 x + 4 / (15 * x ^ 4 * (x - 2))) ≤
        (1 - 166 / (100 * x ^ 3)) * (1 + 1 / x) := by
      have hdiff : ((1 - 166 / (100 * x ^ 3)) * (1 + 1 / x) -
          (1 - 1 / x) * (S4 x + 4 / (15 * x ^ 4 * (x - 2)))) * (6000 * x ^ 8 * (x - 2)) =
          100401360 + 61133480 * q + 13927680 * q ^ 2 + 1585240 * q ^ 3 +
          97120 * q ^ 4 + 3080 * q ^ 5 + 40 * q ^ 6 := by
        unfold S4
        rw [hxq]
        field_simp [show q + 13 ≠ 0 by linarith, show q + 13 - 2 ≠ 0 by linarith]
        ring
      have hpos : 0 ≤ ((1 - 166 / (100 * x ^ 3)) * (1 + 1 / x) -
          (1 - 1 / x) * (S4 x + 4 / (15 * x ^ 4 * (x - 2)))) * (6000 * x ^ 8 * (x - 2)) := by
        rw [hdiff]; positivity
      nlinarith [show (0 : ℝ) < 6000 * x ^ 8 * (x - 2) by positivity]
    rw [div_mul_eq_mul_div, div_le_iff₀ h1px_pos]
    exact hpoly

/-! ### Part 5: Product Inequalities, Tail Sum & Numerical Pinning -/

private lemma prod_one_sub_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx := ha x (Finset.mem_insert_self x s)
    have hs := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1
    nlinarith

private lemma prod_one_add_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
    have hx := ha x (Finset.mem_insert_self x s)
    have hs := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hmul : (1 + a x) * (1 + ∑ i ∈ s, a i) ≤ (1 + a x) * ∏ i ∈ s, (1 + a i) :=
      mul_le_mul_of_nonneg_left hs (by linarith)
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => ha i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma prod_one_sub_le_inv {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    ∏ i ∈ s, (1 - a i) ≤ (1 + ∑ i ∈ s, a i)⁻¹ := by
  have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi => (ha i hi).1
  have hden_pos : 0 < 1 + ∑ i ∈ s, a i := by linarith
  rw [inv_eq_one_div, le_div_iff₀ hden_pos]
  calc (∏ i ∈ s, (1 - a i)) * (1 + ∑ i ∈ s, a i)
      ≤ (∏ i ∈ s, (1 - a i)) * (∏ i ∈ s, (1 + a i)) :=
        mul_le_mul_of_nonneg_left (prod_one_add_ge s a fun i hi => (ha i hi).1)
          (Finset.prod_nonneg fun i hi => by linarith [(ha i hi).2])
    _ = ∏ i ∈ s, ((1 - a i) * (1 + a i)) := (Finset.prod_mul_distrib).symm
    _ ≤ 1 := Finset.prod_le_one (fun i hi => by nlinarith [(ha i hi).1, (ha i hi).2])
        (fun i hi => by nlinarith [(ha i hi).1, (ha i hi).2])

private lemma odd_cube_le_telescope (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3 ≤
    (1 / 4) * (1 / (2 * (k : ℝ)) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  rw [h1]
  have d1 : (0 : ℝ) < (2 * (k : ℝ) + 1) ^ 3 := by positivity
  have d2 : (0 : ℝ) < (2 * (k : ℝ)) ^ 2 := by positivity
  have d3 : (0 : ℝ) < (2 * (k : ℝ) + 2) ^ 2 := by positivity
  have hdiff : (1 / 4) * (1 / (2 * (k : ℝ)) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) -
      1 / (2 * (k : ℝ) + 1) ^ 3 =
      ((2 * (k : ℝ) + 1) ^ 4 - 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) /
      (16 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 3) := by
    field_simp [ne_of_gt d1, ne_of_gt d2, ne_of_gt d3]
    ring
  have hnum : 0 ≤ (2 * (k : ℝ) + 1) ^ 4 - 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 := by
    have : (2 * (k : ℝ) + 1) ^ 4 - 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 =
        8 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 1 := by ring
    rw [this]; positivity
  have hnn : 0 ≤ ((2 * (k : ℝ) + 1) ^ 4 - 16 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) /
      (16 * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 3) :=
    div_nonneg hnum (by positivity)
  linarith

private lemma sum_telescope_Ico (a M : ℕ) (ha : 1 ≤ a) :
    ∑ k ∈ Finset.Ico a M, (1 / (2 * (k : ℝ)) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) ≤
    1 / (2 * (a : ℝ)) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases h : M < a
    · have : Finset.Ico a (M + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      rw [this, Finset.sum_empty]; positivity
    push Not at h
    have hrec : ∑ k ∈ Finset.Ico a (M + 1), (1 / (2 * (k : ℝ)) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) =
        1 / (2 * (a : ℝ)) ^ 2 - 1 / (2 * (M : ℝ) + 2) ^ 2 := by
      clear ih
      induction M, h using Nat.le_induction with
      | base =>
        rw [Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty, zero_add]
      | succ m hm ih2 =>
        rw [Finset.sum_Ico_succ_top (by omega), ih2]
        push_cast
        ring
    rw [hrec]
    linarith [show (0 : ℝ) ≤ 1 / (2 * (M : ℝ) + 2) ^ 2 by positivity]

private lemma sum_tail_primes_inv_cube (Q : ℕ) :
    ∑ p ∈ (primesUpTo Q).filter (71 < ·), (1 : ℝ) / (p : ℝ) ^ 3 ≤ 1 / (4 * 72 ^ 2) := by
  let S := (primesUpTo Q).filter (71 < ·)
  have hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ / 2 = p₂ / 2 → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hdiv
    simp only [S, primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    have ho1 : p₁ % 2 = 1 := (hp₁.1.2.eq_two_or_odd.resolve_left (by omega))
    have ho2 : p₂ % 2 = 1 := (hp₂.1.2.eq_two_or_odd.resolve_left (by omega))
    omega
  have hmap : ∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 3 =
      ∑ k ∈ S.image (· / 2), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [S, primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    have ho : p % 2 = 1 := hp.1.2.eq_two_or_odd.resolve_left (by omega)
    have hpeq : 2 * (p / 2) + 1 = p := by omega
    rw [hpeq]
  have hsub : S.image (· / 2) ⊆ Finset.Ico 36 (Q / 2 + 1) := by
    intro k hk
    rw [Finset.mem_image] at hk
    rcases hk with ⟨p, hp, rfl⟩
    simp only [S, primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.mem_Ico]
    omega
  rw [hmap]
  calc ∑ k ∈ S.image (· / 2), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3
      ≤ ∑ k ∈ Finset.Ico 36 (Q / 2 + 1), (1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ k ∈ Finset.Ico 36 (Q / 2 + 1),
          (1 / 4) * (1 / (2 * (k : ℝ)) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) :=
        Finset.sum_le_sum fun k hk => odd_cube_le_telescope k (by rw [Finset.mem_Ico] at hk; omega)
    _ = (1 / 4) * ∑ k ∈ Finset.Ico 36 (Q / 2 + 1),
          (1 / (2 * (k : ℝ)) ^ 2 - 1 / (2 * (k : ℝ) + 2) ^ 2) := (Finset.mul_sum ..).symm
    _ ≤ (1 / 4) * (1 / (2 * (36 : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_telescope_Ico 36 (Q / 2 + 1) (by omega)) (by norm_num)
    _ = 1 / (4 * 72 ^ 2) := by norm_num

private lemma primesUpTo_11 : primesUpTo 11 = {2, 3, 5, 7, 11} := by decide

private lemma primesUpTo_71_mid :
    (primesUpTo 71).filter (11 < ·) = {13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71} := by
  decide

private lemma prod_F_11_bounds :
    (0.750981 : ℝ) ≤ ∏ p ∈ primesUpTo 11, F p ∧ ∏ p ∈ primesUpTo 11, F p ≤ (0.7509811 : ℝ) := by
  rw [primesUpTo_11]
  have hprod : ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), F p = F 2 * F 3 * F 5 * F 7 * F 11 := by
    simp [Finset.prod_insert, mul_assoc]
  rw [hprod]
  have h2 : (0.81380208 : ℝ) ≤ F 2 ∧ F 2 ≤ 0.81380209 := by unfold F; constructor <;> norm_num
  have h3 : (0.94083821 : ℝ) ≤ F 3 ∧ F 3 ≤ 0.94083822 := by unfold F; constructor <;> norm_num
  have h5 : (0.98682952 : ℝ) ≤ F 5 ∧ F 5 ≤ 0.98682953 := by unfold F; constructor <;> norm_num
  have h7 : (0.99516754 : ℝ) ≤ F 7 ∧ F 7 ≤ 0.99516755 := by unfold F; constructor <;> norm_num
  have h11 : (0.99875020 : ℝ) ≤ F 11 ∧ F 11 ≤ 0.99875021 := by unfold F; constructor <;> norm_num
  constructor
  · have m1 : (0.81380208 : ℝ) * 0.94083821 ≤ F 2 * F 3 := by nlinarith
    have m2 : (0.81380208 : ℝ) * 0.94083821 * 0.98682952 ≤ F 2 * F 3 * F 5 := by nlinarith
    have m3 : (0.81380208 : ℝ) * 0.94083821 * 0.98682952 * 0.99516754 ≤ F 2 * F 3 * F 5 * F 7 := by nlinarith
    have m4 : (0.81380208 : ℝ) * 0.94083821 * 0.98682952 * 0.99516754 * 0.99875020 ≤
        F 2 * F 3 * F 5 * F 7 * F 11 := by nlinarith
    linarith
  · have m1 : F 2 * F 3 ≤ (0.81380209 : ℝ) * 0.94083822 := by nlinarith
    have m2 : F 2 * F 3 * F 5 ≤ (0.81380209 : ℝ) * 0.94083822 * 0.98682953 := by nlinarith
    have m3 : F 2 * F 3 * F 5 * F 7 ≤ (0.81380209 : ℝ) * 0.94083822 * 0.98682953 * 0.99516755 := by nlinarith
    have m4 : F 2 * F 3 * F 5 * F 7 * F 11 ≤
        (0.81380209 : ℝ) * 0.94083822 * 0.98682953 * 0.99516755 * 0.99875021 := by nlinarith
    linarith

private lemma sum_mid_inv_cube_bounds :
    (0.0010398 : ℝ) ≤ ∑ p ∈ (primesUpTo 71).filter (11 < ·), (1 : ℝ) / (p : ℝ) ^ 3 ∧
    ∑ p ∈ (primesUpTo 71).filter (11 < ·), (1 : ℝ) / (p : ℝ) ^ 3 ≤ (0.0010399 : ℝ) := by
  rw [primesUpTo_71_mid]
  have hsum : ∑ p ∈ ({13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71} : Finset ℕ),
      (1 : ℝ) / (p : ℝ) ^ 3 =
      1 / 13 ^ 3 + 1 / 17 ^ 3 + 1 / 19 ^ 3 + 1 / 23 ^ 3 + 1 / 29 ^ 3 +
      1 / 31 ^ 3 + 1 / 37 ^ 3 + 1 / 41 ^ 3 + 1 / 43 ^ 3 + 1 / 47 ^ 3 +
      1 / 53 ^ 3 + 1 / 59 ^ 3 + 1 / 61 ^ 3 + 1 / 67 ^ 3 + 1 / 71 ^ 3 := by
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  constructor <;> norm_num

private lemma c_div_cube_le_one {c : ℝ} (hc : c ≤ 200) {p : ℕ} (hp : 13 ≤ p) :
    c / (100 * (p : ℝ) ^ 3) ≤ 1 := by
  have h13 : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [div_le_one (by positivity)]
  have h3 : (13 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h13 3
  linarith

private lemma F_nonneg_of_ge_13 {p : ℕ} (hp : 13 ≤ p) : 0 ≤ F p := by
  have hlo := (F_bounds_large hp).1
  have hle := c_div_cube_le_one (c := 167) (by norm_num) hp
  linarith

private lemma prod_F_limit_bounds :
    (0.749615 : ℝ) ≤ (2 * Real.pi ^ 2 / 3) * c_lim ^ 2 ∧
    (2 * Real.pi ^ 2 / 3) * c_lim ^ 2 ≤ (0.749688 : ℝ) := by
  rcases prod_F_11_bounds with ⟨hp11_lo, hp11_hi⟩
  rcases sum_mid_inv_cube_bounds with ⟨hmid_lo, hmid_hi⟩
  have hp11_pos : 0 ≤ ∏ p ∈ primesUpTo 11, F p := by linarith
  have hQ_bounds : ∀ Q : ℕ, 71 ≤ Q →
      (0.749615 : ℝ) ≤ ∏ p ∈ primesUpTo Q, F p ∧ ∏ p ∈ primesUpTo Q, F p ≤ (0.749688 : ℝ) := by
    intro Q hQ
    have hsub11 : primesUpTo 11 ⊆ primesUpTo Q := by
      intro p hp
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    have hsplit1 : ∏ p ∈ primesUpTo Q, F p =
        (∏ p ∈ primesUpTo 11, F p) * (∏ p ∈ (primesUpTo Q).filter (11 < ·), F p) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (primesUpTo Q) (· ≤ 11)]
      congr 1
      · congr 1; ext p
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨fun ⟨⟨⟨h1, _⟩, hp⟩, h11⟩ => ⟨⟨h1, h11⟩, hp⟩,
               fun ⟨⟨h1, h11⟩, hp⟩ => ⟨⟨⟨h1, by omega⟩, hp⟩, h11⟩⟩
      · congr 1; ext p
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hp, hnot⟩ => ⟨hp, by omega⟩, fun ⟨hp, hgt⟩ => ⟨hp, by omega⟩⟩
    have hge13 : ∀ p ∈ (primesUpTo Q).filter (11 < ·), 13 ≤ p := by
      intro p hp
      simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
      have h12 : p ≠ 12 := fun h => by subst h; exact absurd hp.1.2 (by decide)
      omega
    rw [hsplit1]
    constructor
    · -- Lower bound
      have ha : ∀ p ∈ (primesUpTo Q).filter (11 < ·),
          0 ≤ 167 / (100 * (p : ℝ) ^ 3) ∧ 167 / (100 * (p : ℝ) ^ 3) ≤ 1 := fun p hp =>
        ⟨by positivity, c_div_cube_le_one (by norm_num) (hge13 p hp)⟩
      have hprod_ge : 1 - ∑ p ∈ (primesUpTo Q).filter (11 < ·), 167 / (100 * (p : ℝ) ^ 3) ≤
          ∏ p ∈ (primesUpTo Q).filter (11 < ·), F p := by
        calc 1 - ∑ p ∈ (primesUpTo Q).filter (11 < ·), 167 / (100 * (p : ℝ) ^ 3)
            ≤ ∏ p ∈ (primesUpTo Q).filter (11 < ·), (1 - 167 / (100 * (p : ℝ) ^ 3)) :=
              prod_one_sub_ge _ _ ha
          _ ≤ ∏ p ∈ (primesUpTo Q).filter (11 < ·), F p :=
              Finset.prod_le_prod (fun p hp => by linarith [(ha p hp).2])
                (fun p hp => (F_bounds_large (hge13 p hp)).1)
      have hsum_split : ∑ p ∈ (primesUpTo Q).filter (11 < ·), 167 / (100 * (p : ℝ) ^ 3) =
          (167 / 100) * ((∑ p ∈ (primesUpTo 71).filter (11 < ·), (1 : ℝ) / (p : ℝ) ^ 3) +
            (∑ p ∈ (primesUpTo Q).filter (71 < ·), (1 : ℝ) / (p : ℝ) ^ 3)) := by
        have hpart : ∑ p ∈ (primesUpTo Q).filter (11 < ·), (1 : ℝ) / (p : ℝ) ^ 3 =
            (∑ p ∈ (primesUpTo 71).filter (11 < ·), (1 : ℝ) / (p : ℝ) ^ 3) +
            (∑ p ∈ (primesUpTo Q).filter (71 < ·), (1 : ℝ) / (p : ℝ) ^ 3) := by
          rw [← Finset.sum_filter_add_sum_filter_not ((primesUpTo Q).filter (11 < ·)) (· ≤ 71)]
          congr 1
          · congr 1; ext p; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨⟨⟨⟨h1, _⟩, hp⟩, h11⟩, h71⟩ => ⟨⟨⟨h1, h71⟩, hp⟩, h11⟩,
                   fun ⟨⟨⟨h1, h71⟩, hp⟩, h11⟩ => ⟨⟨⟨⟨h1, by omega⟩, hp⟩, h11⟩, h71⟩⟩
          · congr 1; ext p; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨⟨hQ', _⟩, hnot⟩ => ⟨hQ', by omega⟩,
                   fun ⟨hQ', h71⟩ => ⟨⟨hQ', by omega⟩, by omega⟩⟩
        rw [← hpart, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
      have htail := sum_tail_primes_inv_cube Q
      have hsum_le : ∑ p ∈ (primesUpTo Q).filter (11 < ·), 167 / (100 * (p : ℝ) ^ 3) ≤
          (167 / 100) * (0.0010399 + 1 / (4 * 72 ^ 2)) := by
        rw [hsum_split]
        linarith
      have htail_ge : 1 - (167 / 100) * (0.0010399 + 1 / (4 * 72 ^ 2)) ≤
          ∏ p ∈ (primesUpTo Q).filter (11 < ·), F p := by linarith
      have hmul : (0.750981 : ℝ) * (1 - (167 / 100) * (0.0010399 + 1 / (4 * 72 ^ 2))) ≤
          (∏ p ∈ primesUpTo 11, F p) * (∏ p ∈ (primesUpTo Q).filter (11 < ·), F p) :=
        mul_le_mul hp11_lo htail_ge (by norm_num) hp11_pos
      linarith
    · -- Upper bound
      have hsplit2 : ∏ p ∈ (primesUpTo Q).filter (11 < ·), F p =
          (∏ p ∈ (primesUpTo 71).filter (11 < ·), F p) *
          (∏ p ∈ (primesUpTo Q).filter (71 < ·), F p) := by
        rw [← Finset.prod_filter_mul_prod_filter_not ((primesUpTo Q).filter (11 < ·)) (· ≤ 71)]
        congr 1
        · congr 1; ext p; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨⟨⟨h1, _⟩, hp⟩, h11⟩, h71⟩ => ⟨⟨⟨h1, h71⟩, hp⟩, h11⟩,
                 fun ⟨⟨⟨h1, h71⟩, hp⟩, h11⟩ => ⟨⟨⟨⟨h1, by omega⟩, hp⟩, h11⟩, h71⟩⟩
        · congr 1; ext p; simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun ⟨⟨hQ', _⟩, hnot⟩ => ⟨hQ', by omega⟩,
                 fun ⟨hQ', h71⟩ => ⟨⟨hQ', by omega⟩, by omega⟩⟩
      rw [hsplit2]
      have htail_le1 : ∏ p ∈ (primesUpTo Q).filter (71 < ·), F p ≤ 1 := by
        refine Finset.prod_le_one (fun p hp => F_nonneg_of_ge_13 (by simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp; omega))
          (fun p hp => ?_)
        have h13 : 13 ≤ p := by simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp; omega
        linarith [(F_bounds_large h13).2, show (0 : ℝ) ≤ 166 / (100 * (p : ℝ) ^ 3) by positivity]
      have hmid_ge13 : ∀ p ∈ (primesUpTo 71).filter (11 < ·), 13 ≤ p := by
        intro p hp
        simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp
        have h12 : p ≠ 12 := fun h => by subst h; exact absurd hp.1.2 (by decide)
        omega
      have ha : ∀ p ∈ (primesUpTo 71).filter (11 < ·),
          0 ≤ 166 / (100 * (p : ℝ) ^ 3) ∧ 166 / (100 * (p : ℝ) ^ 3) ≤ 1 := fun p hp =>
        ⟨by positivity, c_div_cube_le_one (by norm_num) (hmid_ge13 p hp)⟩
      have hmid_le : ∏ p ∈ (primesUpTo 71).filter (11 < ·), F p ≤
          (1 + (166 / 100) * 0.0010398)⁻¹ := by
        have hle1 : ∏ p ∈ (primesUpTo 71).filter (11 < ·), F p ≤
            ∏ p ∈ (primesUpTo 71).filter (11 < ·), (1 - 166 / (100 * (p : ℝ) ^ 3)) :=
          Finset.prod_le_prod (fun p hp => F_nonneg_of_ge_13 (hmid_ge13 p hp))
            (fun p hp => (F_bounds_large (hmid_ge13 p hp)).2)
        have hle2 := prod_one_sub_le_inv _ _ ha
        have hsum_eq : ∑ p ∈ (primesUpTo 71).filter (11 < ·), 166 / (100 * (p : ℝ) ^ 3) =
            (166 / 100) * ∑ p ∈ (primesUpTo 71).filter (11 < ·), (1 : ℝ) / (p : ℝ) ^ 3 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
        have hinv_le : (1 + ∑ p ∈ (primesUpTo 71).filter (11 < ·), 166 / (100 * (p : ℝ) ^ 3))⁻¹ ≤
            (1 + (166 / 100) * 0.0010398)⁻¹ := by
          rw [inv_le_inv₀ (by rw [hsum_eq]; linarith) (by norm_num)]
          rw [hsum_eq]; linarith
        exact hle1.trans (hle2.trans hinv_le)
      have hmid_nonneg : 0 ≤ ∏ p ∈ (primesUpTo 71).filter (11 < ·), F p :=
        Finset.prod_nonneg fun p hp => F_nonneg_of_ge_13 (hmid_ge13 p hp)
      have hprod_le : (∏ p ∈ primesUpTo 11, F p) *
          ((∏ p ∈ (primesUpTo 71).filter (11 < ·), F p) *
           (∏ p ∈ (primesUpTo Q).filter (71 < ·), F p)) ≤
          0.7509811 * (1 + (166 / 100) * 0.0010398)⁻¹ := by
        have h1 : (∏ p ∈ (primesUpTo 71).filter (11 < ·), F p) *
            (∏ p ∈ (primesUpTo Q).filter (71 < ·), F p) ≤
            (1 + (166 / 100) * 0.0010398)⁻¹ := by
          calc (∏ p ∈ (primesUpTo 71).filter (11 < ·), F p) *
                (∏ p ∈ (primesUpTo Q).filter (71 < ·), F p)
              ≤ (∏ p ∈ (primesUpTo 71).filter (11 < ·), F p) * 1 :=
                mul_le_mul_of_nonneg_left htail_le1 hmid_nonneg
            _ = ∏ p ∈ (primesUpTo 71).filter (11 < ·), F p := mul_one _
            _ ≤ (1 + (166 / 100) * 0.0010398)⁻¹ := hmid_le
        have h2 : 0 ≤ (∏ p ∈ (primesUpTo 71).filter (11 < ·), F p) *
            (∏ p ∈ (primesUpTo Q).filter (71 < ·), F p) :=
          mul_nonneg hmid_nonneg (Finset.prod_nonneg fun p hp =>
            F_nonneg_of_ge_13 (by simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc] at hp; omega))
        exact mul_le_mul hp11_hi h1 h2 (by norm_num)
      have hnum : (0.7509811 : ℝ) * (1 + (166 / 100) * 0.0010398)⁻¹ ≤ 0.749688 := by norm_num
      linarith
  constructor
  · refine ge_of_tendsto tendsto_prod_F ?_
    filter_upwards [eventually_ge_atTop 71] with Q hQ
    exact (hQ_bounds Q hQ).1
  · refine le_of_tendsto tendsto_prod_F ?_
    filter_upwards [eventually_ge_atTop 71] with Q hQ
    exact (hQ_bounds Q hQ).2

private lemma c_lim_approx : |c_lim - 0.33754| < 1e-5 := by
  rcases prod_F_limit_bounds with ⟨hlo, hhi⟩
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hc0 : 0 ≤ c_lim := c_lim_nonneg
  have hc2_lo : (0.33753 : ℝ) ^ 2 < c_lim ^ 2 := by
    have hpi2_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := by nlinarith
    have h1 : (0.749615 : ℝ) < (2 * (3.141593 : ℝ) ^ 2 / 3) * c_lim ^ 2 := by
      have : (2 * Real.pi ^ 2 / 3) * c_lim ^ 2 ≤ (2 * (3.141593 : ℝ) ^ 2 / 3) * c_lim ^ 2 := by
        nlinarith [sq_nonneg c_lim]
      -- Wait: if c_lim = 0 then hlo fails since 0 < 0.749615
      have hc2_pos : 0 < c_lim ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have hc2_hi : c_lim ^ 2 < (0.33755 : ℝ) ^ 2 := by
    have hpi2_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
    have hc2_pos : 0 < c_lim ^ 2 := by nlinarith
    have h1 : (2 * (3.141592 : ℝ) ^ 2 / 3) * c_lim ^ 2 < (0.749688 : ℝ) := by nlinarith
    nlinarith
  have hc_lo : (0.33753 : ℝ) < c_lim := by nlinarith
  have hc_hi : c_lim < (0.33755 : ℝ) := by nlinarith
  rw [abs_lt]
  constructor <;> norm_num <;> linarith

theorem main_proof : ∃ c : ℝ, |c - 0.33754| < 1e-5 ∧
    Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, (a k : ℝ)) / (N : ℝ) ^ 2)
      Filter.atTop (nhds c) :=
  ⟨c_lim, c_lim_approx, tendsto_partial_sums⟩

end OEISA182938Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a182938.main :=
  OEISA182938Proof.main_proof
