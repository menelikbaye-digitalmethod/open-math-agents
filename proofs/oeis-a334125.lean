import OMAStatements.S_oeis_a334125

-- Problem: oeis-a334125 (statement written in this run, statements/oeis-a334125.lean)
-- Credit: @julianibarz

open Finset Polynomial Real

namespace A334

lemma fourier {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (s : ℕ) :
    ∑ i ∈ range m, (ζ ^ i) ^ s = if m ∣ s then (m : ℂ) else 0 := by
  split_ifs with h
  · have : ∀ i ∈ range m, (ζ ^ i) ^ s = 1 := by
      intro i _
      obtain ⟨c, rfl⟩ := h
      rw [← pow_mul, mul_comm, pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow]
    rw [sum_congr rfl this]; simp
  · have hne : ζ ^ s ≠ 1 := fun h' => h ((hζ.pow_eq_one_iff_dvd s).1 h')
    have : ∑ i ∈ range m, (ζ ^ i) ^ s = ∑ i ∈ range m, (ζ ^ s) ^ i := by
      refine sum_congr rfl fun i _ => ?_
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [this, geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    simp

lemma roots_image {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    nthRootsFinset m (1 : ℂ) = (range m).image (fun i => ζ ^ i) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [Polynomial.mem_nthRootsFinset hm]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · rw [hζ.card_nthRootsFinset, card_image_of_injOn, card_range]
    intro i hi j hj hij
    exact hζ.pow_inj (by simpa using hi) (by simpa using hj) hij

lemma sum_roots {ζ : ℂ} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (F : ℂ → ℂ) :
    ∑ x ∈ nthRootsFinset m (1 : ℂ), F x = ∑ i ∈ range m, F (ζ ^ i) := by
  rw [roots_image hm hζ, sum_image]
  intro i hi j hj hij
  exact hζ.pow_inj (by simpa using hi) (by simpa using hj) hij

lemma rootsum {k : ℕ} (hk : 0 < k) (s : ℕ) :
    ∑ x ∈ nthRootsFinset k (1 : ℂ), x ^ s = if k ∣ s then (k : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp k hk.ne'
  rw [sum_roots hk hζ, fourier hk hζ]

lemma sum_div_prim (k : ℕ) (hk : 0 < k) (F : ℂ → ℂ) :
    ∑ x ∈ nthRootsFinset k (1 : ℂ), F x = ∑ d ∈ k.divisors, ∑ x ∈ primitiveRoots d ℂ, F x := by
  classical
  have hd : (k.divisors : Set ℕ).PairwiseDisjoint fun d => primitiveRoots d ℂ :=
    fun x _ y _ hne => IsPrimitiveRoot.disjoint hne
  rw [IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots, sum_biUnion hd]

lemma primsum (k e : ℕ) (hk : 0 < k) (he : Nat.Coprime e k) :
    ∑ x ∈ primitiveRoots k ℂ, x ^ e = (ArithmeticFunction.moebius k : ℂ) := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun d => ∑ x ∈ primitiveRoots d ℂ, x ^ e)
    (g := fun n => if n ∣ e then (n : ℂ) else 0)).1 (by
      intro n hn
      rw [← sum_div_prim n hn, rootsum hn]) k hk
  rw [← key]
  rw [Finset.sum_eq_single (k, 1)]
  · simp
  · intro p hp hne
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have : ¬ p.2 ∣ e := by
      intro hd
      have h2 : p.2 ∣ k := ⟨p.1, by rw [← hp.1]; ring⟩
      have : p.2 = 1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hd he) h2
      apply hne
      rw [this, mul_one] at hp
      ext <;> simp [this, hp.1]
    simp [this]
  · intro h
    exact absurd (Nat.mem_divisorsAntidiagonal.2 ⟨by simp, hk.ne'⟩) h

lemma prodtwo {k : ℕ} (hk : Odd k) {y z : ℂ} (hy : IsPrimitiveRoot y k) (hz : z ^ k = 1) :
    ∏ i ∈ range k, (1 + z * y ^ i) = 2 := by
  have hk0 : 0 < k := hk.pos
  have hpoly := X_pow_sub_one_eq_prod hk0 hy
  have hz0 : z ≠ 0 := by rintro rfl; simp [hk0.ne'] at hz
  have h1 := congrArg (Polynomial.eval (-z⁻¹)) hpoly
  rw [eval_prod] at h1
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_C] at h1
  rw [roots_image hk0 hy, prod_image] at h1
  swap
  · intro i hi j hj hij
    exact hy.pow_inj (by simpa using hi) (by simpa using hj) hij
  have hodd : (-z⁻¹) ^ k = -1 := by
    rw [neg_pow, inv_pow, hz, inv_one, mul_one, hk.neg_one_pow]
  have h2 : ∏ i ∈ range k, (-z⁻¹ - y ^ i) = (-z⁻¹) ^ k * ∏ i ∈ range k, (1 + z * y ^ i) := by
    have hc : (-z⁻¹) ^ k = ∏ i ∈ range k, (-z⁻¹) := by simp
    rw [hc, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    field_simp
    ring
  rw [h2, hodd] at h1
  linear_combination h1

def G (N : ℕ) (x : ℂ) : ℂ := ∏ i ∈ range N, (1 + x ^ (2 * i + 1))

lemma block {k : ℕ} (hk : Odd k) {x : ℂ} (hx : IsPrimitiveRoot x k) (N : ℕ) :
    G (N + k) x = 2 * G N x := by
  unfold G
  rw [prod_range_add, mul_comm]
  congr 1
  have hy : IsPrimitiveRoot (x ^ 2) k := hx.pow_of_coprime 2 (Nat.coprime_two_left.2 hk)
  rw [← prodtwo hk hy (z := x ^ (2 * N + 1))]
  · refine prod_congr rfl fun i _ => ?_
    ring
  · rw [← pow_mul, mul_comm, pow_mul, hx.pow_eq_one, one_pow]

lemma choose_step (h : ℕ) : Nat.choose (h + 4 + 1) 2 = Nat.choose (h + 1) 2 + (4 * h + 10) := by
  simp only [Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right,
    show h + 4 + 1 = (h + 1 + 3) + 1 by ring]
  ring_nf

lemma parity_count (h : ℕ) : Even ((3 * h + 3) / 4 - (h + 2) / 4 + Nat.choose (h + 1) 2) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases Nat.lt_or_ge h 4 with hh | hh
    · interval_cases h <;> decide
    · obtain ⟨g, rfl⟩ : ∃ g, h = g + 4 := ⟨h - 4, by omega⟩
      have := ih g (by omega)
      rw [choose_step]
      have e1 : (3 * (g + 4) + 3) / 4 = (3 * g + 3) / 4 + 3 := by omega
      have e2 : (g + 4 + 2) / 4 = (g + 2) / 4 + 1 := by omega
      have e3 : (g + 2) / 4 ≤ (3 * g + 3) / 4 := by omega
      rw [e1, e2]
      obtain ⟨r, hr⟩ := this
      exact ⟨r + 2 * g + 6, by omega⟩

lemma parity_mod (h : ℕ) : Even (Nat.choose (h + 1) 2) ↔ (h % 4 = 0 ∨ h % 4 = 3) := by
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    rcases Nat.lt_or_ge h 4 with hh | hh
    · interval_cases h <;> decide
    · obtain ⟨g, rfl⟩ : ∃ g, h = g + 4 := ⟨h - 4, by omega⟩
      have := ih g (by omega)
      rw [choose_step, Nat.even_add, this]
      have : Even (4 * g + 10) := ⟨2 * g + 5, by ring⟩
      simp only [this, iff_true]
      omega

/-- sign of the product of cosines -/
lemma cos_factor_pos (k i : ℕ) (hk : 0 < k) (hko : k % 2 = 1) (hi : 2 * i + 1 < k) :
    0 < (if k < 8 * i + 4 ∧ 8 * i + 4 < 3 * k then (-1 : ℝ) else 1) *
      (2 * Real.cos (2 * π * (2 * i + 1 : ℕ) / k)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  set j : ℕ := 2 * i + 1 with hj
  have hjk : (j : ℝ) < k := by exact_mod_cast hi
  have hj0 : (0 : ℝ) < j := by positivity
  split_ifs with hc
  · have h1 : (k : ℝ) < 4 * j := by
      have : k < 4 * j := by omega
      exact_mod_cast this
    have h2 : (4 * j : ℝ) < 3 * k := by
      have : 4 * j < 3 * k := by omega
      exact_mod_cast this
    have c1 : π / 2 < 2 * π * j / k := by
      rw [lt_div_iff₀ hkR]; nlinarith
    have c2 : 2 * π * j / k < π + π / 2 := by
      rw [div_lt_iff₀ hkR]; nlinarith
    have := Real.cos_neg_of_pi_div_two_lt_of_lt c1 c2
    linarith
  · rcases Nat.lt_or_ge (4 * j) k with h3 | h3
    · have h1 : (4 * j : ℝ) < k := by exact_mod_cast h3
      have c1 : 2 * π * j / k < π / 2 := by
        rw [div_lt_iff₀ hkR]; nlinarith
      have c0 : -(π / 2) < 2 * π * j / k := by
        have : 0 < 2 * π * j / k := by positivity
        linarith
      have := Real.cos_pos_of_mem_Ioo ⟨c0, c1⟩
      linarith
    · have h4 : 3 * k < 4 * j := by
        have : ¬ (k < 8 * i + 4 ∧ 8 * i + 4 < 3 * k) := hc
        omega
      have h1 : (3 * k : ℝ) < 4 * j := by exact_mod_cast h4
      have e : Real.cos (2 * π * j / k) = Real.cos (2 * π * j / k - 2 * π) := by
        rw [Real.cos_sub_two_pi]
      have c1 : 2 * π * j / k - 2 * π < π / 2 := by
        have : 2 * π * j / k < 2 * π := by
          rw [div_lt_iff₀ hkR]; nlinarith
        linarith
      have c0 : -(π / 2) < 2 * π * j / k - 2 * π := by
        have : 2 * π - π / 2 < 2 * π * j / k := by
          rw [lt_div_iff₀ hkR]; nlinarith
        linarith
      have := Real.cos_pos_of_mem_Ioo ⟨c0, c1⟩
      rw [e]; linarith

lemma sign_prod (k h : ℕ) (hk : k = 2 * h + 1)
    (hsq : (∏ i ∈ range h, (2 * Real.cos (2 * π * (2 * i + 1 : ℕ) / k))) ^ 2 = 1) :
    ∏ i ∈ range h, (2 * Real.cos (2 * π * (2 * i + 1 : ℕ) / k)) =
      (-1 : ℝ) ^ Nat.choose (h + 1) 2 := by
  set R := ∏ i ∈ range h, (2 * Real.cos (2 * π * (2 * i + 1 : ℕ) / k))
  have hpos : 0 < ∏ i ∈ range h, ((if k < 8 * i + 4 ∧ 8 * i + 4 < 3 * k then (-1 : ℝ) else 1) *
      (2 * Real.cos (2 * π * (2 * i + 1 : ℕ) / k))) :=
    prod_pos fun i hi => cos_factor_pos k i (by omega) (by omega) (by simp at hi; omega)
  rw [prod_mul_distrib, prod_ite, prod_const, prod_const_one, mul_one] at hpos
  have hF : (range h).filter (fun i => k < 8 * i + 4 ∧ 8 * i + 4 < 3 * k) =
      Ico ((h + 2) / 4) ((3 * h + 3) / 4) := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hF, Nat.card_Ico] at hpos
  set s : ℝ := (-1) ^ ((3 * h + 3) / 4 - (h + 2) / 4)
  have hs2 : s ^ 2 = 1 := by
    simp only [s, ← pow_mul]; exact Even.neg_one_pow ⟨_, by ring⟩
  have hsR : s * R = 1 := by
    have : (s * R) ^ 2 = 1 := by rw [mul_pow, hs2, hsq, one_mul]
    rcases sq_eq_one_iff.1 this with h' | h'
    · exact h'
    · linarith
  have hR : R = s := by
    calc R = s ^ 2 * R := by rw [hs2, one_mul]
      _ = s * (s * R) := by ring
      _ = s := by rw [hsR, mul_one]
  rw [hR]
  obtain ⟨r, hr⟩ := parity_count h
  have hiff := Nat.even_add.1 ⟨r, hr⟩
  simp only [s]
  rcases Nat.even_or_odd (Nat.choose (h + 1) 2) with he | ho
  · rw [he.neg_one_pow, Even.neg_one_pow (hiff.2 he)]
  · rw [ho.neg_one_pow, Odd.neg_one_pow]
    rcases Nat.even_or_odd ((3 * h + 3) / 4 - (h + 2) / 4) with h5 | h5
    · exact absurd (hiff.1 h5) (Nat.not_even_iff_odd.2 ho)
    · exact h5

lemma factor_eq (k j : ℕ) (hk : 0 < k) :
    1 + (Complex.exp (2 * π * Complex.I / k) ^ 2) ^ j =
      Complex.exp (2 * π * Complex.I / k) ^ j *
        ((2 * Real.cos (2 * π * j / k) : ℝ) : ℂ) := by
  set ζ := Complex.exp (2 * π * Complex.I / k)
  have hu : ζ ^ j = Complex.exp (((2 * π * j / k : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos, ← hu, ← pow_mul, mul_comm 2 j, pow_mul, neg_mul, Complex.exp_neg, ← hu]
  have : ζ ^ j ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  field_simp
  ring


lemma oddprod (x : ℂ) (h : ℕ) : ∏ i ∈ range h, x ^ (2 * i + 1) = x ^ (h ^ 2) := by
  rw [prod_pow_eq_pow_sum]; congr 1
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, ih]; ring

lemma Gsucc {k h : ℕ} (hk : k = 2 * h + 1) {x : ℂ} (hxk : x ^ k = 1) :
    G (h + 1) x = 2 * G h x := by
  unfold G; rw [prod_range_succ, show 2 * h + 1 = k by omega, hxk]; ring

lemma Gsq {k h : ℕ} (hk : k = 2 * h + 1) {x : ℂ} (hx : IsPrimitiveRoot x k) :
    G h x ^ 2 = x ^ (h ^ 2) := by
  have hodd : Odd k := ⟨h, hk⟩
  have hxk : x ^ k = 1 := hx.pow_eq_one
  have h1 : G k x = 2 := by
    have := block hodd hx 0
    simpa [G] using this
  have h2 : G k x = G (h + 1) x * ∏ i ∈ range h, (1 + x ^ (2 * (h + 1 + i) + 1)) := by
    rw [show k = (h + 1) + h by omega]; unfold G; rw [prod_range_add]
  have h3 := Gsucc hk hxk
  set P := ∏ i ∈ range h, x ^ (2 * k - (2 * i + 1))
  have h4 : ∏ i ∈ range h, (1 + x ^ (2 * (h + 1 + i) + 1)) = P * G h x := by
    rw [← prod_range_reflect (fun i => 1 + x ^ (2 * (h + 1 + i) + 1)) h, G, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have hi' : i < h := by simpa using hi
    have e : 2 * (h + 1 + (h - 1 - i)) + 1 = 2 * k - (2 * i + 1) := by omega
    rw [e, mul_add, mul_one, ← pow_add, show 2 * k - (2 * i + 1) + (2 * i + 1) = k * 2 by omega,
      pow_mul, hxk, one_pow, add_comm]
  have h5 : P * x ^ (h ^ 2) = 1 := by
    rw [← oddprod, ← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    have hi' : i < h := by simpa using hi
    rw [← pow_add, show 2 * k - (2 * i + 1) + (2 * i + 1) = k * 2 by omega, pow_mul, hxk, one_pow]
  rw [h2, h3, h4] at h1
  linear_combination (-(G h x) ^ 2) * h5 + (x ^ (h ^ 2) / 2) * h1

lemma Gval {k h : ℕ} (hk : k = 2 * h + 1) :
    G h (Complex.exp (2 * π * Complex.I / k) ^ 2) =
      Complex.exp (2 * π * Complex.I / k) ^ (h ^ 2) * ((-1 : ℂ) ^ Nat.choose (h + 1) 2) := by
  set η := Complex.exp (2 * π * Complex.I / k)
  have hk0 : 0 < k := by omega
  have hη : IsPrimitiveRoot η k := Complex.isPrimitiveRoot_exp k hk0.ne'
  have hodd : Odd k := ⟨h, hk⟩
  have hx0 : IsPrimitiveRoot (η ^ 2) k := hη.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  set R := ∏ i ∈ range h, (2 * Real.cos (2 * π * (2 * i + 1 : ℕ) / k))
  have hG : G h (η ^ 2) = η ^ (h ^ 2) * (R : ℂ) := by
    unfold G
    rw [← oddprod η h, Complex.ofReal_prod, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => factor_eq k (2 * i + 1) hk0
  have hsq := Gsq hk hx0
  rw [hG, mul_pow, ← pow_mul, ← pow_mul, mul_comm (h ^ 2) 2] at hsq
  have hηne : η ^ (2 * h ^ 2) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hR2 : (R : ℂ) ^ 2 = 1 := mul_left_cancel₀ hηne (hsq.trans (mul_one _).symm)
  have hR2' : R ^ 2 = 1 := by exact_mod_cast hR2
  rw [hG, show R = _ from sign_prod k h hk hR2']
  push_cast; ring

lemma Gall {k h : ℕ} (hk : k = 2 * h + 1) {x : ℂ} (hx : IsPrimitiveRoot x k) :
    G h x = ((-1 : ℂ) ^ Nat.choose (h + 1) 2) * x ^ ((h + 1) * h ^ 2) := by
  set η := Complex.exp (2 * π * Complex.I / k)
  have hk0 : 0 < k := by omega
  have hη : IsPrimitiveRoot η k := Complex.isPrimitiveRoot_exp k hk0.ne'
  have hodd : Odd k := ⟨h, hk⟩
  have hx0 : IsPrimitiveRoot (η ^ 2) k := hη.pow_of_coprime 2 (Nat.coprime_two_left.2 hodd)
  let P : ℚ[X] := ∏ i ∈ range h, (1 + X ^ (2 * i + 1)) -
    C ((-1 : ℚ) ^ Nat.choose (h + 1) 2) * X ^ ((h + 1) * h ^ 2)
  have hev : ∀ y : ℂ, aeval y P =
      G h y - ((-1 : ℂ) ^ Nat.choose (h + 1) 2) * y ^ ((h + 1) * h ^ 2) := by
    intro y; simp [P, G]
  have h0 : aeval (η ^ 2) P = 0 := by
    rw [hev, Gval hk]
    have : (η ^ 2) ^ ((h + 1) * h ^ 2) = η ^ (h ^ 2) := by
      rw [← pow_mul, show 2 * ((h + 1) * h ^ 2) = k * h ^ 2 + h ^ 2 by rw [hk]; ring, pow_add,
        pow_mul, hη.pow_eq_one, one_pow, one_mul]
    rw [this]; ring
  have hdvd : cyclotomic k ℚ ∣ P := by
    rw [cyclotomic_eq_minpoly_rat hx0 hk0]; exact minpoly.dvd ℚ _ h0
  obtain ⟨Q, hQ⟩ := hdvd
  have hroot : aeval x (cyclotomic k ℚ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact IsPrimitiveRoot.isRoot_cyclotomic hk0 hx
  have := hev x
  rw [hQ, map_mul, hroot, zero_mul] at this
  linear_combination -this

lemma Giter {k : ℕ} (hk : Odd k) {x : ℂ} (hx : IsPrimitiveRoot x k) (N q : ℕ) :
    G (N + q * k) x = 2 ^ q * G N x := by
  induction q with
  | zero => simp
  | succ q ih => rw [show N + (q + 1) * k = (N + q * k) + k by ring, block hk hx, ih]; ring

lemma Gterm {m k : ℕ} (hm : m % 2 = 1) (hkm : k ∣ m) {x : ℂ} (hx : IsPrimitiveRoot x k) :
    G ((m + 1) / 2) x = 2 ^ ((m / k + 1) / 2) * ((-1 : ℂ) ^ Nat.choose ((k + 1) / 2) 2) *
      x ^ (((k + 1) / 2) * ((k - 1) / 2) ^ 2) := by
  obtain ⟨g, rfl⟩ := hkm
  have hmo : Odd (k * g) := Nat.odd_iff.2 hm
  obtain ⟨⟨h, rfl⟩, ⟨q, rfl⟩⟩ := Nat.odd_mul.1 hmo
  have hk0 : 0 < 2 * h + 1 := by omega
  rw [Nat.mul_div_cancel_left _ hk0]
  have e1 : ((2 * h + 1) * (2 * q + 1) + 1) / 2 = (h + 1) + q * (2 * h + 1) := by
    rw [show (2 * h + 1) * (2 * q + 1) + 1 = 2 * ((h + 1) + q * (2 * h + 1)) by ring]
    omega
  rw [e1, Giter ⟨h, rfl⟩ hx, Gsucc rfl hx.pow_eq_one, Gall rfl hx,
    show (2 * q + 1 + 1) / 2 = q + 1 by omega, show (2 * h + 1 + 1) / 2 = h + 1 by omega,
    show (2 * h + 1 - 1) / 2 = h by omega]
  ring

lemma cop (k : ℕ) (hk : k % 2 = 1) : Nat.Coprime (((k + 1) / 2) * ((k - 1) / 2) ^ 2) k := by
  obtain ⟨h, rfl⟩ : ∃ h, k = 2 * h + 1 := ⟨k / 2, by omega⟩
  rw [show (2 * h + 1 + 1) / 2 = h + 1 by omega, show (2 * h + 1 - 1) / 2 = h by omega]
  rw [← Nat.isCoprime_iff_coprime]
  push_cast
  apply IsCoprime.mul_left
  · exact ⟨2, -1, by ring⟩
  · apply IsCoprime.pow_left
    exact ⟨-2, 1, by ring⟩

def sg (d : ℕ) : ℤ := (-1) ^ Nat.choose ((d + 1) / 2) 2

lemma sg_eq (d : ℕ) (hd : d % 2 = 1) : sg d = if d % 8 = 1 ∨ d % 8 = 7 then 1 else -1 := by
  obtain ⟨h, rfl⟩ : ∃ h, d = 2 * h + 1 := ⟨d / 2, by omega⟩
  unfold sg
  rw [show (2 * h + 1 + 1) / 2 = h + 1 by omega]
  rcases Nat.even_or_odd (Nat.choose (h + 1) 2) with he | ho
  · rw [he.neg_one_pow, if_pos]
    have := (parity_mod h).1 he
    omega
  · rw [ho.neg_one_pow, if_neg]
    have : ¬ (h % 4 = 0 ∨ h % 4 = 3) := fun h' =>
      (Nat.not_even_iff_odd.2 ho) ((parity_mod h).2 h')
    omega

lemma sg_mul (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1) : sg (x * y) = sg x * sg y := by
  have hxy : x * y % 2 = 1 := by rw [Nat.mul_mod, hx, hy]
  rw [sg_eq x hx, sg_eq y hy, sg_eq _ hxy, Nat.mul_mod]
  have h1 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  have h2 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 | h2 <;> simp [h1, h2]

lemma sg_sq (x : ℕ) : sg x * sg x = 1 := by
  unfold sg; rw [← pow_add, ← two_mul, pow_mul]; simp

lemma Godd (n : ℕ) (y : ℂ) : G n y = ∏ j ∈ OMA.S_oeis_a334125.oddSet n, (1 + y ^ j) := by
  unfold OMA.S_oeis_a334125.oddSet G
  rw [prod_image]
  intro i _ j _ hij
  have : 2 * i + 1 = 2 * j + 1 := hij
  omega

theorem mainthm (n : ℕ) (hn : 1 ≤ n) :
    ((OMA.S_oeis_a334125.a n : ℕ) : ℚ) = 2 * |OMA.S_oeis_a334125.A178738 n| := by
  unfold OMA.S_oeis_a334125.A178738
  set m := 2 * n - 1 with hmdef
  have hm0 : 0 < m := by omega
  have hmodd : m % 2 = 1 := by omega
  have hnm : n = (m + 1) / 2 := by omega
  set ζ := Complex.exp (2 * π * Complex.I / m)
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm0.ne'
  have s1 : ((m : ℂ) * (OMA.S_oeis_a334125.a n : ℂ)) = ∑ i ∈ range m, G n (ζ ^ i) := by
    unfold OMA.S_oeis_a334125.a
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
    have : ∀ S ∈ (OMA.S_oeis_a334125.oddSet n).powerset,
        (if S.sum id % m = 0 then (m : ℂ) * ((1 : ℕ) : ℂ) else 0) =
          ∑ i ∈ range m, ∏ j ∈ S, (ζ ^ i) ^ j := by
      intro S _
      rw [Nat.cast_one, mul_one]
      have hp : ∀ i, ∏ j ∈ S, (ζ ^ i) ^ j = (ζ ^ i) ^ (S.sum id) := fun i => by
        rw [prod_pow_eq_pow_sum]; rfl
      rw [sum_congr rfl (fun i _ => hp i), fourier hm0 hζ]
      simp only [Nat.dvd_iff_mod_eq_zero]
    rw [sum_congr rfl this, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Godd, prod_one_add]
  have s2 : ∑ i ∈ range m, G n (ζ ^ i) =
      ∑ k ∈ m.divisors, ∑ x ∈ primitiveRoots k ℂ, G n x := by
    rw [← sum_roots hm0 hζ (G n), sum_div_prim m hm0]
  have s3 : ∀ k ∈ m.divisors, ∑ x ∈ primitiveRoots k ℂ, G n x =
      (((2 : ℤ) ^ ((m / k + 1) / 2) * sg k * ArithmeticFunction.moebius k : ℤ) : ℂ) := by
    intro k hk
    have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
    have hk0 : 0 < k := Nat.pos_of_mem_divisors hk
    have hko : k % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hmodd) hkm)
    have hs : ∑ x ∈ primitiveRoots k ℂ, G ((m + 1) / 2) x =
        ∑ x ∈ primitiveRoots k ℂ, (2 ^ ((m / k + 1) / 2) *
          ((-1 : ℂ) ^ Nat.choose ((k + 1) / 2) 2)) * x ^ (((k + 1) / 2) * ((k - 1) / 2) ^ 2) :=
      sum_congr rfl (fun x hx => Gterm hmodd hkm ((mem_primitiveRoots hk0).1 hx))
    rw [hnm, hs, ← mul_sum, primsum k _ hk0 (cop k hko)]
    simp [sg]
  have total : ((m : ℂ) * (OMA.S_oeis_a334125.a n : ℂ)) =
      ((∑ k ∈ m.divisors, (2 : ℤ) ^ ((m / k + 1) / 2) * sg k * ArithmeticFunction.moebius k : ℤ) : ℂ) := by
    rw [s1, s2, Int.cast_sum]
    exact sum_congr rfl s3
  have totZ : ((m * OMA.S_oeis_a334125.a n : ℕ) : ℤ) =
      ∑ k ∈ m.divisors, (2 : ℤ) ^ ((m / k + 1) / 2) * sg k * ArithmeticFunction.moebius k := by
    exact_mod_cast total
  have hb : 2 * OMA.S_oeis_a334125.b m =
      sg m * ∑ k ∈ m.divisors, (2 : ℤ) ^ ((m / k + 1) / 2) * sg k * ArithmeticFunction.moebius k := by
    unfold OMA.S_oeis_a334125.b
    have : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m / d) : ℤ) *
          OMA.S_oeis_a334125.signedPow d =
        ∑ d ∈ m.divisors, (fun k => (ArithmeticFunction.moebius k : ℤ) *
          OMA.S_oeis_a334125.signedPow (m / k)) (m / d) := by
      refine sum_congr rfl fun d hd => ?_
      simp only
      rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0.ne']
    rw [this, Nat.sum_div_divisors m (fun k => (ArithmeticFunction.moebius k : ℤ) *
      OMA.S_oeis_a334125.signedPow (m / k)), mul_sum, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
    have hko : k % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hmodd) hkm)
    have hgm : m / k ∣ m := Nat.div_dvd_of_dvd hkm
    have hgo : (m / k) % 2 = 1 := Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 hmodd) hgm)
    have hsm : sg m = sg k * sg (m / k) := by
      rw [← sg_mul k (m / k) hko hgo, Nat.mul_div_cancel' hkm]
    have hsp : OMA.S_oeis_a334125.signedPow (m / k) = sg (m / k) * 2 ^ ((m / k - 1) / 2) := rfl
    have hp : (2 : ℤ) ^ ((m / k + 1) / 2) = 2 * 2 ^ ((m / k - 1) / 2) := by
      have e : ∀ g : ℕ, g % 2 = 1 → (g + 1) / 2 = (g - 1) / 2 + 1 := by
        intro g hg; omega
      rw [e _ hgo, pow_succ]; ring
    rw [hsp, hsm, hp]
    have := sg_sq k
    linear_combination (-(2 : ℤ) * 2 ^ ((m / k - 1) / 2) * sg (m / k) *
      (ArithmeticFunction.moebius k : ℤ)) * this
  have key : (2 * OMA.S_oeis_a334125.b m : ℤ) = sg m * (m * OMA.S_oeis_a334125.a n) := by
    rw [hb, ← totZ]; push_cast; ring
  have keyQ : (2 * (OMA.S_oeis_a334125.b m : ℚ)) = (sg m : ℚ) * (m * OMA.S_oeis_a334125.a n) := by
    exact_mod_cast key
  have habs : |(sg m : ℚ)| = 1 := by
    unfold sg; push_cast; simp
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm0
  rw [abs_div, abs_of_pos hmQ, mul_div_assoc', ← abs_two, ← abs_mul, keyQ, abs_mul,
    habs, one_mul, abs_of_nonneg (by positivity)]
  field_simp

end A334

theorem OMA.solution : type_of% @OMA.S_oeis_a334125.main := by
  intro n hn
  exact A334.mainthm n hn
