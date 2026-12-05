import OMAStatements.S_mo_447592

/-!
# MathOverflow 447592: `|Re((1/2 + i√7/2)^n)| → ∞`

Write `α = (1 + i√7)/2`, so `α² = α - 2`, and `L n = α^n + conj α^n = 2 Re(α^n)`, an integer.
The proof is Skolem's `p`-adic method at `p = 23`, done by hand in `ℤ[α]`:

* `α^22 = 1 + 23β` with `β = -25 + 67α`;
* by lifting, `α^(22·23^j·s) = 1 + 23^(j+1)(sβ + 23γ)`;
* `τ(α^m β)` (`τ = 2 Re`) is never divisible by `23`, a check of `22` residues;
* hence `L (m + 22·23^j·s) - L m = 23^(j+1)(s·τ(α^m β) + 23·(…)) ≠ 0` when `23 ∤ s`.

So `n ↦ (L n, n mod 22)` is injective, every value of `L` is taken at most `22` times, and
`|L n| → ∞`.
-/

namespace Mo447592

open QuadraticAlgebra

/-- The ring `ℤ[α]` with `α² = α - 2`. -/
abbrev K := QuadraticAlgebra ℤ (-2) 1

/-- The element `α`. -/
def al : K := ⟨0, 1⟩

/-- The element `β = (α^22 - 1)/23`. -/
def be : K := ⟨-25, 67⟩

/-- Twice the real part: `τ(x + yα) = 2x + y`. -/
def tau (z : K) : ℤ := 2 * z.re + z.im

theorem al_re : al.re = 0 := rfl

theorem al_im : al.im = 1 := rfl

theorem tau_add (x y : K) : tau (x + y) = tau x + tau y := by
  simp only [tau, re_add, im_add]; ring

theorem tau_sub (x y : K) : tau (x - y) = tau x - tau y := by
  simp only [tau, re_sub, im_sub]; ring

theorem tau_int_mul (n : ℤ) (x : K) : tau ((n : K) * x) = n * tau x := by
  simp only [tau, re_mul, im_mul, re_intCast, im_intCast, Int.cast_id]; ring

/-- The coordinates of `α^n`. -/
def pw : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (-2 * (pw n).2, (pw n).1 + (pw n).2)

theorem al_pow (n : ℕ) : al ^ n = ⟨(pw n).1, (pw n).2⟩ := by
  induction n with
  | zero => ext <;> simp [pw]
  | succ n ih =>
    rw [pow_succ, ih]
    ext
    · rw [re_mul, al_re, al_im]; simp [pw]
    · rw [im_mul, al_re, al_im]; simp [pw]

/-- Second-order binomial expansion. -/
theorem pow_expand (q y : K) (n : ℕ) :
    ∃ z : K, (1 + q * y) ^ n
      = 1 + (n : K) * q * y + ((n.choose 2 : ℕ) : K) * q ^ 2 * y ^ 2 + q ^ 3 * z := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + ((n.choose 2 : ℕ) : K) * y ^ 3 + q * y * z, ?_⟩
    have hc : (n + 1).choose 2 = n + n.choose 2 := by
      have h := Nat.choose_succ_succ' n 1
      rw [Nat.choose_one_right] at h
      exact h
    rw [pow_succ, hz, hc]
    push_cast
    ring

/-- One lifting step at `23`. -/
theorem lift23 (k : ℕ) (y : K) :
    ∃ z : K, (1 + (23 : K) ^ (k + 1) * y) ^ 23 = 1 + (23 : K) ^ (k + 2) * (y + 23 * z) := by
  obtain ⟨z, hz⟩ := pow_expand ((23 : K) ^ (k + 1)) y 23
  refine ⟨11 * 23 ^ k * y ^ 2 + 23 ^ (2 * k) * z, ?_⟩
  have hc : Nat.choose 23 2 = 253 := by decide
  rw [hz, hc]
  push_cast
  ring

theorem pw22 : pw 22 = (-574, 1541) := by decide

theorem al22 : al ^ 22 = 1 + 23 * be := by
  rw [al_pow, pw22]
  ext <;> simp [be]

theorem chain (j : ℕ) :
    ∃ g : K, al ^ (22 * 23 ^ j) = 1 + (23 : K) ^ (j + 1) * (be + 23 * g) := by
  induction j with
  | zero =>
    refine ⟨0, ?_⟩
    have h : (22 * 23 ^ 0 : ℕ) = 22 := by norm_num
    rw [h, al22]; ring
  | succ j ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨z, hz⟩ := lift23 j (be + 23 * g)
    refine ⟨g + z, ?_⟩
    have h : 22 * 23 ^ (j + 1) = (22 * 23 ^ j) * 23 := by ring
    rw [h, pow_mul, hg, hz]
    ring

theorem chain_mul (j s : ℕ) :
    ∃ g : K, al ^ (22 * 23 ^ j * s)
      = 1 + (23 : K) ^ (j + 1) * ((s : K) * be + 23 * g) := by
  obtain ⟨g, hg⟩ := chain j
  obtain ⟨z, hz⟩ := pow_expand ((23 : K) ^ (j + 1)) (be + 23 * g) s
  refine ⟨(s : K) * g + ((s.choose 2 : ℕ) : K) * 23 ^ j * (be + 23 * g) ^ 2
    + 23 ^ (2 * j + 1) * z, ?_⟩
  rw [pow_mul, hg, hz]
  ring

/-- The `22` residues: `τ(α^r β)` is not divisible by `23`. -/
theorem table (r : ℕ) (hr : r < 22) : ¬ (23 : ℤ) ∣ tau (al ^ r * be) := by
  have key : ∀ r < 22,
      (2 * ((pw r).1 * (-25) + (-2) * (pw r).2 * 67)
        + ((pw r).1 * 67 + (pw r).2 * (-25) + 1 * (pw r).2 * 67)) % 23 ≠ 0 := by
    decide
  intro hdiv
  rw [al_pow] at hdiv
  exact key r hr (Int.emod_eq_zero_of_dvd hdiv)

theorem table_all (m : ℕ) : ¬ (23 : ℤ) ∣ tau (al ^ m * be) := by
  intro h
  obtain ⟨z, hz⟩ := pow_expand (23 : K) be (m / 22)
  have h1 : al ^ m = (al ^ 22) ^ (m / 22) * al ^ (m % 22) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have e1 : al ^ m * be = al ^ (m % 22) * be + ((23 : ℤ) : K) *
      ((((m / 22 : ℕ) : K) * be + (((m / 22).choose 2 : ℕ) : K) * 23 * be ^ 2 + 23 ^ 2 * z)
        * (al ^ (m % 22) * be)) := by
    rw [h1, al22, hz]
    push_cast
    ring
  rw [e1, tau_add, tau_int_mul] at h
  exact table (m % 22) (Nat.mod_lt m (by norm_num)) ((dvd_add_left (dvd_mul_right 23 _)).mp h)

theorem no_repeat (m j s : ℕ) (hs : ¬ 23 ∣ s) :
    tau (al ^ (m + 22 * 23 ^ j * s)) ≠ tau (al ^ m) := by
  intro h
  obtain ⟨g, hg⟩ := chain_mul j s
  have e1 : al ^ (m + 22 * 23 ^ j * s) - al ^ m
      = ((23 ^ (j + 1) : ℤ) : K) *
        (((s : ℤ) : K) * (al ^ m * be) + ((23 : ℤ) : K) * (al ^ m * g)) := by
    rw [pow_add, hg]
    push_cast
    ring
  have e2 : tau (al ^ (m + 22 * 23 ^ j * s)) - tau (al ^ m)
      = 23 ^ (j + 1) * ((s : ℤ) * tau (al ^ m * be) + 23 * tau (al ^ m * g)) := by
    rw [← tau_sub, e1, tau_int_mul, tau_add, tau_int_mul, tau_int_mul]
  rw [h, sub_self] at e2
  have e3 : (s : ℤ) * tau (al ^ m * be) + 23 * tau (al ^ m * g) = 0 := by
    rcases mul_eq_zero.mp e2.symm with h0 | h0
    · exact absurd h0 (by positivity)
    · exact h0
  have d1 : (23 : ℤ) ∣ (s : ℤ) * tau (al ^ m * be) :=
    ⟨-tau (al ^ m * g), by linarith⟩
  have hp : Prime (23 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rcases hp.dvd_or_dvd d1 with h1 | h1
  · exact hs (by exact_mod_cast h1)
  · exact table_all m h1

theorem inj_class (m n : ℕ) (hmn : m < n) (hmod : 22 ∣ n - m) :
    tau (al ^ n) ≠ tau (al ^ m) := by
  obtain ⟨e, he⟩ := hmod
  have he0 : e ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨j, s, hs, hjs⟩ := Nat.exists_eq_pow_mul_and_not_dvd he0 23 (by norm_num)
  have hn : n = m + 22 * 23 ^ j * s := by
    rw [mul_assoc, ← hjs, ← he]
    omega
  rw [hn]
  exact no_repeat m j s hs

theorem alc_sq : ((1 : ℂ) / 2 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ) / 2) ^ 2
    = ((1 : ℂ) / 2 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ) / 2) - 2 := by
  have h7 : ((Real.sqrt 7 : ℝ) : ℂ) ^ 2 = 7 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination (Complex.I ^ 2 / 4) * h7 + (7 / 4 : ℂ) * Complex.I_sq

theorem alc_pow (c : ℂ) (hc : c ^ 2 = c - 2) (n : ℕ) :
    c ^ n = (((al ^ n).re : ℤ) : ℂ) + (((al ^ n).im : ℤ) : ℂ) * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hre : (al ^ (n + 1)).re = -2 * (al ^ n).im := by
      rw [pow_succ, re_mul, al_re, al_im]; ring
    have him : (al ^ (n + 1)).im = (al ^ n).re + (al ^ n).im := by
      rw [pow_succ, im_mul, al_re, al_im]; ring
    rw [hre, him, pow_succ, ih]
    push_cast
    linear_combination ((al ^ n).im : ℂ) * hc

theorem re_formula (n : ℕ) :
    (((1 : ℂ) / 2 + Complex.I * ((Real.sqrt 7 : ℝ) : ℂ) / 2) ^ n).re
      = (tau (al ^ n) : ℝ) / 2 := by
  rw [alc_pow _ alc_sq n]
  simp [tau]
  ring

end Mo447592

theorem OMA.solution : type_of% @OMA.S_mo_447592.main := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * |b|)
  have hfin : {n : ℕ | |Mo447592.tau (Mo447592.al ^ n)| ≤ (B : ℤ)}.Finite := by
    apply Set.Finite.of_finite_image
      (f := fun n : ℕ => (Mo447592.tau (Mo447592.al ^ n), n % 22))
    · apply Set.Finite.subset ((Finset.Icc (-(B : ℤ)) B ×ˢ Finset.range 22).finite_toSet)
      rintro ⟨x, r⟩ ⟨n, hn, hx⟩
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc,
        Finset.mem_range]
      exact ⟨abs_le.mp hn, Nat.mod_lt _ (by norm_num)⟩
    · intro m _ n _ hmn
      simp only [Prod.mk.injEq] at hmn
      obtain ⟨h1, h2⟩ := hmn
      rcases lt_trichotomy m n with h | h | h
      · exact absurd h1.symm (Mo447592.inj_class m n h (by omega))
      · exact h
      · exact absurd h1 (Mo447592.inj_class n m h (by omega))
  obtain ⟨M, hM⟩ := hfin.bddAbove
  rw [Filter.eventually_atTop]
  refine ⟨M + 1, fun n hn => ?_⟩
  have hnS : (B : ℤ) < |Mo447592.tau (Mo447592.al ^ n)| := by
    by_contra hcon
    have h := hM (not_lt.mp hcon)
    omega
  have h2 : (B : ℝ) < |(Mo447592.tau (Mo447592.al ^ n) : ℝ)| := by exact_mod_cast hnS
  rw [Mo447592.re_formula, abs_div, abs_two]
  have h3 := le_abs_self b
  linarith
