import OMAStatements.S_arxiv_2609_04980
import Mathlib

/-!
# Reduction of arxiv-2609.04980 (σ(n + h) = k σ(n) infinitely often) to Dickson's conjecture

Source: A. Fatehizadeh and F. Luca, On the divisibility relation σ(n) ∣ σ(n + h) and a generalized
Erdős–Sierpiński conjecture, arXiv:2609.04980, Conjecture 5.4. The target: for all `h, k ≥ 1` there
are infinitely many `n ≥ 1` with `σ(n + h) = k σ(n)`.

`H1` is Dickson's conjecture on simultaneous prime values of linear forms. `H2` is the target for
the pairs `(h, k)` that none of the four constructions below reaches. `main : H1 → H2 → target`.

Proved here with no hypothesis (each is an identity for prime values of explicit linear forms):

* `solution_regular`: the regular family of Section 3 of the paper. If `I(v) = k I(v + h)` (in the
  form `(v + h) σ(v) = k v σ(v + h)`), `v = g a`, `v + h = g b`, and `p = a L - 1`, `q = b L - 1`
  are primes with `p ∤ v + h`, `q ∤ v`, then `n = (v + h) p` has `n + h = v q` and
  `σ(n + h) = k σ(n)`.
* `solution_four_homogeneous`: if `I(a + h) = k I(a)`, then `n = a p₁ p₂`, `n + h = (a + h) q₁ q₂`
  with `p₁ + 1 = 2 (a + h)(a + 2h) s`, `p₂ + 1 = a (a + h) s`, `q₁ + 1 = 2 a (a + h) s`,
  `q₂ + 1 = a (a + 2h) s` gives `σ(n + h) = k σ(n)`.
* `solution_multiperfect`: if `σ(b) = k b`, then `n = p₁ p₂`, `n + h = b q₁ q₂` with
  `p₁ + 1 = (b + 1) u`, `p₂ + 1 = b w`, `q₁ + 1 = (b + 1) w`, `q₂ + 1 = u`, `u + b = b² w + h + 1`
  gives `σ(n + h) = k σ(n)`. For `b = 6`, `h = 1` this is the family of Theorem 5.1 of the paper
  (`paper_family`).
* `solution_even_shift`: `n = (6t + 9h + 5)(4t + 4h + 3)`, `n + h = (6t + 6h + 5)(4t + 6h + 3)`
  gives `σ(n + h) = σ(n)`.
* `sigma_scale`: a solution for `(h, k)` and `m` coprime to `n (n + h)` give the solution `m n`
  for `(m h, k)`. `mul_le_sigma_shift`: a solution has `k n ≤ σ(n + h)`. `small_solutions`: a
  table of first solutions.
* `exists_avoid`: `r` linear forms, none identically zero modulo a prime `p > r`, have a common
  argument where none is divisible by `p`. With `dickson_four` and `dickson_pred` this turns
  Dickson's conjecture into statements about the forms above.

Proved from `H1` alone:

* `infinite_of_even`: `k = 1` and every even `h` (Weingartner proved this from Schinzel's
  hypothesis H).
* `infinite_of_multiperfect`: every `k` and `h` such that some even `b` with `σ(b) = k b` is
  coprime to `h`, and `3 ∣ b` or `3 ∣ h` or `b ≡ 2 (mod 3)`. Examples: `k = 2` and every odd `h`
  that `21` does not divide (`b = 6` and `b = 28`, `infinite_two_of_odd`; the paper has `h = 1`);
  `k = 3`, `gcd(h, 30) = 1` (`b = 120`); `k = 4`, `gcd(h, 210) = 1` (`b = 30240`).
* `infinite_of_regular`: every `(h, k)` with some `v ≥ 1`, `I(v) = k I(v + h)`.
* `infinite_of_four_homogeneous`: every `(h, k)` with some `a ≥ 1`, `I(a + h) = k I(a)`.
-/

namespace OMA.R_arxiv_2609_04980_R1

open ArithmeticFunction

/-- Dickson's conjecture. Linear forms `a i * t + b i` with `a i ≥ 1` such that no prime divides
their product for every `t` are simultaneously prime for infinitely many `t`. -/
def H1 : Prop :=
  ∀ (r : ℕ) (a b : Fin r → ℕ), (∀ i, 1 ≤ a i) →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i, ¬ p ∣ a i * t + b i) →
    {t : ℕ | ∀ i, (a i * t + b i).Prime}.Infinite

/-- The target for the pairs `(h, k)` outside the four families: not (`k = 1` and `h` even), no
even `b` with `σ(b) = k b`, coprime to `h`, such that `3 ∣ b` or `3 ∣ h` or `b ≡ 2 (mod 3)`, and
no `v` with `I(v) = k I(v + h)` or `I(v + h) = k I(v)`. -/
def H2 : Prop :=
  ∀ h k : ℕ, 1 ≤ h → 1 ≤ k →
    ¬ (k = 1 ∧ 2 ∣ h) →
    (∀ b : ℕ, 1 ≤ b → 2 ∣ b → (3 ∣ b ∨ 3 ∣ h ∨ b % 3 = 2) →
      ArithmeticFunction.sigma 1 b = k * b → ¬ Nat.Coprime h b) →
    (∀ v : ℕ, 1 ≤ v →
      (v + h) * ArithmeticFunction.sigma 1 v ≠ k * (v * ArithmeticFunction.sigma 1 (v + h))) →
    (∀ a : ℕ, 1 ≤ a →
      a * ArithmeticFunction.sigma 1 (a + h) ≠ k * ((a + h) * ArithmeticFunction.sigma 1 a)) →
    {n : ℕ | 1 ≤ n ∧
      ArithmeticFunction.sigma 1 (n + h) = k * ArithmeticFunction.sigma 1 n}.Infinite

/-! ### The sum of divisors -/

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, hp.sum_divisors]

theorem sigma_mul_prime {a p : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) :
    sigma 1 (a * p) = sigma 1 a * (p + 1) := by
  have hc : Nat.Coprime a p := ((Nat.Prime.coprime_iff_not_dvd hp).2 ha).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime hp]

theorem sigma_mul_prime_mul_prime {a p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpa : ¬ p ∣ a) (hqa : ¬ q ∣ a) :
    sigma 1 (a * p * q) = sigma 1 a * (p + 1) * (q + 1) := by
  have hq' : ¬ q ∣ a * p := by
    intro hdiv
    rcases (Nat.Prime.dvd_mul hq).1 hdiv with h1 | h1
    · exact hqa h1
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).1 h1).symm
  rw [sigma_mul_prime hq hq', sigma_mul_prime hp hpa]

theorem sigma_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    sigma 1 (p * q) = (p + 1) * (q + 1) := by
  have hc : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime hp, sigma_prime hq]

theorem le_sigma (n : ℕ) : n ≤ sigma 1 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self n hn.ne')

/-- A solution forces `k n ≤ σ(n + h)`: the abundancy index of `n + h` is at least
`k n / (n + h)`. -/
theorem mul_le_sigma_shift {h k n : ℕ} (hs : sigma 1 (n + h) = k * sigma 1 n) :
    k * n ≤ sigma 1 (n + h) := by
  rw [hs]
  exact Nat.mul_le_mul_left k (le_sigma n)

/-- Scaling: a solution `n` for `(h, k)` gives the solution `m n` for `(m h, k)` when `m` is
coprime to `n` and to `n + h`. -/
theorem sigma_scale {h k m n : ℕ} (hmn : Nat.Coprime m n) (hmh : Nat.Coprime m (n + h))
    (hs : sigma 1 (n + h) = k * sigma 1 n) :
    sigma 1 (m * n + m * h) = k * sigma 1 (m * n) := by
  rw [← Nat.mul_add, isMultiplicative_sigma.map_mul_of_coprime hmh,
    isMultiplicative_sigma.map_mul_of_coprime hmn, hs]
  ring

/-- First solutions `n` of `σ(n + h) = k σ(n)` for small `(h, k)`. -/
theorem small_solutions :
    sigma 1 (14 + 1) = 1 * sigma 1 14 ∧ sigma 1 (5 + 1) = 2 * sigma 1 5 ∧
    sigma 1 (1 + 1) = 3 * sigma 1 1 ∧ sigma 1 (33 + 2) = 1 * sigma 1 33 ∧
    sigma 1 (118 + 2) = 2 * sigma 1 118 ∧ sigma 1 (382 + 3) = 1 * sigma 1 382 ∧
    sigma 1 (2 + 3) = 2 * sigma 1 2 ∧ sigma 1 (3 + 3) = 3 * sigma 1 3 ∧
    sigma 1 (51 + 4) = 1 * sigma 1 51 ∧ sigma 1 (3 + 4) = 2 * sigma 1 3 ∧
    sigma 1 (6 + 5) = 1 * sigma 1 6 ∧ sigma 1 (17 + 5) = 2 * sigma 1 17 ∧
    sigma 1 (5 + 5) = 3 * sigma 1 5 := by
  decide +kernel

/-! ### From a family of solutions to infinitely many solutions -/

theorem infinite_of_family {h k : ℕ} {S : Set ℕ} (hS : S.Infinite) (f : ℕ → ℕ)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → f x < f y)
    (hsol : ∀ t ∈ S, 1 ≤ f t ∧ sigma 1 (f t + h) = k * sigma 1 (f t)) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = k * sigma 1 n}.Infinite := by
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy (hmono x hx y hy hlt).ne
    · exact heq
    · exact absurd hxy (hmono y hy x hx hgt).ne'
  refine (hS.image hinj).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hsol t ht

/-! ### Dickson's conjecture: local conditions -/

theorem dvd_coeff_of_two_roots {p e f t1 t2 : ℕ} (hp : p.Prime) (h12 : t1 < t2) (h2 : t2 < p)
    (hd1 : p ∣ e * t1 + f) (hd2 : p ∣ e * t2 + f) : p ∣ e := by
  obtain ⟨d, rfl⟩ : ∃ d, t2 = t1 + (d + 1) := ⟨t2 - t1 - 1, by omega⟩
  have h3 : e * (t1 + (d + 1)) + f = (e * t1 + f) + e * (d + 1) := by ring
  rw [h3] at hd2
  have h4 : p ∣ e * (d + 1) := (Nat.dvd_add_right hd1).1 hd2
  rcases (Nat.Prime.dvd_mul hp).1 h4 with h5 | h5
  · exact h5
  · exfalso
    have h6 : p ≤ d + 1 := Nat.le_of_dvd (Nat.succ_pos d) h5
    omega

/-- `r` linear forms, none identically zero modulo the prime `p > r`, have a common argument at
which none of them is divisible by `p`. -/
theorem exists_avoid {r p : ℕ} (hp : p.Prime) (hr : r < p) (e f : Fin r → ℕ)
    (hnd : ∀ i, p ∣ e i → ¬ p ∣ f i) : ∃ t : ℕ, ∀ i, ¬ p ∣ e i * t + f i := by
  by_contra hcon
  push Not at hcon
  choose g hg using hcon
  have hcard : Fintype.card (Fin r) < Fintype.card (Fin p) := by simpa using hr
  obtain ⟨x, y, hxy, hgxy⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin p => g (t : ℕ)) hcard
  have hgxy' : g (x : ℕ) = g (y : ℕ) := hgxy
  have hx := hg (x : ℕ)
  have hy := hg (y : ℕ)
  rw [← hgxy'] at hy
  have hne : (x : ℕ) ≠ (y : ℕ) := fun hval => hxy (Fin.ext hval)
  have hdvd : p ∣ e (g (x : ℕ)) := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact dvd_coeff_of_two_roots hp hlt y.isLt hx hy
    · exact dvd_coeff_of_two_roots hp hlt x.isLt hy hx
  have hf : p ∣ f (g (x : ℕ)) := (Nat.dvd_add_right (Dvd.dvd.mul_right hdvd _)).1 hx
  exact hnd _ hdvd hf

theorem avoid_four {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {e1 f1 e2 f2 e3 f3 e4 f4 : ℕ}
    (n1 : p ∣ e1 → ¬ p ∣ f1) (n2 : p ∣ e2 → ¬ p ∣ f2) (n3 : p ∣ e3 → ¬ p ∣ f3)
    (n4 : p ∣ e4 → ¬ p ∣ f4) :
    ∃ t : ℕ, ¬ p ∣ e1 * t + f1 ∧ ¬ p ∣ e2 * t + f2 ∧ ¬ p ∣ e3 * t + f3 ∧ ¬ p ∣ e4 * t + f4 := by
  obtain ⟨t, ht⟩ := exists_avoid hp (show 4 < p by omega) ![e1, e2, e3, e4] ![f1, f2, f3, f4]
    (by intro i; fin_cases i <;> first | exact n1 | exact n2 | exact n3 | exact n4)
  exact ⟨t, ht 0, ht 1, ht 2, ht 3⟩

/-- Dickson's conjecture for four forms. -/
theorem dickson_four (hD : H1) {e1 f1 e2 f2 e3 f3 e4 f4 : ℕ}
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (hadm : ∀ p : ℕ, p.Prime → ∃ t : ℕ,
      ¬ p ∣ e1 * t + f1 ∧ ¬ p ∣ e2 * t + f2 ∧ ¬ p ∣ e3 * t + f3 ∧ ¬ p ∣ e4 * t + f4) :
    {t : ℕ | (e1 * t + f1).Prime ∧ (e2 * t + f2).Prime ∧ (e3 * t + f3).Prime ∧
      (e4 * t + f4).Prime}.Infinite := by
  have h := hD 4 ![e1, e2, e3, e4] ![f1, f2, f3, f4]
    (by intro i; fin_cases i <;> first | exact he1 | exact he2 | exact he3 | exact he4)
    (by
      intro p hp
      obtain ⟨t, h1, h2, h3, h4⟩ := hadm p hp
      refine ⟨t, fun i => ?_⟩
      fin_cases i <;> first | exact h1 | exact h2 | exact h3 | exact h4)
  refine h.mono ?_
  intro t ht
  exact ⟨ht 0, ht 1, ht 2, ht 3⟩

/-- Dickson's conjecture for the forms `E i * L - 1`: they have no local obstruction, since all
of them are `-1` modulo `p` at `L = p`. -/
theorem dickson_pred (hD : H1) {r : ℕ} (E : Fin r → ℕ) (hE : ∀ i, 1 ≤ E i) (N : ℕ) :
    {L : ℕ | N ≤ L ∧ ∀ i, (E i * L - 1).Prime}.Infinite := by
  have h1 : {t : ℕ | ∀ i, (E i * t + (E i - 1)).Prime}.Infinite := by
    refine hD r E (fun i => E i - 1) hE ?_
    intro p hp
    refine ⟨p - 1, fun i hdiv => ?_⟩
    have hdiv' : p ∣ E i * (p - 1) + (E i - 1) := hdiv
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hEi := hE i
    have key : E i * (p - 1) + (E i - 1) + 1 = E i * p := by
      obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      have h3 : E i * (q + 1) = E i * q + E i := by ring
      rw [hq, Nat.add_sub_cancel, h3]
      omega
    have h2 : p ∣ E i * (p - 1) + (E i - 1) + 1 := by
      rw [key]
      exact Dvd.intro_left _ rfl
    have h4 : p ∣ 1 := (Nat.dvd_add_right hdiv').1 h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h4)
  have h2 : ((fun t : ℕ => t + 1) '' {t : ℕ | ∀ i, (E i * t + (E i - 1)).Prime}).Infinite :=
    h1.image (fun a _ b _ hab => Nat.succ_injective hab)
  refine (h2.sdiff (Set.finite_Iio N)).mono ?_
  rintro _ ⟨⟨t, ht, rfl⟩, hN⟩
  refine ⟨?_, fun i => ?_⟩
  · simpa using hN
  · have hEi := hE i
    have h3 : E i * (t + 1) = E i * t + E i := by ring
    have h4 : E i * (t + 1) - 1 = E i * t + (E i - 1) := by omega
    rw [h4]
    exact ht i

theorem prime_not_dvd_of_succ_dvd {p m a : ℕ} (hp : p.Prime) (e : p + 1 = m) (ham : a ∣ m) :
    ¬ p ∣ a := by
  intro hd
  have h1 : p ∣ p + 1 := by
    rw [e]
    exact hd.trans ham
  have h2 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h1
  exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

/-! ### Family A: `k = 1`, even `h` -/

/-- `n = (6t + 9h + 5)(4t + 4h + 3)` and `n + h = (6t + 6h + 5)(4t + 6h + 3)` have the same sum
of divisors when the four factors are prime. -/
theorem solution_even_shift {h t : ℕ}
    (hP1 : (6 * t + (9 * h + 5)).Prime) (hP2 : (4 * t + (4 * h + 3)).Prime)
    (hQ1 : (6 * t + (6 * h + 5)).Prime) (hQ2 : (4 * t + (6 * h + 3)).Prime) :
    sigma 1 ((6 * t + (9 * h + 5)) * (4 * t + (4 * h + 3)) + h) =
      1 * sigma 1 ((6 * t + (9 * h + 5)) * (4 * t + (4 * h + 3))) := by
  have key : (6 * t + (9 * h + 5)) * (4 * t + (4 * h + 3)) + h =
      (6 * t + (6 * h + 5)) * (4 * t + (6 * h + 3)) := by ring
  rw [key, sigma_prime_mul_prime hQ1 hQ2 (by omega), sigma_prime_mul_prime hP1 hP2 (by omega)]
  ring

/-- Dickson's conjecture gives `σ(n + h) = σ(n)` infinitely often for every even `h`. -/
theorem infinite_of_even (hD : H1) {h : ℕ} (h2 : 2 ∣ h) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = 1 * sigma 1 n}.Infinite := by
  have hS := dickson_four hD (e1 := 6) (f1 := 9 * h + 5) (e2 := 4) (f2 := 4 * h + 3)
    (e3 := 6) (f3 := 6 * h + 5) (e4 := 4) (f4 := 6 * h + 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      intro p hp
      by_cases hp5 : 5 ≤ p
      · have n6 : ¬ p ∣ 6 := by
          intro hd
          have hle : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
          interval_cases p
          · omega
          · norm_num at hp
        have n4 : ¬ p ∣ 4 := by
          intro hd
          have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hd
          omega
        exact avoid_four hp hp5 (fun hd => absurd hd n6) (fun hd => absurd hd n4)
          (fun hd => absurd hd n6) (fun hd => absurd hd n4)
      · have hp2 := hp.two_le
        have hcases : p = 2 ∨ p = 3 := by
          interval_cases p
          · left; rfl
          · right; rfl
          · norm_num at hp
        rcases hcases with rfl | rfl
        · exact ⟨0, by omega, by omega, by omega, by omega⟩
        · by_cases h3 : h % 3 = 2
          · exact ⟨2, by omega, by omega, by omega, by omega⟩
          · exact ⟨1, by omega, by omega, by omega, by omega⟩)
  refine infinite_of_family hS (fun t => (6 * t + (9 * h + 5)) * (4 * t + (4 * h + 3))) ?_ ?_
  · intro x _ y _ hxy
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  · rintro t ⟨hP1, hP2, hQ1, hQ2⟩
    exact ⟨Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)),
      solution_even_shift hP1 hP2 hQ1 hQ2⟩

/-! ### Family R: the regular family, `I(v) = k I(v + h)` -/

/-- The regular family of the paper (Section 3): `n = (v + h) p` and `n + h = v q` with
`p = a L - 1`, `q = b L - 1`, `v = g a`, `v + h = g b`. -/
theorem solution_regular {h k v g a b L p q : ℕ} (hv1 : 1 ≤ v) (hva : v = g * a)
    (hvb : v + h = g * b) (hv : (v + h) * sigma 1 v = k * (v * sigma 1 (v + h)))
    (hp : p.Prime) (hq : q.Prime) (ep : p + 1 = a * L) (eq : q + 1 = b * L)
    (hpc : ¬ p ∣ v + h) (hqc : ¬ q ∣ v) :
    sigma 1 ((v + h) * p + h) = k * sigma 1 ((v + h) * p) := by
  have key : (v + h) * p + h = v * q := by
    have e1 : (p : ℤ) + 1 = a * L := by exact_mod_cast ep
    have e2 : (q : ℤ) + 1 = b * L := by exact_mod_cast eq
    have e3 : (v : ℤ) = g * a := by exact_mod_cast hva
    have e4 : (v : ℤ) + h = g * b := by exact_mod_cast hvb
    have e5 : ((v : ℤ) + h) * p + h = v * q := by
      linear_combination ((v : ℤ) + h) * e1 - v * e2 + L * a * e4 - L * b * e3
    exact_mod_cast e5
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with hg0 | hg0
    · rw [hg0, Nat.zero_mul] at hva
      omega
    · exact hg0
  have h5 : g * (b * sigma 1 v) = g * (k * (a * sigma 1 (v + h))) := by
    calc g * (b * sigma 1 v) = (g * b) * sigma 1 v := by ring
      _ = (v + h) * sigma 1 v := by rw [hvb]
      _ = k * (v * sigma 1 (v + h)) := hv
      _ = k * ((g * a) * sigma 1 (v + h)) := by rw [← hva]
      _ = g * (k * (a * sigma 1 (v + h))) := by ring
  have h6 : b * sigma 1 v = k * (a * sigma 1 (v + h)) := Nat.eq_of_mul_eq_mul_left hg h5
  rw [key, sigma_mul_prime hq hqc, sigma_mul_prime hp hpc, ep, eq]
  calc sigma 1 v * (b * L) = (b * sigma 1 v) * L := by ring
    _ = (k * (a * sigma 1 (v + h))) * L := by rw [h6]
    _ = k * (sigma 1 (v + h) * (a * L)) := by ring

/-- Dickson's conjecture gives infinitely many solutions for every `(h, k)` with a `v` such that
`I(v) = k I(v + h)`. -/
theorem infinite_of_regular (hD : H1) {h k v : ℕ} (hv1 : 1 ≤ v)
    (hv : (v + h) * sigma 1 v = k * (v * sigma 1 (v + h))) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = k * sigma 1 n}.Infinite := by
  have hS := dickson_pred hD ![v, v + h]
    (by intro i; fin_cases i <;> first | exact hv1 | exact (by omega : 1 ≤ v + h)) (h + 3)
  refine infinite_of_family hS (fun L => (v + h) * (v * L - 1)) ?_ ?_
  · rintro x ⟨hx, _⟩ y ⟨_, _⟩ hxy
    have h1 : v * x < v * y := Nat.mul_lt_mul_of_pos_left hxy (by omega)
    have h2 : 1 ≤ v * x := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  · rintro L ⟨hL, hpr⟩
    have hp : (v * L - 1).Prime := hpr 0
    have hq : ((v + h) * L - 1).Prime := hpr 1
    have h1 : 1 ≤ v * L := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have h2 : 1 ≤ (v + h) * L := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have h3 : v * (h + 3) ≤ v * L := Nat.mul_le_mul_left v hL
    have h4 : v * (h + 3) = v * h + 3 * v := by ring
    have h5 : h ≤ v * h := Nat.le_mul_of_pos_left h (by omega)
    have h6 : (v + h) * 3 ≤ (v + h) * L := Nat.mul_le_mul_left (v + h) (by omega)
    refine ⟨Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)), ?_⟩
    refine solution_regular (g := 1) (a := v) (b := v + h) (L := L) (q := (v + h) * L - 1)
      hv1 (by ring) (by ring) hv hp hq (by omega) (by omega) ?_ ?_
    · intro hd
      have h7 := Nat.le_of_dvd (by omega) hd
      omega
    · intro hd
      have h7 := Nat.le_of_dvd (by omega) hd
      omega

/-! ### Family S: four primes, `I(a + h) = k I(a)` -/

theorem solution_four_homogeneous {h k a s p1 p2 q1 q2 : ℕ}
    (ha : a * sigma 1 (a + h) = k * ((a + h) * sigma 1 a))
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (e1 : p1 + 1 = 2 * (a + h) * (a + 2 * h) * s) (e2 : p2 + 1 = a * (a + h) * s)
    (e3 : q1 + 1 = 2 * a * (a + h) * s) (e4 : q2 + 1 = a * (a + 2 * h) * s)
    (hne1 : p1 ≠ p2) (hne2 : q1 ≠ q2) (c1 : ¬ p1 ∣ a) (c2 : ¬ p2 ∣ a)
    (c3 : ¬ q1 ∣ a + h) (c4 : ¬ q2 ∣ a + h) :
    sigma 1 (a * p1 * p2 + h) = k * sigma 1 (a * p1 * p2) := by
  have key : a * p1 * p2 + h = (a + h) * q1 * q2 := by
    have E1 : (p1 : ℤ) + 1 = 2 * (a + h) * (a + 2 * h) * s := by exact_mod_cast e1
    have E2 : (p2 : ℤ) + 1 = a * (a + h) * s := by exact_mod_cast e2
    have E3 : (q1 : ℤ) + 1 = 2 * a * (a + h) * s := by exact_mod_cast e3
    have E4 : (q2 : ℤ) + 1 = a * (a + 2 * h) * s := by exact_mod_cast e4
    have E5 : (a : ℤ) * p1 * p2 + h = (a + h) * q1 * q2 := by
      linear_combination (a : ℤ) * p2 * E1 + a * (2 * (a + h) * (a + 2 * h) * s - 1) * E2
        - (a + h) * q2 * E3 - (a + h) * (2 * a * (a + h) * s - 1) * E4
    exact_mod_cast E5
  rw [key, sigma_mul_prime_mul_prime hq1 hq2 hne2 c3 c4,
    sigma_mul_prime_mul_prime hp1 hp2 hne1 c1 c2, e1, e2, e3, e4]
  calc sigma 1 (a + h) * (2 * a * (a + h) * s) * (a * (a + 2 * h) * s)
      = (a * sigma 1 (a + h)) * (2 * a * (a + h) * (a + 2 * h) * s * s) := by ring
    _ = (k * ((a + h) * sigma 1 a)) * (2 * a * (a + h) * (a + 2 * h) * s * s) := by rw [ha]
    _ = k * (sigma 1 a * (2 * (a + h) * (a + 2 * h) * s) * (a * (a + h) * s)) := by ring

/-- Dickson's conjecture gives infinitely many solutions for every `(h, k)` with an `a` such that
`I(a + h) = k I(a)`. -/
theorem infinite_of_four_homogeneous (hD : H1) {h k a : ℕ} (hh : 1 ≤ h) (ha1 : 1 ≤ a)
    (ha : a * sigma 1 (a + h) = k * ((a + h) * sigma 1 a)) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = k * sigma 1 n}.Infinite := by
  have hE1 : 1 ≤ 2 * (a + h) * (a + 2 * h) :=
    Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hE2 : 1 ≤ a * (a + h) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hE3 : 1 ≤ 2 * a * (a + h) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hE4 : 1 ≤ a * (a + 2 * h) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
  have hlt12 : a * (a + h) < 2 * (a + h) * (a + 2 * h) := by
    nlinarith [Nat.mul_pos (show 0 < a + h by omega) (show 0 < a + 4 * h by omega)]
  have hlt43 : a * (a + 2 * h) < 2 * a * (a + h) := by
    nlinarith [Nat.mul_pos (show 0 < a by omega) (show 0 < a by omega)]
  have hS := dickson_pred hD
    ![2 * (a + h) * (a + 2 * h), a * (a + h), 2 * a * (a + h), a * (a + 2 * h)]
    (by intro i; fin_cases i <;> first | exact hE1 | exact hE2 | exact hE3 | exact hE4) 2
  refine infinite_of_family hS
    (fun s => a * (2 * (a + h) * (a + 2 * h) * s - 1) * (a * (a + h) * s - 1)) ?_ ?_
  · rintro x ⟨hx, _⟩ y ⟨_, _⟩ hxy
    have h1 : 2 * (a + h) * (a + 2 * h) * x < 2 * (a + h) * (a + 2 * h) * y :=
      Nat.mul_lt_mul_of_pos_left hxy (by omega)
    have h2 : 1 ≤ 2 * (a + h) * (a + 2 * h) * x :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    have h3 : a * (a + h) * x < a * (a + h) * y := Nat.mul_lt_mul_of_pos_left hxy (by omega)
    have h4 : 1 ≤ a * (a + h) * x := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    exact Nat.mul_lt_mul'' (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by omega)
  · rintro s ⟨hs, hpr⟩
    have hp1 : (2 * (a + h) * (a + 2 * h) * s - 1).Prime := hpr 0
    have hp2 : (a * (a + h) * s - 1).Prime := hpr 1
    have hq1 : (2 * a * (a + h) * s - 1).Prime := hpr 2
    have hq2 : (a * (a + 2 * h) * s - 1).Prime := hpr 3
    have hs0 : 0 < s := by omega
    have g1 : 1 ≤ 2 * (a + h) * (a + 2 * h) * s :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) hs0)
    have g2 : 1 ≤ a * (a + h) * s := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hs0)
    have g3 : 1 ≤ 2 * a * (a + h) * s := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hs0)
    have g4 : 1 ≤ a * (a + 2 * h) * s := Nat.succ_le_of_lt (Nat.mul_pos (by omega) hs0)
    have m12 : a * (a + h) * s < 2 * (a + h) * (a + 2 * h) * s :=
      Nat.mul_lt_mul_of_pos_right hlt12 hs0
    have m43 : a * (a + 2 * h) * s < 2 * a * (a + h) * s :=
      Nat.mul_lt_mul_of_pos_right hlt43 hs0
    have e1 : 2 * (a + h) * (a + 2 * h) * s - 1 + 1 = 2 * (a + h) * (a + 2 * h) * s := by omega
    have e2 : a * (a + h) * s - 1 + 1 = a * (a + h) * s := by omega
    have e3 : 2 * a * (a + h) * s - 1 + 1 = 2 * a * (a + h) * s := by omega
    have e4 : a * (a + 2 * h) * s - 1 + 1 = a * (a + 2 * h) * s := by omega
    refine ⟨Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (by omega) hp1.pos) hp2.pos), ?_⟩
    refine solution_four_homogeneous ha hp1 hp2 hq1 hq2 e1 e2 e3 e4 (by omega) (by omega)
      ?_ ?_ ?_ ?_
    · intro hd
      have h7 := Nat.le_of_dvd (by omega) hd
      have h8 : 2 * (a + h) * (a + 2 * h) ≤ 2 * (a + h) * (a + 2 * h) * s :=
        Nat.le_mul_of_pos_right _ hs0
      have h9 : a + 2 * h ≤ 2 * (a + h) * (a + 2 * h) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact prime_not_dvd_of_succ_dvd hp2 e2 ⟨(a + h) * s, by ring⟩
    · exact prime_not_dvd_of_succ_dvd hq1 e3 ⟨2 * a * s, by ring⟩
    · intro hd
      have h7 := Nat.le_of_dvd (by omega) hd
      have h8 : a * (a + 2 * h) * 2 ≤ a * (a + 2 * h) * s := Nat.mul_le_mul_left _ hs
      have h9 : a + 2 * h ≤ a * (a + 2 * h) := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-! ### Family B: a multiperfect number `b` with `σ(b) = k b` -/

/-- If `σ(b) = k b`, then `n = p₁ p₂` and `n + h = b q₁ q₂` with `p₁ + 1 = (b + 1) u`,
`p₂ + 1 = b w`, `q₁ + 1 = (b + 1) w`, `q₂ + 1 = u`, `u + b = b² w + h + 1` satisfy
`σ(n + h) = k σ(n)`. -/
theorem solution_multiperfect {h k b u w p1 p2 q1 q2 : ℕ}
    (hb : sigma 1 b = k * b) (hu : u + b = b ^ 2 * w + h + 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hq1 : q1.Prime) (hq2 : q2.Prime)
    (e1 : p1 + 1 = (b + 1) * u) (e2 : p2 + 1 = b * w) (e3 : q1 + 1 = (b + 1) * w)
    (e4 : q2 + 1 = u) (hne1 : p1 ≠ p2) (hne2 : q1 ≠ q2) (c1 : ¬ q1 ∣ b) (c2 : ¬ q2 ∣ b) :
    sigma 1 (p1 * p2 + h) = k * sigma 1 (p1 * p2) := by
  have key : p1 * p2 + h = b * q1 * q2 := by
    have E1 : (p1 : ℤ) + 1 = (b + 1) * u := by exact_mod_cast e1
    have E2 : (p2 : ℤ) + 1 = b * w := by exact_mod_cast e2
    have E3 : (q1 : ℤ) + 1 = (b + 1) * w := by exact_mod_cast e3
    have E4 : (q2 : ℤ) + 1 = u := by exact_mod_cast e4
    have E5 : (u : ℤ) + b = b ^ 2 * w + h + 1 := by exact_mod_cast hu
    have E6 : (p1 : ℤ) * p2 + h = b * q1 * q2 := by
      linear_combination (p2 : ℤ) * E1 + ((b + 1) * u - 1) * E2 - b * q2 * E3
        - b * ((b + 1) * w - 1) * E4 - E5
    exact_mod_cast E6
  rw [key, sigma_mul_prime_mul_prime hq1 hq2 hne2 c1 c2, sigma_prime_mul_prime hp1 hp2 hne1,
    hb, e1, e2, e3, e4]
  ring

/-- The family of Theorem 5.1 of the paper: `n = (252t + 223)(6t + 5)`,
`n + 1 = 6 (7t + 6)(36t + 31)`. -/
theorem paper_family {t : ℕ} (h1 : (252 * t + 223).Prime) (h2 : (6 * t + 5).Prime)
    (h3 : (7 * t + 6).Prime) (h4 : (36 * t + 31).Prime) :
    sigma 1 ((252 * t + 223) * (6 * t + 5) + 1) =
      2 * sigma 1 ((252 * t + 223) * (6 * t + 5)) := by
  refine solution_multiperfect (b := 6) (u := 36 * t + 32) (w := t + 1) (q1 := 7 * t + 6)
    (q2 := 36 * t + 31) (by decide) (by ring) h1 h2 h3 h4 (by ring) (by ring) (by ring)
    (by ring) (by omega) (by omega) ?_ ?_
  · intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    have ht : t = 0 := by omega
    subst ht
    norm_num at h3
  · intro hd
    have hle := Nat.le_of_dvd (by norm_num) hd
    omega

/-- Dickson's conjecture gives infinitely many solutions of `σ(n + h) = k σ(n)` whenever some
even `b` with `σ(b) = k b` is coprime to `h` and `3 ∣ b` or `3 ∣ h` or `b ≡ 2 (mod 3)`. The
condition at `3` is what the four forms need: for `b ≡ 1 (mod 3)` and `3 ∤ h` one of them is
divisible by `3` at every argument. -/
theorem infinite_of_multiperfect (hD : H1) {h k b : ℕ} (hh : 1 ≤ h) (hb1 : 1 ≤ b) (h2b : 2 ∣ b)
    (h3 : 3 ∣ b ∨ 3 ∣ h ∨ b % 3 = 2) (hb : sigma 1 b = k * b) (hcop : Nat.Coprime h b) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = k * sigma 1 n}.Infinite := by
  have hb2 : 2 ≤ b := Nat.le_of_dvd hb1 h2b
  have hpow2 : 0 < b ^ 2 := pow_pos (by omega) 2
  have hpow3 : 0 < b ^ 3 := pow_pos (by omega) 3
  have hle3 : b ≤ b ^ 3 := Nat.le_self_pow (by norm_num) b
  obtain ⟨d, hdd⟩ : ∃ d, b ^ 2 = d + 1 := ⟨b ^ 2 - 1, by omega⟩
  obtain ⟨c, hcc⟩ : ∃ c, b ^ 3 = c + b := ⟨b ^ 3 - b, by omega⟩
  have hsq : (b + 1) * b = b ^ 2 + b := by ring
  -- divisors of `b` divide `c`, and no prime divisor of `b` divides `h` or `d`
  have dvd_c : ∀ q : ℕ, q ∣ b → q ∣ c := by
    intro q hq
    have h1 : q ∣ b + c := by
      rw [Nat.add_comm, ← hcc]
      exact dvd_pow hq (by norm_num)
    exact (Nat.dvd_add_right hq).1 h1
  have ndvd_h : ∀ p : ℕ, p.Prime → p ∣ b → ¬ p ∣ h := by
    intro p hp hpb hph
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop hph hpb)
  have ndvd_d : ∀ p : ℕ, p.Prime → p ∣ b → ¬ p ∣ d := by
    intro p hp hpb hpd
    have h1 : p ∣ d + 1 := by
      rw [← hdd]
      exact dvd_pow hpb (by norm_num)
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hpd).1 h1))
  have he1 : 1 ≤ (b + 1) * b ^ 3 := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos b) hpow3)
  have he3 : 1 ≤ (b + 1) * b := Nat.succ_le_of_lt (Nat.mul_pos (Nat.succ_pos b) (by omega))
  have hS := dickson_four hD (e1 := (b + 1) * b ^ 3) (f1 := (b + 1) * (c + h) + b)
    (e2 := b ^ 2) (f2 := d) (e3 := (b + 1) * b) (f3 := d + b) (e4 := b ^ 3) (f4 := c + h)
    he1 hpow2 he3 hpow3 (by
      intro p hp
      by_cases hpb : p ∣ b
      · have hpc := dvd_c p hpb
        refine ⟨0, ?_, ?_, ?_, ?_⟩
        · intro hdiv
          rw [Nat.mul_zero, Nat.zero_add] at hdiv
          have e : (b + 1) * (c + h) + b = (b * (c + h) + c + b) + h := by ring
          rw [e] at hdiv
          have h1 : p ∣ b * (c + h) + c + b := dvd_add (dvd_add (hpb.mul_right _) hpc) hpb
          exact ndvd_h p hp hpb ((Nat.dvd_add_right h1).1 hdiv)
        · intro hdiv
          rw [Nat.mul_zero, Nat.zero_add] at hdiv
          exact ndvd_d p hp hpb hdiv
        · intro hdiv
          rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm] at hdiv
          exact ndvd_d p hp hpb ((Nat.dvd_add_right hpb).1 hdiv)
        · intro hdiv
          rw [Nat.mul_zero, Nat.zero_add] at hdiv
          exact ndvd_h p hp hpb ((Nat.dvd_add_right hpc).1 hdiv)
      · by_cases hp5 : 5 ≤ p
        · refine avoid_four hp hp5 ?_ ?_ ?_ ?_
          · intro hdv hdiv
            rcases (Nat.Prime.dvd_mul hp).1 hdv with h1 | h1
            · exact hpb ((Nat.dvd_add_right (h1.mul_right (c + h))).1 hdiv)
            · exact hpb (hp.dvd_of_dvd_pow h1)
          · intro hdv _
            exact hpb (hp.dvd_of_dvd_pow hdv)
          · intro hdv hdiv
            rcases (Nat.Prime.dvd_mul hp).1 hdv with h1 | h1
            · have e : (d + b) + 1 = (b + 1) * b := by omega
              have h2 : p ∣ (d + b) + 1 := by
                rw [e]
                exact h1.mul_right b
              exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right hdiv).1 h2))
            · exact hpb h1
          · intro hdv _
            exact hpb (hp.dvd_of_dvd_pow hdv)
        · have hp2 := hp.two_le
          have hcases : p = 2 ∨ p = 3 := by
            interval_cases p
            · left; rfl
            · right; rfl
            · norm_num at hp
          rcases hcases with rfl | rfl
          · exact absurd h2b hpb
          · have hb3 : b % 3 = 1 ∨ b % 3 = 2 := by omega
            rcases hb3 with hb3 | hb3
            · have h3h : 3 ∣ h := by
                rcases h3 with h3 | h3 | h3
                · exact absurd h3 hpb
                · exact h3
                · omega
              have r2 : b ^ 2 % 3 = 1 := by simp [Nat.pow_mod, hb3]
              have r3 : b ^ 3 % 3 = 1 := by simp [Nat.pow_mod, hb3]
              have rE1 : (b + 1) * b ^ 3 % 3 = 2 := by
                simp [Nat.mul_mod, Nat.add_mod, Nat.pow_mod, hb3]
              have rE3 : (b + 1) * b % 3 = 2 := by simp [Nat.mul_mod, Nat.add_mod, hb3]
              have rX : 3 ∣ (b + 1) * (c + h) := Dvd.dvd.mul_left (by omega) _
              exact ⟨2, by omega, by omega, by omega, by omega⟩
            · have r2 : b ^ 2 % 3 = 1 := by simp [Nat.pow_mod, hb3]
              have r3 : b ^ 3 % 3 = 2 := by simp [Nat.pow_mod, hb3]
              have rE1 : 3 ∣ (b + 1) * b ^ 3 := Dvd.dvd.mul_right (by omega) _
              have rE3 : 3 ∣ (b + 1) * b := Dvd.dvd.mul_right (by omega) _
              have rX : 3 ∣ (b + 1) * (c + h) := Dvd.dvd.mul_right (by omega) _
              by_cases hh3 : h % 3 = 1
              · exact ⟨2, by omega, by omega, by omega, by omega⟩
              · exact ⟨1, by omega, by omega, by omega, by omega⟩)
  refine infinite_of_family hS
    (fun t => ((b + 1) * b ^ 3 * t + ((b + 1) * (c + h) + b)) * (b ^ 2 * t + d)) ?_ ?_
  · intro x _ y _ hxy
    have h1 : (b + 1) * b ^ 3 * x < (b + 1) * b ^ 3 * y :=
      Nat.mul_lt_mul_of_pos_left hxy (by omega)
    have h2 : b ^ 2 * x < b ^ 2 * y := Nat.mul_lt_mul_of_pos_left hxy hpow2
    exact Nat.mul_lt_mul'' (by omega) (by omega)
  · rintro t ⟨hP1, hP2, hQ1, hQ2⟩
    refine ⟨Nat.succ_le_of_lt (Nat.mul_pos hP1.pos hP2.pos), ?_⟩
    have a1 : b ^ 2 ≤ b ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a2 : b ^ 2 * t ≤ b ^ 3 * t := Nat.mul_le_mul_right t a1
    have a3 : b ^ 3 * t ≤ (b + 1) * b ^ 3 * t := by
      rw [Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    have a4 : c + h ≤ (b + 1) * (c + h) := Nat.le_mul_of_pos_left _ (Nat.succ_pos b)
    have h21 : 2 * b ≤ b * b := Nat.mul_le_mul_right b hb2
    have h22 : 2 * (b * b) ≤ b * (b * b) := Nat.mul_le_mul_right (b * b) hb2
    have a5 : (b + 1) * b + b ≤ b ^ 3 := by nlinarith [h21, h22]
    have a6 : (b + 1) * b * t ≤ b ^ 3 * t := Nat.mul_le_mul_right t (by omega)
    have w1 : b ^ 2 * (b * (t + 1)) = b ^ 3 * t + b ^ 3 := by ring
    have w2 : b * (b * (t + 1)) = b ^ 2 * t + b ^ 2 := by ring
    have w3 : (b + 1) * (b * (t + 1)) = (b + 1) * b * t + (b ^ 2 + b) := by ring
    have e3 : (b + 1) * b * t + (d + b) + 1 = (b + 1) * (b * (t + 1)) := by omega
    refine solution_multiperfect (u := b ^ 3 * t + (c + h) + 1) (w := b * (t + 1)) hb
      (by omega) hP1 hP2 hQ1 hQ2 (by ring) (by omega) e3 rfl (by omega) (by omega) ?_ ?_
    · exact prime_not_dvd_of_succ_dvd hQ1 e3 ⟨(b + 1) * (t + 1), by ring⟩
    · intro hdiv
      have h1 : b ^ 3 * t + (c + h) ∣ b ^ 3 * t + c :=
        dvd_add ((dvd_pow hdiv (by norm_num)).mul_right t) (dvd_c _ hdiv)
      have h2 : b ^ 3 * t + (c + h) ∣ (b ^ 3 * t + c) + h := by
        rw [Nat.add_assoc]
      have h3 : b ^ 3 * t + (c + h) ∣ h := (Nat.dvd_add_right h1).1 h2
      exact hQ2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h3 hdiv)

/-- `k = 2`: every `h` coprime to `6` (the perfect number `6`). -/
theorem infinite_two_of_coprime_six (hD : H1) {h : ℕ} (hh : 1 ≤ h) (hc : Nat.Coprime h 6) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = 2 * sigma 1 n}.Infinite :=
  infinite_of_multiperfect hD hh (by norm_num) (by norm_num) (Or.inl (by norm_num)) (by decide) hc

/-- `k = 3`: every `h` coprime to `30` (the triperfect number `120`). -/
theorem infinite_three_of_coprime (hD : H1) {h : ℕ} (hh : 1 ≤ h) (hc : Nat.Coprime h 120) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = 3 * sigma 1 n}.Infinite :=
  infinite_of_multiperfect hD hh (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by decide +kernel) hc

/-- `k = 4`: every `h` coprime to `210` (the 4-perfect number `30240`). -/
theorem infinite_four_of_coprime (hD : H1) {h : ℕ} (hh : 1 ≤ h) (hc : Nat.Coprime h 30240) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = 4 * sigma 1 n}.Infinite :=
  infinite_of_multiperfect hD hh (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (by decide +kernel) hc

/-- `k = 2`: every odd `h` that `21` does not divide (the perfect numbers `6` and `28`). -/
theorem infinite_two_of_odd (hD : H1) {h : ℕ} (hh : 1 ≤ h) (h2 : ¬ 2 ∣ h) (h21 : ¬ 21 ∣ h) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + h) = 2 * sigma 1 n}.Infinite := by
  have c2 : Nat.Coprime h 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 h2).symm
  by_cases h3 : 3 ∣ h
  · have h7 : ¬ 7 ∣ h := by omega
    have c7 : Nat.Coprime h 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 7)).2 h7).symm
    have c28 : Nat.Coprime h (2 ^ 2 * 7) :=
      Nat.Coprime.mul_right (Nat.Coprime.pow_right 2 c2) c7
    exact infinite_of_multiperfect hD (b := 28) hh (by norm_num) (by norm_num)
      (Or.inr (Or.inl h3)) (by decide) c28
  · have c3 : Nat.Coprime h 3 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3).symm
    exact infinite_two_of_coprime_six hD hh (Nat.Coprime.mul_right c2 c3)

/-- `σ(n + 1) = 2 σ(n)` infinitely often, from Dickson's conjecture (Theorem 5.1 (i) of the
paper, there from Schinzel's hypothesis H). -/
theorem infinite_shift_one_mul_two (hD : H1) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + 1) = 2 * sigma 1 n}.Infinite :=
  infinite_two_of_coprime_six hD le_rfl (by decide)

/-- `σ(n + 22) = σ(n)` and `σ(n + 5) = 2 σ(n)` from the abundancy pairs `(6, 28)` and `(1, 6)`. -/
theorem infinite_examples (hD : H1) :
    {n : ℕ | 1 ≤ n ∧ sigma 1 (n + 22) = 1 * sigma 1 n}.Infinite ∧
      {n : ℕ | 1 ≤ n ∧ sigma 1 (n + 5) = 2 * sigma 1 n}.Infinite :=
  ⟨infinite_of_regular hD (v := 6) (by norm_num) (by decide),
    infinite_of_four_homogeneous hD (a := 1) (by norm_num) (by norm_num) (by decide)⟩

/-! ### The reduction -/

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2609_04980.main := by
  intro hD hE h k hh hk
  by_cases c1 : k = 1 ∧ 2 ∣ h
  · obtain ⟨rfl, h2⟩ := c1
    exact infinite_of_even hD h2
  by_cases c2 : ∃ b : ℕ, 1 ≤ b ∧ 2 ∣ b ∧ (3 ∣ b ∨ 3 ∣ h ∨ b % 3 = 2) ∧ sigma 1 b = k * b ∧
      Nat.Coprime h b
  · obtain ⟨b, hb1, h2b, h3, hb, hc⟩ := c2
    exact infinite_of_multiperfect hD hh hb1 h2b h3 hb hc
  by_cases c3 : ∃ v : ℕ, 1 ≤ v ∧ (v + h) * sigma 1 v = k * (v * sigma 1 (v + h))
  · obtain ⟨v, hv1, hv⟩ := c3
    exact infinite_of_regular hD hv1 hv
  by_cases c4 : ∃ a : ℕ, 1 ≤ a ∧ a * sigma 1 (a + h) = k * ((a + h) * sigma 1 a)
  · obtain ⟨a, ha1, ha⟩ := c4
    exact infinite_of_four_homogeneous hD hh ha1 ha
  exact hE h k hh hk c1 (fun b hb1 h2b h3 hb hc => c2 ⟨b, hb1, h2b, h3, hb, hc⟩)
    (fun v hv1 hv => c3 ⟨v, hv1, hv⟩) (fun a ha1 ha => c4 ⟨a, ha1, ha⟩)

end OMA.R_arxiv_2609_04980_R1
