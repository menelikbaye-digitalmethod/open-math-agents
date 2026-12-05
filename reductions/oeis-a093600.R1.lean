import OMAStatements.S_oeis_a093600

/-!
# A093600: Ordowski's conjecture holds for every exponent `e ≤ 3`, and for `e ≥ 4` it is a
divisibility statement about one further numerator

Source: https://oeis.org/A093600

For `n ≥ 1` let `S1(n) = Sum 1/k` and `S2(n) = Sum 1/k^2`, both over `1 ≤ k ≤ n` with
`gcd(k, n) = 1`, and let `a(n)`, `b(n)` be their numerators. Ordowski conjectured:

* (i) if `n^e` divides `a(n)` for some `e > 0`, then `n^(e-1)` divides `b(n)`;
* (ii) for odd `n`, `n^e` divides `a(n)` if and only if `n^(e-1)` divides `b(n)`.

For a prime `n = p ≥ 5` and `e = 2` this is Wolstenholme's theorem together with its companion for
`Sum 1/k^2`, and for `e = 3` it is the classical description of Wolstenholme primes.

## What is proved here

* **Reflection.** For `n ≥ 3` the map `k ↦ n - k` is an involution without fixed points on the
  residues coprime to `n`, so every sum over them is a sum over the coprime `k < n/2` of
  `f(k) + f(n - k)` (`sum_reflect`).
* **Exact identity.** With `V(n) = Sum 1/(k (n - k))^2` over the coprime `k < n/2`,

  `2 * S1(n) + n * S2(n) = n^3 * V(n)`   (`identity`),

  because `2 (1/k + 1/(n-k)) + n (1/k^2 + 1/(n-k)^2) = n (1/k + 1/(n-k))^2 = n^3 / (k (n-k))^2`.
* **Numerators.** `S1`, `S2`, `V` have denominators prime to `n`. For such a rational `q`,
  `n^j` divides the numerator of `q` if and only if `q = n^j * r` with the denominator of `r`
  prime to `n` (`dvd_num_mul`, `exists_of_dvd_num`).
* **All exponents `e ≤ 3`, all `n`.** Both parts of the conjecture hold for `e = 1, 2, 3` and every
  `n ≥ 1` (`low_forward`, `low_backward`). In particular `n` divides `a(n)` for every odd `n`,
  `n^2 | a(n)` if and only if `n | b(n)`, and `n^3 | a(n)` if and only if `n^2 | b(n)` (odd `n`): the
  Wolstenholme pattern for arbitrary moduli.
* **Exponents `e ≥ 4`.** Let `c(n)` be the numerator of `V(n)`. If `n^e | a(n)`, then
  `n^(e-1) | b(n)` if and only if `n^(e-3) | c(n)` (`high_forward`, `high_forward_conv`). If `n` is
  odd and `n^(e-1) | b(n)`, then `n^e | a(n)` if and only if `n^(e-3) | c(n)` (`high_backward`,
  `high_backward_conv`).

So the conjecture is equivalent to the two hypotheses below, both about `c(n)`:

* `H1`: for `n ≥ 3` and `e ≥ 4`, `n^e | a(n)` implies `n^(e-3) | c(n)`;
* `H2`: for odd `n ≥ 3` and `e ≥ 4`, `n^(e-1) | b(n)` implies `n^(e-3) | c(n)`.

The reduction loses nothing: the conjecture implies both hypotheses (`sharp`).
-/

namespace OMA.R_oeis_a093600_R1

def H1 : Prop :=
  ∀ n e : ℕ, 3 ≤ n → 4 ≤ e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →
    (n : ℤ) ^ (e - 3) ∣
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

def H2 : Prop :=
  ∀ n e : ℕ, 3 ≤ n → Odd n → 4 ≤ e → (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n →
    (n : ℤ) ^ (e - 3) ∣
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

/-! ### Rationals whose denominator is prime to `n` -/

theorem cop_add {n : ℕ} {q r : ℚ} (hq : Nat.Coprime q.den n) (hr : Nat.Coprime r.den n) :
    Nat.Coprime (q + r).den n :=
  Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd q r) (Nat.Coprime.mul_left hq hr)

theorem cop_sub {n : ℕ} {q r : ℚ} (hq : Nat.Coprime q.den n) (hr : Nat.Coprime r.den n) :
    Nat.Coprime (q - r).den n :=
  Nat.Coprime.coprime_dvd_left (Rat.sub_den_dvd q r) (Nat.Coprime.mul_left hq hr)

theorem cop_mul {n : ℕ} {q r : ℚ} (hq : Nat.Coprime q.den n) (hr : Nat.Coprime r.den n) :
    Nat.Coprime (q * r).den n :=
  Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd q r) (Nat.Coprime.mul_left hq hr)

theorem cop_int (n : ℕ) (t : ℤ) : Nat.Coprime (t : ℚ).den n := by
  rw [Rat.den_intCast]
  exact Nat.coprime_one_left n

theorem cop_nat (n m : ℕ) : Nat.Coprime (m : ℚ).den n := by
  rw [Rat.den_natCast]
  exact Nat.coprime_one_left n

theorem cop_two (n : ℕ) : Nat.Coprime (2 : ℚ).den n := by
  simp

theorem cop_pow (n j : ℕ) : Nat.Coprime ((n : ℚ) ^ j).den n := by
  have h := cop_nat n (n ^ j)
  rwa [Nat.cast_pow] at h

theorem cop_one_div {n m : ℕ} (hm : Nat.Coprime m n) : Nat.Coprime ((1 : ℚ) / (m : ℚ)).den n := by
  rw [one_div, Rat.inv_natCast_den]
  split_ifs
  · exact Nat.coprime_one_left n
  · exact hm

theorem cop_sum {n : ℕ} (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ k ∈ s, Nat.Coprime (f k).den n) :
    Nat.Coprime (∑ k ∈ s, f k).den n := by
  refine Finset.sum_induction f (fun q => Nat.Coprime q.den n) (fun _ _ => cop_add) ?_ h
  simp

/-- If the denominator of `r` is prime to `n`, then `n ^ j` divides the numerator of `n ^ j * r`. -/
theorem dvd_num_mul {n j : ℕ} {q r : ℚ} (hr : Nat.Coprime r.den n) (h : q = (n : ℚ) ^ j * r) :
    (n : ℤ) ^ j ∣ q.num := by
  have h1 : (q.num : ℚ) * r.den = (n : ℚ) ^ j * r.num * q.den := by
    calc (q.num : ℚ) * r.den = q * q.den * r.den := by rw [Rat.mul_den_eq_num]
      _ = (n : ℚ) ^ j * (r * r.den) * q.den := by
          generalize (q.den : ℚ) = d
          rw [h]
          ring
      _ = (n : ℚ) ^ j * r.num * q.den := by rw [Rat.mul_den_eq_num]
  have h2 : q.num * (r.den : ℤ) = (n : ℤ) ^ j * r.num * q.den := by exact_mod_cast h1
  have h3 : (n : ℤ) ^ j ∣ q.num * (r.den : ℤ) := ⟨r.num * q.den, by rw [h2]; ring⟩
  have hc : IsCoprime ((n : ℤ) ^ j) (r.den : ℤ) :=
    IsCoprime.pow_left (Nat.isCoprime_iff_coprime.mpr hr.symm)
  exact hc.dvd_of_dvd_mul_right h3

/-- If the denominator of `q` is prime to `n` and `n ^ j` divides its numerator, then
`q = n ^ j * r` with the denominator of `r` prime to `n`. -/
theorem exists_of_dvd_num {n j : ℕ} {q : ℚ} (hq : Nat.Coprime q.den n) (h : (n : ℤ) ^ j ∣ q.num) :
    ∃ r : ℚ, Nat.Coprime r.den n ∧ q = (n : ℚ) ^ j * r := by
  obtain ⟨t, ht⟩ := h
  refine ⟨(t : ℚ) * ((1 : ℚ) / (q.den : ℚ)), cop_mul (cop_int n t) (cop_one_div hq), ?_⟩
  calc q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    _ = (n : ℚ) ^ j * ((t : ℚ) * ((1 : ℚ) / (q.den : ℚ))) := by
        rw [ht]
        push_cast
        ring

/-! ### Consequences of `2 * S1 + n * S2 = n ^ 3 * V` -/

/-- Part (i) for `e = 1, 2, 3`. -/
theorem low_forward {n e : ℕ} {S1 S2 V : ℚ} (hn : 0 < n) (h1 : Nat.Coprime S1.den n)
    (hV : Nat.Coprime V.den n) (hid : 2 * S1 + (n : ℚ) * S2 = (n : ℚ) ^ 3 * V)
    (he : 0 < e) (he3 : e ≤ 3) (h : (n : ℤ) ^ e ∣ S1.num) : (n : ℤ) ^ (e - 1) ∣ S2.num := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨r, hr, hS1⟩ := exists_of_dvd_num h1 h
  obtain rfl | rfl | rfl : e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · exact one_dvd _
  · refine dvd_num_mul (r := (n : ℚ) * V - 2 * r)
      (cop_sub (cop_mul (cop_nat n n) hV) (cop_mul (cop_two n) hr)) ?_
    apply mul_left_cancel₀ hn0
    rw [hS1] at hid
    linear_combination hid
  · refine dvd_num_mul (r := V - 2 * r) (cop_sub hV (cop_mul (cop_two n) hr)) ?_
    apply mul_left_cancel₀ hn0
    rw [hS1] at hid
    linear_combination hid

/-- The converse for odd `n` and `e = 1, 2, 3`. -/
theorem low_backward {n e : ℕ} {S1 S2 V : ℚ} (hodd : Odd n) (h2 : Nat.Coprime S2.den n)
    (hV : Nat.Coprime V.den n) (hid : 2 * S1 + (n : ℚ) * S2 = (n : ℚ) ^ 3 * V)
    (he : 0 < e) (he3 : e ≤ 3) (h : (n : ℤ) ^ (e - 1) ∣ S2.num) : (n : ℤ) ^ e ∣ S1.num := by
  have hhalf : Nat.Coprime ((1 : ℚ) / ((2 : ℕ) : ℚ)).den n :=
    cop_one_div (Nat.coprime_two_left.mpr hodd)
  obtain ⟨s, hs, hS2⟩ := exists_of_dvd_num h2 h
  obtain rfl | rfl | rfl : e = 1 ∨ e = 2 ∨ e = 3 := by omega
  · refine dvd_num_mul (r := (1 : ℚ) / ((2 : ℕ) : ℚ) * ((n : ℚ) ^ 2 * V - S2))
      (cop_mul hhalf (cop_sub (cop_mul (cop_pow n 2) hV) h2)) ?_
    push_cast
    linear_combination hid / 2
  · refine dvd_num_mul (r := (1 : ℚ) / ((2 : ℕ) : ℚ) * ((n : ℚ) * V - s))
      (cop_mul hhalf (cop_sub (cop_mul (cop_nat n n) hV) hs)) ?_
    rw [hS2] at hid
    push_cast
    linear_combination hid / 2
  · refine dvd_num_mul (r := (1 : ℚ) / ((2 : ℕ) : ℚ) * (V - s)) (cop_mul hhalf (cop_sub hV hs)) ?_
    rw [hS2] at hid
    push_cast
    linear_combination hid / 2

/-- Part (i) for the exponent `j + 3`, given `n ^ j ∣ num V`. -/
theorem high_forward {n j : ℕ} {S1 S2 V : ℚ} (hn : 0 < n) (h1 : Nat.Coprime S1.den n)
    (hV : Nat.Coprime V.den n) (hid : 2 * S1 + (n : ℚ) * S2 = (n : ℚ) ^ 3 * V)
    (h : (n : ℤ) ^ (j + 3) ∣ S1.num) (hc : (n : ℤ) ^ j ∣ V.num) : (n : ℤ) ^ (j + 2) ∣ S2.num := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨r, hr, hS1⟩ := exists_of_dvd_num h1 h
  obtain ⟨v, hv, hVv⟩ := exists_of_dvd_num hV hc
  refine dvd_num_mul (r := v - 2 * r) (cop_sub hv (cop_mul (cop_two n) hr)) ?_
  apply mul_left_cancel₀ hn0
  rw [hS1, hVv] at hid
  linear_combination hid

/-- Conversely, `n ^ (j + 3) ∣ num S1` and `n ^ (j + 2) ∣ num S2` force `n ^ j ∣ num V`. -/
theorem high_forward_conv {n j : ℕ} {S1 S2 V : ℚ} (hn : 0 < n) (h1 : Nat.Coprime S1.den n)
    (h2 : Nat.Coprime S2.den n) (hid : 2 * S1 + (n : ℚ) * S2 = (n : ℚ) ^ 3 * V)
    (h : (n : ℤ) ^ (j + 3) ∣ S1.num) (hb : (n : ℤ) ^ (j + 2) ∣ S2.num) : (n : ℤ) ^ j ∣ V.num := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨r, hr, hS1⟩ := exists_of_dvd_num h1 h
  obtain ⟨s, hs, hS2⟩ := exists_of_dvd_num h2 hb
  refine dvd_num_mul (r := 2 * r + s) (cop_add (cop_mul (cop_two n) hr) hs) ?_
  apply mul_left_cancel₀ (pow_ne_zero 3 hn0)
  rw [hS1, hS2] at hid
  linear_combination -hid

/-- The converse of part (i) for odd `n` and the exponent `j + 3`, given `n ^ j ∣ num V`. -/
theorem high_backward {n j : ℕ} {S1 S2 V : ℚ} (hodd : Odd n) (h2 : Nat.Coprime S2.den n)
    (hV : Nat.Coprime V.den n) (hid : 2 * S1 + (n : ℚ) * S2 = (n : ℚ) ^ 3 * V)
    (h : (n : ℤ) ^ (j + 2) ∣ S2.num) (hc : (n : ℤ) ^ j ∣ V.num) : (n : ℤ) ^ (j + 3) ∣ S1.num := by
  have hhalf : Nat.Coprime ((1 : ℚ) / ((2 : ℕ) : ℚ)).den n :=
    cop_one_div (Nat.coprime_two_left.mpr hodd)
  obtain ⟨s, hs, hS2⟩ := exists_of_dvd_num h2 h
  obtain ⟨v, hv, hVv⟩ := exists_of_dvd_num hV hc
  refine dvd_num_mul (r := (1 : ℚ) / ((2 : ℕ) : ℚ) * (v - s)) (cop_mul hhalf (cop_sub hv hs)) ?_
  rw [hS2, hVv] at hid
  push_cast
  linear_combination hid / 2

/-- Conversely, `n ^ (j + 2) ∣ num S2` and `n ^ (j + 3) ∣ num S1` force `n ^ j ∣ num V`. -/
theorem high_backward_conv {n j : ℕ} {S1 S2 V : ℚ} (hn : 0 < n) (h1 : Nat.Coprime S1.den n)
    (h2 : Nat.Coprime S2.den n) (hid : 2 * S1 + (n : ℚ) * S2 = (n : ℚ) ^ 3 * V)
    (h : (n : ℤ) ^ (j + 2) ∣ S2.num) (ha : (n : ℤ) ^ (j + 3) ∣ S1.num) : (n : ℤ) ^ j ∣ V.num :=
  high_forward_conv hn h1 h2 hid ha h

/-! ### The sums over the residues prime to `n` -/

/-- A residue prime to `n ≥ 3` is not `n / 2`. -/
theorem two_mul_ne {n k : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n) : 2 * k ≠ n := by
  intro h
  have hdvd : k ∣ n := ⟨2, by omega⟩
  have := Nat.Coprime.eq_one_of_dvd hk hdvd
  omega

/-- A residue prime to `n ≥ 3` in `[1, n]` is less than `n`. -/
theorem lt_of_coprime {n k : ℕ} (hn : 3 ≤ n) (hk : Nat.Coprime k n) (hkn : k ≤ n) : k < n := by
  rcases Nat.lt_or_ge k n with h | h
  · exact h
  · have hkn' : k = n := le_antisymm hkn h
    rw [hkn'] at hk
    have := (Nat.coprime_self n).mp hk
    omega

/-- Reflection: a sum over the residues prime to `n` is a sum of `f k + f (n - k)` over the
residues prime to `n` below `n / 2`. -/
theorem sum_reflect {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℚ) :
    ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), f k =
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (f k + f (n - k)) := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 n).filter (fun k => Nat.Coprime k n))
    (fun k => 2 * k < n) f, Finset.filter_filter, Finset.filter_filter, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hkn⟩, hcop, hlt⟩ := hk
    have h2 := two_mul_ne hn hcop
    have h3 := lt_of_coprime hn hcop hkn
    exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hkn).mpr hcop, by omega⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨hk1, hkn⟩, hcop, hlt⟩ := hk
    exact ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left hkn).mpr hcop, by omega⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    have : n - (n - k) = k := by omega
    rw [this]

/-- The exact identity `2 * S1 + n * S2 = n ^ 3 * V`. -/
theorem identity {n : ℕ} (hn : 3 ≤ n) :
    2 * (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / k) +
        (n : ℚ) * (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
          (1 : ℚ) / (k : ℚ) ^ 2) =
      (n : ℚ) ^ 3 * ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2) := by
  rw [sum_reflect hn (fun k => (1 : ℚ) / k), sum_reflect hn (fun k => (1 : ℚ) / (k : ℚ) ^ 2),
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨⟨hk1, hkn⟩, hcop, hlt⟩ := hk
  have hk0 : (k : ℚ) ≠ 0 := by
    have : k ≠ 0 := by omega
    exact_mod_cast this
  have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - k := Nat.cast_sub hkn
  have hnk0 : (n : ℚ) - k ≠ 0 := by
    rw [← hcast]
    have : n - k ≠ 0 := by omega
    exact_mod_cast this
  rw [hcast]
  field_simp
  ring

theorem cop_S1 (n : ℕ) :
    Nat.Coprime (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / k).den n := by
  refine cop_sum _ _ ?_
  intro k hk
  simp only [Finset.mem_filter] at hk
  exact cop_one_div hk.2

theorem cop_S2 (n : ℕ) :
    Nat.Coprime (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      (1 : ℚ) / (k : ℚ) ^ 2).den n := by
  refine cop_sum _ _ ?_
  intro k hk
  simp only [Finset.mem_filter] at hk
  have h := cop_one_div (Nat.Coprime.pow_left 2 hk.2)
  rwa [Nat.cast_pow] at h

theorem cop_V (n : ℕ) :
    Nat.Coprime (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
      (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).den n := by
  refine cop_sum _ _ ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_Icc] at hk
  obtain ⟨⟨hk1, hkn⟩, hcop, hlt⟩ := hk
  have hc2 : Nat.Coprime (n - k) n := (Nat.coprime_self_sub_left hkn).mpr hcop
  have h := cop_one_div (Nat.Coprime.pow_left 2 (Nat.Coprime.mul_left hcop hc2))
  rwa [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hkn] at h

/-- `a(2) = 1`. -/
theorem a_two : OMA.S_oeis_a093600.a 2 = 1 := by
  have hset : (Finset.Icc 1 2).filter (fun k => Nat.Coprime k 2) = {1} := by decide
  unfold OMA.S_oeis_a093600.a
  rw [hset]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a093600.main := by
  intro h1 h2
  have key : ∀ n e : ℕ, 1 ≤ n → 0 < e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →
      (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n := by
    intro n e hn he h
    obtain rfl | rfl | hn3 : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
    · simp
    · rw [a_two] at h
      have hp : (2 : ℤ) ∣ (2 : ℤ) ^ e := dvd_pow_self 2 (by omega)
      have h' : (2 : ℤ) ^ e ∣ 1 := by exact_mod_cast h
      exact absurd (dvd_trans hp h') (by decide)
    · rcases Nat.lt_or_ge e 4 with he4 | he4
      · exact low_forward (by omega) (cop_S1 n) (cop_V n) (identity hn3) he (by omega) h
      · obtain ⟨j, rfl⟩ : ∃ j, e = j + 3 := ⟨e - 3, by omega⟩
        have hc := h1 n (j + 3) hn3 he4 h
        have e3 : j + 3 - 3 = j := by omega
        have e1 : j + 3 - 1 = j + 2 := by omega
        rw [e3] at hc
        rw [e1]
        exact high_forward (by omega) (cop_S1 n) (cop_V n) (identity hn3) h hc
  refine ⟨key, ?_⟩
  intro n e hn hodd he
  refine ⟨key n e hn he, ?_⟩
  intro h
  obtain rfl | hn3 : n = 1 ∨ 3 ≤ n := by
    rcases hodd with ⟨m, rfl⟩
    omega
  · simp
  · rcases Nat.lt_or_ge e 4 with he4 | he4
    · exact low_backward hodd (cop_S2 n) (cop_V n) (identity hn3) he (by omega) h
    · obtain ⟨j, rfl⟩ : ∃ j, e = j + 3 := ⟨e - 3, by omega⟩
      have hc := h2 n (j + 3) hn3 hodd he4 h
      have e3 : j + 3 - 3 = j := by omega
      have e1 : j + 3 - 1 = j + 2 := by omega
      rw [e3] at hc
      rw [e1] at h
      exact high_backward hodd (cop_S2 n) (cop_V n) (identity hn3) h hc

/-- The reduction loses nothing: the conjecture implies both hypotheses. -/
theorem sharp
    (hmain : (∀ n e : ℕ, 1 ≤ n → 0 < e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →
        (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n) ∧
      (∀ n e : ℕ, 1 ≤ n → Odd n → 0 < e →
        ((n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n ↔ (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n))) :
    H1 ∧ H2 := by
  obtain ⟨hi, hii⟩ := hmain
  refine ⟨?_, ?_⟩
  · intro n e hn3 he4 h
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 3 := ⟨e - 3, by omega⟩
    have hb := hi n (j + 3) (by omega) (by omega) h
    have e3 : j + 3 - 3 = j := by omega
    have e1 : j + 3 - 1 = j + 2 := by omega
    rw [e1] at hb
    rw [e3]
    exact high_forward_conv (by omega) (cop_S1 n) (cop_S2 n) (identity hn3) h hb
  · intro n e hn3 hodd he4 h
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 3 := ⟨e - 3, by omega⟩
    have ha := (hii n (j + 3) (by omega) hodd (by omega)).mpr h
    have e3 : j + 3 - 3 = j := by omega
    have e1 : j + 3 - 1 = j + 2 := by omega
    rw [e1] at h
    rw [e3]
    exact high_backward_conv (by omega) (cop_S1 n) (cop_S2 n) (identity hn3) h ha

end OMA.R_oeis_a093600_R1
