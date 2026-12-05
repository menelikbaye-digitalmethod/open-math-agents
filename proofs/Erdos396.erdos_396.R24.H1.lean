import OMAReductions.R_Erdos396_erdos_396_R24

/-!
Erdős Problem 396, step `R24.H1`: the `2`-adic theory of the central binomial coefficient.

The single input is Legendre's theorem in the form supplied by `Nat.factorization_factorial_mul`
at `p = 2`, namely `v₂ (2n)! = v₂ n! + n`.  Combined with `C(2n,n) · n! · n! = (2n)!` this gives the
*Legendre complement*

    v₂ C(2n,n) = n - v₂ n!,

and every claim in `H1` is a formal consequence of it: `v₂ C(2·2u, 2u) = v₂ C(2u,u)` and
`v₂ C(2(2u+1), 2u+1) = v₂ C(2u,u) + 1` say the complement halves along the binary recursion of `n`;
positivity for `n ≥ 1` follows by induction along the same two branches, and the Mersenne formula
`v₂ C(2(2^r q - 1), 2^r q - 1) = r + v₂ C(2(q-1), q-1)` is the odd branch iterated `r` times.

The last claim, `(n.descFactorial (k+1)).factorization 2 = v₂ (k+1)!` along `2 ^ (k+1) ∣ n + 1`, is a
term-by-term comparison: each factor `n - i ≡ -(i+1) (mod 2^(k+1))` carries exactly the `2`-adic
valuation of `i+1`, because that valuation is at most `k`.
-/

namespace OMA.R_Erdos396_erdos_396_R24

open Finset Nat

private theorem fact_two_mul (n : ℕ) :
    ((2 * n).factorial).factorization 2 = (n.factorial).factorization 2 + n :=
  Nat.factorization_factorial_mul Nat.prime_two

/-- Legendre complement: `v₂ C(2n,n) + v₂ n! = n`. -/
private theorem cb_add_fact (n : ℕ) :
    (n.centralBinom).factorization 2 + (n.factorial).factorization 2 = n := by
  have hc : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  have hf : n.factorial ≠ 0 := Nat.factorial_ne_zero _
  have hprod : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose,
      ← Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)]
    rw [show 2 * n - n = n from by omega]
  have h := congrArg (fun t : ℕ => t.factorization 2) hprod
  simp only [Nat.factorization_mul hc hf, Nat.factorization_mul (mul_ne_zero hc hf) hf,
    Finsupp.add_apply] at h
  rw [fact_two_mul] at h
  omega

private theorem not_two_dvd_two_mul_add_one (u : ℕ) : ¬ 2 ∣ 2 * u + 1 := by
  intro h
  obtain ⟨c, hc⟩ := h
  omega

/-- Binary halving: `v₂ C(4u, 2u) = v₂ C(2u, u)`. -/
private theorem cb_two_mul (u : ℕ) :
    ((2 * u).centralBinom).factorization 2 = (u.centralBinom).factorization 2 := by
  have h1 := cb_add_fact (2 * u)
  have h2 := cb_add_fact u
  have h3 := fact_two_mul u
  omega

/-- Binary step up: `v₂ C(4u+2, 2u+1) = v₂ C(2u, u) + 1`. -/
private theorem cb_two_mul_add_one (u : ℕ) :
    ((2 * u + 1).centralBinom).factorization 2 = (u.centralBinom).factorization 2 + 1 := by
  have hf : ((2 * u + 1).factorial).factorization 2 = ((2 * u).factorial).factorization 2 := by
    rw [Nat.factorial_succ,
      Nat.factorization_mul (by omega : 2 * u + 1 ≠ 0) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_two_dvd_two_mul_add_one u), zero_add]
  have h1 := cb_add_fact (2 * u + 1)
  have h2 := cb_add_fact u
  have h3 := fact_two_mul u
  omega

/-- Every central binomial coefficient with a positive index is even. -/
private theorem cb_pos : ∀ m : ℕ, 1 ≤ m → 1 ≤ (m.centralBinom).factorization 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨t, ht⟩ := he
      rw [ht, ← two_mul]
      have hlt : t < m := by omega
      have ht1 : 1 ≤ t := by omega
      rw [cb_two_mul t]
      exact ih t hlt ht1
    · obtain ⟨t, ht⟩ := ho
      rw [ht, cb_two_mul_add_one t]
      omega

/-- Mersenne block surplus: `v₂ C(2(2^r q - 1)) = r + v₂ C(2(q-1))`. -/
private theorem cb_mersenne : ∀ r q : ℕ, 0 < q →
    ((2 ^ r * q - 1).centralBinom).factorization 2 =
      r + ((q - 1).centralBinom).factorization 2 := by
  intro r
  induction r with
  | zero => intro q _; simp
  | succ r ih =>
    intro q hq
    have hpos : 0 < 2 ^ r * q := mul_pos (pow_pos (by omega : (0 : ℕ) < 2) r) (by omega)
    have h1 : 2 ^ r.succ * q - 1 = 2 * (2 ^ r * q - 1) + 1 := by
      have hA : 2 ^ r.succ * q = 2 * (2 ^ r * q) := by rw [pow_succ]; ring
      omega
    rw [h1, cb_two_mul_add_one, ih q hq]
    omega

/-! ### The last clause: `v₂ (n.descFactorial (k+1)) = v₂ (k+1)!` along `2 ^ (k+1) ∣ n + 1` -/

/-- Every positive integer is a power of two times an odd number. -/
private lemma exists_two_pow_mul_odd : ∀ m : ℕ, m ≠ 0 → ∃ s d : ℕ, m = 2 ^ s * d ∧ Odd d := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd m with he | ho
    · obtain ⟨t, ht⟩ := he
      have ht0 : t ≠ 0 := by omega
      obtain ⟨s, d, hs, hd⟩ := ih t (by omega) ht0
      refine ⟨s + 1, d, ?_, hd⟩
      have hmt : m = 2 * t := by omega
      rw [hmt, hs]
      ring
    · exact ⟨0, m, by simpa, ho⟩

/-- The `2`-adic valuation of `2^s * d` with `d` not divisible by two is exactly `s`. -/
private lemma val_two_eq_of_odd {m s d : ℕ} (hd : ¬ 2 ∣ d) (h : m = 2 ^ s * d) :
    m.factorization 2 = s := by
  have hd0 : d ≠ 0 := fun h0 => hd (by rw [h0]; exact dvd_zero 2)
  have h2 : (2 : ℕ).factorization 2 = 1 := by
    rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply]; simp
  have hdv : d.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hd
  rw [h, Nat.factorization_mul (pow_ne_zero _ (by omega : (2 : ℕ) ≠ 0)) hd0, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, h2, hdv]
  simp

/-- `m < 2 ^ m` for a positive `m`. -/
private lemma lt_two_pow : ∀ m : ℕ, 1 ≤ m → m < 2 ^ m := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simp
    · calc m + 1 < 2 ^ m + 2 ^ m := by omega
        _ = 2 * 2 ^ m := by ring
        _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm

/-- Along `n + 1 = 2 ^ (k+1) * q` each factor `n - i` of `n.descFactorial (k+1)` carries the same
power of two as `i + 1`. -/
private theorem val_sub_eq_val_add_one {k n q i : ℕ} (hi : i < k + 1) (hkn : k < n)
    (hn : n + 1 = 2 ^ (k + 1) * q) : (n - i).factorization 2 = (i + 1).factorization 2 := by
  obtain ⟨s, d, hd_eq, hd_odd⟩ := exists_two_pow_mul_odd (i + 1) (by omega)
  have hd1 : 1 ≤ d := by obtain ⟨t, ht⟩ := hd_odd; omega
  have hd_nd : ¬ 2 ∣ d := by
    intro h2d
    obtain ⟨t, ht⟩ := hd_odd
    omega
  -- the exponent of `i + 1` never reaches `k + 1`, so it can be cancelled inside `2 ^ (k+1)`
  have hsl : s ≤ i := by
    by_cases hs : s = 0
    · omega
    have hle : 2 ^ s ≤ i + 1 := by
      rw [hd_eq]
      calc 2 ^ s = 2 ^ s * 1 := (Nat.mul_one _).symm
        _ ≤ 2 ^ s * d := Nat.mul_le_mul_left _ hd1
    have hlt : s < 2 ^ s := lt_two_pow s (by omega)
    omega
  have hs1 : s < k + 1 := by omega
  have hx : 2 ^ (k + 1) * q = 2 ^ s * (2 ^ (k + 1 - s) * q) := by
    have he : k + 1 = s + (k + 1 - s) := by omega
    conv_lhs => rw [he, pow_add]
    ring
  have hle : d ≤ 2 ^ (k + 1 - s) * q := by
    by_contra hcon
    have hge : 2 ^ (k + 1 - s) * q ≤ d := by omega
    have h2 := Nat.mul_le_mul_left (2 ^ s) hge
    rw [← hx, ← hn, ← hd_eq] at h2
    omega
  set c := 2 ^ (k + 1 - s) * q - d with hc
  have hcd : 2 ^ (k + 1 - s) * q = c + d := by rw [hc]; omega
  have hc_odd : ¬ 2 ∣ c := by
    intro hc2
    obtain ⟨a, ha⟩ := hc2
    obtain ⟨b, hb⟩ : 2 ∣ 2 ^ (k + 1 - s) * q := by
      refine ⟨2 ^ (k + 1 - s - 1) * q, ?_⟩
      have he : k + 1 - s = (k + 1 - s - 1) + 1 := by omega
      conv_lhs => rw [he, pow_succ']
      ring
    -- `c + d = 2 ^ (k+1-s) * q = 2 * b` and `c = 2 * a`, so `d = 2 * (b - a)`
    have hd_eq2 : d = 2 * (b - a) := by omega
    have hd2 : 2 ∣ d := by rw [hd_eq2]; exact dvd_mul_right 2 (b - a)
    exact absurd hd2 hd_nd
  have hni : n - i = 2 ^ s * c := by
    have h1 : n - i = 2 ^ (k + 1) * q - 2 ^ s * d := by
      have hz : n = 2 ^ (k + 1) * q - 1 := by omega
      rw [hz]
      omega
    rw [h1, hx, ← Nat.mul_sub_left_distrib, ← hc]
  exact (val_two_eq_of_odd hc_odd hni).trans (val_two_eq_of_odd hd_nd hd_eq).symm

private lemma factorial_eq_prod_succ (m : ℕ) : m.factorial = ∏ i ∈ Finset.range m, (i + 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.factorial_succ, ih]
    simp [Finset.prod_range_succ, Nat.mul_comm]

/-- `v₂ (n.descFactorial (k+1)) = v₂ (k+1)!` whenever `k < n` and `2 ^ (k+1) ∣ n + 1`. -/
private theorem desc_fact_val (k n : ℕ) (hkn : k < n) (hd : 2 ^ (k + 1) ∣ n + 1) :
    (n.descFactorial (k + 1)).factorization 2 = ((k + 1).factorial).factorization 2 := by
  obtain ⟨q, hq⟩ := hd
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (n - i).factorization 2 = (i + 1).factorization 2 := fun i hi => by
    rw [Finset.mem_range] at hi
    exact val_sub_eq_val_add_one hi hkn hq
  have hnz : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := fun i hi => by
    rw [Finset.mem_range] at hi
    omega
  have hL : (n.descFactorial (k + 1)).factorization 2 =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization 2 := by
    rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hnz]
    simp
  have hR : ((k + 1).factorial).factorization 2 =
      ∑ i ∈ Finset.range (k + 1), (i + 1).factorization 2 := by
    rw [factorial_eq_prod_succ, Nat.factorization_prod (fun i _ => by omega)]
    simp
  rw [hL, hR, Finset.sum_congr rfl hterm]

end OMA.R_Erdos396_erdos_396_R24

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R24.H1 :=
  ⟨OMA.R_Erdos396_erdos_396_R24.cb_add_fact,
    fun u => ⟨OMA.R_Erdos396_erdos_396_R24.cb_two_mul u,
      OMA.R_Erdos396_erdos_396_R24.cb_two_mul_add_one u⟩,
    OMA.R_Erdos396_erdos_396_R24.cb_pos, OMA.R_Erdos396_erdos_396_R24.cb_mersenne,
    OMA.R_Erdos396_erdos_396_R24.desc_fact_val⟩

