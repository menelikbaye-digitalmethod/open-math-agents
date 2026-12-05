import OMAStatements.S_oeis_a301587

-- Reduction of oeis-a301587. Credit: @perturbedmuffin

namespace OMA.R_oeis_a301587_R1

open OMA.S_oeis_a301587
open Finset

open scoped Classical

private theorem two_power_not_dvd (m p : ℕ) (hm : 0 < m) (hp : p % 4 = 3) :
    ¬ 2 ^ (m + 2) ∣ m * (p - 1) := by
  have hp' : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  rw [hp', pow_succ, ← mul_assoc, mul_comm m 2, mul_assoc, mul_comm (2 ^ (m + 1)) 2]
  intro h
  have h' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h
  have hc : (2 ^ (m + 1)).Coprime (2 * (p / 4) + 1) := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd]
    omega
  have hd := hc.dvd_of_dvd_mul_right h'
  have hle := Nat.le_of_dvd hm hd
  have hlt : m < 2 ^ (m + 1) := by
    exact (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  exact hlt.not_ge hle

private theorem large_factor (m p x Y : ℕ) (hm : 0 < m) (hp : p % 4 = 3)
    (hY : 2 ≤ Y) (hpY : Y ^ (m + 3) < p) (hx : x ≠ 0)
    (heq : x.totient = m * (p - 1)) :
    ∃ q ∈ x.primeFactors, Y < q ^ (x.factorization q - 1) * (q - 1) := by
  let s := x.primeFactors
  let f := fun q => q ^ (x.factorization q - 1) * (q - 1)
  have hprod : x.totient = ∏ q ∈ s, f q := by
    exact Nat.totient_eq_prod_factorization hx
  have htwo : ∀ q ∈ s.erase 2, 2 ∣ f q := by
    intro q hq
    have hmem := Finset.mem_erase.mp hq
    have hprime := Nat.prime_of_mem_primeFactors hmem.2
    have hodd := hprime.odd_of_ne_two hmem.1
    have hd : 2 ∣ q - 1 := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k, by omega⟩
    exact dvd_mul_of_dvd_right hd _
  have hpow : 2 ^ (s.erase 2).card ∣ x.totient := by
    rw [hprod, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ htwo).trans ?_
    by_cases hs : 2 ∈ s
    · rw [← Finset.mul_prod_erase s f hs]
      exact dvd_mul_left _ _
    · rw [Finset.erase_eq_of_notMem hs]
  have hcard : s.card ≤ m + 2 := by
    have herase : (s.erase 2).card < m + 2 := by
      by_contra! h
      exact two_power_not_dvd m p hm hp (heq ▸ (pow_dvd_pow 2 h).trans hpow)
    by_cases hs : 2 ∈ s
    · have hc := Finset.card_erase_add_one hs
      omega
    · simpa [Finset.erase_eq_of_notMem hs] using herase.le
  by_contra! h
  have hupper : x.totient ≤ Y ^ (m + 2) := by
    rw [hprod]
    calc
      ∏ q ∈ s, f q ≤ ∏ _q ∈ s, Y := Finset.prod_le_prod' h
      _ = Y ^ s.card := by simp
      _ ≤ Y ^ (m + 2) := Nat.pow_le_pow_right (by omega) hcard
  have hlow : Y ^ (m + 3) ≤ x.totient := by
    rw [heq]
    calc
      Y ^ (m + 3) ≤ p - 1 := by omega
      _ = 1 * (p - 1) := by simp
      _ ≤ m * (p - 1) := Nat.mul_le_mul_right _ hm
  have hlt : Y ^ (m + 2) < Y ^ (m + 3) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  exact hlt.not_ge (hlow.trans hupper)

private theorem covered (m Y : ℕ) (hm : 0 < m) (hY : 2 ≤ Y) (hm' : ¬ IsTotient m)
    (hmul : ∀ n : ℕ, 1 < n → IsTotient n → IsTotient (m * n)) :
    let X := Y ^ (m + 3)
    let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
    let C := (Finset.Icc 1 (2 * m * X / Y)).filter
      (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2 ^ (m + 2) ∣ d)
    S ⊆ (S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
          Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))) ∪
      C.biUnion (fun d => S.filter
        (fun p => ∃ q : ℕ, q.Prime ∧ m * (p - 1) = d * (q - 1))) := by
  dsimp only
  let X := Y ^ (m + 3)
  intro p hmem
  have hp := Finset.mem_filter.mp hmem
  obtain ⟨hpX, hp2X⟩ := Finset.mem_Ioc.mp hp.1
  have hthree : 1 < p - 1 := by omega
  have hpTot : IsTotient (p - 1) := ⟨p, hp.2.1.pos, Nat.totient_prime hp.2.1⟩
  obtain ⟨x, hx, heq⟩ := hmul (p - 1) hthree hpTot
  obtain ⟨q, hqmem, hqbig⟩ := large_factor m p x Y hm hp.2.2 hY hpX hx.ne' heq
  have hq := Nat.prime_of_mem_primeFactors hqmem
  rcases Nat.eq_zero_or_pos (x.factorization q - 1) with he | he
  · rw [he, pow_zero, one_mul] at hqbig
    have hfac : x.factorization q = 1 := by
      have hn : x.factorization q ≠ 0 := by
        exact Finsupp.mem_support_iff.mp (by simpa using hqmem)
      omega
    obtain ⟨z, rfl⟩ := Nat.dvd_of_mem_primeFactors hqmem
    have hz : 0 < z := by
      by_contra! h
      simp [show z = 0 by omega] at hx
    have hqz : ¬ q ∣ z := by
      intro hd
      have hfact := Nat.factorization_mul hq.ne_zero hz.ne'
      rw [hfact, Finsupp.add_apply, Nat.Prime.factorization_self hq] at hfac
      have hpos := Nat.Prime.factorization_pos_of_dvd hq hz.ne' hd
      omega
    rw [Nat.totient_mul_of_prime_of_not_dvd hq hqz, mul_comm] at heq
    let d := z.totient
    change d * (q - 1) = _ at heq
    have hdpos : 0 < d := Nat.totient_pos.mpr hz
    have hdTot : IsTotient d := ⟨z, hz, rfl⟩
    have hne : d ≠ m := fun h => hm' (h ▸ hdTot)
    have hdsmall : d ≤ 2 * m * X / Y := by
      apply Nat.le_div_iff_mul_le (by omega : 0 < Y) |>.2
      calc
        d * Y ≤ d * (q - 1) := Nat.mul_le_mul_left _ hqbig.le
        _ = m * (p - 1) := heq
        _ ≤ m * (2 * X) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * m * X := by ring
    have hdnot : ¬ 2 ^ (m + 2) ∣ d := by
      intro h
      exact two_power_not_dvd m p hm hp.2.2 (heq ▸ dvd_mul_of_dvd_left h _)
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨d,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdpos, hdsmall⟩, hne, hdTot, hdnot⟩,
      Finset.mem_filter.mpr ⟨hmem, q, hq, heq.symm⟩⟩
  · apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨hmem, q, x.factorization q - 1, hq, he, hqbig, ?_⟩
    rw [← heq, Nat.totient_eq_prod_factorization hx.ne']
    exact Finset.dvd_prod_of_mem (fun a => a ^ (x.factorization a - 1) * (a - 1)) hqmem

/-- A lower bound for primes congruent to 3 modulo 4 in a dyadic interval.
See Bennett, Martin, O'Bryant and Rechnitzer, Corollary 1.6 (arXiv:1802.00085). -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    c * X / Real.log X ≤
      (((Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)).card : ℝ)

/-- The summed prime-pair bound for low-valuation totient cofactors.
For each cofactor, use the uniform two-linear-form sieve of Luca, Ouaknine and
Worrell, Theorem 5 (doi:10.4230/LIPIcs.MFCS.2022.73). The reciprocal sum of totients
with bounded two-adic valuation is bounded by a fixed power of `1 + log log X`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    let X := Y ^ (m + 3)
    let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
    let C := (Finset.Icc 1 (2 * m * X / Y)).filter
      (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2 ^ (m + 2) ∣ d)
    ((∑ d ∈ C, (S.filter
      (fun p => ∃ q : ℕ, q.Prime ∧ m * (p - 1) = d * (q - 1))).card : ℕ) : ℝ)
      ≤ ε * X / Real.log X

/-- Large, higher prime-power totient factors occur on a sparse set.
This follows by counting multiples and summing the convergent series
`∑ q prime, ∑ a ≥ 2, φ(q^a)^(-3/4)`. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ ε : ℝ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y : ℕ, Y₀ ≤ Y →
    let X := Y ^ (m + 3)
    let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
    ((S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
      Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))).card : ℝ)
      ≤ ε * X / Real.log X

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a301587.main := by
  intro hprime hpairs hpowers m
  constructor
  · exact fun ⟨hm, h⟩ => ⟨hm, fun n _ hn => h n hn⟩
  · rintro ⟨hm, h⟩
    refine ⟨hm, ?_⟩
    have hmTot : IsTotient m := by
      by_contra hno
      obtain ⟨c, hc, X₀, hP⟩ := hprime
      obtain ⟨Y₁, hQ⟩ := hpairs m hm (c / 3) (by positivity)
      obtain ⟨Y₂, hR⟩ := hpowers m hm (c / 3) (by positivity)
      let Y := X₀ + Y₁ + Y₂ + 2
      let X := Y ^ (m + 3)
      let S := (Finset.Ioc X (2 * X)).filter (fun p => p.Prime ∧ p % 4 = 3)
      let C := (Finset.Icc 1 (2 * m * X / Y)).filter
        (fun d => d ≠ m ∧ IsTotient d ∧ ¬ 2 ^ (m + 2) ∣ d)
      let P := fun d : ℕ =>
        S.filter (fun p => ∃ q : ℕ, q.Prime ∧ m * (p - 1) = d * (q - 1))
      let R := S.filter (fun p => ∃ q e : ℕ, q.Prime ∧ 0 < e ∧
        Y < q ^ e * (q - 1) ∧ q ^ e * (q - 1) ∣ m * (p - 1))
      have hY : 2 ≤ Y := by dsimp [Y]; omega
      have hYX : Y ≤ X := by
        simpa [X] using Nat.pow_le_pow_right (n := Y) (by omega) (show 1 ≤ m + 3 by omega)
      have hX₀ : X₀ ≤ X := (show X₀ ≤ Y by dsimp [Y]; omega).trans hYX
      have hlg : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hX : (0 : ℝ) < X := by positivity
      have hsubset := covered m Y hm hY hno h
      change S ⊆ R ∪ C.biUnion P at hsubset
      have hcount : S.card ≤ R.card + ∑ d ∈ C, (P d).card := by
        calc
          _ ≤ _ := Finset.card_le_card hsubset
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ _ := Nat.add_le_add_left (Finset.card_biUnion_le) _
      have hcount' :
          (S.card : ℝ) ≤ (R.card : ℝ) + ((∑ d ∈ C, (P d).card : ℕ) : ℝ) := by
        exact_mod_cast hcount
      have hlow := hP X hX₀
      have hpair := hQ Y (show Y₁ ≤ Y by dsimp [Y]; omega)
      have hpower := hR Y (show Y₂ ≤ Y by dsimp [Y]; omega)
      have hle : c * X / Real.log X ≤
          (c / 3) * X / Real.log X + (c / 3) * X / Real.log X :=
        hlow.trans (hcount'.trans (add_le_add hpower hpair))
      rw [← add_div, div_le_div_iff_of_pos_right hlg] at hle
      nlinarith [mul_pos hc hX]
    intro n hn
    obtain ⟨k, hk, hkTot⟩ := hn
    have hnpos := Nat.totient_pos.mpr hk
    rw [hkTot] at hnpos
    by_cases hn1 : n = 1
    · simpa [hn1] using hmTot
    · exact h n (by omega) ⟨k, hk, hkTot⟩

end OMA.R_oeis_a301587_R1
