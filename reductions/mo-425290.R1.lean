import OMAStatements.S_mo_425290

/-!
For the tower of moduli p^j it suffices to find small primes on a set
of exponents of natural density one. The multiples of p^i are also
multiples of p^j when i ≥ j. The short forward intervals needed for
this interpolation follow from density, independently of GRH.
-/
namespace OMA.R_mo_425290_R1
open OMA.S_mo_425290

/-- Mean exceptional-set estimate, allowing a zero-density set of bad exponents. -/
def H1 : Prop := DirichletGRH → ∀ p : ℕ, p.Prime → ∀ δ : ℝ, 0 < δ →
    ∃ good : ℕ → Bool,
      (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        L * ((Finset.range n).filter (fun i => good i = false)).card < n) ∧
      ∀ i : ℕ, good i = true → ∃ r : ℕ, r.Prime ∧ r ≡ 1 [MOD p ^ i] ∧
        (r : ℝ) ≤ ((p ^ i : ℕ) : ℝ) ^ (1 + δ)

/-- Density-one sets meet every sufficiently large forward interval of
relative length 1/K, however large the chosen integer K is. -/
def H2 : Prop := ∀ good : ℕ → Bool,
    (∀ L : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      L * ((Finset.range n).filter (fun i => good i = false)).card < n) →
    ∀ K : ℕ, 0 < K → ∃ J : ℕ, ∀ j ≥ J,
      ∃ i : ℕ, j ≤ i ∧ K*i ≤ (K+1)*j ∧ good i = true

theorem main : H1 → H2 → type_of% @OMA.S_mo_425290.main := by
  intro hAnalytic hIntervals hGRH p hp ε hε
  obtain ⟨good, hdens, hwit⟩ := hAnalytic hGRH p hp (ε/2) (by linarith)
  obtain ⟨K, hK⟩ := exists_nat_gt ((1+ε/2)/(ε/2))
  have hkδ := (div_lt_iff₀ (show 0 < ε/2 by linarith)).mp hK
  have hkpos : 0 < (K : ℝ) := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ ε/2 by linarith)
    linarith
  obtain ⟨J, hwin⟩ := hIntervals good hdens K (by exact_mod_cast hkpos)
  have tail (j : ℕ) (hj : J ≤ j) :
      ∃ r : ℕ, r.Prime ∧ r ≡ 1 [MOD p ^ j] ∧
        (r : ℝ) ≤ ((p ^ j : ℕ) : ℝ) ^ (1 + ε) := by
    obtain ⟨i, hji, hwidth, hi⟩ := hwin j hj
    obtain ⟨r, hr, hmod, hsmall⟩ := hwit i hi
    refine ⟨r, hr, hmod.of_dvd (pow_dvd_pow p hji), hsmall.trans ?_⟩
    have hbase : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have hwidth' : (K:ℝ)*i ≤ (K+1)*j := by exact_mod_cast hwidth
    have he : ((K:ℝ)+1)*(1+ε/2) ≤ K*(1+ε) := by nlinarith
    have hi' : (i:ℝ)*(1+ε/2) ≤ j*(1+ε) := by
      apply le_of_mul_le_mul_left (a := (K : ℝ)) _ hkpos
      calc
        (K:ℝ) * (i*(1+ε/2)) = (K*i)*(1+ε/2) := by ring
        _ ≤ ((K+1)*j)*(1+ε/2) := mul_le_mul_of_nonneg_right hwidth' (by linarith)
        _ = ((K+1)*(1+ε/2))*j := by ring
        _ ≤ (K*(1+ε))*j := mul_le_mul_of_nonneg_right he (by positivity)
        _ = K*(j*(1+ε)) := by ring
    simp only [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (p:ℝ))]
    exact Real.rpow_le_rpow_of_exponent_le hbase hi'
  obtain ⟨r₀,hr₀,hm₀, _⟩ := tail J le_rfl
  refine ⟨r₀, by exact_mod_cast hr₀.pos, ?_⟩
  intro j _
  by_cases hj : J ≤ j
  · obtain ⟨r,hr,hm,hsize⟩ := tail j hj
    refine ⟨r,hr,hm, hsize.trans ?_⟩
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hr₀.one_le)
  · refine ⟨r₀,hr₀,hm₀.of_dvd (pow_dvd_pow p (by omega)), ?_⟩
    apply le_mul_of_one_le_right (by positivity)
    apply Real.one_le_rpow
    · exact_mod_cast (show 1 ≤ p ^ j by exact Nat.one_le_pow _ _ hp.pos)
    · linarith

end OMA.R_mo_425290_R1
