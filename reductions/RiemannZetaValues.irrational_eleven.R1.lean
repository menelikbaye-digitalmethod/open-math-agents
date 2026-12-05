import FormalConjectures.Wikipedia.RiemannZetaValues

/-! Use the coefficient of a⁸ in the Borwein–Bradley generating function for ζ(4r+3).
Its even truncations are rational. If a bounded multiple of an even truncation is
just above an integer, the positive tail gives a nonzero integer linear form in
ζ(11). No estimate on the full denominator of a truncation is needed. -/

-- Credit: @perturbedmuffin
namespace OMA.R_RiemannZetaValues_irrational_eleven_R1

open Filter Topology

theorem irrational_of_truncation_residues (x : ℝ) (S : ℕ → ℚ)
    (htail : ∀ᶠ n : ℕ in atTop, 0 < x - (S n : ℝ) ∧ x - (S n : ℝ) ≤ (1/8 : ℝ)^n)
    (hres : ∃ᶠ n : ℕ in atTop, ∃ q : ℕ, 2^n ≤ q ∧ q ≤ 4^n ∧
      ∃ b : ℤ, 0 ≤ (q : ℚ)*S n-b ∧ (2:ℚ)^n*((q:ℚ)*S n-b)<1) :
    Irrational x := by
  rintro ⟨r, rfl⟩
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.den_pos
  have hr : (r : ℝ) * r.den = r.num := by
    rw [Rat.cast_def]
    exact div_mul_cancel₀ _ hd.ne'
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hlim' : Tendsto (fun n : ℕ ↦ (2 * (r.den : ℝ)) * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using hlim.const_mul (2 * (r.den : ℝ))
  obtain ⟨n, ⟨q,hqlo,hqhi,b,hrlo,hrhi⟩, ⟨htlo,hthi⟩, hsmall⟩ :=
    (hres.and_eventually (htail.and (hlim'.eventually_lt_const (by norm_num : (0:ℝ)<1)))).exists
  have hqp : 0 < (q : ℝ) := by
    have hq : 0 < q := (Nat.two_pow_pos _).trans_le hqlo
    exact_mod_cast hq
  have hq : (q : ℝ) ≤ (4 : ℝ)^n := by exact_mod_cast hqhi
  have hbase : 0 < (2:ℝ)^n := by positivity
  have hl : 0 ≤ (q : ℝ)*(S n : ℝ) - b := by exact_mod_cast hrlo
  have hh : (2:ℝ)^n * ((q : ℝ)*(S n : ℝ) - b) < 1 := by exact_mod_cast hrhi
  have hu : (q : ℝ)*(S n : ℝ) - b < (1/2:ℝ)^n := by
    rw [one_div, inv_pow, ← one_div]
    exact (lt_div_iff₀ hbase).2 (by linarith)
  have htailq : (q : ℝ)*((r : ℝ)-(S n : ℝ)) ≤ (1/2:ℝ)^n := by
    calc
      _ ≤ (4:ℝ)^n * (1/8:ℝ)^n := mul_le_mul hq hthi htlo.le (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have herr : 0 < (q : ℝ)*(r : ℝ)-b := by
    linarith [mul_pos hqp htlo]
  have herr' : (q : ℝ)*(r : ℝ)-b < 2*(1/2 : ℝ)^n := by linarith
  let z : ℤ := (q : ℤ)*r.num - b*r.den
  have hz : (z : ℝ) = ((q : ℝ)*(r : ℝ)-b) * r.den := by
    dsimp [z]
    push_cast
    rw [sub_mul, mul_assoc, hr]
  have hzpos : (0:ℝ)<z := hz.symm ▸ mul_pos herr hd
  have hzlt : (z : ℝ)<1 := by
    rw [hz]
    calc
      _ < (2*(1/2 : ℝ)^n) * r.den := mul_lt_mul_of_pos_right herr' hd
      _ = (2*(r.den : ℝ))*(1/2 : ℝ)^n := by ring
      _ < 1 := hsmall
  have hpz : 0 < z := by exact_mod_cast hzpos
  have hpz' : z < 1 := by exact_mod_cast hzlt
  omega

private lemma approximation_of_residue (S : ℚ) (q n : ℕ)
    (h : (2 : ℤ)^n * (((q : ℤ) * S.num) % (S.den : ℤ)) < (S.den : ℤ)) :
    ∃ b : ℤ, 0 ≤ (q : ℚ) * S - b ∧ (2 : ℚ)^n * ((q : ℚ)*S - b) < 1 := by
  let b : ℤ := ((q : ℤ) * S.num) / (S.den : ℤ)
  let r : ℤ := ((q : ℤ) * S.num) % (S.den : ℤ)
  have hd : 0 < (S.den : ℚ) := by exact_mod_cast S.den_pos
  have hr : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast S.den_ne_zero)
  have he : r + (S.den : ℤ) * b = (q : ℤ) * S.num := Int.emod_add_mul_ediv _ _
  have he' : (r : ℚ) + (S.den : ℚ) * b = (q : ℚ) * S.num := by exact_mod_cast he
  have hS : S * S.den = S.num := ((div_eq_iff hd.ne').mp S.num_div_den).symm
  have hfrac : (q : ℚ) * S - b = (r : ℚ) / S.den := by
    apply (eq_div_iff hd.ne').mpr
    linear_combination (q : ℚ) * hS - he'
  refine ⟨b, ?_, ?_⟩
  · rw [hfrac]
    exact div_nonneg (by exact_mod_cast hr) hd.le
  · rw [hfrac, ← mul_div_assoc, div_lt_one hd]
    exact_mod_cast h

/-- The alternating Apéry-like expansion isolates ζ(11). Its even truncation has a
positive error that eventually decays faster than 8⁻ⁿ.
See Almkvist–Granville, Experimental Mathematics 8 (1999), 197–203, and
Hessami Pilehrood–Hessami Pilehrood, EJC 18(2), (7). -/
def H1 : Prop :=
  let S (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 (2*n),
      let v : ℚ := 1 / (k : ℚ)^4
      let A := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^4
      let B := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^8
      5 * (-1 : ℚ)^(k+1) / (2 * (k : ℚ)^3 * ((2*k).choose k : ℚ)) *
        (v^2 + 5*v*A + (25*A^2 - 15*B)/2)
  ∃ x : ℝ, riemannZeta 11 = (x : ℂ) ∧ ∀ᶠ n : ℕ in atTop,
    0 < x - (S n : ℝ) ∧ x - (S n : ℝ) ≤ (1/8 : ℝ)^n

/-- For infinitely many truncations, a multiple in a prescribed range gives a
small least nonnegative residue of the reduced numerator modulo its denominator. -/
def H2 : Prop :=
  let S (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 (2*n),
      let v : ℚ := 1 / (k : ℚ)^4
      let A := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^4
      let B := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^8
      5 * (-1 : ℚ)^(k+1) / (2 * (k : ℚ)^3 * ((2*k).choose k : ℚ)) *
        (v^2 + 5*v*A + (25*A^2 - 15*B)/2)
  ∃ᶠ n : ℕ in atTop, ∃ q : ℕ, 2^n ≤ q ∧ q ≤ 4^n ∧
    (2 : ℤ)^n * (((q : ℤ) * (S n).num) % ((S n).den : ℤ)) < ((S n).den : ℤ)

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_eleven := by
  rintro ⟨x, hx, htail⟩ hres
  let S (n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 (2*n),
      let v : ℚ := 1 / (k : ℚ)^4
      let A := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^4
      let B := ∑ j ∈ Finset.Icc 1 (k-1), 1 / (j : ℚ)^8
      5 * (-1 : ℚ)^(k+1) / (2 * (k : ℚ)^3 * ((2*k).choose k : ℚ)) *
        (v^2 + 5*v*A + (25*A^2 - 15*B)/2)
  refine ⟨x, irrational_of_truncation_residues x S htail ?_, hx⟩
  apply hres.mono
  rintro n ⟨q, hlo, hhi, hr⟩
  exact ⟨q, hlo, hhi, approximation_of_residue (S n) q n hr⟩

end OMA.R_RiemannZetaValues_irrational_eleven_R1
