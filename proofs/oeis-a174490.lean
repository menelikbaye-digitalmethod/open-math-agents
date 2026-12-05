import OMAStatements.S_oeis_a174490
import Mathlib

open PowerSeries OMA.S_oeis_a174490 IsUltrametricDist Padic Nat
open Finset hiding antidiagonal mem_antidiagonal
open HasAntidiagonal

alias z0 := coeff_zero_eq_constantCoeff
alias ns := norm_sum_le_of_forall_le_of_nonneg
alias hs := HasSubst.of_constantCoeff_zero'
alias ma := mem_antidiagonal
alias n1 := norm_natCast_eq_one_iff
abbrev v := padicValNat

noncomputable section
abbrev c {R} [Semiring R] := @coeff R _
abbrev K {R} [Semiring R] := @constantCoeff R _
abbrev F (p : ℕ) [Fact p.Prime] := expSeries.map (Rat.castHom ℚ_[p])
abbrev E (p : ℕ) [Fact p.Prime] := logSeries.map (Rat.castHom ℚ_[p])

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma c0 {g : ℚ_[p]⟦X⟧} (h : K g = 0) : K ((exp ℚ_[p]).subst g) = 1 := by
  rw [← z0, coeff_subst' (hs h), finsum_eq_single _ 0] <;> simp_all [coeff_exp]

lemma mF : F p = (exp ℚ_[p]).subst (E p) := (map_subst (hs (by simp [logSeries])) _).trans (by rw [map_exp]; rfl)
lemma l0 : K (E p) = 0 := by simp [E, logSeries, ← z0]
lemma f0 : K (F p) = 1 := by rw [mF]; exact c0 l0

lemma de {g : ℚ_[p]⟦X⟧} (h : K g = 0) : d⁄dX ℚ_[p] ((exp ℚ_[p]).subst g) = (exp ℚ_[p]).subst g * d⁄dX ℚ_[p] g := by
  rw [derivative_subst (hs h), derivative_exp]

lemma nn {n : ℕ} (h : n ≠ 0) : ‖(n : ℚ_[p])‖ = ((p : ℝ) ^ v p n)⁻¹ := by
  simpa [valuation_ratCast, padicValRat.of_nat, zpow_neg] using
    norm_eq_zpow_neg_valuation (x := ((n : ℚ) : ℚ_[p])) (by exact_mod_cast h)

lemma np (hp2 : p ≠ 2) : ∀ n, ‖c n (F p)‖ ≤ 1 := by
  have P := hp.out; have z := P.ne_zero
  have p0 : (0 : ℝ) < p := by exact_mod_cast P.pos
  have c2 : Coprime 2 p := coprime_two_left.mpr (P.odd_of_ne_two hp2)
  have n2 : ‖(2 : ℚ_[p])‖ = 1 := n1.mpr c2.symm
  set L := (E p).expand p z; set h := (p : ℚ_[p]) • E p - L; set H := (exp ℚ_[p]).subst h; set Fp := (F p).expand p z
  have L0 : K L = 0 := by simp [L, l0]
  have h0 : K h = 0 := by simp [h, L0, l0]
  have fp : F p ^ p = Fp * H := by
    have e : Fp = (exp ℚ_[p]).subst L := (congrArg _ mF).trans (expand_subst p z (hs l0) _)
    have bi : Fp * H * (Fp * H)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [e, H, c0 L0, c0 h0])
    have : F p ^ p * (Fp * H)⁻¹ = 1 := derivative.ext (by
      rw [Derivation.leibniz, derivative_inv', derivative_pow, e, Derivation.leibniz, mF, de l0, de L0, de h0, ← mF, ← e]
      have := mul_pow_sub_one z (F p)
      have : d⁄dX ℚ_[p] h = (p : ℚ_[p]⟦X⟧) * d⁄dX ℚ_[p] (E p) - d⁄dX ℚ_[p] L := by simp [h, smul_eq_C_mul]
      simp only [smul_eq_mul, derivative_one]; grind) (by simp [f0, e, H, c0 L0, c0 h0])
    grind
  have bh : ∀ m, ‖c m h‖ ≤ (p : ℝ)⁻¹ := by
    intro m; rcases eq_or_ne m 0 with rfl | m0
    · rw [z0, h0]; simp
    · by_cases hd : p ∣ m
      · obtain ⟨k, rfl⟩ := hd; set d := k ^ 2 * (p ^ 2 - 1)
        have k0 : k ≠ 0 := right_ne_zero_of_mul m0
        obtain ⟨r, hr⟩ : p ^ v p k * (p - 1) ∣ d :=
          mul_dvd_mul (pow_padicValNat_dvd.trans (dvd_pow_self k (by omega)))
            ⟨p + 1, by simpa [mul_comm] using sq_sub_sq p 1⟩
        have e1 : (p : ℤ) ^ (v p k + 1) ∣ 1 - 2 ^ d := by
          simpa [totient_prime_pow_succ P, ← pow_mul, ← hr, modEq_iff_dvd] using
            (ModEq.pow_totient (c2.pow_right (v p k + 1))).pow r
        rw [show c (p * k) h = ((1 - 2 ^ d : ℤ) : ℚ_[p]) / ((k : ℚ_[p]) * 2 ^ ((p * k) ^ 2)) by
          simp [h, L, logSeries, k0, m0]
          rw [show (p * k) ^ 2 = k ^ 2 + d by dsimp [d]; zify [one_le_pow 2 p P.pos]; ring, pow_add]
          field_simp [z]]
        rw [norm_div, norm_mul, norm_pow, n2, one_pow, mul_one, nn k0, div_le_iff₀ (by positivity),
          ← mul_inv, ← _root_.pow_succ', ← zpow_natCast, ← zpow_neg, norm_int_le_pow_iff_dvd]
        exact e1
      · simp [h, L, coeff_expand, hd, logSeries, m0, n2, n1.mpr (P.coprime_iff_not_dvd.mpr hd)]
  have pw : ∀ r n, ‖c n (h ^ r)‖ ≤ (p : ℝ)⁻¹ ^ r := by
    intro r; induction r with
    | zero => intro n; simp [coeff_one]; split_ifs <;> simp
    | succ r ih =>
      intro n; rw [pow_succ, coeff_mul]
      exact ns (by positivity) fun x _ => by rw [norm_mul, pow_succ]; gcongr; exact ih _; exact bh _
  have bH : ∀ j, j ≠ 0 → ‖c j H‖ ≤ (p : ℝ)⁻¹ := by
    intro j hj; dsimp only [H]
    rw [coeff_subst' (hs h0), finsum_eq_sum_of_support_subset _ (s := range (j + 1))]
    · refine ns (by positivity) ?_
      rintro (_ | r) _
      · simp [coeff_one, hj]
      · rw [smul_eq_mul, coeff_exp, norm_mul]; simp [nn (factorial_ne_zero _)]
        refine (mul_le_mul_of_nonneg_left (pw _ j) (by positivity)).trans ?_
        rw [inv_pow]; field_simp; rw [← pow_succ]
        gcongr
        · exact_mod_cast P.one_le
        · exact le_of_lt_succ (padicValNat_factorial_lt_of_ne_zero (p := p) (by omega))
    · exact fun r hr => mem_coe.mpr <| mem_range.mpr <| by_contra fun g =>
        hr (by simp [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) r) j (by omega)])
  exact fun n => Nat.strongRecOn n fun n ih => by
    rcases eq_or_ne n 0 with rfl | n0
    · rw [z0, f0]; simp
    · let ι := algebraMap ℤ_[p] ℚ_[p]
      set G : ℤ_[p]⟦X⟧ := mk fun k => if hk : k < n then ⟨c k (F p), ih k hk⟩ else 0
      set A : ℚ_[p]⟦X⟧ := G.map ι; set Gp := G.expand p z
      have a0 : K A = 1 := by rw [← z0]; simp [A, G, show 0 < n by omega, ι]; exact f0
      have tr : c n (Fp * H) - c n (A ^ p) = (p : ℚ_[p]) * c n (F p) := by
        rw [← fp, ← map_sub, ← geom_sum₂_mul, mul_comm, coeff_mul, sum_eq_single (n, 0)]
        · rw [z0]; simp [f0, a0, mul_comm]; simp [A, G]
        · intro x hx ne; have := ma.mp hx
          rw [show c x.1 (F p - A) = 0 by simp [A, G, show x.1 < n by grind, ι]; exact sub_self _, zero_mul]
        · simp
      refine le_of_mul_le_mul_left ?_ (inv_pos.mpr p0)
      rw [mul_one]; conv_lhs => rw [← norm_p, ← norm_mul]
      rw [← tr, ← sub_sub_sub_cancel_right _ _ (c n Fp), sub_eq_add_neg]
      refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [coeff_mul, ← add_sum_erase _ _ (ma (a := (n, 0)) |>.mpr (add_zero n)), z0, c0 h0, mul_one, add_sub_cancel_left]
        refine ns (by positivity) fun x hx => ?_
        have ⟨ne, hm⟩ := mem_erase.mp hx; rw [ma] at hm
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (bH x.2 (by grind))
        rw [coeff_expand]; split_ifs
        · exact ih _ (by have := div_le_self x.1 p; grind)
        · simp
      · rw [norm_neg]
        obtain ⟨y, hy⟩ : (p : ℤ_[p]) ∣ c n (G ^ p) - c n Gp := by
          rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
            RingHom.mem_ker, map_sub, sub_eq_zero, ← coeff_map, ← coeff_map, map_pow, map_expand]
          simpa [expand, show frobenius (ZMod p) p = .id _ from RingHom.ext ZMod.pow_card] using
            congrArg (c n) (MvPowerSeries.map_frobenius_expand p z (f := G.map PadicInt.toZMod)).symm
        rw [show c n (A ^ p) - c n Fp = ι (c n (G ^ p) - c n Gp) by
          rw [map_sub, ← map_pow, coeff_map]; congr 1; simp only [Fp, Gp, coeff_expand]; split_ifs
          · have : n / p < n := div_lt_self (by omega) P.one_lt; simp [G, this, ι]; rfl
          · simp, hy, map_mul, map_natCast, norm_mul, norm_p]
        exact mul_le_of_le_one_right (by positivity) y.2

end

lemma n2 : ∀ n, ‖c n (F 2)‖ = (2 : ℝ) ^ (n ^ 2 + v 2 n) := by
  have hd : d⁄dX ℚ_[2] (F 2) = F 2 * d⁄dX ℚ_[2] (E 2) := by rw [mF, de l0]
  have h2 : ‖(2 : ℚ_[2])‖ = 2⁻¹ := norm_p
  have dl j : c j (d⁄dX ℚ_[2] (E 2)) = ((2 : ℚ_[2]) ^ (j + 1) ^ 2)⁻¹ := by
    rw [coeff_derivative]; simp [E, logSeries]; field_simp [cast_add_one_ne_zero]
  exact fun n => Nat.strongRecOn n fun n ih => by
    rcases n with _ | m
    · rw [z0, f0]; simp
    · have hc := congrArg norm (congrArg (c m) hd)
      simp only [coeff_derivative, coeff_mul, ← add_sum_erase _ _ (ma (a := (0, m)) |>.mpr (zero_add m)),
        z0, f0, one_mul, dl, norm_mul, ← cast_add_one] at hc
      rw [nn (add_one_ne_zero m), mul_inv_eq_iff_eq_mul₀ (by positivity)] at hc
      have h1 : ‖((2 : ℚ_[2]) ^ (m + 1) ^ 2)⁻¹‖ = 2 ^ (m + 1) ^ 2 := by simp [h2]
      rw [hc, pow_add]; congr 1; rw [← h1]
      refine (fun {a y} (h : ‖y‖ < ‖a‖) => (norm_add_eq_max_of_norm_ne_norm h.ne').trans (max_eq_left h.le)) ?_
      rw [h1]
      refine (ns (by positivity : (0 : ℝ) ≤ 2 ^ ((m + 1) ^ 2 - 1)) fun x hx => ?_).trans_lt
        (pow_lt_pow_right₀ (by norm_num) (sub_one_lt (by positivity)))
      have ⟨ne, hm⟩ := mem_erase.mp hx; rw [ma] at hm
      have x1 : 1 ≤ x.1 := by grind
      rw [norm_mul, ih x.1 (by grind)]; simp [h2, ← pow_add]
      have : v 2 x.1 < x.1 := Nat.lt_two_pow_self.trans_le (le_of_dvd (by grind) pow_padicValNat_dvd)
      gcongr; norm_num; exact le_sub_one_of_lt (by nlinarith)

end

theorem OMA.solution : type_of% @OMA.S_oeis_a174490.main := by
  intro n hn; set q := c n expSeries
  rw [A006519, ← pow_add]
  refine eq_of_factorization_eq q.den_nz (by positivity) fun p => ?_
  rw [factorization_pow, prime_two.factorization]
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [factorization_def _ hp]
    have hq : ‖c n (F p)‖ = ‖(q.num : ℚ_[p])‖ / ‖(q.den : ℚ_[p])‖ := by
      conv_lhs => rw [F, coeff_map, show c n expSeries = q from rfl, ← Rat.num_div_den q]
      simp
    have hm : p ∣ q.den → ‖(q.num : ℚ_[p])‖ = 1 := fun hd =>
      norm_intCast_eq_one_iff.mpr (Int.isCoprime_iff_nat_coprime.mpr (by simpa using q.reduced.coprime_dvd_right hd))
    rcases eq_or_ne p 2 with rfl | p2
    · have h2 := hq.symm.trans (n2 n)
      have d2 : 2 ∣ q.den := by
        by_contra h; rw [n1.mpr (hp.coprime_iff_not_dvd.mpr h), div_one] at h2
        linarith [norm_int_le_one (p := 2) q.num,
          one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by positivity : n ^ 2 + v 2 n ≠ 0)]
      simpa [hm d2, nn q.den_nz] using h2
    · have hp1 := hq ▸ np (p := p) p2 n
      simp [p2]; right; intro hd
      rw [hm hd, div_le_one (norm_pos_iff.mpr (by exact_mod_cast q.den_nz))] at hp1
      linarith [norm_natCast_lt_one_iff.mpr hd]
  · simp [factorization_eq_zero_of_not_prime _ hp, show p ≠ 2 by grind [prime_two]]
