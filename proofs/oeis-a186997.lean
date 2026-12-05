import OMAStatements.S_oeis_a186997

import Mathlib

namespace CatalanValuations

open PowerSeries Finset

noncomputable section

abbrev Series := PowerSeries ℤ

def catalanGF : Series := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

@[simp] theorem coeff_catalanGF (n : ℕ) : coeff n catalanGF = (catalan n : ℤ) := by
  simp [catalanGF, coeff_map]

@[simp] theorem constant_catalanGF : constantCoeff catalanGF = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_catalanGF, catalan_zero]
  rfl

theorem catalanGF_eq : catalanGF = 1 + X * catalanGF ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa [catalanGF, map_add, map_pow, map_mul, add_comm, mul_comm] using h.symm

def scaled : Series := rescale 2 catalanGF
def y : Series := X * scaled
def z : Series := y^2 * catalanGF.subst (y^2)
def model : Series := scaled - X * scaled^2 * catalanGF.subst (y^2)

theorem y_zero : constantCoeff y = 0 := by simp [y]

theorem hy_subst : HasSubst (y^2) :=
  HasSubst.of_constantCoeff_zero' (by simp [y_zero])

theorem y_eq : y = X + 2*y^2 := by
  have h := congrArg (rescale (2 : ℤ)) catalanGF_eq
  simp only [map_add, map_one, map_mul, map_pow, rescale_X, map_ofNat] at h
  have h' : scaled = 1 + 2*X*scaled^2 := h
  unfold y
  linear_combination X * h'

theorem z_eq : z = y^2 + z^2 := by
  have h := congrArg (subst (y^2)) catalanGF_eq
  have hone : (1 : Series).subst (y^2) = 1 := by rw [← coe_substAlgHom hy_subst, map_one]
  simp only [subst_add hy_subst, hone, subst_mul hy_subst, subst_X hy_subst,
    subst_pow hy_subst] at h
  unfold z
  linear_combination y^2 * h

theorem model_mul_X : X * model = y-z := by
  unfold model z y
  rw [mul_pow]
  ring

theorem model_eq : model = 1 + X*model^3 + X^2*model^4 := by
  have hB : X*(y-z) = X^2 + (y-z)^3 + (y-z)^4 := by
    have hx : (X : Series) = y*(1-2*y) := by linear_combination -y_eq
    have hz : y^2 = z-z^2 := by linear_combination -z_eq
    have hs : (y-z)^2 = z*(1-2*y) := by linear_combination hz
    have ht : y-z-X = (y-z)*(y+z) := by linear_combination y_eq + hz
    have hu : y*(y+z) = z*(1+y-z) := by linear_combination hz
    have hprod : X*(y-z)*(y+z) = (y-z)^3 + (y-z)^4 := calc
      X*(y-z)*(y+z) = (y-z)*((1-2*y)*(y*(y+z))) := by rw [hx]; ring
      _ = (y-z)*(z*(1-2*y))*(1+y-z) := by rw [hu]; ring
      _ = _ := by rw [← hs]; ring
    linear_combination hprod + X*ht
  have hx : (X : Series)^2 ≠ 0 := pow_ne_zero _ X_ne_zero
  apply mul_left_cancel₀ hx
  calc
    X^2*model = X*(X*model) := by ring
    _ = X^2 + (X*model)^3 + (X*model)^4 := by rw [model_mul_X, hB]
    _ = _ := by ring

theorem model_unique (A : Series) (hA : A = 1 + X*A^3 + X^2*A^4) : A = model := by
  let Q := 1 - X*(A^2+A*model+model^2) -
    X^2*(A^3+A^2*model+A*model^2+model^3)
  have hu : constantCoeff Q = 1 := by simp [Q]
  have hne : Q ≠ 0 := by intro h; simp [h] at hu
  have he : (A-model)*Q = 0 := by
    unfold Q
    linear_combination hA - model_eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne)

def term (n k : ℕ) : ℤ :=
  (catalan k : ℤ) * 2^(n+1-2*(k+1)) * coeff (n+1-2*(k+1)) (catalanGF^(2*(k+1)))

theorem coeff_z (n : ℕ) : coeff (n+1) z = ∑ k ∈ range ((n+1)/2), term n k := by
  have hz : z = ((X : Series)*catalanGF).subst (y^2) := by
    rw [subst_mul hy_subst, subst_X hy_subst]; rfl
  rw [hz, coeff_subst' hy_subst]
  simp only [smul_eq_mul]
  rw [finsum_eq_finsetSum_of_support_subset (s := range ((n+1)/2+1))]
  · rw [sum_range_succ' (f := fun d => coeff d (X*catalanGF) * coeff (n+1) ((y^2)^d))]
    simp only [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X,
      zero_mul, add_zero]
    apply sum_congr rfl
    intro k hk
    have hk' : 2*(k+1) ≤ n+1 := by simp only [mem_range] at hk; omega
    simp only [coeff_succ_X_mul, coeff_catalanGF, ← pow_mul, y, mul_pow,
      coeff_X_pow_mul', hk', if_pos, scaled, ← map_pow, coeff_rescale, term]
    ring
  · intro k hk
    change k ∈ range ((n+1)/2+1)
    simp only [mem_range]
    by_contra! h
    apply hk
    change coeff k (X*catalanGF) * coeff (n+1) ((y^2)^k) = 0
    rw [← pow_mul, y, mul_pow, coeff_X_pow_mul', if_neg (by omega), mul_zero]

theorem coeff_model (n : ℕ) :
    coeff n model = 2^n * (catalan n : ℤ) - ∑ k ∈ range ((n+1)/2), term n k := by
  have h := congrArg (coeff (n+1)) model_mul_X
  rw [coeff_succ_X_mul, map_sub, y, coeff_succ_X_mul, scaled, coeff_rescale,
    coeff_catalanGF, coeff_z] at h
  exact h

end

end CatalanValuations

namespace CatalanValuations

open PowerSeries Finset

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def v (n : ℕ) := padicValNat 2 (catalan n)

theorem catalan_nonzero (n : ℕ) : catalan n ≠ 0 := by
  intro h
  have hh := succ_mul_catalan_eq_centralBinom n
  rw [h, mul_zero] at hh
  exact Nat.centralBinom_ne_zero n hh.symm

theorem catalan_adjacent (n : ℕ) :
    (n+2)*catalan (n+1) = 2*(2*n+1)*catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom n, ← succ_mul_catalan_eq_centralBinom (n+1)] at h
  apply mul_left_cancel₀ (show n+1 ≠ 0 by omega)
  linear_combination h

theorem odd_val (n : ℕ) : padicValNat 2 (2*n+1) = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  omega

theorem v_succ (n : ℕ) : padicValNat 2 (n+2) + v (n+1) = 1 + v n := by
  have h := congrArg (padicValNat 2) (catalan_adjacent n)
  rw [padicValNat.mul (by omega) (catalan_nonzero _),
    padicValNat.mul (by omega) (catalan_nonzero _),
    padicValNat.mul (by decide) (by omega), padicValNat_self, odd_val, add_zero] at h
  exact h

theorem v_grow {i j : ℕ} (h : i ≤ j) : v j ≤ v i + (j-i) := by
  induction j with
  | zero => rw [show i = 0 by omega]; omega
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e]; omega
    · have hprev := ih (by omega)
      have hnext := v_succ j
      omega

theorem v_le (n : ℕ) : v n ≤ n := by
  have h := v_grow (i := 0) (j := n) (Nat.zero_le _)
  simpa [v, catalan_zero] using h

theorem v_odd (n : ℕ) : v (2*n+1) = v n := by
  induction n with
  | zero => simp [v, catalan_zero, catalan_one]
  | succ n ih =>
    have h₁ := v_succ (2*n+1)
    have h₂ := v_succ (2*n+2)
    have h₃ := v_succ n
    rw [show 2*n+1+2 = 2*(n+1)+1 by omega, odd_val] at h₁
    rw [show 2*n+2+2 = 2*(n+2) by omega, padicValNat.mul (by decide) (by omega),
      padicValNat_self] at h₂
    rw [show 2*n+1+1 = 2*n+2 by omega, ih] at h₁
    rw [show 2*(n+1)+1 = 2*n+2+1 by omega]
    omega

theorem special_coeff_even (f : PowerSeries ℤ) : (2 : ℤ) ∣ coeff 3 (f^2) := by
  have h : Finset.HasAntidiagonal.antidiagonal (3 : ℕ) = {(0,3),(1,2),(2,1),(3,0)} := by
    decide +kernel
  rw [pow_two, coeff_mul, h]
  use coeff 0 f * coeff 3 f + coeff 1 f * coeff 2 f
  simp [Finset.sum_insert]
  ring

theorem exact_sub_of_extra {a b : ℤ} {k : ℕ}
    (ha : a ≠ 0) (hv : padicValInt 2 a = k) (hb : (2 : ℤ)^(k+1) ∣ b) :
    padicValInt 2 (b-a) = k := by
  have ha1 : ¬ (2 : ℤ)^(k+1) ∣ a := by
    rw [show (2:ℤ) = ((2:ℕ):ℤ) by rfl, padicValInt_dvd_iff, hv]
    omega
  have ha0 : (2 : ℤ)^k ∣ a := hv ▸ padicValInt_dvd (p := 2) a
  have hb0 : (2 : ℤ)^k ∣ b := (pow_dvd_pow 2 (by omega)).trans hb
  have hdiff : (2 : ℤ)^k ∣ b-a := dvd_sub hb0 ha0
  have hnot : ¬ (2 : ℤ)^(k+1) ∣ b-a := by
    intro h
    have hh := dvd_sub hb h
    rw [show b-(b-a) = a by ring] at hh
    exact ha1 hh
  have hne : b-a ≠ 0 := by
    intro h
    exact hnot (h ▸ dvd_zero _)
  rw [show (2:ℤ) = ((2:ℕ):ℤ) by rfl, padicValInt_dvd_iff] at hdiff hnot
  omega

theorem pow_catalan_dvd (k d e : ℕ) (h : e ≤ v k + d) (a : ℤ) :
    (2 : ℤ)^e ∣ (catalan k : ℤ) * 2^d * a := by
  have hcat : (2:ℤ)^v k ∣ (catalan k : ℤ) := by
    simpa [v] using padicValInt_dvd (p := 2) (catalan k : ℤ)
  apply (pow_dvd_pow 2 h).trans
  rw [pow_add]
  exact (mul_dvd_mul hcat (dvd_refl _)).trans (dvd_mul_right _ _)

end CatalanValuations

namespace CatalanValuations

open Finset PowerSeries

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem term_odd_main (m : ℕ) : term (2*m+1) m = (catalan m : ℤ) := by
  have h : 2*m+1+1-2*(m+1) = 0 := by omega
  simp [term, h, coeff_zero_eq_constantCoeff]

theorem term_even_main (m : ℕ) :
    term (2*m+4) (m+1) = ((8*(2*m+1)*catalan m : ℕ) : ℤ) := by
  have h : 2*m+4+1-2*(m+1+1) = 1 := by omega
  have hc : (coeff 1) catalanGF = 1 := by simp [catalan_one]
  simp only [term, h, pow_one, coeff_one_pow, hc, constant_catalanGF, one_pow,
    mul_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have he : ((m : ℤ)+2) * (catalan (m+1) : ℤ) = 2*(2*(m : ℤ)+1)*(catalan m : ℤ) := by
    exact_mod_cast catalan_adjacent m
  linear_combination 4*he

theorem leading_dvd (n d : ℕ) (h : d ≤ n) :
    (2 : ℤ)^d ∣ 2^n * (catalan n : ℤ) :=
  (pow_dvd_pow 2 h).trans (dvd_mul_right _ _)

theorem odd_valuation (m : ℕ) : padicValInt 2 (coeff (2*m+1) model) = v (2*m+1) := by
  rw [v_odd, coeff_model, show (2*m+1+1)/2=m+1 by omega, sum_range_succ,
    sub_add_eq_sub_sub, term_odd_main]
  apply exact_sub_of_extra
  · exact_mod_cast catalan_nonzero m
  · exact padicValInt.of_nat
  · apply dvd_sub
    · exact leading_dvd _ _ (by have := v_le m; omega)
    · apply Finset.dvd_sum
      intro k hk
      have hkm : k < m := mem_range.mp hk
      have hd : 2*m+1+1-2*(k+1) = 2*(m-k) := by omega
      have hstep := v_grow (i := k) (j := m) (by omega)
      unfold term
      rw [hd]
      exact pow_catalan_dvd k _ _ (by omega) _

theorem term_even_tail (m k : ℕ) (hk : k ≤ m) : (2 : ℤ)^(v m+4) ∣ term (2*m+4) k := by
  by_cases he : k=m
  · subst k
    have hd : 2*m+4+1-2*(m+1) = 3 := by omega
    unfold term
    rw [hd]
    have hc : (2 : ℤ) ∣ coeff 3 (catalanGF^(2*(m+1))) := by
      rw [show 2*(m+1)=(m+1)*2 by omega, pow_mul]
      exact special_coeff_even _
    obtain ⟨b, hb⟩ := hc
    rw [hb, ← mul_assoc]
    have h : (catalan m : ℤ)*2^3*2*b = (catalan m : ℤ)*2^4*b := by ring
    rw [h]
    exact pow_catalan_dvd m 4 _ (by omega) _
  · have hd : 2*m+4+1-2*(k+1) = 2*(m-k)+3 := by omega
    have hstep := v_grow hk
    unfold term
    rw [hd]
    exact pow_catalan_dvd k _ _ (by omega) _

theorem even_valuation (m : ℕ) :
    padicValInt 2 (coeff (2*m+4) model) = 3 + v m := by
  rw [coeff_model, show (2*m+4+1)/2=m+1+1 by omega, sum_range_succ,
    sub_add_eq_sub_sub, term_even_main]
  apply exact_sub_of_extra
  · exact_mod_cast (mul_ne_zero (by omega) (catalan_nonzero m) :
      (8*(2*m+1)*catalan m : ℕ) ≠ 0)
  · rw [padicValInt.of_nat, padicValNat.mul (by omega) (catalan_nonzero m),
      padicValNat.mul (by decide) (by omega), odd_val, add_zero,
      show (8:ℕ)=2^3 by decide, padicValNat.prime_pow]
    rfl
  · rw [show 3+v m+1 = v m+4 by omega]
    apply dvd_sub
    · exact leading_dvd _ _ (by have := v_le m; omega)
    · exact Finset.dvd_sum fun k hk => term_even_tail m k (by simpa using mem_range.mp hk)

/-- Both valuation formulas for the coefficients of the OEIS generating function. -/
theorem conjectures (A : PowerSeries ℤ) (hA : A = 1 + X*A^3 + X^2*A^4) :
    (∀ n : ℕ, padicValInt 2 (coeff (2*n+1) A) = padicValNat 2 (catalan (2*n+1))) ∧
    (∀ n : ℕ, 2 ≤ n →
      padicValInt 2 (coeff (2*n) A) = 3 + padicValNat 2 (catalan (n-2))) := by
  rw [model_unique A hA]
  refine ⟨odd_valuation, ?_⟩
  intro n hn
  rw [show 2*n = 2*(n-2)+4 by omega]
  exact even_valuation (n-2)


end CatalanValuations

theorem OMA.solution : type_of% @OMA.S_oeis_a186997.main :=
  CatalanValuations.conjectures
