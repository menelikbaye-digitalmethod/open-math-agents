import OMAStatements.S_oeis_a266949

/-!
Complete proof of both A266949 conjectures: positivity for n >= 1 and
strict increase for n >= 5. Credit: 7fff-zip with Codex (gpt-6-astra).

Put F = sum mu(n+1) X^n and D = (1-X)(1-X^2)(1-X^3)(1-2X^4).
The coefficients of F/D vanish in degrees 1 through 4, are negative from
degree 5, and strictly decrease thereafter. Dividing out each successive
factor preserves these properties; this proves both assertions by induction.

For the initial estimate, use the first sixteen Mobius values and mu(n) <= 1.
Coefficientwise comparison is preserved by the nonnegative series
1/((1-X^2)(1-X^3)(1-2X^4)). A finite polynomial certificate proves strict
positivity of the resulting lower bound for (1-X)(1-F/D): its denominator
is (1-X^12)^3(1-8X^12), and a recurrence extends the certified initial
coefficients to all later degrees. All identities and inequalities below
are checked by Lean; no external computation is a proof premise.
-/

namespace MobiusProduct
open PowerSeries

def Nonneg (f : PowerSeries ℤ) : Prop := ∀ n, 0 ≤ coeff n f

def Below (f g : PowerSeries ℤ) : Prop := ∀ n, coeff n f ≤ coeff n g

lemma nonneg_mul {f g : PowerSeries ℤ} (hf : Nonneg f) (hg : Nonneg g) :
    Nonneg (f * g) := by
  intro n
  rw [coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

lemma below_mul {f g r : PowerSeries ℤ} (h : Below f g) (hr : Nonneg r) :
    Below (f * r) (g * r) := by
  intro n
  simp only [coeff_mul]
  exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (h p.1) (hr p.2)

noncomputable def geo (c : ℤ) (d : ℕ) : PowerSeries ℤ :=
  (1 - C c * X ^ d).invOfUnit 1

lemma geo_cancel (c : ℤ) {d : ℕ} (hd : 0 < d) :
    (1 - C c * X ^ d) * geo c d = 1 := by
  apply mul_invOfUnit
  simp [ne_of_gt hd]

lemma geo_zero (c : ℤ) (d : ℕ) : coeff 0 (geo c d) = 1 := by
  simp [geo, coeff_zero_eq_constantCoeff]

lemma coeff_factor (f : PowerSeries ℤ) (c : ℤ) (d n : ℕ) :
    coeff n ((1 - C c * X ^ d) * f) =
      coeff n f - c * if d ≤ n then coeff (n-d) f else 0 := by
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_pow_mul']

lemma geo_coeff (c : ℤ) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n (geo c d) = (if n = 0 then 1 else 0) +
      c * if d ≤ n then coeff (n-d) (geo c d) else 0 := by
  have h := congrArg (coeff n) (geo_cancel c hd)
  rw [coeff_factor, coeff_one] at h
  linarith

lemma geo_nonneg {c : ℤ} (hc : 0 ≤ c) {d : ℕ} (hd : 0 < d) : Nonneg (geo c d) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [geo_coeff c hd]
    apply add_nonneg
    · split_ifs <;> norm_num
    · apply mul_nonneg hc
      split_ifs with h
      · exact ih _ (by omega)
      · exact le_rfl

lemma coeff_mul_ge {f g : PowerSeries ℤ} (hf : Nonneg f) (hg : Nonneg g)
    (h0 : coeff 0 g = 1) (n : ℕ) : coeff n f ≤ coeff n (f*g) := by
  rw [coeff_mul]
  have h := Finset.single_le_sum (s := Finset.HasAntidiagonal.antidiagonal n)
    (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g)
    (fun p _ => mul_nonneg (hf p.1) (hg p.2))
    (show (n,0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  simpa [h0] using h

def Good (m : ℕ) (f : PowerSeries ℤ) : Prop :=
  coeff 0 f = 1 ∧
  (∀ n, 0 < n → n < m → coeff n f = 0) ∧
  (∀ n, m ≤ n → coeff n f < 0) ∧
  (∀ n, m ≤ n → coeff (n+1) f < coeff n f)

lemma divide_coeff (f : PowerSeries ℤ) (c : ℤ) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    coeff n (f * geo c m) = coeff n f +
      c * if m ≤ n then coeff (n-m) (f * geo c m) else 0 := by
  have he : (1 - C c * X ^ m) * (f * geo c m) = f := by
    calc
      _ = f * ((1 - C c * X ^ m) * geo c m) := by ring
      _ = f := by rw [geo_cancel c hm, mul_one]
  have h := congrArg (coeff n) he
  rw [coeff_factor] at h
  linarith

lemma good_divide {m : ℕ} (hm : 0 < m) {f : PowerSeries ℤ} (hf : Good m f) :
    Good (m+1) (f * geo (-coeff m f) m) := by
  let c := -coeff m f
  let g := f * geo c m
  have hc : 0 < c := neg_pos.mpr (hf.2.2.1 m le_rfl)
  have h0 : coeff 0 g = 1 := by
    change coeff 0 (f * geo c m) = 1
    rw [coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      hf.1, geo_zero, mul_one]
  have hz (n : ℕ) (hn : 0 < n) (hnm : n ≤ m) : coeff n g = 0 := by
    by_cases h : n = m
    · subst n
      rw [show g = f * geo c m from rfl, divide_coeff f c hm, if_pos le_rfl,
        Nat.sub_self]
      change coeff m f + c * coeff 0 g = 0
      rw [h0]
      dsimp [c]
      ring
    · rw [show g = f * geo c m from rfl, divide_coeff f c hm,
        if_neg (by omega), mul_zero, add_zero]
      exact hf.2.1 n hn (by omega)
  have hall (n : ℕ) (hn : 0 < n) :
      coeff n g ≤ 0 ∧ coeff (n+1) g ≤ coeff n g ∧
      (m < n → coeff n g < 0 ∧ coeff (n+1) g < coeff n g) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hnm : n ≤ m
      · rw [hz n hn hnm]
        by_cases hnext : n+1 ≤ m
        · rw [hz (n+1) (by omega) hnext]
          exact ⟨le_rfl, le_rfl, by omega⟩
        · have he : n = m := by omega
          subst n
          have hrec := divide_coeff f c hm (m+1)
          change coeff (m+1) g = _ at hrec
          rw [if_pos (by omega), show m+1-m = 1 by omega, hz 1 (by omega) hm,
            mul_zero, add_zero] at hrec
          rw [hrec]
          exact ⟨le_rfl, le_of_lt (hf.2.2.1 _ (by omega)), by omega⟩
      · have hsmall : 0 < n-m ∧ n-m < n := by omega
        have hprev := ih (n-m) hsmall.2 hsmall.1
        have hrec := divide_coeff f c hm n
        have hnext := divide_coeff f c hm (n+1)
        change coeff n g = _ at hrec
        change coeff (n+1) g = _ at hnext
        rw [if_pos (by omega)] at hrec hnext
        have hs : n+1-m = (n-m)+1 := by omega
        rw [hs] at hnext
        have hneg : coeff n g < 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) hprev.1
          have := hf.2.2.1 n (by omega)
          linarith
        have hlt : coeff (n+1) g < coeff n g := by
          have := mul_le_mul_of_nonneg_left hprev.2.1 (le_of_lt hc)
          have := hf.2.2.2 n (by omega)
          linarith
        exact ⟨le_of_lt hneg, le_of_lt hlt, fun _ => ⟨hneg,hlt⟩⟩
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro n hn hnm
    exact hz n hn (by omega)
  · intro n hn
    exact ((hall n (by omega)).2.2 (by omega)).1
  · intro n hn
    exact ((hall n (by omega)).2.2 (by omega)).2
end MobiusProduct

namespace MobiusProduct
open PowerSeries

noncomputable def polyList : List ℤ → PowerSeries ℤ
  | [] => 0
  | a :: l => C a + X * polyList l

lemma coeff_polyList (l : List ℤ) (n : ℕ) :
    coeff n (polyList l) = l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => simp [polyList]
  | cons a l ih =>
    cases n with
    | zero => simp [polyList]
    | succ n =>
      simp only [polyList, map_add, coeff_C, coeff_succ_X_mul, ih,
        List.getElem?_cons_succ, Nat.succ_ne_zero, if_false, zero_add]

lemma polyList_zero (l : List ℤ) (n : ℕ) (h : l.length ≤ n) :
    coeff n (polyList l) = 0 := by
  rw [coeff_polyList, List.getElem?_eq_none h]
  rfl

lemma polyList_nonneg (l : List ℤ) (h : ∀ a ∈ l, 0 ≤ a) : Nonneg (polyList l) := by
  intro n
  rw [coeff_polyList]
  by_cases hn : n < l.length
  · rw [List.getElem?_eq_getElem hn]
    exact h _ (List.getElem_mem hn)
  · rw [List.getElem?_eq_none (by omega)]
    exact le_rfl

noncomputable def muPrefix : PowerSeries ℤ := polyList [1, -1, -1, 0, -1, 1, -1, 0, 0, 1, -1, 0, -1, 1, 1, 0]

noncomputable def den : PowerSeries ℤ := polyList [1, -1, -1, 0, -1, 3, 1, 0, -2, -2, 2]

noncomputable def upperNum : PowerSeries ℤ := polyList [1, -2, 0, 1, -1, 2, -2, 1, 0, 1, -2, 1, -1, 2, 0, -1, 1]

noncomputable def posNum : PowerSeries ℤ := polyList [0, 0, 0, 0, 0, 2, 0, -2, -2, -1, 6, -3, 1, -2, 0, 1, -1]

noncomputable def scale : PowerSeries ℤ := polyList [1, 1, 2, 3, 6, 7, 11, 14, 22, 26, 36, 44, 52, 62, 74, 82, 90, 102, 108, 116, 114, 120, 114, 112, 107, 101, 88, 83, 72, 59, 49, 38, 32, 22, 18, 12, 8, 4, 4]

noncomputable def certNum : PowerSeries ℤ := polyList [0, 0, 0, 0, 0, 2, 2, 2, 2, 5, 9, 5, 9, 13, 22, 13, 23, 5, 26, 5, 25, -2, -3, -6, -8, -44, -58, -56, -82, -62, -122, -90, -144, -113, -137, -133, -155, -109, -122, -113, -105, -113, -70, -85, -51, -58, -37, -34, -14, -28, -10, -12, -4, 0, -4]

noncomputable def certStart : PowerSeries ℤ := polyList [0, 0, 0, 0, 0, 2, 2, 2, 2, 5, 9, 5, 9, 13, 22, 13, 23, 21, 42, 21, 41, 38, 69, 34, 64, 60, 118, 48, 102, 106, 214, 78, 184, 191, 415, 139, 357, 371, 822, 271, 711, 735, 1642, 539, 1421, 1470, 3283, 1078, 2842, 2940, 6566, 2156, 5684, 5880, 13132]

noncomputable def certTail : PowerSeries ℤ := polyList [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4312, 11368, 11760, 26264, 8624, 22736, 23520, 52528, 17248, 45472, 47040, 105056]

lemma den_eq : den = (1-X)*(1-X^2)*(1-X^3)*(1-2*X^4) := by
  norm_num [den, polyList]
  ring

lemma upperNum_eq : upperNum = (1-X)*muPrefix + X^16 := by
  norm_num [upperNum, muPrefix, polyList]
  ring

lemma posNum_eq : posNum = (1-X)*den - upperNum := by
  norm_num [posNum, upperNum, den, polyList]
  ring

lemma den_scale : den*scale = (1-X^12)^3*(1-8*X^12) := by
  norm_num [den, scale, polyList]
  ring

lemma certNum_eq : certNum = posNum*scale := by
  norm_num [certNum, posNum, scale, polyList]
  ring

lemma cert_split : certNum = (1-8*X^12)*certStart + certTail := by
  norm_num [certNum, certStart, certTail, polyList]
  ring

noncomputable def certG : PowerSeries ℤ := certStart + certTail * geo 8 12

lemma certG_cancel : (1-8*X^12)*certG = certNum := by
  have h := geo_cancel 8 (show 0 < 12 by omega)
  norm_num at h
  rw [cert_split, certG, mul_add]
  rw [show (1-8*X^12)*(certTail*geo 8 12) =
    certTail*((1-8*X^12)*geo 8 12) by ring, h, mul_one]

lemma certG_nonneg : Nonneg certG := by
  have hG : Nonneg certStart := polyList_nonneg _ (by decide)
  have hH : Nonneg certTail := polyList_nonneg _ (by decide)
  intro n
  rw [certG, map_add]
  exact add_nonneg (hG n) (nonneg_mul hH (geo_nonneg (by norm_num) (by omega)) n)

lemma certG_small (n : ℕ) (hn : n < 55) : coeff n certG = coeff n certStart := by
  have hH (i : ℕ) (hi : i < 55) : coeff i certTail = 0 := by
    interval_cases i <;> norm_num [certTail, coeff_polyList]
  rw [certG, map_add, coeff_mul]
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff p.1 certTail * coeff p.2 (geo 8 12) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [hH p.1 (by omega), zero_mul]
  rw [hsum, add_zero]

lemma certG_pos (n : ℕ) (hn : 5 ≤ n) : 0 < coeff n certG := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 55
    · rw [certG_small n hsmall]
      interval_cases n <;> norm_num [certStart, coeff_polyList]
    · have hN : coeff n certNum = 0 := polyList_zero _ _ (by simpa [certNum] using hsmall)
      have h := congrArg (coeff n) certG_cancel
      change coeff n ((1-C 8*X^12)*certG) = _ at h
      rw [coeff_factor, if_pos (by omega), hN] at h
      have := ih (n-12) (by omega) (by omega)
      linarith

noncomputable def certE : PowerSeries ℤ := certG * (geo 1 12)^3

lemma certE_nonneg : Nonneg certE := by
  have hg := geo_nonneg (c := 1) (by omega) (d := 12) (by omega)
  simpa [certE, pow_succ] using nonneg_mul certG_nonneg
    (nonneg_mul (nonneg_mul hg hg) hg)

lemma certE_pos (n : ℕ) (hn : 5 ≤ n) : 0 < coeff n certE := by
  have hg := geo_nonneg (c := 1) (by omega) (d := 12) (by omega)
  have hp : Nonneg ((geo 1 12)^3) := by
    simpa [pow_succ] using nonneg_mul (nonneg_mul hg hg) hg
  have h0 : coeff 0 ((geo 1 12)^3) = 1 := by
    simp [coeff_zero_eq_constantCoeff, geo]
  exact lt_of_lt_of_le (certG_pos n hn) (coeff_mul_ge certG_nonneg hp h0 n)
end MobiusProduct

namespace MobiusProduct
open PowerSeries

lemma leading_mul {f g : PowerSeries ℤ} {m : ℕ} (hm : 0 < m)
    (hf : coeff 0 f = 1) (hg : coeff 0 g = 1)
    (hz : ∀ i, 0 < i → i < m → coeff i g = 0) :
    coeff m (f*g) = coeff m f + coeff m g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i f * coeff j g), Finset.sum_range_succ]
  have hsum : ∑ i ∈ Finset.range m, coeff i f * coeff (m-i) g = coeff m g := by
    rw [Finset.sum_eq_single 0]
    · simp [hf]
    · intro b hb hb0
      rw [hz _ (by have := Finset.mem_range.mp hb; omega) (by omega), mul_zero]
    · intro h
      exact False.elim (h (by simpa using hm))
  rw [hsum]
  simp [hg, add_comm]

noncomputable def F : PowerSeries ℤ := mk fun n => ArithmeticFunction.moebius (n+1)
noncomputable def smallR : PowerSeries ℤ := geo 1 2 * geo 1 3 * geo 2 4
noncomputable def baseR : PowerSeries ℤ := geo 1 1 * smallR
noncomputable def upperF : PowerSeries ℤ := muPrefix + X^16 * geo 1 1

lemma smallR_nonneg : Nonneg smallR := by
  exact nonneg_mul (nonneg_mul (geo_nonneg (by omega) (by omega))
    (geo_nonneg (by omega) (by omega))) (geo_nonneg (by omega) (by omega))

lemma baseR_nonneg : Nonneg baseR :=
  nonneg_mul (geo_nonneg (by omega) (by omega)) smallR_nonneg

lemma den_baseR : den*baseR = 1 := by
  have h1 := geo_cancel 1 (show 0 < 1 by omega)
  have h2 := geo_cancel 1 (show 0 < 2 by omega)
  have h3 := geo_cancel 1 (show 0 < 3 by omega)
  have h4 := geo_cancel 2 (show 0 < 4 by omega)
  norm_num at h1 h2 h3 h4
  rw [den_eq, baseR, smallR]
  calc
    _ = ((1-X)*geo 1 1)*((1-X^2)*geo 1 2)*
      ((1-X^3)*geo 1 3)*((1-2*X^4)*geo 2 4) := by ring
    _ = 1 := by rw [h1,h2,h3,h4]; norm_num

lemma baseR_scale : baseR = scale * (geo 1 12)^3 * geo 8 12 := by
  have h1 := geo_cancel 1 (show 0 < 12 by omega)
  have h8 := geo_cancel 8 (show 0 < 12 by omega)
  norm_num at h1 h8
  have hs : den*(scale*(geo 1 12)^3*geo 8 12) = 1 := by
    calc
      _ = (den*scale)*((geo 1 12)^3*geo 8 12) := by ring
      _ = ((1-X^12)*geo 1 12)^3*((1-8*X^12)*geo 8 12) := by rw [den_scale]; ring
      _ = 1 := by rw [h1,h8]; norm_num
  calc
    baseR = baseR*1 := by ring
    _ = baseR*(den*(scale*(geo 1 12)^3*geo 8 12)) := by rw [hs]
    _ = (den*baseR)*(scale*(geo 1 12)^3*geo 8 12) := by ring
    _ = _ := by rw [den_baseR,one_mul]

lemma certE_eq : certE = (1-X)-upperNum*baseR := by
  have h8 := geo_cancel 8 (show 0 < 12 by omega)
  norm_num at h8
  have hN : certNum*geo 8 12 = certG := by
    rw [cert_split]
    calc
      _ = certStart*((1-8*X^12)*geo 8 12)+certTail*geo 8 12 := by ring
      _ = certG := by rw [h8,mul_one]; rfl
  calc
    certE = (certNum*geo 8 12)*(geo 1 12)^3 := by rw [hN]; rfl
    _ = ((1-X)*den-upperNum)*(scale*(geo 1 12)^3*geo 8 12) := by
      rw [certNum_eq,posNum_eq]; ring
    _ = ((1-X)*den-upperNum)*baseR := by rw [baseR_scale]
    _ = (1-X)-upperNum*baseR := by
      calc
        _ = (1-X)*(den*baseR)-upperNum*baseR := by ring
        _ = _ := by rw [den_baseR,mul_one]

lemma geo_one_one (n : ℕ) : coeff n (geo 1 1) = 1 := by
  induction n with
  | zero => exact geo_zero 1 1
  | succ n ih =>
    rw [geo_coeff 1 (by omega), if_neg (by omega), if_pos (by omega)]
    simpa using ih

lemma mu_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p.Coprime q) :
    ArithmeticFunction.moebius (p*q) = 1 := by
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    ArithmeticFunction.moebius_apply_prime hp,ArithmeticFunction.moebius_apply_prime hq]
  norm_num

lemma mu_square_dvd {p n : ℕ} (hp : p.Prime) (h : p*p ∣ n) :
    ArithmeticFunction.moebius n = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.mp hs p hp h

lemma moebius_prefix (n : ℕ) (hn : n < 16) :
    coeff n F = coeff n muPrefix := by
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  have h5 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 5)
  have h7 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 7)
  have h11 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 11)
  have h13 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 13)
  have h4 : ArithmeticFunction.moebius 4 = 0 := mu_square_dvd (p := 2) (by norm_num) (by norm_num)
  have h8 : ArithmeticFunction.moebius 8 = 0 := mu_square_dvd (p := 2) (by norm_num) (by norm_num)
  have h9 : ArithmeticFunction.moebius 9 = 0 := mu_square_dvd (p := 3) (by norm_num) (by norm_num)
  have h12 : ArithmeticFunction.moebius 12 = 0 := mu_square_dvd (p := 2) (by norm_num) (by norm_num)
  have h16 : ArithmeticFunction.moebius 16 = 0 := mu_square_dvd (p := 2) (by norm_num) (by norm_num)
  have h6 := mu_pair (p := 2) (q := 3) (by norm_num) (by norm_num) (by norm_num)
  have h10 := mu_pair (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  have h14 := mu_pair (p := 2) (q := 7) (by norm_num) (by norm_num) (by norm_num)
  have h15 := mu_pair (p := 3) (q := 5) (by norm_num) (by norm_num) (by norm_num)
  interval_cases n <;> norm_num [F,muPrefix,coeff_polyList,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16]

lemma F_below_upper : Below F upperF := by
  intro n
  by_cases hn : n < 16
  · simp only [upperF,map_add,coeff_X_pow_mul',if_neg (by omega : ¬16 ≤ n),add_zero]
    exact le_of_eq (moebius_prefix n hn)
  · rw [upperF,map_add,coeff_X_pow_mul',if_pos (by omega),geo_one_one]
    have hp : coeff n muPrefix = 0 := polyList_zero _ _ (by simpa [muPrefix] using hn)
    rw [hp,zero_add]
    simp only [F,coeff_mk]
    exact (abs_le.mp ArithmeticFunction.abs_moebius_le_one).2

lemma baseR_shift : (1-X)*baseR = smallR := by
  have h := geo_cancel 1 (show 0 < 1 by omega)
  norm_num at h
  rw [baseR,← mul_assoc,h,one_mul]

lemma upperF_mul_smallR : upperF*smallR = upperNum*baseR := by
  rw [upperNum_eq,upperF]
  calc
    _ = muPrefix*((1-X)*baseR)+X^16*(geo 1 1*smallR) := by rw [baseR_shift]; ring
    _ = _ := by rw [← baseR]; ring

lemma base_step (n : ℕ) (hn : 5 ≤ n) :
    coeff n (F*baseR) < coeff (n-1) (F*baseR) := by
  have hc := certE_pos n hn
  have hle := below_mul F_below_upper smallR_nonneg n
  rw [upperF_mul_smallR] at hle
  have he : (1-X)*(1-F*baseR) = (1-X)-F*smallR := by
    calc
      _ = (1-X)-F*((1-X)*baseR) := by ring
      _ = _ := by rw [baseR_shift]
  have hcoeff : coeff n ((1-X)*(1-F*baseR)) > 0 := by
    rw [he,map_sub]
    rw [certE_eq,map_sub] at hc
    linarith
  have heq := coeff_factor (1-F*baseR) 1 1 n
  norm_num only [map_one,one_mul,pow_one] at heq
  rw [heq,if_pos (by omega),map_sub,map_sub,coeff_one,coeff_one,
    if_neg (by omega : n ≠ 0),if_neg (by omega : n-1 ≠ 0)] at hcoeff
  linarith

lemma base_zero_const : coeff 0 (F*baseR) = 1 := by
  simp [F,baseR,smallR,geo,coeff_zero_eq_constantCoeff]

lemma den_zero_const : coeff 0 den = 1 := by norm_num [den,coeff_polyList]

lemma F_eq_den_mul : F = den*(F*baseR) := by
  calc
    F = F*1 := by ring
    _ = F*(den*baseR) := by rw [den_baseR]
    _ = _ := by ring

lemma base_zero (n : ℕ) (hn : 0 < n) (hsmall : n < 5) : coeff n (F*baseR) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hm := leading_mul hn den_zero_const base_zero_const
      (fun i hi hin => ih i hin hi (by omega))
    rw [← F_eq_den_mul] at hm
    have hfd : coeff n F = coeff n den := by
      rw [moebius_prefix n (by omega)]
      interval_cases n <;> norm_num [muPrefix,den,coeff_polyList]
    linarith

lemma base_good : Good 5 (F*baseR) := by
  refine ⟨base_zero_const,base_zero,?_,?_⟩
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have := base_step 5 (by omega)
      have hz := base_zero 4 (by omega) (by omega)
      norm_num at this
      linarith
    | succ n hn ih =>
      have := base_step (n+1) (by omega)
      simpa using lt_trans this ih
  · intro n hn
    simpa using base_step (n+1) (by omega)
end MobiusProduct

namespace MobiusProduct
open PowerSeries OMA.S_oeis_a266949

lemma Q_const (m : ℕ) : (Q m).coeff 0 = 1 := by
  induction m with
  | zero => simp [Q]
  | succ m ih => simp [Q, Polynomial.mul_coeff_zero, ih]

lemma Q_step (m : ℕ) (hm : 0 < m) :
    Q m = Q (m-1)*(1-Polynomial.C (a m)*Polynomial.X^m) := by
  cases m with
  | zero => omega
  | succ m => simp [Q,a]

lemma Q_step_series (m : ℕ) (hm : 0 < m) :
    (Q m : PowerSeries ℤ) = (Q (m-1) : PowerSeries ℤ)*(1-C (a m)*X^m) := by
  rw [Q_step m hm]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

lemma Q_one : Q 1 = 1 - Polynomial.X := by
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X,Q,h2]

lemma Q_two : Q 2 = 1-Polynomial.X-Polynomial.X^2+Polynomial.X^3 := by
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  rw [Q,Q_one]
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X,h3]
  ring

lemma Q_three : Q 3 = 1-Polynomial.X-Polynomial.X^2+Polynomial.X^4+
    Polynomial.X^5-Polynomial.X^6 := by
  have h4 : ArithmeticFunction.moebius 4 = 0 := mu_square_dvd (p := 2) (by norm_num) (by norm_num)
  rw [Q,Q_two]
  norm_num [Polynomial.coeff_one,Polynomial.coeff_X,h4]
  ring

lemma Q_four : (Q 4 : PowerSeries ℤ) = den := by
  have h5 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 5)
  have hcast : ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 := by
    rw [show (2 : Polynomial ℤ) = 1+1 by ring]
    simp only [Polynomial.coe_add, Polynomial.coe_one]
    ring
  have hpoly : Q 4 = (1-Polynomial.X)*(1-Polynomial.X^2)*
      (1-Polynomial.X^3)*(1-2*Polynomial.X^4) := by
    rw [Q,Q_three]
    norm_num [Polynomial.coeff_one,Polynomial.coeff_X,h5]
    ring_nf; simp
  rw [hpoly,den_eq]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow, Polynomial.coe_X, hcast]

lemma a_small (n : ℕ) (hn : 1 ≤ n) (hn4 : n ≤ 4) : 0 < a n := by
  have h2 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 2)
  have h3 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 3)
  have h4 : ArithmeticFunction.moebius 4 = 0 := mu_square_dvd (p := 2) (by norm_num) (by norm_num)
  have h5 := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 5)
  have h0 : Q 0 = 1 := rfl
  interval_cases n <;> norm_num [Polynomial.coeff_one,Polynomial.coeff_X,a,Q_one,Q_two,Q_three,h0,h2,h3,h4,h5]

lemma coordinate {m : ℕ} (hm : 0 < m) {r : PowerSeries ℤ}
    (hr : Good m r) (he : F = (Q (m-1) : PowerSeries ℤ)*r) :
    a m = -coeff m r := by
  have h := leading_mul hm
    (f := (Q (m-1) : PowerSeries ℤ)) (g := r)
    (by simpa using Q_const (m-1)) hr.1 hr.2.1
  rw [← he,F,coeff_mk,Polynomial.coeff_coe] at h
  dsimp [a]
  linarith

lemma advance {m : ℕ} (hm : 0 < m) {r : PowerSeries ℤ}
    (hr : Good m r) (he : F = (Q (m-1) : PowerSeries ℤ)*r) :
    Good (m+1) (r*geo (a m) m) ∧
      F = (Q m : PowerSeries ℤ)*(r*geo (a m) m) := by
  have ha := coordinate hm hr he
  constructor
  · rw [ha]
    exact good_divide hm hr
  · rw [Q_step_series m hm,he]
    have hc := geo_cancel (a m) hm
    calc
      _ = (Q (m-1) : PowerSeries ℤ)*r*1 := by ring
      _ = (Q (m-1) : PowerSeries ℤ)*r*((1-C (a m)*X^m)*geo (a m) m) := by rw [hc]
      _ = _ := by ring

lemma residual_exists (m : ℕ) (hm : 5 ≤ m) :
    ∃ r : PowerSeries ℤ, Good m r ∧ F = (Q (m-1) : PowerSeries ℤ)*r := by
  induction m,hm using Nat.le_induction with
  | base =>
    refine ⟨F*baseR,base_good,?_⟩
    norm_num
    rw [Q_four]
    exact F_eq_den_mul
  | succ m hm ih =>
    obtain ⟨r,hr,he⟩ := ih
    refine ⟨r*geo (a m) m,?_⟩
    simpa using advance (by omega : 0 < m) hr he

theorem full_result : (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
    (∀ n : ℕ, 5 ≤ n → a n < a (n+1)) := by
  constructor
  · intro n hn
    by_cases hsmall : n ≤ 4
    · exact a_small n hn hsmall
    · obtain ⟨r,hr,he⟩ := residual_exists n (by omega)
      rw [coordinate (by omega) hr he]
      exact neg_pos.mpr (hr.2.2.1 n le_rfl)
  · intro n hn
    obtain ⟨r,hr,he⟩ := residual_exists n hn
    have hadv := advance (by omega : 0 < n) hr he
    have hc := coordinate (by omega : 0 < n+1) hadv.1 (by simpa using hadv.2)
    have hz : coeff 1 (r*geo (a n) n) = 0 := hadv.1.2.1 1 (by omega) (by omega)
    have hnext := divide_coeff r (a n) (by omega : 0 < n) (n+1)
    rw [if_pos (by omega),show n+1-n = 1 by omega,hz,mul_zero,add_zero] at hnext
    rw [hnext] at hc
    rw [coordinate (by omega) hr he,hc]
    exact neg_lt_neg (hr.2.2.2 n le_rfl)
end MobiusProduct

theorem OMA.solution : type_of% @OMA.S_oeis_a266949.main :=
  MobiusProduct.full_result
