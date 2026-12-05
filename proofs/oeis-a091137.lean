import OMAStatements.S_oeis_a091137

open PowerSeries OMA.S_oeis_a091137

namespace A091137

def evalAt {A : Type*} [Zero A] [Add A] [Mul A] (lift : ℚ → A) (s : A) (l : List ℚ) : A :=
  l.foldr (fun c v => lift c + v * s) 0

def dilogCoeff (k : ℕ) : ℚ :=
  if k = 0 then 0 else 1 / (k : ℚ)^2

lemma coeff_dilog (k : ℕ) : coeff k Li2 = dilogCoeff k := by
  simp [Li2, dilogCoeff]

-- Compute the first n coefficients of a polynomial evaluated at Li2 by Horner's rule.
-- Multiplication by Li2 needs only n terms of the tail to produce n + 1 terms.
def truncated : List ℚ → ℕ → List ℚ
  | [], n => List.replicate n 0
  | _ :: _, 0 => []
  | c :: cs, n + 1 =>
    let t := truncated cs n
    c :: (List.range n).map (fun d =>
      ∑ i ∈ Finset.range (d+1), t[i]?.getD 0 * dilogCoeff (d+1-i))

lemma truncated_correct (l : List ℚ) (n k : ℕ) (hk : k < n) :
    (truncated l n)[k]?.getD 0 = coeff k (evalAt C Li2 l) := by
  induction l generalizing n k with
  | nil => simp [truncated, evalAt, hk]
  | cons c cs ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => simp [truncated, evalAt, Li2]
      | succ k =>
        have hkn : k < n := by omega
        simp only [truncated, List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range,
          hkn, ↓reduceIte, Option.map_some, Option.getD_some, evalAt, List.foldr_cons, map_add,
          coeff_C, Nat.succ_ne_zero, ↓reduceIte, zero_add, coeff_mul]
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        rw [Finset.sum_range_succ (n := k+1)]
        simp only [Nat.sub_self, coeff_dilog, dilogCoeff, ↓reduceIte, mul_zero, add_zero]
        apply Finset.sum_congr rfl
        intro i hi
        have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hkn
        rw [ih n i hin]
        rfl

lemma subst_eval (G : PowerSeries ℚ) (hG : HasSubst G) (l : List ℚ) :
    subst G (evalAt C Li2 l) = evalAt C (subst G Li2) l := by
  induction l with
  | nil => simp [evalAt, ← coe_substAlgHom hG]
  | cons c cs ih =>
    change subst G (C c + evalAt C Li2 cs * Li2) = C c + evalAt C (subst G Li2) cs * subst G Li2
    rw [subst_add hG, subst_mul hG, ih, subst_C]
    rfl

lemma coeff_eval_X (l : List ℚ) (k : ℕ) :
    coeff k (evalAt C X l) = l[k]?.getD 0 := by
  induction l generalizing k with
  | nil => simp [evalAt]
  | cons c cs ih =>
    cases k with
    | zero => simp [evalAt]
    | succ k => simpa [evalAt, coeff_C] using ih k

-- Coefficients of the candidate inverse, in ascending degree.
def candidate : List ℚ :=
  [0,
   1,
   -1 / 4,
   1 / 72,
   -1 / 576,
   -31 / 86400,
   -149 / 1036800,
   -18037 / 304819200,
   -125603 / 4877107200,
   -15378773 / 1316818944000,
   -144065407 / 26336378880000,
   -50282519563 / 19120211066880000,
   -592707361157 / 458885065605120000,
   -10517655043142537 / 16285830978325708800000,
   -149494445818650643 / 456003267393119846400000,
   -6919202954568084197 / 41040294065380786176000000,
   -115155499397311076323 / 1313289410092185157632000000,
   -524398853815982603636501 / 11386219185499245316669440000000,
   -10002251936908712755556719 / 409903890677972831400099840000000,
   -80973569237735566589786739653 / 6214962790459424069688313774080000000,
   -1741380554002284638339615872987 / 248598511618376962787532550963200000000,
   -6528564732632417289628459200690647 / 1722787685515352352117600578174976000000000,
   -156280022714757185212212743130026653 / 75802658162675503493174425439698944000000000,
   -15955628439419616258693521898697368893 / 14152802176960708711019742726212026368000000000]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma check_values : truncated candidate 24 = 0 :: 1 :: List.replicate 22 0 := by
  decide +kernel

lemma agreement : (X : PowerSeries ℚ)^24 ∣ X - evalAt C Li2 candidate := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [map_sub, sub_eq_zero, ← truncated_correct candidate 24 k hk, check_values, coeff_X]
  rcases k with _ | _ | k
  · rfl
  · rfl
  · have h : k < 22 := by omega
    simp only [Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte, List.getElem?_cons_succ]
    simp only [List.getElem?_replicate, h, ↓reduceIte, Option.getD_some]

-- Substituting G in the congruence gives agreement modulo G^24. Since X divides G,
-- this also gives agreement modulo X^24.
lemma inverse_coeff (G : PowerSeries ℚ) (h0 : constantCoeff G = 0) (hs : subst G Li2 = X) :
    coeff 23 G = candidate[23]?.getD 0 := by
  have hg := HasSubst.of_constantCoeff_zero' h0
  obtain ⟨v, hv⟩ := agreement
  have h := congrArg (subst G) hv
  rw [subst_sub hg, subst_X hg, subst_eval G hg, hs, subst_mul hg, subst_pow hg,
    subst_X hg] at h
  have hd : G^24 ∣ G - evalAt C X candidate := ⟨_, h⟩
  have hd' := (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h0) 24).trans hd
  have hz := X_pow_dvd_iff.mp hd' 23 (by decide)
  simpa [sub_eq_zero, coeff_eval_X] using hz

end A091137

open A091137

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a091137.main) := by
  intro claim
  have h0 : constantCoeff Li2 = 0 := by simp [Li2]
  have h1 : IsUnit (coeff 1 Li2) := by simp [Li2]
  let G := Li2.substInvOfIsUnit h1
  have hg0 : constantCoeff G = 0 := constantCoeff_substInvOfIsUnit Li2 h1
  have hs : subst G Li2 = X := subst_substInvOfIsUnit_right Li2 h0 h1
  have he := claim G hg0 hs 22
  rw [show 22 + 1 = 23 by rfl, inverse_coeff G hg0 hs] at he
  have hd : ((Nat.factorial 23 : ℚ) * candidate[23]?.getD 0).den = 547454472117564211200000 := by
    decide +kernel
  have ha : a 22 = 9306726025998591590400000 := by decide +kernel
  rw [hd, ha] at he
  norm_num at he
