import FormalConjectures.OEIS.«368630»

namespace OMA.A368630
open PowerSeries
open OeisA368630

lemma constantCoeff_subst_of_zero (F G : ℚ⟦X⟧) (hG : G.constantCoeff = 0) :
    constantCoeff (F.subst G) = F.constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (.of_constantCoeff_zero' hG),
    finsum_eq_single (a := 0)]
  · simp [coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [coeff_zero_eq_constantCoeff, hG, hn]

/-- The auxiliary equations imply the source equation. -/
theorem auxiliary_original {F B : ℚ⟦X⟧} (hB0 : B.constantCoeff = 1)
    (hB : B = F.subst (X * B ^ 2)) (hF : F = (exp ℚ).subst (X * B ^ 3)) :
    F.constantCoeff = 1 ∧ F.subst (X * F⁻¹ ^ 2) = (exp ℚ).subst (X * F) := by
  let H : ℚ⟦X⟧ := X * B ^ 2
  have hH0 : H.constantCoeff = 0 := by simp [H]
  have hH : HasSubst H := .of_constantCoeff_zero' hH0
  have hF0 : F.constantCoeff = 1 := by rw [hF, constantCoeff_subst_of_zero _ _ (by simp)]; simp
  have hFu : F.constantCoeff ≠ 0 := by simp [hF0]
  let G : ℚ⟦X⟧ := X * F⁻¹ ^ 2
  have hG : HasSubst G := .of_constantCoeff_zero' (by simp [G])
  have hFB : F.subst H = B := hB.symm
  have hi : B * (F⁻¹).subst H = 1 := by
    rw [← hFB, ← subst_mul hH, PowerSeries.mul_inv_cancel F hFu, ← coe_substAlgHom hH, map_one]
  have hGH : G.subst H = X := by
    dsimp [G]
    rw [subst_mul hH, subst_X hH, subst_pow hH]
    change (X * B ^ 2) * subst H F⁻¹ ^ 2 = X
    rw [mul_assoc, ← mul_pow, hi, one_pow, mul_one]
  have hHG : H.subst G = X := by
    have hu : IsUnit (H.coeff 1) := by simp [H, hB0]
    let J := H.substInvOfIsUnit hu
    have hj : H.subst J = X := subst_substInvOfIsUnit_right H hH0 hu
    have hJ : HasSubst J := HasSubst.substInvOfIsUnit H hu
    have he := congrArg (fun K : ℚ⟦X⟧ => K.subst J) hGH
    rw [subst_comp_subst_apply hH hJ, hj, X_subst, subst_X hJ] at he
    simpa only [he] using hj
  have hBG : B.subst G = F := by
    rw [hB, subst_comp_subst_apply hH hG, hHG, X_subst]
  refine ⟨hF0, ?_⟩
  have hK : HasSubst (X * B ^ 3) := .of_constantCoeff_zero' (by simp)
  have he := congrArg (fun K : ℚ⟦X⟧ => K.subst G) hF
  rw [subst_comp_subst_apply hK hG, subst_mul hG, subst_X hG, subst_pow hG, hBG] at he
  rw [he]
  congr 1
  dsimp [G]
  calc
    X * F⁻¹ ^ 2 * F ^ 3 = X * (F⁻¹ * F) ^ 2 * F := by ring
    _ = X * F := by simp [PowerSeries.inv_mul_cancel F hFu]

namespace Cs
variable {R : Type*}

/-- A coefficient operator is causal if output $n$ only uses input indices below $n$. -/
def IsCausal (T : (ℕ → R) → ℕ → R) : Prop :=
  ∀ n a b, (∀ k, k < n → a k = b k) → T a n = T b n

/-- Coefficient recursion for a causal operator. -/
def fP (T : (ℕ → R) → ℕ → R) (seed : ℕ → R) (n : ℕ) : R :=
  T (fun k => if _h : k < n then fP T seed k else seed k) n
termination_by n

lemma fP_eq (T : (ℕ → R) → ℕ → R) (hT : IsCausal T) (seed : ℕ → R)
    (n : ℕ) : fP T seed n = T (fP T seed) n := by
  rw [fP]
  apply hT
  intro k hk
  simp [hk]

end Cs

namespace Hurwitz
open Finset
variable {R : Type*} [CommRing R]
/-- Differentiation shifts an EGF coefficient sequence. -/
def shift (a : ℕ → R) (n : ℕ) := a (n + 1)
/-- The EGF pr, recursively specified by its constant term and the pr rule. -/
def pr (a b : ℕ → R) : ℕ → R
  | 0 => a 0 * b 0
  | n + 1 => pr (shift a) b n + pr a (shift b) n
@[simp] lemma pr_zero (a b : ℕ → R) : pr a b 0 = a 0 * b 0 := rfl
lemma pr_succ (a b : ℕ → R) (n : ℕ) :
    pr a b (n + 1) = pr (shift a) b n + pr a (shift b) n := rfl
lemma pr_comm (a b : ℕ → R) : pr a b = pr b a := by
  funext n
  induction n generalizing a b with
  | zero => simp [mul_comm]
  | succ n ih => rw [pr_succ, pr_succ, ih (shift a) b, ih a (shift b), add_comm]
lemma map_pr {S : Type*} [CommRing S] (φ : R →+* S) (a b : ℕ → R) :
    φ ∘ pr a b = pr (φ ∘ a) (φ ∘ b) := by
  funext n
  change φ (pr a b n) = pr (φ ∘ a) (φ ∘ b) n
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    change φ (pr (shift a) b n + pr a (shift b) n) = _
    rw [map_add, ih, ih]
    rfl

/-- Derivatives at zero, rather than ordinary coefficients. -/
noncomputable def jt (F : ℚ⟦X⟧) (n : ℕ) : ℚ := n.factorial * F.coeff n
lemma jt_zero (F : ℚ⟦X⟧) : jt F 0 = F.constantCoeff := by simp [jt]
lemma jt_derivative (F : ℚ⟦X⟧) : jt (derivative ℚ F) = shift (jt F) := by
  funext n
  simp only [jt, shift, coeff_derivative, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring
lemma jt_add (F G : ℚ⟦X⟧) : jt (F + G) = jt F + jt G := by
  funext n
  simp [jt, mul_add]
lemma jt_pr (F G : ℚ⟦X⟧) : jt (F * G) = pr (jt F) (jt G) := by
  funext n
  induction n generalizing F G with
  | zero => simp [jt_zero]
  | succ n ih =>
    change shift (jt (F * G)) n = _
    rw [← jt_derivative, (derivative ℚ).leibniz]
    simp only [smul_eq_mul]
    rw [jt_add]
    simp only [Pi.add_apply, pr_succ]
    rw [ih, ih, jt_derivative, jt_derivative]
    rw [pr_comm (jt G) (shift (jt F)), add_comm]

lemma jt_egf (a : ℕ → ℤ) : jt (egf a) = Int.castRingHom ℚ ∘ a := by
  funext n
  simp only [jt, egf, coeff_mk, Function.comp_apply, Int.coe_castRingHom]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

def uS : ℕ → R := fun n => if n = 0 then 1 else 0
lemma jt_X_mul_succ (F : ℚ⟦X⟧) (n : ℕ) :
    jt (X * F) (n + 1) = (n + 1) * jt F n := by
  simp only [jt, coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  ring

lemma pr_congr (a b c d : ℕ → R) (n : ℕ)
    (ha : ∀ k ≤ n, a k = c k) (hb : ∀ k ≤ n, b k = d k) :
    pr a b n = pr c d n := by
  induction n generalizing a b c d with
  | zero => simp [ha 0 le_rfl, hb 0 le_rfl]
  | succ n ih =>
    rw [pr_succ, pr_succ]
    congr 1
    · apply ih
      · exact fun k hk => ha _ (by omega)
      · exact fun k hk => hb k (by omega)
    · apply ih
      · exact fun k hk => ha k (by omega)
      · exact fun k hk => hb _ (by omega)

/-- Powers in the integer EGF algebra. -/
def pw (a : ℕ → R) : ℕ → ℕ → R
  | 0 => uS
  | k + 1 => pr (pw a k) a

lemma pw_congr (a b : ℕ → R) (k n : ℕ) (h : ∀ i ≤ n, a i = b i) :
    pw a k n = pw b k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    apply pr_congr
    · intro i hi; exact ih i (fun j hj => h j (hj.trans hi))
    · exact h

lemma map_pw {S : Type*} [CommRing S] (φ : R →+* S) (a : ℕ → R) (k : ℕ) :
    φ ∘ pw a k = pw (φ ∘ a) k := by
  induction k with
  | zero => funext n; simp [pw, uS, Function.comp_apply]
  | succ k ih => change φ ∘ pr (pw a k) a = _; rw [map_pr, ih]; rfl

/-- Rational series reconstructed from its derivatives at zero. -/
noncomputable def qe (a : ℕ → ℚ) : ℚ⟦X⟧ := mk fun n => a n / n.factorial

lemma jt_qe (a : ℕ → ℚ) : jt (qe a) = a := by
  funext n
  simp only [jt, qe, coeff_mk]
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

lemma jt_injective : Function.Injective jt := by
  intro F G h
  ext n
  have he := congrFun h n
  exact mul_left_cancel₀ (by exact_mod_cast n.factorial_ne_zero) he

lemma jt_one : jt (1 : ℚ⟦X⟧) = uS := by
  funext n
  cases n <;> simp [jt, uS]

lemma jt_pow (F : ℚ⟦X⟧) (k : ℕ) : jt (F ^ k) = pw (jt F) k := by
  induction k with
  | zero => simpa [pw] using jt_one
  | succ k ih => rw [pow_succ, jt_pr, ih]; rfl

/-- Finite ordinary coefficient formula for substitution by $xD(x)$. -/
theorem coeff_subst_X_mul (F D : ℚ⟦X⟧) (n : ℕ) :
    coeff n (F.subst (X * D)) =
      ∑ k ∈ range (n + 1), coeff k F * coeff (n - k) (D ^ k) := by
  classical
  have hg : HasSubst (X * D) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hg]
  have hs : Function.support (fun k : ℕ => coeff k F • coeff n ((X * D) ^ k)) ⊆
      (range (n + 1) : Set ℕ) := by
    intro k hk
    by_contra hkn
    have hle : ¬k ≤ n := fun hk => hkn (mem_range.mpr (by omega))
    exact hk (by simp [mul_pow, coeff_X_pow_mul', hle])
  rw [finsum_eq_sum_of_support_subset _ hs]
  apply sum_congr rfl
  intro k hk
  have hle : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp [mul_pow, coeff_X_pow_mul', hle, smul_eq_mul]

/-- The finite substitution formula with factorials absorbed into integer EGF coefficients. -/
theorem jt_subst_X_mul (F D : ℚ⟦X⟧) (n : ℕ) :
    jt (F.subst (X * D)) n =
      ∑ k ∈ range (n + 1), (n.choose k : ℚ) * jt F k * jt (D ^ k) (n - k) := by
  simp only [jt, coeff_subst_X_mul, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hf : (n.factorial : ℚ) = n.choose k * (k.factorial : ℚ) * (n - k).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  rw [hf]
  ring

/-- Integral EGF substitution by $xD(x)$. -/
def cp (a d : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ range (n + 1), (n.choose k : R) * a k * pw d k (n - k)

lemma map_cp {S : Type*} [CommRing S] (φ : R →+* S) (a d : ℕ → R) :
    φ ∘ cp a d = cp (φ ∘ a) (φ ∘ d) := by
  funext n
  simp only [cp, Function.comp_apply, map_sum, map_mul, map_natCast]
  apply sum_congr rfl
  intro k hk
  rw [← map_pw]
  rfl

/-- The EGF coefficients of the derivative of $xC(x)$. -/
def lD (c : ℕ → R) (n : ℕ) : R := (n + 1) * c n

def eO (c a : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => pr a (lD c) n

lemma eO_causal (c : ℕ → R) : Cs.IsCausal (eO c) := by
  intro n a b h
  cases n with
  | zero => rfl
  | succ n =>
    apply pr_congr
    · exact fun k hk => h k (by omega)
    · intro k hk; rfl

/-- Integral EGF exponential $\exp(xC(x))$, defined without division. -/
def eS (c : ℕ → R) : ℕ → R :=
  Cs.fP (eO c) 0

lemma eS_zero (c : ℕ → R) : eS c 0 = 1 := by
  exact Cs.fP_eq _ (eO_causal c) 0 0

lemma eS_succ (c : ℕ → R) (n : ℕ) :
    eS c (n + 1) = pr (eS c) (lD c) n := by
  exact Cs.fP_eq _ (eO_causal c) 0 (n + 1)

lemma eS_congr (a b : ℕ → R) (n : ℕ) (h : ∀ k < n, a k = b k) :
    eS a n = eS b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [eS_zero, eS_zero]
    | succ n =>
      rw [eS_succ, eS_succ]
      apply pr_congr
      · intro k hk
        apply ih k (by omega)
        intro j hj
        exact h j (hj.trans (by omega))
      · intro k hk
        simp only [lD]
        rw [h k (by omega)]

lemma map_eS {S : Type*} [CommRing S] (φ : R →+* S) (c : ℕ → R) :
    φ ∘ eS c = eS (φ ∘ c) := by
  funext n
  change φ (eS c n) = eS (φ ∘ c) n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [eS_zero]
    | succ n =>
      rw [eS_succ, eS_succ]
      change (φ ∘ pr (eS c) (lD c)) n = _
      rw [map_pr]
      apply pr_congr
      · exact fun k hk => ih k (by omega)
      · intro k hk
        simp [lD, Function.comp_apply]

lemma jt_lD (c : ℕ → ℚ) :
    jt (derivative ℚ (X * qe c)) = lD c := by
  funext n
  rw [jt_derivative]
  change jt (X * qe c) (n + 1) = _
  rw [jt_X_mul_succ, jt_qe]
  rfl

/-- Identification of the division-free exponential with the rational exponential series. -/
theorem jt_exp_X_qe (c : ℕ → ℚ) :
    jt ((exp ℚ).subst (X * qe c)) = eS c := by
  let G : ℚ⟦X⟧ := X * qe c
  let E : ℚ⟦X⟧ := (exp ℚ).subst G
  have hG0 : G.constantCoeff = 0 := by simp [G]
  have hG : HasSubst G := HasSubst.of_constantCoeff_zero' hG0
  have hd : derivative ℚ E = E * derivative ℚ G := by
    dsimp [E]
    rw [derivative_subst hG, derivative_exp]
  have he0 : jt E 0 = 1 := by
    rw [jt_zero]
    exact (constantCoeff_subst_of_zero (exp ℚ) G hG0).trans (by simp)
  have hr (n : ℕ) : jt E (n + 1) = pr (jt E) (lD c) n := by
    change shift (jt E) n = _
    rw [← jt_derivative, hd, jt_pr]
    change pr (jt E) (jt (derivative ℚ (X * qe c))) n = _
    rw [jt_lD]
  funext n
  change jt E n = eS c n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [he0, eS_zero]
    | succ n =>
      rw [hr, eS_succ]
      apply pr_congr
      · exact fun k hk => ih k (by omega)
      · intro k hk; rfl

lemma egf_pw (b : ℕ → ℤ) (k : ℕ) : egf (pw b k) = egf b ^ k := by
  apply jt_injective
  rw [jt_egf, jt_pow, jt_egf, map_pw]

lemma egf_cp (a d : ℕ → ℤ) :
    egf (cp a d) = (egf a).subst (X * egf d) := by
  apply jt_injective
  rw [jt_egf, map_cp]
  funext n
  rw [jt_subst_X_mul]
  simp only [cp, jt_egf, jt_pow]

lemma egf_eS (c : ℕ → ℤ) :
    egf (eS c) = (exp ℚ).subst (X * egf c) := by
  apply jt_injective
  change jt (egf (eS c)) = jt ((exp ℚ).subst (X * qe (Int.castRingHom ℚ ∘ c)))
  rw [jt_egf, map_eS, jt_exp_X_qe]

def aO (b : ℕ → ℤ) : ℕ → ℤ := cp (eS (pw b 3)) (pw b 2)

lemma aO_causal : Cs.IsCausal aO := by
  intro n a b h
  unfold aO cp
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  cases k with
  | zero => simp [pw, eS_zero]
  | succ k =>
    have he : eS (pw a 3) (k + 1) = eS (pw b 3) (k + 1) := by
      apply eS_congr
      intro i hi
      apply pw_congr
      exact fun j hj => h j (by omega)
    have hp : pw (pw a 2) (k + 1) (n - (k + 1)) =
        pw (pw b 2) (k + 1) (n - (k + 1)) := by
      apply pw_congr
      intro i hi
      apply pw_congr
      exact fun j hj => h j (by omega)
    rw [he, hp]

end Hurwitz

namespace Source
open Hurwitz

def b : ℕ → ℤ := Cs.fP aO 0
def a : ℕ → ℤ := eS (pw b 3)

lemma b_fixed : aO b = b :=
  funext fun n => (Cs.fP_eq _ aO_causal 0 n).symm

lemma constructed_spec : IsGeneratingSequence a := by
  apply auxiliary_original (B := egf b)
  · have hb : b 0 = 1 := by
      rw [← congrFun b_fixed 0]
      simp [aO, cp, pw, uS, eS_zero]
    simp [egf, constantCoeff_mk, hb]
  · conv_lhs => rw [← b_fixed]
    change egf (cp a (pw b 2)) = _
    rw [egf_cp, egf_pw]
  · rw [a, egf_eS, egf_pw]

end Source

end OMA.A368630

open PowerSeries OMA.A368630 OeisA368630 in
theorem OMA.solution : type_of% @OeisA368630.a_1 := by
  have hs : IsGeneratingSequence a := Classical.epsilon_spec ⟨Source.a, Source.constructed_spec⟩
  have h0 := hs.1
  have h := congrArg (coeff 1) hs.2
  norm_num [Hurwitz.coeff_subst_X_mul, Finset.sum_range_succ,
    coeff_zero_eq_constantCoeff, constantCoeff_inv, h0, coeff_one, coeff_exp] at h
  exact_mod_cast (show (a 1 : ℚ) = 1 by simpa [egf] using h)
