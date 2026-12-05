import OMAStatements.S_oeis_a362407

/-!
Complete proof of the numerator conjecture A362407 for all n>=0.
Credit: 7fff-zip with Codex (gpt-6-astra).

This self-contained proof reuses the valuation argument developed for
A362406, published on the author's proof branch at commit
5c501725746ac5dc3b2c5d4ad6d2ebbac5a0f18d. It imports no A362406 submission.
The half-angle substitution yields a coupled quadratic recurrence.
A weighted 2-adic comparison with Fuss-Catalan coefficients proves
v_2([X^(2n+1)] F)=s_2(3n+1)-4n-2, hence odd reduced numerators.
The generic Lagrange-inversion helper has its own source attribution below.
An additional induction proves nonnegativity of the quadratic recurrence;
the nonzero valuation result then gives strictly positive coefficients.
Dividing by powers of two preserves these numerators. Kaplan's sign and
its exceptional linear contribution give the stated absolute-value identity.
No finite coefficient check is used as a premise.
-/

open scoped BigOperators PowerSeries
open PowerSeries Finset
noncomputable section
namespace OMA.P_oeis_a362407

-- The binary digit sum, expressed using Legendre's factorial valuation.
def weight (n : ℕ) : ℤ := n - padicValNat 2 n.factorial

lemma weight_pos {n : ℕ} (hn : n ≠ 0) : 0 < weight n := by
  have h := padicValNat_factorial_lt_of_ne_zero 2 hn
  unfold weight
  omega

lemma weight_le (n : ℕ) : weight n ≤ n := by
  unfold weight
  omega

lemma weight_subadd (a b : ℕ) : weight (a+b) ≤ weight a + weight b := by
  have he := congrArg (padicValNat 2) (Nat.add_choose_mul_factorial_mul_factorial a b)
  rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero (by omega))
    (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.choose_ne_zero (by omega)) (Nat.factorial_ne_zero _)] at he
  unfold weight
  simp only [Nat.cast_add]
  omega

lemma weight_double (n : ℕ) : weight (2*n) = weight n := by
  have h := padicValNat_factorial_mul (p := 2) n
  unfold weight
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  omega

lemma weight_double_add_one (n : ℕ) : weight (2*n+1) = weight n+1 := by
  have h := padicValNat_factorial_mul_add (p := 2) (n := 1) n (by decide)
  have h' := padicValNat_factorial_mul (p := 2) n
  unfold weight
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  omega

-- Divisibility includes zero, for which padicValRat has a default value.
def Div2 (e : ℤ) (q : ℚ) : Prop := q=0 ∨ e ≤ padicValRat 2 q

lemma Div2.zero (e : ℤ) : Div2 e 0 := Or.inl rfl

lemma Div2.mono {a b : ℤ} {q : ℚ} (h : Div2 b q) (hab : a ≤ b) : Div2 a q := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hab.trans h)

lemma Div2.add {e : ℤ} {q r : ℚ} (hq : Div2 e q) (hr : Div2 e r) : Div2 e (q+r) := by
  rcases hq with rfl | hq
  · simpa using hr
  rcases hr with rfl | hr
  · simpa only [add_zero] using (show Div2 e q from Or.inr hq)
  by_cases h : q+r=0
  · exact Or.inl h
  · exact Or.inr ((le_min hq hr).trans (padicValRat.min_le_padicValRat_add h))

lemma Div2.neg {e : ℤ} {q : ℚ} (hq : Div2 e q) : Div2 e (-q) := by
  simpa only [Div2, neg_eq_zero, padicValRat.neg] using hq

lemma Div2.sub {e : ℤ} {q r : ℚ} (hq : Div2 e q) (hr : Div2 e r) : Div2 e (q-r) := by
  simpa only [sub_eq_add_neg] using hq.add hr.neg

lemma Div2.mul {a b : ℤ} {q r : ℚ} (hq : Div2 a q) (hr : Div2 b r) : Div2 (a+b) (q*r) := by
  by_cases hq0 : q=0
  · simp only [hq0,zero_mul]; exact Div2.zero _
  by_cases hr0 : r=0
  · simp only [hr0,mul_zero]; exact Div2.zero _
  right
  rw [padicValRat.mul hq0 hr0]
  exact add_le_add (hq.resolve_left hq0) (hr.resolve_left hr0)

lemma Div2.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (e : ℤ)
    (h : ∀ i ∈ s, Div2 e (f i)) : Div2 e (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Div2.zero e
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma div2_nat (n : ℕ) : Div2 0 (n:ℚ) := by
  right
  simp

lemma div2_two : Div2 1 (2:ℚ) := by
  right
  have h := padicValRat.self (by decide : 1 < 2)
  norm_num only [Nat.cast_ofNat] at h
  exact le_of_eq h.symm

lemma Div2.div_odd {e : ℤ} {q : ℚ} (hq : Div2 e q) (n : ℕ) :
    Div2 e (q/(2*n+1:ℕ)) := by
  rcases hq with rfl | hq
  · simp only [zero_div]; exact Div2.zero _
  by_cases hq0 : q=0
  · simp only [hq0,zero_div]; exact Div2.zero _
  right
  rw [padicValRat.div hq0 (by positivity), padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ 2*n+1 by omega), Int.natCast_zero,sub_zero]
  exact hq

lemma valuation_of_close {e : ℤ} {q r : ℚ} (hr : r ≠ 0)
    (hv : padicValRat 2 r=e-1) (hq : Div2 e (q-r)) :
    q ≠ 0 ∧ padicValRat 2 q=e-1 := by
  have hq0 : q ≠ 0 := by
    intro h0
    have h := hq.resolve_left (by simpa [h0] using hr)
    simp only [h0,zero_sub,padicValRat.neg,hv] at h
    omega
  refine ⟨hq0, ?_⟩
  by_cases he : q-r=0
  · rw [sub_eq_zero.mp he,hv]
  have h := padicValRat.add_eq_of_lt (p := 2)
    (show r+(q-r) ≠ 0 by simpa using hq0) hr he
    (show padicValRat 2 r < padicValRat 2 (q-r) by
      have := hq.resolve_left he
      omega)
  simpa [hv] using h

lemma weighted_square_close (f g : PowerSeries ℚ) (r n : ℕ)
    (hclose : ∀ i ≤ n, Div2 (weight (3*i+r)) (coeff i (f-g)))
    (hbase : ∀ i ≤ n, Div2 (weight (3*i+r)-1) (coeff i g)) :
    Div2 (weight (3*n+2*r)) (coeff n (f^2-g^2)) := by
  have he : f^2-g^2=(f-g)*(f+g) := by ring
  rw [he, coeff_mul]
  apply Div2.sum
  rintro ⟨i,j⟩ hij
  have hs := mem_antidiagonal.mp hij
  have hi : i ≤ n := by omega
  have hj : j ≤ n := by omega
  have hsum : Div2 (weight (3*j+r)) (coeff j (f+g)) := by
    have hb := div2_two.mul (hbase j hj)
    have hb' : Div2 (weight (3*j+r)) (2*coeff j g) := by
      convert hb using 1 <;> ring
    have hc := (hclose j hj).add hb'
    convert hc using 1
    simp only [map_add,map_sub]
    ring
  apply ((hclose i hi).mul hsum).mono
  have h := weight_subadd (3*i+r) (3*j+r)
  have hw : 3*i+r+(3*j+r)=3*n+2*r := by omega
  rwa [hw] at h

lemma quadratic_system_close (Q W C D : PowerSeries ℚ)
    (hQ : Q=1+X*W^2) (hW : ∀ n, (2*n+1:ℕ)*coeff n W=coeff n (Q^2))
    (hC : C=1+X*D^2) (hD : D=C^2)
    (hCv : ∀ n, Div2 (weight (3*n+1)-1) (coeff n C))
    (hDv : ∀ n, Div2 (weight (3*n+2)-1) (coeff n D)) :
    ∀ n, Div2 (weight (3*n+1)) (coeff n (Q-C)) ∧
      Div2 (weight (3*n+2)) (coeff n (W-D)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hq : Div2 (weight (3*n+1)) (coeff n (Q-C)) := by
      cases n with
      | zero =>
        simp only [map_sub,hQ,hC,map_add,coeff_zero_eq_constantCoeff_apply,map_mul,
          constantCoeff_X,zero_mul,add_zero,sub_self]
        exact Div2.zero _
      | succ m =>
        have hs := weighted_square_close W D 2 m
          (fun i hi => (ih i (by omega)).2) (fun i _ => hDv i)
        simpa only [hQ,hC,map_sub,map_add,coeff_one,Nat.succ_ne_zero,ite_false,
          zero_add,coeff_succ_X_mul,show 3*(m+1)+1=3*m+2*2 by omega] using hs
    refine ⟨hq, ?_⟩
    have hs := weighted_square_close Q C 1 n (fun i hi => by
      by_cases he : i=n
      · simpa [he] using hq
      · exact (ih i (by omega)).1) (fun i _ => hCv i)
    have hd : Div2 (weight (3*n+2)) ((2:ℚ)*n*coeff n D) := by
      have h := (div2_two.mul (div2_nat n)).mul (hDv n)
      convert h using 1 <;> ring
    have he : coeff n (W-D) =
        (coeff n (Q^2-C^2)-(2:ℚ)*n*coeff n D)/(2*n+1:ℕ) := by
      have hw := hW n
      rw [map_sub,map_sub]
      have hd' : coeff n D=coeff n (C^2) := congrArg (coeff n) hD
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hw ⊢
      apply (eq_div_iff (by positivity)).mpr
      rw [← hd']
      linear_combination hw
    rw [he]
    exact (hs.sub hd).div_odd n

lemma valuation_choose (N k : ℕ) (hk : k ≤ N) :
    (padicValNat 2 (N.choose k):ℤ) = weight k+weight (N-k)-weight N := by
  have he := congrArg (padicValNat 2) (Nat.choose_mul_factorial_mul_factorial hk)
  rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero hk)
    (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    padicValNat.mul (Nat.choose_ne_zero hk) (Nat.factorial_ne_zero _)] at he
  unfold weight
  omega

def catCoeff (n : ℕ) : ℚ := (Nat.choose (4*n+1) n:ℚ)/(4*n+1:ℕ)
def catSquareCoeff (n : ℕ) : ℚ := (Nat.choose (4*n+2) n:ℚ)/(2*n+1:ℕ)

lemma catCoeff_ne_zero (n : ℕ) : catCoeff n ≠ 0 := by
  unfold catCoeff
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))) (by positivity)

lemma catSquareCoeff_ne_zero (n : ℕ) : catSquareCoeff n ≠ 0 := by
  unfold catSquareCoeff
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))) (by positivity)

lemma valuation_catCoeff (n : ℕ) : padicValRat 2 (catCoeff n)=weight (3*n+1)-1 := by
  unfold catCoeff
  rw [padicValRat.div (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))) (by positivity),
    padicValRat.of_nat,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ 4*n+1 by omega),Int.natCast_zero,sub_zero,
    valuation_choose _ _ (by omega),show 4*n+1-n=3*n+1 by omega,
    show 4*n+1=2*(2*n)+1 by omega,weight_double_add_one,weight_double]
  ring

lemma valuation_catSquareCoeff (n : ℕ) :
    padicValRat 2 (catSquareCoeff n)=weight (3*n+2)-1 := by
  unfold catSquareCoeff
  rw [padicValRat.div (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (by omega))) (by positivity),
    padicValRat.of_nat,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ 2*n+1 by omega),Int.natCast_zero,sub_zero,
    valuation_choose _ _ (by omega),show 4*n+2-n=3*n+2 by omega,
    show 4*n+2=2*(2*n+1) by omega,weight_double,weight_double_add_one]
  ring

-- Generic Lagrange inversion adapted from proofs/oeis-a078533.lean,
-- lefttosolve2/open-math-agents snapshot accbec650feb6774a86b87fd32544fea65f433c8.
-- The denominator argument below is independent of that problem.
private lemma coeff_lagrange_vanish (A : PowerSeries ℚ) (r : ℕ) (hr : 1 ≤ r) :
    PowerSeries.coeff r (A ^ (r - 1) * (A - PowerSeries.X * PowerSeries.derivative ℚ A)) = 0 := by
  have hpow : A ^ (r - 1) * A = A ^ r := by
    rw [← pow_succ, show r - 1 + 1 = r by omega]
  have hd : PowerSeries.derivative ℚ (A ^ r) =
      (r : PowerSeries ℚ) * A ^ (r - 1) * PowerSeries.derivative ℚ A :=
    PowerSeries.derivative_pow A r
  have hmul : (r : PowerSeries ℚ) * (A ^ (r - 1) * (A - PowerSeries.X * PowerSeries.derivative ℚ A)) =
      (r : PowerSeries ℚ) * A ^ r - PowerSeries.X * PowerSeries.derivative ℚ (A ^ r) := by
    rw [mul_sub, hpow, mul_sub, hd]; ring
  have hc := congr_arg (PowerSeries.coeff r) hmul
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : PowerSeries.coeff r
      ((r : PowerSeries ℚ) * (A ^ (r - 1) * (A - PowerSeries.X * PowerSeries.derivative ℚ A))) =
      (r : ℚ) * PowerSeries.coeff r (A ^ (r - 1) * (A - PowerSeries.X * PowerSeries.derivative ℚ A)) := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hR1 : PowerSeries.coeff r ((r : PowerSeries ℚ) * A ^ r) = (r : ℚ) * PowerSeries.coeff r (A ^ r) := by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hR2 : PowerSeries.coeff r (PowerSeries.X * PowerSeries.derivative ℚ (A ^ r)) =
      (r : ℚ) * PowerSeries.coeff r (A ^ r) := by
    cases r with
    | zero => omega
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  rw [hL, map_sub, hR1, hR2, sub_self] at hc
  exact (mul_eq_zero.mp hc).resolve_left hr_ne

private lemma coeff_X_pow_mul_lt {R : Type*} [CommSemiring R] (k m : ℕ) (h : m < k)
    (F : PowerSeries R) : PowerSeries.coeff m (PowerSeries.X ^ k * F) = 0 := by
  rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

-- 2. Generalized Lagrange inversion for Φ(U) where U is the compositional inverse of G = X * B (A * B = 1):
-- Given Φ : PowerSeries ℚ and f : ℕ → ℚ with ∀ m ≤ n, ∑ k ∈ range (m+1), f k * coeff m (G^k) = coeff m Φ,
-- we have n * f n = coeff (n - 1) (Φ' * A^n)!
private lemma lagrange_inversion_gen (A B Φ : PowerSeries ℚ) (hAB : A * B = 1)
    (hA0 : PowerSeries.coeff 0 A = 1) (f : ℕ → ℚ)
    (hFG : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), f k * PowerSeries.coeff m ((PowerSeries.X * B) ^ k) =
      PowerSeries.coeff m Φ) :
    ∀ n : ℕ, 1 ≤ n → (n : ℚ) * f n = PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ Φ * A ^ n) := by
  set G : PowerSeries ℚ := PowerSeries.X * B
  intro n hn
  let H : PowerSeries ℚ := ∑ k ∈ Finset.range (n + 1), PowerSeries.C (f k) * G ^ k
  have hH_agree : ∀ m : ℕ, m ≤ n → PowerSeries.coeff m H = PowerSeries.coeff m Φ := by
    intro m hm
    simp only [H, map_sum, PowerSeries.coeff_C_mul]
    have hsub : ∑ k ∈ Finset.range (n + 1), f k * PowerSeries.coeff m (G ^ k) =
        ∑ k ∈ Finset.range (m + 1), f k * PowerSeries.coeff m (G ^ k) := by
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
      simp only [Finset.mem_range, not_lt] at hk
      have h0 : PowerSeries.coeff m (G ^ k) = 0 := by
        rw [show G ^ k = PowerSeries.X ^ k * B ^ k by simp [G, mul_pow]]
        exact coeff_X_pow_mul_lt k m (by omega) (B ^ k)
      rw [h0, mul_zero]
    rw [hsub]
    exact hFG m
  have hdH_agree : ∀ m : ℕ, m < n →
      PowerSeries.coeff m (PowerSeries.derivative ℚ H) =
      PowerSeries.coeff m (PowerSeries.derivative ℚ Φ) := by
    intro m hm
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hH_agree (m + 1) (by omega)]
  have hmul_rhs : PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ H * A ^ n) =
      PowerSeries.coeff (n - 1) (PowerSeries.derivative ℚ Φ * A ^ n) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => PowerSeries.coeff i (PowerSeries.derivative ℚ H) * PowerSeries.coeff j (A ^ n)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun i j => PowerSeries.coeff i (PowerSeries.derivative ℚ Φ) * PowerSeries.coeff j (A ^ n))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hin : i ≤ n - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hdH_agree i (by omega)]
  have hdH : PowerSeries.derivative ℚ H =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.C ((k : ℚ) * f k) * G ^ (k - 1) * PowerSeries.derivative ℚ G := by
    simp only [H, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
      PowerSeries.derivative_pow, smul_eq_mul]
    have hCk : (k : PowerSeries ℚ) = PowerSeries.C (k : ℚ) := (map_natCast _ k).symm
    rw [hCk, map_mul PowerSeries.C (k : ℚ) (f k)]; ring
  have hG'_A2 : PowerSeries.derivative ℚ G * A ^ 2 = A - PowerSeries.X * PowerSeries.derivative ℚ A := by
    have hdAB := congr_arg (PowerSeries.derivative ℚ) hAB
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, Derivation.map_one_eq_zero] at hdAB
    have hdG : PowerSeries.derivative ℚ G = B + PowerSeries.X * PowerSeries.derivative ℚ B := by
      simp only [G, Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_X, mul_one]
      ring
    calc PowerSeries.derivative ℚ G * A ^ 2
        = B * A ^ 2 + PowerSeries.X * (A * (A * PowerSeries.derivative ℚ B)) := by rw [hdG]; ring
      _ = (A * B) * A + PowerSeries.X * (A * (A * PowerSeries.derivative ℚ B)) := by ring
      _ = A + PowerSeries.X * (A * (A * PowerSeries.derivative ℚ B)) := by rw [hAB, one_mul]
      _ = A + PowerSeries.X * (A * (-B * PowerSeries.derivative ℚ A)) := by
            have : A * PowerSeries.derivative ℚ B = -B * PowerSeries.derivative ℚ A := by
              have : A * PowerSeries.derivative ℚ B + B * PowerSeries.derivative ℚ A = 0 := by
                linear_combination hdAB
              linear_combination this
            rw [this]
      _ = A - PowerSeries.X * ((A * B) * PowerSeries.derivative ℚ A) := by ring
      _ = A - PowerSeries.X * PowerSeries.derivative ℚ A := by rw [hAB, one_mul]
  rw [hdH, Finset.sum_mul, map_sum] at hmul_rhs
  have hterm : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff (n - 1) (PowerSeries.C ((k : ℚ) * f k) * G ^ (k - 1) * PowerSeries.derivative ℚ G * A ^ n) =
      if k = n then (n : ℚ) * f n else 0 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp [show (0 : ℕ) ≠ n by omega]
    · by_cases hkeq : k = n
      · subst hkeq
        simp only [↓reduceIte]
        have hrew : PowerSeries.C ((k : ℚ) * f k) * G ^ (k - 1) * PowerSeries.derivative ℚ G * A ^ k =
            PowerSeries.C ((k : ℚ) * f k) *
              (PowerSeries.X ^ (k - 1) * (B ^ (k - 1) * A ^ (k - 1)) * (PowerSeries.derivative ℚ G * A)) := by
          have hk1 : k - 1 + 1 = k := by omega
          have hAk : A ^ k = A ^ (k - 1) * A := by rw [← pow_succ, hk1]
          rw [hAk, show G ^ (k - 1) = PowerSeries.X ^ (k - 1) * B ^ (k - 1) by simp [G, mul_pow]]
          ring
        have hBA_pow : B ^ (k - 1) * A ^ (k - 1) = 1 := by
          rw [← mul_pow, mul_comm B A, hAB, one_pow]
        rw [hrew, hBA_pow, mul_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        simp only [le_refl, ↓reduceIte, Nat.sub_self]
        have hGA0 : PowerSeries.coeff 0 (PowerSeries.derivative ℚ G * A) = 1 := by
          have h0 := congr_arg (PowerSeries.coeff 0) hG'_A2
          simp only [pow_two, ← mul_assoc, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
            map_sub, PowerSeries.constantCoeff_X, zero_mul, sub_zero] at h0
          rw [PowerSeries.coeff_zero_eq_constantCoeff] at hA0
          rw [hA0, mul_one] at h0
          rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hA0]
          exact h0
        rw [hGA0, mul_one]
      · simp only [hkeq, ↓reduceIte]
        set r := n - k
        have hr : 1 ≤ r := by omega
        have hrew : PowerSeries.C ((k : ℚ) * f k) * G ^ (k - 1) * PowerSeries.derivative ℚ G * A ^ n =
            PowerSeries.C ((k : ℚ) * f k) *
              (PowerSeries.X ^ (k - 1) * (B ^ (k - 1) * A ^ (k - 1)) *
                (A ^ (r - 1) * (PowerSeries.derivative ℚ G * A ^ 2))) := by
          have hAn : A ^ n = A ^ (k - 1) * A ^ (r - 1) * A ^ 2 := by
            rw [← pow_add, ← pow_add, show k - 1 + (r - 1) + 2 = n by omega]
          rw [hAn, show G ^ (k - 1) = PowerSeries.X ^ (k - 1) * B ^ (k - 1) by simp [G, mul_pow]]
          ring
        have hBA_pow : B ^ (k - 1) * A ^ (k - 1) = 1 := by
          rw [← mul_pow, mul_comm B A, hAB, one_pow]
        rw [hrew, hBA_pow, mul_one, hG'_A2, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
        simp only [show k - 1 ≤ n - 1 by omega, ↓reduceIte, show n - 1 - (k - 1) = r by omega]
        rw [coeff_lagrange_vanish A r hr, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (n + 1)) n] at hmul_rhs
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hmul_rhs
  exact hmul_rhs

lemma coeff_subst_finite_zero (f g : PowerSeries ℚ) (hg : constantCoeff g=0) (n : ℕ) :
    coeff n (f.subst g)=∑ k ∈ range (n+1), coeff k f*coeff n (g^k) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hn
  have hnk : n < k := by simpa using hn
  have hd : (X : PowerSeries ℚ)^k ∣ g^k := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) k
  have hz := (X_pow_dvd_iff.mp hd) n hnk
  simp [hz] at hk

def catBase : PowerSeries ℚ := (1+X)^4
def catInput : PowerSeries ℚ := X*catBase⁻¹

lemma catBase_constant : constantCoeff catBase=1 := by simp [catBase]
lemma catInput_constant : constantCoeff catInput=0 := by simp [catInput]
lemma catInput_unit : IsUnit (coeff 1 catInput) := by
  change IsUnit (coeff (0+1) (X*catBase⁻¹))
  rw [coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,catBase_constant,inv_one]
  exact isUnit_one

def catRoot : PowerSeries ℚ := catInput.substInvOfIsUnit catInput_unit
def catSeries : PowerSeries ℚ := 1+catRoot

lemma catRoot_constant : constantCoeff catRoot=0 := by simp [catRoot]
lemma catSeries_constant : constantCoeff catSeries=1 := by simp [catSeries,catRoot_constant]

lemma catRoot_left : catRoot.subst catInput=X :=
  subst_substInvOfIsUnit_left catInput catInput_constant catInput_unit

lemma catRoot_right : catInput.subst catRoot=X :=
  subst_substInvOfIsUnit_right catInput catInput_constant catInput_unit

lemma catSeries_equation : catSeries=1+X*catSeries^4 := by
  have hh := HasSubst.of_constantCoeff_zero' catRoot_constant
  have h1 := catRoot_right
  simp only [catInput,subst_mul hh,subst_X hh] at h1
  have h2 := congrArg (fun f : PowerSeries ℚ => f.subst catRoot)
    (PowerSeries.mul_inv_cancel catBase (by rw [catBase_constant]; norm_num))
  have hOne : (1 : PowerSeries ℚ).subst catRoot=1 := by simpa using subst_C (a := catRoot) (1:ℚ)
  have hbase : catBase.subst catRoot=(1+catRoot)^4 := by
    simp only [catBase,subst_pow hh,subst_add hh,hOne,subst_X hh]
  rw [subst_mul hh,hbase,hOne] at h2
  have he : catRoot=X*catSeries^4 := by
    calc
      catRoot = catRoot*((1+catRoot)^4*(catBase⁻¹).subst catRoot) := by rw [h2,mul_one]
      _ = (catRoot*(catBase⁻¹).subst catRoot)*(1+catRoot)^4 := by ring
      _ = X*catSeries^4 := by rw [h1]; rfl
  exact congrArg (1+·) he

lemma coeff_one_add_X_pow (M k : ℕ) :
    coeff k ((1+X : PowerSeries ℚ)^M)=(Nat.choose M k:ℚ) := by
  have h : (1+X : PowerSeries ℚ)^M = (((1 : Polynomial ℚ)+Polynomial.X)^M).toPowerSeries := by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

lemma catSeries_lagrange (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    (n:ℚ)*coeff n (catSeries^k)=(k:ℚ)*Nat.choose (4*n+k-1) (n-1) := by
  have hG := HasSubst.of_constantCoeff_zero' catInput_constant
  have hOne : (1 : PowerSeries ℚ).subst catInput=1 := by simpa using subst_C (a := catInput) (1:ℚ)
  have hc : (catSeries^k).subst catInput=(1+X)^k := by
    simp only [catSeries,subst_pow hG,subst_add hG,hOne,catRoot_left]
  have hl := lagrange_inversion_gen catBase catBase⁻¹ ((1+X)^k)
    (PowerSeries.mul_inv_cancel catBase (by rw [catBase_constant]; norm_num))
    (by simpa only [coeff_zero_eq_constantCoeff_apply] using catBase_constant)
    (fun i => coeff i (catSeries^k))
    (fun m => by
      change (∑ i ∈ range (m+1), coeff i (catSeries^k)*coeff m (catInput^i)) = _
      rw [← coeff_subst_finite_zero _ _ catInput_constant,hc]) n hn
  have hd : derivative ℚ ((1+X : PowerSeries ℚ)^k) =
      PowerSeries.C (k:ℚ)*(1+X)^(k-1) := by
    rw [derivative_pow,map_add,Derivation.map_one_eq_zero,derivative_X,
      zero_add,mul_one,map_natCast]
  rw [hd,catBase,← pow_mul,mul_assoc,← pow_add,coeff_C_mul,coeff_one_add_X_pow] at hl
  rwa [show k-1+4*n=4*n+k-1 by omega] at hl

lemma catSeries_coeff_formula (k n : ℕ) (hk : 0 < k) :
    (4*n+k:ℕ)*coeff n (catSeries^k)=(k:ℚ)*Nat.choose (4*n+k) n := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,catSeries_constant]
  | succ m =>
    have h := catSeries_lagrange k (m+1) hk (by omega)
    have hb := Nat.add_one_mul_choose_eq (4*(m+1)+k-1) m
    have hidx : 4*(m+1)+k-1+1=4*(m+1)+k := by omega
    rw [hidx] at hb
    have hb' := congrArg (fun t : ℕ => (t:ℚ)) hb
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hb'
    simp only [Nat.add_sub_cancel] at h
    have hm : (m:ℚ)+1 ≠ 0 := by positivity
    apply mul_right_cancel₀ hm
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h ⊢
    linear_combination (4*((m:ℚ)+1)+k)*h + (k:ℚ)*hb'

lemma catSeries_coeff (n : ℕ) : coeff n catSeries=catCoeff n := by
  have h := catSeries_coeff_formula 1 n (by decide)
  simp only [pow_one,Nat.cast_one,one_mul] at h
  unfold catCoeff
  apply (eq_div_iff (by positivity)).mpr
  simpa only [mul_comm] using h

lemma catSeries_square_coeff (n : ℕ) : coeff n (catSeries^2)=catSquareCoeff n := by
  have h := catSeries_coeff_formula 2 n (by decide)
  unfold catSquareCoeff
  apply (eq_div_iff (by positivity)).mpr
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at h ⊢
  linarith

lemma quadratic_system_valuation (Q W : PowerSeries ℚ)
    (hQ : Q=1+X*W^2) (hW : ∀ n, (2*n+1:ℕ)*coeff n W=coeff n (Q^2)) (n : ℕ) :
    coeff n Q ≠ 0 ∧ padicValRat 2 (coeff n Q)=weight (3*n+1)-1 := by
  have hc : catSeries=1+X*(catSeries^2)^2 := by
    rw [← pow_mul]
    exact catSeries_equation
  have h := (quadratic_system_close Q W catSeries (catSeries^2) hQ hW hc rfl
    (fun i => by right; rw [catSeries_coeff,valuation_catCoeff])
    (fun i => by right; rw [catSeries_square_coeff,valuation_catSquareCoeff]) n).1
  rw [map_sub,catSeries_coeff] at h
  exact valuation_of_close (catCoeff_ne_zero n) (valuation_catCoeff n) h

lemma sin_coeff (n : ℕ) : coeff n (sin ℚ) = if Even n then 0 else (-1:ℚ)^(n/2)/n.factorial := by
  simp [sin]

lemma cos_coeff (n : ℕ) : coeff n (cos ℚ) = if Even n then (-1:ℚ)^(n/2)/n.factorial else 0 := by
  simp [cos]

lemma sin_constant : constantCoeff (sin ℚ)=0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,sin_coeff]; norm_num

lemma cos_constant : constantCoeff (cos ℚ)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,cos_coeff]; norm_num

lemma sin_derivative : derivative ℚ (sin ℚ)=cos ℚ := by
  ext n
  rw [coeff_derivative,sin_coeff,cos_coeff]
  by_cases hn : Even n
  · have he : ¬Even (n+1) := by rw [Nat.even_iff] at hn ⊢; omega
    rw [if_neg he,if_pos hn]
    have hi : (n+1)/2=n/2 := by
      rw [Nat.even_iff] at hn
      omega
    rw [hi,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
  · have he : Even (n+1) := by rw [Nat.even_iff] at hn ⊢; omega
    rw [if_pos he,if_neg hn,zero_mul]

lemma cos_derivative : derivative ℚ (cos ℚ)= -sin ℚ := by
  ext n
  rw [coeff_derivative,cos_coeff,map_neg,sin_coeff]
  by_cases hn : Even n
  · have he : ¬Even (n+1) := by rw [Nat.even_iff] at hn ⊢; omega
    rw [if_neg he,if_pos hn,zero_mul,neg_zero]
  · have he : Even (n+1) := by rw [Nat.even_iff] at hn ⊢; omega
    rw [if_pos he,if_neg hn]
    have hi : (n+1)/2=n/2+1 := by
      rw [Nat.even_iff] at hn
      omega
    rw [hi,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp

lemma sin_sq_add_cos_sq : (sin ℚ)^2+(cos ℚ)^2=1 := by
  apply derivative.ext
  · rw [map_add,derivative_pow,derivative_pow,sin_derivative,cos_derivative,
      Derivation.map_one_eq_zero]
    norm_num
    ring
  · simp [sin_constant,cos_constant]

lemma constantCoeff_subst_zero {g : PowerSeries ℚ} (hg : constantCoeff g=0) (f : PowerSeries ℚ) :
    constantCoeff (f.subst g)=constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_subst_finite_zero f g hg]
  simp [coeff_zero_eq_constantCoeff_apply]

lemma inverse_half_tangent (F : PowerSeries ℚ) (hF0 : constantCoeff F=0)
    (hF : F+(sin ℚ).subst F=X) :
    ∃ v : PowerSeries ℚ, constantCoeff v=0 ∧
      (2:PowerSeries ℚ)*derivative ℚ F=1+v^2 ∧
      (4:PowerSeries ℚ)*derivative ℚ v=(1+v^2)^2 := by
  let S := (sin ℚ).subst F
  let T := (cos ℚ).subst F
  let A := 1+T
  let B := A⁻¹
  let v := S*B
  have hFs := HasSubst.of_constantCoeff_zero' hF0
  have hS0 : constantCoeff S=0 := by rw [constantCoeff_subst_zero hF0,sin_constant]
  have hT0 : constantCoeff T=1 := by rw [constantCoeff_subst_zero hF0,cos_constant]
  have hA0 : constantCoeff A=2 := by norm_num [A,hT0]
  have hAB : A*B=1 := PowerSeries.mul_inv_cancel A (by rw [hA0]; norm_num)
  have hS : derivative ℚ S=T*derivative ℚ F := by
    rw [derivative_subst hFs,sin_derivative]
  have hT : derivative ℚ T= -S*derivative ℚ F := by
    rw [derivative_subst hFs,cos_derivative]
    have hn : (-sin ℚ).subst F= -S := by
      rw [← coe_substAlgHom hFs,map_neg,coe_substAlgHom]
    rw [hn]
  have hST : S^2+T^2=1 := by
    have h := congrArg (fun f : PowerSeries ℚ => f.subst F) sin_sq_add_cos_sq
    have hOne : (1 : PowerSeries ℚ).subst F=1 := by simpa using subst_C (a := F) (1:ℚ)
    simpa only [subst_add hFs,subst_pow hFs,hOne] using h
  have hFA : derivative ℚ F*A=1 := by
    have h := congrArg (derivative ℚ) hF
    rw [map_add,derivative_X] at h
    change derivative ℚ F+derivative ℚ S=1 at h
    rw [hS] at h
    dsimp [A]
    linear_combination h
  have hFB : derivative ℚ F=B := by
    calc derivative ℚ F = derivative ℚ F*(A*B) := by rw [hAB,mul_one]
         _ = (derivative ℚ F*A)*B := by ring
         _ = B := by rw [hFA,one_mul]
  have hquadratic : (1+v^2)*A^2=2*A := by
    dsimp [v]
    have he : S^2+ A^2=2*A := by dsimp [A]; linear_combination hST
    calc (1+(S*B)^2)*A^2 = A^2+S^2*(A*B)^2 := by ring
         _ = A^2+S^2 := by rw [hAB]; ring
         _ = 2*A := by linear_combination he
  have hhalf : 1+v^2=2*B := by
    have h := congrArg (·*B^2) hquadratic
    have hleft : (1+v^2)*A^2*B^2=1+v^2 := by rw [mul_assoc,← mul_pow,hAB]; ring
    have hright : 2*A*B^2=2*B := by calc
      2*A*B^2=2*(A*B)*B := by ring
      _ = 2*B := by rw [hAB]; ring
    rwa [hleft,hright] at h
  have hv : derivative ℚ v=B^2 := by
    have hB : derivative ℚ B=B^2*S*B := by
      dsimp [B]
      rw [derivative_inv']
      change -B^2*derivative ℚ (1+T)=B^2*S*B
      rw [map_add,Derivation.map_one_eq_zero,zero_add,hT,hFB]
      ring
    have he : T*A+S^2=A := by dsimp [A]; linear_combination hST
    calc derivative ℚ v = T*B*B+S*(B^2*S*B) := by
           rw [Derivation.leibniz,hS,hFB,hB]; simp only [smul_eq_mul]; ring
         _ = (T*A+S^2)*B^3 := by
           have ht : T*B*B=T*A*B^3 := by
             calc T*B*B = T*B^2*(A*B) := by rw [hAB]; ring
                  _ = T*A*B^3 := by ring
           rw [ht]; ring
         _ = A*B^3 := by rw [he]
         _ = (A*B)*B^2 := by ring
         _ = B^2 := by rw [hAB,one_mul]
  refine ⟨v, ?_, ?_, ?_⟩
  · simp [v,hS0]
  · rw [hFB,hhalf]
  · rw [hv,hhalf]; ring

lemma coeff_pow_congr_le (f g : PowerSeries ℚ) (n r : ℕ)
    (h : ∀ i ≤ n, coeff i f=coeff i g) : coeff n (f^r)=coeff n (g^r) := by
  have hd : (X : PowerSeries ℚ)^(n+1) ∣ f-g := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,h i (by omega),sub_self]
  have he := hd.trans (sub_dvd_pow_sub_pow f g r)
  have hc := (X_pow_dvd_iff.mp he) n (by omega)
  simpa only [map_sub,sub_eq_zero] using hc

lemma quartic_ode_unique (f g : PowerSeries ℚ) (h0 : constantCoeff f=constantCoeff g)
    (hf : derivative ℚ f=(1+f^2)^2) (hg : derivative ℚ g=(1+g^2)^2) : f=g := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      have hc : coeff n ((1+f^2)^2)=coeff n ((1+g^2)^2) := by
        apply coeff_pow_congr_le
        intro i hi
        simp only [map_add]
        rw [coeff_pow_congr_le f g i 2 (fun j hj => ih j (by omega))]
      rw [← hf,← hg,coeff_derivative,coeff_derivative] at hc
      exact mul_right_cancel₀ (by positivity : (n:ℚ)+1 ≠ 0) hc

lemma derivative_rescale (f : PowerSeries ℚ) (a : ℚ) :
    derivative ℚ (rescale a f)=PowerSeries.C a*rescale a (derivative ℚ f) := by
  ext n
  simp only [coeff_derivative,coeff_rescale,coeff_C_mul,pow_succ]
  ring

lemma quartic_ode_even_coeff (V : PowerSeries ℚ) (h0 : constantCoeff V=0)
    (hV : derivative ℚ V=(1+V^2)^2) (n : ℕ) : coeff (2*n) V=0 := by
  have he : V= -rescale (-1) V := by
    apply quartic_ode_unique V (-rescale (-1) V)
    · simp only [map_neg,← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul]
      rw [coeff_zero_eq_constantCoeff_apply,h0,neg_zero]
    · exact hV
    · rw [map_neg,derivative_rescale,hV]
      simp only [map_add,map_one,map_pow,map_neg,mul_neg,neg_neg]
      ring
  have hc := congrArg (coeff (2*n)) he
  simp only [map_neg,coeff_rescale,pow_mul,neg_one_sq,one_pow,one_mul] at hc
  linarith

lemma quartic_ode_system (V : PowerSeries ℚ) (h0 : constantCoeff V=0)
    (hV : derivative ℚ V=(1+V^2)^2) :
    ∃ Q W : PowerSeries ℚ, Q=1+X*W^2 ∧
      (∀ n, (2*n+1:ℕ)*coeff n W=coeff n (Q^2)) ∧
      Q.subst (X^2)=1+V^2 := by
  let W : PowerSeries ℚ := mk fun n => coeff (2*n+1) V
  let Q : PowerSeries ℚ := 1+X*W^2
  have hW : V=X*W.subst (X^2) := by
    ext n
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff_apply] using h0
    | succ n =>
      rw [coeff_succ_X_mul,coeff_subst_X_pow (by decide : (2:ℕ) ≠ 0)]
      simp only [Algebra.algebraMap_self,RingHom.id_apply]
      by_cases hn : 2 ∣ n
      · obtain ⟨k,rfl⟩ := hn
        simp [W]
      · rw [if_neg hn]
        have he : n+1=2*((n+1)/2) := by omega
        rw [he]
        exact quartic_ode_even_coeff V h0 hV _
  have hXs : HasSubst ((X : PowerSeries ℚ)^2) := HasSubst.X_pow (by decide)
  have hOne : (1 : PowerSeries ℚ).subst ((X : PowerSeries ℚ)^2)=1 := by
    simpa using subst_C (a := (X:PowerSeries ℚ)^2) (1:ℚ)
  have hQ : Q.subst (X^2)=1+V^2 := by
    dsimp [Q]
    rw [subst_add hXs,subst_mul hXs,subst_pow hXs,subst_X hXs,hOne,hW]
    ring
  refine ⟨Q,W,rfl,?_,hQ⟩
  intro n
  have hc := congrArg (coeff (2*n)) hV
  rw [coeff_derivative,← hQ,← subst_pow hXs,coeff_subst_X_pow (by decide : (2:ℕ) ≠ 0)] at hc
  simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ)),
    Algebra.algebraMap_self,RingHom.id_apply] at hc
  dsimp [W]
  rw [coeff_mk]
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,mul_comm] using hc

lemma inverse_quadratic_system (F : PowerSeries ℚ) (hF0 : constantCoeff F=0)
    (hF : F+(sin ℚ).subst F=X) :
    ∃ Q W : PowerSeries ℚ, Q=1+X*W^2 ∧
      (∀ n, (2*n+1:ℕ)*coeff n W=coeff n (Q^2)) ∧
      (∀ n, coeff n Q=2*4^(2*n)*(2*n+1:ℕ)*coeff (2*n+1) F) := by
  obtain ⟨v,hv0,hFv,hv⟩ := inverse_half_tangent F hF0 hF
  let V := rescale (4:ℚ) v
  have hV0 : constantCoeff V=0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply,hv0]
  have hV : derivative ℚ V=(1+V^2)^2 := by
    have h := congrArg (rescale (4:ℚ)) hv
    simp only [map_mul,map_ofNat,map_pow,map_add,map_one] at h
    rw [derivative_rescale]
    simpa only [map_ofNat] using h
  obtain ⟨Q,W,hQ,hW,hQV⟩ := quartic_ode_system V hV0 hV
  refine ⟨Q,W,hQ,hW,?_⟩
  intro n
  have h := congrArg (rescale (4:ℚ)) hFv
  simp only [map_mul,map_ofNat,map_add,map_one,map_pow] at h
  change (2:PowerSeries ℚ)*rescale (4:ℚ) (derivative ℚ F)=1+V^2 at h
  rw [← hQV] at h
  have hc := congrArg (coeff (2*n)) h
  rw [show (2:PowerSeries ℚ)=PowerSeries.C (2:ℚ) by simp only [map_ofNat],coeff_C_mul,coeff_rescale,
    coeff_derivative,coeff_subst_X_pow (by decide : (2:ℕ) ≠ 0)] at hc
  simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ (by decide : 0 < (2:ℕ)),
    Algebra.algebraMap_self,RingHom.id_apply] at hc
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hc ⊢
  linear_combination -hc

lemma inverse_coeff_valuation (F : PowerSeries ℚ) (hF0 : constantCoeff F=0)
    (hF : F+(sin ℚ).subst F=X) (n : ℕ) :
    coeff (2*n+1) F ≠ 0 ∧
      padicValRat 2 (coeff (2*n+1) F)=weight (3*n+1)-4*n-2 := by
  obtain ⟨Q,W,hQ,hW,hc⟩ := inverse_quadratic_system F hF0 hF
  obtain ⟨hqn,hqv⟩ := quadratic_system_valuation Q W hQ hW n
  have hb : coeff (2*n+1) F ≠ 0 := by
    intro hz
    apply hqn
    rw [hc n,hz,mul_zero]
  refine ⟨hb, ?_⟩
  rw [hc n,padicValRat.mul (by positivity) hb,
    padicValRat.mul (by positivity) (by positivity),
    padicValRat.mul (by norm_num) (by positivity),padicValRat.pow] at hqv
  have hv2 : padicValRat 2 (2:ℚ)=1 := by
    have h := padicValRat.self (by decide : 1 < 2)
    norm_num only [Nat.cast_ofNat] at h
    exact h
  have hv4 : padicValRat 2 (4:ℚ)=2 := by
    rw [show (4:ℚ)=2^2 by norm_num,padicValRat.pow,hv2]
    norm_num
  rw [hv2,hv4,padicValRat.of_nat,
    padicValNat.eq_zero_of_not_dvd (show ¬2 ∣ 2*n+1 by omega)] at hqv
  norm_num only [Nat.cast_mul,Nat.cast_ofNat,Int.natCast_zero] at hqv
  linarith

lemma numerator_odd_of_valuation_neg (q : ℚ) (h : padicValRat 2 q < 0) :
    ¬2 ∣ q.num.natAbs := by
  have hd : 1 ≤ padicValNat 2 q.den := by
    unfold padicValRat at h
    omega
  have hdvd : 2 ∣ q.den := dvd_of_one_le_padicValNat hd
  intro hn
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,hn,hdvd⟩) q.reduced

-- Centering x-cos(x) at pi/2 gives t+sin(t). Evaluating its centered inverse
-- at -pi/2 gives pi/2 + OMA.S_oeis_a362407.inverseSeries(-pi/2), hence these rational factors.

lemma inverseSeries_constant : constantCoeff OMA.S_oeis_a362407.inverseSeries=0 := by simp [OMA.S_oeis_a362407.inverseSeries]

lemma inverseSeries_equation : OMA.S_oeis_a362407.inverseSeries+(sin ℚ).subst OMA.S_oeis_a362407.inverseSeries=X := by
  have h := subst_substInvOfIsUnit_right (X+sin ℚ)
    (by simp [sin_constant]) (by
      have h : coeff 1 (X+sin ℚ : PowerSeries ℚ)=2 := by norm_num [PowerSeries.sin]
      rw [h]
      exact isUnit_iff_ne_zero.mpr (by norm_num))
  change (X+sin ℚ).subst OMA.S_oeis_a362407.inverseSeries=X at h
  rwa [subst_add (HasSubst.of_constantCoeff_zero' inverseSeries_constant),
    subst_X (HasSubst.of_constantCoeff_zero' inverseSeries_constant)] at h

lemma inverseCoefficient_zero : OMA.S_oeis_a362407.inverseCoefficient 0=1/2 := by
  obtain ⟨v,hv0,hf,_⟩ := inverse_half_tangent OMA.S_oeis_a362407.inverseSeries inverseSeries_constant inverseSeries_equation
  have h := congrArg constantCoeff hf
  simp only [map_mul,map_ofNat,map_add,map_one,map_pow,hv0,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative] at h
  simp only [Nat.cast_zero,zero_add,mul_one] at h
  change coeff 1 OMA.S_oeis_a362407.inverseSeries=1/2
  linarith

lemma inverseCoefficient_valuation (n : ℕ) :
    padicValRat 2 (OMA.S_oeis_a362407.inverseCoefficient n)=weight (3*n+1)-4*n-2 :=
  (inverse_coeff_valuation OMA.S_oeis_a362407.inverseSeries inverseSeries_constant inverseSeries_equation n).2

lemma inverseCoefficient_odd_numerator (n : ℕ) : ¬2 ∣ (OMA.S_oeis_a362407.inverseCoefficient n).num.natAbs := by
  apply numerator_odd_of_valuation_neg
  rw [inverseCoefficient_valuation]
  have h := weight_le (3*n+1)
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  linarith

lemma kaplanCoefficient_eq (n : ℕ) :
    OMA.S_oeis_a362407.kaplanCoefficient n=(if n=0 then 1/2 else 0)-OMA.S_oeis_a362407.inverseCoefficient n/(2:ℚ)^(2*n+1) := by
  unfold OMA.S_oeis_a362407.kaplanCoefficient OMA.S_oeis_a362407.inverseCoefficient
  rw [coeff_rescale]
  have h : (-1/2:ℚ)^(2*n+1)= -(1/(2:ℚ)^(2*n+1)) := by
    rw [div_pow,show (-1:ℚ)^(2*n+1)= -1 by simp [pow_add,pow_mul]]
    ring
  rw [h]
  ring

lemma coeff_square_nonneg (f : PowerSeries ℚ) (n : ℕ)
    (h : ∀ i ≤ n, 0 ≤ coeff i f) : 0 ≤ coeff n (f^2) := by
  rw [pow_two,coeff_mul]
  apply Finset.sum_nonneg
  intro ij hij
  have hs := mem_antidiagonal.mp hij
  exact mul_nonneg (h ij.1 (by omega)) (h ij.2 (by omega))

lemma quadratic_system_nonneg (Q W : PowerSeries ℚ)
    (hQ : Q=1+X*W^2) (hW : ∀ n, (2*n+1:ℕ)*coeff n W=coeff n (Q^2)) :
    ∀ n, 0 ≤ coeff n Q ∧ 0 ≤ coeff n W := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hq : 0 ≤ coeff n Q := by
      cases n with
      | zero => simp [hQ,coeff_zero_eq_constantCoeff_apply]
      | succ m =>
        rw [hQ,map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul]
        exact coeff_square_nonneg W m (fun i hi => (ih i (by omega)).2)
    refine ⟨hq, ?_⟩
    have hs : 0 ≤ coeff n (Q^2) := coeff_square_nonneg Q n (fun i hi => by
      by_cases he : i=n
      · simpa [he] using hq
      · exact (ih i (by omega)).1)
    rw [← hW n] at hs
    exact nonneg_of_mul_nonneg_right hs (by positivity)

lemma inverseCoefficient_pos (n : ℕ) : 0 < OMA.S_oeis_a362407.inverseCoefficient n := by
  obtain ⟨Q,W,hQ,hW,hc⟩ := inverse_quadratic_system OMA.S_oeis_a362407.inverseSeries
    inverseSeries_constant inverseSeries_equation
  have hq := (quadratic_system_nonneg Q W hQ hW n).1
  rw [hc n] at hq
  have hn : 0 ≤ OMA.S_oeis_a362407.inverseCoefficient n := nonneg_of_mul_nonneg_right hq (by positivity)
  have hz : OMA.S_oeis_a362407.inverseCoefficient n ≠ 0 :=
    (inverse_coeff_valuation OMA.S_oeis_a362407.inverseSeries inverseSeries_constant inverseSeries_equation n).1
  exact lt_of_le_of_ne hn (Ne.symm hz)

lemma numerator_div_two_pow (q : ℚ) (hq : ¬2 ∣ q.num.natAbs) (k : ℕ) :
    (q/(2:ℚ)^k).num=q.num := by
  have hc : Nat.Coprime q.num.natAbs (q.den*2^k) :=
    q.reduced.mul_right (Nat.prime_two.coprime_pow_of_not_dvd hq)
  have hd := Rat.num_div_eq_of_coprime (a := q.num) (b := (q.den*2^k:ℕ))
    (by exact_mod_cast Nat.mul_pos q.pos (pow_pos (by decide : 0 < (2:ℕ)) k))
    (by simpa only [Int.natAbs_natCast] using hc)
  have he : (q.num:ℚ)/((q.den*2^k:ℕ):ℚ)=q/(2:ℚ)^k := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← div_div,Rat.num_div_den]
  push_cast only [Int.cast_natCast] at hd
  rwa [he] at hd

theorem complete_solution : ∀ n : ℕ,
    (OMA.S_oeis_a362407.inverseCoefficient n).num=|(OMA.S_oeis_a362407.kaplanCoefficient n).num| := by
  intro n
  by_cases hn : n=0
  · subst n
    rw [kaplanCoefficient_eq,inverseCoefficient_zero]
    norm_num
  · rw [kaplanCoefficient_eq,if_neg hn,zero_sub,Rat.num_neg_eq_neg_num,
      numerator_div_two_pow _ (inverseCoefficient_odd_numerator n),abs_neg,
      abs_of_nonneg (Rat.num_pos.mpr (inverseCoefficient_pos n)).le]

end OMA.P_oeis_a362407

theorem OMA.solution : type_of% @OMA.S_oeis_a362407.main :=
  OMA.P_oeis_a362407.complete_solution
