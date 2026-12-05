import OMAStatements.S_oeis_a393831

-- Credit: @minimumnz
/-!
# Circular derangements and separation of neighbors

Bonferroni truncation at the square root gives three concrete counting steps.
The proof includes finite Bonferroni bounds, uniqueness and assembly of
inverse-power expansions, and all-order transfer through the logarithm.
The oriented-run argument and finite coefficient evaluation are recorded on
the problem desk. They also give the fourth log coefficient, -51.
-/
namespace OMA.R_oeis_a393831_R2

open Filter Finset Polynomial OMA.S_oeis_a393831
open scoped Topology

/-- A bound for the first omitted binomial moment of preserved edges among derangements. -/
def H1 : Prop := by
  classical
  let D (n : ℕ) : Finset (Equiv.Perm (Fin n)) := univ.filter (fun p => ∀ x, p x ≠ x)
  let bad {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
    ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))).card
  let M (n : ℕ) : ℝ := Real.exp 3 / (n.factorial:ℝ) * ∑ p ∈ D n, ((bad p).choose (n.sqrt+1):ℝ)
  exact ∀ᶠ n : ℕ in atTop, M n ≤ (1/2:ℝ)^n.sqrt

/-- Polynomial approximation to each fixed order for the truncated signed placement count. -/
def H2 : Prop := by
  classical
  let D (n : ℕ) : Finset (Equiv.Perm (Fin n)) := univ.filter (fun p => ∀ x, p x ≠ x)
  let bad {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
    ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))).card
  let B (n : ℕ) : ℝ := Real.exp 3 / (n.factorial:ℝ) * ∑ p ∈ D n,
    ∑ j ∈ range (n.sqrt+1), (-1:ℝ)^j * (bad p).choose j
  exact ∀ k : ℕ, ∃ b : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)^k *
    (B n - ∑ i ∈ range (k+1), b i/(n:ℝ)^i)) atTop (𝓝 0)

/-- The seven run types of defect at most three determine this finite-order estimate. -/
def H3 : Prop := by
  classical
  let D (n : ℕ) : Finset (Equiv.Perm (Fin n)) := univ.filter (fun p => ∀ x, p x ≠ x)
  let bad {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
    ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))).card
  let B (n : ℕ) : ℝ := Real.exp 3 / (n.factorial:ℝ) * ∑ p ∈ D n,
    ∑ j ∈ range (n.sqrt+1), (-1:ℝ)^j * (bad p).choose j
  exact Tendsto (fun n : ℕ => (n:ℝ)^3 * (B n -
    ∑ i ∈ range 4, (fun i : ℕ => if i=0 then (1:ℝ) else if i=1 then -5 else if i=2 then 3/2 else 10) i/(n:ℝ)^i)) atTop (𝓝 0)

open Filter Finset
open scoped Topology

theorem bonferroni_vertex (h m : ℕ) :
    |(if h=0 then 1 else 0 : ℝ) - ∑ j ∈ range (m+1), (-1:ℝ)^j * h.choose j| ≤
      (h.choose (m+1):ℝ) := by
  cases h with
  | zero =>
    simp [Finset.sum_range_succ', Nat.choose_zero_succ]
  | succ h =>
    have hz := Int.alternating_sum_range_choose_eq_choose (n:=h) (m:=m)
    have he : (∑ j ∈ range (m+1), (-1:ℝ)^j * ((h+1).choose j:ℝ)) = (-1:ℝ)^m*(h.choose m:ℝ) := by
      exact_mod_cast hz
    rw [if_neg (Nat.succ_ne_zero _), he, zero_sub, abs_neg, abs_mul, abs_pow]
    simp only [abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ _)]
    exact_mod_cast (show h.choose m ≤ (h+1).choose (m+1) by rw [Nat.choose_succ_succ]; omega)

theorem bonferroni_sum {ι : Type} (S : Finset ι) (h : ι → ℕ) (m : ℕ) :
    |((S.filter (fun p => h p=0)).card:ℝ) -
      ∑ p ∈ S, ∑ j ∈ range (m+1), (-1:ℝ)^j * (h p).choose j| ≤
      ∑ p ∈ S, ((h p).choose (m+1):ℝ) := by
  classical
  rw [← Finset.sum_boole, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun p _ => bonferroni_vertex (h p) m))

theorem sqrt_tail (k : ℕ) :
    Tendsto (fun n : ℕ => (n:ℝ)^k * (1/2:ℝ)^n.sqrt) atTop (𝓝 0) := by
  have hs : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr (fun b =>
    eventually_atTop.mpr ⟨b^2, fun n hn => Nat.le_sqrt'.mpr hn⟩)
  have hh := (tendsto_pow_const_mul_const_pow_of_lt_one (2*k) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp hs
  have ht := hh.const_mul ((4:ℝ)^k)
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ ht
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb : 1 ≤ n.sqrt := Nat.le_sqrt'.mpr (by simpa)
  have hn' := Nat.lt_succ_sqrt' n
  have hn2 : (n:ℝ) ≤ 4*(n.sqrt:ℝ)^2 := by
    exact_mod_cast (show n ≤ 4*n.sqrt^2 by nlinarith [Nat.mul_le_mul hb hb])
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg n) hn2 k)
    (by positivity : (0:ℝ) ≤ (1/2:ℝ)^n.sqrt)
  apply h.trans_eq
  change _ = 4^k * ((n.sqrt:ℝ)^(2*k) * (1/2:ℝ)^n.sqrt)
  rw [mul_pow, pow_mul]
  ring

theorem count_zero_bad (n : ℕ) : by
  classical
  let D (n : ℕ) : Finset (Equiv.Perm (Fin n)) := univ.filter (fun p => ∀ x, p x ≠ x)
  let bad {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
    ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))).card
  exact count n = ((D n).filter (fun p => bad p = 0)).card := by
  classical
  unfold count
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · rintro ⟨der,sep⟩
    exact ⟨der, fun {e} _ h => sep e.1 e.2 h.2.1 h.2.2⟩
  · rintro ⟨der,sep⟩
    refine ⟨der,fun x y hxy him => ?_⟩
    rcases lt_or_gt_of_ne hxy.1 with h | h
    · exact @sep (x,y) trivial ⟨h,hxy,him⟩
    · have swap {u v : Fin n} (hh : Adjacent u v) : Adjacent v u :=
        ⟨hh.1.symm, hh.2.symm⟩
      exact @sep (y,x) trivial ⟨h,swap hxy,swap him⟩

set_option maxHeartbeats 12000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393831.main := by
  classical
  intro moment approx low
  let D (n : ℕ) : Finset (Equiv.Perm (Fin n)) := univ.filter (fun p => ∀ x, p x ≠ x)
  let bad {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
    ((univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧ Adjacent e.1 e.2 ∧ Adjacent (p e.1) (p e.2))).card
  let B (n : ℕ) : ℝ := Real.exp 3 / (n.factorial:ℝ) * ∑ p ∈ D n,
    ∑ j ∈ range (n.sqrt+1), (-1:ℝ)^j * (bad p).choose j
  let M (n : ℕ) : ℝ := Real.exp 3 / (n.factorial:ℝ) * ∑ p ∈ D n, ((bad p).choose (n.sqrt+1):ℝ)
  let g (n : ℕ) : ℝ := (count n:ℝ)/(n.factorial:ℝ)
  have tail (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ)^k * (Real.exp 3 * g n-B n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ (sqrt_tail k)
    filter_upwards [show ∀ᶠ n : ℕ in atTop, M n ≤ (1/2:ℝ)^n.sqrt from moment] with n hn
    have h := bonferroni_sum (D n) (fun p => bad p) n.sqrt
    have hc : count n = ((D n).filter (fun p => bad p=0)).card := count_zero_bad n
    rw [← hc] at h
    have hp : 0 ≤ Real.exp 3 / (n.factorial:ℝ) := by positivity
    have he : Real.exp 3 * g n-B n = Real.exp 3 / (n.factorial:ℝ) *
        ((count n:ℝ) - ∑ p ∈ D n, ∑ j ∈ range (n.sqrt+1), (-1:ℝ)^j * (bad p).choose j) := by
      dsimp only [g,B]
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k), he, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h hp).trans hn) (pow_nonneg (Nat.cast_nonneg n) k)
  let partialSum (b : ℕ → ℝ) (k n : ℕ) : ℝ :=
    ∑ i ∈ range (k+1), b i / (n:ℝ)^i

  let Match (k : ℕ) (f g : ℕ → ℝ) : Prop :=
    Tendsto (fun n : ℕ => (n:ℝ)^k * (f n-g n)) atTop (𝓝 0)

  let Jet (k : ℕ) (f b : ℕ → ℝ) := Match k f (partialSum b k)

  have match_trans {k f g h} (h₁ : Match k f g) (h₂ : Match k g h) : Match k f h := by
    have h := h₁.add h₂
    simpa only [Match, add_zero, ← mul_add, sub_add_sub_cancel] using h

  have invN : Tendsto (fun n:ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

  have jet_prev {k f b} (h : Jet (k+1) f b) : Jet k f b := by
    have ht := (h.add (tendsto_const_nhds (x := b (k+1)) (f := atTop))).mul invN
    rw [mul_zero] at ht
    unfold Jet Match
    apply ht.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [partialSum, sum_range_succ (fun i => b i / (n:ℝ)^i) (k+1)]
    field_simp
    ring

  have jet_le {k j f b} (h : Jet k f b) (hj : j ≤ k) : Jet j f b := by
    induction k with
    | zero => obtain rfl : j = 0 := by omega
              exact h
    | succ k ih =>
      rcases eq_or_lt_of_le hj with rfl | hl
      · exact h
      · exact ih (jet_prev h) (by omega)

  have jet_unique_last {k f b c} (hb : Jet k f b) (hc : Jet k f c)
      (hp : ∀ i < k, b i = c i) : b k = c k := by
    have ht := hb.sub hc
    have ht' : Tendsto (fun _ : ℕ => c k-b k) atTop (𝓝 0) := by
      rw [sub_zero] at ht
      apply ht.congr'
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      have he : (∑ i ∈ range k, b i/(n:ℝ)^i) = ∑ i ∈ range k, c i/(n:ℝ)^i :=
        sum_congr rfl (fun i hi => by rw [hp i (mem_range.mp hi)])
      simp only [partialSum, sum_range_succ, he]
      field_simp
      ring
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht') |>.symm

  have jet_unique {k f b c} (hb : Jet k f b) (hc : Jet k f c) :
      ∀ j ≤ k, b j = c j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      exact jet_unique_last (jet_le hb hj) (jet_le hc hj) (fun i hi => ih i hi (by omega))

  have glue {f} (h : ∀ k, ∃ b, Jet k f b) : ∃ b, ∀ k, Jet k f b := by
    choose b hb using h
    refine ⟨fun k => b k k, fun k => ?_⟩
    have he : partialSum (fun j => b j j) k = partialSum (b k) k := by
      funext n
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ k := by simpa using hi
      dsimp only
      rw [jet_unique (hb i) (jet_le (hb k) hi') i le_rfl]
    unfold Jet
    rw [he]
    exact hb k

  have match_add {k f g u v} (h : Match k f g) (h' : Match k u v) :
      Match k (fun n => f n+u n) (fun n => g n+v n) := by
    have h'' := h.add h'
    rw [add_zero] at h''
    apply h''.congr
    intro n
    ring

  have polynomial_jet (P : ℝ[X]) (k : ℕ) :
      Jet k (fun n => P.eval (n:ℝ)⁻¹) P.coeff := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      have h := match_add hP hQ
      have he (n : ℕ) : partialSum (P+Q).coeff k n = partialSum P.coeff k n + partialSum Q.coeff k n := by
        simp [partialSum, add_div, sum_add_distrib]
      unfold Jet
      rw [show partialSum (P+Q).coeff k = _ from funext he]
      simpa only [Polynomial.eval_add] using h
    | monomial i v =>
      have he (n : ℕ) : partialSum (monomial i v).coeff k n =
          if i ≤ k then v/(n:ℝ)^i else 0 := by
        classical
        simp [partialSum, Polynomial.coeff_monomial, ite_div, Finset.sum_ite_eq]
      unfold Jet Match
      simp only [he, Polynomial.eval_monomial, inv_pow, ← div_eq_mul_inv]
      split_ifs with hi
      · simp
      · have hik : k < i := by omega
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hik
        have ht := tendsto_const_nhds (x:=v) (f:=atTop) |>.mul (invN.pow (d+1))
        simp only [zero_pow (by omega : d+1 ≠ 0), mul_zero] at ht
        apply ht.congr'
        filter_upwards [eventually_ne_atTop 0] with n hn
        have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
        rw [hd]
        simp only [sub_zero, pow_add, pow_succ, inv_pow]
        field_simp

  let seriesPolynomial (k : ℕ) (b : ℕ → ℝ) : ℝ[X] :=
    ∑ i ∈ range (k+1), Polynomial.monomial i (b i)

  have series_eval (k n : ℕ) (b : ℕ → ℝ) :
      (seriesPolynomial k b).eval (n:ℝ)⁻¹ = partialSum b k n := by
    simp [seriesPolynomial, partialSum, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      inv_pow, div_eq_mul_inv]

  have powers_match {k : ℕ} {f g : ℕ → ℝ} {a b : ℝ} (h : Match k f g)
      (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (j : ℕ) :
      Match k (fun n => f n^j) (fun n => g n^j) := by
    induction j with
    | zero => simp [Match]
    | succ j ih =>
      have ht := (ih.mul hf).add ((hg.pow j).mul h)
      rw [zero_mul, mul_zero, add_zero] at ht
      apply ht.congr
      intro n
      dsimp
      ring

  have match_polynomial {k : ℕ} {f g : ℕ → ℝ} {a b : ℝ} (h : Match k f g)
      (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (P : ℝ[X]) :
      Match k (fun n => P.eval (f n)) (fun n => P.eval (g n)) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [Polynomial.eval_add] using match_add hP hQ
    | monomial i v =>
      have ht := (powers_match h hf hg i).const_mul v
      rw [mul_zero] at ht
      apply ht.congr
      intro n
      simp only [Polynomial.eval_monomial]
      ring

  let logPoly (k : ℕ) : ℝ[X] :=
    -∑ i ∈ range k, Polynomial.monomial (i+1) ((i+1:ℝ)⁻¹)

  have logPoly_eval (k : ℕ) (x : ℝ) : (logPoly k).eval x =
      -∑ i ∈ range k, x^(i+1)/(i+1:ℝ) := by
    simp [logPoly, Polynomial.eval_finsetSum, div_eq_mul_inv, mul_comm]

  have log_remainder (k : ℕ) {z : ℕ → ℝ} {b : ℝ}
      (hz : Tendsto z atTop (𝓝 0)) (hb : Tendsto (fun n:ℕ => n*z n) atTop (𝓝 b)) :
      Match k (fun n => Real.log (1-z n)) (fun n => (logPoly k).eval (z n)) := by
    have ha := hz.abs
    rw [abs_zero] at ha
    have hd := (tendsto_const_nhds (x:=(1:ℝ))).sub ha
    have hu := ((hb.abs.pow k).mul ha).div hd (by norm_num)
    simp only [mul_zero, zero_div] at hu
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hu
    filter_upwards [ha.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k), logPoly_eval, sub_neg_eq_add, add_comm]
    have h := mul_le_mul_of_nonneg_left (Real.abs_log_sub_add_sum_range_le hn k) (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) k)
    apply h.trans_eq
    change _ = |(n:ℝ) * z n|^k * |z n| / (1-|z n|)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), mul_pow, pow_succ]
    ring

  have jet_normalized_limits {f b} (h₀ : b 0 = 1) (hs : ∀ k, Jet k f b) :
      Tendsto f atTop (𝓝 1) ∧ Tendsto (fun n:ℕ => (n:ℝ)*(1-f n)) atTop (𝓝 (-b 1)) := by
    have h0 := hs 0
    have h1 := hs 1
    simp [Jet, Match, partialSum, h₀, tendsto_sub_nhds_zero_iff] at h0
    refine ⟨h0, ?_⟩
    have ht := (tendsto_const_nhds (x := -b 1) (f := atTop)).sub h1
    rw [sub_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hN : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    simp [partialSum, Finset.sum_range_succ, h₀]
    field_simp
    ring

  let transformed (k : ℕ) (b : ℕ → ℝ) (a : ℝ) : ℝ[X] :=
    Polynomial.C (-a) + (logPoly k).comp (1-seriesPolynomial k b)

  have transformed_jet {f b} (a : ℝ) (h₀ : b 0 = 1) (hs : ∀ k, Jet k f b) (k : ℕ) :
      Jet k (fun n => -a + Real.log (f n)) (transformed k b a).coeff := by
    obtain ⟨hf,hb⟩ := jet_normalized_limits h₀ hs
    let P := seriesPolynomial k b
    let z := fun n => 1-f n
    let z' := fun n:ℕ => 1-P.eval (n:ℝ)⁻¹
    have hz : Tendsto z atTop (𝓝 0) := by simpa [z] using tendsto_const_nhds (x:=(1:ℝ)) |>.sub hf
    have hz' : Tendsto z' atTop (𝓝 (1-P.eval 0)) :=
      tendsto_const_nhds.sub (P.continuous.continuousAt.tendsto.comp invN)
    have hm : Match k z z' := by
      have ht := (hs k).neg
      rw [neg_zero] at ht
      apply ht.congr
      intro n
      simp only [z, z', P, series_eval]
      ring
    have hp := match_polynomial hm hz hz' (logPoly k)
    have hlog := match_trans (log_remainder k hz hb) hp
    have he : Match k (fun n => -a + Real.log (f n))
        (fun n => (transformed k b a).eval (n:ℝ)⁻¹) := by
      apply hlog.congr
      intro n
      simp [transformed, Polynomial.eval_comp, z, z', P]
    exact match_trans he (polynomial_jet _ _)

  have transformed_coeff_three (b : ℕ → ℝ) (a : ℝ) (hb : b 0 = 1) :
      (transformed 3 b a).coeff 0 = -a ∧ (transformed 3 b a).coeff 1 = b 1 ∧
      (transformed 3 b a).coeff 2 = b 2 - (b 1)^2/2 ∧
      (transformed 3 b a).coeff 3 = b 3-b 1*b 2+(b 1)^3/3 := by
    let U := monomial 1 (b 1) + monomial 2 (b 2) + monomial 3 (b 3)
    have hs : seriesPolynomial 3 b = 1 + U := by
      simp [seriesPolynomial, sum_range_succ, U, hb, Polynomial.monomial_zero_left]
      ring
    have he : transformed 3 b a = C (-a) + U - C (1/2:ℝ)*U^2 + C (1/3:ℝ)*U^3 := by
      norm_num [transformed, hs, logPoly, sum_range_succ,
        Polynomial.monomial_comp, Polynomial.add_comp, Polynomial.neg_comp] <;> ring
    rw [he]
    simp only [U, pow_succ, pow_zero, one_mul, add_mul, mul_add,
      Polynomial.monomial_mul_monomial, Polynomial.C_mul_monomial,
      Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C,
      Polynomial.coeff_monomial]
    norm_num
    constructor <;> ring

  have transfer_log (g b : ℕ → ℝ) (a : ℝ) (h₀ : b 0 = 1)
      (hall : ∀ k, Jet k (fun n => Real.exp a * g n) b) :
      ∃ c : ℕ → ℝ, c 0 = -a ∧ c 1 = b 1 ∧ c 2 = b 2-(b 1)^2/2 ∧
        c 3 = b 3-b 1*b 2+(b 1)^3/3 ∧ ∀ k, Jet k (fun n => Real.log (g n)) c := by
    obtain ⟨hf,_⟩ := jet_normalized_limits h₀ hall
    have hg : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
      filter_upwards [hf.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
      exact right_ne_zero_of_mul (ne_of_gt (show (0:ℝ) < Real.exp a * g n from hn))
    have hJ (k : ℕ) : Jet k (fun n => Real.log (g n)) (transformed k b a).coeff := by
      apply (transformed_jet a h₀ hall k).congr'
      filter_upwards [hg] with n hn
      rw [Real.log_mul (Real.exp_ne_zero _) hn, Real.log_exp]
      ring
    obtain ⟨c,hc⟩ := glue (fun k => ⟨_,hJ k⟩)
    have u := jet_unique (hc 3) (hJ 3)
    obtain ⟨e0,e1,e2,e3⟩ := transformed_coeff_three b a h₀
    exact ⟨c,(u 0 (by decide)).trans e0,(u 1 (by decide)).trans e1,
      (u 2 (by decide)).trans e2,(u 3 le_rfl).trans e3,hc⟩

  have assemble (g B : ℕ → ℝ)
      (tail : ∀ k, Match k (fun n => Real.exp 3 * g n) B)
      (allOrders : ∀ k, ∃ b, Jet k B b)
      (third : Jet 3 B (fun i => if i=0 then 1 else if i=1 then -5 else if i=2 then 3/2 else 10)) :
      ∃ c : ℕ → ℝ, c 0 = -3 ∧ c 1 = -5 ∧ c 2 = -11 ∧ c 3 = -(145/6) ∧
        ∀ k, Jet k (fun n => Real.log (g n)) c := by
    obtain ⟨b,hb⟩ := glue allOrders
    have hj (k : ℕ) := match_trans (tail k) (hb k)
    have hu := jet_unique (hb 3) third
    have h0 : b 0 = 1 := by simpa using hu 0 (by decide)
    have h1 : b 1 = -5 := by simpa using hu 1 (by decide)
    have h2 : b 2 = 3/2 := by simpa using hu 2 (by decide)
    have h3 : b 3 = 10 := by simpa using hu 3 (by decide)
    obtain ⟨c,c0,c1,c2,c3,hc⟩ := transfer_log g b 3 h0 hj
    exact ⟨c,c0,c1.trans h1,by norm_num [c2,h1,h2],by norm_num [c3,h1,h2,h3],hc⟩
  exact assemble g B tail approx low

end OMA.R_oeis_a393831_R2
