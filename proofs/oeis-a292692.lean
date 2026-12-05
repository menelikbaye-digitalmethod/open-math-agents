import OMAStatements.S_oeis_a292692

-- Problem: A292692: a(n) = A258220(2n,n).
-- Upstream: formal-conjectures statements/oeis-a292692.lean:0 (declaration OMA.S_oeis_a292692.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.


namespace OMA.A292692Proof
open OMA.S_oeis_a292692 Finset

-- Riccati sequence g k m (defined via Fin so termination is automatic)
def g (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | m + 1 =>
      ((2 * m + k : ℕ) : ℚ) * g k m +
        ∑ r : Fin (m + 1), g k r.val * g k (m - r.val)

lemma g_zero (k : ℕ) : g k 0 = 1 := by simp [g]

lemma g_succ (k m : ℕ) :
    g k (m + 1) =
      ((2 * m + k : ℕ) : ℚ) * g k m +
        ∑ r ∈ range (m + 1), g k r * g k (m - r) := by
  rw [g, Fin.sum_univ_eq_sum_range (fun r => g k r * g k (m - r))]

-- p-th Cauchy power of g k
def powG (k : ℕ) : ℕ → ℕ → ℚ
  | 0, m => if m = 0 then 1 else 0
  | p + 1, m => ∑ i ∈ range (m + 1), powG k p i * g k (m - i)

lemma powG_zero_zero (k : ℕ) : powG k 0 0 = 1 := rfl
lemma powG_zero_succ (k m : ℕ) : powG k 0 (m + 1) = 0 := rfl

lemma powG_one (k m : ℕ) : powG k 1 m = g k m := by
  simp only [powG, sum_range_succ']
  have h0 : ∑ i ∈ range m, (if i + 1 = 0 then (1 : ℚ) else 0) * g k (m - (i + 1)) = 0 := by
    apply sum_eq_zero; intro i _; simp
  rw [h0]
  simp

-- Cauchy product helper: sum_{i=0}^m a i * b (m - i) = sum_{i=0}^m b i * a (m - i)
lemma cauchy_comm (a b : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ range (m + 1), a i * b (m - i) = ∑ i ∈ range (m + 1), b i * a (m - i) := by
  rw [← sum_range_reflect (fun i => b i * a (m - i)) (m + 1)]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h1 : m + 1 - 1 - i = m - i := by omega
  have h2 : m - (m - i) = i := by omega
  rw [h1, h2, mul_comm]

-- Cauchy product associativity
lemma cauchy_assoc (a b c : ℕ → ℚ) (m : ℕ) :
    ∑ i ∈ range (m + 1), (∑ j ∈ range (i + 1), a j * b (i - j)) * c (m - i) =
    ∑ j ∈ range (m + 1), a j * (∑ r ∈ range (m - j + 1), b r * c (m - j - r)) := by
  have h1 : ∑ i ∈ range (m + 1), (∑ j ∈ range (i + 1), a j * b (i - j)) * c (m - i) =
      ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 1), if j ≤ i then a j * b (i - j) * c (m - i) else 0 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [sum_mul, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext j
    simp only [mem_range, mem_filter]
    omega
  rw [h1, sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [mul_sum]
  have h2 : (∑ i ∈ range (m + 1), if j ≤ i then a j * b (i - j) * c (m - i) else 0) =
      ∑ i ∈ (range (m + 1)).filter (fun i => j ≤ i), a j * (b (i - j) * c (m - i)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [h2]
  refine sum_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi ⊢
    omega
  · intro i₁ hi₁ i₂ hi₂ h
    simp only [mem_filter, mem_range] at hi₁ hi₂
    omega
  · intro r hr
    rw [mem_range] at hr
    refine ⟨r + j, ?_, by omega⟩
    simp only [mem_filter, mem_range]
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    have : m - j - (i - j) = m - i := by omega
    rw [this]

-- Derivative of Cauchy product: m * (a * b)_m = (a' * b)_m + (a * b')_m
lemma cauchy_deriv (a b : ℕ → ℚ) (m : ℕ) :
    (m : ℚ) * ∑ i ∈ range (m + 1), a i * b (m - i) =
    (∑ i ∈ range (m + 1), (i : ℚ) * a i * b (m - i)) +
    (∑ i ∈ range (m + 1), a i * ((m - i : ℕ) : ℚ) * b (m - i)) := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  have hm : (m : ℚ) = (i : ℚ) + ((m - i : ℕ) : ℚ) := by
    exact_mod_cast (show m = i + (m - i) by omega)
  rw [hm]
  ring

-- Key derivative identity for powG:
-- (p + 1) * sum_{i=0}^m i * g k i * powG k p (m - i) = m * powG k (p + 1) m
lemma powG_deriv (k p m : ℕ) :
    ((p + 1 : ℕ) : ℚ) * ∑ i ∈ range (m + 1), (i : ℚ) * g k i * powG k p (m - i) =
    (m : ℚ) * powG k (p + 1) m := by
  induction p generalizing m with
  | zero =>
      rw [powG_one]
      simp only [powG, zero_add]
      rw [sum_range_succ]
      have h0 : ∑ i ∈ range m, (i : ℚ) * g k i * (if m - i = 0 then (1 : ℚ) else 0) = 0 := by
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
        rw [if_neg (by omega), mul_zero]
      rw [h0, zero_add, Nat.sub_self, if_pos rfl, mul_one]
      simp
  | succ p ih =>
      have hcd := cauchy_deriv (powG k (p + 1)) (g k) m
      change (m : ℚ) * powG k (p + 2) m = _ at hcd
      rw [hcd]
      have hterm1 : ∑ i ∈ range (m + 1), (i : ℚ) * powG k (p + 1) i * g k (m - i) =
          ((p + 1 : ℕ) : ℚ) * ∑ j ∈ range (m + 1), (j : ℚ) * g k j * powG k (p + 1) (m - j) := by
        have hstep : ∑ i ∈ range (m + 1), (i : ℚ) * powG k (p + 1) i * g k (m - i) =
            ((p + 1 : ℕ) : ℚ) * ∑ i ∈ range (m + 1),
              (∑ j ∈ range (i + 1), ((j : ℚ) * g k j) * powG k p (i - j)) * g k (m - i) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro i _
          rw [← ih i]
          ring
        rw [hstep, cauchy_assoc]
        rfl
      have hterm2 : ∑ i ∈ range (m + 1), powG k (p + 1) i * ((m - i : ℕ) : ℚ) * g k (m - i) =
          ∑ j ∈ range (m + 1), (j : ℚ) * g k j * powG k (p + 1) (m - j) := by
        have h2 := cauchy_comm (powG k (p + 1)) (fun j => (j : ℚ) * g k j) m
        simpa [mul_assoc] using h2
      rw [hterm1, hterm2]
      push_cast
      ring

-- Multiply the Riccati recurrence by powG k y:
lemma powG_step (k y m : ℕ) :
    powG k (y + 1) (m + 1) - powG k y (m + 1) =
    ((2 * (m : ℚ)) / ((y + 1 : ℕ) : ℚ) + (k : ℚ)) * powG k (y + 1) m +
      powG k (y + 2) m := by
  have hpeel : powG k (y + 1) (m + 1) =
      powG k y (m + 1) + ∑ i ∈ range (m + 1), g k (i + 1) * powG k y (m - i) := by
    rw [powG, cauchy_comm, sum_range_succ', g_zero, Nat.sub_zero, one_mul, add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    have : m + 1 - (i + 1) = m - i := by omega
    rw [this]
  rw [hpeel, add_sub_cancel_left]
  have hexp : ∑ i ∈ range (m + 1), g k (i + 1) * powG k y (m - i) =
      2 * (∑ i ∈ range (m + 1), (i : ℚ) * g k i * powG k y (m - i)) +
      (k : ℚ) * (∑ i ∈ range (m + 1), g k i * powG k y (m - i)) +
      ∑ i ∈ range (m + 1), (∑ r ∈ range (i + 1), g k r * g k (i - r)) * powG k y (m - i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [g_succ]
    push_cast
    ring
  rw [hexp]
  have hy1 : ((y + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h1 : ∑ i ∈ range (m + 1), (i : ℚ) * g k i * powG k y (m - i) =
      (m : ℚ) / ((y + 1 : ℕ) : ℚ) * powG k (y + 1) m := by
    have hd := powG_deriv k y m
    field_simp [hy1]
    linarith
  have h2 : ∑ i ∈ range (m + 1), g k i * powG k y (m - i) = powG k (y + 1) m := by
    rw [powG, cauchy_comm]
  have h3 : ∑ i ∈ range (m + 1), (∑ r ∈ range (i + 1), g k r * g k (i - r)) * powG k y (m - i) =
      powG k (y + 2) m := by
    rw [cauchy_assoc]
    have hinner : ∀ j ∈ range (m + 1),
        ∑ r ∈ range (m - j + 1), g k r * powG k y (m - j - r) = powG k (y + 1) (m - j) := by
      intro j _
      rw [powG, cauchy_comm]
    rw [sum_congr rfl (fun j hj => by rw [hinner j hj])]
    rw [powG, cauchy_comm]
  rw [h1, h2, h3]
  ring

-- Main characterization of dyckPrefix in terms of powG!
lemma dyckPrefix_eq_powG (k : ℕ) (x : ℕ) :
    ∀ (y : ℤ) (t : Bool),
      (y < 0 ∨ (x : ℤ) < y ∨ ¬ Even (x - y.toNat) → dyckPrefix x y t k = 0) ∧
      (∀ (y₀ m : ℕ), y = (y₀ : ℤ) → x = y₀ + 2 * m →
        dyckPrefix x y false k = powG k (y₀ + 1) m ∧
        dyckPrefix x y true k =
          powG k (y₀ + 1) m +
            (if y₀ = 0 then 0 else ((2 * (m : ℚ)) / (y₀ : ℚ) + (k : ℚ)) * powG k y₀ m)) := by
  induction x with
  | zero =>
      intro y t
      constructor
      · intro h
        rcases h with h | h | h
        · simp [dyckPrefix, show y ≠ 0 by omega]
        · simp [dyckPrefix, show y ≠ 0 by omega]
        · exfalso; exact h ⟨0, by omega⟩
      · intro y₀ m hy hx
        have hy0 : y₀ = 0 := by omega
        have hm0 : m = 0 := by omega
        subst hy0; subst hm0; subst hy
        simp [dyckPrefix, powG_one, g_zero]
  | succ x ih =>
      intro y t
      constructor
      · intro h
        rw [dyckPrefix]
        by_cases hbd : y < 0 ∨ (x + 1 : ℤ) < y
        · rw [if_pos hbd]
        · rw [if_neg hbd]
          have hodd : ¬ Even (x + 1 - y.toNat) := by
            rcases h with h | h | h
            · omega
            · omega
            · exact h
          have h1 : dyckPrefix x (y - 1) false k = 0 := by
            apply (ih (y - 1) false).1
            by_cases hy0 : y = 0
            · left; omega
            · right; right; intro he
              apply hodd
              rcases he with ⟨r, hr⟩
              refine ⟨r, ?_⟩
              omega
          have h2 : dyckPrefix x (y + 1) true k = 0 := by
            apply (ih (y + 1) true).1
            by_cases hyx : (x : ℤ) < y + 1
            · right; left; exact hyx
            · right; right; intro he
              apply hodd
              rcases he with ⟨r, hr⟩
              refine ⟨r + 1, ?_⟩
              omega
          rw [h1, h2]
          ring
      · intro y₀ m hy hx
        have hnotbd : ¬ (y < 0 ∨ ((x + 1 : ℕ) : ℤ) < y) := by omega
        have hdown : dyckPrefix x (y - 1) false k = if y₀ = 0 then 0 else powG k y₀ m := by
          by_cases hy0 : y₀ = 0
          · rw [if_pos hy0]
            apply (ih (y - 1) false).1
            left; omega
          · rw [if_neg hy0]
            have h := ((ih (y - 1) false).2 (y₀ - 1) m (by omega) (by omega)).1
            have hy1 : y₀ - 1 + 1 = y₀ := by omega
            rwa [hy1] at h
        have hup : dyckPrefix x (y + 1) true k =
            if m = 0 then 0
            else powG k (y₀ + 2) (m - 1) +
              ((2 * ((m - 1 : ℕ) : ℚ)) / ((y₀ + 1 : ℕ) : ℚ) + (k : ℚ)) * powG k (y₀ + 1) (m - 1) := by
          by_cases hm0 : m = 0
          · rw [if_pos hm0]
            apply (ih (y + 1) true).1
            right; left; omega
          · rw [if_neg hm0]
            have h := ((ih (y + 1) true).2 (y₀ + 1) (m - 1) (by omega) (by omega)).2
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h
            exact h
        have hfalse : dyckPrefix (x + 1) y false k = powG k (y₀ + 1) m := by
          rw [dyckPrefix]
          have hnb : ¬ (y < 0 ∨ (x + 1 : ℤ) < y) := by exact_mod_cast hnotbd
          rw [if_neg hnb]
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one, hdown, hup]
          cases m with
          | zero =>
              simp only [↓reduceIte, add_zero]
              by_cases hy0 : y₀ = 0
              · omega
              · rw [if_neg hy0]
                have hpow0 : ∀ p, powG k p 0 = 1 := by
                  intro p; induction p with
                  | zero => rfl
                  | succ p ihp => simp [powG, ihp, g_zero]
                rw [hpow0, hpow0]
          | succ m' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel]
              have hs := powG_step k y₀ m'
              by_cases hy0 : y₀ = 0
              · rw [if_pos hy0, zero_add]
                subst hy0
                rw [powG_zero_succ, sub_zero] at hs
                linarith
              · rw [if_neg hy0]
                linarith
        refine ⟨hfalse, ?_⟩
        rw [dyckPrefix]
        have hnb : ¬ (y < 0 ∨ (x + 1 : ℤ) < y) := by exact_mod_cast hnotbd
        rw [if_neg hnb]
        simp only [↓reduceIte]
        have hfalse' : dyckPrefix x (y - 1) false k + dyckPrefix x (y + 1) true k =
            powG k (y₀ + 1) m := by
          have hf := hfalse
          rw [dyckPrefix, if_neg hnb] at hf
          simpa only [Bool.false_eq_true, ↓reduceIte, mul_one] using hf
        by_cases hy0 : y₀ = 0
        · rw [if_pos hy0, add_zero]
          have hdz : dyckPrefix x (y - 1) false k = 0 := by rwa [if_pos hy0] at hdown
          rw [hdz] at hfalse' ⊢
          simpa using hfalse'
        · rw [if_neg hy0]
          have hdn : dyckPrefix x (y - 1) false k = powG k y₀ m := by rwa [if_neg hy0] at hdown
          have hcoeff : ((x + 1 : ℚ) + (k : ℚ) * (y : ℚ)) / (y : ℚ) - 1 =
              (2 * (m : ℚ)) / (y₀ : ℚ) + (k : ℚ) := by
            have hxQ : (x + 1 : ℚ) = (y₀ : ℚ) + 2 * (m : ℚ) := by exact_mod_cast hx
            have hyQ : (y : ℚ) = (y₀ : ℚ) := by exact_mod_cast hy
            rw [hxQ, hyQ]
            have hy0Q : (y₀ : ℚ) ≠ 0 := by exact_mod_cast hy0
            field_simp [hy0Q]
            ring
          calc dyckPrefix x (y - 1) false k * (((x + 1 : ℚ) + (k : ℚ) * (y : ℚ)) / (y : ℚ)) +
                dyckPrefix x (y + 1) true k
              = (dyckPrefix x (y - 1) false k + dyckPrefix x (y + 1) true k) +
                  dyckPrefix x (y - 1) false k * ((((x + 1 : ℚ) + (k : ℚ) * (y : ℚ)) / (y : ℚ)) - 1) := by ring
            _ = powG k (y₀ + 1) m + ((2 * (m : ℚ)) / (y₀ : ℚ) + (k : ℚ)) * powG k y₀ m := by
                rw [hfalse', hdn, hcoeff]; ring

theorem A258219_eq_g (n k : ℕ) : A258219 n k = g k n := by
  unfold A258219
  have h := ((dyckPrefix_eq_powG k (2 * n) 0 false).2 0 n rfl (by omega)).1
  simpa [powG_one] using h

-- Helper identity for binomial coefficients: (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1)
lemma succ_mul_choose (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add]
          have h1 := ih k
          have h2 := ih (k + 1)
          rw [Nat.choose_succ_succ n k] at h1 ⊢
          simp only [Nat.succ_eq_add_one] at *
          linarith

-- Step 2: Convolution identity 2*m * tc m k = sum_{j=0}^{m-1} tc j k * g k (m - j)
def P (m : ℕ) (k : ℚ) : ℚ := ∏ i ∈ range m, (k + 2 * (i : ℚ) + 1)

def tcCoeff (m : ℕ) : ℚ := (Nat.choose (2 * m) m : ℚ) / 4 ^ m

def tc (m : ℕ) (k : ℚ) : ℚ := tcCoeff m * P m k

lemma tc_zero (k : ℚ) : tc 0 k = 1 := by
  simp [tc, tcCoeff, P]

lemma P_succ (m : ℕ) (k : ℚ) : P (m + 1) k = (k + 2 * (m : ℚ) + 1) * P m k := by
  simp [P, prod_range_succ, mul_comm]

lemma tcCoeff_succ (m : ℕ) :
    2 * ((m + 1 : ℕ) : ℚ) * tcCoeff (m + 1) = (2 * (m : ℚ) + 1) * tcCoeff m := by
  unfold tcCoeff
  have hch : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
    have h1 := succ_mul_choose (2 * m + 1) m
    have h2 := succ_mul_choose (2 * m) m
    have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      rw [show 2 * m + 1 - m = m + 1 by omega] at this
      exact this.symm
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    nlinarith
  have hchQ : ((m + 1 : ℕ) : ℚ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
      2 * (2 * (m : ℚ) + 1) * (Nat.choose (2 * m) m : ℚ) := by
    exact_mod_cast hch
  rw [pow_succ]
  have h4 : (4 : ℚ) ^ m ≠ 0 := by positivity
  field_simp [h4]
  linarith

lemma tc_succ (m : ℕ) (k : ℚ) :
    2 * ((m + 1 : ℕ) : ℚ) * tc (m + 1) k =
    (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 1 + k) * tc m k := by
  unfold tc
  rw [P_succ]
  have h := tcCoeff_succ m
  calc 2 * ((m + 1 : ℕ) : ℚ) * (tcCoeff (m + 1) * ((k + 2 * (m : ℚ) + 1) * P m k))
      = (2 * ((m + 1 : ℕ) : ℚ) * tcCoeff (m + 1)) * (k + 2 * (m : ℚ) + 1) * P m k := by ring
    _ = ((2 * (m : ℚ) + 1) * tcCoeff m) * (k + 2 * (m : ℚ) + 1) * P m k := by rw [h]
    _ = (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 1 + k) * (tcCoeff m * P m k) := by ring

-- Define h recursively via Fin so termination is automatic!
def hSeq (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | m + 1 =>
      2 * ((m + 1 : ℕ) : ℚ) * tc (m + 1) (k : ℚ) -
        ∑ j : Fin m, tc (j.val + 1) (k : ℚ) * hSeq k (m - j.val)

lemma hSeq_zero (k : ℕ) : hSeq k 0 = 1 := by simp [hSeq]

lemma hSeq_succ (k m : ℕ) :
    hSeq k (m + 1) =
      2 * ((m + 1 : ℕ) : ℚ) * tc (m + 1) (k : ℚ) -
        ∑ j ∈ range m, tc (j + 1) (k : ℚ) * hSeq k (m - j) := by
  rw [hSeq, Fin.sum_univ_eq_sum_range (fun j => tc (j + 1) (k : ℚ) * hSeq k (m - j))]

lemma hSeq_conv (k m : ℕ) :
    ∑ j ∈ range (m + 1), tc j (k : ℚ) * (if m - j = 0 then 0 else hSeq k (m - j)) =
    2 * (m : ℚ) * tc m (k : ℚ) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        tc_zero, one_mul]
      rw [sum_range_succ]
      simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero]
      have hsub : ∀ j ∈ range m,
          (if m + 1 - (j + 1) = 0 then (0 : ℚ) else hSeq k (m + 1 - (j + 1))) = hSeq k (m - j) := by
        intro j hj
        rw [mem_range] at hj
        have h1 : m + 1 - (j + 1) = m - j := by omega
        have h2 : m - j ≠ 0 := by omega
        rw [h1, if_neg h2]
      rw [sum_congr rfl (fun j hj => by rw [hsub j hj])]
      rw [hSeq_succ]
      ring

lemma hSeq_conv' (k m : ℕ) (_hm : 1 ≤ m) :
    ∑ j ∈ range m, tc j (k : ℚ) * hSeq k (m - j) = 2 * (m : ℚ) * tc m (k : ℚ) := by
  have h := hSeq_conv k m
  rw [sum_range_succ] at h
  simp only [Nat.sub_self, ↓reduceIte, mul_zero, add_zero] at h
  rw [← h]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [if_neg (by omega)]

def h1 (k : ℕ) (m : ℕ) : ℚ := if m = 0 then 0 else hSeq k m

lemma hSeq_riccati_aux (k m : ℕ) :
    ∑ j ∈ range (m + 1), tc j (k : ℚ) *
      (h1 k (m + 1 - j) -
        (((2 * (m - j) + k : ℕ) : ℚ) * hSeq k (m - j) +
          ∑ r ∈ range (m - j + 1), hSeq k r * hSeq k (m - j - r))) = 0 := by
  have hLHS : ∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m + 1 - j) =
      2 * ((m + 1 : ℕ) : ℚ) * tc (m + 1) (k : ℚ) := by
    have h := hSeq_conv' k (m + 1) (by omega)
    rw [← h]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp [h1, show m + 1 - j ≠ 0 by omega]
  have hRHS_tc : 2 * ((m + 1 : ℕ) : ℚ) * tc (m + 1) (k : ℚ) =
      2 * (m : ℚ) * (2 * (m : ℚ) * tc m (k : ℚ)) +
      ((k : ℚ) + 2) * (2 * (m : ℚ) * tc m (k : ℚ)) +
      ((k : ℚ) + 1) * tc m (k : ℚ) := by
    rw [tc_succ]
    ring
  have hY1 : ∀ n, ∑ j ∈ range (n + 1), tc j (k : ℚ) * h1 k (n - j) = 2 * (n : ℚ) * tc n (k : ℚ) :=
    fun n => hSeq_conv k n
  have hY2 : 2 * (m : ℚ) * (2 * (m : ℚ) * tc m (k : ℚ)) =
      ∑ j ∈ range (m + 1), tc j (k : ℚ) *
        (2 * ((m - j : ℕ) : ℚ) * h1 k (m - j) +
          ∑ r ∈ range (m - j + 1), h1 k r * h1 k (m - j - r)) := by
    rw [← hY1 m]
    have hcd := cauchy_deriv (fun j => tc j (k : ℚ)) (h1 k) m
    have h2cd : 2 * (m : ℚ) * ∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m - j) =
        (∑ j ∈ range (m + 1), (2 * (j : ℚ) * tc j (k : ℚ)) * h1 k (m - j)) +
        (∑ j ∈ range (m + 1), tc j (k : ℚ) * (2 * ((m - j : ℕ) : ℚ) * h1 k (m - j))) := by
      have hmul2 : 2 * ((m : ℚ) * ∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m - j)) =
          2 * (∑ i ∈ range (m + 1), (i : ℚ) * tc i (k : ℚ) * h1 k (m - i)) +
          2 * (∑ i ∈ range (m + 1), tc i (k : ℚ) * ((m - i : ℕ) : ℚ) * h1 k (m - i)) := by
        rw [hcd, mul_add]
      calc 2 * (m : ℚ) * ∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m - j)
          = 2 * ((m : ℚ) * ∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m - j)) := by ring
        _ = 2 * (∑ i ∈ range (m + 1), (i : ℚ) * tc i (k : ℚ) * h1 k (m - i)) +
            2 * (∑ i ∈ range (m + 1), tc i (k : ℚ) * ((m - i : ℕ) : ℚ) * h1 k (m - i)) := hmul2
        _ = (∑ j ∈ range (m + 1), (2 * (j : ℚ) * tc j (k : ℚ)) * h1 k (m - j)) +
            (∑ j ∈ range (m + 1), tc j (k : ℚ) * (2 * ((m - j : ℕ) : ℚ) * h1 k (m - j))) := by
            rw [mul_sum, mul_sum]
            congr 1 <;> (apply sum_congr rfl; intro i _; ring)
    rw [h2cd]
    have hfirst : ∑ j ∈ range (m + 1), (2 * (j : ℚ) * tc j (k : ℚ)) * h1 k (m - j) =
        ∑ j ∈ range (m + 1), tc j (k : ℚ) * ∑ r ∈ range (m - j + 1), h1 k r * h1 k (m - j - r) := by
      have : ∑ j ∈ range (m + 1), (2 * (j : ℚ) * tc j (k : ℚ)) * h1 k (m - j) =
          ∑ j ∈ range (m + 1), (∑ r ∈ range (j + 1), tc r (k : ℚ) * h1 k (j - r)) * h1 k (m - j) := by
        apply sum_congr rfl
        intro j _
        rw [hY1 j]
      rw [this, cauchy_assoc]
    rw [hfirst, add_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have halg : ∀ n : ℕ,
      2 * (n : ℚ) * h1 k n + (∑ r ∈ range (n + 1), h1 k r * h1 k (n - r)) +
      ((k : ℚ) + 2) * h1 k n + ((k : ℚ) + 1) * (if n = 0 then (1 : ℚ) else 0) =
      ((2 * n + k : ℕ) : ℚ) * hSeq k n + ∑ r ∈ range (n + 1), hSeq k r * hSeq k (n - r) := by
    intro n
    have hsplit : ∀ r, hSeq k r = h1 k r + (if r = 0 then 1 else 0) := by
      intro r; cases r <;> simp [h1, hSeq_zero]
    have hconv_hSeq : ∑ r ∈ range (n + 1), hSeq k r * hSeq k (n - r) =
        (∑ r ∈ range (n + 1), h1 k r * h1 k (n - r)) + 2 * h1 k n +
        (if n = 0 then 1 else 0) := by
      have h1_sum : ∑ r ∈ range (n + 1), hSeq k r * hSeq k (n - r) =
          (∑ r ∈ range (n + 1), h1 k r * h1 k (n - r)) +
          (∑ r ∈ range (n + 1), h1 k r * (if n - r = 0 then 1 else 0)) +
          (∑ r ∈ range (n + 1), (if r = 0 then 1 else 0) * h1 k (n - r)) +
          (∑ r ∈ range (n + 1), (if r = 0 then (1 : ℚ) else 0) * (if n - r = 0 then 1 else 0)) := by
        simp_rw [← sum_add_distrib]
        apply sum_congr rfl
        intro r _
        rw [hsplit r, hsplit (n - r)]
        ring
      rw [h1_sum]
      have ha : ∑ r ∈ range (n + 1), h1 k r * (if n - r = 0 then (1 : ℚ) else 0) = h1 k n := by
        rw [sum_range_succ]
        have hz : ∑ r ∈ range n, h1 k r * (if n - r = 0 then (1 : ℚ) else 0) = 0 := by
          apply sum_eq_zero; intro r hr; rw [mem_range] at hr
          rw [if_neg (by omega), mul_zero]
        rw [hz, zero_add, Nat.sub_self, if_pos rfl, mul_one]
      have hb : ∑ r ∈ range (n + 1), (if r = 0 then (1 : ℚ) else 0) * h1 k (n - r) = h1 k n := by
        rw [sum_range_succ']
        have hz : ∑ r ∈ range n, (if r + 1 = 0 then (1 : ℚ) else 0) * h1 k (n - (r + 1)) = 0 := by
          apply sum_eq_zero; intro r _; simp
        rw [hz, zero_add, if_pos rfl, one_mul, Nat.sub_zero]
      have hc : ∑ r ∈ range (n + 1),
          (if r = 0 then (1 : ℚ) else 0) * (if n - r = 0 then 1 else 0) =
          (if n = 0 then 1 else 0) := by
        rw [sum_range_succ']
        have hz : ∑ r ∈ range n,
            (if r + 1 = 0 then (1 : ℚ) else 0) * (if n - (r + 1) = 0 then 1 else 0) = 0 := by
          apply sum_eq_zero; intro r _; simp
        rw [hz, zero_add, if_pos rfl, one_mul, Nat.sub_zero]
      rw [ha, hb, hc]; ring
    rw [hconv_hSeq, hsplit n]
    cases n with
    | zero => simp [h1]
    | succ n => simp [h1]; ring
  have hdelta : tc m (k : ℚ) = ∑ j ∈ range (m + 1), tc j (k : ℚ) * (if m - j = 0 then 1 else 0) := by
    rw [sum_range_succ]
    have hz : ∑ j ∈ range m, tc j (k : ℚ) * (if m - j = 0 then (1 : ℚ) else 0) = 0 := by
      apply sum_eq_zero; intro j hj; rw [mem_range] at hj
      rw [if_neg (by omega), mul_zero]
    rw [hz, zero_add, Nat.sub_self, if_pos rfl, mul_one]
  have htot : ∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m + 1 - j) =
      ∑ j ∈ range (m + 1), tc j (k : ℚ) *
        (((2 * (m - j) + k : ℕ) : ℚ) * hSeq k (m - j) +
          ∑ r ∈ range (m - j + 1), hSeq k r * hSeq k (m - j - r)) := by
    rw [hLHS, hRHS_tc, hY2, ← hY1 m]
    nth_rw 1 [hdelta]
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← halg (m - j)]
    ring
  have hsub : ∑ j ∈ range (m + 1), tc j (k : ℚ) *
      (h1 k (m + 1 - j) -
        (((2 * (m - j) + k : ℕ) : ℚ) * hSeq k (m - j) +
          ∑ r ∈ range (m - j + 1), hSeq k r * hSeq k (m - j - r))) =
      (∑ j ∈ range (m + 1), tc j (k : ℚ) * h1 k (m + 1 - j)) -
      (∑ j ∈ range (m + 1), tc j (k : ℚ) *
        (((2 * (m - j) + k : ℕ) : ℚ) * hSeq k (m - j) +
          ∑ r ∈ range (m - j + 1), hSeq k r * hSeq k (m - j - r))) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [hsub, htot, sub_self]

theorem hSeq_eq_g (k m : ℕ) : hSeq k m = g k m := by
  have hric : ∀ m, hSeq k (m + 1) =
      ((2 * m + k : ℕ) : ℚ) * hSeq k m + ∑ r ∈ range (m + 1), hSeq k r * hSeq k (m - r) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        have haux := hSeq_riccati_aux k m
        rw [sum_range_succ'] at haux
        have htail : ∑ j ∈ range m, tc (j + 1) (k : ℚ) *
            (h1 k (m + 1 - (j + 1)) -
              (((2 * (m - (j + 1)) + k : ℕ) : ℚ) * hSeq k (m - (j + 1)) +
                ∑ r ∈ range (m - (j + 1) + 1), hSeq k r * hSeq k (m - (j + 1) - r))) = 0 := by
          apply sum_eq_zero
          intro j hj
          rw [mem_range] at hj
          have h1eq : m + 1 - (j + 1) = (m - (j + 1)) + 1 := by omega
          have hlt : m - (j + 1) < m := by omega
          rw [h1eq]
          simp only [h1, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [ih (m - (j + 1)) hlt, sub_self, mul_zero]
        rw [htail, zero_add] at haux
        simp only [tc_zero, Nat.sub_zero, one_mul, h1, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte] at haux
        linarith
  induction m using Nat.strong_induction_on with
  | h m ih =>
      cases m with
      | zero => rw [hSeq_zero, g_zero]
      | succ m =>
          rw [hric m, g_succ, ih m (by omega)]
          congr 1
          apply sum_congr rfl
          intro r hr
          rw [mem_range] at hr
          rw [ih r (by omega), ih (m - r) (by omega)]

theorem conv_identity (k m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range m, tc j (k : ℚ) * A258219 (m - j) k = 2 * (m : ℚ) * tc m (k : ℚ) := by
  have h := hSeq_conv' k m hm
  rw [← h]
  apply sum_congr rfl
  intro j _
  rw [A258219_eq_g, hSeq_eq_g]

end OMA.A292692Proof

namespace OMA.A292692Delta
open OMA.S_oeis_a292692 Finset

-- Forward difference divided by r!
def delta (r : ℕ) (f : ℕ → ℚ) : ℚ :=
  (∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * f i) /
    (Nat.factorial r : ℚ)

lemma A258220_eq_delta (m r : ℕ) :
    A258220 m r = delta r (fun k => A258219 m k) := rfl

lemma delta_congr {r : ℕ} {f h : ℕ → ℚ} (heq : ∀ i ≤ r, f i = h i) :
    delta r f = delta r h := by
  unfold delta
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [heq i (by omega)]

lemma delta_zero_fun (r : ℕ) : delta r (fun _ => 0) = 0 := by
  simp [delta]

lemma delta_add (r : ℕ) (f h : ℕ → ℚ) :
    delta r (fun k => f k + h k) = delta r f + delta r h := by
  unfold delta
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma delta_sub (r : ℕ) (f h : ℕ → ℚ) :
    delta r (fun k => f k - h k) = delta r f - delta r h := by
  unfold delta
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma delta_const_mul (r : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    delta r (fun k => c * f k) = c * delta r f := by
  unfold delta
  rw [mul_div_assoc', mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

lemma delta_sum {ι : Type*} (s : Finset ι) (r : ℕ) (f : ι → ℕ → ℚ) :
    delta r (fun k => ∑ a ∈ s, f a k) = ∑ a ∈ s, delta r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [delta_zero_fun]
  | insert a s ha ih =>
      simp only [sum_insert ha, delta_add, ih]

lemma delta_const (c : ℚ) (r : ℕ) :
    delta r (fun _ => c) = if r = 0 then c else 0 := by
  cases r with
  | zero => simp [delta]
  | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, delta]
      have hbin : ∑ i ∈ range (r + 1 + 1), (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) = 0 := by
        have h := add_pow (1 : ℚ) (-1 : ℚ) (r + 1)
        simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero r)] at h
        rw [h]
        apply sum_congr rfl
        intro i _
        ring
      have hfac : ∑ i ∈ range (r + 1 + 1), (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * c =
          (∑ i ∈ range (r + 1 + 1), (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ)) * c := by
        rw [sum_mul]
      rw [hfac, hbin, zero_mul, zero_div]

lemma succ_mul_choose' (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Nat.choose_succ_succ (n + 1) (k + 1), mul_add]
          have h1 := ih k
          have h2 := ih (k + 1)
          rw [Nat.choose_succ_succ n k] at h1 ⊢
          simp only [Nat.succ_eq_add_one] at *
          linarith

-- Key shift identity: delta r ((k + c) * f k) = (if r = 0 then 0 else delta (r - 1) f) + (r + c) * delta r f
lemma delta_mul_linear (r : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    delta r (fun k => ((k : ℚ) + c) * f k) =
      (if r = 0 then 0 else delta (r - 1) f) + ((r : ℚ) + c) * delta r f := by
  cases r with
  | zero => simp [delta]
  | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      unfold delta
      have hsplit :
          ∑ i ∈ range (r + 1 + 1), (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * (((i : ℚ) + c) * f i) =
          (((r + 1 : ℕ) : ℚ) + c) * (∑ i ∈ range (r + 1 + 1), (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * f i) +
          ((r + 1 : ℕ) : ℚ) * (∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * f i) := by
        rw [mul_sum, mul_sum]
        rw [sum_range_succ (f := fun i => (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * (((i : ℚ) + c) * f i))]
        rw [sum_range_succ (f := fun i => (((r + 1 : ℕ) : ℚ) + c) * ((-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * f i))]
        have hmain :
            ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * (((i : ℚ) + c) * f i) =
            (∑ i ∈ range (r + 1), (((r + 1 : ℕ) : ℚ) + c) * ((-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * f i)) +
            ∑ i ∈ range (r + 1), ((r + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * f i) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro i hi
          rw [mem_range] at hi
          have hpow : (-1 : ℚ) ^ (r + 1 - i) = -((-1 : ℚ) ^ (r - i)) := by
            rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ]
            ring
          have hch : (r + 1 - i) * Nat.choose (r + 1) i = (r + 1) * Nat.choose r i := by
            have h2 := succ_mul_choose' r (r - i)
            rw [← Nat.choose_symm (by omega : i ≤ r)]
            rw [← Nat.choose_symm (by omega : i ≤ r + 1)]
            have hsub : r + 1 - i = (r - i) + 1 := by omega
            rw [hsub]
            linarith
          have hchQ : (((r + 1 : ℕ) : ℚ) - (i : ℚ)) * (Nat.choose (r + 1) i : ℚ) =
              ((r + 1 : ℕ) : ℚ) * (Nat.choose r i : ℚ) := by
            have : ((r + 1 - i : ℕ) : ℚ) * (Nat.choose (r + 1) i : ℚ) =
                ((r + 1 : ℕ) : ℚ) * (Nat.choose r i : ℚ) := by exact_mod_cast hch
            rw [Nat.cast_sub (by omega : i ≤ r + 1)] at this
            exact this
          rw [hpow]
          have hstep : -((-1 : ℚ) ^ (r - i)) * (Nat.choose (r + 1) i : ℚ) * (((i : ℚ) + c) * f i) -
              (((r + 1 : ℕ) : ℚ) + c) * (-((-1 : ℚ) ^ (r - i)) * (Nat.choose (r + 1) i : ℚ) * f i) =
              (-1 : ℚ) ^ (r - i) * ((((r + 1 : ℕ) : ℚ) - (i : ℚ)) * (Nat.choose (r + 1) i : ℚ)) * f i := by
            ring
          rw [hchQ] at hstep
          linarith
        rw [hmain]
        ring
      rw [hsplit]
      have hfac : (Nat.factorial (r + 1) : ℚ) = ((r + 1 : ℕ) : ℚ) * (Nat.factorial r : ℚ) := by
        exact_mod_cast Nat.factorial_succ r
      have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have hrf : (Nat.factorial r : ℚ) ≠ 0 := by positivity
      rw [hfac]
      field_simp [hr1, hrf]
      ring

-- Newton interpolation: for k ≤ r, f k = sum_{a=0}^r delta a f * descFactorial k a
lemma newton_interp (f : ℕ → ℚ) (k r : ℕ) (hkr : k ≤ r) :
    f k = ∑ a ∈ range (r + 1), delta a f * (Nat.descFactorial k a : ℚ) := by
  -- First note descFactorial k a = choose k a * a!
  have hdesc : ∀ a, delta a f * (Nat.descFactorial k a : ℚ) =
      (Nat.choose k a : ℚ) * ∑ i ∈ range (a + 1), (-1 : ℚ) ^ (a - i) * (Nat.choose a i : ℚ) * f i := by
    intro a
    unfold delta
    have hdf : (Nat.descFactorial k a : ℚ) = (Nat.choose k a : ℚ) * (Nat.factorial a : ℚ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k a |>.trans (mul_comm _ _)
    have haf : (Nat.factorial a : ℚ) ≠ 0 := by positivity
    rw [hdf]
    field_simp [haf]
  simp_rw [hdesc, mul_sum]
  -- Swap sums over a ∈ range (r + 1) and i ≤ a:
  have hswap : ∑ a ∈ range (r + 1), ∑ i ∈ range (a + 1),
      (Nat.choose k a : ℚ) * ((-1 : ℚ) ^ (a - i) * (Nat.choose a i : ℚ) * f i) =
      ∑ i ∈ range (r + 1), f i *
        ∑ a ∈ (range (r + 1)).filter (fun a => i ≤ a),
          (Nat.choose k a : ℚ) * (Nat.choose a i : ℚ) * (-1 : ℚ) ^ (a - i) := by
    have h1 : ∀ a ∈ range (r + 1), ∑ i ∈ range (a + 1),
        (Nat.choose k a : ℚ) * ((-1 : ℚ) ^ (a - i) * (Nat.choose a i : ℚ) * f i) =
        ∑ i ∈ range (r + 1), if i ≤ a then
          (Nat.choose k a : ℚ) * ((-1 : ℚ) ^ (a - i) * (Nat.choose a i : ℚ) * f i) else 0 := by
      intro a ha
      rw [mem_range] at ha
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext i; simp only [mem_range, mem_filter]; omega
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro i _
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [hswap]
  -- For each i ≤ r, the inner sum is (if i = k then 1 else 0)!
  have hinner : ∀ i ∈ range (r + 1),
      ∑ a ∈ (range (r + 1)).filter (fun a => i ≤ a),
        (Nat.choose k a : ℚ) * (Nat.choose a i : ℚ) * (-1 : ℚ) ^ (a - i) =
      if i = k then 1 else 0 := by
    intro i hi
    rw [mem_range] at hi
    by_cases hik : i ≤ k
    · -- Terms with a > k vanish since choose k a = 0
      have hcut : ∑ a ∈ (range (r + 1)).filter (fun a => i ≤ a),
          (Nat.choose k a : ℚ) * (Nat.choose a i : ℚ) * (-1 : ℚ) ^ (a - i) =
          ∑ t ∈ range (k - i + 1),
            (Nat.choose k (i + t) : ℚ) * (Nat.choose (i + t) i : ℚ) * (-1 : ℚ) ^ t := by
        have hfilt : ∑ a ∈ (range (r + 1)).filter (fun a => i ≤ a),
            (Nat.choose k a : ℚ) * (Nat.choose a i : ℚ) * (-1 : ℚ) ^ (a - i) =
            ∑ a ∈ (range (r + 1)).filter (fun a => i ≤ a ∧ a ≤ k),
              (Nat.choose k a : ℚ) * (Nat.choose a i : ℚ) * (-1 : ℚ) ^ (a - i) := by
          symm
          apply sum_subset
          · intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩
          · intro a ha hna
            simp only [mem_filter, mem_range] at ha hna
            have hgt : k < a := by omega
            simp [Nat.choose_eq_zero_of_lt hgt]
        rw [hfilt]
        refine sum_bij (fun a _ => a - i) ?_ ?_ ?_ ?_
        · intro a ha; simp only [mem_filter, mem_range] at ha ⊢; omega
        · intro a₁ ha₁ a₂ ha₂ h; simp only [mem_filter] at ha₁ ha₂; omega
        · intro t ht; rw [mem_range] at ht
          refine ⟨i + t, ?_, by omega⟩
          simp only [mem_filter, mem_range]; omega
        · intro a ha; simp only [mem_filter] at ha
          have : i + (a - i) = a := by omega
          rw [this]
      rw [hcut]
      -- Use choose k (i+t) * choose (i+t) i = choose k i * choose (k-i) t
      have hcomb : ∀ t ∈ range (k - i + 1),
          (Nat.choose k (i + t) : ℚ) * (Nat.choose (i + t) i : ℚ) * (-1 : ℚ) ^ t =
          (Nat.choose k i : ℚ) * ((Nat.choose (k - i) t : ℚ) * (-1 : ℚ) ^ t) := by
        intro t ht
        rw [mem_range] at ht
        have hN : Nat.choose k (i + t) * Nat.choose (i + t) i = Nat.choose k i * Nat.choose (k - i) t := by
          have := @Nat.choose_mul k (i + t) i (by omega)
          rw [show i + t - i = t by omega] at this
          exact this
        have hQ : (Nat.choose k (i + t) : ℚ) * (Nat.choose (i + t) i : ℚ) =
            (Nat.choose k i : ℚ) * (Nat.choose (k - i) t : ℚ) := by exact_mod_cast hN
        rw [hQ]; ring
      rw [sum_congr rfl hcomb, ← mul_sum]
      by_cases heq : i = k
      · subst heq; simp
      · rw [if_neg heq]
        have hpos : 0 < k - i := by omega
        have hbin := add_pow (-1 : ℚ) (1 : ℚ) (k - i)
        simp only [neg_add_cancel, zero_pow (by omega : k - i ≠ 0)] at hbin
        have hsum0 : ∑ t ∈ range (k - i + 1), (Nat.choose (k - i) t : ℚ) * (-1 : ℚ) ^ t = 0 := by
          rw [hbin]
          apply sum_congr rfl
          intro t _
          ring
        rw [hsum0, mul_zero]
    · rw [if_neg (by omega)]
      apply sum_eq_zero
      intro a ha
      simp only [mem_filter] at ha
      have hgt : k < a := by omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  rw [sum_congr rfl (fun i hi => by rw [hinner i hi])]
  simp [mem_range, show k < r + 1 by omega]

-- Monotonicity of delta r (descFactorial · a * h) with respect to delta s h for r - a ≤ s ≤ r!
lemma delta_desc_mul_mono (a : ℕ) :
    ∀ (r : ℕ) (h₁ h₂ : ℕ → ℚ),
      (∀ s, r - a ≤ s → s ≤ r → delta s h₁ ≤ delta s h₂) →
      delta r (fun k => (Nat.descFactorial k a : ℚ) * h₁ k) ≤
      delta r (fun k => (Nat.descFactorial k a : ℚ) * h₂ k) := by
  induction a with
  | zero =>
      intro r h₁ h₂ hle
      simpa using hle r (by omega) le_rfl
  | succ a ih =>
      intro r h₁ h₂ hle
      by_cases hra : r < a + 1
      · have h0 : ∀ h : ℕ → ℚ, delta r (fun k => (Nat.descFactorial k (a + 1) : ℚ) * h k) = 0 := by
          intro h
          rw [← delta_zero_fun r]
          apply delta_congr
          intro i hi
          have h0' : Nat.descFactorial i (a + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
          rw [h0']; simp
        rw [h0 h₁, h0 h₂]
      · -- r ≥ a + 1: use descFactorial k (a + 1) = (k - a) * descFactorial k a
        have hdesc_step : ∀ (h : ℕ → ℚ),
            delta r (fun k => (Nat.descFactorial k (a + 1) : ℚ) * h k) =
            delta r (fun k => ((k : ℚ) + (-(a : ℚ))) * ((Nat.descFactorial k a : ℚ) * h k)) := by
          intro h
          apply delta_congr
          intro k _
          by_cases hka : k < a
          · have h1 : Nat.descFactorial k (a + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
            have h2 : Nat.descFactorial k a = 0 := Nat.descFactorial_eq_zero_iff_lt.2 (by omega)
            rw [h1, h2]; simp
          · have hN : Nat.descFactorial k (a + 1) = (k - a) * Nat.descFactorial k a := by
              rw [Nat.descFactorial_succ, mul_comm]
            have hQ : (Nat.descFactorial k (a + 1) : ℚ) = ((k : ℚ) - (a : ℚ)) * (Nat.descFactorial k a : ℚ) := by
              have : (Nat.descFactorial k (a + 1) : ℚ) = ((k - a : ℕ) : ℚ) * (Nat.descFactorial k a : ℚ) := by
                exact_mod_cast hN
              rw [Nat.cast_sub (by omega : a ≤ k)] at this
              exact this
            rw [hQ]; ring
        rw [hdesc_step h₁, hdesc_step h₂, delta_mul_linear, delta_mul_linear]
        have hr0 : r ≠ 0 := by omega
        rw [if_neg hr0, if_neg hr0]
        have h1 := ih (r - 1) h₁ h₂ (fun s hs1 hs2 => hle s (by omega) (by omega))
        have h2 := ih r h₁ h₂ (fun s hs1 hs2 => hle s (by omega) (by omega))
        have hcoeff : (0 : ℚ) ≤ (r : ℚ) + -(a : ℚ) := by
          have : (a : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show a ≤ r by omega)
          linarith
        nlinarith

-- General monotonicity for delta r (f * h) when f has nonnegative delta up to degree d!
lemma delta_mul_mono_deg (d r : ℕ) (f h₁ h₂ : ℕ → ℚ)
    (hf_nn : ∀ a ≤ r, 0 ≤ delta a f)
    (hf_deg : ∀ a, d < a → delta a f = 0)
    (hle : ∀ s, r - d ≤ s → s ≤ r → delta s h₁ ≤ delta s h₂) :
    delta r (fun k => f k * h₁ k) ≤ delta r (fun k => f k * h₂ k) := by
  have hrep : ∀ h : ℕ → ℚ,
      delta r (fun k => f k * h k) =
      ∑ a ∈ range (r + 1), delta a f * delta r (fun k => (Nat.descFactorial k a : ℚ) * h k) := by
    intro h
    have h1 : delta r (fun k => f k * h k) =
        delta r (fun k => ∑ a ∈ range (r + 1), delta a f * ((Nat.descFactorial k a : ℚ) * h k)) := by
      apply delta_congr
      intro k hk
      rw [newton_interp f k r hk, sum_mul]
      apply sum_congr rfl
      intro a _; ring
    rw [h1, delta_sum]
    apply sum_congr rfl
    intro a _
    rw [delta_const_mul]
  rw [hrep h₁, hrep h₂]
  apply sum_le_sum
  intro a ha
  rw [mem_range] at ha
  by_cases had : a ≤ d
  · apply mul_le_mul_of_nonneg_left _ (hf_nn a (by omega))
    exact delta_desc_mul_mono a r h₁ h₂ (fun s hs1 hs2 => hle s (by omega) hs2)
  · rw [hf_deg a (by omega), zero_mul, zero_mul]

lemma delta_mul_mono (r : ℕ) (f h₁ h₂ : ℕ → ℚ)
    (hf_nn : ∀ a ≤ r, 0 ≤ delta a f)
    (hle : ∀ s ≤ r, delta s h₁ ≤ delta s h₂) :
    delta r (fun k => f k * h₁ k) ≤ delta r (fun k => f k * h₂ k) := by
  have hrep : ∀ h : ℕ → ℚ,
      delta r (fun k => f k * h k) =
      ∑ a ∈ range (r + 1), delta a f * delta r (fun k => (Nat.descFactorial k a : ℚ) * h k) := by
    intro h
    have h1 : delta r (fun k => f k * h k) =
        delta r (fun k => ∑ a ∈ range (r + 1), delta a f * ((Nat.descFactorial k a : ℚ) * h k)) := by
      apply delta_congr
      intro k hk
      rw [newton_interp f k r hk, sum_mul]
      apply sum_congr rfl
      intro a _; ring
    rw [h1, delta_sum]
    apply sum_congr rfl
    intro a _
    rw [delta_const_mul]
  rw [hrep h₁, hrep h₂]
  apply sum_le_sum
  intro a ha
  rw [mem_range] at ha
  apply mul_le_mul_of_nonneg_left _ (hf_nn a (by omega))
  exact delta_desc_mul_mono a r h₁ h₂ (fun s _ hs2 => hle s hs2)

lemma delta_mul_nonneg (r : ℕ) (f h : ℕ → ℚ)
    (hf : ∀ a ≤ r, 0 ≤ delta a f) (hh : ∀ b ≤ r, 0 ≤ delta b h) :
    0 ≤ delta r (fun k => f k * h k) := by
  have := delta_mul_mono r f (fun _ => 0) h hf (fun s hs => by simpa [delta_zero_fun] using hh s hs)
  simpa [delta_zero_fun] using this

-- Now define P_fn and C(m, r), and prove the EXACT positive binomial sum formula!
def P_fn (m : ℕ) (k : ℕ) : ℚ := ∏ i ∈ range m, ((k : ℚ) + 2 * (i : ℚ) + 1)

lemma P_fn_zero (k : ℕ) : P_fn 0 k = 1 := rfl
lemma P_fn_succ (m k : ℕ) : P_fn (m + 1) k = ((k : ℚ) + (2 * (m : ℚ) + 1)) * P_fn m k := by
  unfold P_fn
  rw [prod_range_succ]
  ring

lemma delta_P_nonneg (m r : ℕ) : 0 ≤ delta r (P_fn m) := by
  induction m generalizing r with
  | zero =>
      have : P_fn 0 = fun _ => 1 := rfl
      rw [this, delta_const]
      split_ifs <;> norm_num
  | succ m ih =>
      have hstep : P_fn (m + 1) = fun k : ℕ => ((k : ℚ) + (2 * (m : ℚ) + 1)) * P_fn m k :=
        funext (P_fn_succ m)
      rw [hstep, delta_mul_linear]
      apply add_nonneg
      · split_ifs
        · exact le_rfl
        · exact ih (r - 1)
      · apply mul_nonneg (by positivity) (ih r)

lemma delta_P_eq_zero_of_gt (m r : ℕ) (h : m < r) : delta r (P_fn m) = 0 := by
  induction m generalizing r with
  | zero =>
      have : P_fn 0 = fun _ => 1 := rfl
      rw [this, delta_const, if_neg (by omega)]
  | succ m ih =>
      have hstep : P_fn (m + 1) = fun k : ℕ => ((k : ℚ) + (2 * (m : ℚ) + 1)) * P_fn m k :=
        funext (P_fn_succ m)
      rw [hstep, delta_mul_linear, if_neg (by omega)]
      rw [ih (r - 1) (by omega), ih r (by omega)]
      ring

-- The positive binomial sum C(m, r)!
def C_sum (m r : ℕ) : ℕ :=
  ∑ j ∈ range (m - r + 1), Nat.choose (2 * m) j * Nat.choose (m - j - 1) (r - 1)

lemma C_sum_one (m : ℕ) (hm : 1 ≤ m) :
    2 * C_sum m 1 + Nat.choose (2 * m) m = 4 ^ m := by
  unfold C_sum
  have hsim : ∑ j ∈ range (m - 1 + 1), Nat.choose (2 * m) j * Nat.choose (m - j - 1) (1 - 1) =
      ∑ j ∈ range m, Nat.choose (2 * m) j := by
    have : m - 1 + 1 = m := by omega
    rw [this]
    apply sum_congr rfl
    intro j _
    simp
  rw [hsim]
  -- Split sum_{j=0}^{2m} choose (2m) j = sum_{j < m} + choose (2m) m + sum_{j > m}
  have htot : ∑ j ∈ range (2 * m + 1), Nat.choose (2 * m) j = 4 ^ m := by
    rw [Nat.sum_range_choose (2 * m)]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [← htot]
  have hsplit1 : ∑ j ∈ range (2 * m + 1), Nat.choose (2 * m) j =
      (∑ j ∈ range (m + 1), Nat.choose (2 * m) j) +
      ∑ j ∈ range m, Nat.choose (2 * m) (m + 1 + j) := by
    rw [show 2 * m + 1 = (m + 1) + m by omega, sum_range_add]
  rw [hsplit1, sum_range_succ]
  have hsym : ∑ j ∈ range m, Nat.choose (2 * m) (m + 1 + j) = ∑ j ∈ range m, Nat.choose (2 * m) j := by
    rw [← sum_range_reflect (fun j => Nat.choose (2 * m) j) m]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have h1 : Nat.choose (2 * m) (m + 1 + j) = Nat.choose (2 * m) (2 * m - (m + 1 + j)) := by
      rw [Nat.choose_symm (by omega)]
    rw [h1]
    congr 1
    omega
  rw [hsym]
  omega

-- Helper convolution conv(m, r, n) = sum_{j=0}^n choose(2m, j) * choose(n - j + r - 1, r - 1)
def convBinom (m r : ℕ) (n : ℤ) : ℤ :=
  if n < 0 then 0
  else ∑ j ∈ range (n.toNat + 1),
    (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n.toNat - j + r - 1) (r - 1) : ℤ)

lemma convBinom_eq_C (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    convBinom m r ((m - r : ℕ) : ℤ) = (C_sum m r : ℤ) := by
  unfold convBinom C_sum
  rw [if_neg (by omega)]
  simp only [Int.toNat_natCast, Nat.cast_sum, Nat.cast_mul]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have : m - r - j + r - 1 = m - j - 1 := by omega
  rw [this]

-- Pascal identities relating C(m+1, r), C(m, r-1), H to A0, A1, A2 = convBinom m r (M, M-1, M-2)!
lemma convBinom_shift_f (m r : ℕ) (_hr : 1 ≤ r) (n : ℕ) :
    (∑ j ∈ range (n + 1), (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (n - j + r - 1) (r - 1) : ℤ)) =
    convBinom m r (n : ℤ) + convBinom m r ((n : ℤ) - 1) := by
  cases n with
  | zero =>
      simp [convBinom]
  | succ n =>
      unfold convBinom
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [Int.toNat_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, Int.toNat_natCast]
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
      have hstep : ∑ j ∈ range (n + 1),
          (Nat.choose (2 * m + 1) (j + 1) : ℤ) * (Nat.choose (n + 1 - (j + 1) + r - 1) (r - 1) : ℤ) =
          (∑ j ∈ range (n + 1), (Nat.choose (2 * m) (j + 1) : ℤ) * (Nat.choose (n + 1 - (j + 1) + r - 1) (r - 1) : ℤ)) +
          ∑ j ∈ range (n + 1), (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n - j + r - 1) (r - 1) : ℤ) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        have hp : Nat.choose (2 * m + 1) (j + 1) = Nat.choose (2 * m) j + Nat.choose (2 * m) (j + 1) :=
          Nat.choose_succ_succ (2 * m) j
        have hsub : n + 1 - (j + 1) = n - j := by omega
        rw [hp, hsub]
        push_cast
        ring
      rw [hstep]
      have hconv_n1 : ∑ j ∈ range (n + 1 + 1),
          (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n + 1 - j + r - 1) (r - 1) : ℤ) =
          (Nat.choose (n + 1 + r - 1) (r - 1) : ℤ) +
          ∑ j ∈ range (n + 1), (Nat.choose (2 * m) (j + 1) : ℤ) * (Nat.choose (n + 1 - (j + 1) + r - 1) (r - 1) : ℤ) := by
        rw [sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, add_comm]
      linarith

lemma convBinom_shift_f2 (m r : ℕ) (hr : 1 ≤ r) (n : ℕ) :
    (∑ j ∈ range (n + 1), (Nat.choose (2 * (m + 1)) j : ℤ) * (Nat.choose (n - j + r - 1) (r - 1) : ℤ)) =
    convBinom m r (n : ℤ) + 2 * convBinom m r ((n : ℤ) - 1) + convBinom m r ((n : ℤ) - 2) := by
  have h1 : ∀ k, (∑ j ∈ range (k + 1), (Nat.choose (2 * (m + 1)) j : ℤ) * (Nat.choose (k - j + r - 1) (r - 1) : ℤ)) =
      (∑ j ∈ range (k + 1), (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (k - j + r - 1) (r - 1) : ℤ)) +
      if k = 0 then 0 else ∑ j ∈ range k, (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (k - 1 - j + r - 1) (r - 1) : ℤ) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [sum_range_succ', sum_range_succ' (f := fun j => (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (k + 1 - j + r - 1) (r - 1) : ℤ))]
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        have hstep : ∑ j ∈ range (k + 1),
            (Nat.choose (2 * (m + 1)) (j + 1) : ℤ) * (Nat.choose (k + 1 - (j + 1) + r - 1) (r - 1) : ℤ) =
            (∑ j ∈ range (k + 1), (Nat.choose (2 * m + 1) (j + 1) : ℤ) * (Nat.choose (k + 1 - (j + 1) + r - 1) (r - 1) : ℤ)) +
            ∑ j ∈ range (k + 1), (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (k - j + r - 1) (r - 1) : ℤ) := by
          rw [← sum_add_distrib]
          apply sum_congr rfl
          intro j _
          have hp : Nat.choose (2 * (m + 1)) (j + 1) = Nat.choose (2 * m + 1) j + Nat.choose (2 * m + 1) (j + 1) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
            exact Nat.choose_succ_succ (2 * m + 1) j
          have hsub : k + 1 - (j + 1) = k - j := by omega
          rw [hp, hsub]
          push_cast
          ring
        linarith
  rw [h1 n, convBinom_shift_f m r hr n]
  cases n with
  | zero => simp [convBinom]
  | succ n =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [convBinom_shift_f m r hr n]
      have h1' : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      have h2' : ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 := by omega
      rw [h1', h2']
      ring

lemma convBinom_shift_g (m r : ℕ) (hr : 2 ≤ r) (n : ℕ) :
    (∑ j ∈ range (n + 1), (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n - j + r - 2) (r - 2) : ℤ)) =
    convBinom m r (n : ℤ) - convBinom m r ((n : ℤ) - 1) := by
  cases n with
  | zero =>
      simp [convBinom]
  | succ n =>
      unfold convBinom
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [Int.toNat_natCast, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, Int.toNat_natCast]
      rw [sum_range_succ (f := fun j => (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n + 1 - j + r - 2) (r - 2) : ℤ))]
      rw [sum_range_succ (f := fun j => (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n + 1 - j + r - 1) (r - 1) : ℤ))]
      have hlast1 : n + 1 - (n + 1) + r - 2 = r - 2 := by omega
      have hlast2 : n + 1 - (n + 1) + r - 1 = r - 1 := by omega
      rw [hlast1, hlast2, Nat.choose_self, Nat.choose_self]
      have hmain : ∑ j ∈ range (n + 1), (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n + 1 - j + r - 2) (r - 2) : ℤ) =
          (∑ j ∈ range (n + 1), (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n + 1 - j + r - 1) (r - 1) : ℤ)) -
          ∑ j ∈ range (n + 1), (Nat.choose (2 * m) j : ℤ) * (Nat.choose (n - j + r - 1) (r - 1) : ℤ) := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        have hp : Nat.choose (n + 1 - j + r - 1) (r - 1) =
            Nat.choose (n - j + r - 1) (r - 2) + Nat.choose (n - j + r - 1) (r - 1) := by
          have ha : n + 1 - j + r - 1 = (n - j + r - 1) + 1 := by omega
          have hb : r - 1 = (r - 2) + 1 := by omega
          rw [ha, hb]
          exact Nat.choose_succ_succ (n - j + r - 1) (r - 2)
        have hsub : n + 1 - j + r - 2 = n - j + r - 1 := by omega
        rw [hsub, hp]
        push_cast
        ring
      linarith

-- Helper for the 3-term linear identity (M * H = S1 + S2) with M as a free Nat variable!
lemma convBinom_linear (m r M : ℕ) (hr : 2 ≤ r) :
    (M : ℤ) * (convBinom m r (M : ℤ) - convBinom m r ((M : ℤ) - 2)) =
    (2 * (m : ℤ) + 1) * (convBinom m r ((M : ℤ) - 1) - convBinom m r ((M : ℤ) - 2)) +
    ((r : ℤ) - 1) * (convBinom m r ((M : ℤ) - 1) + convBinom m r ((M : ℤ) - 2)) := by
  cases M with
  | zero =>
      simp [convBinom]
  | succ M' =>
      set H : ℤ := ∑ j ∈ range (M' + 1 + 1),
        (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ)
      have h1' : ((M' + 1 : ℕ) : ℤ) - 1 = (M' : ℤ) := by omega
      have h2' : ((M' + 1 : ℕ) : ℤ) - 2 = (M' : ℤ) - 1 := by omega
      have hH_eq : H = convBinom m r ((M' + 1 : ℕ) : ℤ) - convBinom m r (((M' + 1 : ℕ) : ℤ) - 2) := by
        have hstep : H = (∑ j ∈ range (M' + 1 + 1),
            (Nat.choose (2 * m) j : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ)) +
            ∑ j ∈ range (M' + 1),
              (Nat.choose (2 * m) j : ℤ) * (Nat.choose (M' - j + r - 2) (r - 2) : ℤ) := by
          unfold H
          rw [sum_range_succ', sum_range_succ' (f := fun j => (Nat.choose (2 * m) j : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ))]
          simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
          have h2 : ∑ j ∈ range (M' + 1),
              (Nat.choose (2 * m + 1) (j + 1) : ℤ) * (Nat.choose (M' + 1 - (j + 1) + r - 2) (r - 2) : ℤ) =
              (∑ j ∈ range (M' + 1), (Nat.choose (2 * m) (j + 1) : ℤ) * (Nat.choose (M' + 1 - (j + 1) + r - 2) (r - 2) : ℤ)) +
              ∑ j ∈ range (M' + 1), (Nat.choose (2 * m) j : ℤ) * (Nat.choose (M' - j + r - 2) (r - 2) : ℤ) := by
            rw [← sum_add_distrib]
            apply sum_congr rfl
            intro j _
            have hp := Nat.choose_succ_succ (2 * m) j
            have hsub : M' + 1 - (j + 1) = M' - j := by omega
            rw [hp, hsub]; push_cast; ring
          linarith
        rw [hstep, convBinom_shift_g m r hr (M' + 1), convBinom_shift_g m r hr M', h1', h2']
        ring
      rw [← hH_eq]
      have hsplit : ((M' + 1 : ℕ) : ℤ) * H =
          (∑ j ∈ range (M' + 1 + 1),
            (j : ℤ) * (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ)) +
          ∑ j ∈ range (M' + 1 + 1),
            (Nat.choose (2 * m + 1) j : ℤ) * (((M' + 1 - j : ℕ) : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ)) := by
        unfold H
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        have hadd : ((M' + 1 : ℕ) : ℤ) = (j : ℤ) + ((M' + 1 - j : ℕ) : ℤ) := by omega
        rw [hadd]; ring
      rw [hsplit]
      have hS1 : ∑ j ∈ range (M' + 1 + 1),
          (j : ℤ) * (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ) =
          (2 * (m : ℤ) + 1) * (convBinom m r (((M' + 1 : ℕ) : ℤ) - 1) - convBinom m r (((M' + 1 : ℕ) : ℤ) - 2)) := by
        rw [sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        have hterm : ∑ j ∈ range (M' + 1),
            ((j + 1 : ℕ) : ℤ) * (Nat.choose (2 * m + 1) (j + 1) : ℤ) *
              (Nat.choose (M' + 1 - (j + 1) + r - 2) (r - 2) : ℤ) =
            (2 * (m : ℤ) + 1) * ∑ j ∈ range (M' + 1),
              (Nat.choose (2 * m) j : ℤ) * (Nat.choose (M' - j + r - 2) (r - 2) : ℤ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j _
          have hch : (j + 1) * Nat.choose (2 * m + 1) (j + 1) = (2 * m + 1) * Nat.choose (2 * m) j := by
            have := succ_mul_choose' (2 * m) j
            linarith
          have hchZ : ((j + 1 : ℕ) : ℤ) * (Nat.choose (2 * m + 1) (j + 1) : ℤ) =
              (2 * (m : ℤ) + 1) * (Nat.choose (2 * m) j : ℤ) := by exact_mod_cast hch
          have hsub : M' + 1 - (j + 1) = M' - j := by omega
          rw [hchZ, hsub]; ring
        rw [hterm, convBinom_shift_g m r hr M', h1', h2']
      have hS2 : ∑ j ∈ range (M' + 1 + 1),
          (Nat.choose (2 * m + 1) j : ℤ) * (((M' + 1 - j : ℕ) : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ)) =
          ((r : ℤ) - 1) * (convBinom m r (((M' + 1 : ℕ) : ℤ) - 1) + convBinom m r (((M' + 1 : ℕ) : ℤ) - 2)) := by
        rw [sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        have hterm : ∑ j ∈ range (M' + 1),
            (Nat.choose (2 * m + 1) j : ℤ) * (((M' + 1 - j : ℕ) : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ)) =
            ((r : ℤ) - 1) * ∑ j ∈ range (M' + 1),
              (Nat.choose (2 * m + 1) j : ℤ) * (Nat.choose (M' - j + r - 1) (r - 1) : ℤ) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          rw [mem_range] at hj
          have hch : (M' + 1 - j) * Nat.choose (M' + 1 - j + r - 2) (r - 2) =
              (r - 1) * Nat.choose (M' - j + r - 1) (r - 1) := by
            have h1 : M' + 1 - j + r - 2 = M' - j + r - 1 := by omega
            rw [h1]
            have h2 := Nat.choose_succ_right_eq (M' - j + r - 1) (r - 2)
            rw [show r - 2 + 1 = r - 1 by omega,
                show M' - j + r - 1 - (r - 2) = M' + 1 - j by omega] at h2
            linarith
          have hchZ : ((M' + 1 - j : ℕ) : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ) =
              ((r : ℤ) - 1) * (Nat.choose (M' - j + r - 1) (r - 1) : ℤ) := by
            have : ((M' + 1 - j : ℕ) : ℤ) * (Nat.choose (M' + 1 - j + r - 2) (r - 2) : ℤ) =
                ((r - 1 : ℕ) : ℤ) * (Nat.choose (M' - j + r - 1) (r - 1) : ℤ) := by exact_mod_cast hch
            rw [Nat.cast_sub (by omega : 1 ≤ r)] at this
            simpa using this
          rw [hchZ]; ring
        rw [hterm, convBinom_shift_f m r (by omega) M', h1', h2']
      rw [hS1, hS2]

-- The 3-term recurrence for C_sum!
lemma C_sum_rec (m r : ℕ) (hm : 1 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m + 1) :
    (m + 1) * C_sum (m + 1) r = r * C_sum m (r - 1) + 2 * (r + 2 * m + 1) * C_sum m r := by
  zify
  set M := m + 1 - r with hM_def
  set A0 := convBinom m r (M : ℤ)
  set A1 := convBinom m r ((M : ℤ) - 1)
  set A2 := convBinom m r ((M : ℤ) - 2)
  have hCm1 : (C_sum (m + 1) r : ℤ) = A0 + 2 * A1 + A2 := by
    have h1 := convBinom_shift_f2 m r (by omega) M
    rw [← h1]
    unfold C_sum
    rw [show m + 1 - r = M by omega]
    simp only [Nat.cast_sum, Nat.cast_mul]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have : M - j + r - 1 = m + 1 - j - 1 := by omega
    rw [this]
  have hCmr1 : (C_sum m (r - 1) : ℤ) = A0 - A1 := by
    have h1 := convBinom_shift_g m r hr M
    rw [← h1]
    unfold C_sum
    have hM1 : m - (r - 1) = M := by omega
    rw [hM1]
    simp only [Nat.cast_sum, Nat.cast_mul]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have h2 : M - j + r - 2 = m - j - 1 := by omega
    have h3 : r - 1 - 1 = r - 2 := by omega
    rw [h2, h3]
  have hCmr : (C_sum m r : ℤ) = A1 := by
    by_cases hM0 : M = 0
    · have hrm1 : r = m + 1 := by omega
      subst hrm1
      have hA1 : A1 = 0 := by simp [A1, M, convBinom]
      rw [hA1]
      unfold C_sum
      simp only [show m - (m + 1) = 0 by omega, Nat.zero_add, range_one, sum_singleton,
        Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
      have hch0 : Nat.choose (m - 1) m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hch0]
    · have hA1 : (M : ℤ) - 1 = ((m - r : ℕ) : ℤ) := by omega
      simp only [A1, hA1]
      exact (convBinom_eq_C m r (by omega) (by omega)).symm
  have hlin := convBinom_linear m r M hr
  have hMZ : (M : ℤ) = (m : ℤ) + 1 - (r : ℤ) := by omega
  rw [hCm1, hCmr1, hCmr]
  change (M : ℤ) * (A0 - A2) = (2 * (m : ℤ) + 1) * (A1 - A2) + ((r : ℤ) - 1) * (A1 + A2) at hlin
  rw [hMZ] at hlin
  linarith

-- Exact positive binomial sum formula for delta r (P_fn m)!
theorem delta_P_eq_C_sum (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    delta r (P_fn m) =
      (Nat.factorial m : ℚ) / ((Nat.factorial r : ℚ) * 2 ^ (m - r)) * (C_sum m r : ℚ) := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
      by_cases hr1 : r = 1
      · subst hr1
        -- Base r = 1: delta 1 (P_fn (m+1)) = P_fn (m+1) 1 - P_fn (m+1) 0
        have hd1 : delta 1 (P_fn (m + 1)) = P_fn (m + 1) 1 - P_fn (m + 1) 0 := by
          simp [delta, sum_range_succ]; ring
        -- P_fn n 1 = 2^n * n!, P_fn n 0 = (2n)! / (2^n * n!) = choose(2n, n) * n! / 2^n
        have hP1 : ∀ n, P_fn n 1 = 2 ^ n * (Nat.factorial n : ℚ) := by
          intro n; induction n with
          | zero => simp [P_fn]
          | succ n ihn =>
              rw [P_fn_succ, ihn, pow_succ, Nat.factorial_succ]
              push_cast; ring
        have hP0 : ∀ n, P_fn n 0 * 2 ^ n = (Nat.choose (2 * n) n : ℚ) * (Nat.factorial n : ℚ) := by
          intro n; induction n with
          | zero => simp [P_fn]
          | succ n ihn =>
              rw [P_fn_succ]
              have hch : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
                  2 * (2 * n + 1) * Nat.choose (2 * n) n := by
                have h1 := succ_mul_choose' (2 * n + 1) n
                have h2 := succ_mul_choose' (2 * n) n
                have hsym : Nat.choose (2 * n + 1) n = Nat.choose (2 * n + 1) (n + 1) := by
                  have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
                  rw [show 2 * n + 1 - n = n + 1 by omega] at this
                  exact this.symm
                rw [show 2 * (n + 1) = 2 * n + 2 by omega]
                nlinarith
              have hchQ : ((n + 1 : ℕ) : ℚ) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) =
                  2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ) := by exact_mod_cast hch
              rw [pow_succ, Nat.factorial_succ]
              push_cast at hchQ ⊢
              calc ((0 + (2 * (n : ℚ) + 1)) * P_fn n 0) * (2 ^ n * 2)
                  = 2 * (2 * (n : ℚ) + 1) * (P_fn n 0 * 2 ^ n) := by ring
                _ = 2 * (2 * (n : ℚ) + 1) * ((Nat.choose (2 * n) n : ℚ) * (Nat.factorial n : ℚ)) := by rw [ihn]
                _ = (2 * (2 * (n : ℚ) + 1) * (Nat.choose (2 * n) n : ℚ)) * (Nat.factorial n : ℚ) := by ring
                _ = (((n : ℚ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℚ)) * (Nat.factorial n : ℚ) := by rw [← hchQ]
                _ = (Nat.choose (2 * (n + 1)) (n + 1) : ℚ) * (((n : ℚ) + 1) * (Nat.factorial n : ℚ)) := by ring
        have hC1 := C_sum_one (m + 1) (by omega)
        have hC1Q : 2 * (C_sum (m + 1) 1 : ℚ) + (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) = 4 ^ (m + 1) := by
          exact_mod_cast hC1
        rw [hd1, hP1 (m + 1)]
        have h2pow : (2 : ℚ) ^ (m + 1) ≠ 0 := by positivity
        have h2pow' : (2 : ℚ) ^ (m + 1 - 1) ≠ 0 := by positivity
        have hP0' : P_fn (m + 1) 0 = (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) * (Nat.factorial (m + 1) : ℚ) / 2 ^ (m + 1) := by
          rw [eq_div_iff h2pow]; exact hP0 (m + 1)
        rw [hP0']
        simp only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_sub_cancel]
        have h4eq : (4 : ℚ) ^ (m + 1) = (2 ^ (m + 1)) * (2 ^ (m + 1)) := by
          rw [← mul_pow]; norm_num
        have h4sq : ((2 : ℚ) ^ (m + 1)) ^ 2 = (4 : ℚ) ^ (m + 1) := by rw [sq, h4eq]
        have h2m1 : (2 : ℚ) ^ (m + 1) = 2 * (2 : ℚ) ^ m := by rw [pow_succ]; ring
        have h2mpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
        field_simp [h2pow, h2pow']
        rw [h4sq, h2m1]
        nlinarith
      · -- r ≥ 2: use recurrence!
        have hr2 : 2 ≤ r := by omega
        have hstep : P_fn (m + 1) = fun k : ℕ => ((k : ℚ) + (2 * (m : ℚ) + 1)) * P_fn m k :=
          funext (P_fn_succ m)
        rw [hstep, delta_mul_linear, if_neg (by omega)]
        by_cases hm0 : m = 0
        · omega
        · have ih1 := ih (r - 1) (by omega) (by omega)
          have hC0_gen : C_sum m (m + 1) = 0 := by
            unfold C_sum
            simp only [show m - (m + 1) = 0 by omega, Nat.zero_add, range_one, sum_singleton,
              Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.add_sub_cancel]
            exact Nat.choose_eq_zero_of_lt (by omega)
          have hD2 : delta r (P_fn m) =
              (Nat.factorial m : ℚ) / ((Nat.factorial r : ℚ) * 2 ^ (m - r)) * (C_sum m r : ℚ) := by
            by_cases hrm' : r ≤ m
            · exact ih r hr hrm'
            · have hreq : r = m + 1 := by omega
              subst hreq
              rw [delta_P_eq_zero_of_gt m (m + 1) (by omega), hC0_gen]
              simp
          rw [ih1, hD2]
          have hrec := C_sum_rec m r (by omega) hr2 hrm
          have hrecQ : ((m + 1 : ℕ) : ℚ) * (C_sum (m + 1) r : ℚ) =
              (r : ℚ) * (C_sum m (r - 1) : ℚ) + 2 * ((r : ℚ) + 2 * (m : ℚ) + 1) * (C_sum m r : ℚ) := by
            exact_mod_cast hrec
          have hfacm : (Nat.factorial (m + 1) : ℚ) = ((m + 1 : ℕ) : ℚ) * (Nat.factorial m : ℚ) := by
            exact_mod_cast Nat.factorial_succ m
          have hfacr : (Nat.factorial r : ℚ) = (r : ℚ) * (Nat.factorial (r - 1) : ℚ) := by
            have := Nat.mul_factorial_pred (show r ≠ 0 by omega)
            exact_mod_cast this.symm
          have hpow1 : m - (r - 1) = m + 1 - r := by omega
          by_cases hrm' : r ≤ m
          · have hpow2 : (2 : ℚ) ^ (m + 1 - r) = 2 * (2 : ℚ) ^ (m - r) := by
              rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ]; ring
            rw [hpow1, hfacm, hfacr, hpow2]
            have hrne : (r : ℚ) ≠ 0 := by positivity
            have hrfne : (Nat.factorial (r - 1) : ℚ) ≠ 0 := by positivity
            have h2ne : (2 : ℚ) ^ (m - r) ≠ 0 := by positivity
            field_simp [hrne, hrfne, h2ne]
            push_cast at hrecQ ⊢
            nlinarith
          · have hreq : r = m + 1 := by omega
            subst hreq
            rw [hC0_gen] at hrecQ ⊢
            simp only [Nat.cast_zero, mul_zero, add_zero, Nat.sub_self, pow_zero, mul_one,
              Nat.add_sub_cancel] at hrecQ ⊢
            have hm1ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
            have hmfne : (Nat.factorial m : ℚ) ≠ 0 := by positivity
            rw [hfacm]
            field_simp [hm1ne, hmfne]
            exact (mul_left_cancel₀ hm1ne hrecQ).symm

-- Two-branch elementary bound: for 2 ≤ s and 31 * s ≤ 20 * L, C_sum L (s - 1) ≤ 18 * C_sum L s!
lemma C_sum_pred_le (L s : ℕ) (hs : 2 ≤ s) (hLs : 31 * s ≤ 20 * L) :
    C_sum L (s - 1) ≤ 18 * C_sum L s := by
  unfold C_sum
  set j0 := 7 * (L - s) / 10
  have hM : L - (s - 1) = L - s + 1 := by omega
  rw [hM]
  have hj0_le : j0 ≤ L - s := by omega
  have hsplit : ∑ j ∈ range (L - s + 1 + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1 - 1) =
      (∑ j ∈ range (j0 + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 2)) +
      ∑ k ∈ range (L - s + 1 - j0),
        Nat.choose (2 * L) (j0 + 1 + k) * Nat.choose (L - (j0 + 1 + k) - 1) (s - 2) := by
    have : L - s + 1 + 1 = (j0 + 1) + (L - s + 1 - j0) := by omega
    rw [this, sum_range_add]
    simp only [show s - 1 - 1 = s - 2 by omega]
  rw [hsplit]
  have hB1 : ∑ j ∈ range (j0 + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 2) ≤
      9 * ∑ j ∈ range (j0 + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    have hch : (L - j - s + 1) * Nat.choose (L - j - 1) (s - 2) =
        (s - 1) * Nat.choose (L - j - 1) (s - 1) := by
      have h1 := Nat.choose_succ_right_eq (L - j - 1) (s - 2)
      rw [show s - 2 + 1 = s - 1 by omega,
          show L - j - 1 - (s - 2) = L - j - s + 1 by omega] at h1
      linarith
    have hineq : s - 1 ≤ 9 * (L - j - s + 1) := by omega
    have hmul : (L - j - s + 1) * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 2)) ≤
        (L - j - s + 1) * (9 * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1))) := by
      calc (L - j - s + 1) * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 2))
          = Nat.choose (2 * L) j * ((L - j - s + 1) * Nat.choose (L - j - 1) (s - 2)) := by ring
        _ = Nat.choose (2 * L) j * ((s - 1) * Nat.choose (L - j - 1) (s - 1)) := by rw [hch]
        _ = (s - 1) * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1)) := by ring
        _ ≤ (9 * (L - j - s + 1)) * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1)) :=
            Nat.mul_le_mul_right _ hineq
        _ = (L - j - s + 1) * (9 * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hB2 : ∑ k ∈ range (L - s + 1 - j0),
      Nat.choose (2 * L) (j0 + 1 + k) * Nat.choose (L - (j0 + 1 + k) - 1) (s - 2) ≤
      9 * ∑ k ∈ range (L - s + 1 - j0),
        Nat.choose (2 * L) (j0 + k) * Nat.choose (L - (j0 + k) - 1) (s - 1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [mem_range] at hk
    set j := j0 + k
    have hj_hi : j ≤ L - s := by omega
    have hch1 : (j + 1) * Nat.choose (2 * L) (j + 1) = (2 * L - j) * Nat.choose (2 * L) j := by
      have h1 := Nat.choose_succ_right_eq (2 * L) j
      linarith
    have hch2 : (L - j - 1) * Nat.choose (L - j - 2) (s - 2) = (s - 1) * Nat.choose (L - j - 1) (s - 1) := by
      have h1 := succ_mul_choose' (L - j - 2) (s - 2)
      rw [show L - j - 2 + 1 = L - j - 1 by omega, show s - 2 + 1 = s - 1 by omega] at h1
      linarith
    have hsub1 : j0 + 1 + k = j + 1 := by omega
    have hsub2 : L - (j + 1) - 1 = L - j - 2 := by omega
    rw [hsub1, hsub2]
    have h1 : s - 1 ≤ L - j - 1 := by omega
    have h2 : 2 * L - j ≤ 9 * (j + 1) := by omega
    have h3 : (2 * L - j) * (s - 1) ≤ 9 * ((j + 1) * (L - j - 1)) := by
      calc (2 * L - j) * (s - 1) ≤ (9 * (j + 1)) * (L - j - 1) := Nat.mul_le_mul h2 h1
        _ = 9 * ((j + 1) * (L - j - 1)) := by ring
    have hmul : ((j + 1) * (L - j - 1)) * (Nat.choose (2 * L) (j + 1) * Nat.choose (L - j - 2) (s - 2)) ≤
        ((j + 1) * (L - j - 1)) * (9 * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1))) := by
      calc ((j + 1) * (L - j - 1)) * (Nat.choose (2 * L) (j + 1) * Nat.choose (L - j - 2) (s - 2))
          = ((j + 1) * Nat.choose (2 * L) (j + 1)) * ((L - j - 1) * Nat.choose (L - j - 2) (s - 2)) := by ring
        _ = ((2 * L - j) * Nat.choose (2 * L) j) * ((s - 1) * Nat.choose (L - j - 1) (s - 1)) := by rw [hch1, hch2]
        _ = ((2 * L - j) * (s - 1)) * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1)) := by ring
        _ ≤ (9 * ((j + 1) * (L - j - 1))) * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1)) :=
            Nat.mul_le_mul_right _ h3
        _ = ((j + 1) * (L - j - 1)) * (9 * (Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (by omega) (by omega))
  have hS1_le : ∑ j ∈ range (j0 + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1) ≤
      ∑ j ∈ range (L - s + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1) := by
    apply sum_le_sum_of_subset
    intro x hx; simp only [mem_range] at hx ⊢; omega
  have hS2_le : ∑ k ∈ range (L - s + 1 - j0),
      Nat.choose (2 * L) (j0 + k) * Nat.choose (L - (j0 + k) - 1) (s - 1) ≤
      ∑ j ∈ range (L - s + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1) := by
    have hsplit2 : ∑ j ∈ range (L - s + 1), Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1) =
        (∑ j ∈ range j0, Nat.choose (2 * L) j * Nat.choose (L - j - 1) (s - 1)) +
        ∑ k ∈ range (L - s + 1 - j0), Nat.choose (2 * L) (j0 + k) * Nat.choose (L - (j0 + k) - 1) (s - 1) := by
      conv_lhs => rw [show L - s + 1 = j0 + (L - s + 1 - j0) by omega]
      rw [sum_range_add]
    omega
  omega

-- Corollary for delta (P_fn L): delta (s - 1) (P_fn L) ≤ 9 * s * delta s (P_fn L)
lemma delta_P_pred_le (L s : ℕ) (hs : 2 ≤ s) (hLs : 31 * s ≤ 20 * L) :
    delta (s - 1) (P_fn L) ≤ 9 * (s : ℚ) * delta s (P_fn L) := by
  rw [delta_P_eq_C_sum L (s - 1) (by omega) (by omega),
      delta_P_eq_C_sum L s (by omega) (by omega)]
  have hC := C_sum_pred_le L s hs hLs
  have hCQ : (C_sum L (s - 1) : ℚ) ≤ 18 * (C_sum L s : ℚ) := by exact_mod_cast hC
  have hfac : (Nat.factorial s : ℚ) = (s : ℚ) * (Nat.factorial (s - 1) : ℚ) := by
    have := Nat.mul_factorial_pred (show s ≠ 0 by omega)
    exact_mod_cast this.symm
  have hpow : (2 : ℚ) ^ (L - (s - 1)) = 2 * (2 : ℚ) ^ (L - s) := by
    rw [show L - (s - 1) = (L - s) + 1 by omega, pow_succ]; ring
  rw [hfac, hpow]
  have hsne : (s : ℚ) ≠ 0 := by positivity
  have hsfne : (Nat.factorial (s - 1) : ℚ) ≠ 0 := by positivity
  have h2ne : (2 : ℚ) ^ (L - s) ≠ 0 := by positivity
  have hLnn : (0 : ℚ) ≤ (Nat.factorial L : ℚ) / ((Nat.factorial (s - 1) : ℚ) * (2 : ℚ) ^ (L - s)) := by
    positivity
  have hLHS : (Nat.factorial L : ℚ) / ((Nat.factorial (s - 1) : ℚ) * (2 * (2 : ℚ) ^ (L - s))) * (C_sum L (s - 1) : ℚ) =
      ((Nat.factorial L : ℚ) / ((Nat.factorial (s - 1) : ℚ) * (2 : ℚ) ^ (L - s))) * ((C_sum L (s - 1) : ℚ) / 2) := by
    field_simp [hsfne, h2ne]
  have hRHS : 9 * (s : ℚ) * ((Nat.factorial L : ℚ) / ((s : ℚ) * (Nat.factorial (s - 1) : ℚ) * (2 : ℚ) ^ (L - s)) * (C_sum L s : ℚ)) =
      ((Nat.factorial L : ℚ) / ((Nat.factorial (s - 1) : ℚ) * (2 : ℚ) ^ (L - s))) * (9 * (C_sum L s : ℚ)) := by
    field_simp [hsne, hsfne, h2ne]
  rw [hLHS, hRHS]
  apply mul_le_mul_of_nonneg_left _ hLnn
  linarith

-- Range 1 geometric decay bound!
-- For l, j, r with 2 ≤ r - j, 31 * r ≤ 20 * l, 2 * j ≤ l (so j ≤ 0.4 * l / 0.8 = ... wait: j ≤ r/2 and l ≥ 1.55 * r):
-- Specifically: 31 * r ≤ 20 * l and 5 * j ≤ 2 * r (so i < j implies 2*i ≤ 0.8*r, 2*l ≥ 3.1*r => (10*r + 0.8*r)/(10*r + 3.9*r) = 10.8/13.9 < 4/5)!
theorem delta_P_mul_range1 (l j r : ℕ) (hrj : 2 + j ≤ r) (hlr : 31 * r ≤ 20 * l) (hjr : 5 * j ≤ 2 * r) :
    delta r (fun k => P_fn j k * P_fn l k) ≤ ((4 : ℚ) / 5) ^ j * delta r (P_fn (l + j)) := by
  have hgen : ∀ i ≤ j, ∀ s, r - (j - i) ≤ s → s ≤ r →
      delta s (fun k => P_fn i k * P_fn l k) ≤ ((4 : ℚ) / 5) ^ i * delta s (P_fn (l + i)) := by
    intro i
    induction i with
    | zero =>
        intro _ s _ _
        simp [P_fn_zero]
    | succ i ih =>
        intro hij s hs1 hs2
        have hstepL : (fun k : ℕ => P_fn (i + 1) k * P_fn l k) =
            fun k : ℕ => ((k : ℚ) + (2 * (i : ℚ) + 1)) * (P_fn i k * P_fn l k) := by
          ext k; rw [P_fn_succ]; ring
        have hstepR : P_fn (l + (i + 1)) =
            fun k : ℕ => ((k : ℚ) + (2 * ((l + i : ℕ) : ℚ) + 1)) * P_fn (l + i) k := by
          ext k; rw [show l + (i + 1) = (l + i) + 1 by omega, P_fn_succ]
        rw [hstepL, hstepR, delta_mul_linear, delta_mul_linear]
        have hs0 : s ≠ 0 := by omega
        rw [if_neg hs0, if_neg hs0]
        have hih1 := ih (by omega) (s - 1) (by omega) (by omega)
        have hih2 := ih (by omega) s (by omega) hs2
        have hcoeff_nn : (0 : ℚ) ≤ (s : ℚ) + (2 * (i : ℚ) + 1) := by positivity
        have h1 : delta (s - 1) (fun k => P_fn i k * P_fn l k) +
            ((s : ℚ) + (2 * (i : ℚ) + 1)) * delta s (fun k => P_fn i k * P_fn l k) ≤
            ((4 : ℚ) / 5) ^ i * (delta (s - 1) (P_fn (l + i)) +
              ((s : ℚ) + (2 * (i : ℚ) + 1)) * delta s (P_fn (l + i))) := by
          have := mul_le_mul_of_nonneg_left hih2 hcoeff_nn
          linarith
        have hpred := delta_P_pred_le (l + i) s (by omega) (by omega)
        have hDnn := delta_P_nonneg (l + i) s
        have hlin : 10 * (s : ℚ) + 2 * (i : ℚ) + 1 ≤ 8 * (l : ℚ) := by
          have hN : 10 * s + 2 * i + 1 ≤ 8 * l := by omega
          exact_mod_cast hN
        have h2 : delta (s - 1) (P_fn (l + i)) + ((s : ℚ) + (2 * (i : ℚ) + 1)) * delta s (P_fn (l + i)) ≤
            ((4 : ℚ) / 5) * (delta (s - 1) (P_fn (l + i)) +
              ((s : ℚ) + (2 * ((l + i : ℕ) : ℚ) + 1)) * delta s (P_fn (l + i))) := by
          push_cast
          nlinarith
        have hpow_nn : (0 : ℚ) ≤ ((4 : ℚ) / 5) ^ i := by positivity
        calc delta (s - 1) (fun k => P_fn i k * P_fn l k) +
              ((s : ℚ) + (2 * (i : ℚ) + 1)) * delta s (fun k => P_fn i k * P_fn l k)
            ≤ ((4 : ℚ) / 5) ^ i * (delta (s - 1) (P_fn (l + i)) +
                ((s : ℚ) + (2 * (i : ℚ) + 1)) * delta s (P_fn (l + i))) := h1
          _ ≤ ((4 : ℚ) / 5) ^ i * (((4 : ℚ) / 5) * (delta (s - 1) (P_fn (l + i)) +
                ((s : ℚ) + (2 * ((l + i : ℕ) : ℚ) + 1)) * delta s (P_fn (l + i)))) :=
              mul_le_mul_of_nonneg_left h2 hpow_nn
          _ = ((4 : ℚ) / 5) ^ (i + 1) * (delta (s - 1) (P_fn (l + i)) +
                ((s : ℚ) + (2 * ((l + i : ℕ) : ℚ) + 1)) * delta s (P_fn (l + i))) := by
              rw [pow_succ]; ring
  exact hgen j le_rfl r (by rw [Nat.sub_self, Nat.sub_zero]) le_rfl

end OMA.A292692Delta

namespace OMA.A292692Range2
open OMA.S_oeis_a292692 Finset

def P_fn (m : ℕ) (k : ℕ) : ℚ := ∏ i ∈ range m, ((k : ℚ) + 2 * (i : ℚ) + 1)

def delta (r : ℕ) (f : ℕ → ℚ) : ℚ :=
  (∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * f i) /
    (Nat.factorial r : ℚ)

-- Normalized rising-factorial coefficient q k n = P_fn n k / n!
def q (k n : ℕ) : ℚ := P_fn n k / (Nat.factorial n : ℚ)

lemma P_fn_zero (k : ℕ) : P_fn 0 k = 1 := rfl
lemma P_fn_succ (m k : ℕ) : P_fn (m + 1) k = ((k : ℚ) + 2 * (m : ℚ) + 1) * P_fn m k := by
  unfold P_fn; rw [prod_range_succ]; ring

lemma q_zero (k : ℕ) : q k 0 = 1 := by simp [q, P_fn]

lemma q_nonneg (k n : ℕ) : 0 ≤ q k n := by
  unfold q P_fn
  apply div_nonneg
  · apply prod_nonneg; intro i _; positivity
  · positivity

lemma q_succ_mul (k n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * q k (n + 1) = ((k : ℚ) + 2 * (n : ℚ) + 1) * q k n := by
  unfold q
  rw [P_fn_succ, Nat.factorial_succ]
  push_cast
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have hnf : (Nat.factorial n : ℚ) ≠ 0 := by positivity
  field_simp [hn1, hnf]

lemma q_one (n : ℕ) : q 1 n = 2 ^ n := by
  induction n with
  | zero => simp [q_zero]
  | succ n ih =>
      have h := q_succ_mul 1 n
      rw [ih] at h
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn1
      rw [h, pow_succ]
      push_cast
      ring

-- Chu-Vandermonde for q: sum_{a=0}^n q k₁ a * q k₂ (n - a) = q (k₁ + k₂ + 1) n
theorem q_chu_vandermonde (k₁ k₂ n : ℕ) :
    ∑ a ∈ range (n + 1), q k₁ a * q k₂ (n - a) = q (k₁ + k₂ + 1) n := by
  induction n with
  | zero => simp [q_zero]
  | succ n ih =>
      have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hn1
      rw [q_succ_mul, ← ih]
      -- Split (n + 1) = a + (n + 1 - a) inside the sum
      have hsplit : ((n + 1 : ℕ) : ℚ) * ∑ a ∈ range (n + 1 + 1), q k₁ a * q k₂ (n + 1 - a) =
          (∑ a ∈ range (n + 1 + 1), (a : ℚ) * q k₁ a * q k₂ (n + 1 - a)) +
          ∑ a ∈ range (n + 1 + 1), q k₁ a * (((n + 1 - a : ℕ) : ℚ) * q k₂ (n + 1 - a)) := by
        rw [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro a ha
        rw [mem_range] at ha
        have hadd : ((n + 1 : ℕ) : ℚ) = (a : ℚ) + ((n + 1 - a : ℕ) : ℚ) := by
          exact_mod_cast (show n + 1 = a + (n + 1 - a) by omega)
        rw [hadd]; ring
      rw [hsplit]
      -- First sum: peel a = 0, use (a + 1) * q k₁ (a + 1) = (k₁ + 2a + 1) * q k₁ a
      have h1 : ∑ a ∈ range (n + 1 + 1), (a : ℚ) * q k₁ a * q k₂ (n + 1 - a) =
          ∑ a ∈ range (n + 1), ((k₁ : ℚ) + 2 * (a : ℚ) + 1) * (q k₁ a * q k₂ (n - a)) := by
        rw [sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero]
        apply sum_congr rfl
        intro a _
        have hsub : n + 1 - (a + 1) = n - a := by omega
        rw [hsub, q_succ_mul]
        ring
      -- Second sum: peel a = n + 1, use (n + 1 - a) * q k₂ (n + 1 - a) = (k₂ + 2*(n - a) + 1) * q k₂ (n - a)
      have h2 : ∑ a ∈ range (n + 1 + 1), q k₁ a * (((n + 1 - a : ℕ) : ℚ) * q k₂ (n + 1 - a)) =
          ∑ a ∈ range (n + 1), ((k₂ : ℚ) + 2 * ((n - a : ℕ) : ℚ) + 1) * (q k₁ a * q k₂ (n - a)) := by
        rw [sum_range_succ]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
        apply sum_congr rfl
        intro a ha
        rw [mem_range] at ha
        have hsub : n + 1 - a = (n - a) + 1 := by omega
        rw [hsub, q_succ_mul]
        ring
      rw [h1, h2, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro a ha
      rw [mem_range] at ha
      have hadd : (a : ℚ) + ((n - a : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast (show a + (n - a) = n by omega)
      push_cast
      linear_combination (2 * (q k₁ a * q k₂ (n - a))) * hadd

-- 2D Cauchy product on ℕ → ℕ → ℚ
def conv2 (f h : ℕ → ℕ → ℚ) (j l : ℕ) : ℚ :=
  ∑ a ∈ range (j + 1), ∑ b ∈ range (l + 1), f a b * h (j - a) (l - b)

def one2 (j l : ℕ) : ℚ := if j = 0 ∧ l = 0 then 1 else 0

lemma conv2_one_right (f : ℕ → ℕ → ℚ) (j l : ℕ) : conv2 f one2 j l = f j l := by
  unfold conv2 one2
  rw [sum_range_succ]
  have h0 : ∑ a ∈ range j, ∑ b ∈ range (l + 1), f a b * (if j - a = 0 ∧ l - b = 0 then (1 : ℚ) else 0) = 0 := by
    apply sum_eq_zero; intro a ha; rw [mem_range] at ha
    apply sum_eq_zero; intro b _
    have : ¬ (j - a = 0 ∧ l - b = 0) := by omega
    rw [if_neg this, mul_zero]
  rw [h0, zero_add, sum_range_succ]
  have h1 : ∑ b ∈ range l, f j b * (if j - j = 0 ∧ l - b = 0 then (1 : ℚ) else 0) = 0 := by
    apply sum_eq_zero; intro b hb; rw [mem_range] at hb
    have : ¬ (j - j = 0 ∧ l - b = 0) := by omega
    rw [if_neg this, mul_zero]
  rw [h1, zero_add, Nat.sub_self, Nat.sub_self, if_pos ⟨rfl, rfl⟩, mul_one]

lemma conv2_add_right (f h₁ h₂ : ℕ → ℕ → ℚ) (j l : ℕ) :
    conv2 f (fun a b => h₁ a b + h₂ a b) j l = conv2 f h₁ j l + conv2 f h₂ j l := by
  unfold conv2
  simp_rw [mul_add, sum_add_distrib]

lemma conv2_sub_right (f h₁ h₂ : ℕ → ℕ → ℚ) (j l : ℕ) :
    conv2 f (fun a b => h₁ a b - h₂ a b) j l = conv2 f h₁ j l - conv2 f h₂ j l := by
  unfold conv2
  simp_rw [mul_sub, sum_sub_distrib]

lemma conv2_const_mul_right (f h : ℕ → ℕ → ℚ) (c : ℚ) (j l : ℕ) :
    conv2 f (fun a b => c * h a b) j l = c * conv2 f h j l := by
  unfold conv2
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  ring

lemma conv2_nonneg (f h : ℕ → ℕ → ℚ) (hf : ∀ a b, 0 ≤ f a b) (hh : ∀ a b, 0 ≤ h a b) (j l : ℕ) :
    0 ≤ conv2 f h j l := by
  unfold conv2
  apply sum_nonneg; intro a _
  apply sum_nonneg; intro b _
  exact mul_nonneg (hf a b) (hh (j - a) (l - b))

-- Sum over box [0..N] × [0..N] of conv2 f h is ≤ (box sum f) * (box sum h) for nonneg f, h!
lemma box_sum_conv2_le (f h : ℕ → ℕ → ℚ) (hf : ∀ a b, 0 ≤ f a b) (hh : ∀ a b, 0 ≤ h a b) (N : ℕ) :
    (∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1), conv2 f h j l) ≤
    (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), f a b) *
    (∑ c ∈ range (N + 1), ∑ d ∈ range (N + 1), h c d) := by
  -- Rewrite LHS by swapping sums over (j, a) and (l, b)
  unfold conv2
  have h1 : (∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1),
      ∑ a ∈ range (j + 1), ∑ b ∈ range (l + 1), f a b * h (j - a) (l - b)) =
      ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1),
        f a b * (∑ c ∈ range (N + 1 - a), ∑ d ∈ range (N + 1 - b), h c d) := by
    have hstep1 : ∀ j ∈ range (N + 1),
        (∑ l ∈ range (N + 1), ∑ a ∈ range (j + 1), ∑ b ∈ range (l + 1), f a b * h (j - a) (l - b)) =
        ∑ a ∈ range (j + 1), ∑ b ∈ range (N + 1), f a b * ∑ d ∈ range (N + 1 - b), h (j - a) d := by
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      have hl : (∑ l ∈ range (N + 1), ∑ b ∈ range (l + 1), f a b * h (j - a) (l - b)) =
          ∑ l ∈ range (N + 1), ∑ b ∈ range (N + 1), if b ≤ l then f a b * h (j - a) (l - b) else 0 := by
        apply sum_congr rfl; intro l hl; rw [mem_range] at hl
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext b; simp only [mem_range, mem_filter]; omega
      rw [hl, sum_comm]
      apply sum_congr rfl
      intro b hb; rw [mem_range] at hb
      rw [mul_sum, ← sum_filter]
      refine sum_bij (fun l _ => l - b) ?_ ?_ ?_ ?_
      · intro l hl; simp only [mem_filter, mem_range] at hl ⊢; omega
      · intro l₁ hl₁ l₂ hl₂ h; simp only [mem_filter] at hl₁ hl₂; omega
      · intro d hd; rw [mem_range] at hd
        refine ⟨b + d, ?_, by omega⟩
        simp only [mem_filter, mem_range]; omega
      · intro l hl; simp only [mem_filter] at hl; rfl
    rw [sum_congr rfl hstep1]
    have hj : (∑ j ∈ range (N + 1), ∑ a ∈ range (j + 1),
        ∑ b ∈ range (N + 1), f a b * ∑ d ∈ range (N + 1 - b), h (j - a) d) =
        ∑ j ∈ range (N + 1), ∑ a ∈ range (N + 1),
          if a ≤ j then ∑ b ∈ range (N + 1), f a b * ∑ d ∈ range (N + 1 - b), h (j - a) d else 0 := by
      apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext a; simp only [mem_range, mem_filter]; omega
    rw [hj, sum_comm]
    apply sum_congr rfl
    intro a ha; rw [mem_range] at ha
    rw [← sum_filter]
    have hbij : (∑ j ∈ (range (N + 1)).filter (fun j => a ≤ j),
        ∑ b ∈ range (N + 1), f a b * ∑ d ∈ range (N + 1 - b), h (j - a) d) =
        ∑ c ∈ range (N + 1 - a), ∑ b ∈ range (N + 1), f a b * ∑ d ∈ range (N + 1 - b), h c d := by
      refine sum_bij (fun j _ => j - a) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_filter] at hj₁ hj₂; omega
      · intro c hc; rw [mem_range] at hc
        refine ⟨a + c, ?_, by omega⟩
        simp only [mem_filter, mem_range]; omega
      · intro j hj; rfl
    rw [hbij, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← mul_sum]
  rw [h1]
  rw [sum_mul]
  apply sum_le_sum; intro a ha; rw [mem_range] at ha
  rw [sum_mul]
  apply sum_le_sum; intro b hb; rw [mem_range] at hb
  apply mul_le_mul_of_nonneg_left _ (hf a b)
  calc ∑ c ∈ range (N + 1 - a), ∑ d ∈ range (N + 1 - b), h c d
      ≤ ∑ c ∈ range (N + 1 - a), ∑ d ∈ range (N + 1), h c d := by
        apply sum_le_sum; intro c _
        apply sum_le_sum_of_subset_of_nonneg
        · intro d hd; simp only [mem_range] at hd ⊢; omega
        · intro d _ _; exact hh c d
    _ ≤ ∑ c ∈ range (N + 1), ∑ d ∈ range (N + 1), h c d := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro c hc; simp only [mem_range] at hc ⊢; omega
        · intro c _ _; apply sum_nonneg; intro d _; exact hh c d

-- Iterated 2D Cauchy product: cFull * c0^r
def cFull (a b : ℕ) : ℚ := q 0 a * q 0 b / 4 ^ (a + b)
def c0 (a b : ℕ) : ℚ := if a = 0 ∧ b = 0 then 0 else cFull a b

def cPow : ℕ → ℕ → ℕ → ℚ
  | 0 => cFull
  | r + 1 => conv2 (cPow r) c0

lemma cFull_nonneg (a b : ℕ) : 0 ≤ cFull a b := by
  unfold cFull
  exact div_nonneg (mul_nonneg (q_nonneg 0 a) (q_nonneg 0 b)) (by positivity)

lemma c0_nonneg (a b : ℕ) : 0 ≤ c0 a b := by
  unfold c0; split_ifs
  · exact le_rfl
  · exact cFull_nonneg a b

lemma cPow_nonneg (r a b : ℕ) : 0 ≤ cPow r a b := by
  induction r generalizing a b with
  | zero => exact cFull_nonneg a b
  | succ r ih => exact conv2_nonneg _ _ ih c0_nonneg a b

-- Explicit formula for cFull^(i+1) via Chu-Vandermonde:
def cFullPow : ℕ → ℕ → ℕ → ℚ
  | 0 => cFull
  | i + 1 => conv2 (cFullPow i) cFull

lemma cFullPow_eq (i j l : ℕ) :
    cFullPow i j l = q i j * q i l / 4 ^ (j + l) := by
  induction i generalizing j l with
  | zero => rfl
  | succ i ih =>
      unfold cFullPow conv2
      have hterm : ∀ a ∈ range (j + 1), ∀ b ∈ range (l + 1),
          cFullPow i a b * cFull (j - a) (l - b) =
          (q i a * q 0 (j - a)) * (q i b * q 0 (l - b)) / 4 ^ (j + l) := by
        intro a ha b hb
        rw [mem_range] at ha hb
        rw [ih a b, cFull]
        have hpow : (4 : ℚ) ^ (a + b) * (4 : ℚ) ^ ((j - a) + (l - b)) = (4 : ℚ) ^ (j + l) := by
          rw [← pow_add]
          congr 1; omega
        rw [div_mul_div_comm, hpow]
        ring
      have h1 : (∑ a ∈ range (j + 1), ∑ b ∈ range (l + 1), cFullPow i a b * cFull (j - a) (l - b)) =
          (∑ a ∈ range (j + 1), q i a * q 0 (j - a)) * (∑ b ∈ range (l + 1), q i b * q 0 (l - b)) / 4 ^ (j + l) := by
        rw [sum_mul, sum_div]
        apply sum_congr rfl
        intro a ha
        rw [mul_sum, sum_div]
        apply sum_congr rfl
        intro b hb
        exact hterm a ha b hb
      rw [h1, q_chu_vandermonde, q_chu_vandermonde]

-- Binomial expansion of cPow r = cFull * (cFull - one2)^r!
lemma cPow_eq_binom (r j l : ℕ) :
    cPow r j l = ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * cFullPow i j l := by
  induction r generalizing j l with
  | zero => simp [cPow, cFullPow]
  | succ r ih =>
      have hc0 : c0 = fun a b => cFull a b - one2 a b := by
        ext a b; unfold c0 one2 cFull
        by_cases h : a = 0 ∧ b = 0
        · rcases h with ⟨rfl, rfl⟩; simp [q_zero]
        · simp [h]
      have hstep : cPow (r + 1) j l = conv2 (cPow r) cFull j l - cPow r j l := by
        rw [cPow, hc0, conv2_sub_right, conv2_one_right]
      rw [hstep]
      have hconv : conv2 (cPow r) cFull j l =
          ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * cFullPow (i + 1) j l := by
        unfold conv2
        have hsub : ∀ a ∈ range (j + 1), ∀ b ∈ range (l + 1),
            cPow r a b * cFull (j - a) (l - b) =
            ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * (cFullPow i a b * cFull (j - a) (l - b)) := by
          intro a _ b _
          rw [ih a b, sum_mul]
          apply sum_congr rfl; intro i _; ring
        have h2 : (∑ a ∈ range (j + 1), ∑ b ∈ range (l + 1), cPow r a b * cFull (j - a) (l - b)) =
            ∑ a ∈ range (j + 1), ∑ b ∈ range (l + 1),
              ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * (cFullPow i a b * cFull (j - a) (l - b)) := by
          apply sum_congr rfl; intro a ha; apply sum_congr rfl; intro b hb; exact hsub a ha b hb
        rw [h2]
        simp_rw [sum_comm (s := range (l + 1)) (t := range (r + 1))]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        change _ = (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * conv2 (cFullPow i) cFull j l
        unfold conv2
        rw [mul_sum]
        apply sum_congr rfl; intro a _; rw [mul_sum]
      rw [hconv, ih j l]
      -- Standard Pascal combination:
      -- sum_{i=0}^r (-1)^{r-i} C(r,i) F(i+1) - sum_{i=0}^r (-1)^{r-i} C(r,i) F(i)
      -- = sum_{i=0}^{r+1} (-1)^{r+1-i} C(r+1, i) F(i)
      rw [sum_range_succ' (f := fun i => (-1 : ℚ) ^ (r + 1 - i) * (Nat.choose (r + 1) i : ℚ) * cFullPow i j l)]
      rw [sum_range_succ (f := fun i => (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * cFullPow (i + 1) j l)]
      rw [sum_range_succ' (f := fun i => (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * cFullPow i j l)]
      rw [sum_range_succ (f := fun i => (-1 : ℚ) ^ (r + 1 - (i + 1)) * (Nat.choose (r + 1) (i + 1) : ℚ) * cFullPow (i + 1) j l)]
      have hmid : ∑ i ∈ range r, (-1 : ℚ) ^ (r + 1 - (i + 1)) * (Nat.choose (r + 1) (i + 1) : ℚ) * cFullPow (i + 1) j l =
          (∑ i ∈ range r, (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * cFullPow (i + 1) j l) -
          ∑ i ∈ range r, (-1 : ℚ) ^ (r - (i + 1)) * (Nat.choose r (i + 1) : ℚ) * cFullPow (i + 1) j l := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro i hi; rw [mem_range] at hi
        have hp : Nat.choose (r + 1) (i + 1) = Nat.choose r i + Nat.choose r (i + 1) :=
          Nat.choose_succ_succ r i
        have hsub1 : r + 1 - (i + 1) = r - i := by omega
        have hpow : (-1 : ℚ) ^ (r - i) = -((-1 : ℚ) ^ (r - (i + 1))) := by
          rw [show r - i = (r - (i + 1)) + 1 by omega, pow_succ]; ring
        rw [hsub1, hp]; push_cast; rw [hpow]; ring
      rw [hmid]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.choose_zero_right]
      have hpowr : (-1 : ℚ) ^ (r + 1) = -((-1 : ℚ) ^ r) := by rw [pow_succ]; ring
      rw [hpowr]
      ring

-- Exact link between cPow r j l and delta r (P_j * P_l)!
lemma cPow_eq_delta (r j l : ℕ) :
    cPow r j l =
      (Nat.factorial r : ℚ) / ((Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l)) *
        delta r (fun k => P_fn j k * P_fn l k) := by
  rw [cPow_eq_binom]
  unfold delta
  have hrf : (Nat.factorial r : ℚ) ≠ 0 := by positivity
  have hjf : (Nat.factorial j : ℚ) ≠ 0 := by positivity
  have hlf : (Nat.factorial l : ℚ) ≠ 0 := by positivity
  have h4 : (4 : ℚ) ^ (j + l) ≠ 0 := by positivity
  have hcancel : (Nat.factorial r : ℚ) / ((Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l)) *
      ((∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * (P_fn j i * P_fn l i)) / (Nat.factorial r : ℚ)) =
      (1 / ((Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l))) *
      ∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * (P_fn j i * P_fn l i) := by
    field_simp [hrf, hjf, hlf, h4]
  rw [hcancel, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [cFullPow_eq, q, q]
  field_simp [hjf, hlf, h4]

-- Two-line proof that (sum_{a=0}^N q 0 a / 4^a)^2 ≤ 2!
lemma prefix_sum_sq_le_two (N : ℕ) :
    (∑ a ∈ range (N + 1), q 0 a / 4 ^ a) ^ 2 ≤ 2 := by
  set S := ∑ a ∈ range (N + 1), q 0 a / 4 ^ a
  -- S^2 = sum_{a ≤ N, b ≤ N} q 0 a * q 0 b / 4^(a + b) ≤ sum_{m=0}^{2N} (sum_{a=0}^m q 0 a * q 0 (m - a)) / 4^m
  have hsq : S ^ 2 ≤ ∑ m ∈ range (2 * N + 1), (∑ a ∈ range (m + 1), q 0 a * q 0 (m - a)) / 4 ^ m := by
    have hexp : S ^ 2 = ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), q 0 a * q 0 b / 4 ^ (a + b) := by
      rw [sq, sum_mul]
      apply sum_congr rfl; intro a _
      rw [mul_sum]
      apply sum_congr rfl; intro b _
      rw [div_mul_div_comm, ← pow_add]
    rw [hexp]
    -- Reindex RHS as sum_{a ≤ 2N, b ≤ 2N, a + b ≤ 2N}
    have hRHS : ∑ m ∈ range (2 * N + 1), (∑ a ∈ range (m + 1), q 0 a * q 0 (m - a)) / 4 ^ m =
        ∑ a ∈ range (2 * N + 1), ∑ b ∈ range (2 * N + 1 - a), q 0 a * q 0 b / 4 ^ (a + b) := by
      simp_rw [sum_div]
      have h1 : (∑ m ∈ range (2 * N + 1), ∑ a ∈ range (m + 1), q 0 a * q 0 (m - a) / 4 ^ m) =
          ∑ m ∈ range (2 * N + 1), ∑ a ∈ range (2 * N + 1),
            if a ≤ m then q 0 a * q 0 (m - a) / 4 ^ m else 0 := by
        apply sum_congr rfl; intro m hm; rw [mem_range] at hm
        rw [← sum_filter]
        apply sum_congr _ (fun _ _ => rfl)
        ext a; simp only [mem_range, mem_filter]; omega
      rw [h1, sum_comm]
      apply sum_congr rfl
      intro a ha; rw [mem_range] at ha
      rw [← sum_filter]
      refine sum_bij (fun m _ => m - a) ?_ ?_ ?_ ?_
      · intro m hm; simp only [mem_filter, mem_range] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ h; simp only [mem_filter] at hm₁ hm₂; omega
      · intro b hb; rw [mem_range] at hb
        refine ⟨a + b, ?_, by omega⟩
        simp only [mem_filter, mem_range]; omega
      · intro m hm; simp only [mem_filter] at hm
        have : a + (m - a) = m := by omega
        rw [this]
    rw [hRHS]
    calc ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), q 0 a * q 0 b / 4 ^ (a + b)
        ≤ ∑ a ∈ range (N + 1), ∑ b ∈ range (2 * N + 1 - a), q 0 a * q 0 b / 4 ^ (a + b) := by
          apply sum_le_sum; intro a ha; rw [mem_range] at ha
          apply sum_le_sum_of_subset_of_nonneg
          · intro b hb; simp only [mem_range] at hb ⊢; omega
          · intro b _ _; exact div_nonneg (mul_nonneg (q_nonneg 0 a) (q_nonneg 0 b)) (by positivity)
      _ ≤ ∑ a ∈ range (2 * N + 1), ∑ b ∈ range (2 * N + 1 - a), q 0 a * q 0 b / 4 ^ (a + b) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro a ha; simp only [mem_range] at ha ⊢; omega
          · intro a _ _
            apply sum_nonneg; intro b _
            exact div_nonneg (mul_nonneg (q_nonneg 0 a) (q_nonneg 0 b)) (by positivity)
  have hgeo : ∑ m ∈ range (2 * N + 1), (∑ a ∈ range (m + 1), q 0 a * q 0 (m - a)) / 4 ^ m ≤ 2 := by
    have hq1 : ∀ m, (∑ a ∈ range (m + 1), q 0 a * q 0 (m - a)) / 4 ^ m = ((1 : ℚ) / 2) ^ m := by
      intro m
      rw [q_chu_vandermonde 0 0 m, show 0 + 0 + 1 = 1 by omega, q_one]
      rw [one_div, inv_pow, div_eq_mul_inv]
      have h4 : (4 : ℚ) ^ m = (2 : ℚ) ^ m * (2 : ℚ) ^ m := by rw [← mul_pow]; norm_num
      rw [h4]
      have h2 : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp [h2]
    simp_rw [hq1]
    have hsum : ∀ M, ∑ m ∈ range M, ((1 : ℚ) / 2) ^ m = 2 - 2 * ((1 : ℚ) / 2) ^ M := by
      intro M; induction M with
      | zero => simp
      | succ M ih => rw [sum_range_succ, ih, pow_succ]; ring
    rw [hsum]
    have hnn : (0 : ℚ) ≤ 2 * ((1 : ℚ) / 2) ^ (2 * N + 1) := by positivity
    linarith
  exact le_trans hsq hgeo

-- Box sum of cPow r is ≤ 2!
lemma box_sum_cPow_le_two (r N : ℕ) :
    (∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1), cPow r j l) ≤ 2 := by
  have hfull : (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), cFull a b) ≤ 2 := by
    have hfac : (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), cFull a b) =
        (∑ a ∈ range (N + 1), q 0 a / 4 ^ a) ^ 2 := by
      rw [sq, sum_mul]
      apply sum_congr rfl; intro a _
      rw [mul_sum]
      apply sum_congr rfl; intro b _
      unfold cFull
      rw [div_mul_div_comm, ← pow_add]
    rw [hfac]
    exact prefix_sum_sq_le_two N
  have hc0_le : (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), c0 a b) ≤ 1 := by
    have hsub : (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), c0 a b) + 1 =
        ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), cFull a b := by
      rw [sum_range_succ' (f := fun a => ∑ b ∈ range (N + 1), c0 a b)]
      rw [sum_range_succ' (f := fun a => ∑ b ∈ range (N + 1), cFull a b)]
      rw [sum_range_succ' (f := fun b => c0 0 b)]
      rw [sum_range_succ' (f := fun b => cFull 0 b)]
      have h00_0 : c0 0 0 = 0 := by simp [c0]
      have h00_f : cFull 0 0 = 1 := by simp [cFull, q_zero]
      have hrow0 : ∑ b ∈ range N, c0 0 (b + 1) = ∑ b ∈ range N, cFull 0 (b + 1) := by
        apply sum_congr rfl; intro b _; simp [c0]
      have hrest : ∑ a ∈ range N, ∑ b ∈ range (N + 1), c0 (a + 1) b =
          ∑ a ∈ range N, ∑ b ∈ range (N + 1), cFull (a + 1) b := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; simp [c0]
      rw [h00_0, h00_f, hrow0, hrest]; ring
    linarith
  induction r with
  | zero => exact hfull
  | succ r ih =>
      have hstep := box_sum_conv2_le (cPow r) c0 (cPow_nonneg r) c0_nonneg N
      have hnn : 0 ≤ ∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1), cPow r j l := by
        apply sum_nonneg; intro j _; apply sum_nonneg; intro l _; exact cPow_nonneg r j l
      calc ∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1), cPow (r + 1) j l
          ≤ (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), cPow r a b) *
            (∑ c ∈ range (N + 1), ∑ d ∈ range (N + 1), c0 c d) := hstep
        _ ≤ (∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), cPow r a b) * 1 :=
            mul_le_mul_of_nonneg_left hc0_le hnn
        _ ≤ 2 := by linarith

-- THE MAIN ELEMENTARY RANGE 2 BOUND!
theorem delta_P_mul_le_four_pow (j l r : ℕ) :
    delta r (fun k => P_fn j k * P_fn l k) ≤
      2 * 4 ^ (j + l) * (Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) / (Nat.factorial r : ℚ) := by
  set N := max j l
  have hle2 : cPow r j l ≤ 2 := by
    calc cPow r j l
        ≤ ∑ b ∈ range (N + 1), cPow r j b :=
          single_le_sum (fun b _ => cPow_nonneg r j b) (mem_range.2 (by omega))
      _ ≤ ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), cPow r a b :=
          single_le_sum (fun a _ => sum_nonneg (fun b _ => cPow_nonneg r a b)) (mem_range.2 (by omega))
      _ ≤ 2 := box_sum_cPow_le_two r N
  rw [cPow_eq_delta] at hle2
  have hrf : (0 : ℚ) < (Nat.factorial r : ℚ) := by positivity
  have hjf : (0 : ℚ) < (Nat.factorial j : ℚ) := by positivity
  have hlf : (0 : ℚ) < (Nat.factorial l : ℚ) := by positivity
  have h4 : (0 : ℚ) < (4 : ℚ) ^ (j + l) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle2
    (show (0 : ℚ) ≤ (Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l) / (Nat.factorial r : ℚ) by positivity)
  have hcancel : ((Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l) / (Nat.factorial r : ℚ)) *
      ((Nat.factorial r : ℚ) / ((Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l)) *
        delta r (fun k => P_fn j k * P_fn l k)) = delta r (fun k => P_fn j k * P_fn l k) := by
    field_simp [ne_of_gt hrf, ne_of_gt hjf, ne_of_gt hlf, ne_of_gt h4]
  rw [hcancel] at hmul
  calc delta r (fun k => P_fn j k * P_fn l k)
      ≤ (Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) * 4 ^ (j + l) / (Nat.factorial r : ℚ) * 2 := hmul
    _ = 2 * 4 ^ (j + l) * (Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) / (Nat.factorial r : ℚ) := by ring

end OMA.A292692Range2

namespace OMA.A292692Asymp1
open Finset Filter Topology

-- Constants
noncomputable def uVal : ℝ := (1 + Real.sqrt 17) / 8
noncomputable def alphaVal : ℝ := (7 - Real.sqrt 17) / 4
noncomputable def dVal : ℝ := (51 * Real.sqrt 17 - 107) / 4

noncomputable def H (x : ℝ) : ℝ :=
  4 * Real.log 4 - x * Real.log x - (4 - x) * Real.log (4 - x) +
    (2 - x) * Real.log (2 - x) - (1 - x) * Real.log (1 - x)

noncomputable def H' (x : ℝ) : ℝ :=
  Real.log (4 - x) + Real.log (1 - x) - Real.log x - Real.log (2 - x)

noncomputable def H'' (x : ℝ) : ℝ :=
  -1 / x - 1 / (4 - x) + 1 / (2 - x) - 1 / (1 - x)

noncomputable def AVal : ℝ := -H'' alphaVal / 2

lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma sqrt17_bounds : (412 / 100 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 413 / 100 := by
  have hsq := sqrt17_sq
  have hnn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  constructor <;> nlinarith

lemma alphaVal_bounds : (7 / 10 : ℝ) < alphaVal ∧ alphaVal < 3 / 4 := by
  unfold alphaVal
  have ⟨h1, h2⟩ := sqrt17_bounds
  constructor <;> linarith

lemma uVal_bounds : (3 / 5 : ℝ) < uVal ∧ uVal < 7 / 10 := by
  unfold uVal
  have ⟨h1, h2⟩ := sqrt17_bounds
  constructor <;> linarith

lemma uVal_sq_eq : 4 * uVal ^ 2 - uVal - 1 = 0 := by
  unfold uVal
  have hsq := sqrt17_sq
  nlinarith

lemma uVal_sq_lt_half : uVal ^ 2 < 1 / 2 := by
  have ⟨h1, h2⟩ := uVal_bounds
  nlinarith

lemma alphaVal_eq_u : alphaVal = 2 - 2 * uVal := by
  unfold alphaVal uVal
  ring

lemma dVal_pos : 0 < dVal := by
  unfold dVal
  have ⟨h1, _⟩ := sqrt17_bounds
  linarith

lemma saddle_alpha : (4 - alphaVal) * (1 - alphaVal) = alphaVal * (2 - alphaVal) := by
  unfold alphaVal
  have hsq := sqrt17_sq
  nlinarith

lemma H'_alpha : H' alphaVal = 0 := by
  unfold H'
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have h1 : Real.log (4 - alphaVal) + Real.log (1 - alphaVal) =
      Real.log ((4 - alphaVal) * (1 - alphaVal)) :=
    (Real.log_mul (by linarith) (by linarith)).symm
  have h2 : Real.log alphaVal + Real.log (2 - alphaVal) =
      Real.log (alphaVal * (2 - alphaVal)) :=
    (Real.log_mul (by linarith) (by linarith)).symm
  linarith [congrArg Real.log saddle_alpha]

lemma exp_H_alpha : Real.exp (H alphaVal) = dVal / 2 := by
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have h2a_pos : 0 < 2 - alphaVal := by linarith
  have h4a_pos : 0 < 4 - alphaVal := by linarith
  have h1a_pos : 0 < 1 - alphaVal := by linarith
  have hH : H alphaVal =
      Real.log (4 ^ 4 * (2 - alphaVal) ^ 2 / ((4 - alphaVal) ^ 4 * (1 - alphaVal))) +
      alphaVal * H' alphaVal := by
    unfold H H'
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hH, H'_alpha, mul_zero, add_zero, Real.exp_log (by positivity)]
  have hden : (4 - alphaVal) ^ 4 * (1 - alphaVal) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  unfold alphaVal dVal
  have hsq := sqrt17_sq
  have h3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by
    calc Real.sqrt 17 ^ 3 = Real.sqrt 17 * Real.sqrt 17 ^ 2 := by ring
      _ = 17 * Real.sqrt 17 := by rw [hsq]; ring
  have h4 : Real.sqrt 17 ^ 4 = 289 := by
    calc Real.sqrt 17 ^ 4 = (Real.sqrt 17 ^ 2) ^ 2 := by ring
      _ = 289 := by rw [hsq]; norm_num
  have h5 : Real.sqrt 17 ^ 5 = 289 * Real.sqrt 17 := by
    calc Real.sqrt 17 ^ 5 = Real.sqrt 17 * Real.sqrt 17 ^ 4 := by ring
      _ = 289 * Real.sqrt 17 := by rw [h4]; ring
  have h6 : Real.sqrt 17 ^ 6 = 4913 := by
    calc Real.sqrt 17 ^ 6 = (Real.sqrt 17 ^ 2) ^ 3 := by ring
      _ = 4913 := by rw [hsq]; norm_num
  ring_nf
  rw [hsq, h3, h4, h5, h6]
  ring

lemma AVal_bounds : (2 : ℝ) < AVal ∧ AVal < 3 := by
  unfold AVal H''
  have hlo : (717 / 1000 : ℝ) < alphaVal := by
    unfold alphaVal; have ⟨_, h2⟩ := sqrt17_bounds; linarith
  have hhi : alphaVal < 72 / 100 := by
    unfold alphaVal; have ⟨h1, _⟩ := sqrt17_bounds; linarith
  have t1 : (138 / 100 : ℝ) < 1 / alphaVal ∧ 1 / alphaVal < 140 / 100 := by
    constructor <;> [rw [lt_div_iff₀ (by linarith)]; rw [div_lt_iff₀ (by linarith)]] <;> linarith
  have t2 : (30 / 100 : ℝ) < 1 / (4 - alphaVal) ∧ 1 / (4 - alphaVal) < 31 / 100 := by
    constructor <;> [rw [lt_div_iff₀ (by linarith)]; rw [div_lt_iff₀ (by linarith)]] <;> linarith
  have t3 : (77 / 100 : ℝ) < 1 / (2 - alphaVal) ∧ 1 / (2 - alphaVal) < 79 / 100 := by
    constructor <;> [rw [lt_div_iff₀ (by linarith)]; rw [div_lt_iff₀ (by linarith)]] <;> linarith
  have t4 : (344 / 100 : ℝ) < 1 / (1 - alphaVal) ∧ 1 / (1 - alphaVal) < 360 / 100 := by
    constructor <;> [rw [lt_div_iff₀ (by linarith)]; rw [div_lt_iff₀ (by linarith)]] <;> linarith
  simp only [neg_div]
  constructor <;> linarith

-- Derivatives of H and H' on (0, 1)
lemma hasDerivAt_H {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasDerivAt H (H' x) x := by
  unfold H H'
  have h1 : HasDerivAt (fun _ : ℝ => 4 * Real.log 4) 0 x := hasDerivAt_const x _
  have h2 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log (by linarith))
  have h3 : HasDerivAt (fun t : ℝ => (4 - t) * Real.log (4 - t))
      ((-1) * Real.log (4 - x) + (4 - x) * ((4 - x)⁻¹ * (-1))) x := by
    have ha : HasDerivAt (fun t : ℝ => 4 - t) (-1) x := (hasDerivAt_id x).const_sub 4
    exact ha.mul ((Real.hasDerivAt_log (by linarith)).comp x ha)
  have h4 : HasDerivAt (fun t : ℝ => (2 - t) * Real.log (2 - t))
      ((-1) * Real.log (2 - x) + (2 - x) * ((2 - x)⁻¹ * (-1))) x := by
    have ha : HasDerivAt (fun t : ℝ => 2 - t) (-1) x := (hasDerivAt_id x).const_sub 2
    exact ha.mul ((Real.hasDerivAt_log (by linarith)).comp x ha)
  have h5 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    exact ha.mul ((Real.hasDerivAt_log (by linarith)).comp x ha)
  have hcomb := (((h1.sub h2).sub h3).add h4).sub h5
  have hval : 0 - (1 * Real.log x + x * x⁻¹) - ((-1) * Real.log (4 - x) + (4 - x) * ((4 - x)⁻¹ * (-1))) +
      ((-1) * Real.log (2 - x) + (2 - x) * ((2 - x)⁻¹ * (-1))) -
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) =
      Real.log (4 - x) + Real.log (1 - x) - Real.log x - Real.log (2 - x) := by
    rw [mul_inv_cancel₀ (by linarith),
        show (4 - x) * ((4 - x)⁻¹ * (-1)) = -((4 - x) * (4 - x)⁻¹) by ring,
        mul_inv_cancel₀ (by linarith),
        show (2 - x) * ((2 - x)⁻¹ * (-1)) = -((2 - x) * (2 - x)⁻¹) by ring,
        mul_inv_cancel₀ (by linarith),
        show (1 - x) * ((1 - x)⁻¹ * (-1)) = -((1 - x) * (1 - x)⁻¹) by ring,
        mul_inv_cancel₀ (by linarith)]
    ring
  rw [hval] at hcomb
  exact hcomb

lemma hasDerivAt_H' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : HasDerivAt H' (H'' x) x := by
  unfold H' H''
  have h4 : HasDerivAt (fun t : ℝ => Real.log (4 - t)) ((4 - x)⁻¹ * (-1)) x := by
    have ha : HasDerivAt (fun t : ℝ => 4 - t) (-1) x := (hasDerivAt_id x).const_sub 4
    exact (Real.hasDerivAt_log (by linarith)).comp x ha
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x := by
    have ha : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
    exact (Real.hasDerivAt_log (by linarith)).comp x ha
  have hx : HasDerivAt (fun t : ℝ => Real.log t) x⁻¹ x := Real.hasDerivAt_log (by linarith)
  have h2 : HasDerivAt (fun t : ℝ => Real.log (2 - t)) ((2 - x)⁻¹ * (-1)) x := by
    have ha : HasDerivAt (fun t : ℝ => 2 - t) (-1) x := (hasDerivAt_id x).const_sub 2
    exact (Real.hasDerivAt_log (by linarith)).comp x ha
  have hcomb := ((h4.add h1).sub hx).sub h2
  have hval : (4 - x)⁻¹ * (-1) + (1 - x)⁻¹ * (-1) - x⁻¹ - (2 - x)⁻¹ * (-1) =
      -1 / x - 1 / (4 - x) + 1 / (2 - x) - 1 / (1 - x) := by
    simp only [neg_div, one_div]; ring
  rw [hval] at hcomb
  exact hcomb

-- Lipschitz bound on H'' on [6/10, 85/100]
lemma H''_sub_bound {x : ℝ} (hx1 : 6 / 10 ≤ x) (hx2 : x ≤ 85 / 100) :
    |H'' x - H'' alphaVal| ≤ 50 * |x - alphaVal| := by
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hx_pos : 0 < x := by linarith
  have ha_pos : 0 < alphaVal := by linarith
  have h4x : 0 < 4 - x := by linarith
  have h4a : 0 < 4 - alphaVal := by linarith
  have h2x : 0 < 2 - x := by linarith
  have h2a : 0 < 2 - alphaVal := by linarith
  have h1x : 0 < 1 - x := by linarith
  have h1a : 0 < 1 - alphaVal := by linarith
  have hdiff : H'' x - H'' alphaVal =
      (x - alphaVal) * (1 / (x * alphaVal) - 1 / ((4 - x) * (4 - alphaVal)) +
        1 / ((2 - x) * (2 - alphaVal)) - 1 / ((1 - x) * (1 - alphaVal))) := by
    unfold H''
    field_simp [ne_of_gt hx_pos, ne_of_gt ha_pos, ne_of_gt h4x, ne_of_gt h4a,
                ne_of_gt h2x, ne_of_gt h2a, ne_of_gt h1x, ne_of_gt h1a]
    ring
  rw [hdiff, abs_mul, mul_comm (50 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have b1 : (0 : ℝ) ≤ 1 / (x * alphaVal) ∧ 1 / (x * alphaVal) ≤ 3 :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  have b2 : (0 : ℝ) ≤ 1 / ((4 - x) * (4 - alphaVal)) ∧ 1 / ((4 - x) * (4 - alphaVal)) ≤ 1 :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  have b3 : (0 : ℝ) ≤ 1 / ((2 - x) * (2 - alphaVal)) ∧ 1 / ((2 - x) * (2 - alphaVal)) ≤ 1 :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  have b4 : (0 : ℝ) ≤ 1 / ((1 - x) * (1 - alphaVal)) ∧ 1 / ((1 - x) * (1 - alphaVal)) ≤ 30 :=
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; nlinarith⟩
  rw [abs_le]
  constructor <;> linarith

-- Taylor bound for H around alphaVal on [6/10, 85/100] via elementary monotonicity!
lemma H_taylor_bound {x : ℝ} (hx1 : 6 / 10 ≤ x) (hx2 : x ≤ 85 / 100) :
    |H x - H alphaVal + AVal * (x - alphaVal) ^ 2| ≤ 25 * |x - alphaVal| ^ 3 := by
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hmono : ∀ (f f' : ℝ → ℝ) (u v : ℝ), u ≤ v →
      (∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Icc u v, 0 ≤ f' t) → f u ≤ f v := by
    intro f f' u v huv hd hnn
    have hcont : ContinuousOn f (Set.Icc u v) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (interior (Set.Icc u v)) := fun t ht =>
      (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    have hderiv : ∀ t ∈ interior (Set.Icc u v), 0 ≤ deriv f t := fun t ht => by
      rw [(hd t (interior_subset ht)).deriv]
      exact hnn t (interior_subset ht)
    exact monotoneOn_of_deriv_nonneg (convex_Icc u v) hcont hdiff hderiv
      (Set.left_mem_Icc.2 huv) (Set.right_mem_Icc.2 huv) huv
  have hanti : ∀ (f f' : ℝ → ℝ) (u v : ℝ), u ≤ v →
      (∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t) →
      (∀ t ∈ Set.Icc u v, f' t ≤ 0) → f v ≤ f u := by
    intro f f' u v huv hd hnp
    have := hmono (fun t => -f t) (fun t => -f' t) u v huv
      (fun t ht => (hd t ht).neg) (fun t ht => by linarith [hnp t ht])
    linarith
  have hd_lin : ∀ (c s : ℝ), HasDerivAt (fun z : ℝ => c * (z - alphaVal)) c s := by
    intro c s
    have h1 : HasDerivAt (fun z : ℝ => z - alphaVal) 1 s := (hasDerivAt_id s).sub_const alphaVal
    simpa using h1.const_mul c
  have hd_sq : ∀ (c s : ℝ), HasDerivAt (fun z : ℝ => c * (z - alphaVal) ^ 2) (2 * c * (s - alphaVal)) s := by
    intro c s
    have h1 : HasDerivAt (fun z : ℝ => (z - alphaVal) ^ 2) (2 * (s - alphaVal) ^ (2 - 1) * 1) s :=
      ((hasDerivAt_id s).sub_const alphaVal).pow 2
    have h2 := h1.const_mul c
    have heq : c * (2 * (s - alphaVal) ^ (2 - 1) * 1) = 2 * c * (s - alphaVal) := by norm_num; ring
    rwa [heq] at h2
  have hd_cu : ∀ (c s : ℝ), HasDerivAt (fun z : ℝ => c * (z - alphaVal) ^ 3) (3 * c * (s - alphaVal) ^ 2) s := by
    intro c s
    have h1 : HasDerivAt (fun z : ℝ => (z - alphaVal) ^ 3) (3 * (s - alphaVal) ^ (3 - 1) * 1) s :=
      ((hasDerivAt_id s).sub_const alphaVal).pow 3
    have h2 := h1.const_mul c
    have heq : c * (3 * (s - alphaVal) ^ (3 - 1) * 1) = 3 * c * (s - alphaVal) ^ 2 := by norm_num; ring
    rwa [heq] at h2
  -- Step 1: |H' t - H'' alphaVal * (t - alphaVal)| ≤ 25 * (t - alphaVal)^2 on [6/10, 85/100]
  have hH'_bound : ∀ t ∈ Set.Icc (6 / 10 : ℝ) (85 / 100),
      |H' t - H'' alphaVal * (t - alphaVal)| ≤ 25 * (t - alphaVal) ^ 2 := by
    intro t ht
    have hd_sub : ∀ (σ : ℝ) (s : ℝ), 0 < s → s < 1 →
        HasDerivAt (fun z => H' z - H'' alphaVal * (z - alphaVal) + σ * (z - alphaVal) ^ 2)
          (H'' s - H'' alphaVal + 2 * σ * (s - alphaVal)) s := by
      intro σ s hs0 hs1
      exact ((@hasDerivAt_H' s hs0 hs1).sub (hd_lin (H'' alphaVal) s)).add (hd_sq σ s)
    by_cases hta : alphaVal ≤ t
    · have hup : H' t - H'' alphaVal * (t - alphaVal) + (-25) * (t - alphaVal) ^ 2 ≤ 0 := by
        have h0 : H' alphaVal - H'' alphaVal * (alphaVal - alphaVal) + (-25) * (alphaVal - alphaVal) ^ 2 = 0 := by
          simp [H'_alpha]
        rw [← h0]
        apply hanti _ _ alphaVal t hta
          (fun s hs => hd_sub (-25) s (by linarith [hs.1]) (by linarith [hs.2, ht.2]))
        intro s hs
        have hb := @H''_sub_bound s (by linarith [hs.1]) (by linarith [hs.2, ht.2])
        rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - alphaVal)] at hb
        linarith [(abs_le.1 hb).2]
      have hlo : 0 ≤ H' t - H'' alphaVal * (t - alphaVal) + 25 * (t - alphaVal) ^ 2 := by
        have h0 : H' alphaVal - H'' alphaVal * (alphaVal - alphaVal) + 25 * (alphaVal - alphaVal) ^ 2 = 0 := by
          simp [H'_alpha]
        rw [← h0]
        apply hmono _ _ alphaVal t hta
          (fun s hs => hd_sub 25 s (by linarith [hs.1]) (by linarith [hs.2, ht.2]))
        intro s hs
        have hb := @H''_sub_bound s (by linarith [hs.1]) (by linarith [hs.2, ht.2])
        rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ s - alphaVal)] at hb
        linarith [(abs_le.1 hb).1]
      rw [abs_le]; constructor <;> linarith
    · have hta' : t ≤ alphaVal := by linarith
      have hup : H' t - H'' alphaVal * (t - alphaVal) + (-25) * (t - alphaVal) ^ 2 ≤ 0 := by
        have h0 : H' alphaVal - H'' alphaVal * (alphaVal - alphaVal) + (-25) * (alphaVal - alphaVal) ^ 2 = 0 := by
          simp [H'_alpha]
        rw [← h0]
        apply hmono _ _ t alphaVal hta'
          (fun s hs => hd_sub (-25) s (by linarith [hs.1, ht.1]) (by linarith [hs.2]))
        intro s hs
        have hb := @H''_sub_bound s (by linarith [hs.1, ht.1]) (by linarith [hs.2])
        rw [abs_of_nonpos (by linarith [hs.2] : s - alphaVal ≤ 0)] at hb
        linarith [(abs_le.1 hb).1]
      have hlo : 0 ≤ H' t - H'' alphaVal * (t - alphaVal) + 25 * (t - alphaVal) ^ 2 := by
        have h0 : H' alphaVal - H'' alphaVal * (alphaVal - alphaVal) + 25 * (alphaVal - alphaVal) ^ 2 = 0 := by
          simp [H'_alpha]
        rw [← h0]
        apply hanti _ _ t alphaVal hta'
          (fun s hs => hd_sub 25 s (by linarith [hs.1, ht.1]) (by linarith [hs.2]))
        intro s hs
        have hb := @H''_sub_bound s (by linarith [hs.1, ht.1]) (by linarith [hs.2])
        rw [abs_of_nonpos (by linarith [hs.2] : s - alphaVal ≤ 0)] at hb
        linarith [(abs_le.1 hb).2]
      rw [abs_le]; constructor <;> linarith
  -- Step 2: integrate once more!
  have h2A : 2 * AVal = -H'' alphaVal := by unfold AVal; ring
  have hd_H : ∀ (σ : ℝ) (s : ℝ), 0 < s → s < 1 →
      HasDerivAt (fun z => H z - H alphaVal + AVal * (z - alphaVal) ^ 2 + σ * (z - alphaVal) ^ 3)
        (H' s - H'' alphaVal * (s - alphaVal) + 3 * σ * (s - alphaVal) ^ 2) s := by
    intro σ s hs0 hs1
    have h1 := ((@hasDerivAt_H s hs0 hs1).sub_const (H alphaVal)).add (hd_sq AVal s)
    have h2 := h1.add (hd_cu σ s)
    have heq : H' s + 2 * AVal * (s - alphaVal) + 3 * σ * (s - alphaVal) ^ 2 =
        H' s - H'' alphaVal * (s - alphaVal) + 3 * σ * (s - alphaVal) ^ 2 := by
      rw [h2A]; ring
    rwa [heq] at h2
  by_cases hxa : alphaVal ≤ x
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - alphaVal)]
    have hup : H x - H alphaVal + AVal * (x - alphaVal) ^ 2 + (-25) * (x - alphaVal) ^ 3 ≤ 0 := by
      have h0 : H alphaVal - H alphaVal + AVal * (alphaVal - alphaVal) ^ 2 + (-25) * (alphaVal - alphaVal) ^ 3 = 0 := by ring
      rw [← h0]
      apply hanti _ _ alphaVal x hxa
        (fun s hs => hd_H (-25) s (by linarith [hs.1]) (by linarith [hs.2]))
      intro s hs
      have hb := hH'_bound s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsq : 0 ≤ (s - alphaVal) ^ 2 := sq_nonneg _
      linarith [(abs_le.1 hb).2]
    have hlo : 0 ≤ H x - H alphaVal + AVal * (x - alphaVal) ^ 2 + 25 * (x - alphaVal) ^ 3 := by
      have h0 : H alphaVal - H alphaVal + AVal * (alphaVal - alphaVal) ^ 2 + 25 * (alphaVal - alphaVal) ^ 3 = 0 := by ring
      rw [← h0]
      apply hmono _ _ alphaVal x hxa
        (fun s hs => hd_H 25 s (by linarith [hs.1]) (by linarith [hs.2]))
      intro s hs
      have hb := hH'_bound s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsq : 0 ≤ (s - alphaVal) ^ 2 := sq_nonneg _
      linarith [(abs_le.1 hb).1]
    rw [abs_le]; constructor <;> linarith
  · have hxa' : x ≤ alphaVal := by linarith
    rw [abs_of_nonpos (by linarith : x - alphaVal ≤ 0)]
    have hup : H x - H alphaVal + AVal * (x - alphaVal) ^ 2 + 25 * (x - alphaVal) ^ 3 ≤ 0 := by
      have h0 : H alphaVal - H alphaVal + AVal * (alphaVal - alphaVal) ^ 2 + 25 * (alphaVal - alphaVal) ^ 3 = 0 := by ring
      rw [← h0]
      apply hmono _ _ x alphaVal hxa'
        (fun s hs => hd_H 25 s (by linarith [hs.1]) (by linarith [hs.2]))
      intro s hs
      have hb := hH'_bound s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsq : 0 ≤ (s - alphaVal) ^ 2 := sq_nonneg _
      linarith [(abs_le.1 hb).1]
    have hlo : 0 ≤ H x - H alphaVal + AVal * (x - alphaVal) ^ 2 + (-25) * (x - alphaVal) ^ 3 := by
      have h0 : H alphaVal - H alphaVal + AVal * (alphaVal - alphaVal) ^ 2 + (-25) * (alphaVal - alphaVal) ^ 3 = 0 := by ring
      rw [← h0]
      apply hanti _ _ x alphaVal hxa'
        (fun s hs => hd_H (-25) s (by linarith [hs.1]) (by linarith [hs.2]))
      intro s hs
      have hb := hH'_bound s ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsq : 0 ≤ (s - alphaVal) ^ 2 := sq_nonneg _
      linarith [(abs_le.1 hb).2]
    rw [abs_le]
    have hcube : (-(x - alphaVal)) ^ 3 = -((x - alphaVal) ^ 3) := by ring
    rw [hcube]
    constructor <;> linarith

-- Exact Stirling formula for T(n, j) = choose(4n, j) * choose(2n - j - 1, n - 1)!
def Tterm (n j : ℕ) : ℝ :=
  (Nat.choose (4 * n) j : ℝ) * (Nat.choose (2 * n - j - 1) (n - 1) : ℝ)

noncomputable def c0Val : ℝ :=
  1 / (2 * Real.pi) * Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal)))

lemma c0Val_pos : 0 < c0Val := by
  unfold c0Val
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hpi := Real.pi_pos
  have h1 : 0 < alphaVal := by linarith
  have h2 : 0 < 4 - alphaVal := by linarith
  have h3 : 0 < 2 - alphaVal := by linarith
  have h4 : 0 < 1 - alphaVal := by linarith
  positivity

lemma stirling_factorial_eq (k : ℕ) (hk : 1 ≤ k) :
    (Nat.factorial k : ℝ) = Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
  unfold Stirling.stirlingSeq
  have hden : Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    positivity
  field_simp [hden]

-- Exact Stirling factorization of Tterm n j for 1 ≤ j < n
lemma Tterm_stirling (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    Tterm n j =
      (Stirling.stirlingSeq (4 * n) * Stirling.stirlingSeq (2 * n - j) /
        (Stirling.stirlingSeq j * Stirling.stirlingSeq (4 * n - j) *
          Stirling.stirlingSeq n * Stirling.stirlingSeq (n - j))) *
      (1 / (2 * (n : ℝ))) *
      Real.sqrt (4 / (((j : ℝ) / n) * (4 - (j : ℝ) / n) * (2 - (j : ℝ) / n) * (1 - (j : ℝ) / n))) *
      Real.exp ((n : ℝ) * H ((j : ℝ) / n)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have h4njpos : (0 : ℝ) < (4 * n - j : ℕ) := by exact_mod_cast (show 0 < 4 * n - j by omega)
  have h2njpos : (0 : ℝ) < (2 * n - j : ℕ) := by exact_mod_cast (show 0 < 2 * n - j by omega)
  have hnjpos : (0 : ℝ) < (n - j : ℕ) := by exact_mod_cast (show 0 < n - j by omega)
  have hfac : Tterm n j =
      ((n : ℝ) / (2 * n - j : ℕ)) *
      ((Nat.factorial (4 * n) : ℝ) / ((Nat.factorial j : ℝ) * (Nat.factorial (4 * n - j) : ℝ))) *
      ((Nat.factorial (2 * n - j) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - j) : ℝ))) := by
    unfold Tterm
    have hc1 : (Nat.choose (4 * n) j : ℝ) * ((Nat.factorial j : ℝ) * (Nat.factorial (4 * n - j) : ℝ)) =
        (Nat.factorial (4 * n) : ℝ) := by
      have hN := Nat.choose_mul_factorial_mul_factorial (show j ≤ 4 * n by omega)
      rw [mul_assoc] at hN
      exact_mod_cast hN
    have hc2 : (Nat.choose (2 * n - j) n : ℝ) * ((Nat.factorial n : ℝ) * (Nat.factorial (n - j) : ℝ)) =
        (Nat.factorial (2 * n - j) : ℝ) := by
      have hN := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n - j by omega)
      rw [show 2 * n - j - n = n - j by omega, mul_assoc] at hN
      exact_mod_cast hN
    have hc3 : (2 * n - j) * Nat.choose (2 * n - j - 1) (n - 1) = n * Nat.choose (2 * n - j) n := by
      have h1 : ∀ a b, (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
        intro a; induction a with
        | zero => intro b; cases b <;> simp [Nat.choose_eq_zero_of_lt]
        | succ a iha =>
            intro b; cases b with
            | zero => simp
            | succ b =>
                rw [Nat.choose_succ_succ (a + 1) (b + 1), mul_add]
                have := iha b; have := iha (b + 1)
                rw [Nat.choose_succ_succ a b] at *
                simp only [Nat.succ_eq_add_one] at *; linarith
      have := h1 (2 * n - j - 1) (n - 1)
      rw [show 2 * n - j - 1 + 1 = 2 * n - j by omega, show n - 1 + 1 = n by omega] at this
      exact this
    have hc3R : ((2 * n - j : ℕ) : ℝ) * (Nat.choose (2 * n - j - 1) (n - 1) : ℝ) =
        (n : ℝ) * (Nat.choose (2 * n - j) n : ℝ) := by exact_mod_cast hc3
    have hf1 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hf2 : (Nat.factorial (4 * n - j) : ℝ) ≠ 0 := by positivity
    have hf3 : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have hf4 : (Nat.factorial (n - j) : ℝ) ≠ 0 := by positivity
    have h2njne : ((2 * n - j : ℕ) : ℝ) ≠ 0 := ne_of_gt h2njpos
    have hch1 : (Nat.choose (4 * n) j : ℝ) = (Nat.factorial (4 * n) : ℝ) / ((Nat.factorial j : ℝ) * (Nat.factorial (4 * n - j) : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hf1 hf2)]; exact hc1
    have hch2 : (Nat.choose (2 * n - j) n : ℝ) = (Nat.factorial (2 * n - j) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - j) : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hf3 hf4)]; exact hc2
    have hch3 : (Nat.choose (2 * n - j - 1) (n - 1) : ℝ) = ((n : ℝ) / (2 * n - j : ℕ)) * (Nat.choose (2 * n - j) n : ℝ) := by
      rw [div_mul_eq_mul_div, eq_div_iff h2njne]; linarith
    rw [hch3, hch1, hch2]; ring
  rw [hfac]
  rw [stirling_factorial_eq (4 * n) (by omega),
      stirling_factorial_eq (2 * n - j) (by omega),
      stirling_factorial_eq j hj1,
      stirling_factorial_eq (4 * n - j) (by omega),
      stirling_factorial_eq n (by omega),
      stirling_factorial_eq (n - j) (by omega)]
  set x : ℝ := (j : ℝ) / (n : ℝ) with hx_def
  have hx0 : 0 < x := div_pos hjpos hnpos
  have hx1 : x < 1 := by rw [hx_def, div_lt_one hnpos]; exact_mod_cast hjn
  have hcast_4nj : ((4 * n - j : ℕ) : ℝ) = (n : ℝ) * (4 - x) := by
    rw [Nat.cast_sub (by omega : j ≤ 4 * n), hx_def]; push_cast; field_simp [ne_of_gt hnpos]
  have hcast_2nj : ((2 * n - j : ℕ) : ℝ) = (n : ℝ) * (2 - x) := by
    rw [Nat.cast_sub (by omega : j ≤ 2 * n), hx_def]; push_cast; field_simp [ne_of_gt hnpos]
  have hcast_nj : ((n - j : ℕ) : ℝ) = (n : ℝ) * (1 - x) := by
    rw [Nat.cast_sub (by omega : j ≤ n), hx_def]; field_simp [ne_of_gt hnpos]
  have hcast_j : (j : ℝ) = (n : ℝ) * x := by rw [hx_def]; field_simp [ne_of_gt hnpos]
  have hpow_eq :
      ((((4 * n : ℕ) : ℝ) / Real.exp 1) ^ (4 * n) * (((2 * n - j : ℕ) : ℝ) / Real.exp 1) ^ (2 * n - j)) /
      (((j : ℝ) / Real.exp 1) ^ j * (((4 * n - j : ℕ) : ℝ) / Real.exp 1) ^ (4 * n - j) *
        ((n : ℝ) / Real.exp 1) ^ n * (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j)) =
      Real.exp ((n : ℝ) * H x) := by
    have h4n_pos : (0 : ℝ) < (4 * n : ℕ) := by exact_mod_cast (show 0 < 4 * n by omega)
    have hlhs_pos : 0 < ((((4 * n : ℕ) : ℝ) / Real.exp 1) ^ (4 * n) * (((2 * n - j : ℕ) : ℝ) / Real.exp 1) ^ (2 * n - j)) /
        (((j : ℝ) / Real.exp 1) ^ j * (((4 * n - j : ℕ) : ℝ) / Real.exp 1) ^ (4 * n - j) *
          ((n : ℝ) / Real.exp 1) ^ n * (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j)) := by
      positivity
    rw [← Real.exp_log hlhs_pos]
    congr 1
    rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div (ne_of_gt h4n_pos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_div (ne_of_gt h2njpos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_div (ne_of_gt hjpos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_div (ne_of_gt h4njpos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_div (ne_of_gt hnpos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_div (ne_of_gt hnjpos) (ne_of_gt (Real.exp_pos 1)),
        Real.log_exp]
    have h4n_cast : ((4 * n : ℕ) : ℝ) = (n : ℝ) * 4 := by push_cast; ring
    rw [h4n_cast, hcast_2nj, hcast_j, hcast_4nj, hcast_nj]
    rw [Real.log_mul (ne_of_gt hnpos) (by norm_num),
        Real.log_mul (ne_of_gt hnpos) (by linarith),
        Real.log_mul (ne_of_gt hnpos) (by linarith),
        Real.log_mul (ne_of_gt hnpos) (by linarith),
        Real.log_mul (ne_of_gt hnpos) (by linarith)]
    unfold H
    ring
  have hsqrt_eq :
      ((n : ℝ) / ((2 * n - j : ℕ) : ℝ)) *
      (Real.sqrt (2 * ((4 * n : ℕ) : ℝ)) * Real.sqrt (2 * ((2 * n - j : ℕ) : ℝ))) /
      (Real.sqrt (2 * (j : ℝ)) * Real.sqrt (2 * ((4 * n - j : ℕ) : ℝ)) *
        Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * ((n - j : ℕ) : ℝ))) =
      (1 / (2 * (n : ℝ))) *
      Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x))) := by
    have hLnn : 0 ≤ ((n : ℝ) / ((2 * n - j : ℕ) : ℝ)) *
        (Real.sqrt (2 * ((4 * n : ℕ) : ℝ)) * Real.sqrt (2 * ((2 * n - j : ℕ) : ℝ))) /
        (Real.sqrt (2 * (j : ℝ)) * Real.sqrt (2 * ((4 * n - j : ℕ) : ℝ)) *
          Real.sqrt (2 * (n : ℝ)) * Real.sqrt (2 * ((n - j : ℕ) : ℝ))) := by positivity
    have h4x_pos : 0 < 4 - x := by linarith
    have h2x_pos : 0 < 2 - x := by linarith
    have h1x_pos : 0 < 1 - x := by linarith
    have hRnn : 0 ≤ (1 / (2 * (n : ℝ))) * Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x))) := by
      positivity
    apply (sq_eq_sq₀ hLnn hRnn).1
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow, mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity)]
    rw [hcast_4nj, hcast_2nj, hcast_nj, hcast_j]
    have h4n_cast : ((4 * n : ℕ) : ℝ) = 4 * (n : ℝ) := by push_cast; ring
    rw [h4n_cast]
    field_simp [ne_of_gt hnpos, ne_of_gt hx0, ne_of_gt h4x_pos, ne_of_gt h2x_pos, ne_of_gt h1x_pos]
  rw [← hpow_eq]
  rw [show (Stirling.stirlingSeq (4 * n) * Stirling.stirlingSeq (2 * n - j) /
        (Stirling.stirlingSeq j * Stirling.stirlingSeq (4 * n - j) *
          Stirling.stirlingSeq n * Stirling.stirlingSeq (n - j))) *
      (1 / (2 * (n : ℝ))) *
      Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x))) =
      (Stirling.stirlingSeq (4 * n) * Stirling.stirlingSeq (2 * n - j) /
        (Stirling.stirlingSeq j * Stirling.stirlingSeq (4 * n - j) *
          Stirling.stirlingSeq n * Stirling.stirlingSeq (n - j))) *
      ((1 / (2 * (n : ℝ))) * Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x)))) by ring]
  rw [← hsqrt_eq]
  have hs1 : Stirling.stirlingSeq j ≠ 0 := by unfold Stirling.stirlingSeq; positivity
  have hs2 : Stirling.stirlingSeq (4 * n - j) ≠ 0 := by unfold Stirling.stirlingSeq; positivity
  have hs3 : Stirling.stirlingSeq n ≠ 0 := by unfold Stirling.stirlingSeq; positivity
  have hs4 : Stirling.stirlingSeq (n - j) ≠ 0 := by unfold Stirling.stirlingSeq; positivity
  have hr1 : Real.sqrt (2 * (j : ℝ)) ≠ 0 := by positivity
  have hr2 : Real.sqrt (2 * ((4 * n - j : ℕ) : ℝ)) ≠ 0 := by positivity
  have hr3 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
  have hr4 : Real.sqrt (2 * ((n - j : ℕ) : ℝ)) ≠ 0 := by positivity
  have hp1 : ((j : ℝ) / Real.exp 1) ^ j ≠ 0 := by positivity
  have hp2 : (((4 * n - j : ℕ) : ℝ) / Real.exp 1) ^ (4 * n - j) ≠ 0 := by positivity
  have hp3 : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by positivity
  have hp4 : (((n - j : ℕ) : ℝ) / Real.exp 1) ^ (n - j) ≠ 0 := by positivity
  have h2njne : ((2 * n - j : ℕ) : ℝ) ≠ 0 := ne_of_gt h2njpos
  field_simp [hs1, hs2, hs3, hs4, hr1, hr2, hr3, hr4, hp1, hp2, hp3, hp4, h2njne]

-- Gaussian half-integral I_M = ∫ t in 0..M, exp (-AVal * t^2)
noncomputable def gaussInt (M : ℝ) : ℝ := ∫ t in (0 : ℝ)..M, Real.exp (-AVal * t ^ 2)

lemma gaussInt_mono : Monotone (fun M : ℕ => gaussInt (M : ℝ)) := by
  intro a b hab
  dsimp only
  unfold gaussInt
  have hcont : Continuous (fun t : ℝ => Real.exp (-AVal * t ^ 2)) := by fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := (a : ℝ)) (c := (b : ℝ))
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hadd]
  have hnn : 0 ≤ ∫ t in (a : ℝ)..(b : ℝ), Real.exp (-AVal * t ^ 2) := by
    apply intervalIntegral.integral_nonneg (by exact_mod_cast hab)
    intro t _; exact le_of_lt (Real.exp_pos _)
  linarith

lemma gaussInt_bddAbove : BddAbove (Set.range (fun M : ℕ => gaussInt (M : ℝ))) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨M, rfl⟩
  dsimp only
  unfold gaussInt
  have ⟨hA1, _⟩ := AVal_bounds
  have hcont : Continuous (fun t : ℝ => Real.exp (-AVal * t ^ 2)) := by fun_prop
  by_cases hM : M = 0
  · subst hM; simp
  · have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := (M : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    rw [← hsplit]
    have h1 : ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-AVal * t ^ 2) ≤ 1 := by
      have := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
        (hcont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
        (fun t _ => by
          have : -AVal * t ^ 2 ≤ 0 := by nlinarith [sq_nonneg t]
          exact Real.exp_le_one_iff.2 this)
      simpa using this
    have h2 : ∫ t in (1 : ℝ)..(M : ℝ), Real.exp (-AVal * t ^ 2) ≤ 1 := by
      have hcont2 : Continuous (fun t : ℝ => Real.exp (-t)) := by fun_prop
      have hle : ∫ t in (1 : ℝ)..(M : ℝ), Real.exp (-AVal * t ^ 2) ≤
          ∫ t in (1 : ℝ)..(M : ℝ), Real.exp (-t) := by
        apply intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hM1 (hcont.intervalIntegrable _ _)
          (hcont2.intervalIntegrable _ _)
        intro t ht
        apply Real.exp_le_exp.2
        have ht1 : 1 ≤ t := ht.1
        nlinarith
      have heval : ∫ t in (1 : ℝ)..(M : ℝ), Real.exp (-t) = Real.exp (-1) - Real.exp (-(M : ℝ)) := by
        have hd : ∀ t ∈ Set.uIcc (1 : ℝ) (M : ℝ), HasDerivAt (fun s => -Real.exp (-s)) (Real.exp (-t)) t := by
          intro t _
          have hcomp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
            (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
          have hneg : HasDerivAt (fun s : ℝ => -Real.exp (-s)) (-(Real.exp (-t) * (-1))) t := hcomp.neg
          simpa using hneg
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont2.intervalIntegrable _ _)
        linarith
      have hexp1 : Real.exp (-1 : ℝ) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have hexpM : 0 < Real.exp (-(M : ℝ)) := Real.exp_pos _
      linarith
    linarith

noncomputable def Iinf : ℝ := ⨆ M : ℕ, gaussInt (M : ℝ)

lemma Iinf_pos : 0 < Iinf := by
  have h1 : 0 < gaussInt 1 := by
    unfold gaussInt
    have hcont : Continuous (fun t : ℝ => Real.exp (-AVal * t ^ 2)) := by fun_prop
    have hle : ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-AVal) ≤
        ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-AVal * t ^ 2) := by
      apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (continuous_const.intervalIntegrable 0 1) (hcont.intervalIntegrable 0 1)
      intro t ht
      apply Real.exp_le_exp.2
      have ⟨hA1, _⟩ := AVal_bounds
      have ht0 : 0 ≤ t := ht.1
      have ht1 : t ≤ 1 := ht.2
      have htsq : t ^ 2 ≤ 1 := by nlinarith
      nlinarith
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle
    exact lt_of_lt_of_le (Real.exp_pos _) hle
  unfold Iinf
  have hle : gaussInt 1 ≤ ⨆ M : ℕ, gaussInt (M : ℝ) := by
    simpa using le_ciSup_of_le gaussInt_bddAbove 1 le_rfl
  exact lt_of_lt_of_le h1 hle

lemma tendsto_gaussInt_Iinf : Tendsto (fun M : ℕ => gaussInt (M : ℝ)) atTop (nhds Iinf) :=
  tendsto_atTop_ciSup gaussInt_mono gaussInt_bddAbove

-- Riemann sum convergence for monotone decreasing exp(-AVal * t^2) on [0, M]:
lemma tendsto_riemann_gauss (M : ℕ) (_hM : 1 ≤ M) :
    Tendsto (fun n : ℕ =>
      (1 / Real.sqrt (n : ℝ)) *
        ∑ k ∈ range (Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))),
          Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2))
      atTop (nhds (gaussInt (M : ℝ))) := by
  have hcont : Continuous (fun t : ℝ => Real.exp (-AVal * t ^ 2)) := by fun_prop
  have ⟨hA1, _⟩ := AVal_bounds
  have hanti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-AVal * b ^ 2) ≤ Real.exp (-AVal * a ^ 2) := by
    intro a b ha hab
    apply Real.exp_le_exp.2
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
    nlinarith
  have hbound : ∀ n : ℕ, 1 ≤ n →
      gaussInt ((Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) : ℝ) / Real.sqrt (n : ℝ)) ≤
        (1 / Real.sqrt (n : ℝ)) *
          ∑ k ∈ range (Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))),
            Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2) ∧
      (1 / Real.sqrt (n : ℝ)) *
          ∑ k ∈ range (Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))),
            Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2) ≤
        1 / Real.sqrt (n : ℝ) +
          gaussInt ((Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) : ℝ) / Real.sqrt (n : ℝ)) := by
    intro n hn
    set K := Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
    have hgrid : ∀ m : ℕ, gaussInt ((m : ℝ) / Real.sqrt (n : ℝ)) =
        ∑ k ∈ range m, ∫ t in ((k : ℝ) / Real.sqrt (n : ℝ))..(((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)),
          Real.exp (-AVal * t ^ 2) := by
      intro m
      unfold gaussInt
      have := intervalIntegral.sum_integral_adjacent_intervals (μ := MeasureTheory.volume)
        (f := fun t => Real.exp (-AVal * t ^ 2))
        (a := fun k : ℕ => (k : ℝ) / Real.sqrt (n : ℝ))
        (n := m) (fun k _ => hcont.intervalIntegrable _ _)
      simpa using this.symm
    constructor
    · rw [hgrid K, mul_sum]
      apply sum_le_sum
      intro k _
      have hab : (k : ℝ) / Real.sqrt (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hsn)
        exact_mod_cast Nat.le_succ k
      have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab (hcont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
        (fun t ht => hanti _ _ (by positivity) ht.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hwidth : ((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) - (k : ℝ) / Real.sqrt (n : ℝ) =
          1 / Real.sqrt (n : ℝ) := by push_cast; ring
      rw [hwidth] at hle
      exact hle
    · cases K with
      | zero => simp [gaussInt]
      | succ K' =>
          rw [sum_range_succ', mul_add]
          simp only [Nat.cast_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, mul_zero, Real.exp_zero, mul_one]
          have hrest : (1 / Real.sqrt (n : ℝ)) *
              ∑ k ∈ range K', Real.exp (-AVal * (((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) ^ 2) ≤
              gaussInt ((K' : ℝ) / Real.sqrt (n : ℝ)) := by
            rw [hgrid K', mul_sum]
            apply sum_le_sum
            intro k _
            have hab : (k : ℝ) / Real.sqrt (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) := by
              apply div_le_div_of_nonneg_right _ (le_of_lt hsn)
              exact_mod_cast Nat.le_succ k
            have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
              (continuous_const.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
              (fun t ht => hanti _ _ (by linarith [ht.1, show (0 : ℝ) ≤ (k : ℝ) / Real.sqrt (n : ℝ) by positivity]) ht.2)
            simp only [intervalIntegral.integral_const, smul_eq_mul] at hle
            have hwidth : ((k + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ) - (k : ℝ) / Real.sqrt (n : ℝ) =
                1 / Real.sqrt (n : ℝ) := by push_cast; ring
            rw [hwidth] at hle
            exact hle
          have hmono : gaussInt ((K' : ℝ) / Real.sqrt (n : ℝ)) ≤
              gaussInt (((K' + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)) := by
            unfold gaussInt
            have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
              (a := (0 : ℝ)) (b := (K' : ℝ) / Real.sqrt (n : ℝ))
              (c := ((K' + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ))
              (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
            rw [← hadd]
            have hnn : 0 ≤ ∫ t in ((K' : ℝ) / Real.sqrt (n : ℝ))..(((K' + 1 : ℕ) : ℝ) / Real.sqrt (n : ℝ)),
                Real.exp (-AVal * t ^ 2) := by
              apply intervalIntegral.integral_nonneg
              · apply div_le_div_of_nonneg_right _ (le_of_lt hsn); exact_mod_cast Nat.le_succ K'
              · intro t _; exact le_of_lt (Real.exp_pos _)
            linarith
          linarith
  have hlim_x : Tendsto (fun n : ℕ => (Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) : ℝ) / Real.sqrt (n : ℝ))
      atTop (nhds (M : ℝ)) := by
    have hsn_top : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv0 : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsn_top
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ => (M : ℝ) - 1 / Real.sqrt (n : ℝ))
      (h := fun _ => (M : ℝ))
    · simpa using tendsto_const_nhds.sub hinv0
    · exact tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
      have hfl := Nat.sub_one_lt_floor ((M : ℝ) * Real.sqrt (n : ℝ))
      rw [le_div_iff₀ hsn]
      have hmul : ((M : ℝ) - 1 / Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) = (M : ℝ) * Real.sqrt (n : ℝ) - 1 := by
        field_simp [ne_of_gt hsn]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
      rw [div_le_iff₀ hsn]
      exact Nat.floor_le (by positivity)
  have hcont_g : Continuous gaussInt := by
    unfold gaussInt
    exact intervalIntegral.continuous_primitive (fun a b => hcont.intervalIntegrable a b) 0
  have hlim_g : Tendsto (fun n : ℕ => gaussInt ((Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) : ℝ) / Real.sqrt (n : ℝ)))
      atTop (nhds (gaussInt (M : ℝ))) := (hcont_g.tendsto (M : ℝ)).comp hlim_x
  have hinv0 : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hhi_lim : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ) +
      gaussInt ((Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) : ℝ) / Real.sqrt (n : ℝ)))
      atTop (nhds (gaussInt (M : ℝ))) := by
    simpa using hinv0.add hlim_g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_g hhi_lim
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hbound n hn).1)
    (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hbound n hn).2)

-- Uniform window estimate for Tterm n j on |j - alphaVal * n| ≤ M * √n + 2
lemma tendsto_window_unif (M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
      1 ≤ j ∧ j < n ∧
      |Tterm n j / ((c0Val / (n : ℝ)) * (dVal / 2) ^ n) -
        Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2)| ≤ ε := by
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hpi := Real.pi_pos
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
  have hc0pos := c0Val_pos
  have hdpos := dVal_pos
  -- 1. Continuity of Stirling ratio at √π:
  let fSt : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun v =>
    (v.1 * v.2.1) / (v.2.2.1 * v.2.2.2.1 * v.2.2.2.2.1 * v.2.2.2.2.2) * Real.pi
  let p0 : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
    (Real.sqrt Real.pi, Real.sqrt Real.pi, Real.sqrt Real.pi,
      Real.sqrt Real.pi, Real.sqrt Real.pi, Real.sqrt Real.pi)
  have hfSt_cont : ContinuousAt fSt p0 := by
    unfold fSt p0
    have hden : Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi ≠ 0 := by
      positivity
    fun_prop (disch := assumption)
  have hfSt_val : fSt p0 = 1 := by
    dsimp only [fSt, p0]
    have hsq := Real.sq_sqrt (le_of_lt hpi)
    have h2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := by
      calc _ = Real.sqrt Real.pi ^ 2 := by ring
        _ = Real.pi := hsq
    have h4 : Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi * Real.pi := by
      calc _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by ring
        _ = Real.pi * Real.pi := by rw [h2]
    rw [h4, h2]
    field_simp [ne_of_gt hpi]
  -- 2. Continuity of sqrt ratio at alphaVal:
  let gSq : ℝ → ℝ := fun x =>
    Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x))) /
      Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal)))
  have hgSq_cont : ContinuousAt gSq alphaVal := by
    unfold gSq
    have hden1 : alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal) ≠ 0 := by
      have : 0 < alphaVal := by linarith
      have : 0 < 4 - alphaVal := by linarith
      have : 0 < 2 - alphaVal := by linarith
      have : 0 < 1 - alphaVal := by linarith
      positivity
    have hden2 : Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal))) ≠ 0 := by
      have : 0 < alphaVal := by linarith
      have : 0 < 4 - alphaVal := by linarith
      have : 0 < 2 - alphaVal := by linarith
      have : 0 < 1 - alphaVal := by linarith
      positivity
    fun_prop (disch := assumption)
  have hgSq_val : gSq alphaVal = 1 := by
    unfold gSq
    have hden2 : Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal))) ≠ 0 := by
      have : 0 < alphaVal := by linarith
      have : 0 < 4 - alphaVal := by linarith
      have : 0 < 2 - alphaVal := by linarith
      have : 0 < 1 - alphaVal := by linarith
      positivity
    exact div_self hden2
  -- Pick η > 0 small enough that |a - 1| ≤ η ∧ |b - 1| ≤ η ∧ |c - 1| ≤ η → |a * b * c - 1| ≤ ε
  set η : ℝ := min (1 / 2) (ε / 10)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hprod_err : ∀ a b c : ℝ, |a - 1| ≤ η → |b - 1| ≤ η → |c - 1| ≤ η → |a * b * c - 1| ≤ ε := by
    intro a b c ha hb hc
    have hη1 : η ≤ 1 / 2 := min_le_left _ _
    have hη2 : η ≤ ε / 10 := min_le_right _ _
    have ha' := abs_le.1 ha
    have hb' := abs_le.1 hb
    have hc' := abs_le.1 hc
    have h1 : |a| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |b| ≤ 3 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hident : a * b * c - 1 = a * b * (c - 1) + a * (b - 1) + (a - 1) := by ring
    rw [hident]
    calc |a * b * (c - 1) + a * (b - 1) + (a - 1)|
        ≤ |a * b * (c - 1) + a * (b - 1)| + |a - 1| := abs_add_le _ _
      _ ≤ |a * b * (c - 1)| + |a * (b - 1)| + |a - 1| := by linarith [abs_add_le (a * b * (c - 1)) (a * (b - 1))]
      _ = |a| * |b| * |c - 1| + |a| * |b - 1| + |a - 1| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ (3 / 2) * (3 / 2) * η + (3 / 2) * η + η := by
          have : |a| * |b| ≤ (3 / 2) * (3 / 2) := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
          have t1 : |a| * |b| * |c - 1| ≤ (3 / 2) * (3 / 2) * η :=
            mul_le_mul this hc (abs_nonneg _) (by norm_num)
          have t2 : |a| * |b - 1| ≤ (3 / 2) * η :=
            mul_le_mul h1 hb (abs_nonneg _) (by norm_num)
          linarith
      _ ≤ ε := by linarith
  -- Extract δ1 for fSt, δ2 for gSq, δ3 for exp near 0:
  rcases Metric.continuousAt_iff.1 hfSt_cont η hη with ⟨δ1, hδ1, hfSt_δ⟩
  rcases Metric.continuousAt_iff.1 hgSq_cont η hη with ⟨δ2, hδ2, hgSq_δ⟩
  rcases Metric.continuousAt_iff.1 (Real.continuous_exp.continuousAt (x := 0)) η hη with ⟨δ3, hδ3, hexp_δ⟩
  -- Extract N1 for stirlingSeq within δ1 of √π:
  have hst_ev := (Metric.tendsto_atTop.1 Stirling.tendsto_stirlingSeq_sqrt_pi) δ1 hδ1
  rcases hst_ev with ⟨N1, hN1⟩
  -- For sufficiently large n:
  --   (M * √n + 2) / n < min (1/10) δ2
  --   25 * ((M : ℝ) + 2)^3 / √n < δ3
  --   n ≥ 10 * N1 + 100
  have hlim1 : Tendsto (fun n : ℕ => ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
    have hsn : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomb : Tendsto (fun n : ℕ => (M : ℝ) * (1 / Real.sqrt (n : ℝ)) + (2 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hsn).add hinv
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
    have hsnpos : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hnpos)
    field_simp [ne_of_gt hnpos, hsnpos]
    nlinarith [hsq]
  have hlim2 : Tendsto (fun n : ℕ => 25 * ((M : ℝ) + 2) ^ 3 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hev1 : ∀ᶠ n : ℕ in atTop, ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) < min (1 / 10) δ2 :=
    (hlim1.eventually (gt_mem_nhds (lt_min (by norm_num) hδ2)))
  have hev2 : ∀ᶠ n : ℕ in atTop, 25 * ((M : ℝ) + 2) ^ 3 / Real.sqrt (n : ℝ) < δ3 :=
    hlim2.eventually (gt_mem_nhds hδ3)
  filter_upwards [eventually_ge_atTop (10 * N1 + 100), hev1, hev2] with n hn h1 h2 j hj
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  set x : ℝ := (j : ℝ) / (n : ℝ) with hx_def
  have hxa : |x - alphaVal| ≤ ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) := by
    rw [hx_def, show (j : ℝ) / (n : ℝ) - alphaVal = ((j : ℝ) - alphaVal * (n : ℝ)) / (n : ℝ) by
      field_simp [ne_of_gt hnpos]]
    rw [abs_div, abs_of_pos hnpos]
    exact div_le_div_of_nonneg_right hj (le_of_lt hnpos)
  have hxa_lt10 : |x - alphaVal| < 1 / 10 := lt_of_le_of_lt hxa (lt_of_lt_of_le h1 (min_le_left _ _))
  have hxa_ltδ2 : |x - alphaVal| < δ2 := lt_of_le_of_lt hxa (lt_of_lt_of_le h1 (min_le_right _ _))
  have hx_lo : (6 / 10 : ℝ) ≤ x := by linarith [(abs_le.1 (le_of_lt hxa_lt10)).1]
  have hx_hi : x ≤ 85 / 100 := by linarith [(abs_le.1 (le_of_lt hxa_lt10)).2]
  have hj_lo : (6 / 10 : ℝ) * n ≤ j := by
    have := (le_div_iff₀ hnpos).1 hx_lo; linarith
  have hj_hi : (j : ℝ) ≤ (85 / 100 : ℝ) * n := by
    have := (div_le_iff₀ hnpos).1 hx_hi; linarith
  have hj1 : 1 ≤ j := by
    have : (1 : ℝ) ≤ j := by linarith [show (100 : ℝ) ≤ n by exact_mod_cast (show 100 ≤ n by omega)]
    exact_mod_cast this
  have hjn : j < n := by
    have : (j : ℝ) < n := by linarith
    exact_mod_cast this
  refine ⟨hj1, hjn, ?_⟩
  -- Rewrite Tterm n j / ((c0Val / n) * (dVal / 2)^n) using Tterm_stirling!
  have hst := Tterm_stirling n j hj1 hjn
  have hd_exp : (dVal / 2) ^ n = Real.exp ((n : ℝ) * H alphaVal) := by
    rw [← exp_H_alpha, ← Real.exp_nat_mul]
  let P1 : ℝ := fSt (Stirling.stirlingSeq (4 * n), Stirling.stirlingSeq (2 * n - j),
    Stirling.stirlingSeq j, Stirling.stirlingSeq (4 * n - j),
    Stirling.stirlingSeq n, Stirling.stirlingSeq (n - j))
  let P2 : ℝ := gSq x
  let err : ℝ := (n : ℝ) * (H x - H alphaVal + AVal * (x - alphaVal) ^ 2)
  have hdecomp : Tterm n j / ((c0Val / (n : ℝ)) * (dVal / 2) ^ n) =
      P1 * P2 * Real.exp err * Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) := by
    rw [hst, hd_exp]
    have hexp_split : Real.exp ((n : ℝ) * H x) / Real.exp ((n : ℝ) * H alphaVal) =
        Real.exp err * Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) := by
      rw [← Real.exp_sub, ← Real.exp_add]
      congr 1
      have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
      have ht : (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) * (x - alphaVal) ^ 2 := by
        rw [div_pow, hsqn, hx_def]
        field_simp [ne_of_gt hnpos]
      rw [ht]
      dsimp only [err]
      ring
    have hexp_ne : Real.exp ((n : ℝ) * H alphaVal) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have h4a_pos : 0 < 4 - alphaVal := by linarith
    have h2a_pos : 0 < 2 - alphaVal := by linarith
    have h1a_pos : 0 < 1 - alphaVal := by linarith
    have hsq_a_ne : Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal))) ≠ 0 := by
      positivity
    dsimp only [P1, P2, fSt, gSq]
    unfold c0Val
    rw [← hx_def]
    have hrearr :
        Stirling.stirlingSeq (4 * n) * Stirling.stirlingSeq (2 * n - j) /
            (Stirling.stirlingSeq j * Stirling.stirlingSeq (4 * n - j) *
              Stirling.stirlingSeq n * Stirling.stirlingSeq (n - j)) *
          (1 / (2 * (n : ℝ))) *
          Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x))) *
          Real.exp ((n : ℝ) * H x) /
        (1 / (2 * Real.pi) * Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal))) /
          (n : ℝ) * Real.exp ((n : ℝ) * H alphaVal)) =
        (Stirling.stirlingSeq (4 * n) * Stirling.stirlingSeq (2 * n - j) /
            (Stirling.stirlingSeq j * Stirling.stirlingSeq (4 * n - j) *
              Stirling.stirlingSeq n * Stirling.stirlingSeq (n - j)) * Real.pi) *
        (Real.sqrt (4 / (x * (4 - x) * (2 - x) * (1 - x))) /
          Real.sqrt (4 / (alphaVal * (4 - alphaVal) * (2 - alphaVal) * (1 - alphaVal)))) *
        (Real.exp ((n : ℝ) * H x) / Real.exp ((n : ℝ) * H alphaVal)) := by
      field_simp [ne_of_gt hnpos, ne_of_gt hpi, hsq_a_ne, hexp_ne]
    rw [hrearr, hexp_split]
    ring
  rw [hdecomp]
  -- Bound |P1 - 1| ≤ η, |P2 - 1| ≤ η, |exp err - 1| ≤ η:
  have hP1 : |P1 - 1| ≤ η := by
    rw [← hfSt_val]
    have hge : ∀ k : ℕ, N1 ≤ k → dist (Stirling.stirlingSeq k) (Real.sqrt Real.pi) < δ1 := hN1
    have hN1R : (N1 : ℝ) * 10 ≤ n := by exact_mod_cast (show N1 * 10 ≤ n by omega)
    have hj_ge : N1 ≤ j := by
      have : (N1 : ℝ) ≤ j := by linarith
      exact_mod_cast this
    have hnj_ge : N1 ≤ n - j := by
      have : (N1 : ℝ) ≤ (n - j : ℕ) := by rw [Nat.cast_sub (by omega)]; linarith
      exact_mod_cast this
    have hdist : dist (Stirling.stirlingSeq (4 * n), Stirling.stirlingSeq (2 * n - j),
        Stirling.stirlingSeq j, Stirling.stirlingSeq (4 * n - j),
        Stirling.stirlingSeq n, Stirling.stirlingSeq (n - j)) p0 < δ1 := by
      simp only [p0, Prod.dist_eq, max_lt_iff]
      refine ⟨hge (4 * n) (by omega), hge (2 * n - j) (by omega),
              hge j hj_ge, hge (4 * n - j) (by omega), hge n (by omega), hge (n - j) hnj_ge⟩
    exact le_of_lt (by simpa [Real.dist_eq] using hfSt_δ hdist)
  have hP2 : |P2 - 1| ≤ η := by
    rw [← hgSq_val]
    exact le_of_lt (by simpa [Real.dist_eq] using hgSq_δ (by simpa [Real.dist_eq] using hxa_ltδ2))
  have hP3 : |Real.exp err - 1| ≤ η := by
    have herr_lt : |err| < δ3 := by
      dsimp only [err]
      rw [abs_mul, abs_of_pos hnpos]
      have htay := H_taylor_bound hx_lo hx_hi
      have h1sn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hnpos)]
        exact_mod_cast (show 1 ≤ n by omega)
      have hxa_le : |x - alphaVal| ≤ ((M : ℝ) + 2) / Real.sqrt (n : ℝ) := by
        calc |x - alphaVal| ≤ ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) := hxa
          _ ≤ ((M : ℝ) * Real.sqrt (n : ℝ) + 2 * Real.sqrt (n : ℝ)) / (n : ℝ) := by
              apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hnpos)
          _ = ((M : ℝ) + 2) / Real.sqrt (n : ℝ) := by
              have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
              rw [div_eq_div_iff (ne_of_gt hnpos) (ne_of_gt hsnpos)]
              linear_combination ((M : ℝ) + 2) * hsq
      have hcube : |x - alphaVal| ^ 3 ≤ (((M : ℝ) + 2) / Real.sqrt (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hxa_le 3
      calc (n : ℝ) * |H x - H alphaVal + AVal * (x - alphaVal) ^ 2|
          ≤ (n : ℝ) * (25 * |x - alphaVal| ^ 3) := mul_le_mul_of_nonneg_left htay (le_of_lt hnpos)
        _ ≤ (n : ℝ) * (25 * (((M : ℝ) + 2) / Real.sqrt (n : ℝ)) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (by norm_num)) (le_of_lt hnpos)
        _ = 25 * ((M : ℝ) + 2) ^ 3 / Real.sqrt (n : ℝ) := by
            have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
            rw [div_pow, show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) by ring, hsq]
            field_simp [ne_of_gt hnpos, ne_of_gt hsnpos]
        _ < δ3 := h2
    have := hexp_δ (by simpa [Real.dist_eq] using herr_lt)
    simpa [Real.dist_eq] using le_of_lt this
  have hexp_le1 : Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) ≤ 1 := by
    have ⟨hA1, _⟩ := AVal_bounds
    apply Real.exp_le_one_iff.2
    have hsq := sq_nonneg (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsq
  have hfac_out :
      P1 * P2 * Real.exp err * Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) -
        Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) =
      (P1 * P2 * Real.exp err - 1) * Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) := by
    ring
  rw [hfac_out, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |P1 * P2 * Real.exp err - 1| * Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2)
      ≤ |P1 * P2 * Real.exp err - 1| * 1 := mul_le_mul_of_nonneg_left hexp_le1 (abs_nonneg _)
    _ ≤ ε := by simpa using hprod_err P1 P2 (Real.exp err) hP1 hP2 hP3

-- Shifted terms Tterm_ab and their limit ratio R_ab
def Tterm_ab (a b n j : ℕ) : ℝ :=
  (Nat.choose (4 * n - 2 * a) j : ℝ) * (Nat.choose (2 * n - a - j - 1) (n - b - 1) : ℝ)

noncomputable def R_ab (a b : ℕ) : ℝ :=
  ((4 - alphaVal) / 4) ^ (2 * a) * (1 - alphaVal) ^ a / ((1 - alphaVal) ^ b * (2 - alphaVal) ^ a)

lemma R_ab_pos (a b : ℕ) : 0 < R_ab a b := by
  unfold R_ab
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have h1 : 0 < 4 - alphaVal := by linarith
  have h2 : 0 < 1 - alphaVal := by linarith
  have h3 : 0 < 2 - alphaVal := by linarith
  positivity

lemma Tterm_ab_nonneg (a b n j : ℕ) : 0 ≤ Tterm_ab a b n j := by
  unfold Tterm_ab; positivity

lemma choose_pred_div (m j : ℕ) (hjm : j ≤ m) :
    (Nat.choose m j : ℝ) * ((m + 1 : ℕ) : ℝ) = (Nat.choose (m + 1) j : ℝ) * ((m + 1 - j : ℕ) : ℝ) := by
  have hN : (m + 1) * Nat.choose m j = (m + 1 - j) * Nat.choose (m + 1) j := by
    have h1 : ∀ a b, (a + 1) * Nat.choose a b = (b + 1) * Nat.choose (a + 1) (b + 1) := by
      intro a; induction a with
      | zero => intro b; cases b <;> simp [Nat.choose_eq_zero_of_lt]
      | succ a iha =>
          intro b; cases b with
          | zero => simp
          | succ b =>
              rw [Nat.choose_succ_succ (a + 1) (b + 1), mul_add]
              have := iha b; have := iha (b + 1)
              rw [Nat.choose_succ_succ a b] at *
              simp only [Nat.succ_eq_add_one] at *; linarith
    have := h1 m (m - j)
    rw [Nat.choose_symm hjm] at this
    have hsym2 : Nat.choose (m + 1) (m - j + 1) = Nat.choose (m + 1) j := by
      have := Nat.choose_symm (show j ≤ m + 1 by omega)
      rw [show m + 1 - j = m - j + 1 by omega] at this
      exact this
    rw [hsym2, show m - j + 1 = m + 1 - j by omega] at this
    exact this
  have hR : ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) = ((m + 1 - j : ℕ) : ℝ) * (Nat.choose (m + 1) j : ℝ) := by
    exact_mod_cast hN
  linarith

lemma choose_right_pred_div (m k : ℕ) (_hkm : k < m) :
    (Nat.choose m k : ℝ) * ((m - k : ℕ) : ℝ) = (Nat.choose m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
  have hN := Nat.choose_succ_right_eq m k
  have hR : (Nat.choose m (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (Nat.choose m k : ℝ) * ((m - k : ℕ) : ℝ) := by
    exact_mod_cast hN
  exact hR.symm

-- Uniform convergence of Tterm_ab a b n j / Tterm n j → R_ab a b on the window!
lemma tendsto_Tterm_ab_ratio (a b M : ℕ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
      |Tterm_ab a b n j / Tterm n j - R_ab a b| ≤ ε := by
  -- Express Tterm_ab a b n j / Tterm n j explicitly as a finite product of 2a + a + b linear ratios!
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hlim_x : Tendsto (fun n : ℕ => ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
    have hsn : Tendsto (fun n : ℕ => 1 / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinv : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcomb : Tendsto (fun n : ℕ => (M : ℝ) * (1 / Real.sqrt (n : ℝ)) + (2 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hsn).add hinv
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
    field_simp [ne_of_gt hnpos, ne_of_gt (Real.sqrt_pos.2 hnpos)]
    nlinarith [hsq]
  -- Helper: if for every ε' > 0 eventually uniformly |f n j - L1| ≤ ε' and |g n j - L2| ≤ ε',
  -- then same for f * g → L1 * L2!
  have hmul_unif : ∀ (f g : ℕ → ℕ → ℝ) (L1 L2 : ℝ),
      (∀ ε' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 → |f n j - L1| ≤ ε') →
      (∀ ε' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 → |g n j - L2| ≤ ε') →
      ∀ ε' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 → |f n j * g n j - L1 * L2| ≤ ε' := by
    intro f g L1 L2 hf hg ε' hε'
    set δ := min 1 (ε' / (|L1| + |L2| + 2))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε' (by positivity))
    filter_upwards [hf δ hδ, hg δ hδ] with n hfn hgn j hj
    have h1 := hfn j hj
    have h2 := hgn j hj
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ ε' / (|L1| + |L2| + 2) := min_le_right _ _
    have hfg : f n j * g n j - L1 * L2 = (f n j - L1) * (g n j - L2) + L1 * (g n j - L2) + (f n j - L1) * L2 := by ring
    rw [hfg]
    calc |(f n j - L1) * (g n j - L2) + L1 * (g n j - L2) + (f n j - L1) * L2|
        ≤ |(f n j - L1) * (g n j - L2) + L1 * (g n j - L2)| + |(f n j - L1) * L2| := abs_add_le _ _
      _ ≤ |(f n j - L1) * (g n j - L2)| + |L1 * (g n j - L2)| + |(f n j - L1) * L2| := by
          linarith [abs_add_le ((f n j - L1) * (g n j - L2)) (L1 * (g n j - L2))]
      _ = |f n j - L1| * |g n j - L2| + |L1| * |g n j - L2| + |f n j - L1| * |L2| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ δ * 1 + |L1| * δ + δ * |L2| := by
          have t1 : |f n j - L1| * |g n j - L2| ≤ δ * 1 := mul_le_mul h1 (le_trans h2 hδ1) (abs_nonneg _) (le_of_lt hδ)
          have t2 : |L1| * |g n j - L2| ≤ |L1| * δ := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
          have t3 : |f n j - L1| * |L2| ≤ δ * |L2| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          linarith
      _ = δ * (|L1| + |L2| + 1) := by ring
      _ ≤ (ε' / (|L1| + |L2| + 2)) * (|L1| + |L2| + 2) := by
          apply mul_le_mul hδ2 (by linarith) (by positivity) (by positivity)
      _ = ε' := div_mul_cancel₀ ε' (by positivity)
  -- Helper for linear ratio ((p * n - q * j - c1) / (r * n - s * j - c2)) → (p - q * α) / (r - s * α):
  have hlin_unif : ∀ (p q r s : ℝ) (c1 c2 : ℝ), r - s * alphaVal ≠ 0 →
      ∀ ε' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
        |(p * (n : ℝ) - q * (j : ℝ) - c1) / (r * (n : ℝ) - s * (j : ℝ) - c2) -
          (p - q * alphaVal) / (r - s * alphaVal)| ≤ ε' := by
    intro p q r s c1 c2 hden ε' hε'
    let F : ℝ × ℝ → ℝ := fun v => (p - q * v.1 - c1 * v.2) / (r - s * v.1 - c2 * v.2)
    have hcont : ContinuousAt F (alphaVal, 0) := by
      unfold F
      have hne : r - s * alphaVal - c2 * 0 ≠ 0 := by simpa using hden
      fun_prop (disch := assumption)
    rcases Metric.continuousAt_iff.1 hcont ε' hε' with ⟨δ, hδ, hF⟩
    have hev1 : ∀ᶠ n : ℕ in atTop, ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) < δ :=
      hlim_x.eventually (gt_mem_nhds hδ)
    have hev2 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < δ :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hδ)
    filter_upwards [eventually_ge_atTop 1, hev1, hev2] with n hn h1 h2 j hj
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hdist : dist ((j : ℝ) / (n : ℝ), (1 : ℝ) / (n : ℝ)) (alphaVal, (0 : ℝ)) < δ := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
      constructor
      · have : |(j : ℝ) / (n : ℝ) - alphaVal| ≤ ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) := by
          rw [show (j : ℝ) / (n : ℝ) - alphaVal = ((j : ℝ) - alphaVal * (n : ℝ)) / (n : ℝ) by
            field_simp [ne_of_gt hnpos], abs_div, abs_of_pos hnpos]
          exact div_le_div_of_nonneg_right hj (le_of_lt hnpos)
        exact lt_of_le_of_lt this h1
      · rwa [abs_of_pos (by positivity)]
    have hval := hF hdist
    simp only [Real.dist_eq, F, mul_zero, sub_zero] at hval
    have heq : (p * (n : ℝ) - q * (j : ℝ) - c1) / (r * (n : ℝ) - s * (j : ℝ) - c2) =
        (p - q * ((j : ℝ) / (n : ℝ)) - c1 * (1 / (n : ℝ))) /
        (r - s * ((j : ℝ) / (n : ℝ)) - c2 * (1 / (n : ℝ))) := by
      field_simp [ne_of_gt hnpos]
    rw [heq]
    exact le_of_lt hval
  -- Prove by induction on a and b!
  -- First prove for ALL a, b simultaneously by showing step a → a+1 and step b → b+1:
  have hmain : ∀ (a b : ℕ) (ε' : ℝ), 0 < ε' →
      ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
        |Tterm_ab a b n j / Tterm n j - R_ab a b| ≤ ε' := by
    intro a
    induction a with
    | zero =>
        intro b
        induction b with
        | zero =>
            intro ε' hε'
            filter_upwards [tendsto_window_unif M hM 1 (by norm_num)] with n hn j hj
            have ⟨hj1, hjn, _⟩ := hn j hj
            have hTpos : 0 < Tterm n j := by
              unfold Tterm
              have h1 : 0 < Nat.choose (4 * n) j := Nat.choose_pos (by omega)
              have h2 : 0 < Nat.choose (2 * n - j - 1) (n - 1) := Nat.choose_pos (by omega)
              positivity
            have heq : Tterm_ab 0 0 n j = Tterm n j := by simp [Tterm_ab, Tterm]
            have hR : R_ab 0 0 = 1 := by simp [R_ab]
            rw [heq, div_self (ne_of_gt hTpos), hR, sub_self, abs_zero]
            exact le_of_lt hε'
        | succ b ihb =>
            intro ε' hε'
            have hstep_lim : ∀ ε'' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
                |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
                |(1 * (n : ℝ) - 0 * (j : ℝ) - ((b + 1 : ℕ) : ℝ)) / (1 * (n : ℝ) - 1 * (j : ℝ) - (-((b + 1 : ℕ) : ℝ))) -
                  (1 - 0 * alphaVal) / (1 - 1 * alphaVal)| ≤ ε'' :=
              fun ε'' hε'' => hlin_unif 1 0 1 1 ((b + 1 : ℕ) : ℝ) (-((b + 1 : ℕ) : ℝ)) (by linarith) ε'' hε''
            have hprod := hmul_unif (fun n j => Tterm_ab 0 b n j / Tterm n j)
              (fun n j => (1 * (n : ℝ) - 0 * (j : ℝ) - ((b + 1 : ℕ) : ℝ)) / (1 * (n : ℝ) - 1 * (j : ℝ) - (-((b + 1 : ℕ) : ℝ))))
              (R_ab 0 b) ((1 - 0 * alphaVal) / (1 - 1 * alphaVal)) ihb hstep_lim ε' hε'
            have hR_eq : R_ab 0 b * ((1 - 0 * alphaVal) / (1 - 1 * alphaVal)) = R_ab 0 (b + 1) := by
              unfold R_ab; rw [pow_succ]; field_simp [show 1 - alphaVal ≠ 0 by linarith]; ring
            filter_upwards [hprod, eventually_ge_atTop (10 * b + 100),
              hlim_x.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with n hpr hn hx10 j hj
            have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
            have hj_hi : (j : ℝ) ≤ (85 / 100 : ℝ) * n := by
              have hxa : |(j : ℝ) / (n : ℝ) - alphaVal| < 1 / 10 := by
                have : |(j : ℝ) / (n : ℝ) - alphaVal| ≤ ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) := by
                  rw [show (j : ℝ) / (n : ℝ) - alphaVal = ((j : ℝ) - alphaVal * (n : ℝ)) / (n : ℝ) by
                    field_simp [ne_of_gt hnpos], abs_div, abs_of_pos hnpos]
                  exact div_le_div_of_nonneg_right hj (le_of_lt hnpos)
                exact lt_of_le_of_lt this hx10
              have := (div_le_iff₀ hnpos).1 (show (j : ℝ) / (n : ℝ) ≤ 85 / 100 by linarith [(abs_le.1 (le_of_lt hxa)).2])
              linarith
            have hjn_gap : j + 10 ≤ n := by
              have : (j : ℝ) + 10 ≤ n := by
                have : (100 : ℝ) ≤ n := by exact_mod_cast (show 100 ≤ n by omega)
                linarith
              exact_mod_cast this
            have hstep_eq : Tterm_ab 0 (b + 1) n j / Tterm n j =
                (Tterm_ab 0 b n j / Tterm n j) *
                ((1 * (n : ℝ) - 0 * (j : ℝ) - ((b + 1 : ℕ) : ℝ)) / (1 * (n : ℝ) - 1 * (j : ℝ) - (-((b + 1 : ℕ) : ℝ)))) := by
              unfold Tterm_ab
              simp only [Nat.mul_zero, Nat.sub_zero]
              have hc := choose_right_pred_div (2 * n - j - 1) (n - b - 2) (by omega)
              rw [show n - b - 2 + 1 = n - b - 1 by omega,
                  show 2 * n - j - 1 - (n - b - 2) = n + b + 1 - j by omega] at hc
              have hsub1 : n - (b + 1) - 1 = n - b - 2 := by omega
              have hden_ne : 1 * (n : ℝ) - 1 * (j : ℝ) - -((b + 1 : ℕ) : ℝ) ≠ 0 := by
                have : (j : ℝ) < n := by exact_mod_cast (show j < n by omega)
                have : (0 : ℝ) ≤ ((b + 1 : ℕ) : ℝ) := by positivity
                linarith
              have hcast_num : ((n - b - 1 : ℕ) : ℝ) = 1 * (n : ℝ) - 0 * (j : ℝ) - ((b + 1 : ℕ) : ℝ) := by
                have : n - b - 1 = n - (b + 1) := by omega
                rw [this, Nat.cast_sub (by omega : b + 1 ≤ n)]; ring
              have hcast_den : ((n + b + 1 - j : ℕ) : ℝ) = 1 * (n : ℝ) - 1 * (j : ℝ) - -((b + 1 : ℕ) : ℝ) := by
                rw [Nat.cast_sub (by omega : j ≤ n + b + 1)]; push_cast; ring
              rw [hsub1]
              rw [hcast_num, hcast_den] at hc
              have hdiv : (Nat.choose (2 * n - j - 1) (n - b - 2) : ℝ) =
                  (Nat.choose (2 * n - j - 1) (n - b - 1) : ℝ) *
                  ((1 * (n : ℝ) - 0 * (j : ℝ) - ((b + 1 : ℕ) : ℝ)) / (1 * (n : ℝ) - 1 * (j : ℝ) - -((b + 1 : ℕ) : ℝ))) := by
                rw [mul_div_assoc', eq_div_iff hden_ne]; exact hc
              rw [hdiv]; ring
            rw [hstep_eq, ← hR_eq]
            exact hpr j hj
    | succ a iha =>
        intro b ε' hε'
        -- Tterm_ab (a+1) b n j / Tterm_ab a b n j = f1 * f2 * f3 where:
        --   f1 = (4n - 2a - j) / (4n - 2a) → (4 - α) / 4
        --   f2 = (4n - 2a - 1 - j) / (4n - 2a - 1) → (4 - α) / 4
        --   f3 = (n - a + b - j) / (2n - a - j - 1) → (1 - α) / (2 - α)
        let f1 : ℕ → ℕ → ℝ := fun n j => (4 * (n : ℝ) - 1 * (j : ℝ) - ((2 * a : ℕ) : ℝ)) / (4 * (n : ℝ) - 0 * (j : ℝ) - ((2 * a : ℕ) : ℝ))
        let f2 : ℕ → ℕ → ℝ := fun n j => (4 * (n : ℝ) - 1 * (j : ℝ) - ((2 * a + 1 : ℕ) : ℝ)) / (4 * (n : ℝ) - 0 * (j : ℝ) - ((2 * a + 1 : ℕ) : ℝ))
        let f3 : ℕ → ℕ → ℝ := fun n j => (1 * (n : ℝ) - 1 * (j : ℝ) - ((a : ℝ) - (b : ℝ))) / (2 * (n : ℝ) - 1 * (j : ℝ) - ((a + 1 : ℕ) : ℝ))
        have hf1 : ∀ ε'' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
            |f1 n j - (4 - 1 * alphaVal) / (4 - 0 * alphaVal)| ≤ ε'' :=
          fun ε'' hε'' => hlin_unif 4 1 4 0 ((2 * a : ℕ) : ℝ) ((2 * a : ℕ) : ℝ) (by norm_num) ε'' hε''
        have hf2 : ∀ ε'' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
            |f2 n j - (4 - 1 * alphaVal) / (4 - 0 * alphaVal)| ≤ ε'' :=
          fun ε'' hε'' => hlin_unif 4 1 4 0 ((2 * a + 1 : ℕ) : ℝ) ((2 * a + 1 : ℕ) : ℝ) (by norm_num) ε'' hε''
        have hf3 : ∀ ε'' > 0, ∀ᶠ n : ℕ in atTop, ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
            |f3 n j - (1 - 1 * alphaVal) / (2 - 1 * alphaVal)| ≤ ε'' :=
          fun ε'' hε'' => hlin_unif 1 1 2 1 ((a : ℝ) - (b : ℝ)) ((a + 1 : ℕ) : ℝ) (by linarith) ε'' hε''
        have hp1 := hmul_unif (fun n j => Tterm_ab a b n j / Tterm n j) f1
          (R_ab a b) ((4 - 1 * alphaVal) / (4 - 0 * alphaVal)) (iha b) hf1
        have hp2 := hmul_unif (fun n j => (Tterm_ab a b n j / Tterm n j) * f1 n j) f2
          (R_ab a b * ((4 - 1 * alphaVal) / (4 - 0 * alphaVal))) ((4 - 1 * alphaVal) / (4 - 0 * alphaVal)) hp1 hf2
        have hp3 := hmul_unif (fun n j => (Tterm_ab a b n j / Tterm n j) * f1 n j * f2 n j) f3
          (R_ab a b * ((4 - 1 * alphaVal) / (4 - 0 * alphaVal)) * ((4 - 1 * alphaVal) / (4 - 0 * alphaVal)))
          ((1 - 1 * alphaVal) / (2 - 1 * alphaVal)) hp2 hf3 ε' hε'
        have hR_eq : R_ab a b * ((4 - 1 * alphaVal) / (4 - 0 * alphaVal)) *
            ((4 - 1 * alphaVal) / (4 - 0 * alphaVal)) * ((1 - 1 * alphaVal) / (2 - 1 * alphaVal)) =
            R_ab (a + 1) b := by
          unfold R_ab
          rw [show 2 * (a + 1) = 2 * a + 2 by omega, pow_add, pow_succ, pow_succ]
          have h1a : 1 - alphaVal ≠ 0 := by linarith
          have h2a : 2 - alphaVal ≠ 0 := by linarith
          field_simp [h1a, h2a]; ring
        filter_upwards [hp3, eventually_ge_atTop (100 * a + 100 * b + 100),
          hlim_x.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with n hpr hn hx10 j hj
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hj_hi : (j : ℝ) ≤ (85 / 100 : ℝ) * n := by
          have hxa : |(j : ℝ) / (n : ℝ) - alphaVal| < 1 / 10 := by
            have : |(j : ℝ) / (n : ℝ) - alphaVal| ≤ ((M : ℝ) * Real.sqrt (n : ℝ) + 2) / (n : ℝ) := by
              rw [show (j : ℝ) / (n : ℝ) - alphaVal = ((j : ℝ) - alphaVal * (n : ℝ)) / (n : ℝ) by
                field_simp [ne_of_gt hnpos], abs_div, abs_of_pos hnpos]
              exact div_le_div_of_nonneg_right hj (le_of_lt hnpos)
            exact lt_of_le_of_lt this hx10
          have := (div_le_iff₀ hnpos).1 (show (j : ℝ) / (n : ℝ) ≤ 85 / 100 by linarith [(abs_le.1 (le_of_lt hxa)).2])
          linarith
        have hjn_gap : j + 10 * a + 10 ≤ n := by
          have h1 : (100 * a + 100 * b + 100 : ℝ) ≤ n := by exact_mod_cast hn
          have : (j : ℝ) + 10 * (a : ℝ) + 10 ≤ n := by linarith
          exact_mod_cast this
        have hstep_eq : Tterm_ab (a + 1) b n j / Tterm n j =
            (Tterm_ab a b n j / Tterm n j) * f1 n j * f2 n j * f3 n j := by
          unfold Tterm_ab
          have hch1 := choose_pred_div (4 * n - 2 * a - 1) j (by omega)
          rw [show 4 * n - 2 * a - 1 + 1 = 4 * n - 2 * a by omega] at hch1
          have hch2 := choose_pred_div (4 * n - 2 * a - 2) j (by omega)
          rw [show 4 * n - 2 * a - 2 + 1 = 4 * n - 2 * a - 1 by omega] at hch2
          have hch3 := choose_pred_div (2 * n - a - j - 2) (n - b - 1) (by omega)
          rw [show 2 * n - a - j - 2 + 1 = 2 * n - a - j - 1 by omega] at hch3
          have hsub1 : 4 * n - 2 * (a + 1) = 4 * n - 2 * a - 2 := by omega
          have hsub2 : 2 * n - (a + 1) - j - 1 = 2 * n - a - j - 2 := by omega
          rw [hsub1, hsub2]
          have hd1 : 4 * (n : ℝ) - 0 * (j : ℝ) - ((2 * a : ℕ) : ℝ) ≠ 0 := by
            have : ((2 * a : ℕ) : ℝ) < 4 * (n : ℝ) := by exact_mod_cast (show 2 * a < 4 * n by omega)
            linarith
          have hd2 : 4 * (n : ℝ) - 0 * (j : ℝ) - ((2 * a + 1 : ℕ) : ℝ) ≠ 0 := by
            have : ((2 * a + 1 : ℕ) : ℝ) < 4 * (n : ℝ) := by exact_mod_cast (show 2 * a + 1 < 4 * n by omega)
            linarith
          have hd3 : 2 * (n : ℝ) - 1 * (j : ℝ) - ((a + 1 : ℕ) : ℝ) ≠ 0 := by
            have : (j + a + 1 : ℝ) < 2 * n := by exact_mod_cast (show j + a + 1 < 2 * n by omega)
            push_cast at this ⊢; linarith
          have hc1_l : ((4 * n - 2 * a : ℕ) : ℝ) = 4 * (n : ℝ) - 0 * (j : ℝ) - ((2 * a : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 * a ≤ 4 * n)]; push_cast; ring
          have hc1_r : ((4 * n - 2 * a - j : ℕ) : ℝ) = 4 * (n : ℝ) - 1 * (j : ℝ) - ((2 * a : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : j ≤ 4 * n - 2 * a), Nat.cast_sub (by omega : 2 * a ≤ 4 * n)]; push_cast; ring
          have hc2_l : ((4 * n - 2 * a - 1 : ℕ) : ℝ) = 4 * (n : ℝ) - 0 * (j : ℝ) - ((2 * a + 1 : ℕ) : ℝ) := by
            rw [show 4 * n - 2 * a - 1 = 4 * n - (2 * a + 1) by omega, Nat.cast_sub (by omega)]; push_cast; ring
          have hc2_r : ((4 * n - 2 * a - 1 - j : ℕ) : ℝ) = 4 * (n : ℝ) - 1 * (j : ℝ) - ((2 * a + 1 : ℕ) : ℝ) := by
            rw [show 4 * n - 2 * a - 1 - j = 4 * n - (2 * a + 1) - j by omega,
                Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hc3_l : ((2 * n - a - j - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 * (j : ℝ) - ((a + 1 : ℕ) : ℝ) := by
            rw [show 2 * n - a - j - 1 = 2 * n - j - (a + 1) by omega,
                Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          have hc3_r : ((2 * n - a - j - 1 - (n - b - 1) : ℕ) : ℝ) = 1 * (n : ℝ) - 1 * (j : ℝ) - ((a : ℝ) - (b : ℝ)) := by
            rw [show 2 * n - a - j - 1 - (n - b - 1) = n + b - a - j by omega,
                Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
          rw [hc1_l, hc1_r] at hch1
          rw [hc2_l, hc2_r] at hch2
          rw [hc3_l, hc3_r] at hch3
          have he1 : (Nat.choose (4 * n - 2 * a - 1) j : ℝ) = (Nat.choose (4 * n - 2 * a) j : ℝ) * f1 n j := by
            dsimp only [f1]; rw [mul_div_assoc', eq_div_iff hd1]; exact hch1
          have he2 : (Nat.choose (4 * n - 2 * a - 2) j : ℝ) = (Nat.choose (4 * n - 2 * a - 1) j : ℝ) * f2 n j := by
            dsimp only [f2]; rw [mul_div_assoc', eq_div_iff hd2]; exact hch2
          have he3 : (Nat.choose (2 * n - a - j - 2) (n - b - 1) : ℝ) =
              (Nat.choose (2 * n - a - j - 1) (n - b - 1) : ℝ) * f3 n j := by
            dsimp only [f3]; rw [mul_div_assoc', eq_div_iff hd3]; exact hch3
          rw [he2, he1, he3]; ring
        rw [hstep_eq, ← hR_eq]
        exact hpr j hj
  exact hmain a b ε hε

-- Log-concavity & geometric tail bounds for Tterm_ab!
lemma ratio_right_quad {x : ℝ} (hx1 : alphaVal ≤ x) (hx2 : x ≤ 85 / 100) :
    (4 - x) * (1 - x) / (x * (2 - x)) ≤ 1 - 2 * (x - alphaVal) := by
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hden : 0 < x * (2 - x) := by nlinarith
  rw [div_le_iff₀ hden]
  have hs := saddle_alpha
  have hfac : (1 - 2 * (x - alphaVal)) * (x * (2 - x)) - (4 - x) * (1 - x) =
      (x - alphaVal) * (7 - 2 * x - 2 * alphaVal - 2 * x * (2 - x)) := by
    nlinarith
  have hQ : 0 ≤ 7 - 2 * x - 2 * alphaVal - 2 * x * (2 - x) := by
    nlinarith [sq_nonneg (x - 3 / 2)]
  nlinarith

lemma ratio_left_quad {x : ℝ} (hx1 : 6 / 10 ≤ x) (hx2 : x ≤ alphaVal) :
    (x * (2 - x)) / ((4 - x) * (1 - x)) ≤ 1 - 2 * (alphaVal - x) := by
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hden : 0 < (4 - x) * (1 - x) := by nlinarith
  rw [div_le_iff₀ hden]
  have hs := saddle_alpha
  have hfac : (1 - 2 * (alphaVal - x)) * ((4 - x) * (1 - x)) - x * (2 - x) =
      (alphaVal - x) * (7 - 2 * alphaVal - 2 * x - 2 * (4 - x) * (1 - x)) := by
    nlinarith
  -- Wait: check sign! 7 - 2a - 2x - 2(4 - 5x + x^2) = -2x^2 + 8x - 1 - 2a!
  -- On [0.6, 0.75]: at x = 0.6: -0.72 + 4.8 - 1 - 1.5 = +1.58 > 0!
  -- At x = 0.75: -1.125 + 6 - 1 - 1.5 = +2.375 > 0!
  -- Actually -2x^2 + 8x - 1 - 2a = 7 - 2a - 2*(x - 2)^2 ≥ 7 - 1.5 - 2*(1.4)^2 = 5.5 - 3.92 = 1.58 > 0!
  have hQ : 0 ≤ 7 - 2 * alphaVal - 2 * x - 2 * (4 - x) * (1 - x) := by
    have h1 : (2 - x) ^ 2 ≤ (14 / 10 : ℝ) ^ 2 := by nlinarith
    nlinarith
  nlinarith

lemma geom_sum_le_of_step {f : ℕ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ)
    (hf0 : 0 ≤ f 0) (hstep : ∀ i, i + 1 < L → f (i + 1) ≤ q * f i) :
    ∑ i ∈ range L, f i ≤ f 0 / (1 - q) := by
  have hpow : ∀ i < L, f i ≤ f 0 * q ^ i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
        have := hstep i hi
        have hih := ih (by omega)
        calc f (i + 1) ≤ q * f i := this
          _ ≤ q * (f 0 * q ^ i) := mul_le_mul_of_nonneg_left hih hq0
          _ = f 0 * q ^ (i + 1) := by rw [pow_succ]; ring
  calc ∑ i ∈ range L, f i
      ≤ ∑ i ∈ range L, f 0 * q ^ i := sum_le_sum (fun i hi => hpow i (mem_range.1 hi))
    _ = f 0 * ∑ i ∈ range L, q ^ i := (mul_sum _ _ _).symm
    _ = f 0 * ((1 - q ^ L) / (1 - q)) := by
        rw [geom_sum_eq (ne_of_lt hq1)]
        have hne1 : 1 - q ≠ 0 := by linarith
        have hne2 : q - 1 ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring
    _ ≤ f 0 * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ hf0
        apply div_le_div_of_nonneg_right _ (by linarith)
        have : 0 ≤ q ^ L := pow_nonneg hq0 L
        linarith
    _ = f 0 / (1 - q) := by ring

lemma Tterm_ab_step_eq (a b n j : ℕ) (h1 : j + 1 ≤ 4 * n - 2 * a)
    (h2 : n - b - 1 < 2 * n - a - j - 1) (h3 : 1 ≤ n - b) (h4 : a + b + 2 ≤ n) :
    Tterm_ab a b n (j + 1) =
      Tterm_ab a b n j *
        (((4 * n - 2 * a - j : ℕ) : ℝ) * ((n + b - a - j : ℕ) : ℝ) /
          (((j + 1 : ℕ) : ℝ) * ((2 * n - a - j - 1 : ℕ) : ℝ))) := by
  unfold Tterm_ab
  have hc1 := choose_right_pred_div (4 * n - 2 * a) j (by omega)
  have hc2 := choose_pred_div (2 * n - a - j - 2) (n - b - 1) (by omega)
  rw [show 2 * n - a - j - 2 + 1 = 2 * n - a - j - 1 by omega] at hc2
  have hsub1 : 2 * n - a - (j + 1) - 1 = 2 * n - a - j - 2 := by omega
  have hsub2 : 2 * n - a - j - 1 - (n - b - 1) = n + b - a - j := by omega
  rw [hsub1]
  rw [hsub2] at hc2
  have hd1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd2 : ((2 * n - a - j - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 2 * n - a - j - 1 := by omega
    positivity
  have he1 : (Nat.choose (4 * n - 2 * a) (j + 1) : ℝ) =
      (Nat.choose (4 * n - 2 * a) j : ℝ) * (((4 * n - 2 * a - j : ℕ) : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
    rw [mul_div_assoc', eq_div_iff hd1]; exact hc1.symm
  have he2 : (Nat.choose (2 * n - a - j - 2) (n - b - 1) : ℝ) =
      (Nat.choose (2 * n - a - j - 1) (n - b - 1) : ℝ) * (((n + b - a - j : ℕ) : ℝ) / ((2 * n - a - j - 1 : ℕ) : ℝ)) := by
    rw [mul_div_assoc', eq_div_iff hd2]; exact hc2
  rw [he1, he2]; ring

-- Monotonicity of consecutive ratio of Tterm_ab
lemma Tterm_ab_ratio_antitone (a b n j₁ j₂ : ℕ) (hle : j₁ ≤ j₂)
    (hhi : j₂ + 1 ≤ n + b - a) (hn : a + b + 2 ≤ n) :
    (((4 * n - 2 * a - j₂ : ℕ) : ℝ) * ((n + b - a - j₂ : ℕ) : ℝ) /
      (((j₂ + 1 : ℕ) : ℝ) * ((2 * n - a - j₂ - 1 : ℕ) : ℝ))) ≤
    (((4 * n - 2 * a - j₁ : ℕ) : ℝ) * ((n + b - a - j₁ : ℕ) : ℝ) /
      (((j₁ + 1 : ℕ) : ℝ) * ((2 * n - a - j₁ - 1 : ℕ) : ℝ))) := by
  have h1 : ((4 * n - 2 * a - j₂ : ℕ) : ℝ) / ((j₂ + 1 : ℕ) : ℝ) ≤
      ((4 * n - 2 * a - j₁ : ℕ) : ℝ) / ((j₁ + 1 : ℕ) : ℝ) := by
    have hd1 : (0 : ℝ) < (j₁ + 1 : ℕ) := by positivity
    have hd2 : (0 : ℝ) < (j₂ + 1 : ℕ) := by positivity
    rw [div_le_div_iff₀ hd2 hd1]
    have hN : (4 * n - 2 * a - j₂) * (j₁ + 1) ≤ (4 * n - 2 * a - j₁) * (j₂ + 1) := by
      have ha : 4 * n - 2 * a - j₂ ≤ 4 * n - 2 * a - j₁ := by omega
      have hb : j₁ + 1 ≤ j₂ + 1 := by omega
      exact Nat.mul_le_mul ha hb
    exact_mod_cast hN
  have h2 : ((n + b - a - j₂ : ℕ) : ℝ) / ((2 * n - a - j₂ - 1 : ℕ) : ℝ) ≤
      ((n + b - a - j₁ : ℕ) : ℝ) / ((2 * n - a - j₁ - 1 : ℕ) : ℝ) := by
    have hd1 : (0 : ℝ) < (2 * n - a - j₁ - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * n - a - j₁ - 1 by omega)
    have hd2 : (0 : ℝ) < (2 * n - a - j₂ - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * n - a - j₂ - 1 by omega)
    rw [div_le_div_iff₀ hd2 hd1]
    -- Both numerators = den - (n - b - 1)! So (d2 - c) * d1 ≤ (d1 - c) * d2 <=> c * d2 ≤ c * d1 <=> d2 ≤ d1!
    have hN : (n + b - a - j₂) * (2 * n - a - j₁ - 1) ≤ (n + b - a - j₁) * (2 * n - a - j₂ - 1) := by
      set d1 := 2 * n - a - j₁ - 1
      set d2 := 2 * n - a - j₂ - 1
      set c := n - b - 1
      have hd_le : d2 ≤ d1 := by omega
      have hc1 : n + b - a - j₁ = d1 - c := by omega
      have hc2 : n + b - a - j₂ = d2 - c := by omega
      have hcd2 : c ≤ d2 := by omega
      rw [hc1, hc2]
      zify [hcd2, le_trans hcd2 hd_le]
      nlinarith
    exact_mod_cast hN
  have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
  simpa only [div_mul_div_comm] using hmul

-- Complete asymptotic for C_sum (2 * n - a) (n - b)!
def C_sum_loc (m r : ℕ) : ℕ :=
  ∑ j ∈ range (m - r + 1), Nat.choose (2 * m) j * Nat.choose (m - j - 1) (r - 1)

lemma C_sum_loc_eq_sum_Tterm_ab (a b n : ℕ) (hn : a + b + 2 ≤ n) :
    (C_sum_loc (2 * n - a) (n - b) : ℝ) = ∑ j ∈ range (n + b - a + 1), Tterm_ab a b n j := by
  unfold C_sum_loc Tterm_ab
  rw [show 2 * n - a - (n - b) = n + b - a by omega,
      show 2 * (2 * n - a) = 4 * n - 2 * a by omega]
  simp only [Nat.cast_sum, Nat.cast_mul]

lemma gauss_exp_lip (M : ℕ) (t₁ t₂ : ℝ) (ht₁ : |t₁| ≤ (M : ℝ) + 2) (ht₂ : |t₂| ≤ (M : ℝ) + 2) :
    |Real.exp (-AVal * t₁ ^ 2) - Real.exp (-AVal * t₂ ^ 2)| ≤ 2 * AVal * ((M : ℝ) + 2) * |t₁ - t₂| := by
  have ⟨hA1, _⟩ := AVal_bounds
  have hexp_lip0 : ∀ u v : ℝ, u ≤ 0 → v ≤ 0 → |Real.exp u - Real.exp v| ≤ |u - v| := by
    intro u v hu hv
    have h1 : ∀ x y : ℝ, x ≤ y → y ≤ 0 → Real.exp y - Real.exp x ≤ y - x := by
      intro x y hxy hy0
      have hd_f : ∀ s : ℝ, HasDerivAt (fun z : ℝ => z - Real.exp z) (1 - Real.exp s) s :=
        fun s => (hasDerivAt_id s).sub (Real.hasDerivAt_exp s)
      have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y)
        (by fun_prop : Continuous (fun s : ℝ => s - Real.exp s)).continuousOn
        (fun s _ => (hd_f s).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [(hd_f s).deriv]
          have hs0 : s ≤ 0 := le_trans (interior_subset hs).2 hy0
          linarith [Real.exp_le_one_iff.2 hs0])
        (Set.left_mem_Icc.2 hxy) (Set.right_mem_Icc.2 hxy) hxy
      linarith
    rcases le_total u v with huv | hvu
    · rw [abs_of_nonpos (by linarith [Real.exp_le_exp.2 huv]), abs_of_nonpos (by linarith)]
      linarith [h1 u v huv hv]
    · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 hvu]), abs_of_nonneg (by linarith)]
      exact h1 v u hvu hu
  have hu : -AVal * t₁ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t₁)
  have hv : -AVal * t₂ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg t₂)
  calc |Real.exp (-AVal * t₁ ^ 2) - Real.exp (-AVal * t₂ ^ 2)|
      ≤ |-AVal * t₁ ^ 2 - (-AVal * t₂ ^ 2)| := hexp_lip0 _ _ hu hv
    _ = AVal * |t₁ + t₂| * |t₁ - t₂| := by
        rw [show -AVal * t₁ ^ 2 - (-AVal * t₂ ^ 2) = -AVal * (t₁ + t₂) * (t₁ - t₂) by ring,
            abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith)]
    _ ≤ AVal * (2 * ((M : ℝ) + 2)) * |t₁ - t₂| := by
        have hadd : |t₁ + t₂| ≤ 2 * ((M : ℝ) + 2) := by linarith [abs_add_le t₁ t₂]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hadd (by linarith)) (abs_nonneg _)
    _ = 2 * AVal * ((M : ℝ) + 2) * |t₁ - t₂| := by ring

lemma window_ab_pointwise (a b M : ℕ) (hM : 1 ≤ M) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
      (2 * AVal * ((M : ℝ) + 2) * (2 / Real.sqrt (n : ℝ))) ≤ η ∧
      (R_ab a b + 2) / Real.sqrt (n : ℝ) ≤ η ∧
      (M : ℝ) * Real.sqrt (n : ℝ) + 10 ≤ alphaVal * (n : ℝ) ∧
      (∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
        |Tterm_ab a b n j / ((c0Val / (n : ℝ)) * (dVal / 2) ^ n) -
          R_ab a b * Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2)| ≤ η) := by
  have hc0pos := c0Val_pos
  have hdpos := dVal_pos
  have hRpos := R_ab_pos a b
  have ⟨hA1, _⟩ := AVal_bounds
  have ⟨ha1, _⟩ := alphaVal_bounds
  have hev_a : ∀ᶠ n : ℕ in atTop, 2 * AVal * ((M : ℝ) + 2) * (2 / Real.sqrt (n : ℝ)) ≤ η := by
    have hlim : Tendsto (fun n : ℕ => (4 * AVal * ((M : ℝ) + 2)) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with n hn
    linarith [show 2 * AVal * ((M : ℝ) + 2) * (2 / Real.sqrt (n : ℝ)) = 4 * AVal * ((M : ℝ) + 2) / Real.sqrt (n : ℝ) by ring]
  have hev_b : ∀ᶠ n : ℕ in atTop, (R_ab a b + 2) / Real.sqrt (n : ℝ) ≤ η := by
    have hlim : Tendsto (fun n : ℕ => (R_ab a b + 2) / Real.sqrt (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hlim.eventually (gt_mem_nhds hη)] with n hn; exact le_of_lt hn
  have hev_c : ∀ᶠ n : ℕ in atTop, (M : ℝ) * Real.sqrt (n : ℝ) + 10 ≤ alphaVal * (n : ℝ) := by
    have hlim : Tendsto (fun n : ℕ => ((M : ℝ) * Real.sqrt (n : ℝ) + 10) / (n : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (M : ℝ) * ((1 : ℝ) / Real.sqrt (n : ℝ)) + (10 : ℝ) / (n : ℝ)) atTop (nhds 0) := by
        have ha : Tendsto (fun n : ℕ => (M : ℝ) * ((1 : ℝ) / Real.sqrt (n : ℝ))) atTop (nhds ((M : ℝ) * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
        have hb : Tendsto (fun n : ℕ => (10 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hab := ha.add hb
        rw [mul_zero, add_zero] at hab
        exact hab
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
      field_simp [ne_of_gt hnpos, ne_of_gt (Real.sqrt_pos.2 hnpos)]
      linear_combination (M : ℝ) * hsq.symm
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds (show (0 : ℝ) < alphaVal by linarith))] with n hn hlt
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact le_of_lt ((div_lt_iff₀ hnpos).1 hlt)
  have hη' : 0 < η / (2 * (R_ab a b + 2)) := by positivity
  filter_upwards [hev_a, hev_b, hev_c,
    tendsto_window_unif M hM (η / (2 * (R_ab a b + 2))) hη',
    tendsto_Tterm_ab_ratio a b M hM (η / (2 * (R_ab a b + 2))) hη',
    eventually_ge_atTop 1] with n ha hb hc hw hr hn1
  refine ⟨ha, hb, hc, ?_⟩
  intro j hj
  have ⟨hj1, hjn, hwe⟩ := hw j hj
  have hre := hr j hj
  have hTpos : 0 < Tterm n j := by
    unfold Tterm
    have h1 : 0 < Nat.choose (4 * n) j := Nat.choose_pos (by omega)
    have h2 : 0 < Nat.choose (2 * n - j - 1) (n - 1) := Nat.choose_pos (by omega)
    positivity
  set scale := (c0Val / (n : ℝ)) * (dVal / 2) ^ n
  set gval := Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2)
  have hg_le1 : gval ≤ 1 := by
    apply Real.exp_le_one_iff.2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  have hT_bound : |Tterm n j / scale| ≤ 2 := by
    have hle := abs_le.1 hwe
    have hη_div1 : η / (2 * (R_ab a b + 2)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hgnn : 0 ≤ gval := le_of_lt (Real.exp_pos _)
    rw [abs_le]; constructor <;> linarith
  have hrew : Tterm_ab a b n j / scale = (Tterm_ab a b n j / Tterm n j) * (Tterm n j / scale) := by
    field_simp [ne_of_gt hTpos]
  rw [hrew]
  have hsplit : (Tterm_ab a b n j / Tterm n j) * (Tterm n j / scale) - R_ab a b * gval =
      (Tterm_ab a b n j / Tterm n j - R_ab a b) * (Tterm n j / scale) +
      R_ab a b * (Tterm n j / scale - gval) := by ring
  rw [hsplit]
  calc |(Tterm_ab a b n j / Tterm n j - R_ab a b) * (Tterm n j / scale) + R_ab a b * (Tterm n j / scale - gval)|
      ≤ |(Tterm_ab a b n j / Tterm n j - R_ab a b) * (Tterm n j / scale)| + |R_ab a b * (Tterm n j / scale - gval)| :=
        abs_add_le _ _
    _ = |Tterm_ab a b n j / Tterm n j - R_ab a b| * |Tterm n j / scale| + R_ab a b * |Tterm n j / scale - gval| := by
        rw [abs_mul, abs_mul, abs_of_pos hRpos]
    _ ≤ (η / (2 * (R_ab a b + 2))) * 2 + R_ab a b * (η / (2 * (R_ab a b + 2))) := by
        have t1 := mul_le_mul hre hT_bound (abs_nonneg _) (by positivity)
        have t2 := mul_le_mul_of_nonneg_left hwe (le_of_lt hRpos)
        linarith
    _ = η * ((R_ab a b + 2) / (2 * (R_ab a b + 2))) := by ring
    _ ≤ η := by
        have : (R_ab a b + 2) / (2 * (R_ab a b + 2)) = 1 / 2 := by field_simp [show R_ab a b + 2 ≠ 0 by positivity]
        rw [this]; linarith

-- Standalone Lemma 1: Window sum convergence for Tterm_ab
lemma tendsto_window_ab (a b M : ℕ) (hM : 1 ≤ M) :
    Tendsto (fun n : ℕ =>
      (∑ j ∈ Icc (Nat.floor (alphaVal * (n : ℝ)) - Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)))
                 (Nat.floor (alphaVal * (n : ℝ)) + Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))),
        Tterm_ab a b n j) / ((c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n))
      atTop (nhds (R_ab a b * (2 * gaussInt (M : ℝ)))) := by
  have hc0pos := c0Val_pos
  have hdpos := dVal_pos
  have hRpos := R_ab_pos a b
  have ⟨hA1, _⟩ := AVal_bounds
  have ⟨ha1, _⟩ := alphaVal_bounds
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set η : ℝ := min 1 (δ / (20 * ((M : ℝ) + 1) * (R_ab a b + 2)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  rcases (Metric.tendsto_atTop.1 (tendsto_riemann_gauss M hM)) η hη with ⟨N_rie, hN_rie⟩
  have hexp_lip := gauss_exp_lip M
  have hcomb_ev := window_ab_pointwise a b M hM η hη (min_le_left _ _)
  rcases (eventually_atTop.1 (hcomb_ev.and (eventually_ge_atTop (max N_rie 100)))) with ⟨N_win, hN_win⟩
  refine ⟨N_win, fun n hn => ?_⟩
  rcases hN_win n hn with ⟨⟨hLip, hEnd, hGap, hPt⟩, hn_ge⟩
  have hn_rie : N_rie ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn100 : 100 ≤ n := le_trans (le_max_right _ _) hn_ge
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  set j0 := Nat.floor (alphaVal * (n : ℝ))
  set K := Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))
  have hK_le : (K : ℝ) ≤ (M : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hj0_le : (j0 : ℝ) ≤ alphaVal * (n : ℝ) := Nat.floor_le (by positivity)
  have hj0_gt : alphaVal * (n : ℝ) - 1 < (j0 : ℝ) := Nat.sub_one_lt_floor _
  have hKj0 : K + 2 ≤ j0 := by
    have : (K : ℝ) + 2 ≤ (j0 : ℝ) := by linarith
    exact_mod_cast this
  set scaleN := (c0Val / (n : ℝ)) * (dVal / 2) ^ n
  have hscale_rel : (c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n = Real.sqrt (n : ℝ) * scaleN := by
    dsimp only [scaleN]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
    field_simp [ne_of_gt hnpos, ne_of_gt hsnpos]
    nlinarith [hsq]
  rw [hscale_rel, ← div_div, show (∑ j ∈ Icc (j0 - K) (j0 + K), Tterm_ab a b n j) / Real.sqrt (n : ℝ) / scaleN =
      (1 / Real.sqrt (n : ℝ)) * ∑ j ∈ Icc (j0 - K) (j0 + K), (Tterm_ab a b n j / scaleN) by
    rw [← sum_div]; ring]
  have hIcc_split : ∑ j ∈ Icc (j0 - K) (j0 + K), (Tterm_ab a b n j / scaleN) =
      (∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN) +
      (∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN) +
      Tterm_ab a b n (j0 + K) / scaleN := by
    have h1 : Icc (j0 - K) (j0 + K) = Ico (j0 - K) j0 ∪ Ico j0 (j0 + K) ∪ {j0 + K} := by
      ext j; simp only [mem_Icc, mem_union, mem_Ico, mem_singleton]; omega
    have hd1 : Disjoint (Ico (j0 - K) j0) (Ico j0 (j0 + K)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Ico (j0 - K) j0 ∪ Ico j0 (j0 + K)) {j0 + K} := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_union, mem_Ico, mem_singleton] at h1 h2; omega
    rw [h1, sum_union hd2, sum_union hd1, sum_singleton]
    congr 2
    · refine sum_bij (fun j _ => j0 - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Ico] at hj₁ hj₂; omega
      · intro k hk; rw [mem_range] at hk
        refine ⟨j0 - 1 - k, ?_, by omega⟩
        simp only [mem_Ico]; omega
      · intro j hj; simp only [mem_Ico] at hj; congr 2; omega
    · refine sum_bij (fun j _ => j - j0) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Ico] at hj₁ hj₂; omega
      · intro k hk; rw [mem_range] at hk
        refine ⟨j0 + k, ?_, by omega⟩
        simp only [mem_Ico]; omega
      · intro j hj; simp only [mem_Ico] at hj; congr 2; omega
  rw [hIcc_split, mul_add, mul_add]
  set rsum := (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)
  have hsub_sum : ∀ (F : ℕ → ℝ),
      (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, F k - R_ab a b * rsum =
      (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, (F k - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)) := by
    intro F; dsimp only [rsum]
    rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro k _; ring
  have hRight : |(1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, (Tterm_ab a b n (j0 + k) / scaleN) - R_ab a b * rsum| ≤
      (M : ℝ) * (η + R_ab a b * η) := by
    rw [hsub_sum, abs_mul, abs_of_pos (by positivity)]
    have hterm : ∀ k ∈ range K,
        |Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)| ≤
        η + R_ab a b * η := by
      intro k hk; rw [mem_range] at hk
      have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k ≤ K by omega)
      have hwin_j : |((j0 + k : ℕ) : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 := by
        push_cast; rw [abs_le]; constructor <;> linarith
      have h1 := hPt (j0 + k) hwin_j
      set t1 := (((j0 + k : ℕ) : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)
      set t2 := (k : ℝ) / Real.sqrt (n : ℝ)
      have h1sn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hnpos)]; exact_mod_cast (show 1 ≤ n by omega)
      have ht1 : |t1| ≤ (M : ℝ) + 2 := by
        dsimp only [t1]; rw [abs_div, abs_of_pos hsnpos, div_le_iff₀ hsnpos]; linarith
      have ht2 : |t2| ≤ (M : ℝ) + 2 := by
        dsimp only [t2]; rw [abs_div, abs_of_pos hsnpos, div_le_iff₀ hsnpos]
        rw [abs_of_nonneg (by positivity)]; linarith
      have ht_diff : |t1 - t2| ≤ 2 / Real.sqrt (n : ℝ) := by
        dsimp only [t1, t2]
        rw [← sub_div, abs_div, abs_of_pos hsnpos]
        apply div_le_div_of_nonneg_right _ (le_of_lt hsnpos)
        push_cast; rw [abs_le]; constructor <;> linarith
      have h2' : |Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * t2 ^ 2)| ≤ η :=
        le_trans (hexp_lip t1 t2 ht1 ht2) (le_trans (mul_le_mul_of_nonneg_left ht_diff (by positivity)) hLip)
      have htri := abs_add_le
        (Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * Real.exp (-AVal * t1 ^ 2))
        (R_ab a b * (Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * t2 ^ 2)))
      rw [abs_mul, abs_of_pos hRpos] at htri
      have heq : (Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * Real.exp (-AVal * t1 ^ 2)) +
          R_ab a b * (Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * t2 ^ 2)) =
          Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * Real.exp (-AVal * t2 ^ 2) := by ring
      rw [heq] at htri
      linarith [mul_le_mul_of_nonneg_left h2' (le_of_lt hRpos)]
    calc (1 / Real.sqrt (n : ℝ)) * |∑ k ∈ range K, (Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2))|
        ≤ (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, |Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / Real.sqrt (n : ℝ)) * ∑ _k ∈ range K, (η + R_ab a b * η) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = ((K : ℝ) / Real.sqrt (n : ℝ)) * (η + R_ab a b * η) := by simp [sum_const, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) * (η + R_ab a b * η) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hsnpos]; exact hK_le
  have hLeft : |(1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, (Tterm_ab a b n (j0 - 1 - k) / scaleN) - R_ab a b * rsum| ≤
      (M : ℝ) * (η + R_ab a b * η) := by
    rw [hsub_sum, abs_mul, abs_of_pos (by positivity)]
    have hterm : ∀ k ∈ range K,
        |Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)| ≤
        η + R_ab a b * η := by
      intro k hk; rw [mem_range] at hk
      have hkK : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k ≤ K by omega)
      have hcast_sub : ((j0 - 1 - k : ℕ) : ℝ) = (j0 : ℝ) - 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ j0 - 1), Nat.cast_sub (by omega : 1 ≤ j0)]; simp
      have hwin_j : |((j0 - 1 - k : ℕ) : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 := by
        rw [hcast_sub, abs_le]; constructor <;> linarith
      have h1 := hPt (j0 - 1 - k) hwin_j
      set t1 := (((j0 - 1 - k : ℕ) : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)
      set t2 := -((k : ℝ) / Real.sqrt (n : ℝ))
      have h1sn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hnpos)]; exact_mod_cast (show 1 ≤ n by omega)
      have ht1 : |t1| ≤ (M : ℝ) + 2 := by
        dsimp only [t1]; rw [abs_div, abs_of_pos hsnpos, div_le_iff₀ hsnpos]; linarith
      have ht2 : |t2| ≤ (M : ℝ) + 2 := by
        dsimp only [t2]; rw [abs_neg, abs_div, abs_of_pos hsnpos, div_le_iff₀ hsnpos]
        rw [abs_of_nonneg (by positivity)]; linarith
      have ht_diff : |t1 - t2| ≤ 2 / Real.sqrt (n : ℝ) := by
        dsimp only [t1, t2]
        rw [sub_neg_eq_add, ← add_div, abs_div, abs_of_pos hsnpos]
        apply div_le_div_of_nonneg_right _ (le_of_lt hsnpos)
        rw [hcast_sub, abs_le]; constructor <;> linarith
      have h2' : |Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * t2 ^ 2)| ≤ η :=
        le_trans (hexp_lip t1 t2 ht1 ht2) (le_trans (mul_le_mul_of_nonneg_left ht_diff (by positivity)) hLip)
      have hsq_neg : (-((k : ℝ) / Real.sqrt (n : ℝ))) ^ 2 = ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2 := by ring
      have h2'' : |Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)| ≤ η := by
        simpa [t2, hsq_neg] using h2'
      have htri := abs_add_le
        (Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * Real.exp (-AVal * t1 ^ 2))
        (R_ab a b * (Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)))
      rw [abs_mul, abs_of_pos hRpos] at htri
      have heq : (Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * Real.exp (-AVal * t1 ^ 2)) +
          R_ab a b * (Real.exp (-AVal * t1 ^ 2) - Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)) =
          Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2) := by ring
      rw [heq] at htri
      linarith [mul_le_mul_of_nonneg_left h2'' (le_of_lt hRpos)]
    calc (1 / Real.sqrt (n : ℝ)) * |∑ k ∈ range K, (Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2))|
        ≤ (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, |Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * Real.exp (-AVal * ((k : ℝ) / Real.sqrt (n : ℝ)) ^ 2)| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / Real.sqrt (n : ℝ)) * ∑ _k ∈ range K, (η + R_ab a b * η) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = ((K : ℝ) / Real.sqrt (n : ℝ)) * (η + R_ab a b * η) := by simp [sum_const, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) * (η + R_ab a b * η) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hsnpos]; exact hK_le
  have hEnd_bound : |(1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN)| ≤ η := by
    have hwin_j : |((j0 + K : ℕ) : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 := by
      push_cast; rw [abs_le]; constructor <;> linarith
    have h1 := hPt (j0 + K) hwin_j
    have hexp1 : Real.exp (-AVal * ((((j0 + K : ℕ) : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have := sq_nonneg ((((j0 + K : ℕ) : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ))
      nlinarith
    have hnn : 0 ≤ Tterm_ab a b n (j0 + K) / scaleN :=
      div_nonneg (Tterm_ab_nonneg _ _ _ _) (by positivity)
    have hle : Tterm_ab a b n (j0 + K) / scaleN ≤ R_ab a b + 2 := by
      have hη1 : η ≤ 1 := min_le_left _ _
      linarith [(abs_le.1 h1).2, mul_le_mul_of_nonneg_left hexp1 (le_of_lt hRpos)]
    rw [abs_of_nonneg (by positivity)]
    calc (1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN)
        ≤ (1 / Real.sqrt (n : ℝ)) * (R_ab a b + 2) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (R_ab a b + 2) / Real.sqrt (n : ℝ) := by ring
      _ ≤ η := hEnd
  have hRie : |rsum - gaussInt (M : ℝ)| < η := by
    simpa [Real.dist_eq, rsum, K] using hN_rie n hn_rie
  rw [Real.dist_eq]
  have htot : (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN +
        (1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN +
        (1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN) -
        R_ab a b * (2 * gaussInt (M : ℝ)) =
      ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * rsum) +
      ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * rsum) +
      (1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN) +
      2 * R_ab a b * (rsum - gaussInt (M : ℝ)) := by ring
  rw [htot]
  have htri : |((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * rsum) +
        ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * rsum) +
        (1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN) +
        2 * R_ab a b * (rsum - gaussInt (M : ℝ))| ≤
      (M : ℝ) * (η + R_ab a b * η) + (M : ℝ) * (η + R_ab a b * η) + η + 2 * R_ab a b * η := by
    have h1 := abs_add_le
      (((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * rsum) +
       ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * rsum) +
       (1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN))
      (2 * R_ab a b * (rsum - gaussInt (M : ℝ)))
    have h2 := abs_add_le
      (((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * rsum) +
       ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * rsum))
      ((1 / Real.sqrt (n : ℝ)) * (Tterm_ab a b n (j0 + K) / scaleN))
    have h3 := abs_add_le
      ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 - 1 - k) / scaleN - R_ab a b * rsum)
      ((1 / Real.sqrt (n : ℝ)) * ∑ k ∈ range K, Tterm_ab a b n (j0 + k) / scaleN - R_ab a b * rsum)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * R_ab a b)] at h1
    have h4 : 2 * R_ab a b * |rsum - gaussInt (M : ℝ)| ≤ 2 * R_ab a b * η :=
      mul_le_mul_of_nonneg_left (le_of_lt hRie) (by positivity)
    linarith
  have hη_le : η ≤ δ / (20 * ((M : ℝ) + 1) * (R_ab a b + 2)) := min_le_right _ _
  have hfinal : (M : ℝ) * (η + R_ab a b * η) + (M : ℝ) * (η + R_ab a b * η) + η + 2 * R_ab a b * η < δ := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hcoef : (M : ℝ) * (η + R_ab a b * η) + (M : ℝ) * (η + R_ab a b * η) + η + 2 * R_ab a b * η =
        η * (2 * ((M : ℝ) + 1) * (R_ab a b + 1) - 1) := by ring
    rw [hcoef]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hR1 : (1 : ℝ) ≤ R_ab a b + 1 := by linarith
    have hprod1 : (1 : ℝ) ≤ ((M : ℝ) + 1) * (R_ab a b + 1) := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ ((M : ℝ) + 1) * (R_ab a b + 1) := mul_le_mul hM1 hR1 (by norm_num) (by linarith)
    have hnn1 : 0 ≤ 2 * ((M : ℝ) + 1) * (R_ab a b + 1) - 1 := by linarith
    have hdiff : 2 * ((M : ℝ) + 1) * (R_ab a b + 1) - 1 ≤ 2 * ((M : ℝ) + 1) * (R_ab a b + 2) := by
      have hmul : 2 * ((M : ℝ) + 1) * (R_ab a b + 1) ≤ 2 * ((M : ℝ) + 1) * (R_ab a b + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hle1 : η * (2 * ((M : ℝ) + 1) * (R_ab a b + 1) - 1) ≤
        (δ / (20 * ((M : ℝ) + 1) * (R_ab a b + 2))) * (2 * ((M : ℝ) + 1) * (R_ab a b + 2)) :=
      mul_le_mul hη_le hdiff hnn1 (by positivity)
    have hdiv : (δ / (20 * ((M : ℝ) + 1) * (R_ab a b + 2))) * (2 * ((M : ℝ) + 1) * (R_ab a b + 2)) = δ / 10 := by
      have : 20 * ((M : ℝ) + 1) * (R_ab a b + 2) ≠ 0 := by positivity
      field_simp [this]; ring
    linarith
  exact lt_of_le_of_lt htri hfinal

-- Clean algebraic helpers for right and left tail ratio bounds (small context for fast nlinarith)
lemma tail_ratio_right_alg (n a b sn q xr : ℝ) (hnpos : 0 < n) (hsnpos : 0 < sn) (hsq : sn ^ 2 = n)
    (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b) (han : a + 1 < n) (hq_pos : 0 < q) (hq_lt1 : q < 1)
    (hxr_lo : 7 / 10 ≤ xr) (hxr_hi : xr ≤ 85 / 100)
    (hsqb : 20 * (a + b + 10) < sn)
    (hquad : (4 - xr) * (1 - xr) ≤ (q - 1 / sn) * (xr * (2 - xr))) :
    (n * (4 - xr) - 2 * a) * (n * (1 - xr) + (b - a)) /
      ((n * xr + 1) * (n * (2 - xr) - (a + 1))) ≤ q := by
  have hd_pos : 0 < (n * xr + 1) * (n * (2 - xr) - (a + 1)) := by
    have h1 : 0 < n * xr + 1 := by nlinarith
    have h2 : 0 < n * (2 - xr) - (a + 1) := by nlinarith
    exact mul_pos h1 h2
  rw [div_le_iff₀ hd_pos]
  have hxr_prod : (7 / 10 : ℝ) ≤ xr * (2 - xr) := by nlinarith
  have hslack' : 10 * (a + b + 10) * n ≤ (1 / sn) * n ^ 2 * (xr * (2 - xr)) := by
    have h2 : (1 / sn) * n ^ 2 = n * sn := by
      field_simp [ne_of_gt hsnpos]; nlinarith [hsq]
    rw [h2]
    have h3 : 10 * (a + b + 10) ≤ sn * (xr * (2 - xr)) := by
      calc 10 * (a + b + 10) ≤ (20 * (a + b + 10)) * (7 / 10) := by linarith
        _ ≤ sn * (xr * (2 - xr)) := mul_le_mul (le_of_lt hsqb) hxr_prod (by norm_num) (le_of_lt hsnpos)
    calc 10 * (a + b + 10) * n ≤ (sn * (xr * (2 - xr))) * n :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt hnpos)
      _ = n * sn * (xr * (2 - xr)) := by ring
  have h_lhs_diff : (n * (4 - xr) - 2 * a) * (n * (1 - xr) + (b - a)) -
      n ^ 2 * ((4 - xr) * (1 - xr)) ≤ 5 * (a + b + 1) * n := by
    have hexp : (n * (4 - xr) - 2 * a) * (n * (1 - xr) + (b - a)) -
        n ^ 2 * ((4 - xr) * (1 - xr)) =
        n * (b * (4 - xr) - a * (6 - 3 * xr)) + 2 * a ^ 2 - 2 * a * b := by ring
    rw [hexp]
    have h1 : b * (4 - xr) ≤ 4 * b := by nlinarith
    have h2 : 0 ≤ a * (6 - 3 * xr) := by nlinarith
    have h3 : 2 * a ^ 2 ≤ 2 * a * n := by nlinarith
    have h4 : 0 ≤ 2 * a * b := by positivity
    nlinarith
  have h_rhs_diff : q * (n ^ 2 * (xr * (2 - xr))) -
      q * ((n * xr + 1) * (n * (2 - xr) - (a + 1))) ≤ 5 * (a + 1) * n := by
    set X := n ^ 2 * (xr * (2 - xr)) - (n * xr + 1) * (n * (2 - xr) - (a + 1))
    have h1 : X = (a + 1) * (n * xr) - n * (2 - xr) + (a + 1) := by dsimp only [X]; ring
    have h2 : X ≤ 5 * (a + 1) * n := by
      rw [h1]
      have h1n : (1 : ℝ) ≤ n := by linarith
      have ht1 : (a + 1) * (n * xr) ≤ (a + 1) * n :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      have ht2 : 0 ≤ n * (2 - xr) := by nlinarith
      nlinarith
    have h3 : q * (n ^ 2 * (xr * (2 - xr))) -
        q * ((n * xr + 1) * (n * (2 - xr) - (a + 1))) = q * X := by dsimp only [X]; ring
    rw [h3]
    rcases le_or_gt 0 X with hX | hX
    · exact le_trans (mul_le_of_le_one_left hX (le_of_lt hq_lt1)) h2
    · exact le_trans (le_of_lt (mul_neg_of_pos_of_neg hq_pos hX)) (by positivity)
  have hq2n : n ^ 2 * ((4 - xr) * (1 - xr)) ≤
      q * (n ^ 2 * (xr * (2 - xr))) - (1 / sn) * n ^ 2 * (xr * (2 - xr)) := by
    have := mul_le_mul_of_nonneg_left hquad (sq_nonneg n)
    linarith
  have hsum_le : 5 * (a + b + 1) * n + 5 * (a + 1) * n ≤ 10 * (a + b + 10) * n := by
    have : 0 ≤ b * n := mul_nonneg hb_nn (le_of_lt hnpos)
    linarith
  linarith

lemma tail_ratio_left_alg (n a b sn q xl : ℝ) (hnpos : 0 < n) (hsnpos : 0 < sn) (hsq : sn ^ 2 = n)
    (ha_nn : 0 ≤ a) (hb_nn : 0 ≤ b) (han : 10 * a ≤ n) (hbn : b ≤ n) (hq_pos : 0 < q) (hq_lt1 : q < 1)
    (hxl_lo : 6 / 10 ≤ xl) (hxl_hi : xl ≤ 3 / 4)
    (hsqb : 20 * (a + b + 10) < sn)
    (hquad : xl * (2 - xl) ≤ (q - 1 / sn) * ((4 - xl) * (1 - xl))) :
    (n * xl + 1) * (n * (2 - xl) - (a + 1)) /
      ((n * (4 - xl) - 2 * a) * (n * (1 - xl) + (b - a))) ≤ q := by
  have hd_pos : 0 < (n * (4 - xl) - 2 * a) * (n * (1 - xl) + (b - a)) := by
    have h1 : 0 < n * (4 - xl) - 2 * a := by nlinarith
    have h2 : 0 < n * (1 - xl) + (b - a) := by nlinarith
    exact mul_pos h1 h2
  rw [div_le_iff₀ hd_pos]
  have hxl_prod : (7 / 10 : ℝ) ≤ (4 - xl) * (1 - xl) := by nlinarith
  have hslack' : 10 * (a + b + 10) * n ≤ (1 / sn) * n ^ 2 * ((4 - xl) * (1 - xl)) := by
    have h2 : (1 / sn) * n ^ 2 = n * sn := by
      field_simp [ne_of_gt hsnpos]; nlinarith [hsq]
    rw [h2]
    have h3 : 10 * (a + b + 10) ≤ sn * ((4 - xl) * (1 - xl)) := by
      calc 10 * (a + b + 10) ≤ (20 * (a + b + 10)) * (7 / 10) := by linarith
        _ ≤ sn * ((4 - xl) * (1 - xl)) := mul_le_mul (le_of_lt hsqb) hxl_prod (by norm_num) (le_of_lt hsnpos)
    calc 10 * (a + b + 10) * n ≤ (sn * ((4 - xl) * (1 - xl))) * n :=
          mul_le_mul_of_nonneg_right h3 (le_of_lt hnpos)
      _ = n * sn * ((4 - xl) * (1 - xl)) := by ring
  have h_lhs_diff : (n * xl + 1) * (n * (2 - xl) - (a + 1)) -
      n ^ 2 * (xl * (2 - xl)) ≤ 3 * n := by
    have hexp : (n * xl + 1) * (n * (2 - xl) - (a + 1)) - n ^ 2 * (xl * (2 - xl)) =
        n * (2 - xl) - (a + 1) * (n * xl + 1) := by ring
    rw [hexp]
    have h1 : n * (2 - xl) ≤ 3 * n := by nlinarith
    have h2 : 0 ≤ (a + 1) * (n * xl + 1) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have h_rhs_diff : q * (n ^ 2 * ((4 - xl) * (1 - xl))) -
      q * ((n * (4 - xl) - 2 * a) * (n * (1 - xl) + (b - a))) ≤ 6 * (a + b + 1) * n := by
    set X := n ^ 2 * ((4 - xl) * (1 - xl)) - (n * (4 - xl) - 2 * a) * (n * (1 - xl) + (b - a))
    have hdiff : X ≤ 6 * (a + b + 1) * n := by
      have hexp : X = n * (a * (6 - 3 * xl) - b * (4 - xl)) + 2 * a * b - 2 * a ^ 2 := by dsimp only [X]; ring
      rw [hexp]
      have h1 : a * (6 - 3 * xl) ≤ 5 * a := by nlinarith
      have h2 : 0 ≤ b * (4 - xl) := by nlinarith
      have h3 : 2 * a * b ≤ 2 * a * n := by nlinarith
      nlinarith [sq_nonneg a]
    have hfac : q * (n ^ 2 * ((4 - xl) * (1 - xl))) -
        q * ((n * (4 - xl) - 2 * a) * (n * (1 - xl) + (b - a))) = q * X := by dsimp only [X]; ring
    rw [hfac]
    rcases le_or_gt 0 X with hX | hX
    · exact le_trans (mul_le_of_le_one_left hX (le_of_lt hq_lt1)) hdiff
    · exact le_trans (le_of_lt (mul_neg_of_pos_of_neg hq_pos hX)) (by positivity)
  have hq2n : n ^ 2 * (xl * (2 - xl)) ≤
      q * (n ^ 2 * ((4 - xl) * (1 - xl))) - (1 / sn) * n ^ 2 * ((4 - xl) * (1 - xl)) := by
    have := mul_le_mul_of_nonneg_left hquad (sq_nonneg n)
    linarith
  have hsum_le : 3 * n + 6 * (a + b + 1) * n ≤ 10 * (a + b + 10) * n := by
    have h1 : 0 ≤ a * n := mul_nonneg ha_nn (le_of_lt hnpos)
    have h2 : 0 ≤ b * n := mul_nonneg hb_nn (le_of_lt hnpos)
    linarith
  linarith

-- Standalone helper for the right and left boundary ratios in tail_bound_ab
lemma tail_bound_ab_ratios (a b M n : ℕ) (hM5 : 5 ≤ M) (hn : 100 * a + 100 * b + 1000 ≤ n)
    (hsm : ((M : ℝ) * Real.sqrt (n : ℝ) + (a : ℝ) + (b : ℝ) + 10) / (n : ℝ) < 1 / 10)
    (hsqb : (20 * ((a : ℝ) + (b : ℝ) + 10)) / Real.sqrt (n : ℝ) < 1)
    (hMs : (M : ℝ) / Real.sqrt (n : ℝ) < 1 / 2) :
    let j0 := Nat.floor (alphaVal * (n : ℝ))
    let K := Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))
    let q : ℝ := 1 - (M : ℝ) / Real.sqrt (n : ℝ)
    (((4 * n - 2 * a - (j0 + K) : ℕ) : ℝ) * ((n + b - a - (j0 + K) : ℕ) : ℝ) /
      (((j0 + K + 1 : ℕ) : ℝ) * ((2 * n - a - (j0 + K) - 1 : ℕ) : ℝ))) ≤ q ∧
    (((j0 - K : ℕ) : ℝ) * ((2 * n - a - (j0 - K - 1) - 1 : ℕ) : ℝ) /
      (((4 * n - 2 * a - (j0 - K - 1) : ℕ) : ℝ) * ((n + b - a - (j0 - K - 1) : ℕ) : ℝ))) ≤ q := by
  intro j0 K q
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hMsn_lt : (M : ℝ) * Real.sqrt (n : ℝ) + (a : ℝ) + (b : ℝ) + 10 < (1 / 10 : ℝ) * (n : ℝ) := by
    have := (div_lt_iff₀ hnpos).1 hsm; linarith
  have hK_le : (K : ℝ) ≤ (M : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hK_gt : (M : ℝ) * Real.sqrt (n : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hj0_le : (j0 : ℝ) ≤ alphaVal * (n : ℝ) := Nat.floor_le (by positivity)
  have hj0_gt : alphaVal * (n : ℝ) - 1 < (j0 : ℝ) := Nat.sub_one_lt_floor _
  have hK_lt_j0 : K < j0 := by
    have h1 : (K : ℝ) + 10 < (j0 : ℝ) := by
      have ha_n : (7 / 10 : ℝ) * (n : ℝ) < alphaVal * (n : ℝ) := mul_lt_mul_of_pos_right ha1 hnpos
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have : (K : ℝ) < (j0 : ℝ) := by linarith
    exact_mod_cast this
  have hj0K_le : j0 + K + 2 ≤ n + b - a := by
    have h1 : (j0 : ℝ) + (K : ℝ) + 2 ≤ (n : ℝ) + (b : ℝ) - (a : ℝ) := by
      have ha_n : alphaVal * (n : ℝ) < (3 / 4 : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right ha2 hnpos
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have h1' : ((j0 + K + 2 + a : ℕ) : ℝ) ≤ ((n + b : ℕ) : ℝ) := by push_cast; linarith
    have h2 : j0 + K + 2 + a ≤ n + b := by exact_mod_cast h1'
    omega
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have : 0 < (M : ℝ) / Real.sqrt (n : ℝ) := div_pos hMpos hsnpos
    linarith
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
  have hsqb_lt : 20 * ((a : ℝ) + (b : ℝ) + 10) < Real.sqrt (n : ℝ) := by
    simpa using (div_lt_iff₀ hsnpos).1 hsqb
  have hM5R : (5 : ℝ) ≤ M := by exact_mod_cast hM5
  have hM2nn : (0 : ℝ) ≤ ((M : ℝ) - 2) / Real.sqrt (n : ℝ) := div_nonneg (by linarith) (le_of_lt hsnpos)
  constructor
  · set xr : ℝ := ((j0 + K : ℕ) : ℝ) / (n : ℝ)
    have hxr_lo : alphaVal + ((M : ℝ) - 2) / Real.sqrt (n : ℝ) ≤ xr := by
      dsimp only [xr]; rw [le_div_iff₀ hnpos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
      have h1sn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hnpos)]; exact_mod_cast (show 1 ≤ n by omega)
      have hmul : (alphaVal + ((M : ℝ) - 2) / Real.sqrt (n : ℝ)) * (n : ℝ) =
          alphaVal * (n : ℝ) + ((M : ℝ) - 2) * Real.sqrt (n : ℝ) := by
        field_simp [ne_of_gt hsnpos]; linear_combination -(((M : ℝ) - 2) * hsq)
      push_cast; linarith
    have hxr_hi : xr ≤ 85 / 100 := by
      dsimp only [xr]; rw [div_le_iff₀ hnpos]; push_cast
      have ha_n : alphaVal * (n : ℝ) < (3 / 4 : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right ha2 hnpos
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have hquad := ratio_right_quad (by linarith) hxr_hi
    have hcast1 : ((4 * n - 2 * a - (j0 + K) : ℕ) : ℝ) = (n : ℝ) * (4 - xr) - 2 * (a : ℝ) := by
      rw [Nat.cast_sub (by omega : j0 + K ≤ 4 * n - 2 * a), Nat.cast_sub (by omega : 2 * a ≤ 4 * n)]
      dsimp only [xr]; push_cast; field_simp [ne_of_gt hnpos]; ring
    have hcast2 : ((n + b - a - (j0 + K) : ℕ) : ℝ) = (n : ℝ) * (1 - xr) + ((b : ℝ) - (a : ℝ)) := by
      rw [Nat.cast_sub (by omega : j0 + K ≤ n + b - a), Nat.cast_sub (by omega : a ≤ n + b)]
      dsimp only [xr]; push_cast; field_simp [ne_of_gt hnpos]; ring
    have hcast3 : ((j0 + K + 1 : ℕ) : ℝ) = (n : ℝ) * xr + 1 := by
      dsimp only [xr]; push_cast; field_simp [ne_of_gt hnpos]
    have hcast4 : ((2 * n - a - (j0 + K) - 1 : ℕ) : ℝ) = (n : ℝ) * (2 - xr) - ((a : ℝ) + 1) := by
      rw [show 2 * n - a - (j0 + K) - 1 = 2 * n - (j0 + K) - (a + 1) by omega,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [xr]; push_cast; field_simp [ne_of_gt hnpos]
    rw [hcast1, hcast2, hcast3, hcast4]
    have hq_gap : 1 - 2 * (xr - alphaVal) ≤ q - 1 / Real.sqrt (n : ℝ) := by
      dsimp only [q]
      have : 2 * ((M : ℝ) - 2) / Real.sqrt (n : ℝ) ≤ 2 * (xr - alphaVal) := by
        have := mul_le_mul_of_nonneg_left (show ((M : ℝ) - 2) / Real.sqrt (n : ℝ) ≤ xr - alphaVal by linarith) (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (((M : ℝ) - 2) / Real.sqrt (n : ℝ)) = 2 * ((M : ℝ) - 2) / Real.sqrt (n : ℝ) by ring]
      have hM_ineq : ((M : ℝ) + 1) / Real.sqrt (n : ℝ) ≤ 2 * ((M : ℝ) - 2) / Real.sqrt (n : ℝ) := by
        apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hsnpos)
      linarith [show ((M : ℝ) + 1) / Real.sqrt (n : ℝ) = (M : ℝ) / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) by ring]
    have hquad2 : (4 - xr) * (1 - xr) ≤ (q - 1 / Real.sqrt (n : ℝ)) * (xr * (2 - xr)) := by
      have hden_xr : 0 < xr * (2 - xr) := mul_pos (by linarith) (by linarith)
      have h1 := (div_le_iff₀ hden_xr).1 hquad
      have h2 := mul_le_mul_of_nonneg_right hq_gap (le_of_lt hden_xr)
      linarith
    exact tail_ratio_right_alg (n : ℝ) (a : ℝ) (b : ℝ) (Real.sqrt (n : ℝ)) q xr
      hnpos hsnpos hsq_n (Nat.cast_nonneg a) (Nat.cast_nonneg b)
      (by exact_mod_cast (show a + 1 < n by omega)) hq_pos hq_lt1 (by linarith) hxr_hi hsqb_lt hquad2
  · set xl : ℝ := ((j0 - K - 1 : ℕ) : ℝ) / (n : ℝ)
    have hxl_hi : xl ≤ alphaVal - ((M : ℝ) - 2) / Real.sqrt (n : ℝ) := by
      dsimp only [xl]; rw [div_le_iff₀ hnpos]
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
      have h1sn : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hnpos)]; exact_mod_cast (show 1 ≤ n by omega)
      have hcast : ((j0 - K - 1 : ℕ) : ℝ) = (j0 : ℝ) - (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j0 - K), Nat.cast_sub (by omega : K ≤ j0)]; simp
      have hmul : (alphaVal - ((M : ℝ) - 2) / Real.sqrt (n : ℝ)) * (n : ℝ) =
          alphaVal * (n : ℝ) - ((M : ℝ) - 2) * Real.sqrt (n : ℝ) := by
        field_simp [ne_of_gt hsnpos]; linear_combination ((M : ℝ) - 2) * hsq
      rw [hcast]; linarith
    have hxl_lo : (6 / 10 : ℝ) ≤ xl := by
      dsimp only [xl]; rw [le_div_iff₀ hnpos]
      have hcast : ((j0 - K - 1 : ℕ) : ℝ) = (j0 : ℝ) - (K : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j0 - K), Nat.cast_sub (by omega : K ≤ j0)]; simp
      have ha_n : (7 / 10 : ℝ) * (n : ℝ) < alphaVal * (n : ℝ) := mul_lt_mul_of_pos_right ha1 hnpos
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      rw [hcast]; linarith
    have hquad := ratio_left_quad hxl_lo (by linarith)
    have hcast1 : ((j0 - K : ℕ) : ℝ) = (n : ℝ) * xl + 1 := by
      rw [show j0 - K = (j0 - K - 1) + 1 by omega]; dsimp only [xl]; push_cast; field_simp [ne_of_gt hnpos]
    have hcast2 : ((2 * n - a - (j0 - K - 1) - 1 : ℕ) : ℝ) = (n : ℝ) * (2 - xl) - ((a : ℝ) + 1) := by
      rw [show 2 * n - a - (j0 - K - 1) - 1 = 2 * n - (j0 - K - 1) - (a + 1) by omega,
          Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [xl]; push_cast; field_simp [ne_of_gt hnpos]
    have hcast3 : ((4 * n - 2 * a - (j0 - K - 1) : ℕ) : ℝ) = (n : ℝ) * (4 - xl) - 2 * (a : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [xl]; push_cast; field_simp [ne_of_gt hnpos]; ring
    have hcast4 : ((n + b - a - (j0 - K - 1) : ℕ) : ℝ) = (n : ℝ) * (1 - xl) + ((b : ℝ) - (a : ℝ)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      dsimp only [xl]; push_cast; field_simp [ne_of_gt hnpos]; ring
    rw [hcast1, hcast2, hcast3, hcast4]
    have hq_gap : 1 - 2 * (alphaVal - xl) ≤ q - 1 / Real.sqrt (n : ℝ) := by
      dsimp only [q]
      have : 2 * ((M : ℝ) - 2) / Real.sqrt (n : ℝ) ≤ 2 * (alphaVal - xl) := by
        have := mul_le_mul_of_nonneg_left (show ((M : ℝ) - 2) / Real.sqrt (n : ℝ) ≤ alphaVal - xl by linarith) (by norm_num : (0 : ℝ) ≤ 2)
        linarith [show 2 * (((M : ℝ) - 2) / Real.sqrt (n : ℝ)) = 2 * ((M : ℝ) - 2) / Real.sqrt (n : ℝ) by ring]
      have hM_ineq : ((M : ℝ) + 1) / Real.sqrt (n : ℝ) ≤ 2 * ((M : ℝ) - 2) / Real.sqrt (n : ℝ) := by
        apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hsnpos)
      linarith [show ((M : ℝ) + 1) / Real.sqrt (n : ℝ) = (M : ℝ) / Real.sqrt (n : ℝ) + 1 / Real.sqrt (n : ℝ) by ring]
    have hquad2 : xl * (2 - xl) ≤ (q - 1 / Real.sqrt (n : ℝ)) * ((4 - xl) * (1 - xl)) := by
      have hden_xl : 0 < (4 - xl) * (1 - xl) := mul_pos (by linarith) (by linarith)
      have h1 := (div_le_iff₀ hden_xl).1 hquad
      have h2 := mul_le_mul_of_nonneg_right hq_gap (le_of_lt hden_xl)
      linarith
    exact tail_ratio_left_alg (n : ℝ) (a : ℝ) (b : ℝ) (Real.sqrt (n : ℝ)) q xl
      hnpos hsnpos hsq_n (Nat.cast_nonneg a) (Nat.cast_nonneg b)
      (by exact_mod_cast (show 10 * a ≤ n by omega))
      (by exact_mod_cast (show b ≤ n by omega)) hq_pos hq_lt1 hxl_lo (by linarith) hsqb_lt hquad2

-- Standalone Lemma 2: Tail bound for Tterm_ab
lemma tail_bound_ab (a b M : ℕ) (hM5 : 5 ≤ M) :
    ∀ᶠ n : ℕ in atTop,
      a + b + 2 ≤ n ∧
      Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) < Nat.floor (alphaVal * (n : ℝ)) ∧
      Nat.floor (alphaVal * (n : ℝ)) + Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) ≤ n + b - a ∧
      (∑ j ∈ Ico 0 (Nat.floor (alphaVal * (n : ℝ)) - Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))), Tterm_ab a b n j +
       ∑ j ∈ Icc (Nat.floor (alphaVal * (n : ℝ)) + Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ)) + 1) (n + b - a),
         Tterm_ab a b n j) / ((c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n) ≤
        (4 : ℝ) * (R_ab a b + 2) / (M : ℝ) := by
  have hc0pos := c0Val_pos
  have hdpos := dVal_pos
  have hRpos := R_ab_pos a b
  have ⟨hA1, _⟩ := AVal_bounds
  have ⟨ha1, ha2⟩ := alphaVal_bounds
  have hlim_M : Tendsto (fun n : ℕ => ((M : ℝ) * Real.sqrt (n : ℝ) + (a : ℝ) + (b : ℝ) + 10) / (n : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (M : ℝ) * ((1 : ℝ) / Real.sqrt (n : ℝ)) + ((a : ℝ) + (b : ℝ) + 10) / (n : ℝ)) atTop (nhds 0) := by
      have ha : Tendsto (fun n : ℕ => (M : ℝ) * ((1 : ℝ) / Real.sqrt (n : ℝ))) atTop (nhds ((M : ℝ) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
      have hb : Tendsto (fun n : ℕ => ((a : ℝ) + (b : ℝ) + 10) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hab := ha.add hb
      rw [mul_zero, add_zero] at hab
      exact hab
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
    field_simp [ne_of_gt hnpos, ne_of_gt (Real.sqrt_pos.2 hnpos)]
    linear_combination (M : ℝ) * hsq.symm
  have hev_small : ∀ᶠ n : ℕ in atTop, ((M : ℝ) * Real.sqrt (n : ℝ) + (a : ℝ) + (b : ℝ) + 10) / (n : ℝ) < 1 / 10 :=
    hlim_M.eventually (gt_mem_nhds (by norm_num))
  have hev_sqrt : ∀ᶠ n : ℕ in atTop, (20 * ((a : ℝ) + (b : ℝ) + 10)) / Real.sqrt (n : ℝ) < 1 :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds (by norm_num))
  have hev_Msqrt : ∀ᶠ n : ℕ in atTop, (M : ℝ) / Real.sqrt (n : ℝ) < 1 / 2 :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop (100 * a + 100 * b + 1000), hev_small, hev_sqrt, hev_Msqrt,
    tendsto_window_unif M (by omega) (1 / 4) (by norm_num),
    tendsto_Tterm_ab_ratio a b M (by omega) (1 / 4) (by norm_num)] with n hn hsm hsqb hMs hw hr
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hMsn_lt : (M : ℝ) * Real.sqrt (n : ℝ) + (a : ℝ) + (b : ℝ) + 10 < (1 / 10 : ℝ) * n := by
    have := (div_lt_iff₀ hnpos).1 hsm; linarith
  set j0 := Nat.floor (alphaVal * (n : ℝ))
  set K := Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))
  have hK_le : (K : ℝ) ≤ (M : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hK_gt : (M : ℝ) * Real.sqrt (n : ℝ) - 1 < (K : ℝ) := Nat.sub_one_lt_floor _
  have hj0_le : (j0 : ℝ) ≤ alphaVal * (n : ℝ) := Nat.floor_le (by positivity)
  have hj0_gt : alphaVal * (n : ℝ) - 1 < (j0 : ℝ) := Nat.sub_one_lt_floor _
  have hK_lt_j0 : K < j0 := by
    have : (K : ℝ) < (j0 : ℝ) := by
      have ha_n : (7 / 10 : ℝ) * (n : ℝ) < alphaVal * (n : ℝ) := mul_lt_mul_of_pos_right ha1 hnpos
      have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    exact_mod_cast this
  have hj0K_le : j0 + K + 2 ≤ n + b - a := by
    have : (j0 : ℝ) + (K : ℝ) + 2 + (a : ℝ) ≤ (n : ℝ) + (b : ℝ) := by
      have ha_n : alphaVal * (n : ℝ) < (3 / 4 : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right ha2 hnpos
      have : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
      linarith
    have hN : j0 + K + 2 + a ≤ n + b := by exact_mod_cast this
    omega
  refine ⟨by omega, hK_lt_j0, by omega, ?_⟩
  set scaleN := (c0Val / (n : ℝ)) * (dVal / 2) ^ n
  have hscale_rel : (c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n = Real.sqrt (n : ℝ) * scaleN := by
    dsimp only [scaleN]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
    field_simp [ne_of_gt hnpos, ne_of_gt hsnpos]
    nlinarith [hsq]
  have hEndVal : ∀ j : ℕ, |(j : ℝ) - alphaVal * (n : ℝ)| ≤ (M : ℝ) * Real.sqrt (n : ℝ) + 2 →
      Tterm_ab a b n j ≤ 2 * (R_ab a b + 1) * scaleN := by
    intro j hj
    have ⟨hj1, hjn, hwe⟩ := hw j hj
    have hre := hr j hj
    have hTpos : 0 < Tterm n j := by
      unfold Tterm
      have h1 : 0 < Nat.choose (4 * n) j := Nat.choose_pos (by omega)
      have h2 : 0 < Nat.choose (2 * n - j - 1) (n - 1) := Nat.choose_pos (by omega)
      positivity
    have hexp1 : Real.exp (-AVal * (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ)) ^ 2) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have := sq_nonneg (((j : ℝ) - alphaVal * (n : ℝ)) / Real.sqrt (n : ℝ))
      nlinarith
    have hTle : Tterm n j / scaleN ≤ 5 / 4 := by linarith [(abs_le.1 hwe).2]
    have hRle : Tterm_ab a b n j / Tterm n j ≤ R_ab a b + 1 / 4 := by linarith [(abs_le.1 hre).2]
    have hdiv : Tterm_ab a b n j / scaleN = (Tterm_ab a b n j / Tterm n j) * (Tterm n j / scaleN) := by
      field_simp [ne_of_gt hTpos]
    have hle : Tterm_ab a b n j / scaleN ≤ 2 * (R_ab a b + 1) := by
      rw [hdiv]
      have hprod := mul_le_mul hRle hTle (div_nonneg (le_of_lt hTpos) (by positivity)) (by positivity)
      linarith
    exact (div_le_iff₀ (by positivity : 0 < scaleN)).1 hle
  set q : ℝ := 1 - (M : ℝ) / Real.sqrt (n : ℝ)
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have : 0 < (M : ℝ) / Real.sqrt (n : ℝ) := div_pos hMpos hsnpos
    linarith
  have ⟨hR_ratio, hL_ratio⟩ := tail_bound_ab_ratios a b M n hM5 hn hsm hsqb hMs
  have hRightTail : ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j ≤
      Tterm_ab a b n (j0 + K) / (1 - q) := by
    have hbij : ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j =
        ∑ i ∈ range (n + b - a - (j0 + K)), Tterm_ab a b n (j0 + K + 1 + i) := by
      refine sum_bij (fun j _ => j - (j0 + K + 1)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Icc] at hj₁ hj₂; omega
      · intro i hi; rw [mem_range] at hi
        refine ⟨j0 + K + 1 + i, ?_, by omega⟩
        simp only [mem_Icc]; omega
      · intro j hj; simp only [mem_Icc] at hj; congr 1; omega
    rw [hbij]
    have hstep : ∀ i, i + 1 < n + b - a - (j0 + K) →
        Tterm_ab a b n (j0 + K + 1 + (i + 1)) ≤ q * Tterm_ab a b n (j0 + K + 1 + i) := by
      intro i hi
      have h1 := Tterm_ab_step_eq a b n (j0 + K + 1 + i) (by omega) (by omega) (by omega) (by omega)
      have h2 := Tterm_ab_ratio_antitone a b n (j0 + K) (j0 + K + 1 + i) (by omega) (by omega) (by omega)
      rw [show j0 + K + 1 + (i + 1) = (j0 + K + 1 + i) + 1 by omega, h1, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_trans h2 hR_ratio) (Tterm_ab_nonneg _ _ _ _)
    have hf0 : Tterm_ab a b n (j0 + K + 1 + 0) ≤ Tterm_ab a b n (j0 + K) := by
      have h1 := Tterm_ab_step_eq a b n (j0 + K) (by omega) (by omega) (by omega) (by omega)
      simp only [add_zero]
      rw [h1]
      have := mul_le_mul_of_nonneg_left (le_trans hR_ratio (le_of_lt hq_lt1)) (Tterm_ab_nonneg a b n (j0 + K))
      linarith
    calc ∑ i ∈ range (n + b - a - (j0 + K)), Tterm_ab a b n (j0 + K + 1 + i)
        ≤ Tterm_ab a b n (j0 + K + 1 + 0) / (1 - q) :=
          geom_sum_le_of_step (le_of_lt hq_pos) hq_lt1 _ (Tterm_ab_nonneg _ _ _ _) hstep
      _ ≤ Tterm_ab a b n (j0 + K) / (1 - q) :=
          div_le_div_of_nonneg_right hf0 (by linarith)
  have hLeftTail : ∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j ≤
      Tterm_ab a b n (j0 - K) / (1 - q) := by
    have hbij : ∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j =
        ∑ i ∈ range (j0 - K), Tterm_ab a b n (j0 - K - 1 - i) := by
      refine sum_bij (fun j _ => j0 - K - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Ico] at hj₁ hj₂; omega
      · intro i hi; rw [mem_range] at hi
        refine ⟨j0 - K - 1 - i, ?_, by omega⟩
        simp only [mem_Ico]; omega
      · intro j hj; simp only [mem_Ico] at hj; congr 1; omega
    rw [hbij]
    have hleft_step : ∀ j < j0 - K, Tterm_ab a b n j ≤ q * Tterm_ab a b n (j + 1) := by
      intro j hj
      have h1 := Tterm_ab_step_eq a b n j (by omega) (by omega) (by omega) (by omega)
      have h2 := Tterm_ab_ratio_antitone a b n j (j0 - K - 1) (by omega) (by omega) (by omega)
      set r1 := ((4 * n - 2 * a - j : ℕ) : ℝ) * ((n + b - a - j : ℕ) : ℝ) /
        (((j + 1 : ℕ) : ℝ) * ((2 * n - a - j - 1 : ℕ) : ℝ))
      set r0 := ((4 * n - 2 * a - (j0 - K - 1) : ℕ) : ℝ) * ((n + b - a - (j0 - K - 1) : ℕ) : ℝ) /
        (((j0 - K : ℕ) : ℝ) * ((2 * n - a - (j0 - K - 1) - 1 : ℕ) : ℝ))
      have hr0_pos : 0 < r0 := by
        dsimp only [r0]
        have : 0 < 4 * n - 2 * a - (j0 - K - 1) := by omega
        have : 0 < n + b - a - (j0 - K - 1) := by omega
        have : 0 < j0 - K := by omega
        have : 0 < 2 * n - a - (j0 - K - 1) - 1 := by omega
        positivity
      have hr0_le_r1 : r0 ≤ r1 := by
        have h2' := h2; rw [show j0 - K - 1 + 1 = j0 - K by omega] at h2'; exact h2'
      have hinv_le : 1 / r1 ≤ q := by
        have hinv0 : 1 / r0 ≤ q := by
          have : 1 / r0 = (((j0 - K : ℕ) : ℝ) * ((2 * n - a - (j0 - K - 1) - 1 : ℕ) : ℝ) /
              (((4 * n - 2 * a - (j0 - K - 1) : ℕ) : ℝ) * ((n + b - a - (j0 - K - 1) : ℕ) : ℝ))) := by
            dsimp only [r0]; rw [one_div_div]
          rw [this]; exact hL_ratio
        exact le_trans (one_div_le_one_div_of_le hr0_pos hr0_le_r1) hinv0
      have hr1_pos : 0 < r1 := lt_of_lt_of_le hr0_pos hr0_le_r1
      have hT_eq : Tterm_ab a b n j = (1 / r1) * Tterm_ab a b n (j + 1) := by
        rw [h1]; field_simp [ne_of_gt hr1_pos]
      rw [hT_eq]
      exact mul_le_mul_of_nonneg_right hinv_le (Tterm_ab_nonneg _ _ _ _)
    have hstep : ∀ i, i + 1 < j0 - K →
        Tterm_ab a b n (j0 - K - 1 - (i + 1)) ≤ q * Tterm_ab a b n (j0 - K - 1 - i) := by
      intro i hi
      have h := hleft_step (j0 - K - 1 - (i + 1)) (by omega)
      rwa [show j0 - K - 1 - (i + 1) + 1 = j0 - K - 1 - i by omega] at h
    have hf0 : Tterm_ab a b n (j0 - K - 1 - 0) ≤ Tterm_ab a b n (j0 - K) := by
      have h := hleft_step (j0 - K - 1) (by omega)
      rw [show j0 - K - 1 + 1 = j0 - K by omega] at h
      have := mul_le_mul_of_nonneg_right (le_of_lt hq_lt1) (Tterm_ab_nonneg a b n (j0 - K))
      simpa using le_trans h (by linarith)
    calc ∑ i ∈ range (j0 - K), Tterm_ab a b n (j0 - K - 1 - i)
        ≤ Tterm_ab a b n (j0 - K - 1 - 0) / (1 - q) :=
          geom_sum_le_of_step (le_of_lt hq_pos) hq_lt1 _ (Tterm_ab_nonneg _ _ _ _) hstep
      _ ≤ Tterm_ab a b n (j0 - K) / (1 - q) :=
          div_le_div_of_nonneg_right hf0 (by linarith)
  have h1q : 1 - q = (M : ℝ) / Real.sqrt (n : ℝ) := by dsimp only [q]; ring
  have hEndR : Tterm_ab a b n (j0 + K) ≤ 2 * (R_ab a b + 1) * scaleN := by
    apply hEndVal; push_cast; rw [abs_le]; constructor <;> linarith
  have hEndL : Tterm_ab a b n (j0 - K) ≤ 2 * (R_ab a b + 1) * scaleN := by
    apply hEndVal
    rw [Nat.cast_sub (by omega : K ≤ j0), abs_le]; constructor <;> linarith
  rw [hscale_rel]
  have hscale_pos : 0 < Real.sqrt (n : ℝ) * scaleN := by positivity
  rw [div_le_iff₀ hscale_pos]
  have hsum_le : ∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j +
      ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j ≤
      4 * (R_ab a b + 1) * scaleN / (1 - q) := by
    have h1 := le_trans hLeftTail (div_le_div_of_nonneg_right hEndL (by linarith))
    have h2 := le_trans hRightTail (div_le_div_of_nonneg_right hEndR (by linarith))
    linarith [show 2 * (R_ab a b + 1) * scaleN / (1 - q) + 2 * (R_ab a b + 1) * scaleN / (1 - q) =
      4 * (R_ab a b + 1) * scaleN / (1 - q) by ring]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hrhs_eq : 4 * (R_ab a b + 1) * scaleN / (1 - q) =
      (4 * (R_ab a b + 1) / (M : ℝ)) * (Real.sqrt (n : ℝ) * scaleN) := by
    rw [h1q]; field_simp [ne_of_gt hMpos, ne_of_gt hsnpos]
  rw [hrhs_eq] at hsum_le
  have h4le : 4 * (R_ab a b + 1) / (M : ℝ) ≤ 4 * (R_ab a b + 2) / (M : ℝ) := by
    apply div_le_div_of_nonneg_right (by linarith) (le_of_lt hMpos)
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right h4le (le_of_lt hscale_pos))

-- Standalone Theorem 3: Complete asymptotic for C_sum (2 * n - a) (n - b)!
theorem tendsto_C_sum_ab (a b : ℕ) :
    Tendsto (fun n : ℕ =>
      (C_sum_loc (2 * n - a) (n - b) : ℝ) / ((c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n))
      atTop (nhds (R_ab a b * (2 * Iinf))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hc0pos := c0Val_pos
  have hdpos := dVal_pos
  have hRpos := R_ab_pos a b
  have hM_ev1 : ∀ᶠ M : ℕ in atTop, |gaussInt (M : ℝ) - Iinf| < ε / (6 * R_ab a b) := by
    rcases (Metric.tendsto_atTop.1 tendsto_gaussInt_Iinf) (ε / (6 * R_ab a b)) (by positivity) with ⟨N0, hN0⟩
    refine eventually_atTop.2 ⟨N0, fun M hM => ?_⟩
    simpa [Real.dist_eq] using hN0 M hM
  have hM_ev2 : ∀ᶠ M : ℕ in atTop, (4 : ℝ) * (R_ab a b + 2) / (M : ℝ) < ε / 3 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity))
  rcases ((eventually_ge_atTop 5).and (hM_ev1.and hM_ev2)).exists with ⟨M, hM5, hM_int, hM_tail⟩
  rcases (Metric.tendsto_atTop.1 (tendsto_window_ab a b M (by omega))) (ε / 3) (by positivity) with ⟨N1, hN1⟩
  rcases eventually_atTop.1 (tail_bound_ab a b M hM5) with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  rcases hN2 n (le_trans (le_max_right _ _) hn) with ⟨hn_ab, hK_j0, hj0K_le, htail_le⟩
  set j0 := Nat.floor (alphaVal * (n : ℝ))
  set K := Nat.floor ((M : ℝ) * Real.sqrt (n : ℝ))
  set scale := (c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n
  have hsplit_all : (C_sum_loc (2 * n - a) (n - b) : ℝ) =
      (∑ j ∈ Icc (j0 - K) (j0 + K), Tterm_ab a b n j) +
      (∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j + ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j) := by
    rw [C_sum_loc_eq_sum_Tterm_ab a b n hn_ab]
    have hset : range (n + b - a + 1) = Icc (j0 - K) (j0 + K) ∪ (Ico 0 (j0 - K) ∪ Icc (j0 + K + 1) (n + b - a)) := by
      ext j; simp only [mem_range, mem_union, mem_Icc, mem_Ico]; omega
    have hd1 : Disjoint (Ico 0 (j0 - K)) (Icc (j0 + K + 1) (n + b - a)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Ico, mem_Icc] at h1 h2; omega
    have hd2 : Disjoint (Icc (j0 - K) (j0 + K)) (Ico 0 (j0 - K) ∪ Icc (j0 + K + 1) (n + b - a)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_union, mem_Icc, mem_Ico] at h1 h2; omega
    rw [hset, sum_union hd2, sum_union hd1]
  rw [Real.dist_eq] at h1 ⊢
  rw [hsplit_all, add_div]
  have htail_nn : 0 ≤ (∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j +
      ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j) / scale := by
    apply div_nonneg
    · apply add_nonneg <;> (apply sum_nonneg; intro j _; exact Tterm_ab_nonneg _ _ _ _)
    · dsimp only [scale]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
  have hint_err : |R_ab a b * (2 * gaussInt (M : ℝ)) - R_ab a b * (2 * Iinf)| < ε / 3 := by
    rw [show R_ab a b * (2 * gaussInt (M : ℝ)) - R_ab a b * (2 * Iinf) =
        (2 * R_ab a b) * (gaussInt (M : ℝ) - Iinf) by ring, abs_mul, abs_of_pos (by positivity)]
    have h := mul_lt_mul_of_pos_left hM_int (show 0 < 2 * R_ab a b by positivity)
    have hsimp : 2 * R_ab a b * (ε / (6 * R_ab a b)) = ε / 3 := by
      field_simp [ne_of_gt hRpos]; ring
    linarith
  have hdecomp : (∑ j ∈ Icc (j0 - K) (j0 + K), Tterm_ab a b n j) / scale +
        (∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j + ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j) / scale -
        R_ab a b * (2 * Iinf) =
      ((∑ j ∈ Icc (j0 - K) (j0 + K), Tterm_ab a b n j) / scale - R_ab a b * (2 * gaussInt (M : ℝ))) +
      (R_ab a b * (2 * gaussInt (M : ℝ)) - R_ab a b * (2 * Iinf)) +
      (∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j + ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j) / scale := by ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (((∑ j ∈ Icc (j0 - K) (j0 + K), Tterm_ab a b n j) / scale - R_ab a b * (2 * gaussInt (M : ℝ))) +
     (R_ab a b * (2 * gaussInt (M : ℝ)) - R_ab a b * (2 * Iinf)))
    ((∑ j ∈ Ico 0 (j0 - K), Tterm_ab a b n j + ∑ j ∈ Icc (j0 + K + 1) (n + b - a), Tterm_ab a b n j) / scale)
  have htri2 := abs_add_le
    ((∑ j ∈ Icc (j0 - K) (j0 + K), Tterm_ab a b n j) / scale - R_ab a b * (2 * gaussInt (M : ℝ)))
    (R_ab a b * (2 * gaussInt (M : ℝ)) - R_ab a b * (2 * Iinf))
  rw [abs_of_nonneg htail_nn] at htri1
  linarith

end OMA.A292692Asymp1

namespace OMA.A292692Contract
open OMA.S_oeis_a292692 Finset Filter Topology

-- Shared definitions (matching Modules 1-4)
def tcCoeff (m : ℕ) : ℚ := (Nat.choose (2 * m) m : ℚ) / 4 ^ m

def P_fn (m : ℕ) (k : ℕ) : ℚ := ∏ i ∈ range m, ((k : ℚ) + 2 * (i : ℚ) + 1)

def tc_fn (m : ℕ) (k : ℕ) : ℚ := tcCoeff m * P_fn m k

def delta (r : ℕ) (f : ℕ → ℚ) : ℚ :=
  (∑ i ∈ range (r + 1), (-1 : ℚ) ^ (r - i) * (Nat.choose r i : ℚ) * f i) /
    (Nat.factorial r : ℚ)

def C_sum (m r : ℕ) : ℕ :=
  ∑ j ∈ range (m - r + 1), Nat.choose (2 * m) j * Nat.choose (m - j - 1) (r - 1)

def S_fn (m r : ℕ) : ℚ := 2 * (m : ℚ) * tcCoeff m * delta r (P_fn m)

def termU (m r j : ℕ) : ℚ :=
  (tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) *
    delta r (fun k => P_fn j k * P_fn (m - j) k)) / S_fn m r

noncomputable def uVal : ℝ := (1 + Real.sqrt 17) / 8
noncomputable def alphaVal : ℝ := (7 - Real.sqrt 17) / 4
noncomputable def dVal : ℝ := (51 * Real.sqrt 17 - 107) / 4

noncomputable def R_ab (a b : ℕ) : ℝ :=
  ((4 - alphaVal) / 4) ^ (2 * a) * (1 - alphaVal) ^ a / ((1 - alphaVal) ^ b * (2 - alphaVal) ^ a)

-- Basic algebraic facts on uVal, alphaVal, dVal, R_ab
lemma sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma sqrt17_bounds : (412 / 100 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 413 / 100 := by
  have hsq := sqrt17_sq
  have hnn : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg 17
  constructor <;> nlinarith

lemma uVal_bounds : (3 / 5 : ℝ) < uVal ∧ uVal < 7 / 10 := by
  unfold uVal
  have ⟨h1, h2⟩ := sqrt17_bounds
  constructor <;> linarith

lemma uVal_sq_eq : 4 * uVal ^ 2 - uVal - 1 = 0 := by
  unfold uVal
  have hsq := sqrt17_sq
  nlinarith

lemma uVal_sq_lt : uVal ^ 2 < 5 / 12 := by
  have hu := uVal_sq_eq
  have ⟨h1, h2⟩ := uVal_bounds
  have hu2 : uVal < 2 / 3 := by
    unfold uVal
    have hsq := sqrt17_sq
    have hnn := Real.sqrt_nonneg 17
    nlinarith
  linarith

lemma alphaVal_eq_u : alphaVal = 2 - 2 * uVal := by
  unfold alphaVal uVal; ring

lemma dVal_gt_257 : (257 / 10 : ℝ) < dVal := by
  unfold dVal
  have ⟨h1, _⟩ := sqrt17_bounds
  linarith

lemma dVal_pos : 0 < dVal := by linarith [dVal_gt_257]

lemma R_ab_u_identities :
    ((4 - alphaVal) / 4) ^ 2 * (1 - alphaVal) / (2 - alphaVal) = (1 - uVal ^ 2) / 4 ∧
    1 / (2 * (1 - alphaVal)) = uVal / (1 - uVal) := by
  have ⟨hu1, hu2⟩ := uVal_bounds
  have hsq := uVal_sq_eq
  rw [alphaVal_eq_u]
  have h1 : 4 - (2 - 2 * uVal) = 2 + 2 * uVal := by ring
  have h2 : 1 - (2 - 2 * uVal) = 2 * uVal - 1 := by ring
  have h3 : 2 - (2 - 2 * uVal) = 2 * uVal := by ring
  rw [h1, h2, h3]
  constructor
  · have hden : 2 * uVal ≠ 0 := by linarith
    field_simp [hden]
    nlinarith [sq_nonneg uVal]
  · have hd1 : 2 * uVal - 1 ≠ 0 := by linarith
    have hd2 : 1 - uVal ≠ 0 := by linarith
    field_simp [hd1, hd2]
    linarith

lemma R_ab_scaled_eq (a b : ℕ) :
    (1 / 2 : ℝ) ^ b * R_ab a b = ((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b := by
  unfold R_ab
  have ⟨hid1, hid2⟩ := R_ab_u_identities
  rw [← hid1, ← hid2]
  have ⟨hu1, hu2⟩ := uVal_bounds
  have ha := alphaVal_eq_u
  have h1 : 1 - alphaVal ≠ 0 := by linarith
  have h2 : 2 - alphaVal ≠ 0 := by linarith
  rw [show ((4 - alphaVal) / 4) ^ (2 * a) = (((4 - alphaVal) / 4) ^ 2) ^ a by rw [pow_mul]]
  simp only [div_pow, mul_pow, one_pow]
  field_simp [h1, h2]

-- Elementary properties of tcCoeff
lemma tcCoeff_zero : tcCoeff 0 = 1 := by simp [tcCoeff]

lemma tcCoeff_one : tcCoeff 1 = 1 / 2 := by norm_num [tcCoeff]

lemma tcCoeff_pos (m : ℕ) : 0 < tcCoeff m := by
  unfold tcCoeff
  have h : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
  positivity

lemma tcCoeff_le_one (m : ℕ) : tcCoeff m ≤ 1 := by
  unfold tcCoeff
  rw [div_le_one (by positivity)]
  have h1 : Nat.choose (2 * m) m ≤ ∑ i ∈ range (2 * m + 1), Nat.choose (2 * m) i :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))
  have h2 : ∑ i ∈ range (2 * m + 1), Nat.choose (2 * m) i = 4 ^ m := by
    rw [Nat.sum_range_choose (2 * m), show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact_mod_cast (le_trans h1 (le_of_eq h2))

lemma tcCoeff_succ_eq (m : ℕ) :
    tcCoeff (m + 1) = ((2 * m + 1 : ℕ) : ℚ) / ((2 * m + 2 : ℕ) : ℚ) * tcCoeff m := by
  unfold tcCoeff
  have hN : (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m := by
    have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
    have hfac2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * (m + 1) - (m + 1) = m + 1 by omega] at hfac1
    rw [show 2 * m - m = m by omega] at hfac2
    have hf1 : Nat.factorial (2 * (m + 1)) = (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    have hf2 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
    have hmul : (Nat.factorial m * Nat.factorial m) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1)) =
        (Nat.factorial m * Nat.factorial m) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
      have hL : (m + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (Nat.factorial m * Nat.factorial m)) =
          (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m * (Nat.factorial m * Nat.factorial m)) := by
        calc (m + 1) * ((m + 1) * Nat.choose (2 * (m + 1)) (m + 1) * (Nat.factorial m * Nat.factorial m))
            = Nat.choose (2 * (m + 1)) (m + 1) * ((m + 1) * Nat.factorial m) * ((m + 1) * Nat.factorial m) := by ring
          _ = Nat.factorial (2 * (m + 1)) := by rw [← hf2]; exact hfac1
          _ = (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := hf1
          _ = (2 * m + 2) * (2 * m + 1) * (Nat.choose (2 * m) m * Nat.factorial m * Nat.factorial m) := by rw [← hfac2]
          _ = (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m * (Nat.factorial m * Nat.factorial m)) := by ring
      have hcancel1 := Nat.eq_of_mul_eq_mul_left (show 0 < m + 1 by omega) hL
      linarith
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos m)) hmul
  have hQ : ((m + 1 : ℕ) : ℚ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℚ) =
      2 * ((2 * m + 1 : ℕ) : ℚ) * (Nat.choose (2 * m) m : ℚ) := by exact_mod_cast hN
  have h4 : (4 : ℚ) ^ (m + 1) = 4 * (4 : ℚ) ^ m := by rw [pow_succ]; ring
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2m2 : ((2 * m + 2 : ℕ) : ℚ) = 2 * ((m + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [h4, h2m2]
  field_simp [hm1]
  linarith

lemma tcCoeff_antitone : Antitone tcCoeff := by
  apply antitone_nat_of_succ_le
  intro m
  rw [tcCoeff_succ_eq]
  have hle : ((2 * m + 1 : ℕ) : ℚ) / ((2 * m + 2 : ℕ) : ℚ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (show 2 * m + 1 ≤ 2 * m + 2 by omega)
  have := mul_le_mul_of_nonneg_right hle (le_of_lt (tcCoeff_pos m))
  linarith

lemma tcCoeff_succ_le_half (j : ℕ) : tcCoeff (j + 1) ≤ 1 / 2 := by
  calc tcCoeff (j + 1) ≤ tcCoeff 1 := tcCoeff_antitone (by omega)
    _ = 1 / 2 := tcCoeff_one

lemma tcCoeff_mul_mono : Monotone (fun m : ℕ => (m : ℚ) * tcCoeff m) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [tcCoeff_succ_eq]
  have h2m2 : ((2 * m + 2 : ℕ) : ℚ) = 2 * ((m + 1 : ℕ) : ℚ) := by push_cast; ring
  have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hrew : ((m + 1 : ℕ) : ℚ) * (((2 * m + 1 : ℕ) : ℚ) / ((2 * m + 2 : ℕ) : ℚ) * tcCoeff m) =
      (((2 * m + 1 : ℕ) : ℚ) / 2) * tcCoeff m := by
    rw [h2m2]; field_simp [hm1]
  rw [hrew]
  have hle : (m : ℚ) ≤ ((2 * m + 1 : ℕ) : ℚ) / 2 := by push_cast; linarith
  exact mul_le_mul_of_nonneg_right hle (le_of_lt (tcCoeff_pos m))

lemma tendsto_tcCoeff_shift_ratio (a : ℕ) :
    Tendsto (fun n : ℕ => (tcCoeff (2 * n - a) : ℝ) / (tcCoeff (2 * n) : ℝ)) atTop (nhds 1) := by
  induction a with
  | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with n
      simp [ne_of_gt (tcCoeff_pos (2 * n))]
  | succ a ih =>
      have hstep : Tendsto (fun n : ℕ =>
          ((2 * (2 * n - (a + 1)) + 2 : ℕ) : ℝ) / ((2 * (2 * n - (a + 1)) + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / (4 * (n : ℝ) - 2 * (a : ℝ) - 1)) atTop (nhds (1 + 0)) := by
          apply tendsto_const_nhds.add
          apply tendsto_const_nhds.div_atTop
          have hlin : Tendsto (fun n : ℕ => 4 * (n : ℝ)) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
          exact (hlin.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
        rw [add_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (a + 2)] with n hn
        have hsub : ((2 * (2 * n - (a + 1)) + 1 : ℕ) : ℝ) = 4 * (n : ℝ) - 2 * (a : ℝ) - 1 := by
          have : 2 * (2 * n - (a + 1)) + 1 + (2 * a + 1) = 4 * n := by omega
          have hR : ((2 * (2 * n - (a + 1)) + 1 : ℕ) : ℝ) + (2 * (a : ℝ) + 1) = 4 * (n : ℝ) := by
            exact_mod_cast this
          linarith
        have hsub2 : ((2 * (2 * n - (a + 1)) + 2 : ℕ) : ℝ) = 4 * (n : ℝ) - 2 * (a : ℝ) := by
          have : 2 * (2 * n - (a + 1)) + 2 + 2 * a = 4 * n := by omega
          have hR : ((2 * (2 * n - (a + 1)) + 2 : ℕ) : ℝ) + 2 * (a : ℝ) = 4 * (n : ℝ) := by
            exact_mod_cast this
          linarith
        rw [hsub, hsub2]
        have hne : 4 * (n : ℝ) - 2 * (a : ℝ) - 1 ≠ 0 := by
          have : (a : ℝ) + 2 ≤ n := by exact_mod_cast hn
          linarith
        field_simp [hne]; ring
      have hprod := hstep.mul ih
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (a + 2)] with n hn
      have hsucc : 2 * n - a = (2 * n - (a + 1)) + 1 := by omega
      have heqQ := tcCoeff_succ_eq (2 * n - (a + 1))
      rw [← hsucc] at heqQ
      have heqR : (tcCoeff (2 * n - a) : ℝ) =
          (((2 * (2 * n - (a + 1)) + 1 : ℕ) : ℝ) / ((2 * (2 * n - (a + 1)) + 2 : ℕ) : ℝ)) *
            (tcCoeff (2 * n - (a + 1)) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) heqQ
        simpa using this
      have htc_ne : (tcCoeff (2 * n) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (tcCoeff_pos (2 * n)))
      have hd1 : ((2 * (2 * n - (a + 1)) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hd2 : ((2 * (2 * n - (a + 1)) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [heqR]; field_simp [htc_ne, hd1, hd2]

-- Stirling asymptotic for tcCoeff n: sqrt n * tcCoeff n → 1 / sqrt pi
lemma tendsto_tcCoeff_sqrt :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (tcCoeff n : ℝ)) atTop (nhds (1 / Real.sqrt Real.pi)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => by omega⟩
  have hst1 := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp h2n
  have hlim : Tendsto (fun n : ℕ => Stirling.stirlingSeq (2 * n) / (Stirling.stirlingSeq n) ^ 2)
      atTop (nhds (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2)) :=
    hst2.div (hst1.pow 2) (by positivity)
  have hval : Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ 2 = 1 / Real.sqrt Real.pi := by
    field_simp [ne_of_gt hpi]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hexp_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
  have hfac_ch : (Nat.choose (2 * n) n : ℝ) = (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
    have hN := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hN
    have hR : (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
        (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hN
    have hnf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff (pow_ne_zero 2 hnf)]
    linarith [show (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) ^ 2 =
      (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) by ring]
  have hst_n : (Nat.factorial n : ℝ) =
      Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    unfold Stirling.stirlingSeq
    have h1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
    have h2 : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero (ne_of_gt hnpos) hexp_ne)
    field_simp [h1, h2]
  have hst_2n : (Nat.factorial (2 * n) : ℝ) =
      Stirling.stirlingSeq (2 * n) * Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) * (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) := by
    unfold Stirling.stirlingSeq
    have h1 : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) ≠ 0 := by positivity
    have h2 : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) ≠ 0 :=
      pow_ne_zero (2 * n) (div_ne_zero (by positivity) hexp_ne)
    field_simp [h1, h2]
  have hsq4 : Real.sqrt (2 * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    push_cast
    rw [show 2 * (2 * (n : ℝ)) = 2 ^ 2 * (n : ℝ) by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
  have hsq2 : (Real.sqrt (2 * (n : ℝ))) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hpow2n : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      4 ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    push_cast
    rw [show (2 * (n : ℝ)) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) by ring,
        mul_pow, pow_mul (2 : ℝ), show (2 : ℝ) ^ 2 = 4 by norm_num, pow_mul', sq]
  have htcR : (tcCoeff n : ℝ) = (Nat.choose (2 * n) n : ℝ) / 4 ^ n := by
    unfold tcCoeff; push_cast; rfl
  rw [htcR, hfac_ch, hst_2n, hst_n, hsq4, hpow2n]
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    unfold Stirling.stirlingSeq; positivity
  have hpow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero (ne_of_gt hnpos) hexp_ne)
  have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
  rw [mul_pow, mul_pow, hsq2]
  field_simp [ne_of_gt hnpos, ne_of_gt hsnpos, ne_of_gt hst_pos, hpow_ne]
  linear_combination Stirling.stirlingSeq (2 * n) * hsqn.symm

lemma tendsto_tcCoeff_two_sqrt :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * (tcCoeff (2 * n) : ℝ)) atTop
      (nhds (1 / (Real.sqrt 2 * Real.sqrt Real.pi))) := by
  have h2n : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b; exact ⟨b, fun n hn => by omega⟩
  have h := (tendsto_tcCoeff_sqrt.comp h2n).div_const (Real.sqrt 2)
  have hval : 1 / Real.sqrt Real.pi / Real.sqrt 2 = 1 / (Real.sqrt 2 * Real.sqrt Real.pi) := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards with n
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]

-- Pure elementary lower bound on Nat.choose (5 * q) q for Range 2!
lemma choose_five_step (q : ℕ) (hq : 2 ≤ q) :
    10 * Nat.choose (5 * q) q ≤ Nat.choose (5 * (q + 1)) (q + 1) := by
  have hfac1 := Nat.choose_mul_factorial_mul_factorial (show q + 1 ≤ 5 * (q + 1) by omega)
  have hfac2 := Nat.choose_mul_factorial_mul_factorial (show q ≤ 5 * q by omega)
  rw [show 5 * (q + 1) - (q + 1) = 4 * q + 4 by omega] at hfac1
  rw [show 5 * q - q = 4 * q by omega] at hfac2
  have hf5 : Nat.factorial (5 * (q + 1)) =
      (5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1) * Nat.factorial (5 * q) := by
    rw [show 5 * (q + 1) = ((((5 * q + 1) + 1) + 1) + 1) + 1 by omega]
    simp only [Nat.factorial_succ]; ring
  have hf4 : Nat.factorial (4 * q + 4) =
      (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1) * Nat.factorial (4 * q) := by
    rw [show 4 * q + 4 = (((4 * q + 1) + 1) + 1) + 1 by omega]
    simp only [Nat.factorial_succ]; ring
  have hf1 : Nat.factorial (q + 1) = (q + 1) * Nat.factorial q := Nat.factorial_succ q
  have hident : Nat.choose (5 * (q + 1)) (q + 1) * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1)) =
      Nat.choose (5 * q) q * ((5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1)) := by
    have hmul : (Nat.factorial q * Nat.factorial (4 * q)) *
        (Nat.choose (5 * (q + 1)) (q + 1) * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1))) =
        (Nat.factorial q * Nat.factorial (4 * q)) *
        (Nat.choose (5 * q) q * ((5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1))) := by
      calc (Nat.factorial q * Nat.factorial (4 * q)) *
            (Nat.choose (5 * (q + 1)) (q + 1) * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1)))
          = Nat.choose (5 * (q + 1)) (q + 1) * ((q + 1) * Nat.factorial q) *
              ((4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1) * Nat.factorial (4 * q)) := by ring
        _ = Nat.factorial (5 * (q + 1)) := by rw [← hf1, ← hf4]; exact hfac1
        _ = (5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1) * Nat.factorial (5 * q) := hf5
        _ = (5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1) *
              (Nat.choose (5 * q) q * Nat.factorial q * Nat.factorial (4 * q)) := by rw [← hfac2]
        _ = (Nat.factorial q * Nat.factorial (4 * q)) *
              (Nat.choose (5 * q) q * ((5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1))) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul
  have hpoly : 10 * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1)) ≤
      (5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
    have hq1 : 11 * ((4 * (t + 2) + 4) * (4 * (t + 2) + 3)) ≤
        8 * ((5 * (t + 2) + 4) * (5 * (t + 2) + 3)) := by nlinarith
    have hq2 : 16 * ((4 * (t + 2) + 2) * (4 * (t + 2) + 1)) ≤
        11 * ((5 * (t + 2) + 2) * (5 * (t + 2) + 1)) := by nlinarith
    have hprod := Nat.mul_le_mul hq1 hq2
    have h2 : 2 * ((4 * (t + 2) + 4) * (4 * (t + 2) + 3) * (4 * (t + 2) + 2) * (4 * (t + 2) + 1)) ≤
        (5 * (t + 2) + 4) * (5 * (t + 2) + 3) * (5 * (t + 2) + 2) * (5 * (t + 2) + 1) := by
      have h88 : 88 * (2 * ((4 * (t + 2) + 4) * (4 * (t + 2) + 3) * (4 * (t + 2) + 2) * (4 * (t + 2) + 1))) ≤
          88 * ((5 * (t + 2) + 4) * (5 * (t + 2) + 3) * (5 * (t + 2) + 2) * (5 * (t + 2) + 1)) := by
        linarith
      exact Nat.le_of_mul_le_mul_left h88 (by norm_num)
    have h5 := Nat.mul_le_mul_left (5 * (t + 2 + 1)) h2
    linarith
  have hmul_le : (10 * Nat.choose (5 * q) q) * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1)) ≤
      Nat.choose (5 * (q + 1)) (q + 1) * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1)) := by
    rw [hident]
    calc (10 * Nat.choose (5 * q) q) * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1))
        = Nat.choose (5 * q) q * (10 * ((q + 1) * (4 * q + 4) * (4 * q + 3) * (4 * q + 2) * (4 * q + 1))) := by ring
      _ ≤ Nat.choose (5 * q) q * ((5 * q + 5) * (5 * q + 4) * (5 * q + 3) * (5 * q + 2) * (5 * q + 1)) :=
          Nat.mul_le_mul_left _ hpoly
  exact Nat.le_of_mul_le_mul_right hmul_le (by positivity)

lemma choose_five_lower (q : ℕ) (hq : 2 ≤ q) :
    10 ^ (q - 2) ≤ Nat.choose (5 * q) q := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 2 := ⟨q - 2, by omega⟩
  clear hq
  rw [Nat.add_sub_cancel]
  induction t with
  | zero => norm_num [Nat.choose]
  | succ t ih =>
      calc 10 ^ (t + 1) = 10 * 10 ^ t := by rw [pow_succ]; ring
        _ ≤ 10 * Nat.choose (5 * (t + 2)) (t + 2) := Nat.mul_le_mul_left 10 ih
        _ ≤ Nat.choose (5 * (t + 2 + 1)) (t + 2 + 1) := choose_five_step (t + 2) (by omega)
        _ = Nat.choose (5 * (t + 1 + 2)) (t + 1 + 2) := by rw [show t + 2 + 1 = t + 1 + 2 by omega]

lemma C_sum_pos (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) : 0 < C_sum m r := by
  unfold C_sum
  have h0 : 0 < Nat.choose (2 * m) 0 * Nat.choose (m - 0 - 1) (r - 1) := by
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero]
    exact Nat.choose_pos (by omega)
  exact lt_of_lt_of_le h0
    (single_le_sum (f := fun j => Nat.choose (2 * m) j * Nat.choose (m - j - 1) (r - 1))
      (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

lemma choose_mono_left_half (m j k : ℕ) (hjk : j ≤ k) (hkm : 2 * k ≤ m) :
    Nat.choose m j ≤ Nat.choose m k := by
  induction k with
  | zero =>
      have : j = 0 := by omega
      subst this; exact le_rfl
  | succ k ih =>
      rcases eq_or_lt_of_le hjk with rfl | hlt
      · exact le_rfl
      · have h1 := ih (by omega) (by omega)
        have hstep : Nat.choose m k ≤ Nat.choose m (k + 1) := by
          have hch := Nat.choose_succ_right_eq m k
          have hle : (k + 1) * Nat.choose m k ≤ (k + 1) * Nat.choose m (k + 1) := by
            calc (k + 1) * Nat.choose m k ≤ (m - k) * Nat.choose m k := Nat.mul_le_mul_right _ (by omega)
              _ = Nat.choose m k * (m - k) := Nat.mul_comm _ _
              _ = Nat.choose m (k + 1) * (k + 1) := hch.symm
              _ = (k + 1) * Nat.choose m (k + 1) := Nat.mul_comm _ _
          exact Nat.le_of_mul_le_mul_left hle (by omega)
        exact le_trans h1 hstep

-- Main contraction section parameterized by the proved results of Modules 1-4
section WithModules
variable
  (g : ℕ → ℕ → ℚ)
  (hg_zero : ∀ k, g k 0 = 1)
  (hg_succ : ∀ k m, g k (m + 1) =
    ((2 * m + k : ℕ) : ℚ) * g k m + ∑ r ∈ range (m + 1), g k r * g k (m - r))
  (hA_eq_g : ∀ n k, A258219 n k = g k n)
  (hconv : ∀ k m, 1 ≤ m → ∑ j ∈ range m, tc_fn j k * A258219 (m - j) k = 2 * (m : ℚ) * tc_fn m k)
  (hdelta_add : ∀ r f h, delta r (fun k => f k + h k) = delta r f + delta r h)
  (hdelta_const_mul : ∀ r c f, delta r (fun k => c * f k) = c * delta r f)
  (hdelta_sum : ∀ (s : Finset ℕ) (r : ℕ) (f : ℕ → ℕ → ℚ),
    delta r (fun k => ∑ a ∈ s, f a k) = ∑ a ∈ s, delta r (f a))
  (hdelta_const : ∀ c r, delta r (fun _ => c) = if r = 0 then c else 0)
  (hdelta_mul_linear : ∀ r c f,
    delta r (fun k => ((k : ℚ) + c) * f k) = (if r = 0 then 0 else delta (r - 1) f) + ((r : ℚ) + c) * delta r f)
  (hdelta_mul_mono_deg : ∀ (f g₁ g₂ : ℕ → ℚ) (d r : ℕ),
    (∀ i, d < i → delta i f = 0) → (∀ i, 0 ≤ delta i f) →
    (∀ s, r - d ≤ s → s ≤ r → delta s g₁ ≤ delta s g₂) →
    delta r (fun k => f k * g₁ k) ≤ delta r (fun k => f k * g₂ k))
  (hdelta_mul_mono : ∀ (f g₁ g₂ : ℕ → ℚ) (r : ℕ),
    (∀ i, 0 ≤ delta i f) → (∀ s, s ≤ r → delta s g₁ ≤ delta s g₂) →
    delta r (fun k => f k * g₁ k) ≤ delta r (fun k => f k * g₂ k))
  (hdelta_mul_nonneg : ∀ (f h : ℕ → ℚ) (r : ℕ),
    (∀ i, 0 ≤ delta i f) → (∀ i, 0 ≤ delta i h) → 0 ≤ delta r (fun k => f k * h k))
  (hdelta_P_nonneg : ∀ m r, 0 ≤ delta r (P_fn m))
  (hdelta_P_gt : ∀ m r, m < r → delta r (P_fn m) = 0)
  (hdelta_P_eq_C : ∀ m r, 1 ≤ r → r ≤ m →
    delta r (P_fn m) = (Nat.factorial m : ℚ) / ((Nat.factorial r : ℚ) * (2 : ℚ) ^ (m - r)) * (C_sum m r : ℚ))
  (hdelta_P_range1 : ∀ l j r, 2 + j ≤ r → 31 * r ≤ 20 * l → 5 * j ≤ 2 * r →
    delta r (fun k => P_fn j k * P_fn l k) ≤ ((4 : ℚ) / 5) ^ j * delta r (P_fn (l + j)))
  (hdelta_P_range2 : ∀ j l r,
    delta r (fun k => P_fn j k * P_fn l k) ≤
      2 * 4 ^ (j + l) * (Nat.factorial j : ℚ) * (Nat.factorial l : ℚ) / (Nat.factorial r : ℚ))
  (c0Val Iinf : ℝ)
  (hc0_pos : 0 < c0Val)
  (hIinf_pos : 0 < Iinf)
  (htendsto_C : ∀ a b : ℕ,
    Tendsto (fun n : ℕ => (C_sum (2 * n - a) (n - b) : ℝ) / ((c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n))
      atTop (nhds (R_ab a b * (2 * Iinf))))

include hg_zero hg_succ hA_eq_g hdelta_add hdelta_sum hdelta_const hdelta_mul_linear hdelta_mul_nonneg in
lemma delta_A258219_nonneg (m r : ℕ) : 0 ≤ delta r (fun k => A258219 m k) := by
  have hg_nn : ∀ m r, 0 ≤ delta r (fun k => g k m) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro r
        cases m with
        | zero =>
            have hfun : (fun k => g k 0) = (fun _ => (1 : ℚ)) := by ext k; exact hg_zero k
            rw [hfun, hdelta_const]
            split <;> norm_num
        | succ m =>
            have hfun : (fun k : ℕ => g k (m + 1)) =
                fun k : ℕ => (((k : ℚ) + (2 * (m : ℚ))) * g k m) + ∑ t ∈ range (m + 1), g k t * g k (m - t) := by
              ext k; rw [hg_succ]; push_cast; ring
            rw [hfun, hdelta_add, hdelta_mul_linear, hdelta_sum]
            apply add_nonneg
            · apply add_nonneg
              · split
                · exact le_rfl
                · exact ih m (by omega) (r - 1)
              · exact mul_nonneg (by positivity) (ih m (by omega) r)
            · apply sum_nonneg
              intro t ht; rw [mem_range] at ht
              exact hdelta_mul_nonneg (fun k => g k t) (fun k => g k (m - t)) r
                (ih t (by omega)) (ih (m - t) (by omega))
  have heq : (fun k => A258219 m k) = (fun k => g k m) := by ext k; exact hA_eq_g m k
  rw [heq]
  exact hg_nn m r

include hg_zero hg_succ hA_eq_g hdelta_add hdelta_sum hdelta_const hdelta_mul_linear hdelta_mul_nonneg in
lemma A258220_nonneg (m r : ℕ) : 0 ≤ A258220 m r :=
  delta_A258219_nonneg g hg_zero hg_succ hA_eq_g hdelta_add hdelta_sum hdelta_const hdelta_mul_linear hdelta_mul_nonneg m r

include hconv hdelta_add hdelta_const_mul hdelta_sum in
lemma T_add_conv_eq_S (m r : ℕ) (hm : 1 ≤ m) :
    A258220 m r + ∑ j ∈ Ico 1 m, tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) = S_fn m r := by
  have hfun : (fun k => A258219 m k + ∑ j ∈ Ico 1 m, tcCoeff j * (P_fn j k * A258219 (m - j) k)) =
      fun k => (2 * (m : ℚ) * tcCoeff m) * P_fn m k := by
    ext k
    have hc := hconv k m hm
    rw [show range m = insert 0 (Ico 1 m) by ext x; simp only [mem_range, mem_insert, mem_Ico]; omega,
        sum_insert (by simp)] at hc
    have h0 : tc_fn 0 k * A258219 (m - 0) k = A258219 m k := by
      simp [tc_fn, tcCoeff, P_fn]
    rw [h0] at hc
    have hsum_eq : ∑ j ∈ Ico 1 m, tcCoeff j * (P_fn j k * A258219 (m - j) k) =
        ∑ j ∈ Ico 1 m, tc_fn j k * A258219 (m - j) k := by
      apply sum_congr rfl; intro j _; unfold tc_fn; ring
    rw [hsum_eq, hc]; unfold tc_fn; ring
  have hd := congrArg (delta r) hfun
  rw [hdelta_add, hdelta_sum, hdelta_const_mul] at hd
  have hsum_d : ∑ j ∈ Ico 1 m, delta r (fun k => tcCoeff j * (P_fn j k * A258219 (m - j) k)) =
      ∑ j ∈ Ico 1 m, tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) := by
    apply sum_congr rfl; intro j _; exact hdelta_const_mul r (tcCoeff j) _
  rw [hsum_d] at hd
  exact hd

include hg_zero hg_succ hA_eq_g hconv hdelta_add hdelta_const_mul hdelta_sum hdelta_const
  hdelta_mul_linear hdelta_mul_nonneg hdelta_P_nonneg in
lemma T_le_S (m r : ℕ) (hm : 1 ≤ m) : A258220 m r ≤ S_fn m r := by
  have h := T_add_conv_eq_S hconv hdelta_add hdelta_const_mul hdelta_sum m r hm
  have hsum_nn : 0 ≤ ∑ j ∈ Ico 1 m, tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) := by
    apply sum_nonneg; intro j _
    apply mul_nonneg (le_of_lt (tcCoeff_pos j))
    exact hdelta_mul_nonneg (P_fn j) (fun k => A258219 (m - j) k) r (hdelta_P_nonneg j)
      (delta_A258219_nonneg g hg_zero hg_succ hA_eq_g hdelta_add hdelta_sum hdelta_const
        hdelta_mul_linear hdelta_mul_nonneg (m - j))
  linarith

include hdelta_P_eq_C in
lemma delta_P_pos (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) : 0 < delta r (P_fn m) := by
  rw [hdelta_P_eq_C m r hr hrm]
  have hCpos := C_sum_pos m r hr hrm
  positivity

include hdelta_P_eq_C in
lemma S_fn_pos (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) : 0 < S_fn m r := by
  unfold S_fn
  have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have htc := tcCoeff_pos m
  have hd := delta_P_pos hdelta_P_eq_C m r hr hrm
  positivity

-- Exact asymptotic of S_fn (2 * n) n * sqrt n / (dVal ^ n * n!)
include hdelta_P_eq_C hc0_pos htendsto_C in
lemma tendsto_S_main :
    Tendsto (fun n : ℕ => (S_fn (2 * n) n : ℝ) * Real.sqrt (n : ℝ) / (dVal ^ n * (Nat.factorial n : ℝ)))
      atTop (nhds (4 * c0Val * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) * (1 / Real.sqrt Real.pi) *
        (R_ab 0 0 * (2 * Iinf)))) := by
  have hlim := ((tendsto_const_nhds (x := 4 * c0Val)).mul tendsto_tcCoeff_two_sqrt).mul
    tendsto_tcCoeff_sqrt |>.mul (htendsto_C 0 0)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Nat.sub_zero]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (le_of_lt hnpos)
  have hdpos := dVal_pos
  have hS_eq : (S_fn (2 * n) n : ℝ) =
      4 * (n : ℝ) * (tcCoeff (2 * n) : ℝ) * (tcCoeff n : ℝ) * 2 ^ n * (Nat.factorial n : ℝ) * (C_sum (2 * n) n : ℝ) := by
    unfold S_fn
    rw [hdelta_P_eq_C (2 * n) n hn (by omega), show 2 * n - n = n by omega]
    have hfacN := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at hfacN
    have hfacR : (Nat.factorial (2 * n) : ℝ) =
        (tcCoeff n : ℝ) * 4 ^ n * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) := by
      have h1 : (Nat.choose (2 * n) n : ℝ) = (tcCoeff n : ℝ) * 4 ^ n := by
        unfold tcCoeff; push_cast; field_simp
      have h2 : (Nat.choose (2 * n) n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
          (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast hfacN
      rw [← h2, h1]
    push_cast
    rw [hfacR]
    have hnf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    have h4eq : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
      rw [← mul_pow]; norm_num
    rw [h4eq]; field_simp [hnf, h2n]; ring
  rw [hS_eq]
  have hnf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hdn : dVal ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hdpos)
  rw [div_pow]
  field_simp [ne_of_gt hc0_pos, ne_of_gt hsnpos, hnf, h2n, hdn]
  linear_combination (tcCoeff (2 * n) : ℝ) * (tcCoeff n : ℝ) * (C_sum (2 * n) n : ℝ) * hsq

-- Falling factorial ratios tend to (1/2)^a and 1
lemma tendsto_fall_two (a : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a * (Nat.factorial (2 * n - a) : ℝ) / (Nat.factorial (2 * n) : ℝ))
      atTop (nhds ((1 / 2 : ℝ) ^ a)) := by
  induction a with
  | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with n
      simp [ne_of_gt (show (0 : ℝ) < Nat.factorial (2 * n) by positivity)]
  | succ a ih =>
      have hstep : Tendsto (fun n : ℕ => (n : ℝ) / ((2 * n - a : ℕ) : ℝ)) atTop (nhds (1 / 2)) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 - (a : ℝ) / (n : ℝ))) atTop (nhds (1 / (2 - 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)) (by norm_num)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (a + 1)] with n hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hsub : ((2 * n - a : ℕ) : ℝ) = 2 * (n : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hsub]
        have hne : 2 * (n : ℝ) - (a : ℝ) ≠ 0 := by
          have : (a : ℝ) + 1 ≤ n := by exact_mod_cast hn
          linarith
        field_simp [ne_of_gt hnpos, hne]
      have hprod := ih.mul hstep
      rw [← pow_succ] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (a + 1)] with n hn
      have hfac : Nat.factorial (2 * n - a) = (2 * n - a) * Nat.factorial (2 * n - (a + 1)) := by
        have : 2 * n - a = (2 * n - (a + 1)) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.factorial_succ, ← this]
      have hfacR : (Nat.factorial (2 * n - a) : ℝ) = ((2 * n - a : ℕ) : ℝ) * (Nat.factorial (2 * n - (a + 1)) : ℝ) := by
        exact_mod_cast hfac
      rw [hfacR, pow_succ]
      have hd1 : ((2 * n - a : ℕ) : ℝ) ≠ 0 := by
        have : 0 < 2 * n - a := by omega
        positivity
      have hd2 : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2]

lemma tendsto_fall_one (b : ℕ) :
    Tendsto (fun n : ℕ => (Nat.factorial n : ℝ) / ((Nat.factorial (n - b) : ℝ) * (n : ℝ) ^ b))
      atTop (nhds 1) := by
  induction b with
  | zero =>
      refine tendsto_const_nhds.congr' ?_
      filter_upwards with n
      simp [ne_of_gt (show (0 : ℝ) < Nat.factorial n by positivity)]
  | succ b ih =>
      have hstep : Tendsto (fun n : ℕ => ((n - b : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - (b : ℝ) / (n : ℝ)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop (b + 1)] with n hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [Nat.cast_sub (by omega)]
        field_simp [ne_of_gt hnpos]
      have hprod := ih.mul hstep
      rw [one_mul] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_ge_atTop (b + 1)] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hfac : Nat.factorial (n - b) = (n - b) * Nat.factorial (n - (b + 1)) := by
        have : n - b = (n - (b + 1)) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.factorial_succ, ← this]
      have hfacR : (Nat.factorial (n - b) : ℝ) = ((n - b : ℕ) : ℝ) * (Nat.factorial (n - (b + 1)) : ℝ) := by
        exact_mod_cast hfac
      rw [hfacR, pow_succ]
      have hd1 : ((n - b : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n - b := by omega
        positivity
      have hd2 : (Nat.factorial (n - (b + 1)) : ℝ) ≠ 0 := by positivity
      field_simp [hd1, hd2, ne_of_gt hnpos]

-- Shift ratio of delta (n - b) (P_fn (2 * n - a)) / delta n (P_fn (2 * n))
include hdelta_P_eq_C hc0_pos hIinf_pos htendsto_C in
lemma tendsto_D_shift_ratio (a b : ℕ) :
    Tendsto (fun n : ℕ =>
      (delta (n - b) (P_fn (2 * n - a)) : ℝ) * (n : ℝ) ^ a /
        ((delta n (P_fn (2 * n)) : ℝ) * (n : ℝ) ^ b))
      atTop (nhds (((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b)) := by
  have hR0 : R_ab 0 0 = 1 := by simp [R_ab]
  have hCrat : Tendsto (fun n : ℕ => (C_sum (2 * n - a) (n - b) : ℝ) / (C_sum (2 * n) n : ℝ))
      atTop (nhds (R_ab a b)) := by
    have h0 := htendsto_C 0 0
    rw [hR0, one_mul] at h0
    have hdiv := (htendsto_C a b).div h0 (by positivity)
    have hval : R_ab a b * (2 * Iinf) / (2 * Iinf) = R_ab a b := by
      field_simp [ne_of_gt hIinf_pos]
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Pi.div_apply, Nat.sub_zero]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsc : (c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n ≠ 0 := by
      have hd := dVal_pos; positivity
    exact div_div_div_cancel_right₀ hsc _ _
  have hlim := ((tendsto_fall_two a).mul (tendsto_fall_one b)).mul
    ((tendsto_const_nhds (x := (2 : ℝ) ^ a / (2 : ℝ) ^ b)).mul hCrat)
  have hval : (1 / 2 : ℝ) ^ a * 1 * ((2 : ℝ) ^ a / (2 : ℝ) ^ b * R_ab a b) =
      ((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b := by
    rw [← R_ab_scaled_eq a b, div_pow, one_pow, div_pow, one_pow]
    have h2a : (2 : ℝ) ^ a ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
    field_simp [h2a, h2b]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (a + b + 2)] with n hn
  have h1 := hdelta_P_eq_C (2 * n - a) (n - b) (by omega) (by omega)
  have h2 := hdelta_P_eq_C (2 * n) n (by omega) (by omega)
  have h1R : (delta (n - b) (P_fn (2 * n - a)) : ℝ) =
      (Nat.factorial (2 * n - a) : ℝ) / ((Nat.factorial (n - b) : ℝ) * (2 : ℝ) ^ (2 * n - a - (n - b))) *
        (C_sum (2 * n - a) (n - b) : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h1; simpa using this
  have h2R : (delta n (P_fn (2 * n)) : ℝ) =
      (Nat.factorial (2 * n) : ℝ) / ((Nat.factorial n : ℝ) * (2 : ℝ) ^ (2 * n - n)) *
        (C_sum (2 * n) n : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) h2; simpa using this
  rw [h1R, h2R, show 2 * n - n = n by omega]
  have hpow : (2 : ℝ) ^ (2 * n - a - (n - b)) * (2 : ℝ) ^ a = (2 : ℝ) ^ n * (2 : ℝ) ^ b := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hCpos : (0 : ℝ) < C_sum (2 * n) n := by exact_mod_cast (C_sum_pos (2 * n) n (by omega) (by omega))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_nf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hd_2nf : (Nat.factorial (2 * n) : ℝ) ≠ 0 := by positivity
  have hd_nbf : (Nat.factorial (n - b) : ℝ) ≠ 0 := by positivity
  have hd_nb : (n : ℝ) ^ b ≠ 0 := pow_ne_zero b (ne_of_gt hnpos)
  have hd_2a : (2 : ℝ) ^ a ≠ 0 := by positivity
  have hd_2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  have hd_2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hd_2sub : (2 : ℝ) ^ (2 * n - a - (n - b)) ≠ 0 := by positivity
  field_simp [hd_nf, hd_2nf, hd_nbf, hd_nb, hd_2a, hd_2b, hd_2n, hd_2sub, ne_of_gt hCpos]
  linear_combination (C_sum (2 * n - a) (n - b) : ℝ) * hpow

-- Fixed-j shift limit by induction on j
include hdelta_mul_linear hdelta_P_eq_C hc0_pos hIinf_pos htendsto_C in
lemma tendsto_delta_P_mul_shift (j : ℕ) :
    ∀ a b : ℕ, Tendsto (fun n : ℕ =>
      (delta (n - b) (fun k => P_fn j k * P_fn (2 * n - a) k) : ℝ) * (n : ℝ) ^ a /
        ((delta n (P_fn (2 * n)) : ℝ) * (n : ℝ) ^ (b + j)))
      atTop (nhds (((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b * (1 / (1 - uVal)) ^ j)) := by
  induction j with
  | zero =>
      intro a b
      simp only [P_fn, range_zero, prod_empty, one_mul, add_zero, pow_zero, mul_one]
      exact tendsto_D_shift_ratio hdelta_P_eq_C c0Val Iinf hc0_pos hIinf_pos htendsto_C a b
  | succ j ih =>
      intro a b
      have h1 := ih a (b + 1)
      have h2 := ih a b
      have hlin : Tendsto (fun n : ℕ => (((n - b : ℕ) : ℝ) + (2 * (j : ℝ) + 1)) / (n : ℝ)) atTop (nhds 1) := by
        have hlim : Tendsto (fun n : ℕ => (1 : ℝ) + (2 * (j : ℝ) + 1 - (b : ℝ)) / (n : ℝ)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [add_zero] at hlim
        refine hlim.congr' ?_
        filter_upwards [eventually_ge_atTop (b + 1)] with n hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        rw [Nat.cast_sub (by omega)]
        field_simp [ne_of_gt hnpos]; ring
      have hsum := h1.add (hlin.mul h2)
      have ⟨hu1, hu2⟩ := uVal_bounds
      have h1u : 1 - uVal ≠ 0 := by linarith
      have hval : ((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ (b + 1) * (1 / (1 - uVal)) ^ j +
          1 * (((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b * (1 / (1 - uVal)) ^ j) =
          ((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b * (1 / (1 - uVal)) ^ (j + 1) := by
        rw [pow_succ, pow_succ]
        have hadd : uVal / (1 - uVal) + 1 = 1 / (1 - uVal) := by field_simp [h1u]; ring
        linear_combination ((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b * (1 / (1 - uVal)) ^ j * hadd
      rw [hval] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop (a + b + 2)] with n hn
      have hPstep : (fun k : ℕ => P_fn (j + 1) k * P_fn (2 * n - a) k) =
          fun k : ℕ => ((k : ℚ) + (2 * (j : ℚ) + 1)) * (P_fn j k * P_fn (2 * n - a) k) := by
        ext k; unfold P_fn; rw [prod_range_succ]; ring
      rw [hPstep, hdelta_mul_linear]
      have hnb0 : n - b ≠ 0 := by omega
      rw [if_neg hnb0, show n - b - 1 = n - (b + 1) by omega]
      push_cast
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hd_pos : (0 : ℝ) < delta n (P_fn (2 * n)) := by
        exact_mod_cast (delta_P_pos hdelta_P_eq_C (2 * n) n (by omega) (by omega))
      rw [show b + (j + 1) = (b + j) + 1 by omega, show b + 1 + j = (b + j) + 1 by omega, pow_succ]
      field_simp [ne_of_gt hnpos, ne_of_gt hd_pos]

-- Fixed-j limit of termU (2 * n - a) (n - b) j
include hdelta_mul_linear hdelta_P_eq_C hc0_pos hIinf_pos htendsto_C in
lemma tendsto_termU_fixed (a b j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n : ℕ => (termU (2 * n - a) (n - b) j : ℝ))
      atTop (nhds ((tcCoeff j : ℝ) * (uVal ^ 2) ^ j)) := by
  have ⟨hu1, hu2⟩ := uVal_bounds
  have h1u : 1 - uVal ≠ 0 := by linarith
  have hu2_lt1 : 0 < 1 - uVal ^ 2 := by nlinarith
  have hnum := tendsto_delta_P_mul_shift hdelta_mul_linear hdelta_P_eq_C c0Val Iinf hc0_pos hIinf_pos htendsto_C j (a + j) b
  have hden := tendsto_D_shift_ratio hdelta_P_eq_C c0Val Iinf hc0_pos hIinf_pos htendsto_C a b
  have hden_pos : 0 < ((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b := by
    have : 0 < uVal / (1 - uVal) := div_pos (by linarith) (by linarith)
    positivity
  have hDrat := hnum.div hden (ne_of_gt hden_pos)
  have hDval : ((1 - uVal ^ 2) / 4) ^ (a + j) * (uVal / (1 - uVal)) ^ b * (1 / (1 - uVal)) ^ j /
      (((1 - uVal ^ 2) / 4) ^ a * (uVal / (1 - uVal)) ^ b) = (uVal ^ 2) ^ j := by
    rw [pow_add]
    have hu_id : (1 - uVal ^ 2) / 4 * (1 / (1 - uVal)) = uVal ^ 2 := by
      have hsq := uVal_sq_eq
      field_simp [h1u]; nlinarith
    have hmul_pow : ((1 - uVal ^ 2) / 4) ^ j * (1 / (1 - uVal)) ^ j = (uVal ^ 2) ^ j := by
      rw [← mul_pow, hu_id]
    have hda : ((1 - uVal ^ 2) / 4) ^ a ≠ 0 := by positivity
    have hdb : (uVal / (1 - uVal)) ^ b ≠ 0 := by
      have : 0 < uVal / (1 - uVal) := div_pos (by linarith) (by linarith)
      positivity
    rw [← hmul_pow]
    field_simp [hda, hdb]
  rw [hDval] at hDrat
  have htc_rat : Tendsto (fun n : ℕ => (tcCoeff (2 * n - (a + j)) : ℝ) / (tcCoeff (2 * n - a) : ℝ))
      atTop (nhds 1) := by
    have h := (tendsto_tcCoeff_shift_ratio (a + j)).div (tendsto_tcCoeff_shift_ratio a) (by norm_num)
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards with n
    simp only [Pi.div_apply]
    have hne : (tcCoeff (2 * n) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (tcCoeff_pos (2 * n)))
    field_simp [hne]
  have hm_rat : Tendsto (fun n : ℕ => ((2 * n - (a + j) : ℕ) : ℝ) / ((2 * n - a : ℕ) : ℝ))
      atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) - (j : ℝ) / (2 * (n : ℝ) - (a : ℝ))) atTop (nhds (1 - 0)) := by
      apply tendsto_const_nhds.sub
      apply tendsto_const_nhds.div_atTop
      exact (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (a + j + 1)] with n hn
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    have hne : 2 * (n : ℝ) - (a : ℝ) ≠ 0 := by
      have : (a : ℝ) + (j : ℝ) + 1 ≤ n := by exact_mod_cast hn
      linarith
    field_simp [hne]; ring
  have htot := ((tendsto_const_nhds (x := (tcCoeff j : ℝ))).mul (hm_rat.mul htc_rat)).mul hDrat
  rw [one_mul, mul_one] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (a + b + j + 2)] with n hn
  simp only [Pi.div_apply]
  unfold termU S_fn
  rw [show 2 * n - a - j = 2 * n - (a + j) by omega]
  push_cast
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hd_main : (0 : ℝ) < delta n (P_fn (2 * n)) := by
    exact_mod_cast (delta_P_pos hdelta_P_eq_C (2 * n) n (by omega) (by omega))
  have hd_ab : (0 : ℝ) < delta (n - b) (P_fn (2 * n - a)) := by
    exact_mod_cast (delta_P_pos hdelta_P_eq_C (2 * n - a) (n - b) (by omega) (by omega))
  have htc_ab : (0 : ℝ) < tcCoeff (2 * n - a) := by exact_mod_cast (tcCoeff_pos (2 * n - a))
  have hm_pos : (0 : ℝ) < ((2 * n - a : ℕ) : ℝ) := by
    have : 0 < 2 * n - a := by omega
    positivity
  rw [pow_add (n : ℝ) a j, pow_add (n : ℝ) b j]
  field_simp [ne_of_gt hnpos, ne_of_gt hd_main, ne_of_gt hd_ab, ne_of_gt htc_ab, ne_of_gt hm_pos]

-- Nonnegativity of termU
include hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C in
lemma termU_nonneg (m r j : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) : 0 ≤ termU m r j := by
  unfold termU
  have hSpos := S_fn_pos hdelta_P_eq_C m r hr hrm
  have htc1 := le_of_lt (tcCoeff_pos j)
  have htc2 := le_of_lt (tcCoeff_pos (m - j))
  have hdnn := hdelta_mul_nonneg (P_fn j) (P_fn (m - j)) r (hdelta_P_nonneg j) (hdelta_P_nonneg (m - j))
  have hnum : 0 ≤ tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) *
      delta r (fun k => P_fn j k * P_fn (m - j) k) := by positivity
  exact div_nonneg hnum (le_of_lt hSpos)

-- Range 2 tail tends to 0!
include hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C hdelta_P_range2 hc0_pos hIinf_pos htendsto_C in
lemma range2_tail_tendsto_zero (a b : ℕ) :
    Tendsto (fun n : ℕ =>
      ∑ j ∈ Icc (2 * (n - b) / 5 + 1) ((2 * n - a) / 2), (termU (2 * n - a) (n - b) j : ℝ))
      atTop (nhds 0) := by
  have hRpos : 0 < R_ab a b := by
    unfold R_ab
    have ⟨hu1, hu2⟩ := uVal_bounds
    have ha := alphaVal_eq_u
    have h1 : 0 < 4 - alphaVal := by linarith
    have h2 : 0 < 1 - alphaVal := by linarith
    have h3 : 0 < 2 - alphaVal := by linarith
    positivity
  have hC_ev : ∀ᶠ n : ℕ in atTop,
      (R_ab a b * Iinf) * ((c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n) ≤ (C_sum (2 * n - a) (n - b) : ℝ) := by
    have hlt : R_ab a b * Iinf < R_ab a b * (2 * Iinf) := by nlinarith
    filter_upwards [(htendsto_C a b).eventually (lt_mem_nhds hlt), eventually_ge_atTop 1] with n hgt hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsc : 0 < (c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n := by
      have hd := dVal_pos; positivity
    exact le_of_lt ((lt_div_iff₀ hsc).1 hgt)
  have hexp_zero : Tendsto (fun n : ℕ => (n : ℝ) ^ 8 * ((98 : ℝ) / 100) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one 8 (r := (98 : ℝ) / 100) (by norm_num) (by norm_num)
  set Cconst : ℝ := (4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) ^ 5 * (10 : ℝ) ^ (5 * a + 2 * b + 15)
  have hCconst_pos : 0 < Cconst := by dsimp only [Cconst]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_exp : ∀ᶠ n : ℕ in atTop, Cconst * ((n : ℝ) ^ 8 * ((98 : ℝ) / 100) ^ n) < ε ^ 5 :=
    ((tendsto_const_nhds (x := Cconst)).mul hexp_zero).eventually
      (by simpa [mul_zero] using gt_mem_nhds (pow_pos hε 5))
  rcases eventually_atTop.1 (hC_ev.and (hev_exp.and (eventually_ge_atTop (10 * a + 10 * b + 100)))) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hC_lo, hexp_lt, hn_big⟩
  set m := 2 * n - a
  set r := n - b
  set k0 := 2 * r / 5
  have hsum_nn : 0 ≤ ∑ j ∈ Icc (k0 + 1) (m / 2), (termU m r j : ℝ) := by
    apply sum_nonneg; intro j _
    exact_mod_cast (termU_nonneg hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C m r j (by omega) (by omega))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  -- Bound each termU m r j for j ∈ Icc (k0 + 1) (m / 2)
  have hterm_le : ∀ j ∈ Icc (k0 + 1) (m / 2),
      (termU m r j : ℝ) ≤ 2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r) /
        ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ)) := by
    intro j hj; rw [mem_Icc] at hj
    have htermQ : termU m r j ≤ 2 * (4 : ℚ) ^ m * (2 : ℚ) ^ (m - r) /
        ((Nat.choose m j : ℚ) * (C_sum m r : ℚ)) := by
      unfold termU S_fn
      have htc_j : tcCoeff j ≤ 1 := tcCoeff_le_one j
      have hmono : ((m - j : ℕ) : ℚ) * tcCoeff (m - j) ≤ (m : ℚ) * tcCoeff m :=
        tcCoeff_mul_mono (by omega)
      have hcoef : tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) ≤ 2 * (m : ℚ) * tcCoeff m := by
        have h1 : 0 ≤ 2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j) := by
          have := le_of_lt (tcCoeff_pos (m - j)); positivity
        calc tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))
            ≤ 1 * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) := mul_le_mul_of_nonneg_right htc_j h1
          _ ≤ 2 * (m : ℚ) * tcCoeff m := by linarith
      have hd_nn : 0 ≤ delta r (fun k => P_fn j k * P_fn (m - j) k) :=
        hdelta_mul_nonneg (P_fn j) (P_fn (m - j)) r (hdelta_P_nonneg j) (hdelta_P_nonneg (m - j))
      have hm_pos : (0 : ℚ) < 2 * (m : ℚ) * tcCoeff m := by
        have htc := tcCoeff_pos m
        have : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
        positivity
      have hdP_pos : 0 < delta r (P_fn m) := delta_P_pos hdelta_P_eq_C m r (by omega) (by omega)
      have hdiv1 : tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) *
          delta r (fun k => P_fn j k * P_fn (m - j) k) / (2 * (m : ℚ) * tcCoeff m * delta r (P_fn m)) ≤
          delta r (fun k => P_fn j k * P_fn (m - j) k) / delta r (P_fn m) := by
        rw [div_le_div_iff₀ (mul_pos hm_pos hdP_pos) hdP_pos]
        have := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hd_nn (le_of_lt hdP_pos))
        linarith
      refine le_trans hdiv1 ?_
      have hr2 := hdelta_P_range2 j (m - j) r
      rw [show j + (m - j) = m by omega] at hr2
      rw [hdelta_P_eq_C m r (by omega) (by omega)]
      have hCpos : (0 : ℚ) < C_sum m r := by exact_mod_cast (C_sum_pos m r (by omega) (by omega))
      have hfac_ch : (Nat.choose m j : ℚ) * (Nat.factorial j : ℚ) * (Nat.factorial (m - j) : ℚ) =
          (Nat.factorial m : ℚ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega))
      have hch_pos : (0 : ℚ) < Nat.choose m j := by
        exact_mod_cast (Nat.choose_pos (show j ≤ m by omega))
      have hrf : (Nat.factorial r : ℚ) ≠ 0 := by positivity
      have hmf : (Nat.factorial m : ℚ) ≠ 0 := by positivity
      have h2ne : (2 : ℚ) ^ (m - r) ≠ 0 := by positivity
      have hden_pos : (0 : ℚ) < (Nat.factorial m : ℚ) / ((Nat.factorial r : ℚ) * (2 : ℚ) ^ (m - r)) * (C_sum m r : ℚ) := by
        positivity
      calc delta r (fun k => P_fn j k * P_fn (m - j) k) /
            ((Nat.factorial m : ℚ) / ((Nat.factorial r : ℚ) * (2 : ℚ) ^ (m - r)) * (C_sum m r : ℚ))
          ≤ (2 * 4 ^ m * (Nat.factorial j : ℚ) * (Nat.factorial (m - j) : ℚ) / (Nat.factorial r : ℚ)) /
            ((Nat.factorial m : ℚ) / ((Nat.factorial r : ℚ) * (2 : ℚ) ^ (m - r)) * (C_sum m r : ℚ)) :=
              div_le_div_of_nonneg_right hr2 (le_of_lt hden_pos)
        _ = 2 * (4 : ℚ) ^ m * (2 : ℚ) ^ (m - r) / ((Nat.choose m j : ℚ) * (C_sum m r : ℚ)) := by
              field_simp [hrf, hmf, h2ne, ne_of_gt hCpos, ne_of_gt hch_pos]
              linear_combination hfac_ch
    have htermR : (termU m r j : ℝ) ≤ 2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r) /
        ((Nat.choose m j : ℝ) * (C_sum m r : ℝ)) := by
      have := Rat.cast_le (K := ℝ).2 htermQ; simpa using this
    refine le_trans htermR ?_
    have hch_mono : Nat.choose m k0 ≤ Nat.choose m j :=
      choose_mono_left_half m k0 j (by omega) (by omega)
    have hch_k0_pos : (0 : ℝ) < Nat.choose m k0 := by
      exact_mod_cast (Nat.choose_pos (show k0 ≤ m by omega))
    have hCpos : (0 : ℝ) < C_sum m r := by exact_mod_cast (C_sum_pos m r (by omega) (by omega))
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hch_k0_pos hCpos)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hch_mono) (le_of_lt hCpos))
  -- Sum bound over Icc (k0 + 1) (m / 2)
  have hsum_le1 : ∑ j ∈ Icc (k0 + 1) (m / 2), (termU m r j : ℝ) ≤
      ((m : ℝ) * (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r))) / ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ)) := by
    calc ∑ j ∈ Icc (k0 + 1) (m / 2), (termU m r j : ℝ)
        ≤ ∑ _j ∈ Icc (k0 + 1) (m / 2),
            (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r) / ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ))) :=
          sum_le_sum hterm_le
      _ = ((Icc (k0 + 1) (m / 2)).card : ℝ) *
            (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r) / ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r) / ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ))) := by
          have hcard : (Icc (k0 + 1) (m / 2)).card ≤ m := by rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ((m : ℝ) * (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r))) / ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ)) := by
          ring
  -- Lower bound on Nat.choose m k0 via choose_five_lower!
  set q := k0 - a
  have hq2 : 2 ≤ q := by omega
  have hch_lo_nat : 10 ^ (q - 2) ≤ Nat.choose m k0 := by
    calc 10 ^ (q - 2) ≤ Nat.choose (5 * q) q := choose_five_lower q hq2
      _ ≤ Nat.choose m q := Nat.choose_le_choose q (by omega)
      _ ≤ Nat.choose m k0 := choose_mono_left_half m q k0 (by omega) (by omega)
  have hch_lo : (10 : ℝ) ^ (q - 2) ≤ (Nat.choose m k0 : ℝ) := by exact_mod_cast hch_lo_nat
  -- Combine with hC_lo and simplify powers of 2, 4, dVal!
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsnpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnpos
  have hdpos := dVal_pos
  have hnum_le : (m : ℝ) * (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r)) ≤ 4 * (2 : ℝ) ^ b * (n : ℝ) * (32 : ℝ) ^ n := by
    have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show m ≤ 2 * n by omega)
    have h4m : (4 : ℝ) ^ m ≤ (4 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2mr : (2 : ℝ) ^ (m - r) ≤ (2 : ℝ) ^ (n + b) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow_id : (4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n + b) = (2 : ℝ) ^ b * (32 : ℝ) ^ n := by
      rw [pow_mul, pow_add, show (4 : ℝ) ^ 2 = 16 by norm_num,
          show (16 : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ b) = (2 : ℝ) ^ b * ((16 : ℝ) ^ n * (2 : ℝ) ^ n) by ring,
          ← mul_pow]; norm_num
    calc (m : ℝ) * (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r))
        ≤ (2 * (n : ℝ)) * (2 * (4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n + b)) := by
          apply mul_le_mul hm_le _ (by positivity) (by positivity)
          have := mul_le_mul h4m h2mr (by positivity) (by positivity)
          linarith
      _ = 4 * (n : ℝ) * ((4 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (n + b)) := by ring
      _ = 4 * (2 : ℝ) ^ b * (n : ℝ) * (32 : ℝ) ^ n := by rw [hpow_id]; ring
  have hden_ge : (10 : ℝ) ^ (q - 2) * ((R_ab a b * Iinf * c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n) ≤
      (Nat.choose m k0 : ℝ) * (C_sum m r : ℝ) := by
    have hC_lo' : (R_ab a b * Iinf * c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n ≤ (C_sum m r : ℝ) := by
      linarith [show (R_ab a b * Iinf) * ((c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n) =
        (R_ab a b * Iinf * c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n by ring]
    exact mul_le_mul hch_lo hC_lo' (by positivity) (by positivity)
  have hsum_le2 : ∑ j ∈ Icc (k0 + 1) (m / 2), (termU m r j : ℝ) ≤
      (4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) * ((n : ℝ) * Real.sqrt (n : ℝ)) * (64 / dVal) ^ n /
        (10 : ℝ) ^ (q - 2) := by
    refine le_trans hsum_le1 ?_
    calc ((m : ℝ) * (2 * (4 : ℝ) ^ m * (2 : ℝ) ^ (m - r))) / ((Nat.choose m k0 : ℝ) * (C_sum m r : ℝ))
        ≤ (4 * (2 : ℝ) ^ b * (n : ℝ) * (32 : ℝ) ^ n) /
          ((10 : ℝ) ^ (q - 2) * ((R_ab a b * Iinf * c0Val / Real.sqrt (n : ℝ)) * (dVal / 2) ^ n)) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = (4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) * ((n : ℝ) * Real.sqrt (n : ℝ)) * (64 / dVal) ^ n /
          (10 : ℝ) ^ (q - 2) := by
          rw [div_pow, div_pow]
          have h64 : (64 : ℝ) ^ n = (32 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          rw [h64]
          field_simp [ne_of_gt hRpos, ne_of_gt hIinf_pos, ne_of_gt hc0_pos, ne_of_gt hsnpos,
            pow_ne_zero n (ne_of_gt hdpos)]
  -- Raise to 5th power!
  have hpow5 : (∑ j ∈ Icc (k0 + 1) (m / 2), (termU m r j : ℝ)) ^ 5 < ε ^ 5 := by
    have h1 := pow_le_pow_left₀ hsum_nn hsum_le2 5
    refine lt_of_le_of_lt h1 (lt_of_le_of_lt ?_ hexp_lt)
    rw [div_pow, mul_pow, mul_pow]
    have hnsn5 : ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 5 ≤ (n : ℝ) ^ 8 := by
      have hsn_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        rw [Real.sqrt_le_iff]; constructor
        · exact le_of_lt hnpos
        · have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (le_of_lt hnpos)
      have h5 : Real.sqrt (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
        calc Real.sqrt (n : ℝ) ^ 5 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 * Real.sqrt (n : ℝ) := by ring
          _ = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by rw [hsq]
      rw [mul_pow, h5]
      have : (n : ℝ) ^ 5 * ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ 5 * ((n : ℝ) ^ 2 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsn_le (sq_nonneg _)) (by positivity)
      linarith [show (n : ℝ) ^ 5 * ((n : ℝ) ^ 2 * (n : ℝ)) = (n : ℝ) ^ 8 by ring]
    have h64_lt : ((64 / dVal) ^ n) ^ 5 ≤ (98 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm n 5, pow_mul]
      apply pow_le_pow_left₀ (by positivity)
      have h25 : 64 / dVal ≤ 5 / 2 := by
        rw [div_le_div_iff₀ hdpos (by norm_num)]
        linarith [dVal_gt_257]
      calc (64 / dVal) ^ 5 ≤ (5 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ (by positivity) h25 5
        _ ≤ 98 := by norm_num
    have h10_ge : (100 : ℝ) ^ n / (10 : ℝ) ^ (5 * a + 2 * b + 15) ≤ ((10 : ℝ) ^ (q - 2)) ^ 5 := by
      rw [← pow_mul, div_le_iff₀ (by positivity), show (100 : ℝ) ^ n = (10 : ℝ) ^ (2 * n) by
        rw [pow_mul]; norm_num, ← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega
    have hnum5 : (4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) ^ 5 * ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 5 *
        ((64 / dVal) ^ n) ^ 5 ≤
        (4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) ^ 5 * (n : ℝ) ^ 8 * (98 : ℝ) ^ n := by
      apply mul_le_mul _ h64_lt (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hnsn5 (by positivity)
    calc (4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) ^ 5 * ((n : ℝ) * Real.sqrt (n : ℝ)) ^ 5 *
          ((64 / dVal) ^ n) ^ 5 / ((10 : ℝ) ^ (q - 2)) ^ 5
        ≤ ((4 * (2 : ℝ) ^ b / (R_ab a b * Iinf * c0Val)) ^ 5 * (n : ℝ) ^ 8 * (98 : ℝ) ^ n) /
          ((100 : ℝ) ^ n / (10 : ℝ) ^ (5 * a + 2 * b + 15)) :=
          div_le_div₀ (by positivity) hnum5 (by positivity) h10_ge
      _ = Cconst * ((n : ℝ) ^ 8 * ((98 : ℝ) / 100) ^ n) := by
          dsimp only [Cconst]; rw [div_pow]; field_simp
          rw [← mul_pow]; norm_num
  exact lt_of_pow_lt_pow_left₀ 5 (le_of_lt hε) hpow5

-- Symmetry identity for termU: termU m r j = ((m - j) / j) * termU m r (m - j)
lemma termU_symm (m r j : ℕ) (hj1 : 1 ≤ j) (hjm : j < m) :
    termU m r j = (((m - j : ℕ) : ℚ) / (j : ℚ)) * termU m r (m - j) := by
  unfold termU
  rw [show m - (m - j) = j by omega]
  have hcomm : (fun k => P_fn j k * P_fn (m - j) k) = (fun k => P_fn (m - j) k * P_fn j k) := by
    ext k; ring
  rw [hcomm]
  have hjne : (j : ℚ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  field_simp [hjne]

-- Full tail bound for j ∈ Ico (J + 1) (2 * n - a)
include hdelta_mul_linear hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C hdelta_P_range1 hdelta_P_range2
  hc0_pos hIinf_pos htendsto_C in
lemma full_tail_bound (a b J : ℕ) (hJ : 1 ≤ J) :
    ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Ico (J + 1) (2 * n - a), (termU (2 * n - a) (n - b) j : ℝ) ≤
        11 * ((4 : ℝ) / 5) ^ (J + 1) := by
  have hr2_ev : ∀ᶠ n : ℕ in atTop,
      ∑ j ∈ Icc (2 * (n - b) / 5 + 1) ((2 * n - a) / 2), (termU (2 * n - a) (n - b) j : ℝ) ≤
        (1 / 4 : ℝ) * ((4 : ℝ) / 5) ^ (J + 1) := by
    have hpos : 0 < (1 / 4 : ℝ) * ((4 : ℝ) / 5) ^ (J + 1) := by positivity
    filter_upwards [(range2_tail_tendsto_zero hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C hdelta_P_range2
      c0Val Iinf hc0_pos hIinf_pos htendsto_C a b).eventually (gt_mem_nhds hpos)] with n hlt
    exact le_of_lt hlt
  have hcorner_zero : Tendsto (fun n : ℕ =>
      ∑ l ∈ Icc 1 J, ((l : ℝ) / ((2 * n - a - l : ℕ) : ℝ)) * (termU (2 * n - a) (n - b) l : ℝ))
      atTop (nhds 0) := by
    have hsum := tendsto_finsetSum (Icc 1 J) (fun l hl => show
        Tendsto (fun n : ℕ => ((l : ℝ) / ((2 * n - a - l : ℕ) : ℝ)) * (termU (2 * n - a) (n - b) l : ℝ))
          atTop (nhds (0 * ((tcCoeff l : ℝ) * (uVal ^ 2) ^ l))) from by
      apply Tendsto.mul
      · apply tendsto_const_nhds.div_atTop
        have hlin : Tendsto (fun n : ℕ => 2 * (n : ℝ) - ((a + l : ℕ) : ℝ)) atTop atTop :=
          (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        refine hlin.congr' ?_
        filter_upwards [eventually_ge_atTop (a + l + 1)] with n hn
        rw [show 2 * n - a - l = 2 * n - (a + l) by omega, Nat.cast_sub (by omega)]; push_cast; rfl
      · exact tendsto_termU_fixed hdelta_mul_linear hdelta_P_eq_C c0Val Iinf hc0_pos hIinf_pos htendsto_C
          a b l (mem_Icc.1 hl).1)
    simpa only [zero_mul, sum_const_zero] using hsum
  have hcorner_ev : ∀ᶠ n : ℕ in atTop,
      ∑ l ∈ Icc 1 J, ((l : ℝ) / ((2 * n - a - l : ℕ) : ℝ)) * (termU (2 * n - a) (n - b) l : ℝ) ≤
        (1 / 4 : ℝ) * ((4 : ℝ) / 5) ^ (J + 1) := by
    have hpos : 0 < (1 / 4 : ℝ) * ((4 : ℝ) / 5) ^ (J + 1) := by positivity
    filter_upwards [hcorner_zero.eventually (gt_mem_nhds hpos)] with n hlt
    exact le_of_lt hlt
  filter_upwards [hr2_ev, hcorner_ev, eventually_ge_atTop (20 * a + 20 * b + 10 * J + 50)] with n hr2 hcor hn
  set m := 2 * n - a
  set r := n - b
  set k0 := 2 * r / 5
  -- Range 1 bound: ∑ j ∈ Icc (J + 1) k0, termU m r j ≤ 5 * (4 / 5) ^ (J + 1)
  have hr1 : ∑ j ∈ Icc (J + 1) k0, (termU m r j : ℝ) ≤ 5 * ((4 : ℝ) / 5) ^ (J + 1) := by
    have hterm : ∀ j ∈ Icc (J + 1) k0, (termU m r j : ℝ) ≤ ((4 : ℝ) / 5) ^ j := by
      intro j hj; rw [mem_Icc] at hj
      have htermQ : termU m r j ≤ ((4 : ℚ) / 5) ^ j := by
        unfold termU S_fn
        have htc_j : tcCoeff j ≤ 1 := tcCoeff_le_one j
        have hmono : ((m - j : ℕ) : ℚ) * tcCoeff (m - j) ≤ (m : ℚ) * tcCoeff m :=
          tcCoeff_mul_mono (by omega)
        have hcoef : tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) ≤ 2 * (m : ℚ) * tcCoeff m := by
          have h1 : 0 ≤ 2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j) := by
            have := le_of_lt (tcCoeff_pos (m - j)); positivity
          calc tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))
              ≤ 1 * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) := mul_le_mul_of_nonneg_right htc_j h1
            _ ≤ 2 * (m : ℚ) * tcCoeff m := by linarith
        have hr1_d := hdelta_P_range1 (m - j) j r (by omega) (by omega) (by omega)
        rw [show m - j + j = m by omega] at hr1_d
        have hd_nn : 0 ≤ delta r (fun k => P_fn j k * P_fn (m - j) k) :=
          hdelta_mul_nonneg (P_fn j) (P_fn (m - j)) r (hdelta_P_nonneg j) (hdelta_P_nonneg (m - j))
        have hm_pos : (0 : ℚ) < 2 * (m : ℚ) * tcCoeff m := by
          have htc := tcCoeff_pos m
          have : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
          positivity
        have hdP_pos : 0 < delta r (P_fn m) := delta_P_pos hdelta_P_eq_C m r (by omega) (by omega)
        rw [div_le_iff₀ (mul_pos hm_pos hdP_pos)]
        calc tcCoeff j * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) *
              delta r (fun k => P_fn j k * P_fn (m - j) k)
            ≤ (2 * (m : ℚ) * tcCoeff m) * delta r (fun k => P_fn j k * P_fn (m - j) k) :=
              mul_le_mul_of_nonneg_right hcoef hd_nn
          _ ≤ (2 * (m : ℚ) * tcCoeff m) * (((4 : ℚ) / 5) ^ j * delta r (P_fn m)) :=
              mul_le_mul_of_nonneg_left hr1_d (le_of_lt hm_pos)
          _ = ((4 : ℚ) / 5) ^ j * (2 * (m : ℚ) * tcCoeff m * delta r (P_fn m)) := by ring
      have := Rat.cast_le (K := ℝ).2 htermQ; simpa using this
    calc ∑ j ∈ Icc (J + 1) k0, (termU m r j : ℝ)
        ≤ ∑ j ∈ Icc (J + 1) k0, ((4 : ℝ) / 5) ^ j := sum_le_sum hterm
      _ = ∑ t ∈ range (k0 - J), ((4 : ℝ) / 5) ^ (J + 1 + t) := by
          refine sum_bij (fun j _ => j - (J + 1)) ?_ ?_ ?_ ?_
          · intro j hj; simp only [mem_Icc, mem_range] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Icc] at hj₁ hj₂; omega
          · intro t ht; rw [mem_range] at ht; refine ⟨J + 1 + t, mem_Icc.2 (by omega), by omega⟩
          · intro j hj; rw [mem_Icc] at hj; congr 1; omega
      _ = ((4 : ℝ) / 5) ^ (J + 1) * ∑ t ∈ range (k0 - J), ((4 : ℝ) / 5) ^ t := by
          rw [mul_sum]; apply sum_congr rfl; intro t _; rw [pow_add]
      _ ≤ ((4 : ℝ) / 5) ^ (J + 1) * (1 / (1 - (4 : ℝ) / 5)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [geom_sum_eq (by norm_num)]
          have hnn : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ (k0 - J) := by positivity
          have heq : (((4 : ℝ) / 5) ^ (k0 - J) - 1) / ((4 : ℝ) / 5 - 1) =
              5 * (1 - ((4 : ℝ) / 5) ^ (k0 - J)) := by ring
          rw [heq]; linarith
      _ = 5 * ((4 : ℝ) / 5) ^ (J + 1) := by ring
  -- Lower half combined: Icc (J + 1) (m / 2)
  have hlower : ∑ j ∈ Icc (J + 1) (m / 2), (termU m r j : ℝ) ≤ (5 + 1 / 4 : ℝ) * ((4 : ℝ) / 5) ^ (J + 1) := by
    have hset : Icc (J + 1) (m / 2) = Icc (J + 1) k0 ∪ Icc (k0 + 1) (m / 2) := by
      ext j; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc (J + 1) k0) (Icc (k0 + 1) (m / 2)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hset, sum_union hdisj]
    linarith
  -- Upper half inner: Ico (m / 2 + 1) (m - J)
  have hupper_in : ∑ j ∈ Ico (m / 2 + 1) (m - J), (termU m r j : ℝ) ≤
      ∑ l ∈ Icc (J + 1) (m / 2), (termU m r l : ℝ) := by
    have hle_each : ∑ j ∈ Ico (m / 2 + 1) (m - J), (termU m r j : ℝ) ≤
        ∑ j ∈ Ico (m / 2 + 1) (m - J), (termU m r (m - j) : ℝ) := by
      apply sum_le_sum; intro j hj; rw [mem_Ico] at hj
      have hsymQ := termU_symm m r j (by omega) (by omega)
      have hsymR : (termU m r j : ℝ) = (((m - j : ℕ) : ℝ) / (j : ℝ)) * (termU m r (m - j) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) hsymQ; simpa using this
      rw [hsymR]
      have hnn : (0 : ℝ) ≤ termU m r (m - j) := by
        exact_mod_cast (termU_nonneg hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C m r (m - j) (by omega) (by omega))
      have hrat : ((m - j : ℕ) : ℝ) / (j : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < j by omega))]
        exact_mod_cast (show m - j ≤ j by omega)
      exact le_trans (mul_le_mul_of_nonneg_right hrat hnn) (by linarith)
    refine le_trans hle_each ?_
    have hbij : ∑ j ∈ Ico (m / 2 + 1) (m - J), (termU m r (m - j) : ℝ) =
        ∑ l ∈ Icc (J + 1) (m - (m / 2 + 1)), (termU m r l : ℝ) := by
      refine sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico, mem_Icc] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Ico] at hj₁ hj₂; omega
      · intro l hl; rw [mem_Icc] at hl; refine ⟨m - l, mem_Ico.2 (by omega), by omega⟩
      · intro j _; rfl
    rw [hbij]
    apply sum_le_sum_of_subset_of_nonneg
    · intro l hl; simp only [mem_Icc] at hl ⊢; omega
    · intro l _ _
      exact_mod_cast (termU_nonneg hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C m r l (by omega) (by omega))
  -- Upper half corner: Ico (m - J) m
  have hupper_cor : ∑ j ∈ Ico (m - J) m, (termU m r j : ℝ) =
      ∑ l ∈ Icc 1 J, ((l : ℝ) / ((m - l : ℕ) : ℝ)) * (termU m r l : ℝ) := by
    refine sum_bij (fun j _ => m - j) ?_ ?_ ?_ ?_
    · intro j hj; simp only [mem_Ico, mem_Icc] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_Ico] at hj₁ hj₂; omega
    · intro l hl; rw [mem_Icc] at hl; refine ⟨m - l, mem_Ico.2 (by omega), by omega⟩
    · intro j hj; rw [mem_Ico] at hj
      have hsymQ := termU_symm m r j (by omega) (by omega)
      have hsymR : (termU m r j : ℝ) = (((m - j : ℕ) : ℝ) / (j : ℝ)) * (termU m r (m - j) : ℝ) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) hsymQ; simpa using this
      rw [hsymR, show m - (m - j) = j by omega]
  -- Split Ico (J + 1) m into the 3 disjoint intervals
  have hsplit : Ico (J + 1) m = Icc (J + 1) (m / 2) ∪ (Ico (m / 2 + 1) (m - J) ∪ Ico (m - J) m) := by
    ext j; simp only [mem_Ico, mem_Icc, mem_union]; omega
  have hd1 : Disjoint (Ico (m / 2 + 1) (m - J)) (Ico (m - J) m) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Ico] at h1 h2; omega
  have hd2 : Disjoint (Icc (J + 1) (m / 2)) (Ico (m / 2 + 1) (m - J) ∪ Ico (m - J) m) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ico, mem_union] at h1 h2; omega
  rw [hsplit, sum_union hd2, sum_union hd1, hupper_cor]
  have h45nn : (0 : ℝ) ≤ ((4 : ℝ) / 5) ^ (J + 1) := by positivity
  linarith

-- The limit constant LVal = 1 / (1 + sigmaVal)
noncomputable def wTerm (j : ℕ) : ℝ := (tcCoeff j : ℝ) * (uVal ^ 2) ^ j

noncomputable def sigmaVal : ℝ := ∑' j : ℕ, wTerm (j + 1)

lemma wTerm_nonneg (j : ℕ) : 0 ≤ wTerm j := by
  unfold wTerm
  have : (0 : ℝ) ≤ tcCoeff j := by exact_mod_cast (le_of_lt (tcCoeff_pos j))
  positivity

lemma wTerm_succ_le (j : ℕ) : wTerm (j + 1) ≤ (1 / 2 : ℝ) * ((5 : ℝ) / 12) ^ (j + 1) := by
  unfold wTerm
  have htc : (tcCoeff (j + 1) : ℝ) ≤ 1 / 2 := by
    have := Rat.cast_le (K := ℝ).2 (tcCoeff_succ_le_half j); simpa using this
  have hu : (uVal ^ 2) ^ (j + 1) ≤ ((5 : ℝ) / 12) ^ (j + 1) :=
    pow_le_pow_left₀ (sq_nonneg uVal) (le_of_lt uVal_sq_lt) (j + 1)
  exact mul_le_mul htc hu (by positivity) (by norm_num)

lemma wTerm_summable : Summable (fun j : ℕ => wTerm (j + 1)) := by
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) * ((5 : ℝ) / 12) ^ (j + 1)) := by
    have h1 := (summable_geometric_of_lt_one (r := (5 : ℝ) / 12) (by norm_num) (by norm_num)).mul_left
      ((1 / 2 : ℝ) * ((5 : ℝ) / 12))
    refine h1.congr (fun j => ?_); rw [pow_succ]; ring
  exact Summable.of_nonneg_of_le (fun j => wTerm_nonneg (j + 1)) wTerm_succ_le hgeom

lemma sigmaVal_pos : 0 < sigmaVal := by
  unfold sigmaVal
  have h0 : 0 < wTerm 1 := by
    unfold wTerm
    have htc : (0 : ℝ) < tcCoeff 1 := by exact_mod_cast (tcCoeff_pos 1)
    have ⟨hu1, _⟩ := uVal_bounds
    positivity
  exact lt_of_lt_of_le h0 (wTerm_summable.le_tsum 0 (fun j _ => wTerm_nonneg (j + 1)))

lemma sigmaVal_le : sigmaVal ≤ 5 / 14 := by
  unfold sigmaVal
  have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) * ((5 : ℝ) / 12) ^ (j + 1)) := by
    have h1 := (summable_geometric_of_lt_one (r := (5 : ℝ) / 12) (by norm_num) (by norm_num)).mul_left
      ((1 / 2 : ℝ) * ((5 : ℝ) / 12))
    refine h1.congr (fun j => ?_); rw [pow_succ]; ring
  have htsum_eq : ∑' j : ℕ, (1 / 2 : ℝ) * ((5 : ℝ) / 12) ^ (j + 1) = 5 / 14 := by
    have h1 : (fun j : ℕ => (1 / 2 : ℝ) * ((5 : ℝ) / 12) ^ (j + 1)) =
        fun j : ℕ => ((1 / 2 : ℝ) * ((5 : ℝ) / 12)) * ((5 : ℝ) / 12) ^ j := by
      ext j; rw [pow_succ]; ring
    rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [← htsum_eq]
  exact wTerm_summable.tsum_le_tsum wTerm_succ_le hgeom

noncomputable def LVal : ℝ := 1 / (1 + sigmaVal)

lemma LVal_pos : 0 < LVal := by
  unfold LVal
  have := sigmaVal_pos
  positivity

lemma LVal_lt_one : LVal < 1 := by
  unfold LVal
  rw [div_lt_one (by linarith [sigmaVal_pos])]
  linarith [sigmaVal_pos]

lemma LVal_fixed_point : 1 - LVal * sigmaVal = LVal := by
  unfold LVal
  have hne : 1 + sigmaVal ≠ 0 := by linarith [sigmaVal_pos]
  field_simp [hne]; ring

lemma tendsto_wTerm_prefix :
    Tendsto (fun J : ℕ => ∑ j ∈ Icc 1 J, wTerm j) atTop (nhds sigmaVal) := by
  have h := wTerm_summable.hasSum.tendsto_sum_nat
  refine h.congr (fun J => ?_)
  refine sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
  · intro k₁ _ k₂ _ h; omega
  · intro j hj; rw [mem_Icc] at hj; refine ⟨j - 1, mem_range.2 (by omega), by omega⟩
  · intro k _; rfl

-- Finite-step contraction: A258220 (2 * n) n / S_fn (2 * n) n → LVal!
include hg_zero hg_succ hA_eq_g hconv hdelta_add hdelta_const_mul hdelta_sum hdelta_const
  hdelta_mul_linear hdelta_mul_mono_deg hdelta_mul_mono hdelta_mul_nonneg
  hdelta_P_nonneg hdelta_P_gt hdelta_P_eq_C hdelta_P_range1 hdelta_P_range2
  hc0_pos hIinf_pos htendsto_C in
theorem tendsto_ratio_L :
    Tendsto (fun n : ℕ => (A258220 (2 * n) n : ℝ) / (S_fn (2 * n) n : ℝ)) atTop (nhds LVal) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: Pick D with (3 / 5) ^ D < ε / 2
  have hD_ev : ∀ᶠ D : ℕ in atTop, ((3 : ℝ) / 5) ^ D < ε / 2 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually (gt_mem_nhds (by linarith))
  rcases hD_ev.exists with ⟨D, hD⟩
  -- Step 2: Set η = min (ε / 20) (1 / 20), pick J ≥ 1 with 11 * (4/5)^(J+1) < η and |∑_{1..J} wTerm - sigmaVal| < η
  set η : ℝ := min (ε / 20) (1 / 20)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hJ1 : ∀ᶠ J : ℕ in atTop, 11 * ((4 : ℝ) / 5) ^ (J + 1) < η := by
    have hlim : Tendsto (fun J : ℕ => 11 * ((4 : ℝ) / 5) ^ (J + 1)) atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ) / 5) (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
      simpa using (tendsto_const_nhds (x := (11 : ℝ))).mul h
    exact hlim.eventually (gt_mem_nhds hη)
  have hJ2 : ∀ᶠ J : ℕ in atTop, |∑ j ∈ Icc 1 J, wTerm j - sigmaVal| < η := by
    rcases (Metric.tendsto_atTop.1 tendsto_wTerm_prefix) η hη with ⟨J0, hJ0⟩
    refine eventually_atTop.2 ⟨J0, fun J hJ => ?_⟩
    simpa [Real.dist_eq] using hJ0 J hJ
  rcases ((eventually_ge_atTop 1).and (hJ1.and hJ2)).exists with ⟨J, hJ_ge1, hJ_tail, hJ_sum⟩
  -- Step 3: Uniform eventual bounds on the finite grid G = range (J * D + 1) ×ˢ range (J * D + 1)
  set G := range (J * D + 1) ×ˢ range (J * D + 1)
  have hev_grid : ∀ᶠ n : ℕ in atTop,
      (J * D + 10 ≤ n) ∧
      ∀ p ∈ G,
        (∀ j ∈ Icc 1 J, |(termU (2 * n - p.1) (n - p.2) j : ℝ) - wTerm j| ≤ η / (J : ℝ)) ∧
        ∑ j ∈ Ico (J + 1) (2 * n - p.1), (termU (2 * n - p.1) (n - p.2) j : ℝ) ≤ η := by
    have hgrid_each : ∀ p ∈ G, ∀ᶠ n : ℕ in atTop,
        (∀ j ∈ Icc 1 J, |(termU (2 * n - p.1) (n - p.2) j : ℝ) - wTerm j| ≤ η / (J : ℝ)) ∧
        ∑ j ∈ Ico (J + 1) (2 * n - p.1), (termU (2 * n - p.1) (n - p.2) j : ℝ) ≤ η := by
      intro p _
      have hj_all : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Icc 1 J,
          |(termU (2 * n - p.1) (n - p.2) j : ℝ) - wTerm j| ≤ η / (J : ℝ) := by
        rw [eventually_all_finset]
        intro j hj
        have hpos : 0 < η / (J : ℝ) := by
          have : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
          positivity
        have hlim := tendsto_termU_fixed hdelta_mul_linear hdelta_P_eq_C c0Val Iinf hc0_pos hIinf_pos htendsto_C
          p.1 p.2 j (mem_Icc.1 hj).1
        rcases (Metric.tendsto_atTop.1 hlim) (η / (J : ℝ)) hpos with ⟨N1, hN1⟩
        refine eventually_atTop.2 ⟨N1, fun n hn => ?_⟩
        exact le_of_lt (by simpa [Real.dist_eq, wTerm] using hN1 n hn)
      have htail := full_tail_bound hdelta_mul_linear hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C
        hdelta_P_range1 hdelta_P_range2 c0Val Iinf hc0_pos hIinf_pos htendsto_C p.1 p.2 J hJ_ge1
      filter_upwards [hj_all, htail] with n h1 h2
      exact ⟨h1, le_trans h2 (le_of_lt hJ_tail)⟩
    have hall : ∀ᶠ n : ℕ in atTop, ∀ p ∈ G,
        (∀ j ∈ Icc 1 J, |(termU (2 * n - p.1) (n - p.2) j : ℝ) - wTerm j| ≤ η / (J : ℝ)) ∧
        ∑ j ∈ Ico (J + 1) (2 * n - p.1), (termU (2 * n - p.1) (n - p.2) j : ℝ) ≤ η :=
      (eventually_all_finset G).2 hgrid_each
    exact (eventually_ge_atTop (J * D + 10)).and hall
  rcases eventually_atTop.1 hev_grid with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨hn_big, hgrid⟩
  -- Define rho a b = T (2n - a) (n - b) / S (2n - a) (n - b)
  let rho : ℕ → ℕ → ℝ := fun a b => (A258220 (2 * n - a) (n - b) : ℝ) / (S_fn (2 * n - a) (n - b) : ℝ)
  -- Prove by induction on d ≤ D: ∀ a b, a + J * d ≤ J * D → b + J * d ≤ J * D → |rho a b - LVal| ≤ (3/5)^d + 10 * η
  have hind : ∀ d ≤ D, ∀ a b, a + J * d ≤ J * D → b + J * d ≤ J * D →
      |rho a b - LVal| ≤ ((3 : ℝ) / 5) ^ d + 10 * η := by
    intro d
    induction d with
    | zero =>
        intro _ a b ha hb
        simp only [pow_zero]
        have hSpos : (0 : ℝ) < S_fn (2 * n - a) (n - b) := by
          exact_mod_cast (S_fn_pos hdelta_P_eq_C (2 * n - a) (n - b) (by omega) (by omega))
        have hTnn : (0 : ℝ) ≤ A258220 (2 * n - a) (n - b) := by
          exact_mod_cast (A258220_nonneg g hg_zero hg_succ hA_eq_g hdelta_add hdelta_sum hdelta_const
            hdelta_mul_linear hdelta_mul_nonneg (2 * n - a) (n - b))
        have hTle : (A258220 (2 * n - a) (n - b) : ℝ) ≤ S_fn (2 * n - a) (n - b) := by
          exact_mod_cast (T_le_S g hg_zero hg_succ hA_eq_g hconv hdelta_add hdelta_const_mul hdelta_sum
            hdelta_const hdelta_mul_linear hdelta_mul_nonneg hdelta_P_nonneg (2 * n - a) (n - b) (by omega))
        have hrho_nn : 0 ≤ rho a b := div_nonneg hTnn (le_of_lt hSpos)
        have hrho_le1 : rho a b ≤ 1 := (div_le_one hSpos).2 hTle
        have hL0 := LVal_pos
        have hL1 := LVal_lt_one
        rw [abs_le]; constructor <;> linarith
    | succ d ih =>
        intro hd1 a b ha hb
        have hJd : J * d + J = J * (d + 1) := by ring
        have hJle : J * (d + 1) ≤ J * D := Nat.mul_le_mul_left J hd1
        set E : ℝ := ((3 : ℝ) / 5) ^ d + 10 * η
        have hE_pos : 0 < E := by dsimp only [E]; positivity
        rcases exists_rat_btwn (show LVal + E < LVal + E + η / 10 by linarith) with ⟨q_hi, hq_hi_lo, hq_hi_hi⟩
        rcases exists_rat_btwn (show LVal - E - η / 10 < LVal - E by linarith) with ⟨q_lo, hq_lo_lo, hq_lo_hi⟩
        set m := 2 * n - a
        set r := n - b
        have hpG : (a, b) ∈ G := by simp only [G, mem_product, mem_range]; omega
        rcases hgrid (a, b) hpG with ⟨hU_close, hU_tail⟩
        have hSposQ : 0 < S_fn m r := S_fn_pos hdelta_P_eq_C m r (by omega) (by omega)
        have hSposR : (0 : ℝ) < S_fn m r := by exact_mod_cast hSposQ
        -- Main identity: rho a b = 1 - ∑_{j=1}^J termA j - tailA
        let termA : ℕ → ℝ := fun j =>
          ((tcCoeff j : ℝ) * (delta r (fun k => P_fn j k * A258219 (m - j) k) : ℝ)) / (S_fn m r : ℝ)
        have hrho_eq : rho a b = 1 - ∑ j ∈ Icc 1 J, termA j - ∑ j ∈ Ico (J + 1) m, termA j := by
          have hconv_id := T_add_conv_eq_S hconv hdelta_add hdelta_const_mul hdelta_sum m r (by omega)
          have hsplit : Ico 1 m = Icc 1 J ∪ Ico (J + 1) m := by
            ext j; simp only [mem_Ico, mem_Icc, mem_union]; omega
          have hdisj : Disjoint (Icc 1 J) (Ico (J + 1) m) := by
            rw [Finset.disjoint_left]; intro j h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
          rw [hsplit, sum_union hdisj] at hconv_id
          have hR : (A258220 m r : ℝ) +
              (∑ j ∈ Icc 1 J, (tcCoeff j : ℝ) * (delta r (fun k => P_fn j k * A258219 (m - j) k) : ℝ)) +
              (∑ j ∈ Ico (J + 1) m, (tcCoeff j : ℝ) * (delta r (fun k => P_fn j k * A258219 (m - j) k) : ℝ)) =
              (S_fn m r : ℝ) := by
            have h' := congrArg (fun x : ℚ => (x : ℝ)) hconv_id
            push_cast at h'; linarith
          dsimp only [rho, termA]
          change (A258220 m r : ℝ) / (S_fn m r : ℝ) = _
          rw [← sum_div, ← sum_div]
          field_simp [ne_of_gt hSposR]; linarith
        -- Tail bound: 0 ≤ ∑_{J+1..m-1} termA j ≤ η
        have htail_nn : 0 ≤ ∑ j ∈ Ico (J + 1) m, termA j := by
          apply sum_nonneg; intro j _
          dsimp only [termA]
          apply div_nonneg _ (le_of_lt hSposR)
          have hQ : 0 ≤ tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) :=
            mul_nonneg (le_of_lt (tcCoeff_pos j))
              (hdelta_mul_nonneg (P_fn j) (fun k => A258219 (m - j) k) r (hdelta_P_nonneg j)
                (delta_A258219_nonneg g hg_zero hg_succ hA_eq_g hdelta_add hdelta_sum hdelta_const
                  hdelta_mul_linear hdelta_mul_nonneg (m - j)))
          have := Rat.cast_nonneg (K := ℝ).2 hQ; simpa using this
        have htail_le : ∑ j ∈ Ico (J + 1) m, termA j ≤ η := by
          refine le_trans ?_ hU_tail
          apply sum_le_sum; intro j hj; rw [mem_Ico] at hj
          dsimp only [termA]
          have hleQ : tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) / S_fn m r ≤ termU m r j := by
            unfold termU
            apply div_le_div_of_nonneg_right _ (le_of_lt hSposQ)
            have hmono := hdelta_mul_mono (P_fn j) (fun k => A258219 (m - j) k)
              (fun k => (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) * P_fn (m - j) k) r
              (hdelta_P_nonneg j) (fun s _ => by
                rw [hdelta_const_mul]
                exact T_le_S g hg_zero hg_succ hA_eq_g hconv hdelta_add hdelta_const_mul hdelta_sum
                  hdelta_const hdelta_mul_linear hdelta_mul_nonneg hdelta_P_nonneg (m - j) s (by omega))
            have hrew : delta r (fun k => P_fn j k * ((2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) * P_fn (m - j) k)) =
                (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j)) * delta r (fun k => P_fn j k * P_fn (m - j) k) := by
              rw [← hdelta_const_mul]
              congr 1; ext k; ring
            rw [hrew] at hmono
            have := mul_le_mul_of_nonneg_left hmono (le_of_lt (tcCoeff_pos j))
            linarith
          have := Rat.cast_le (K := ℝ).2 hleQ; simpa using this
        -- Main sum comparison: q_lo * termU ≤ termA ≤ q_hi * termU for every j ∈ Icc 1 J!
        have hmain_bounds : ∀ j ∈ Icc 1 J,
            (q_lo : ℝ) * (termU m r j : ℝ) ≤ termA j ∧ termA j ≤ (q_hi : ℝ) * (termU m r j : ℝ) := by
          intro j hj; rw [mem_Icc] at hj
          have hIH_range : ∀ s, r - j ≤ s → s ≤ r →
              q_lo * S_fn (m - j) s ≤ delta s (fun k => A258219 (m - j) k) ∧
              delta s (fun k => A258219 (m - j) k) ≤ q_hi * S_fn (m - j) s := by
            intro s hs1 hs2
            set b' := b + (r - s)
            have hs_eq : s = n - b' := by omega
            have hm_eq : m - j = 2 * n - (a + j) := by omega
            have hih_ab := ih (by omega) (a + j) b' (by omega) (by omega)
            rw [abs_le] at hih_ab
            have hS_ab_pos : (0 : ℝ) < S_fn (2 * n - (a + j)) (n - b') := by
              exact_mod_cast (S_fn_pos hdelta_P_eq_C (2 * n - (a + j)) (n - b') (by omega) (by omega))
            have h1 : (q_lo : ℝ) * (S_fn (2 * n - (a + j)) (n - b') : ℝ) ≤ (A258220 (2 * n - (a + j)) (n - b') : ℝ) := by
              have hlo : (q_lo : ℝ) ≤ rho (a + j) b' := by linarith
              exact (le_div_iff₀ hS_ab_pos).1 hlo
            have h2 : (A258220 (2 * n - (a + j)) (n - b') : ℝ) ≤ (q_hi : ℝ) * (S_fn (2 * n - (a + j)) (n - b') : ℝ) := by
              have hhi : rho (a + j) b' ≤ (q_hi : ℝ) := by linarith
              exact (div_le_iff₀ hS_ab_pos).1 hhi
            rw [hm_eq, hs_eq]
            constructor
            · exact_mod_cast h1
            · exact_mod_cast h2
          have hloQ : q_lo * termU m r j ≤ tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) / S_fn m r := by
            unfold termU
            rw [mul_div_assoc']
            apply div_le_div_of_nonneg_right _ (le_of_lt hSposQ)
            have hmono := hdelta_mul_mono_deg (P_fn j)
              (fun k => (q_lo * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))) * P_fn (m - j) k)
              (fun k => A258219 (m - j) k) j r (hdelta_P_gt j) (hdelta_P_nonneg j)
              (fun s hs1 hs2 => by
                rw [hdelta_const_mul]
                have := (hIH_range s hs1 hs2).1
                unfold S_fn at this; linarith)
            have hrew : delta r (fun k => P_fn j k * ((q_lo * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))) * P_fn (m - j) k)) =
                (q_lo * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))) * delta r (fun k => P_fn j k * P_fn (m - j) k) := by
              rw [← hdelta_const_mul]; congr 1; ext k; ring
            rw [hrew] at hmono
            have := mul_le_mul_of_nonneg_left hmono (le_of_lt (tcCoeff_pos j))
            linarith
          have hhiQ : tcCoeff j * delta r (fun k => P_fn j k * A258219 (m - j) k) / S_fn m r ≤ q_hi * termU m r j := by
            unfold termU
            rw [mul_div_assoc']
            apply div_le_div_of_nonneg_right _ (le_of_lt hSposQ)
            have hmono := hdelta_mul_mono_deg (P_fn j)
              (fun k => A258219 (m - j) k)
              (fun k => (q_hi * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))) * P_fn (m - j) k)
              j r (hdelta_P_gt j) (hdelta_P_nonneg j)
              (fun s hs1 hs2 => by
                rw [hdelta_const_mul]
                have := (hIH_range s hs1 hs2).2
                unfold S_fn at this; linarith)
            have hrew : delta r (fun k => P_fn j k * ((q_hi * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))) * P_fn (m - j) k)) =
                (q_hi * (2 * ((m - j : ℕ) : ℚ) * tcCoeff (m - j))) * delta r (fun k => P_fn j k * P_fn (m - j) k) := by
              rw [← hdelta_const_mul]; congr 1; ext k; ring
            rw [hrew] at hmono
            have := mul_le_mul_of_nonneg_left hmono (le_of_lt (tcCoeff_pos j))
            linarith
          dsimp only [termA]
          exact ⟨by have := Rat.cast_le (K := ℝ).2 hloQ; simpa using this,
                 by have := Rat.cast_le (K := ℝ).2 hhiQ; simpa using this⟩
        -- Sum over j ∈ Icc 1 J
        set UJ : ℝ := ∑ j ∈ Icc 1 J, (termU m r j : ℝ)
        have hUJ_nn : 0 ≤ UJ := sum_nonneg fun j _ => by
          exact_mod_cast (termU_nonneg hdelta_mul_nonneg hdelta_P_nonneg hdelta_P_eq_C m r j (by omega) (by omega))
        have hsumA_lo : (q_lo : ℝ) * UJ ≤ ∑ j ∈ Icc 1 J, termA j := by
          rw [mul_sum]; exact sum_le_sum (fun j hj => (hmain_bounds j hj).1)
        have hsumA_hi : ∑ j ∈ Icc 1 J, termA j ≤ (q_hi : ℝ) * UJ := by
          rw [mul_sum]; exact sum_le_sum (fun j hj => (hmain_bounds j hj).2)
        have hUJ_close : |UJ - sigmaVal| ≤ 2 * η := by
          have h1 : |UJ - ∑ j ∈ Icc 1 J, wTerm j| ≤ η := by
            dsimp only [UJ]
            rw [← sum_sub_distrib]
            calc |∑ j ∈ Icc 1 J, ((termU m r j : ℝ) - wTerm j)|
                ≤ ∑ j ∈ Icc 1 J, |(termU m r j : ℝ) - wTerm j| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j ∈ Icc 1 J, (η / (J : ℝ)) := sum_le_sum hU_close
              _ = ((Icc 1 J).card : ℝ) * (η / (J : ℝ)) := by rw [sum_const, nsmul_eq_mul]
              _ = η := by
                  rw [Nat.card_Icc, show J + 1 - 1 = J by omega]
                  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
                  field_simp [ne_of_gt hJpos]
          have htri := abs_add_le (UJ - ∑ j ∈ Icc 1 J, wTerm j) (∑ j ∈ Icc 1 J, wTerm j - sigmaVal)
          have heq : (UJ - ∑ j ∈ Icc 1 J, wTerm j) + (∑ j ∈ Icc 1 J, wTerm j - sigmaVal) = UJ - sigmaVal := by ring
          rw [heq] at htri; linarith
        have hUJ_le : UJ ≤ 3 / 5 := by
          have h1 := (abs_le.1 hUJ_close).2
          have h2 := sigmaVal_le
          have hη2 : η ≤ 1 / 20 := min_le_right _ _
          linarith
        -- Final contraction arithmetic!
        have hfix := LVal_fixed_point
        have hL0 := LVal_pos
        have hL1 := LVal_lt_one
        have hU_abs := abs_le.1 hUJ_close
        have hL_diff_lo : -(2 * η) ≤ LVal * (sigmaVal - UJ) := by nlinarith
        have hL_diff_hi : LVal * (sigmaVal - UJ) ≤ 2 * η := by nlinarith
        have hcontr : (E + η / 10) * UJ ≤ (E + η / 10) * (3 / 5) :=
          mul_le_mul_of_nonneg_left hUJ_le (by linarith)
        have hstep_alg : (E + η / 10) * (3 / 5) + 3 * η ≤ ((3 : ℝ) / 5) ^ (d + 1) + 10 * η := by
          dsimp only [E]; rw [pow_succ]; linarith
        rw [hrho_eq, abs_le]
        constructor
        · -- Lower bound on rho a b - LVal
          have h1 : LVal * (sigmaVal - UJ) - ((q_hi : ℝ) - LVal) * UJ - η ≤
              1 - ∑ j ∈ Icc 1 J, termA j - ∑ j ∈ Ico (J + 1) m, termA j - LVal := by linarith
          have h2 : ((q_hi : ℝ) - LVal) * UJ ≤ (E + η / 10) * UJ :=
            mul_le_mul_of_nonneg_right (by linarith) hUJ_nn
          linarith
        · -- Upper bound on rho a b - LVal
          have h1 : 1 - ∑ j ∈ Icc 1 J, termA j - ∑ j ∈ Ico (J + 1) m, termA j - LVal ≤
              LVal * (sigmaVal - UJ) + (LVal - (q_lo : ℝ)) * UJ := by linarith
          have h2 : (LVal - (q_lo : ℝ)) * UJ ≤ (E + η / 10) * UJ :=
            mul_le_mul_of_nonneg_right (by linarith) hUJ_nn
          linarith
  have hfinal := hind D le_rfl 0 0 (by omega) (by omega)
  simp only [rho, Nat.sub_zero] at hfinal
  rw [Real.dist_eq]
  have hη_le : η ≤ ε / 20 := min_le_left _ _
  linarith

-- MAIN THEOREM!
include hg_zero hg_succ hA_eq_g hconv hdelta_add hdelta_const_mul hdelta_sum hdelta_const
  hdelta_mul_linear hdelta_mul_mono_deg hdelta_mul_mono hdelta_mul_nonneg
  hdelta_P_nonneg hdelta_P_gt hdelta_P_eq_C hdelta_P_range1 hdelta_P_range2
  hc0_pos hIinf_pos htendsto_C in
theorem main_from_modules :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ => (a n : ℝ) /
          (c * ((51 * Real.sqrt 17 - 107) / 4) ^ n *
            (Nat.factorial n : ℝ) / Real.sqrt (n : ℝ)))
        Filter.atTop (nhds 1) := by
  set cS : ℝ := 4 * c0Val * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) * (1 / Real.sqrt Real.pi) *
    (R_ab 0 0 * (2 * Iinf))
  have hcS_pos : 0 < cS := by
    dsimp only [cS]
    have hR0 : R_ab 0 0 = 1 := by simp [R_ab]
    rw [hR0]
    have hpi := Real.pi_pos
    positivity
  set c : ℝ := LVal * cS
  have hc_pos : 0 < c := mul_pos LVal_pos hcS_pos
  refine ⟨c, hc_pos, ?_⟩
  have hnorm : Tendsto (fun n : ℕ =>
      (a n : ℝ) * Real.sqrt (n : ℝ) / (dVal ^ n * (Nat.factorial n : ℝ))) atTop (nhds c) := by
    have hprod := (tendsto_ratio_L g hg_zero hg_succ hA_eq_g hconv hdelta_add hdelta_const_mul hdelta_sum
      hdelta_const hdelta_mul_linear hdelta_mul_mono_deg hdelta_mul_mono hdelta_mul_nonneg
      hdelta_P_nonneg hdelta_P_gt hdelta_P_eq_C hdelta_P_range1 hdelta_P_range2
      c0Val Iinf hc0_pos hIinf_pos htendsto_C).mul
      (tendsto_S_main hdelta_P_eq_C c0Val Iinf hc0_pos htendsto_C)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold a
    have hSpos : (0 : ℝ) < S_fn (2 * n) n := by
      exact_mod_cast (S_fn_pos hdelta_P_eq_C (2 * n) n hn (by omega))
    field_simp [ne_of_gt hSpos]
  have hdiv := hnorm.div_const c
  rw [div_self (ne_of_gt hc_pos)] at hdiv
  refine hdiv.congr (fun n => ?_)
  unfold dVal
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end WithModules
end OMA.A292692Contract


theorem OMA.solution : type_of% @OMA.S_oeis_a292692.main := by
  exact OMA.A292692Contract.main_from_modules
    OMA.A292692Proof.g
    OMA.A292692Proof.g_zero
    OMA.A292692Proof.g_succ
    OMA.A292692Proof.A258219_eq_g
    OMA.A292692Proof.conv_identity
    OMA.A292692Delta.delta_add
    OMA.A292692Delta.delta_const_mul
    (fun s r f => OMA.A292692Delta.delta_sum s r f)
    OMA.A292692Delta.delta_const
    OMA.A292692Delta.delta_mul_linear
    (fun f g₁ g₂ d r hdeg hnn hle =>
      OMA.A292692Delta.delta_mul_mono_deg d r f g₁ g₂ (fun a _ => hnn a) hdeg hle)
    (fun f g₁ g₂ r hnn hle =>
      OMA.A292692Delta.delta_mul_mono r f g₁ g₂ (fun a _ => hnn a) hle)
    (fun f h r hf hh =>
      OMA.A292692Delta.delta_mul_nonneg r f h (fun a _ => hf a) (fun b _ => hh b))
    OMA.A292692Delta.delta_P_nonneg
    OMA.A292692Delta.delta_P_eq_zero_of_gt
    OMA.A292692Delta.delta_P_eq_C_sum
    OMA.A292692Delta.delta_P_mul_range1
    OMA.A292692Range2.delta_P_mul_le_four_pow
    OMA.A292692Asymp1.c0Val
    OMA.A292692Asymp1.Iinf
    OMA.A292692Asymp1.c0Val_pos
    OMA.A292692Asymp1.Iinf_pos
    OMA.A292692Asymp1.tendsto_C_sum_ab
