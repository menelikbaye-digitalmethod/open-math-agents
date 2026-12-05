import OMAStatements.S_mo_210018
/- References:
Immanuel Weihnachten, Lower bound on the probability of guessing the mode in a small multinomial sample (2015), https://mathoverflow.net/q/210018
Niccolò D’Archivio, George Giakkoupis, Frédéric Giroire, and Emanuele Natale, Plurality Consensus for h-Majority via First-Repetition Rules, Lemma 4 (2026), https://arxiv.org/abs/2611.16037
-/

-- Problem: mo-210018 (statement written in this run, statements/mo-210018.lean)
-- Credit: @julianibarz

open scoped BigOperators
open Finset

namespace OMA.MO210018

lemma swap_power {u v : ℝ} (huv : v ≤ u) (hv : 0 ≤ v)
    {a b : ℕ} (hab : b ≤ a) : 0 ≤ u^a * v^b - v^a * u^b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, pow_add]
  calc
    _ = (u^b * v^b) * (u^r - v^r) := by ring
    _ ≥ 0 := mul_nonneg (mul_nonneg (pow_nonneg (hv.trans huv) _) (pow_nonneg hv _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hv huv _))

lemma triple_power {u v w : ℝ} (huv : v ≤ u) (huw : w ≤ u)
    (hv : 0 ≤ v) (hw : 0 ≤ w) {a b d : ℕ} (hab : b ≤ a) (had : d ≤ a) :
    0 ≤ w^b * (u^a * v^d - v^a * u^d) - w^a * (u^b * v^d - v^b * u^d) := by
  by_cases h : b ≤ d
  · exact sub_nonneg.mpr (le_trans
      (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hw _) (by
        have := swap_power huv hv h
        linarith))
      (mul_nonneg (pow_nonneg hw _) (swap_power huv hv had)))
  · have hdb := le_of_lt (lt_of_not_ge h)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hdb
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [pow_add, pow_add, pow_add]
    calc
      _ = w^(d+r) * (u^d * v^d) *
          ((u^s - w^s) * (u^r - v^r) + v^r * (u^s - v^s)) := by
            simp only [pow_add]
            ring
      _ ≥ 0 := by
        apply mul_nonneg (mul_nonneg (pow_nonneg hw _)
          (mul_nonneg (pow_nonneg (hv.trans huv) _) (pow_nonneg hv _)))
        exact add_nonneg
          (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hw huw _))
            (sub_nonneg.mpr (pow_le_pow_left₀ hv huv _)))
          (mul_nonneg (pow_nonneg hv _) (sub_nonneg.mpr (pow_le_pow_left₀ hv huv _)))

-- Sum the reward over all assignments of the category probabilities to labels.
-- Swapping the two candidate labels and the two rewarded roles gives orbits
-- on which choosing the label with maximal count has nonnegative advantage.
section Rules

variable {A : Type} [Fintype A] [DecidableEq A]

def likelihood (p : A → ℝ) (h : A → ℕ) (σ : Equiv.Perm A) : ℝ :=
  ∏ a, p (σ a) ^ h a

def prize (i j a : A) : ℝ :=
  (if a = i then 1 else 0) - (if a = j then 1 else 0)

def reward (p : A → ℝ) (h : A → ℕ) (i j a b : A) (σ : Equiv.Perm A) : ℝ :=
  (prize i j (σ a) - prize i j (σ b)) * likelihood p h σ

def swapIn (a b : A) : Equiv.Perm A ≃ Equiv.Perm A where
  toFun σ := (Equiv.swap a b).trans σ
  invFun σ := (Equiv.swap a b).trans σ
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

def swapOut (i j : A) : Equiv.Perm A ≃ Equiv.Perm A where
  toFun σ := σ.trans (Equiv.swap i j)
  invFun σ := σ.trans (Equiv.swap i j)
  left_inv σ := by ext x; simp
  right_inv σ := by ext x; simp

lemma swapIn_eval (a b : A) (σ : Equiv.Perm A) (x : A) :
    swapIn a b σ x = σ (Equiv.swap a b x) := rfl

lemma swapOut_eval (i j : A) (σ : Equiv.Perm A) (x : A) :
    swapOut i j σ x = Equiv.swap i j (σ x) := rfl

lemma swapIn_out (a b i j : A) (σ : Equiv.Perm A) :
    swapIn a b (swapOut i j σ) = swapOut i j (swapIn a b σ) := by
  ext x
  rfl

def orbitReward (p : A → ℝ) (h : A → ℕ) (i j a b : A) (σ : Equiv.Perm A) : ℝ :=
  reward p h i j a b σ + reward p h i j a b (swapIn a b σ) +
    (reward p h i j a b (swapOut i j σ) + reward p h i j a b (swapOut i j (swapIn a b σ)))

lemma orbit_in (p : A → ℝ) (h : A → ℕ) (i j a b : A) (σ : Equiv.Perm A) :
    orbitReward p h i j a b (swapIn a b σ) = orbitReward p h i j a b σ := by
  have he := (swapIn a b).left_inv σ
  change swapIn a b (swapIn a b σ) = σ at he
  unfold orbitReward
  rw [he]
  ring

lemma orbit_out (p : A → ℝ) (h : A → ℕ) (i j a b : A) (σ : Equiv.Perm A) :
    orbitReward p h i j a b (swapOut i j σ) = orbitReward p h i j a b σ := by
  have he (τ : Equiv.Perm A) : swapOut i j (swapOut i j τ) = τ :=
    (swapOut i j).left_inv τ
  unfold orbitReward
  rw [swapIn_out, he, he]
  ring

lemma likelihood_pair (p : A → ℝ) (h : A → ℕ) (σ : Equiv.Perm A)
    {a b : A} (hab : a ≠ b) :
    likelihood p h σ = p (σ a)^h a * p (σ b)^h b *
      ∏ x ∈ ({a,b} : Finset A)ᶜ, p (σ x)^h x := by
  rw [likelihood, ← Finset.prod_mul_prod_compl ({a,b} : Finset A)]
  rw [Finset.prod_insert (by simpa using hab), Finset.prod_singleton]

lemma likelihood_triple (p : A → ℝ) (h : A → ℕ) (σ : Equiv.Perm A)
    {a b d : A} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    likelihood p h σ = p (σ a)^h a * p (σ b)^h b * p (σ d)^h d *
      ∏ x ∈ ({a,b,d} : Finset A)ᶜ, p (σ x)^h x := by
  rw [likelihood, ← Finset.prod_mul_prod_compl ({a,b,d} : Finset A)]
  rw [Finset.prod_insert (by simp [hab, had]), Finset.prod_insert (by simpa using hbd),
    Finset.prod_singleton]
  ring

lemma orbit_known (p : A → ℝ) (h : A → ℕ) {i j a b : A}
    (hij : i ≠ j) (hab : a ≠ b) (hmax : ∀ x, h x ≤ h a)
    (hp : ∀ x, 0 ≤ p x) (hpi : ∀ x, p x ≤ p i)
    (σ : Equiv.Perm A) (hi : σ a = i) :
    0 ≤ orbitReward p h i j a b σ := by
  by_cases hj : σ b = j
  · let K := ∏ x ∈ ({a,b} : Finset A)ᶜ, p (σ x)^h x
    have hK : 0 ≤ K := Finset.prod_nonneg fun x _ => pow_nonneg (hp _) _
    have lk (τ : Equiv.Perm A)
        (he : ∀ x, x ≠ a → x ≠ b → τ x = σ x) :
        likelihood p h τ = p (τ a)^h a * p (τ b)^h b * K := by
      rw [likelihood_pair p h τ hab]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [he x hx.1 hx.2]
    have hin (x : A) (ha : x ≠ a) (hb : x ≠ b) : swapIn a b σ x = σ x := by
      rw [swapIn_eval, Equiv.swap_apply_of_ne_of_ne ha hb]
    have hout (x : A) (ha : x ≠ a) (hb : x ≠ b) : swapOut i j σ x = σ x := by
      rw [swapOut_eval, Equiv.swap_apply_of_ne_of_ne (by simpa [← hi] using ha)
        (by simpa [← hj] using hb)]
    have hboth (x : A) (ha : x ≠ a) (hb : x ≠ b) :
        swapOut i j (swapIn a b σ) x = σ x := by
      rw [← swapIn_out, swapIn_eval, Equiv.swap_apply_of_ne_of_ne ha hb, hout x ha hb]
    rw [orbitReward, reward, reward, reward, reward,
      lk σ (fun _ _ _ => rfl), lk _ hin, lk _ hout, lk _ hboth]
    simp only [swapOut_eval, swapIn_eval, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hi, hj, prize, if_true, eq_self, if_neg hij, if_neg (Ne.symm hij)]
    have h := mul_nonneg hK (swap_power (hpi j) (hp j) (hmax b))
    linear_combination 4 * h
  · let d := σ.symm j
    have hd : σ d = j := σ.apply_symm_apply j
    have had : a ≠ d := by
      intro he
      exact hij (hi.symm.trans ((congrArg σ he).trans hd))
    have hbd : b ≠ d := by
      intro he
      exact hj ((congrArg σ he).trans hd)
    have hbi : σ b ≠ i := by
      rw [← hi]
      exact fun he => hab (σ.injective he).symm
    let K := ∏ x ∈ ({a,b,d} : Finset A)ᶜ, p (σ x)^h x
    have hK : 0 ≤ K := Finset.prod_nonneg fun x _ => pow_nonneg (hp _) _
    have lk (τ : Equiv.Perm A)
        (he : ∀ x, x ≠ a → x ≠ b → x ≠ d → τ x = σ x) :
        likelihood p h τ = p (τ a)^h a * p (τ b)^h b * p (τ d)^h d * K := by
      rw [likelihood_triple p h τ hab had hbd]
      congr 1
      apply Finset.prod_congr rfl
      intro x hx
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [he x hx.1 hx.2.1 hx.2.2]
    have hin (x : A) (ha : x ≠ a) (hb : x ≠ b) (_ : x ≠ d) : swapIn a b σ x = σ x := by
      rw [swapIn_eval, Equiv.swap_apply_of_ne_of_ne ha hb]
    have hout (x : A) (ha : x ≠ a) (_ : x ≠ b) (hxd : x ≠ d) :
        swapOut i j σ x = σ x := by
      rw [swapOut_eval, Equiv.swap_apply_of_ne_of_ne (by simpa [← hi] using ha)
        (by simpa [← hd] using hxd)]
    have hboth (x : A) (ha : x ≠ a) (hb : x ≠ b) (hxd : x ≠ d) :
        swapOut i j (swapIn a b σ) x = σ x := by
      rw [← swapIn_out, swapIn_eval, Equiv.swap_apply_of_ne_of_ne ha hb, hout x ha hb hxd]
    rw [orbitReward, reward, reward, reward, reward,
      lk σ (fun _ _ _ _ => rfl), lk _ hin, lk _ hout, lk _ hboth]
    simp only [swapOut_eval, swapIn_eval, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
      hi, hd, Equiv.swap_apply_of_ne_of_ne hbi hj, prize,
      if_true, eq_self, if_neg hij, if_neg (Ne.symm hij), if_neg hbi, if_neg hj]
    have h := mul_nonneg hK (triple_power (hpi j) (hpi (σ b)) (hp j) (hp (σ b))
      (hmax b) (hmax d))
    linear_combination h

lemma orbit_nonneg (p : A → ℝ) (h : A → ℕ) {i j a b : A}
    (hij : i ≠ j) (hab : a ≠ b) (hmax : ∀ x, h x ≤ h a)
    (hp : ∀ x, 0 ≤ p x) (hpi : ∀ x, p x ≤ p i) (σ : Equiv.Perm A) :
    0 ≤ orbitReward p h i j a b σ := by
  by_cases ha : σ a = i
  · exact orbit_known p h hij hab hmax hp hpi σ ha
  by_cases hb : σ b = i
  · rw [← orbit_in p h i j a b σ]
    apply orbit_known p h hij hab hmax hp hpi
    simpa only [swapIn_eval, Equiv.swap_apply_left] using hb
  by_cases hja : σ a = j
  · rw [← orbit_out p h i j a b σ]
    apply orbit_known p h hij hab hmax hp hpi
    simp [swapOut_eval, hja]
  by_cases hjb : σ b = j
  · rw [← orbit_in p h i j a b σ, ← orbit_out p h i j a b (swapIn a b σ)]
    apply orbit_known p h hij hab hmax hp hpi
    simp [swapOut_eval, swapIn_eval, hjb]
  simp [orbitReward, reward, prize, swapIn_eval, swapOut_eval, ha, hb, hja, hjb,
    Equiv.swap_apply_of_ne_of_ne]

def potential (p : A → ℝ) (h : A → ℕ) (i j a : A) : ℝ :=
  ∑ σ : Equiv.Perm A, prize i j (σ a) * likelihood p h σ

lemma potential_le (p : A → ℝ) (h : A → ℕ) {i j a b : A}
    (hij : i ≠ j) (hmax : ∀ x, h x ≤ h a)
    (hp : ∀ x, 0 ≤ p x) (hpi : ∀ x, p x ≤ p i) :
    potential p h i j b ≤ potential p h i j a := by
  by_cases hab : a = b
  · rw [hab]
  have hn : 0 ≤ ∑ σ, orbitReward p h i j a b σ :=
    Finset.sum_nonneg fun σ _ => orbit_nonneg p h hij hab hmax hp hpi σ
  simp only [orbitReward, Finset.sum_add_distrib,
    (swapIn a b).sum_comp (reward p h i j a b),
    (swapOut i j).sum_comp (reward p h i j a b)] at hn
  have ht := ((swapIn a b).trans (swapOut i j)).sum_comp (reward p h i j a b)
  change (∑ σ, reward p h i j a b (swapOut i j (swapIn a b σ))) = _ at ht
  rw [ht] at hn
  have he : (∑ σ, reward p h i j a b σ) =
      potential p h i j a - potential p h i j b := by
    simp only [reward, potential, sub_mul, Finset.sum_sub_distrib]
  rw [he] at hn
  linarith

variable {T : Type} [Fintype T] [DecidableEq T]

def hist (x : T → A) (a : A) : ℕ :=
  (Finset.univ.filter fun t => x t = a).card

def mass (p : A → ℝ) (x : T → A) : ℝ := ∏ t, p (x t)

lemma likelihood_mass (p : A → ℝ) (x : T → A) (σ : Equiv.Perm A) :
    likelihood p (hist x) σ = mass p (fun t => σ (x t)) := by
  unfold likelihood hist mass
  simpa only [Finset.prod_const] using
    (Finset.prod_fiberwise' (Finset.univ : Finset T) x (fun a => p (σ a)))

def meanRule (p : A → ℝ) (R : (T → A) → A → ℝ) (a : A) : ℝ :=
  ∑ x, mass p x * R x a

def goodRule (R : (T → A) → A → ℝ) : Prop :=
  (∀ x a, 0 ≤ R x a) ∧ (∀ x, ∑ a, R x a = 1) ∧
    (∀ x (σ : Equiv.Perm A) a, R (fun t => σ (x t)) (σ a) = R x a)

lemma average_potential (p : A → ℝ) (R : (T → A) → A → ℝ)
    (hR : goodRule R) (i j : A) :
    (∑ x : T → A, ∑ a, R x a * potential p (hist x) i j a) =
      (Fintype.card (Equiv.Perm A) : ℝ) * (meanRule p R i - meanRule p R j) := by
  have hσ (σ : Equiv.Perm A) :
      (∑ x : T → A, ∑ a, R x a * (prize i j (σ a) * likelihood p (hist x) σ)) =
        meanRule p R i - meanRule p R j := by
    have he :
        (∑ x : T → A, ∑ a, R x a * (prize i j (σ a) * likelihood p (hist x) σ)) =
          ∑ y : T → A, ∑ b, R y b * (prize i j b * mass p y) := by
      apply Fintype.sum_equiv (Equiv.piCongrRight fun _ : T => σ)
      intro x
      apply Fintype.sum_equiv σ
      intro a
      change R x a * (prize i j (σ a) * likelihood p (hist x) σ) =
        R (fun t => σ (x t)) (σ a) * (prize i j (σ a) * mass p (fun t => σ (x t)))
      rw [hR.2.2, likelihood_mass]
    rw [he, meanRule, meanRule, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    calc
      _ = mass p y * ((∑ b, if b = i then R y b else 0) -
          ∑ b, if b = j then R y b else 0) := by
        simp only [prize, sub_mul, mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        split <;> split <;> ring
      _ = _ := by simp [mul_sub]
  calc
    _ = ∑ σ : Equiv.Perm A, ∑ x : T → A, ∑ a,
          R x a * (prize i j (σ a) * likelihood p (hist x) σ) := by
        simp only [potential, Finset.mul_sum]
        trans ∑ x : T → A, ∑ σ : Equiv.Perm A, ∑ a,
          R x a * (prize i j (σ a) * likelihood p (hist x) σ)
        · apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
    _ = _ := by simp [hσ, nsmul_eq_mul, mul_sub]

lemma compare_rules (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hpi : ∀ a, p a ≤ p i)
    (R Q : (T → A) → A → ℝ) (hR : goodRule R) (hQ : goodRule Q)
    (hmax : ∀ x a, Q x a ≠ 0 → ∀ b, hist x b ≤ hist x a) :
    meanRule p R i - meanRule p R j ≤ meanRule p Q i - meanRule p Q j := by
  have hsum :
      (∑ x : T → A, ∑ a, R x a * potential p (hist x) i j a) ≤
        ∑ x : T → A, ∑ a, Q x a * potential p (hist x) i j a := by
    apply Finset.sum_le_sum
    intro x _
    have hab (a b : A) : (R x b * Q x a) * potential p (hist x) i j b ≤
        (R x b * Q x a) * potential p (hist x) i j a := by
      by_cases hz : Q x a = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_left (potential_le p (hist x) hij (hmax x a hz) hp hpi)
        (mul_nonneg (hR.1 x b) (hQ.1 x a))
    calc
      _ = ∑ b, ∑ a, (R x b * Q x a) * potential p (hist x) i j b := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hQ.2.1, mul_one]
      _ ≤ ∑ b, ∑ a, (R x b * Q x a) * potential p (hist x) i j a :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun a _ => hab a b
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.sum_mul, hR.2.1, one_mul]
  rw [average_potential p R hR, average_potential p Q hQ] at hsum
  have hc : (0 : ℝ) < Fintype.card (Equiv.Perm A) := by exact_mod_cast Fintype.card_pos
  exact le_of_mul_le_mul_left hsum hc

end Rules
-- Finite product expectations and the binomial marginals of individual counts.
section Expectation

variable {A : Type} [Fintype A] [DecidableEq A]

def expectation {n : ℕ} (p : A → ℝ) (f : (Fin n → A) → ℝ) : ℝ :=
  ∑ x, mass p x * f x

def flag (P : Prop) [Decidable P] : ℝ := if P then 1 else 0

lemma flag_nonneg (P : Prop) [Decidable P] : 0 ≤ flag P := by
  unfold flag
  split <;> norm_num

lemma expectation_le {n : ℕ} {p : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    {f g : (Fin n → A) → ℝ} (hfg : ∀ x, f x ≤ g x) :
    expectation p f ≤ expectation p g :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (hfg x) (Finset.prod_nonneg fun t _ => hp (x t))

lemma expectation_sub {n : ℕ} (p : A → ℝ) (f g : (Fin n → A) → ℝ) :
    expectation p (fun x => f x - g x) = expectation p f - expectation p g := by
  simp only [expectation, mul_sub, Finset.sum_sub_distrib]

lemma expectation_scale {n : ℕ} (p : A → ℝ) (f : (Fin n → A) → ℝ) (c : ℝ) :
    expectation p (fun x => c * f x) = c * expectation p f := by
  simp only [expectation, Finset.mul_sum, mul_left_comm]

lemma expectation_const {n : ℕ} (p : A → ℝ) (hs : ∑ a, p a = 1) (c : ℝ) :
    expectation (n := n) p (fun _ => c) = c := by
  unfold expectation mass
  rw [← Finset.sum_mul, ← Fintype.prod_sum (fun (_ : Fin n) => p)]
  simp [hs]

lemma expectation_sum {n : ℕ} (p : A → ℝ) {B : Type}
    (s : Finset B) (f : (Fin n → A) → B → ℝ) :
    expectation p (fun x => ∑ a ∈ s, f x a) = ∑ a ∈ s, expectation p (fun x => f x a) := by
  simp only [expectation, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma expectation_cons {n : ℕ} (p : A → ℝ) (f : (Fin (n+1) → A) → ℝ) :
    expectation p f = ∑ a, p a * expectation p (fun x => f (Fin.cons a x)) := by
  unfold expectation
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => A)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change mass p (Fin.cons a x) * f (Fin.cons a x) = p a * (mass p x * f (Fin.cons a x))
  rw [mass, Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, mass, mul_assoc]

lemma hist_cons {n : ℕ} (a b : A) (x : Fin n → A) :
    hist (Fin.cons a x) b = (if a = b then 1 else 0) + hist x b := by
  simp only [hist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

def binMean : ℕ → ℝ → (ℕ → ℝ) → ℝ
  | 0, _, f => f 0
  | n+1, q, f => (1-q) * binMean n q f + q * binMean n q (fun m => f (m+1))

lemma hist_expectation {n : ℕ} (p : A → ℝ) (hs : ∑ a, p a = 1)
    (b : A) (f : ℕ → ℝ) :
    expectation (n := n) p (fun x => f (hist x b)) = binMean n (p b) f := by
  induction n generalizing f with
  | zero =>
    have hz (x : Fin 0 → A) : hist x b = 0 := by simp [hist]
    simp only [hz, binMean, expectation_const p hs]
  | succ n ih =>
    rw [expectation_cons, ← Finset.sum_erase_add _ _ (Finset.mem_univ b), binMean]
    have hne : (∑ a ∈ (Finset.univ : Finset A).erase b, p a) = 1 - p b := by
      have he := Finset.sum_erase_add (Finset.univ : Finset A) p (Finset.mem_univ b)
      rw [hs] at he
      linarith
    have he : (∑ a ∈ (Finset.univ : Finset A).erase b,
          p a * expectation p (fun x : Fin n → A => f (hist (Fin.cons a x) b))) =
        (∑ a ∈ (Finset.univ : Finset A).erase b, p a) * binMean n (p b) f := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      simp [hist_cons, (Finset.mem_erase.mp ha).1, ih]
    rw [he, hne]
    simp only [hist_cons, if_pos, Nat.add_comm 1]
    rw [ih (fun m => f (m+1))]

lemma binMean_const (n : ℕ) (q c : ℝ) : binMean n q (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [binMean, ih]; ring

lemma binMean_add (n : ℕ) (q : ℝ) (f g : ℕ → ℝ) :
    binMean n q (fun z => f z + g z) = binMean n q f + binMean n q g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [binMean, ih]; ring

lemma binMean_sub (n : ℕ) (q : ℝ) (f g : ℕ → ℝ) :
    binMean n q (fun z => f z - g z) = binMean n q f - binMean n q g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [binMean, ih]; ring

lemma binMean_scale (n : ℕ) (q c : ℝ) (f : ℕ → ℝ) :
    binMean n q (fun z => c * f z) = c * binMean n q f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [binMean, ih]; ring

lemma binMean_mono (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (f g : ℕ → ℝ) (hfg : ∀ z, f z ≤ g z) :
    binMean n q f ≤ binMean n q g := by
  induction n generalizing f g with
  | zero => exact hfg _
  | succ n ih =>
    apply add_le_add (mul_le_mul_of_nonneg_left (ih f g hfg) (sub_nonneg.mpr hq'))
    exact mul_le_mul_of_nonneg_left (ih _ _ fun z => hfg (z+1)) hq

lemma binMean_first (n : ℕ) (q : ℝ) : binMean n q (fun z => (z : ℝ)) = n*q := by
  induction n with
  | zero => simp [binMean]
  | succ n ih =>
    simp only [binMean, Nat.cast_add, Nat.cast_one, binMean_add, binMean_const, ih]
    ring

lemma binMean_variance (n : ℕ) (q : ℝ) :
    binMean n q (fun z => ((z : ℝ) - n*q)^2) = n*q*(1-q) := by
  induction n with
  | zero => simp [binMean]
  | succ n ih =>
    have he (c : ℝ) :
        binMean n q (fun z => ((z : ℝ) - n*q + c)^2) = n*q*(1-q) + c^2 := by
      have hf : (fun z : ℕ => ((z : ℝ) - n*q + c)^2) = fun z : ℕ =>
          ((z : ℝ) - n*q)^2 + (2*c) * ((z : ℝ) - n*q) + c^2 := by
        funext z
        ring
      rw [hf]
      simp [binMean_add, binMean_sub, binMean_scale, binMean_first, binMean_const, ih]
    simp only [binMean, Nat.cast_add, Nat.cast_one]
    have h0 : (fun z : ℕ => ((z : ℝ) - (n+1)*q)^2) = fun z : ℕ =>
        ((z : ℝ) - n*q + (-q))^2 := by funext z; ring
    have h1 : (fun z : ℕ => ((z : ℝ) + 1 - (n+1)*q)^2) = fun z : ℕ =>
        ((z : ℝ) - n*q + (1-q))^2 := by funext z; ring
    rw [h0, h1, he, he]
    ring

lemma binMean_deviation (n : ℕ) {q d : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 < d) :
    binMean n q (fun z => flag (d ≤ |(z : ℝ)-n*q|)) ≤ n*q / d^2 := by
  calc
    _ ≤ binMean n q (fun z => (1 / d^2) * ((z : ℝ) - n*q)^2) := by
      apply binMean_mono n hq hq'
      intro z
      unfold flag
      split_ifs with ht
      · have hsq := pow_le_pow_left₀ hd.le ht 2
        rw [sq_abs] at hsq
        rw [one_div, mul_comm, ← div_eq_mul_inv]
        exact (le_div_iff₀ (by positivity)).mpr (by simpa using hsq)
      · positivity
    _ = n*q*(1-q) / d^2 := by rw [binMean_scale, binMean_variance]; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_of_le_one_right (by positivity) (by linarith)

lemma binMean_deriv (n : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    HasDerivAt (fun r => binMean n r f)
      ((n : ℝ) * binMean (n-1) q (fun z => f (z+1) - f z)) q := by
  induction n generalizing f with
  | zero => simpa [binMean] using hasDerivAt_const q (f 0)
  | succ n ih =>
    have h₀ := (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
    have h := (h₀.mul (ih f)).add ((hasDerivAt_id q).mul (ih (fun z => f (z+1))))
    refine h.congr_deriv ?_
    change (0-1) * binMean n q f +
      (1-q) * (↑n * binMean (n-1) q (fun z => f (z+1)-f z)) +
      (1 * binMean n q (fun z => f (z+1)) +
        q * (↑n * binMean (n-1) q (fun z => f (z+1+1)-f (z+1)))) = _
    simp only [Nat.cast_succ, Nat.add_sub_cancel, binMean_sub, zero_sub, one_mul]
    cases n with
    | zero => simp [binMean]; ring
    | succ n => simp only [Nat.cast_succ, Nat.add_sub_cancel, binMean]; ring

end Expectation

section Plurality

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

lemma hist_rename {T : Type} [Fintype T] (x : T → A) (σ : Equiv.Perm A) (a : A) :
    hist (fun t => σ (x t)) (σ a) = hist x a := by
  simp [hist]

lemma hist_sum {n : ℕ} (x : Fin n → A) : ∑ a, hist x a = n := by
  simpa [hist] using (Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) x
    (fun _ => (1 : ℕ)))

def maxima {n : ℕ} (x : Fin n → A) : Finset A :=
  Finset.univ.filter fun a => ∀ b, hist x b ≤ hist x a

lemma mem_maxima {n : ℕ} (x : Fin n → A) (a : A) :
    a ∈ maxima x ↔ ∀ b, hist x b ≤ hist x a := by simp [maxima]

lemma maxima_rename {n : ℕ} (x : Fin n → A) (σ : Equiv.Perm A) :
    (maxima x).map σ.toEmbedding = maxima (fun t => σ (x t)) := by
  ext a
  obtain ⟨a, rfl⟩ := σ.surjective a
  have h (b : A) : σ b ∈ maxima (fun t => σ (x t)) ↔ b ∈ maxima x := by
    rw [mem_maxima, mem_maxima]
    constructor
    · intro hh c
      simpa only [hist_rename] using hh (σ c)
    · intro hh c
      obtain ⟨c, rfl⟩ := σ.surjective c
      simpa only [hist_rename] using hh c
  rw [h]
  simp

noncomputable def plurality {n : ℕ} (x : Fin n → A) (a : A) : ℝ :=
  if a ∈ maxima x then 1 / (maxima x).card else 0

lemma plurality_good (n : ℕ) : goodRule (plurality (A := A) (n := n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x a
    unfold plurality
    split <;> positivity
  · intro x
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (hist x) Finset.univ_nonempty
    have hpos : 0 < (maxima x).card := Finset.card_pos.mpr
      ⟨a, (mem_maxima x a).mpr fun b => ha b (Finset.mem_univ b)⟩
    unfold plurality
    rw [← Finset.sum_filter]
    have he : Finset.filter (fun a => a ∈ maxima x) Finset.univ = maxima x := by ext; simp
    rw [he]
    simp [Nat.cast_ne_zero.mpr hpos.ne', nsmul_eq_mul]
  · intro x σ a
    unfold plurality
    rw [← maxima_rename x σ]
    simp

lemma plurality_dominates {n : ℕ} (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hi : ∀ a, p a ≤ p i) (R : (Fin n → A) → A → ℝ)
    (hR : goodRule R) :
    expectation p (fun x => R x i - R x j) ≤
      meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j := by
  rw [expectation_sub]
  apply compare_rules p hij hp hi R _ hR (plurality_good n)
  intro x a ha
  by_cases hm : a ∈ maxima x
  · exact (mem_maxima x a).mp hm
  · simp [plurality, hm] at ha

noncomputable def complete {n : ℕ} (W : (Fin n → A) → A → ℝ) (x : Fin n → A) (a : A) : ℝ :=
  W x a + (1 - ∑ b, W x b) / Fintype.card A

lemma complete_good {n : ℕ} (W : (Fin n → A) → A → ℝ)
    (hW : ∀ x a, 0 ≤ W x a) (hWs : ∀ x, ∑ a, W x a ≤ 1)
    (hWe : ∀ x (σ : Equiv.Perm A) a, W (fun t => σ (x t)) (σ a) = W x a) :
    goodRule (complete W) := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · intro x a
    exact add_nonneg (hW x a) (div_nonneg (sub_nonneg.mpr (hWs x)) (by positivity))
  · intro x
    simp only [complete, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · intro x σ a
    have hs : (∑ b, W (fun t => σ (x t)) b) = ∑ b, W x b := by
      rw [← Equiv.sum_comp σ (W (fun t => σ (x t)))]
      simp only [hWe]
    rw [complete, complete, hWe, hs]

lemma plurality_subrule {n : ℕ} (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hi : ∀ a, p a ≤ p i) (W : (Fin n → A) → A → ℝ)
    (hW : ∀ x a, 0 ≤ W x a) (hWs : ∀ x, ∑ a, W x a ≤ 1)
    (hWe : ∀ x (σ : Equiv.Perm A) a, W (fun t => σ (x t)) (σ a) = W x a) :
    expectation p (fun x => W x i - W x j) ≤
      meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j := by
  simpa only [complete, add_sub_add_right_eq_sub] using
    plurality_dominates p hij hp hi (complete W) (complete_good W hW hWs hWe)

lemma p_le_one {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (a : A) :
    p a ≤ 1 := by
  rw [← hs]
  exact Finset.single_le_sum (fun b _ => hp b) (Finset.mem_univ a)

lemma basic_gap {n : ℕ} (hn : 1 ≤ n) (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hi : ∀ a, p a ≤ p i) (hs : ∑ a, p a = 1) :
    p i - p j ≤ meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j := by
  let W (x : Fin n → A) (a : A) := (hist x a : ℝ) / n
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hW : goodRule W := by
    refine ⟨fun x a => by dsimp [W]; positivity, ?_, fun x σ a => by simp [W, hist_rename]⟩
    intro x
    simp only [W, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hist_sum, mul_inv_cancel₀ hn']
  have he (a : A) : expectation p (fun x => W x a) = p a := by
    have hh : (fun z : ℕ => (z : ℝ) / n) = fun z : ℕ => (n : ℝ)⁻¹ * z := by
      funext z
      ring
    change expectation p (fun x : Fin n → A => (hist x a : ℝ) / n) = _
    rw [hist_expectation p hs a (fun z : ℕ => (z : ℝ) / n), hh, binMean_scale, binMean_first]
    field_simp
  simpa only [expectation_sub, he] using plurality_dominates p hij hp hi W hW

end Plurality

lemma binMean_secant (n : ℕ) (f : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) (L : ℝ)
    (hL : ∀ q : ℝ, a < q → q < b →
      L ≤ (n : ℝ) * binMean (n-1) q (fun z => f (z+1) - f z)) :
    L * (b-a) ≤ binMean n b f - binMean n a f := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨q, hq, h_eq⟩ := exists_hasDerivAt_eq_slope
    (fun r => binMean n r f) (fun r => (n : ℝ) * binMean (n-1) r (fun z => f (z+1) - f z))
    hab (fun r _ => (binMean_deriv n r f).continuousAt.continuousWithinAt)
    (fun r _ => binMean_deriv n r f)
  have h := hL q hq.1 hq.2
  rw [h_eq] at h
  exact (le_div_iff₀ (sub_pos.mpr hab)).mp h

lemma binMean_param_mono (n : ℕ) (f : ℕ → ℝ) (hf : Monotone f)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    binMean n a f ≤ binMean n b f := by
  have h := binMean_secant n f hab 0 (by
    intro q hq hq'
    refine mul_nonneg (by positivity) ?_
    rw [← binMean_const (n-1) q 0]
    apply binMean_mono _ (ha.trans hq.le) (hq'.le.trans hb)
    exact fun z => sub_nonneg.mpr (hf (Nat.le_succ z)))
  linarith

noncomputable def ramp (l w : ℝ) (z : ℕ) : ℝ :=
  min 1 (max 0 (((z : ℝ) - l) / w))

lemma ramp_nonneg (l w : ℝ) (z : ℕ) : 0 ≤ ramp l w z :=
  le_min zero_le_one (le_max_left _ _)

lemma ramp_mono (l : ℝ) {w : ℝ} (hw : 0 ≤ w) : Monotone (ramp l w) := by
  intro x y hxy
  unfold ramp
  exact min_le_min_left _ (max_le_max_left _
    (div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hxy) _) hw))

lemma ramp_increment (n : ℕ) {p L q : ℝ} (hL : 16 ≤ L) (hsq : (n+1 : ℝ)*p = L^2)
    (hqt : 0 ≤ q) (hqp : q ≤ p) (hp : p ≤ 1) (hqL : p - L/(n+1) ≤ q) :
    1/(16*L) ≤ binMean n q
      (fun z => ramp (L^2-6*L) (12*L) (z+1) - ramp (L^2-6*L) (12*L) z) := by
  have hLp : 0 < L := by linarith
  have hwn : 0 < 12*L := by positivity
  let d (z : ℕ) := flag (2*L ≤ |(z : ℝ)-n*q|)
  have hd : binMean n q d ≤ 1/4 := by
    refine (binMean_deviation n hqt (hqp.trans hp) (by positivity : 0 < 2*L)).trans ?_
    apply (div_le_iff₀ (by positivity)).mpr
    have hnp : (n : ℝ) * q ≤ (n+1 : ℝ)*p := by gcongr; linarith
    nlinarith
  have hμhi : (n : ℝ)*q ≤ L^2 := by
    rw [← hsq]
    gcongr; linarith
  have hμlo : L^2 - L - 1 ≤ (n : ℝ)*q := by
    have he : p - q ≤ L/(n+1) := by linarith
    have he := (le_div_iff₀ (by positivity : 0 < (n+1 : ℝ))).mp he
    linarith [show q ≤ 1 from hqp.trans hp]
  have he : (1/(12*L)) * (1 - binMean n q d) ≤ binMean n q
      (fun z => ramp (L^2-6*L) (12*L) (z+1) - ramp (L^2-6*L) (12*L) z) := by
    have hform : binMean n q (fun z => (1/(12*L)) * (1 - d z)) =
        (1/(12*L)) * (1 - binMean n q d) := by
      simp only [binMean_scale, binMean_sub, binMean_const]
    rw [← hform]
    apply binMean_mono n hqt (hqp.trans hp)
    intro z
    by_cases hh : 2*L ≤ |(z : ℝ)-n*q|
    · simpa [d, flag, hh] using sub_nonneg.mpr
        (ramp_mono (L^2-6*L) hwn.le (Nat.le_succ z))
    have hz := abs_lt.mp (lt_of_not_ge hh)
    have hinside (u : ℝ) (hu1 : L^2 - 6*L ≤ u) (hu2 : u ≤ L^2 + 6*L) :
        min 1 (max 0 ((u - (L^2-6*L)) / (12*L))) = (u - (L^2-6*L)) / (12*L) := by
      rw [max_eq_right (div_nonneg (sub_nonneg.mpr hu1) hwn.le),
        min_eq_right ((div_le_iff₀ hwn).mpr (by linarith))]
    simp only [d, flag, if_neg hh, sub_zero, mul_one, ramp, Nat.cast_add, Nat.cast_one]
    rw [hinside ((z : ℝ) + 1) (by linarith) (by linarith),
      hinside (z : ℝ) (by linarith) (by linarith)]
    ring_nf
    simp
  refine le_trans ?_ he
  calc
    1/(16*L) = (1/(12*L)) * (3/4) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

-- Give each label weight proportional to a clipped linear function of its count.
-- The total weight is bounded by the sum of the empirical frequencies.
section SmallBias

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

lemma ramp_gap {n : ℕ} (hn : 1 ≤ n) (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hi : ∀ a, p a ≤ p i) (hs : ∑ a, p a = 1)
    {δ L : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ p i - p j)
    (hL : 16 ≤ L) (hsq : (n : ℝ) * p i = L^2) :
    min (δ*L) (p i) / 32 ≤
      meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hLp : 0 < L := by linarith
  have hpi : 0 < p i := by linarith [hp j]
  have hw : 0 < 12*L := by positivity
  let f := ramp (L^2-6*L) (12*L)
  let W (x : Fin n → A) (a : A) := (p i/2) * f (hist x a)
  have hW (x : Fin n → A) (a : A) : 0 ≤ W x a :=
    mul_nonneg (by positivity) (ramp_nonneg _ _ _)
  have hWs (x : Fin n → A) : ∑ a, W x a ≤ 1 := by
    calc
      _ ≤ ∑ a, (hist x a : ℝ) / n := by
        apply Finset.sum_le_sum
        intro a _
        have hlow : L^2 / 2 ≤ L^2-6*L := by nlinarith [mul_nonneg hLp.le (show 0 ≤ L-16 by linarith)]
        by_cases h : (hist x a : ℝ) < L^2/2
        · have ht : ((hist x a : ℝ) - (L^2-6*L)) / (12*L) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
          simp only [W, f, ramp, max_eq_left ht, min_eq_right zero_le_one, mul_zero]
          positivity
        · have ht : f (hist x a) ≤ 1 := min_le_left _ _
          calc
            W x a ≤ p i/2 := by simpa [W] using mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ p i/2)
            _ ≤ _ := (le_div_iff₀ hn').mpr (by nlinarith [le_of_not_gt h])
      _ = 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hist_sum,
          mul_inv_cancel₀ hn'.ne']
  have hWe (x : Fin n → A) (σ : Equiv.Perm A) (a : A) :
      W (fun t => σ (x t)) (σ a) = W x a := by simp only [W, hist_rename]
  have hE (a : A) : expectation p (fun x => W x a) = (p i/2) * binMean n (p a) f := by
    change expectation p (fun x => (p i/2) * f (hist x a)) = _
    rw [expectation_scale, hist_expectation p hs a f]
  have hb := plurality_subrule p hij hp hi W hW hWs hWe
  rw [expectation_sub, hE, hE, ← mul_sub] at hb
  let u := p i - min δ (L/n)
  have hu : p j ≤ u := by dsimp [u]; linarith [min_le_left δ (L/n)]
  have hup : u ≤ p i := by dsimp [u]; linarith [lt_min hδ (div_pos hLp hn')]
  have huL : p i - L/n ≤ u := by dsimp [u]; linarith [min_le_right δ (L/n)]
  have hmono := binMean_param_mono n f (ramp_mono _ hw.le) (hp j) hu (hup.trans (p_le_one hp hs i))
  have hder : ((n : ℝ)/(16*L)) * (p i-u) ≤ binMean n (p i) f - binMean n u f := by
    apply binMean_secant n f hup
    intro q hq hq'
    have hstep : 1/(16*L) ≤ binMean (n-1) q (fun z => f (z+1)-f z) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
      simp only [Nat.succ_sub_one, Nat.cast_succ] at *
      exact ramp_increment m hL hsq ((hp j).trans (hu.trans hq.le)) hq'.le
        (p_le_one hp hs i) (huL.trans hq.le)
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hstep hn'.le
  refine le_trans ?_ hb
  have hbound : (p i/2) * (((n : ℝ)/(16*L)) * (p i-u)) ≤
      (p i/2) * (binMean n (p i) f - binMean n (p j) f) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans ?_ hbound
  have hmin : (p i - u)*L = min (δ*L) (p i) := by
    have he : (L/n)*L = p i := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff hn'.ne').mpr
      nlinarith
    dsimp [u]
    rw [sub_sub_cancel, min_mul_of_nonneg _ _ hLp.le, he]
  rw [← hmin]
  have hscale : (p i/2) * ((n : ℝ)/(16*L)) = L/32 := by
    field_simp
    nlinarith
  rw [← mul_assoc, hscale]
  ring_nf
  exact le_rfl

end SmallBias

-- Screen at the midpoint between the largest mean and its nearest competitor.
-- The expected number of qualifying competitors is bounded by the total variance.
section LargeBias

variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

lemma count_deviation {n : ℕ} (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (a : A) {d : ℝ} (hd : 0 < d) :
    expectation (n := n) p (fun x => flag (d ≤ |(hist x a : ℝ) - n*p a|)) ≤
      n*p a / d^2 := by
  rw [hist_expectation p hs a (fun z => flag (d ≤ |(z : ℝ)-n*p a|))]
  exact binMean_deviation n (hp a) (p_le_one hp hs a) hd

lemma shortlist_gap {n : ℕ} (hn : 1 ≤ n) (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hi : ∀ a, p a ≤ p i) (hs : ∑ a, p a = 1)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ a, a ≠ i → δ ≤ p i - p a)
    (hstrong : 64*p i ≤ (n : ℝ)*δ^2) :
    min 1 ((n : ℝ)*δ^2) / 80 ≤
      meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let X := (n : ℝ)*δ^2
  let d := (n : ℝ)*δ/2
  let t := n*p i-d
  let B := 8*(1+4/X)
  let F (x : Fin n → A) (a : A) := flag (t ≤ (hist x a : ℝ))
  let N (x : Fin n → A) := ∑ a, F x a
  let W (x : Fin n → A) (a : A) := if N x ≤ B then (1/B)*F x a else 0
  have hX : 0 < X := by dsimp [X]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hF (x : Fin n → A) (a : A) : 0 ≤ F x a := flag_nonneg _
  have hF' (x : Fin n → A) (a : A) : F x a ≤ 1 := by
    simp only [F, flag]
    split <;> norm_num
  have hW (x : Fin n → A) (a : A) : 0 ≤ W x a := by
    unfold W
    split_ifs
    · exact mul_nonneg (by positivity) (hF x a)
    · rfl
  have hWs (x : Fin n → A) : ∑ a, W x a ≤ 1 := by
    by_cases hN : N x ≤ B
    · simp only [W, if_pos hN, ← Finset.mul_sum]
      change (1/B)*N x ≤ 1
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact (div_le_iff₀ hB).mpr (by simpa using hN)
    · simp [W, hN]
  have hWe (x : Fin n → A) (σ : Equiv.Perm A) (a : A) :
      W (fun t => σ (x t)) (σ a) = W x a := by
    have he (a : A) : F (fun t => σ (x t)) (σ a) = F x a := by
      simp only [F, hist_rename]
    have heN : N (fun t => σ (x t)) = N x := by
      unfold N
      rw [← Equiv.sum_comp σ (F (fun t => σ (x t)))]
      simp only [he]
    simp only [W, heN, he]
  have hdev (a : A) :
      expectation (n := n) p (fun x => flag (d ≤ |(hist x a : ℝ)-n*p a|)) ≤ 4*p a / X := by
    refine (count_deviation p hp hs a hd).trans_eq ?_
    dsimp [d, X]
    field_simp
    ring
  have hEF (a : A) (ha : a ≠ i) : expectation p (fun x => F x a) ≤ 4*p a / X := by
    refine (expectation_le hp ?_).trans (hdev a)
    intro x
    by_cases hx : t ≤ (hist x a : ℝ)
    · have hmargin := mul_le_mul_of_nonneg_left (hgap a ha) hn'.le
      have he : d ≤ |(hist x a : ℝ) - n*p a| := by
        have he' : d ≤ (hist x a : ℝ) - n*p a := by dsimp [t, d] at *; linarith
        exact he'.trans (le_abs_self _)
      simp [F, flag, hx, he]
    · simpa only [F, flag, if_neg hx] using
        (flag_nonneg (d ≤ |(hist x a : ℝ)-n*p a|))
  have hEi : 1 - 4*p i/X ≤ expectation p (fun x => F x i) := by
    have he : expectation p (fun x => 1-F x i) ≤ 4*p i/X := by
      refine (expectation_le hp ?_).trans (hdev i)
      intro x
      by_cases hx : t ≤ (hist x i : ℝ)
      · simpa only [F, flag, if_pos hx, sub_self] using
          (flag_nonneg (d ≤ |(hist x i : ℝ)-n*p i|))
      · have he : d ≤ |(hist x i : ℝ) - n*p i| := by
          have he' : d ≤ -((hist x i : ℝ)-n*p i) := by dsimp [t] at hx; linarith
          exact he'.trans (neg_le_abs _)
        simp [F, flag, hx, he]
    rw [expectation_sub, expectation_const p hs 1] at he
    linarith
  have hEN : expectation p N ≤ 1+4/X := by
    unfold N
    rw [expectation_sum p Finset.univ F,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hbnd : expectation p (fun x => F x i) ≤ 1 :=
      (expectation_le hp (fun x => hF' x i)).trans_eq (expectation_const p hs 1)
    have herase : (∑ a ∈ (Finset.univ : Finset A).erase i, p a) = 1-p i := by
      have he := Finset.sum_erase_add (Finset.univ : Finset A) p (Finset.mem_univ i)
      rw [hs] at he
      linarith
    calc
      _ ≤ (∑ a ∈ (Finset.univ : Finset A).erase i, 4*p a/X) + 1 :=
        add_le_add (Finset.sum_le_sum fun a ha => hEF a (Finset.mem_erase.mp ha).1) hbnd
      _ = 4*(1-p i)/X + 1 := by
        simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, herase]
      _ ≤ _ := by
        have he : 4*(1-p i)/X ≤ 4/X :=
          div_le_div_of_nonneg_right (by linarith [hp i]) hX.le
        linarith
  have hcap : expectation p (fun x => flag (B < N x)) ≤ 1/8 := by
    have hb : expectation p (fun x => flag (B < N x)) ≤ (1/B) * expectation p N := by
      rw [← expectation_scale]
      apply expectation_le hp
      intro x
      by_cases hx : B < N x
      · simp only [flag, if_pos hx, one_div, mul_comm (B⁻¹), ← div_eq_mul_inv]
        exact (le_div_iff₀ hB).mpr (by simpa using hx.le)
      · simp only [flag, if_neg hx]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => hF x a)
    refine hb.trans ((mul_le_mul_of_nonneg_left hEN (by positivity : 0 ≤ 1/B)).trans_eq ?_)
    dsimp [B]
    field_simp
  have hWi : expectation p (fun x => W x i-W x j) ≥
      (1/B) * (expectation p (fun x => F x i) - expectation p (fun x => F x j) -
        expectation p (fun x => flag (B < N x))) := by
    rw [← expectation_sub, ← expectation_sub, ← expectation_scale]
    apply expectation_le hp
    intro x
    by_cases hx : N x ≤ B
    · simp only [W, if_pos hx, flag, if_neg (not_lt_of_ge hx), sub_zero, mul_sub]
      rfl
    · simp only [W, if_neg hx, flag, if_pos (lt_of_not_ge hx), sub_self]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hF' x i, hF x j])
  have hi' : 4*p i/X ≤ 1/16 := by
    apply (div_le_iff₀ hX).mpr
    change 64*p i ≤ X at hstrong
    linarith
  have hj' : 4*p j/X ≤ 1/16 := by
    apply (div_le_iff₀ hX).mpr
    change 64*p i ≤ X at hstrong
    linarith [hi j]
  have hnum : 1/2 ≤ expectation p (fun x => F x i) - expectation p (fun x => F x j) -
        expectation p (fun x => flag (B < N x)) := by
    linarith [hEF j (Ne.symm hij)]
  refine le_trans ?_ (hWi.trans (plurality_subrule p hij hp hi W hW hWs hWe))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hnum (by positivity))
  change min 1 X / 80 ≤ 1 / B * (1/2)
  have he : 1/B*(1/2) = X/(16*(X+4)) := by
    dsimp [B]
    field_simp
    norm_num
  rw [he]
  by_cases hx : X ≤ 1
  · rw [min_eq_right hx]
    apply div_le_div_of_nonneg_left hX.le (by positivity)
    linarith
  · rw [min_eq_left (le_of_not_ge hx)]
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 80) (by positivity)).mpr
    linarith [le_of_not_ge hx]

end LargeBias
end OMA.MO210018

namespace OMA.MO210018

lemma plurality_bound {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    {n : ℕ} (hn : 1 ≤ n) (p : A → ℝ) {i j : A} (hij : i ≠ j)
    (hp : ∀ a, 0 ≤ p a) (hi : ∀ a, p a ≤ p i) (hs : ∑ a, p a = 1)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ a, a ≠ i → δ ≤ p i-p a) :
    (1/4096 : ℝ) * min 1 (max δ (max (δ*Real.sqrt (n*p i)) (n*δ^2))) ≤
      meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hδj := hgap j (Ne.symm hij)
  have hδp : δ ≤ p i := by linarith [hp j]
  have hpi : 0 < p i := hδ.trans_le hδp
  let L := Real.sqrt ((n : ℝ)*p i)
  let X := (n : ℝ)*δ^2
  let V := meanRule p (plurality (n := n)) i - meanRule p (plurality (n := n)) j
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hLsq : L^2 = (n : ℝ)*p i := Real.sq_sqrt (by positivity)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hbase : δ ≤ V := hδj.trans (basic_gap hn p hij hp hi hs)
  change (1/4096 : ℝ) * min 1 (max δ (max (δ*L) X)) ≤ V
  by_cases hbig : 64*p i ≤ X
  · have hpX : p i ≤ X := by linarith
    have hL' : L ≤ (n : ℝ)*δ := by
      apply (sq_le_sq₀ hL (by positivity : 0 ≤ (n : ℝ)*δ)).mp
      rw [hLsq, mul_pow]
      dsimp [X] at hpX
      nlinarith [mul_le_mul_of_nonneg_left hpX hn'.le]
    have hδL : δ*L ≤ X := by dsimp [X]; nlinarith [mul_le_mul_of_nonneg_left hL' hδ.le]
    rw [max_eq_right hδL, max_eq_right (hδp.trans hpX)]
    have hmin : 0 ≤ min 1 X := le_min zero_le_one hX
    refine le_trans ?_ (shortlist_gap hn p hij hp hi hs hδ hgap hbig)
    linarith
  have hsmall : X ≤ 64*p i := le_of_not_ge hbig
  have hδL : δ*L ≤ 8*p i := by
    apply (sq_le_sq₀ (mul_nonneg hδ.le hL) (by positivity : 0 ≤ 8*p i)).mp
    rw [mul_pow, hLsq]
    dsimp [X] at hsmall
    nlinarith [mul_le_mul_of_nonneg_right hsmall hpi.le]
  have hX' : X ≤ 8*(δ*L) := by
    have hnδ : (n : ℝ)*δ ≤ 8*L := by
      apply (sq_le_sq₀ (by positivity : 0 ≤ (n : ℝ)*δ) (by positivity : 0 ≤ 8*L)).mp
      rw [mul_pow, mul_pow, hLsq]
      dsimp [X] at hsmall
      nlinarith [mul_le_mul_of_nonneg_left hsmall hn'.le]
    dsimp [X]
    nlinarith [mul_le_mul_of_nonneg_right hnδ hδ.le]
  have hscaled : (δ*L)/256 ≤ V := by
    by_cases hlarge : 16 ≤ L
    · have h := ramp_gap hn p hij hp hi hs hδ hδj hlarge hLsq.symm
      have hm : (δ*L)/8 ≤ min (δ*L) (p i) := by
        have hnon := mul_nonneg hδ.le hL
        exact le_min (by linarith) (by linarith)
      linarith
    · have h := mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) hδ.le
      linarith
  have hmax : max δ (max (δ*L) X) ≤ 4096*V := by
    apply max_le (by linarith)
    apply max_le <;> linarith
  have hmin := min_le_right (1 : ℝ) (max δ (max (δ*L) X))
  linarith

lemma meanRule_plurality {k n : ℕ} [Nonempty (Fin k)] (p : Fin k → ℝ) (a : Fin k) :
    meanRule p (plurality (n := n)) a = OMA.S_mo_210018.win (n := n) p a := by
  unfold meanRule OMA.S_mo_210018.win
  apply Finset.sum_congr rfl
  intro x _
  have hm : maxima x = OMA.S_mo_210018.winners x := by
    ext b
    rw [mem_maxima]
    unfold OMA.S_mo_210018.winners
    constructor
    · intro hb
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ b, hb⟩
    · intro hb
      exact (Finset.mem_filter.mp hb).2
  rw [plurality, hm]
  split <;> simp [mass, div_eq_mul_inv]

end OMA.MO210018

open OMA.MO210018

theorem OMA.solution : type_of% @OMA.S_mo_210018.main := by
  refine ⟨1/4096, by norm_num, ?_⟩
  intro k n hk hn p hp hs hanti
  dsimp only
  intro δ hδ hδ'
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  let : Nonempty (Fin k) := ⟨i⟩
  have hij : i ≠ j := by
    intro h
    have he := congrArg Fin.val h
    dsimp [i, j] at he
    omega
  have hi (a : Fin k) : p a ≤ p i := hanti (show i ≤ a from Nat.zero_le a.val)
  have hgap (a : Fin k) (ha : a ≠ i) : δ ≤ p i - p a := by
    have hja : j ≤ a := by
      have hz : a.val ≠ 0 := fun h => ha (Fin.ext h)
      change 1 ≤ a.val
      omega
    exact hδ'.trans (sub_le_sub_left (hanti hja) _)
  have h := plurality_bound hn p hij hp hi hs hδ hgap
  simpa only [meanRule_plurality] using h
