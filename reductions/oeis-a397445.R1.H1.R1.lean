import OMAReductions.R_oeis_a397445_R1
import Mathlib

/-!
Reflecting rows and columns expresses the order-4m permanent as a sum indexed
by complementary half-subsets of columns. At order n = 2^h, each block after
odd row scaling is congruent to U^d d! modulo 2^d, where d = n/2. Pairing
complementary subsets then gives the exact valuation n-1 for the permanent.
-/

namespace OMA.R_oeis_a397445_R1_H1_R1

section

open scoped BigOperators
open Finset Equiv Matrix MvPolynomial

section
variable {α : Type*} [Fintype α] [DecidableEq α]


set_option maxHeartbeats 1600000 in
lemma factorial_dvd_permanent_of_columns (M : Matrix α α ℤ) (C₀ : Finset α) (u : α → ℤ)
    (hc : ∀ j ∈ C₀, ∀ i, M i j = u i) :
    (C₀.card.factorial : ℤ) ∣ M.permanent := by
  classical
  let squarefree : α →₀ ℕ := ∑ i : α, Finsupp.single i 1

  have squarefree_apply (i : α) : (squarefree : α →₀ ℕ) i = 1 := by
    unfold squarefree
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp

  let columnForm (A : Matrix α α ℤ) (j : α) : MvPolynomial α ℤ :=
    ∑ i : α, monomial (Finsupp.single i 1) (A i j)

  have exponent_eq_squarefree_iff (f : α → α) :
      (∑ i : α, Finsupp.single (f i) 1) = squarefree ↔ Function.Bijective f := by
    classical
    have hcard (j : α) : ((∑ i : α, Finsupp.single (f i) 1) : α →₀ ℕ) j =
        (univ.filter fun i => f i = j).card := by
      rw [Finset.card_filter]
      simp [-Finset.sum_boole, Finsupp.single_apply]
    constructor
    · intro h
      apply Finite.injective_iff_bijective.mp
      intro i i' heq
      have hs : (univ.filter fun a => f a = f i).card = 1 := by
        rw [← hcard, h, squarefree_apply]
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
      have hi : i ∈ (univ.filter fun a => f a = f i) := by simp
      have hi' : i' ∈ (univ.filter fun a => f a = f i) := by simp [heq]
      exact Eq.trans (Finset.mem_singleton.mp (ha ▸ hi))
        (Finset.mem_singleton.mp (ha ▸ hi')).symm
    · intro h
      ext j
      rw [hcard, squarefree_apply]
      obtain ⟨i, hi⟩ := h.surjective j
      apply Finset.card_eq_one.mpr
      refine ⟨i, ?_⟩
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ha
        exact h.injective (ha.trans hi.symm)
      · rintro rfl
        exact hi

  have prod_column_monomials (A : Matrix α α ℤ) (f : α → α) :
      (∏ j : α, monomial (Finsupp.single (f j) 1) (A (f j) j)) =
        monomial (∑ j : α, Finsupp.single (f j) 1) (∏ j : α, A (f j) j) := by
    classical
    have h (s : Finset α) :
        (∏ j ∈ s, monomial (Finsupp.single (f j) 1) (A (f j) j)) =
          monomial (∑ j ∈ s, Finsupp.single (f j) 1) (∏ j ∈ s, A (f j) j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, Finset.prod_insert hj, monomial_mul]
    exact h univ

  have permanent_eq_coeff (A : Matrix α α ℤ) :
      A.permanent = coeff squarefree (∏ j : α, columnForm A j) := by
    classical
    unfold columnForm
    rw [Fintype.prod_sum, coeff_sum]
    simp_rw [prod_column_monomials, coeff_monomial, exponent_eq_squarefree_iff]
    rw [← Finset.sum_filter, Matrix.permanent]
    apply Finset.sum_bij (fun (σ : Equiv.Perm α) _ => (σ : α → α))
    · intro σ _
      simp
    · intro σ _ τ _ h
      exact Equiv.ext fun i => congrFun h i
    · intro f hf
      refine ⟨Equiv.ofBijective f ((Finset.mem_filter.mp hf).2), Finset.mem_univ _, rfl⟩
    · simp

  have factorial_dvd_coeff_linear_pow (a : α → ℤ) (d : α →₀ ℕ) (k : ℕ)
      (hd : ∀ i, d i ≤ 1) :
      (k.factorial : ℤ) ∣ coeff d ((∑ i, a i • X i : MvPolynomial α ℤ) ^ k) := by
    classical
    rw [MvPolynomial.coeff_linearCombination_X_pow_of_fintype]
    split_ifs with he
    · have hprod : (d.prod fun _ n => n.factorial) = 1 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_one
        intro i _
        exact Nat.factorial_eq_one.mpr (hd i)
      rw [Finsupp.multinomial, show (d.sum fun _ => id) = k from he, hprod, Nat.div_one]
      exact dvd_mul_right _ _
    · exact dvd_zero _

  have squarefree_coeff_dvd_mul (p q : MvPolynomial α ℤ) (u v : ℤ)
      (hp : ∀ e : α →₀ ℕ, (∀ i, e i ≤ 1) → u ∣ coeff e p)
      (hq : ∀ e : α →₀ ℕ, (∀ i, e i ≤ 1) → v ∣ coeff e q)
      (d : α →₀ ℕ) (hd : ∀ i, d i ≤ 1) : u * v ∣ coeff d (p * q) := by
    rw [coeff_mul]
    apply Finset.dvd_sum
    intro e he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp he
    have hb (i : α) : e.1 i + e.2 i ≤ 1 := by
      have h := congrArg (fun a : α →₀ ℕ => a i) hsum
      rw [Finsupp.add_apply] at h
      exact h.le.trans (hd i)
    exact mul_dvd_mul (hp e.1 (fun i => by have := hb i; omega))
      (hq e.2 (fun i => by have := hb i; omega))

  have factorials_dvd_coeff (a b : α → ℤ) (k l : ℕ) (p : MvPolynomial α ℤ)
      (d : α →₀ ℕ) (hd : ∀ i, d i ≤ 1) :
      (k.factorial : ℤ) * (l.factorial : ℤ) ∣
        coeff d ((∑ i, a i • X i : MvPolynomial α ℤ) ^ k *
          (∑ i, b i • X i : MvPolynomial α ℤ) ^ l * p) := by
    rw [← mul_one ((k.factorial : ℤ) * (l.factorial : ℤ))]
    apply squarefree_coeff_dvd_mul _ _ _ _ _ (fun e _ => one_dvd (coeff e p)) d hd
    intro e he
    apply squarefree_coeff_dvd_mul _ _ _ _
    · exact fun e he => factorial_dvd_coeff_linear_pow a e k he
    · exact fun e he => factorial_dvd_coeff_linear_pow b e l he
    · exact he
  rw [permanent_eq_coeff, ← Finset.prod_mul_prod_compl C₀]
  have hform (j : α) (hj : j ∈ C₀) : columnForm M j = ∑ i, u i • X i := by
    unfold columnForm
    apply Finset.sum_congr rfl
    intro i _
    rw [hc j hj i, smul_eq_C_mul, X, C_mul_monomial, mul_one]
  rw [Finset.prod_congr rfl hform, Finset.prod_const]
  simpa using factorials_dvd_coeff u (0 : α → ℤ) C₀.card 0
    (∏ j ∈ C₀ᶜ, columnForm M j) squarefree (fun i => (squarefree_apply i).le)

lemma periodic_permanent_dvd (M : Matrix α α ℤ) {q r : ℕ} (hq : 0 < q)
    (e : Fin q × Fin r ≃ α) (C₀ : Finset α) (u : α → ℤ) (j₀ : α) (hj : j₀ ∉ C₀)
    (hc : ∀ j ∈ C₀, ∀ i, M i j = u i)
    (hr : ∀ (a : Fin q) (b : Fin r) (j : α), M (e (a, b)) j = M (e (⟨0,hq⟩, b)) j) :
    (q : ℤ) * (C₀.card.factorial : ℤ) ∣ M.permanent := by
  let focus (M : Matrix α α ℤ) (j₀ i₀ : α) : Matrix α α ℤ :=
    Matrix.of fun i j => if j = j₀ ∧ i ≠ i₀ then 0 else M i j

  have focus_perm (M : Matrix α α ℤ) (j₀ i₀ : α) :
      (focus M j₀ i₀).permanent =
        ∑ σ : Equiv.Perm α with σ j₀ = i₀, ∏ j, M (σ j) j := by
    classical
    rw [Matrix.permanent, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases hh : σ j₀ = i₀
    · rw [if_pos hh]
      apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j = j₀
      · subst j; simp [focus, hh]
      · simp [focus, hj]
    · rw [if_neg hh]
      apply Finset.prod_eq_zero (Finset.mem_univ j₀)
      simp [focus, hh]

  have sum_focus_perm (M : Matrix α α ℤ) (j₀ : α) :
      (∑ i, (focus M j₀ i).permanent) = M.permanent := by
    simp_rw [focus_perm]
    rw [Matrix.permanent]
    exact Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm α => σ j₀)
      (fun _ _ => Finset.mem_univ _) _

  have focus_eq_of_eq_row (M : Matrix α α ℤ) (j₀ i₀ i₁ : α)
      (h : ∀ j, M i₀ j = M i₁ j) :
      (focus M j₀ i₀).permanent = (focus M j₀ i₁).permanent := by
    classical
    let e := Equiv.swap i₀ i₁
    have h1 (i : α) : e i = i₀ ↔ i = i₁ := by
      rw [← show e i₁ = i₀ by simp [e], e.injective.eq_iff]
    have h2 (i j : α) : M (e i) j = M i j := by
      by_cases hi : i = i₀
      · subst i; simpa [e] using (h j).symm
      · by_cases hk : i = i₁
        · subst i; simpa [e] using h j
        · rw [show e i = i from Equiv.swap_apply_of_ne_of_ne hi hk]
    have he : (focus M j₀ i₀).submatrix e id = focus M j₀ i₁ := by
      ext i j
      simp only [focus, Matrix.submatrix_apply, Matrix.of_apply, id_eq, ne_eq, h1, h2]
    rw [← he, Matrix.permanent_permute_cols]
  let f (b : Fin r) := (focus M j₀ (e (⟨0,hq⟩, b))).permanent
  have hsum : M.permanent = (q : ℤ) * ∑ b : Fin r, f b := by
    rw [← sum_focus_perm M j₀, ← e.sum_comp (fun i => (focus M j₀ i).permanent),
      Fintype.sum_prod_type]
    have hh (a : Fin q) (b : Fin r) :
        (focus M j₀ (e (a,b))).permanent = f b :=
      focus_eq_of_eq_row M j₀ _ _ (hr a b)
    simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  apply mul_dvd_mul_left
  apply Finset.dvd_sum
  intro b _
  apply factorial_dvd_permanent_of_columns _ C₀ u
  intro j hj' i
  have hne : j ≠ j₀ := fun he => hj (he ▸ hj')
  simpa [f, focus, hne] using hc j hj' i

private lemma permanent_col_scale (M : Matrix α α ℤ) (c : α → ℤ) :
    (Matrix.of fun i j => c j * M i j).permanent = (∏ j, c j) * M.permanent := by
  simp [Matrix.permanent, Finset.prod_mul_distrib, Finset.mul_sum]

end

set_option maxHeartbeats 2000000 in
theorem periodic_perm_congr (h : ℕ) (c : ℤ)
    (L : Fin (h+1) → Fin (2^h) → Fin (2^h) → ℤ)
    (hL : ∀ s i i' j, i.val % 2^s.val = i'.val % 2^s.val → L s i j = L s i' j) :
    (2 : ℤ)^(2^h) ∣
      (Matrix.of fun i j => ∑ s, (if s = 0 then c else (2 : ℤ)^(s.val+1) * L s i j)).permanent -
        c^(2^h) * ((2^h : ℕ).factorial : ℤ) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let factorialDeficit (n : ℕ) : ℕ := n - padicValNat 2 n.factorial

  have factorialDeficit_succ_bit (n : ℕ) :
      factorialDeficit n = factorialDeficit (n / 2) + n % 2 := by
    have hv : padicValNat 2 n.factorial = padicValNat 2 (n / 2).factorial + n / 2 := by
      rw [← padicValNat_factorial_mul (p := 2) (n / 2), padicValNat_mul_div_factorial]
    have hle := padicValNat_factorial_le 2 (n / 2)
    unfold factorialDeficit
    omega

  have factorialDeficit_le {r n : ℕ} (hn : n < 2 ^ r) : factorialDeficit n ≤ r := by
    induction r generalizing n with
    | zero =>
      have : n = 0 := by simpa using hn
      simp [this, factorialDeficit]
    | succ r ih =>
      rw [pow_succ] at hn
      rw [factorialDeficit_succ_bit]
      have h := ih (n := n / 2) (by omega)
      omega
  let layerEntry (h : ℕ) (c : ℤ)
      (L : Fin (h+1) → Fin (2^h) → Fin (2^h) → ℤ) (s : Fin (h+1))
      (i j : Fin (2^h)) : ℤ :=
    if s = 0 then c else (2 : ℤ)^(s.val+1) * L s i j
  have layer_term_dvd (h : ℕ) (c : ℤ)
      (L : Fin (h+1) → Fin (2^h) → Fin (2^h) → ℤ)
      (hL : ∀ s i i' j, i.val % 2^s.val = i'.val % 2^s.val → L s i j = L s i' j)
      (t : Fin (2^h) → Fin (h+1)) (ht : t ≠ fun _ => 0) :
      (2 : ℤ)^(2^h) ∣ (Matrix.of fun i j => layerEntry h c L (t j) i j).permanent := by
    let n : ℕ := 2^h
    let S : Finset (Fin n) := univ.filter fun j => t j ≠ 0
    have hS : S.Nonempty := by
      by_contra! hs
      apply ht
      funext j
      by_contra! hj
      have hm : j ∈ S := by simp [S, hj]
      simp [hs] at hm
    obtain ⟨j₀, hj₀, hmax⟩ := S.exists_max_image (fun j => (t j).val) hS
    let s := (t j₀).val
    have hs : s ≤ h := by dsimp [s]; have := (t j₀).isLt; omega
    let q := 2^(h-s)
    let r := 2^s
    have hqr : q*r = n := by
      dsimp [q,r,n]
      rw [← pow_add, Nat.sub_add_cancel hs]
    let e : Fin q × Fin r ≃ Fin n := finProdFinEquiv.trans (finCongr hqr)
    have hq : 0 < q := by positivity
    let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if j ∈ S then L (t j) i j else c
    have hM : (q : ℤ) * (Sᶜ.card.factorial : ℤ) ∣ M.permanent := by
      apply periodic_permanent_dvd M hq e Sᶜ (fun _ => c) j₀ (by simpa using hj₀)
      · intro j hj i
        have hj' : j ∉ S := by simpa using hj
        simp [M, hj']
      · intro a b j
        by_cases hj : j ∈ S
        · simp only [M, Matrix.of_apply, if_pos hj]
          apply hL
          have hd : 2^(t j).val ∣ r := pow_dvd_pow 2 (hmax j hj)
          change (b.val + r*a.val) % 2^(t j).val = (b.val + r*0) % 2^(t j).val
          exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hd a.val)).add_left b.val
        · simp [M, hj]
    let w (j : Fin n) := if j ∈ S then (t j).val + 1 else 0
    let W := ∑ j : Fin n, w j
    have hscaled : (Matrix.of fun i j => layerEntry h c L (t j) i j) =
        Matrix.of (fun i j => (2 : ℤ)^(w j) * M i j) := by
      ext i j
      by_cases hj : t j = 0 <;> simp [layerEntry, M, w, S, hj]
    rw [hscaled, permanent_col_scale, Finset.prod_pow_eq_pow_sum]
    change (2 : ℤ)^n ∣ (2 : ℤ)^W * M.permanent
    have hw : S.card + s ≤ W := by
      dsimp only [W, w]
      have hone : (∑ j ∈ S, (1 : ℕ)) = S.card := by simp
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_add_distrib, hone]
      have hmaxle : s ≤ ∑ j ∈ S, (t j).val := Finset.single_le_sum (f := fun j => (t j).val) (fun j _ => Nat.zero_le _) hj₀
      omega
    have hk : 0 < S.card := Finset.card_pos.mpr hS
    have hc : Sᶜ.card + S.card = n := by simp [Finset.card_compl_add_card, n]
    have ht' : Sᶜ.card < 2^h := by dsimp [n] at hc; omega
    have hv := factorialDeficit_le ht'
    have hfac := padicValNat_factorial_le 2 Sᶜ.card
    have hw' : n ≤ W + (h-s) + padicValNat 2 Sᶜ.card.factorial := by
      unfold factorialDeficit at hv
      omega
    have hnat : (2 : ℕ)^n ∣ 2^W * (q * Sᶜ.card.factorial) := by
      have hq0 : q ≠ 0 := hq.ne'
      have hf0 := Nat.factorial_ne_zero Sᶜ.card
      apply (padicValNat_dvd_iff_le (mul_ne_zero (by positivity) (mul_ne_zero hq0 hf0))).mpr
      rw [padicValNat.mul (by positivity) (mul_ne_zero hq0 hf0), padicValNat.mul hq0 hf0,
        padicValNat.prime_pow, show padicValNat 2 q = h-s from padicValNat.prime_pow _]
      omega
    have hint : (2 : ℤ)^n ∣ (2 : ℤ)^W * ((q : ℤ) * (Sᶜ.card.factorial : ℤ)) := by
      exact_mod_cast hnat
    exact hint.trans (mul_dvd_mul_left _ hM)
  let f (t : Fin (2^h) → Fin (h+1)) : ℤ :=
    (Matrix.of fun i j => layerEntry h c L (t j) i j).permanent
  let z : Fin (2^h) → Fin (h+1) := fun _ => 0
  have hsum : (Matrix.of fun i j => ∑ s, layerEntry h c L s i j).permanent = ∑ t, f t := by
    simp only [f, Matrix.permanent, Matrix.of_apply]
    simp_rw [Fintype.prod_sum]
    exact Finset.sum_comm
  have hz : f z = c^(2^h) * ((2^h : ℕ).factorial : ℤ) := by
    simp [f, z, layerEntry, Matrix.permanent, Fintype.card_perm, mul_comm]
  rw [hsum, ← Finset.add_sum_erase univ f (mem_univ z), hz, add_sub_cancel_left]
  exact Finset.dvd_sum fun t ht => layer_term_dvd h c L hL t (Finset.mem_erase.mp ht).1

end

section

open scoped BigOperators
open Finset
open OMA.S_oeis_a397445 (krawtchouk)

open Polynomial in
/-- The Krawtchouk entries in the binomial basis in the column index. -/
private lemma krawtchouk_binomial_basis (n : ℕ) (i j : Fin n) :
    krawtchouk n i j = ∑ k ∈ range (j.val + 1),
      if k ≤ i.val then (-2 : ℤ)^k * (j.val.choose k : ℤ) *
        ((n - 1 - k).choose (i.val - k) : ℤ) else 0 := by
  let N := n - 1
  have hj : j.val ≤ N := by dsimp [N]; omega
  have hsub : (1 - Polynomial.X : Polynomial ℤ) = (Polynomial.C (-2 : ℤ) * Polynomial.X) + (1 + Polynomial.X) := by
    norm_num
    ring
  unfold krawtchouk
  rw [← OMA.R_oeis_a397445_R1.coeff_explicit, hsub, add_pow (Polynomial.C (-2 : ℤ) * Polynomial.X) (1 + Polynomial.X) j.val,
    Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro k hk
  have hkj : k ≤ j.val := by simpa using hk
  have he : (N - j.val) + (j.val - k) = N - k := by omega
  simp only [mul_pow, ← map_pow]
  rw [show (1 + Polynomial.X : Polynomial ℤ) ^ (N - j.val) *
      (Polynomial.C ((-2 : ℤ) ^ k) * Polynomial.X ^ k * (1 + Polynomial.X) ^ (j.val - k) *
        (j.val.choose k : Polynomial ℤ)) =
      Polynomial.C ((-2 : ℤ) ^ k * (j.val.choose k : ℤ)) *
        (Polynomial.X ^ k * (1 + Polynomial.X) ^ (N - k)) by
    rw [map_mul, ← he, pow_add, map_natCast]
    ac_rfl]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]
  split_ifs <;> simp [N]

/-- Every entry in the `2^h - 1` row of Pascal's triangle is odd. -/
private lemma choose_two_pow_sub_one_odd (h k : ℕ) (hk : k < 2 ^ h) :
    Odd ((2 ^ h - 1).choose k) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.odd_iff]
  change (2 ^ h - 1).choose k ≡ 1 [MOD 2]
  induction h generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst k
    exact Nat.ModEq.refl 1
  | succ h ih =>
    have hpow : 0 < (2 : ℕ) ^ h := by positivity
    rw [pow_succ] at hk ⊢
    have hmod : (2 ^ h * 2 - 1) % 2 = 1 := by omega
    have hdiv : (2 ^ h * 2 - 1) / 2 = 2 ^ h - 1 := by omega
    have hone : (1 : ℕ).choose (k % 2) = 1 := by
      have hor : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hor with h | h <;> simp [h]
    exact (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)).trans
      (by simpa only [hmod, hdiv, hone, one_mul] using ih (k := k / 2) (by omega))

private lemma normalized_choose_term {n U k : ℕ}
    (hU : ∀ l < n, (n - 1).choose l ∣ U) (i : Fin n) (hk : k < n) :
    (U / (n - 1).choose i.val) *
        (if k ≤ i.val then (n - 1 - k).choose (i.val - k) else 0) =
      (U / (n - 1).choose k) * i.val.choose k := by
  by_cases hki : k ≤ i.val
  · rw [if_pos hki]
    have hpos : 0 < (n - 1).choose k := Nat.choose_pos (by omega)
    let q (l : ℕ) := U / (n - 1).choose l
    apply Nat.eq_of_mul_eq_mul_left hpos
    change (n - 1).choose k * (q i.val * (n - 1 - k).choose (i.val - k)) =
      (n - 1).choose k * (q k * i.val.choose k)
    calc
      _ = q i.val * ((n - 1).choose k * (n - 1 - k).choose (i.val - k)) := by ac_rfl
      _ = q i.val * ((n - 1).choose i.val * i.val.choose k) := by rw [Nat.choose_mul hki]
      _ = U * i.val.choose k := by
        rw [← mul_assoc, show q i.val * (n - 1).choose i.val = U from
          Nat.div_mul_cancel (hU _ i.isLt)]
      _ = _ := by
        rw [← mul_assoc, mul_comm ((n - 1).choose k),
          show q k * (n - 1).choose k = U from Nat.div_mul_cancel (hU _ hk)]
  · simp [hki, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hki)]

/-- In the normalized matrix the factors multiplying `C(i,k)` are independent of `i`. -/
private lemma normalized_binomial_basis {n U : ℕ}
    (hU : ∀ k < n, (n - 1).choose k ∣ U) (i j : Fin n) :
    ((U / (n - 1).choose i.val : ℕ) : ℤ) * krawtchouk n i j =
      ∑ k ∈ range (j.val + 1), (-2 : ℤ)^k * (j.val.choose k : ℤ) *
        ((U / (n - 1).choose k : ℕ) : ℤ) * (i.val.choose k : ℤ) := by
  rw [krawtchouk_binomial_basis, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k < n := (Finset.mem_range.mp hk).trans_le j.isLt
  have hcast : ((U / (n - 1).choose i.val : ℕ) : ℤ) *
      (if k ≤ i.val then ((n - 1 - k).choose (i.val - k) : ℤ) else 0) =
      ((U / (n - 1).choose k : ℕ) : ℤ) * (i.val.choose k : ℤ) := by
    exact_mod_cast normalized_choose_term hU i hkn
  rw [mul_assoc ((-2 : ℤ)^k * (j.val.choose k : ℤ)), ← hcast]
  split_ifs <;> ring

/-- The `l` in `l * C(t,l) = t * C(t-1,l-1)` loses strictly fewer than `l` powers of two. -/
private lemma two_pow_dvd_weighted_choose {d t k l : ℕ} (ht : 2 ^ d ∣ t)
    (hl : 0 < l) (hlk : l ≤ k) : 2 ^ (d + 1) ∣ 2 ^ k * t.choose l := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hlt : l ≤ t
  · have ht0 : t ≠ 0 := by omega
    have hchoose : t.choose l ≠ 0 := Nat.choose_ne_zero hlt
    have hp : (t - 1).choose (l - 1) ≠ 0 := Nat.choose_ne_zero (by omega)
    have he := congrArg (padicValNat 2) (Nat.choose_mul (n := t) (k := l) (s := 1) hl)
    rw [Nat.choose_one_right, Nat.choose_one_right, padicValNat.mul hchoose (by omega),
      padicValNat.mul ht0 hp] at he
    have hd : d ≤ padicValNat 2 t := (padicValNat_dvd_iff_le ht0).mp ht
    have hv : padicValNat 2 l < l := by
      have hle : 2 ^ padicValNat 2 l ≤ l := Nat.le_of_dvd hl pow_padicValNat_dvd
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt l.lt_two_pow_self)
    apply (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by positivity) hchoose)).mpr
    rw [padicValNat.mul (by positivity) hchoose, padicValNat.pow, padicValNat_self, mul_one]
    omega
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)]

/-- Vandermonde separates the unshifted term from the terms divisible by the modulus. -/
private lemma weighted_choose_modEq {d t : ℕ} (ht : 2 ^ d ∣ t) (i k : ℕ) :
    (-2 : ℤ)^k * ((i + t).choose k : ℤ) ≡ (-2 : ℤ)^k * (i.choose k : ℤ)
      [ZMOD (2 : ℤ)^(d + 1)] := by
  have hv : (i + t).choose k = ∑ l ∈ range (k + 1), t.choose l * i.choose (k - l) := by
    rw [add_comm i t, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hv, Nat.cast_sum, Finset.mul_sum]
  let f (l : ℕ) : ℤ := (-2 : ℤ)^k * ((t.choose l * i.choose (k - l) : ℕ) : ℤ)
  change (∑ l ∈ range (k + 1), f l) ≡ _ [ZMOD _]
  have h : (∑ l ∈ range (k + 1), f l) ≡ f 0 [ZMOD (2 : ℤ)^(d + 1)] := by
    apply Int.sum_modEq_single
    · simp
    · intro l hl hl0
      have hpos : 0 < l := Nat.pos_of_ne_zero hl0
      have hle : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      have hd : (2 : ℤ)^(d + 1) ∣ (2 : ℤ)^k * (t.choose l : ℤ) := by
        exact_mod_cast two_pow_dvd_weighted_choose ht hpos hle
      apply Int.modEq_zero_iff_dvd.mpr
      unfold f
      push_cast
      rw [show (-2 : ℤ) = 2 * (-1) by decide, mul_pow]
      rw [show (2 : ℤ)^k * (-1)^k * ((t.choose l : ℤ) * (i.choose (k - l) : ℤ)) =
        (2 ^ k * (t.choose l : ℤ)) * ((-1)^k * (i.choose (k - l) : ℤ)) by ac_rfl]
      exact hd.trans (dvd_mul_right _ _)
  simpa [f] using h

/-- A shift by a multiple of `2^d` preserves normalized entries modulo `2^(d+1)`. -/
private lemma normalized_entry_shift {n U d t : ℕ}
    (hU : ∀ k < n, (n - 1).choose k ∣ U) (i i' j : Fin n)
    (hshift : i'.val = i.val + t) (ht : 2 ^ d ∣ t) :
    ((U / (n - 1).choose i'.val : ℕ) : ℤ) * krawtchouk n i' j ≡
      ((U / (n - 1).choose i.val : ℕ) : ℤ) * krawtchouk n i j [ZMOD (2 : ℤ)^(d + 1)] := by
  rw [normalized_binomial_basis hU, normalized_binomial_basis hU]
  apply Int.ModEq.sum
  intro k _
  rw [hshift]
  have h := (weighted_choose_modEq ht i.val k).mul_right
    ((j.val.choose k : ℤ) * ((U / (n - 1).choose k : ℕ) : ℤ))
  convert h using 1 <;> ring

/-- Odd row scalars give the same first nonzero permanent residue for every
selection of columns on the even rows, including repeated columns. -/
theorem selected_blocks_cert (r : ℕ) :
    ∃ (u : Fin (2 ^ r) → ℕ) (c : ℤ), Odd c ∧ (∀ i, Odd (u i)) ∧
      ∀ col : Fin (2 ^ r) → Fin (2 ^ (r + 1)),
        (Matrix.of fun (i j : Fin (2 ^ r)) =>
          (u i : ℤ) * krawtchouk (2 ^ (r + 1))
            ⟨2 * i.val, by rw [pow_succ]; have hi := i.isLt; omega⟩ (col j)).permanent ≡
          c ^ (2 ^ r) * ((2 ^ r : ℕ).factorial : ℤ) [ZMOD (2 : ℤ) ^ (2 ^ r)] := by
  let n := (2 : ℕ) ^ (r + 1)
  let U := ∏ i : Fin n, (n - 1).choose i.val
  let evenRow (i : Fin (2 ^ r)) : Fin n :=
    ⟨2 * i.val, by dsimp [n]; rw [pow_succ]; have hi := i.isLt; omega⟩
  let u (i : Fin (2 ^ r)) := U / (n - 1).choose (evenRow i).val
  have hU (k : ℕ) (hk : k < n) : (n - 1).choose k ∣ U :=
    Finset.dvd_prod_of_mem (fun i : Fin n => (n - 1).choose i.val)
      (Finset.mem_univ (⟨k, hk⟩ : Fin n))
  have hUodd : Odd U := Nat.odd_iff.mpr (Nat.ModEq.prod_one fun i _ =>
    (Nat.odd_iff.mp (choose_two_pow_sub_one_odd (r + 1) i.val i.isLt) : _))
  have hu (i : Fin (2 ^ r)) : Odd (u i) := by
    have he : u i * (n - 1).choose (evenRow i).val = U :=
      Nat.div_mul_cancel (hU _ (evenRow i).isLt)
    exact (Nat.odd_mul.mp (he ▸ hUodd : Odd (u i * (n - 1).choose (evenRow i).val))).1
  refine ⟨u, (U : ℤ), ?_, hu, ?_⟩
  · exact_mod_cast hUodd
  intro col
  let m (i j : Fin (2 ^ r)) := (u i : ℤ) * krawtchouk n (evenRow i) (col j)
  change (Matrix.of m).permanent ≡ _ [ZMOD _]
  let trunc (s : ℕ) (i : Fin (2 ^ r)) : Fin (2 ^ r) :=
    ⟨i.val % 2 ^ s, (Nat.mod_le _ _).trans_lt i.isLt⟩
  let layer (s : ℕ) (i j : Fin (2 ^ r)) : ℤ :=
    (m (trunc s i) j - m (trunc (s - 1) i) j) / (2 : ℤ)^(s + 1)
  let L (s : Fin (r + 1)) := layer s.val
  have hL (s : Fin (r + 1)) (i i' j : Fin (2 ^ r))
      (he : i.val % 2^s.val = i'.val % 2^s.val) : L s i j = L s i' j := by
    have hs : trunc s.val i = trunc s.val i' := Fin.ext he
    have hd : (2 : ℕ)^(s.val - 1) ∣ 2^s.val := pow_dvd_pow 2 (Nat.sub_le _ _)
    have hp : trunc (s.val - 1) i = trunc (s.val - 1) i' := by
      apply Fin.ext
      simpa only [trunc, Nat.mod_mod_of_dvd _ hd] using
        congrArg (fun x : ℕ => x % 2^(s.val - 1)) he
    simp only [L, layer, hs, hp]
  have hscale (s : ℕ) (i j : Fin (2 ^ r)) :
      (2 : ℤ)^(s + 2) * layer (s + 1) i j = m (trunc (s + 1) i) j - m (trunc s i) j := by
    let q := i.val % 2^(s + 1) / 2^s
    have hm : (i.val % 2^(s + 1)) % 2^s = i.val % 2^s :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_succ s))
    have hsum := Nat.mod_add_div (i.val % 2^(s + 1)) (2^s)
    rw [hm] at hsum
    have hshift : (evenRow (trunc (s + 1) i)).val =
        (evenRow (trunc s i)).val + 2^(s + 1) * q := by
      change 2 * (i.val % 2^(s + 1)) = 2 * (i.val % 2^s) + 2^(s + 1) * q
      rw [← hsum, pow_succ 2 s]
      change 2 * (i.val % 2^s + 2^s * q) = _
      ring
    have hd : (2 : ℤ)^(s + 2) ∣ m (trunc (s + 1) i) j - m (trunc s i) j :=
      Int.modEq_iff_dvd.mp (normalized_entry_shift hU (evenRow (trunc s i))
        (evenRow (trunc (s + 1) i)) (col j) hshift (dvd_mul_right (2^(s + 1)) q)).symm
    dsimp only [layer]
    rw [Nat.add_sub_cancel, mul_comm, Int.ediv_mul_cancel hd]
  have hrep : Matrix.of m = Matrix.of (fun i j => ∑ s : Fin (r + 1),
      if s = 0 then (U : ℤ) else (2 : ℤ)^(s.val + 1) * L s i j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, Fin.sum_univ_succ]
    simp only [if_true, Fin.succ_ne_zero, if_false, Fin.val_succ, L]
    rw [Fin.sum_univ_eq_sum_range (fun s => (2 : ℤ)^(s + 2) * layer (s + 1) i j)]
    simp_rw [hscale]
    rw [Finset.sum_range_sub (fun s => m (trunc s i) j)]
    have hfull : trunc r i = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    have hbase : m (trunc 0 i) j = (U : ℤ) := by
      simp [m, trunc, Nat.mod_one, evenRow, u, krawtchouk]
    rw [hfull, hbase]
    ring
  rw [hrep]
  exact (Int.modEq_iff_dvd.mpr (periodic_perm_congr r (U : ℤ) L hL)).symm

end

section

open scoped BigOperators
open Finset Matrix MvPolynomial
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (K_rev coeff_explicit)

private lemma squarefree_apply {ι : Type*} [Fintype ι] (i : ι) :
    (∑ j : ι, Finsupp.single j (1 : ℕ)) i = 1 := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private lemma permanent_eq_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    A.permanent = coeff (∑ i : ι, Finsupp.single i 1)
      (∏ j : ι, ∑ i : ι, monomial (Finsupp.single i 1) (A i j)) := by
  classical
  let squarefree : ι →₀ ℕ := ∑ i : ι, Finsupp.single i 1
  let columnForm (j : ι) : MvPolynomial ι ℤ :=
    ∑ i : ι, monomial (Finsupp.single i 1) (A i j)
  change A.permanent = coeff squarefree (∏ j : ι, columnForm j)
  have exponent_eq_squarefree_iff (f : ι → ι) :
      (∑ i : ι, Finsupp.single (f i) 1) = squarefree ↔ Function.Bijective f := by
    classical
    have hcard (j : ι) : ((∑ i : ι, Finsupp.single (f i) 1) : ι →₀ ℕ) j =
        (univ.filter fun i => f i = j).card := by
      rw [Finset.card_filter]
      simp [-Finset.sum_boole, Finsupp.single_apply]
    constructor
    · intro h
      apply Finite.injective_iff_bijective.mp
      intro i i' heq
      have hs : (univ.filter fun a => f a = f i).card = 1 := by
        rw [← hcard, h]
        exact squarefree_apply (f i)
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hs
      have hi : i ∈ (univ.filter fun a => f a = f i) := by simp
      have hi' : i' ∈ (univ.filter fun a => f a = f i) := by simp [heq]
      exact Eq.trans (Finset.mem_singleton.mp (ha ▸ hi))
        (Finset.mem_singleton.mp (ha ▸ hi')).symm
    · intro h
      ext j
      rw [hcard]
      change (univ.filter fun i => f i = j).card = (∑ k : ι, Finsupp.single k (1 : ℕ)) j
      rw [squarefree_apply]
      obtain ⟨i, hi⟩ := h.surjective j
      apply Finset.card_eq_one.mpr
      refine ⟨i, ?_⟩
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ha
        exact h.injective (ha.trans hi.symm)
      · rintro rfl
        exact hi
  have prod_column_monomials (A : Matrix ι ι ℤ) (f : ι → ι) :
      (∏ j : ι, monomial (Finsupp.single (f j) 1) (A (f j) j)) =
        monomial (∑ j : ι, Finsupp.single (f j) 1) (∏ j : ι, A (f j) j) := by
    classical
    have h (s : Finset ι) :
        (∏ j ∈ s, monomial (Finsupp.single (f j) 1) (A (f j) j)) =
          monomial (∑ j ∈ s, Finsupp.single (f j) 1) (∏ j ∈ s, A (f j) j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, Finset.prod_insert hj, monomial_mul]
    exact h univ
  unfold columnForm
  rw [Fintype.prod_sum, coeff_sum]
  simp_rw [prod_column_monomials, coeff_monomial, exponent_eq_squarefree_iff]
  rw [← Finset.sum_filter, Matrix.permanent]
  apply Finset.sum_bij (fun (σ : Equiv.Perm ι) _ => (σ : ι → ι))
  · intro σ _
    simp
  · intro σ _ τ _ h
    exact Equiv.ext fun i => congrFun h i
  · intro f hf
    refine ⟨Equiv.ofBijective f ((Finset.mem_filter.mp hf).2), Finset.mem_univ _, rfl⟩
  · simp

open Polynomial in
private lemma reflect_pow_linear (f : Polynomial ℤ) (hf : f.natDegree ≤ 1) (a : ℕ) :
    (f ^ a).reflect a = f.reflect 1 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hd : (f ^ a).natDegree ≤ a := by simpa using natDegree_pow_le_of_le a hf
    rw [pow_succ, pow_succ, reflect_mul _ _ hd hf, ih]

open Polynomial in
private lemma krawtchouk_rev_row (n : ℕ) (i j : Fin n) :
    krawtchouk n i.rev j = (-1 : ℤ) ^ j.val * krawtchouk n i j := by
  let a := n - 1 - j.val
  let b := j.val
  let F : Polynomial ℤ := 1 + Polynomial.X
  let G : Polynomial ℤ := 1 - Polynomial.X
  have hu : a + b = n - 1 := by dsimp [a, b]; have := j.isLt; omega
  have hF : F.natDegree ≤ 1 := by
    exact natDegree_add_le_of_degree_le (by simp) (by simp)
  have hG : G.natDegree ≤ 1 := by
    change ((1 : Polynomial ℤ) - Polynomial.X).natDegree ≤ 1
    exact (natDegree_sub_le_of_le (by simp : (1 : Polynomial ℤ).natDegree ≤ 0)
      (by simp : (Polynomial.X : Polynomial ℤ).natDegree ≤ 1)).trans (by decide)
  have hrF : F.reflect 1 = F := by simp [F, add_comm]
  have hrG : G.reflect 1 = -G := by
    rw [show G = 1 + Polynomial.C (-1 : ℤ) * Polynomial.X by simp [G]; ring,
      Polynomial.reflect_add, Polynomial.reflect_C_mul]
    simp
  have hR : (F ^ a * G ^ b).reflect (n - 1) = Polynomial.C ((-1 : ℤ) ^ b) * (F ^ a * G ^ b) := by
    rw [← hu, Polynomial.reflect_mul _ _
      (by simpa using natDegree_pow_le_of_le a hF)
      (by simpa using natDegree_pow_le_of_le b hG),
      reflect_pow_linear F hF, reflect_pow_linear G hG, hrF, hrG]
    rw [show -G = Polynomial.C (-1 : ℤ) * G by simp, mul_pow, ← map_pow]
    ring
  have hc := congrArg (fun P : Polynomial ℤ => P.coeff i.val) hR
  rw [Polynomial.coeff_reflect, Polynomial.revAt_le (by have := i.isLt; omega),
    Polynomial.coeff_C_mul] at hc
  unfold krawtchouk
  rw [← coeff_explicit, ← coeff_explicit]
  simpa only [Fin.val_rev, Nat.sub_sub, Nat.add_comm, a, b, F, G] using hc

private lemma coeff_rename_inl_mul_inr {α : Type*} (p q : MvPolynomial α ℤ) (d e : α →₀ ℕ) :
    coeff (d.sumElim e) (rename Sum.inl p * rename Sum.inr q) = coeff d p * coeff e q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp [map_add, add_mul, coeff_add, hp, hr]
  | monomial dp a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => simp [map_add, mul_add, coeff_add, hq, hr]
    | monomial dq b =>
      have he : dp.sumElim dq = d.sumElim e ↔ dp = d ∧ dq = e := by
        constructor
        · intro hh
          exact ⟨Finsupp.ext fun i => congrArg (fun f : α ⊕ α →₀ ℕ => f (.inl i)) hh,
            Finsupp.ext fun i => congrArg (fun f : α ⊕ α →₀ ℕ => f (.inr i)) hh⟩
        · rintro ⟨rfl, rfl⟩; rfl
      rw [rename_monomial, rename_monomial, monomial_mul, ← Finsupp.sumElim_eq_add,
        coeff_monomial, coeff_monomial, coeff_monomial]
      simp only [he]
      by_cases hd : dp = d <;> by_cases hq : dq = e <;> simp [hd, hq]

private lemma permanent_reindex {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (M : Matrix β β ℤ) (er ec : α ≃ β) : (M.submatrix er ec).permanent = M.permanent := by
  classical
  rw [Matrix.permanent, Matrix.permanent]
  apply Fintype.sum_equiv (Equiv.equivCongr ec er)
  intro σ
  calc
    _ = ∏ j : α, M ((Equiv.equivCongr ec er σ) (ec j)) (ec j) := by
      simp [Equiv.equivCongr_apply_apply]
    _ = _ := ec.prod_comp (fun j : β => M ((Equiv.equivCongr ec er σ) j) j)

private lemma paired_model_cert {α : Type*} [Fintype α] [DecidableEq α]
    (E : Matrix α α ℤ) (s : α → ℤ) (hs : ∀ j, s j ^ 2 = 1)
    (m : ℕ) (hm : Fintype.card α = 2 * m) :
    ∃ f : Finset α → ℤ,
      (Matrix.fromBlocks E E (Matrix.of fun i j => s j * E i j)
        (Matrix.of fun i j => -(s j * E i j))).permanent = (-1 : ℤ) ^ m *
        ∑ S : Finset α with S.card = m, f S * f Sᶜ ∧
      ∀ (S : Finset α) (e : {j // j ∈ S} × Fin 2 ≃ α),
        f S = (Matrix.of fun i j => E i ((e.symm j).1.val)).permanent := by
  classical
  let pairedModel : Matrix (α ⊕ α) (α ⊕ α) ℤ :=
    Matrix.fromBlocks E E (Matrix.of fun i j => s j * E i j)
      (Matrix.of fun i j => -(s j * E i j))
  let squarefree {ι : Type _} [Fintype ι] : ι →₀ ℕ :=
    ∑ i : ι, Finsupp.single i 1
  let columnForm {ι : Type _} [Fintype ι] (A : Matrix ι ι ℤ) (j : ι) : MvPolynomial ι ℤ :=
    ∑ i : ι, monomial (Finsupp.single i 1) (A i j)
  let f (S : Finset α) := coeff squarefree (∏ j ∈ S, columnForm E j ^ 2)

  have coeff_squarefree_rename_mul (p q : MvPolynomial α ℤ) :
      coeff squarefree (rename Sum.inl p * rename Sum.inr q) =
        coeff squarefree p * coeff squarefree q := by
    rw [show (squarefree : α ⊕ α →₀ ℕ) = (squarefree : α →₀ ℕ).sumElim squarefree by
        ext i
        cases i with
        | inl i =>
          exact (squarefree_apply (Sum.inl i : α ⊕ α)).trans (squarefree_apply i).symm
        | inr i =>
          exact (squarefree_apply (Sum.inr i : α ⊕ α)).trans (squarefree_apply i).symm]
    exact coeff_rename_inl_mul_inr p q squarefree squarefree

  have columnForm_homogeneous (j : α) :
      (columnForm E j).IsHomogeneous 1 := by
    unfold columnForm
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    rw [← mul_one (E i j), ← C_mul_monomial]
    exact (isHomogeneous_X ℤ i).C_mul _

  have f_zero (S : Finset α)
      (h : 2 * S.card ≠ Fintype.card α) : f S = 0 := by
    have hp : (∏ j ∈ S, columnForm E j ^ 2).IsHomogeneous (2 * S.card) := by
      have hh := MvPolynomial.IsHomogeneous.prod (s := S)
        (φ := fun j => columnForm E j ^ 2) (n := fun _ => 2)
        (fun j _ => by simpa using (columnForm_homogeneous j).pow 2)
      simpa [mul_comm] using hh
    unfold f
    apply hp.coeff_eq_zero
    rw [Finsupp.degree_eq_sum]
    simpa [squarefree, squarefree_apply] using Ne.symm h

  have columnForms_model (j : α) :
      columnForm pairedModel (.inl j) =
        rename Sum.inl (columnForm E j) + C (s j) * rename Sum.inr (columnForm E j) ∧
      columnForm pairedModel (.inr j) =
        rename Sum.inl (columnForm E j) - C (s j) * rename Sum.inr (columnForm E j) := by
    constructor <;> simp only [columnForm, pairedModel, Fintype.sum_sum_type, rename_monomial,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.of_apply, map_sum, Finsupp.mapDomain_single,
      Finset.mul_sum, C_mul_monomial, map_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

  refine ⟨f, ?_, ?_⟩
  · change pairedModel.permanent = _
    rw [permanent_eq_coeff]
    change coeff squarefree (∏ j, columnForm pairedModel j) = _
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    -- The mixed terms cancel within each reflected column pair.
    have hp (j : α) :
        columnForm pairedModel (.inl j) * columnForm pairedModel (.inr j) =
          rename Sum.inl (columnForm E j ^ 2) + -rename Sum.inr (columnForm E j ^ 2) := by
      rw [(columnForms_model j).1, (columnForms_model j).2, map_pow, map_pow]
      have hsign : (C (s j) : MvPolynomial (α ⊕ α) ℤ) ^ 2 = 1 := by rw [← map_pow, hs, map_one]
      linear_combination - (rename Sum.inr (columnForm E j))^2 * hsign
    simp_rw [hp]
    rw [Fintype.prod_add, coeff_sum]
    have hentry (S : Finset α) :
        coeff squarefree ((∏ j ∈ S, rename Sum.inl (columnForm E j ^ 2)) *
            ∏ j ∈ Sᶜ, -rename Sum.inr (columnForm E j ^ 2)) =
          (-1 : ℤ) ^ (Sᶜ.card) * (f S * f Sᶜ) := by
      rw [Finset.prod_neg]
      rw [← map_prod, ← map_prod]
      rw [show (-1 : MvPolynomial (α ⊕ α) ℤ) ^ Sᶜ.card = C ((-1 : ℤ) ^ Sᶜ.card) by simp]
      rw [show ∀ (a b c : MvPolynomial (α ⊕ α) ℤ), a * (b * c) = b * (a * c) by intros; ac_rfl,
        coeff_C_mul, coeff_squarefree_rename_mul]
    simp_rw [hentry]
    rw [Finset.mul_sum]
    symm
    -- Homogeneity forces the selected set to have exactly half the columns.
    apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _)
    · intro S hS
      have hh : S.card ≠ m := by simpa using (Finset.mem_sdiff.mp hS).2
      rw [f_zero S (by omega), zero_mul, mul_zero]
    · intro S hS
      have hh := (Finset.mem_filter.mp hS).2
      rw [Finset.card_compl, hm]
      congr 2
      omega
  · intro S e
    let M : Matrix α α ℤ := Matrix.of fun i j => E i ((e.symm j).1.val)
    rw [permanent_eq_coeff]
    change coeff squarefree (∏ j ∈ S, columnForm E j ^ 2) =
      coeff squarefree (∏ j, columnForm M j)
    congr 1
    rw [← e.prod_comp (columnForm M), Fintype.prod_prod_type]
    simp only [columnForm, M, Matrix.of_apply, Equiv.symm_apply_apply, Fin.prod_univ_two,
      pow_two]
    let G (j : α) := columnForm E j * columnForm E j
    change (∏ j ∈ S, G j) = ∏ j : S, G j.val
    exact (Finset.prod_coe_sort S G).symm

/-- Pairing reflected columns expresses the order `4 * m` permanent using a
single half matrix. Each term uses the doubled columns of a half-size set and
its complement. -/
theorem paired_blocks_cert (m : ℕ) :
    ∃ f : Finset (Fin (2 * m)) → ℤ,
      (krawtchouk (4 * m)).permanent =
        (-1 : ℤ) ^ m * ∑ S : Finset (Fin (2 * m)) with S.card = m, f S * f Sᶜ ∧
      ∀ (S : Finset (Fin (2 * m))), S.card = m →
        ∀ ec : {j // j ∈ S} × Fin 2 ≃ Fin (2 * m),
          f S = (Matrix.of fun (i j : Fin (2 * m)) =>
            krawtchouk (4 * m)
              ⟨2 * i.val, by have := i.isLt; omega⟩
              (((ec.symm j).1.val).castLE (by omega))).permanent := by
  let evenRow (i : Fin (2 * m)) : Fin (4 * m) := ⟨2 * i.val, by have := i.isLt; omega⟩

  let leftCol (j : Fin (2 * m)) : Fin (4 * m) := j.castLE (by omega)

  let evenRowsEquiv : Fin (2 * m) ⊕ Fin (2 * m) ≃ Fin (4 * m) :=
    Equiv.ofBijective (Sum.elim evenRow (fun i => (evenRow i).rev)) (by
      constructor
      · intro x y hh
        have hv := congrArg (fun i : Fin (4 * m) => i.val) hh
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, evenRow, Fin.val_rev] at hv
        · congr 1; exact Fin.ext (by omega)
        · have := ‹Fin (2 * m)›.isLt
          omega
        · have := ‹Fin (2 * m)›.isLt
          omega
        · rename_i a b
          have := a.isLt
          have := b.isLt
          congr 1; exact Fin.ext (by omega)
      · intro i
        have hi := i.isLt
        by_cases hp : i.val % 2 = 0
        · exact ⟨Sum.inl ⟨i.val / 2, by omega⟩, Fin.ext (by dsimp [evenRow]; omega)⟩
        · have hr := i.rev.isLt
          have hp' : i.rev.val % 2 = 0 := by rw [Fin.val_rev]; omega
          refine ⟨Sum.inr ⟨i.rev.val / 2, by omega⟩, ?_⟩
          have he : evenRow ⟨i.rev.val / 2, by omega⟩ = i.rev := Fin.ext (by dsimp [evenRow]; omega)
          change (evenRow _).rev = i
          rw [he, Fin.rev_rev])

  let evenColsEquiv : Fin (2 * m) ⊕ Fin (2 * m) ≃ Fin (4 * m) :=
    Equiv.ofBijective (Sum.elim leftCol (fun j => (leftCol j).rev)) (by
      constructor
      · intro x y hh
        have hv := congrArg (fun j : Fin (4 * m) => j.val) hh
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr, leftCol, Fin.val_castLE, Fin.val_rev] at hv
        · congr 1; exact Fin.ext (by omega)
        · rename_i a b
          have := a.isLt
          have := b.isLt
          omega
        · rename_i a b
          have := a.isLt
          have := b.isLt
          omega
        · rename_i a b
          have := a.isLt
          have := b.isLt
          congr 1; exact Fin.ext (by omega)
      · intro j
        have hj := j.isLt
        by_cases hj' : j.val < 2 * m
        · exact ⟨Sum.inl ⟨j.val, hj'⟩, Fin.ext rfl⟩
        · have hr : j.rev.val < 2 * m := by rw [Fin.val_rev]; omega
          refine ⟨Sum.inr ⟨j.rev.val, hr⟩, ?_⟩
          have he : leftCol ⟨j.rev.val, hr⟩ = j.rev := Fin.ext rfl
          change (leftCol _).rev = j
          rw [he, Fin.rev_rev])

  let evenHalf : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ :=
    Matrix.of fun i j => krawtchouk (4 * m) (evenRow i) (leftCol j)

  have hsign (j : Fin (2 * m)) : ((-1 : ℤ) ^ j.val)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  obtain ⟨f, hsum, hblock⟩ :=
    paired_model_cert evenHalf (fun j => (-1 : ℤ) ^ j.val) hsign m (Fintype.card_fin _)
  let pairedModel : Matrix (Fin (2 * m) ⊕ Fin (2 * m)) (Fin (2 * m) ⊕ Fin (2 * m)) ℤ :=
    Matrix.fromBlocks evenHalf evenHalf
      (Matrix.of fun i j => (-1 : ℤ) ^ j.val * evenHalf i j)
      (Matrix.of fun i j => -((-1 : ℤ) ^ j.val * evenHalf i j))
  have hm : (krawtchouk (4 * m)).submatrix evenRowsEquiv evenColsEquiv =
      pairedModel := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j =>
        change krawtchouk (4 * m) (evenRow i) (leftCol j).rev = _
        have he : Even (evenRow i).val := ⟨i.val, by simp [evenRow, two_mul]⟩
        rw [K_rev, he.neg_one_pow, one_mul]
        rfl
    | inr i =>
      cases j with
      | inl j =>
        change krawtchouk (4 * m) (evenRow i).rev (leftCol j) = _
        rw [krawtchouk_rev_row]
        rfl
      | inr j =>
        change krawtchouk (4 * m) (evenRow i).rev (leftCol j).rev = _
        have ho : Odd (evenRow i).rev.val := by
          rw [Nat.odd_iff, Fin.val_rev]
          have := i.isLt
          dsimp [evenRow]
          omega
        rw [K_rev, ho.neg_one_pow, krawtchouk_rev_row]
        simp [pairedModel, evenHalf, leftCol]
  have hperm : (krawtchouk (4 * m)).permanent = pairedModel.permanent :=
    (permanent_reindex (krawtchouk (4 * m)) evenRowsEquiv evenColsEquiv).symm.trans
      (congrArg Matrix.permanent hm)
  exact ⟨f, hperm.trans hsum, fun S _ ec => hblock S ec⟩

end

section

open Finset

private lemma complement_odd_mersenne_binomial (h k : ℕ) (hk : k < 2^h) :
    ((2^h-1).choose k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := ih (by omega)
    have hd := Nat.prime_two.dvd_choose_pow (by omega : k+1 ≠ 0) (by omega : k+1 ≠ 2^h)
    have hp : 0 < 2^h := by positivity
    have hs := Nat.choose_succ_succ (2^h-1) k
    rw [show Nat.succ ((2 : ℕ)^h-1) = 2^h by omega] at hs
    rw [hs] at hd
    simp only [Nat.succ_eq_add_one] at hd ⊢
    omega

theorem central_choose_mod_four (m r : ℕ) (hm : 0 < m) (hp : 2*m = 2^r) :
    (2*m).choose m % 4 = 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have h := complement_odd_mersenne_binomial r k (by omega)
  have hr : 2^r-1 = k+1+k := by omega
  rw [hr] at h
  have hc : (2*(k+1)).choose (k+1) = 2 * (k+1+k).choose k := by
    rw [two_mul (k+1), ← Nat.add_assoc, Nat.choose_succ_succ' (k+1+k) k,
      Nat.choose_symm_add, two_mul]
  rw [hc]
  omega

/-- Complementary half-subsets occur in pairs with the same odd summand.
When the ground set has power-of-two size the total is two modulo four. -/
theorem complement_products_mod_four (m r : ℕ) (hm : 0 < m) (hp : 2*m = 2^r)
    (f : Finset (Fin (2*m)) → ℤ) (hf : ∀ S, S.card = m → Odd (f S)) :
    (∑ S : Finset (Fin (2*m)) with S.card = m, f S * f Sᶜ) ≡ 2 [ZMOD 4] := by
  classical
  let U := univ.filter (fun S : Finset (Fin (2*m)) => S.card = m)
  let g (S : Finset (Fin (2*m))) := f S * f Sᶜ
  have hmem (S) (hS : S ∈ U) : Sᶜ ∈ U := by
    have hc := Finset.card_compl_add_card S
    have hs : S.card = m := by simpa [U] using hS
    simp only [Fintype.card_fin] at hc
    simp [U, show Sᶜ.card = m by omega]
  have hzero : (∑ S ∈ U, ((g S - 1 : ℤ) : ZMod 4)) = 0 := by
    refine sum_involution (fun S _ => Sᶜ) ?_ ?_ hmem (fun S _ => compl_compl S)
    · intro S hS
      obtain ⟨a, ha⟩ := hf S (by simpa [U] using hS)
      obtain ⟨b, hb⟩ := hf Sᶜ (by simpa [U] using hmem S hS)
      rw [← Int.cast_add]
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr
      use 2*a*b + a+b
      simp only [g, compl_compl, ha, hb]
      ring
    · intro S _ _ he
      let j : Fin (2*m) := ⟨0, by omega⟩
      have hiff : j ∈ Sᶜ ↔ j ∈ S := by rw [he]
      simp only [mem_compl] at hiff
      tauto
  have hcard : U.card = (2*m).choose m := by
    have he : U = univ.powersetCard m := by ext S; simp [U]
    simp [he, card_powersetCard]
  apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
  change ((∑ S ∈ U, g S : ℤ) : ZMod 4) = (2 : ℤ)
  push_cast at hzero ⊢
  rw [sum_sub_distrib] at hzero
  have hsum : (∑ S ∈ U, (g S : ZMod 4)) = U.card := by
    apply sub_eq_zero.mp
    simpa using hzero
  rw [hsum, hcard]
  apply (ZMod.natCast_eq_natCast_iff _ 2 4).mpr
  exact central_choose_mod_four m r hm hp

private theorem factorial_pow_two_valuation (r : ℕ) :
    padicValNat 2 (2^r).factorial = 2^r-1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', padicValNat_factorial_mul, ih]
    have : 0 < 2^r := by positivity
    omega

private theorem odd_factor_of_factorial (m r : ℕ) (hp : 2*m = 2^r) :
    ∃ u : ℤ, Odd u ∧ ((2*m).factorial : ℤ) = 2^(2*m-1)*u := by
  rw [hp]
  let d := 2^r-1
  have hv : padicValNat 2 (2^r).factorial = d := factorial_pow_two_valuation r
  obtain ⟨u, hu⟩ : 2^d ∣ (2^r).factorial := hv ▸ pow_padicValNat_dvd
  have ho : u % 2 = 1 := by
    by_contra h
    have hbad := Nat.mul_dvd_mul_left (2^d) (Nat.dvd_of_mod_eq_zero (by omega : u % 2 = 0))
    rw [← pow_succ, ← hu] at hbad
    have := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp hbad
    omega
  refine ⟨(u : ℤ), ?_, ?_⟩
  · exact_mod_cast (Nat.odd_iff.mpr ho)
  · exact_mod_cast hu

/-- The periodic block congruences give the exact power of two in the
sum over all choices of half the columns. -/
theorem complement_blocks_odd_factor (m r : ℕ) (hm : 0 < m) (hp : 2*m = 2^r)
    (c : ℤ) (hc : Odd c) (P : Finset (Fin (2*m)) → ℤ)
    (hP : ∀ S, S.card = m →
      P S ≡ c^(2*m) * ((2*m).factorial : ℤ) [ZMOD (2 : ℤ)^(2*m)]) :
    ∃ u : ℤ, Odd u ∧
      (∑ S : Finset (Fin (2*m)) with S.card = m, P S * P Sᶜ) = 2^(4*m-1)*u := by
  classical
  let e := 2*m-1
  have he : e+1 = 2*m := by dsimp [e]; omega
  obtain ⟨b,hb,hfac⟩ := odd_factor_of_factorial m r hp
  have pieces (S : Finset (Fin (2*m))) :
      ∃ z : ℤ, S.card = m → Odd z ∧ P S = 2^e*z := by
    by_cases hS : S.card = m
    · obtain ⟨t, ht⟩ := (hP S hS).symm.dvd
      rw [hfac, ← he, pow_succ (2 : ℤ) e] at ht
      simp only [Nat.add_sub_cancel] at ht
      refine ⟨c^(2*m)*b + 2*t, fun _ => ⟨?_, ?_⟩⟩
      · exact ((hc.pow).mul hb).add_even ⟨t, by ring⟩
      · rw [← he]
        linear_combination ht
    · exact ⟨0, fun h => (hS h).elim⟩
  choose f hf using pieces
  have hcong := complement_products_mod_four m r hm hp f (fun S hS => (hf S hS).1)
  let U := univ.filter (fun S : Finset (Fin (2*m)) => S.card = m)
  have hsum : (∑ S ∈ U, P S * P Sᶜ) = (2 : ℤ)^(e+e) * ∑ S ∈ U, f S * f Sᶜ := by
    rw [mul_sum, pow_add]
    apply sum_congr rfl
    intro S hS
    have hs : S.card = m := (mem_filter.mp hS).2
    have hcS := card_compl_add_card S
    simp only [Fintype.card_fin] at hcS
    rw [(hf S hs).2, (hf Sᶜ (by omega)).2]
    ring
  obtain ⟨t,ht⟩ := hcong.symm.dvd
  change (∑ S ∈ U, f S * f Sᶜ) - 2 = 4*t at ht
  refine ⟨1+2*t, ⟨t, by ring⟩, ?_⟩
  change (∑ S ∈ U, P S * P Sᶜ) = _
  rw [hsum, show 4*m-1 = (e+e)+1 by omega, pow_succ]
  linear_combination (2 : ℤ)^(e+e)*ht

theorem valuation_of_odd_factor {z u : ℤ} {k : ℕ} (hu : Odd u) (hz : z = 2^k*u) :
    z ≠ 0 ∧ padicValNat 2 z.natAbs = k := by
  have hu0 : u ≠ 0 := by obtain ⟨t,ht⟩ := hu; omega
  have hv : padicValNat 2 u.natAbs = 0 := by
    change padicValInt 2 u = 0
    apply padicValInt.eq_zero_of_not_dvd
    obtain ⟨t,ht⟩ := hu
    omega
  rw [hz, Int.natAbs_mul, Int.natAbs_pow]
  refine ⟨mul_ne_zero (by positivity) hu0, ?_⟩
  change padicValNat 2 (2^k*u.natAbs) = k
  rw [padicValNat.mul (by positivity) (Int.natAbs_ne_zero.mpr hu0), padicValNat.prime_pow, hv,
    add_zero]

/-- Dividing out an odd row multiplier preserves the 2-adic valuation. -/
theorem odd_scalar_valuation (c z : ℤ) (hc : Odd c) :
    padicValNat 2 (c*z).natAbs = padicValNat 2 z.natAbs := by
  by_cases hz : z = 0
  · simp [hz]
  have h0 := valuation_of_odd_factor (u := c) (k := 0) (z := c) hc (by simp)
  rw [Int.natAbs_mul, padicValNat.mul (Int.natAbs_ne_zero.mpr h0.1)
    (Int.natAbs_ne_zero.mpr hz), h0.2, zero_add]

end

section

open scoped BigOperators
open Finset Matrix
open OMA.S_oeis_a397445 (krawtchouk)
open OMA.R_oeis_a397445_R1 (permanent_scale_rows)

/-- Nonvanishing and the exact valuation at every power-of-two order at least four. -/
theorem krawtchouk_power_two_nonzero_valuation (h : ℕ) (hh : 2 ≤ h) :
    (krawtchouk (2^h)).permanent ≠ 0 ∧
      padicValNat 2 (krawtchouk (2^h)).permanent.natAbs = 2^h-1 := by
  classical
  let m : ℕ := 2^(h-2)
  let r : ℕ := h-1
  have hm : 0 < m := by positivity
  have hp : 2*m = 2^r := by
    dsimp [m,r]
    conv_rhs => rw [show h-1 = (h-2)+1 by omega, pow_succ']
  have hn : 4*m = 2^(r+1) := by rw [pow_succ, ← hp]; omega
  have hn' : 4*m = 2^h := hn.trans (by rw [show r+1 = h by dsimp [r]; omega])
  have hkcast (a b : ℕ) (he : a = b) (i j : Fin a) :
      krawtchouk b (finCongr he i) (finCongr he j) = krawtchouk a i j := by
    subst b
    rfl
  have hpcast (a b : ℕ) (he : a = b) (M : Matrix (Fin b) (Fin b) ℤ) :
      (M.submatrix (finCongr he) (finCongr he)).permanent = M.permanent := by
    subst b
    rfl
  obtain ⟨f, hsum, hblock⟩ := paired_blocks_cert m
  obtain ⟨u, c, hc, hu, hcols⟩ := selected_blocks_cert r
  let e := finCongr hp
  let eN := finCongr hn
  let w (i : Fin (2*m)) : ℤ := u (e i)
  let g : ℤ := ∏ i, w i
  let P (S : Finset (Fin (2*m))) := g * f S
  have hg : Odd g := by
    apply Finset.prod_induction w Odd (fun _ _ ha hb => ha.mul hb) (by decide)
    intro i _
    dsimp [w]
    exact_mod_cast hu (e i)
  have hP (S : Finset (Fin (2*m))) (hS : S.card = m) :
      P S ≡ c^(2*m) * ((2*m).factorial : ℤ) [ZMOD (2 : ℤ)^(2*m)] := by
    let ec : {j // j ∈ S} × Fin 2 ≃ Fin (2*m) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hS, Nat.mul_comm])
    let row (i : Fin (2*m)) : Fin (4*m) := ⟨2*i.val, by have := i.isLt; omega⟩
    let col (j : Fin (2*m)) : Fin (4*m) := ((ec.symm j).1.val).castLE (by omega)
    let cols (j : Fin (2^r)) : Fin (2^(r+1)) := eN (col (e.symm j))
    let T : Matrix (Fin (2^r)) (Fin (2^r)) ℤ := Matrix.of fun i j =>
      (u i : ℤ) * krawtchouk (2^(r+1)) ⟨2*i.val, by rw [pow_succ]; have := i.isLt; omega⟩ (cols j)
    let B : Matrix (Fin (2*m)) (Fin (2*m)) ℤ := Matrix.of fun i j =>
      krawtchouk (4*m) (row i) (col j)
    have hB : f S = B.permanent := hblock S hS ec
    have hT : T.submatrix e e = Matrix.of (fun i j => w i * B i j) := by
      ext i j
      have hi : (⟨2*(e i).val, by rw [pow_succ]; have := (e i).isLt; omega⟩ : Fin (2^(r+1))) =
          eN (row i) := Fin.ext rfl
      simp only [Matrix.submatrix_apply, Matrix.of_apply, T, w, B, cols, Equiv.symm_apply_apply, hi]
      rw [hkcast _ _ hn (row i) (col j)]
    have hTB : T.permanent = P S := by
      rw [← hpcast (2*m) (2^r) hp T, hT, permanent_scale_rows, ← hB]
    rw [← hTB, hp]
    exact hcols cols
  let z : ℤ := ∑ S : Finset (Fin (2*m)) with S.card = m, f S * f Sᶜ
  have htotal : (∑ S : Finset (Fin (2*m)) with S.card = m, P S * P Sᶜ) = g^2*z := by
    dsimp only [z]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    dsimp only [P]
    ring
  obtain ⟨b, hb, hvalsum⟩ := complement_blocks_odd_factor m r hm hp c hc P hP
  rw [htotal] at hvalsum
  have hv := valuation_of_odd_factor hb hvalsum
  have hz : z ≠ 0 := fun hz => hv.1 (by simp [hz])
  have hval : padicValNat 2 z.natAbs = 4*m-1 := by
    simpa only [odd_scalar_valuation (g^2) z hg.pow] using hv.2
  have hK : (krawtchouk (4*m)).permanent = (-1 : ℤ)^m*z := hsum
  refine Eq.mp (congrArg (fun n : ℕ => (krawtchouk n).permanent ≠ 0 ∧
    padicValNat 2 (krawtchouk n).permanent.natAbs = n-1) hn') ?_
  rw [hK]
  refine ⟨mul_ne_zero (by simp) hz, ?_⟩
  rw [odd_scalar_valuation _ _ ((show Odd (-1 : ℤ) by decide).pow)]
  exact hval

end

open OMA.S_oeis_a397445 (krawtchouk)

/-- Orders congruent to four modulo eight above the base case. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n % 8 = 4 → (krawtchouk n).permanent ≠ 0

/-- Positive multiples of eight outside the power-of-two family. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → n % 8 = 0 → (¬ ∃ h : ℕ, n = 2^h) →
    (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1.H1 := by
  intro h1 h2 n hn
  by_cases hz : n = 0
  · subst n
    simp [Matrix.permanent, krawtchouk]
  by_cases hp : ∃ h : ℕ, n = 2^h
  · obtain ⟨h, rfl⟩ := hp
    have hh : 2 ≤ h := by
      by_contra! hs
      interval_cases h <;> norm_num at hn
    exact (krawtchouk_power_two_nonzero_valuation h hh).1
  by_cases he : n % 8 = 0
  · exact h2 n (by omega) he hp
  · have h4 : n ≠ 4 := fun h => hp ⟨2, by norm_num [h]⟩
    exact h1 n (by omega) (by omega)

end OMA.R_oeis_a397445_R1_H1_R1
