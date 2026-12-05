import OMAStatements.S_arxiv_1810_07219

open Finset MvPolynomial OMA.S_arxiv_1810_07219

private noncomputable def L {n : ℕ} (j : Fin n) : MvPolynomial (Fin n) ℤ := ∑ k ∈ univ.filter (· ≠ j), X k
private noncomputable def P {n : ℕ} (y : Fin n → ℕ) : MvPolynomial (Fin n) ℤ := ∏ j, L j ^ y j
private noncomputable def Rh {n : ℕ} (i m : Fin n) : MvPolynomial (Fin n) ℤ := ∑ k ∈ univ.filter (fun k => k ≠ i ∧ k ≠ m), X k
private def NN {n : ℕ} (Q : MvPolynomial (Fin n) ℤ) := ∀ μ, 0 ≤ coeff μ Q
private def G {n : ℕ} (i m : Fin n) (Q : MvPolynomial (Fin n) ℤ) := rename (Equiv.swap i m) Q = -Q ∧ ∀ μ : Fin n →₀ ℕ, μ i < μ m → 0 ≤ coeff μ Q
private def F {n : ℕ} (i m : Fin n) (Q : MvPolynomial (Fin n) ℤ) := ∀ μ : Fin n →₀ ℕ, μ i ≤ μ m → 0 ≤ coeff μ Q
private def GM {n : ℕ} (i m : Fin n) (K : MvPolynomial (Fin n) ℤ) := ∀ Q, G i m Q → G i m (Q * K)
private def FM {n : ℕ} (i m : Fin n) (K : MvPolynomial (Fin n) ℤ) := ∀ Q, F i m Q → F i m (Q * K)

private lemma hA {n : ℕ} (y : Fin n → ℕ) : (A y : ℤ) = coeff (Finsupp.equivFunOnFinite.symm y) (P y) := by
  classical
  have h1 : P y = ∏ p : (Σ j : Fin n, Fin (y j)), ∑ k ∈ univ.filter (· ≠ p.1), (X k : MvPolynomial (Fin n) ℤ) := by
    unfold P L; rw [Fintype.prod_sigma]; exact prod_congr rfl fun j _ => by simp
  rw [h1, prod_univ_sum, coeff_sum]
  simp_rw [show ∀ w : (Σ j : Fin n, Fin (y j)) → Fin n,
      (∏ p, (X (w p) : MvPolynomial (Fin n) ℤ)) = monomial (∑ p, Finsupp.single (w p) 1) 1 from fun _ => (monomial_sum_one _ _).symm,
    coeff_monomial, sum_boole]
  unfold A; congr 2; ext w
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, DFunLike.ext_iff]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  have hc : (∑ p, Finsupp.single (w p) 1 : Fin n →₀ ℕ) k = (univ.filter fun p => w p = k).card := by
    rw [Finsupp.finsetSum_apply, card_filter]; exact sum_congr rfl fun _ _ => Finsupp.single_apply
  rw [hc]; simp

private lemma hLi {n : ℕ} {i m : Fin n} (him : i ≠ m) : L i = X m + Rh i m := by
  unfold L Rh; rw [← add_sum_erase _ _ (a := m) (by simp [him.symm])]; congr 2; ext k; simp; tauto

private lemma hLm {n : ℕ} {i m : Fin n} (him : i ≠ m) : L m = X i + Rh i m := by
  unfold L Rh; rw [← add_sum_erase _ _ (a := i) (by simp [him])]; congr 2; ext k; simp

private lemma gdiag {n : ℕ} {i m : Fin n} {Q : MvPolynomial (Fin n) ℤ} (h : rename (Equiv.swap i m) Q = -Q)
    (μ : Fin n →₀ ℕ) (e : μ i = μ m) : coeff μ Q = 0 := by
  have h1 := coeff_rename_mapDomain (Equiv.swap i m) (Equiv.swap i m).injective Q μ
  have h2 : Finsupp.mapDomain (Equiv.swap i m) μ = μ := by
    ext k; rw [Finsupp.mapDomain_equiv_apply, Equiv.symm_swap]
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left]; exact e.symm
    · by_cases hkm : k = m
      · subst hkm; rw [Equiv.swap_apply_right]; exact e
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkm]
  rw [h2, h, coeff_neg] at h1; linarith

private lemma hfine {n : ℕ} {i m : Fin n} (him : i ≠ m) (x : Fin n → ℕ) (hx : x i ≤ x m) :
    F i m ((X m - X i) * P x) := by
  classical
  have ga {a b} (ha : G i m a) (hb : G i m b) : G i m (a + b) :=
    ⟨by rw [map_add, ha.1, hb.1]; ring, fun μ h => by rw [coeff_add]; exact add_nonneg (ha.2 μ h) (hb.2 μ h)⟩
  have gX {k} (hi : k ≠ i) (hm' : k ≠ m) {Q} (h : G i m Q) : G i m (Q * X k) :=
    ⟨by rw [map_mul, h.1, rename_X, Equiv.swap_apply_of_ne_of_ne hi hm']; ring, fun μ hμ => by
      rw [coeff_mul_X']; split_ifs with s
      · exact h.2 _ (by simpa [Finsupp.single_apply, hi, hm'] using hμ)
      · rfl⟩
  have gP {Q} (h : G i m Q) : G i m (Q * (X i * X m)) :=
    ⟨by rw [map_mul, map_mul, h.1, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring, fun μ hμ => by
      rw [← mul_assoc, coeff_mul_X']; split_ifs with s
      · rw [coeff_mul_X']; split_ifs with s'
        · rw [Finsupp.mem_support_iff] at s s'
          refine h.2 _ ?_; simp [him, Ne.symm him] at s' ⊢; omega
        · rfl
      · rfl⟩
  have gS {Q} (h : G i m Q) : G i m (Q * (X i + X m)) :=
    ⟨by rw [map_mul, map_add, h.1, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring, fun μ hμ => by
      rw [mul_add, coeff_add, coeff_mul_X', coeff_mul_X']
      refine add_nonneg ?_ ?_
      · split_ifs with s
        · rw [Finsupp.mem_support_iff] at s; refine h.2 _ ?_; simp [Ne.symm him]; omega
        · rfl
      · split_ifs with s
        · rcases Nat.lt_or_ge (μ i) (μ m - 1) with h1 | h1
          · refine h.2 _ ?_; simp [him]; exact h1
          · rw [gdiag h.1]; simp [him]; omega
        · rfl⟩
  have gma {a b} (ha : GM i m a) (hb : GM i m b) : GM i m (a + b) := fun Q h => by rw [mul_add]; exact ga (ha Q h) (hb Q h)
  have gmm {a b} (ha : GM i m a) (hb : GM i m b) : GM i m (a * b) := fun Q h => by rw [← mul_assoc]; exact hb _ (ha Q h)
  have gm0 : GM i m 0 := fun _ _ => by rw [mul_zero]; exact ⟨by simp, fun _ _ => by simp⟩
  have gm1 : GM i m 1 := fun _ h => by rwa [mul_one]
  have gms (s : Finset (Fin n)) (h : ∀ k ∈ s, GM i m (X k)) : GM i m (∑ k ∈ s, X k) :=
    sum_induction _ (GM i m) (fun _ _ => gma) gm0 h
  have gmp {a} (ha : GM i m a) (e : ℕ) : GM i m (a ^ e) := by induction e with | zero => exact gm1 | succ _ ih => rw [pow_succ]; exact gmm ih ha
  have gmR : GM i m (Rh i m) := by unfold Rh; exact gms _ fun k hk => let ⟨h1, h2⟩ := (mem_filter.1 hk).2; fun _ => gX h1 h2
  have gmLM : GM i m (L i * L m) := by
    rw [hLi him, hLm him, show (X m + Rh i m) * (X i + Rh i m) = X i * X m + Rh i m * (X i + X m) + Rh i m * Rh i m by ring]
    exact gma (gma (fun _ => gP) (gmm gmR fun _ => gS)) (gmm gmR gmR)
  have gmLj {j} (hji : j ≠ i) (hjm : j ≠ m) : GM i m (L j) := by
    have e : L j = (X i + X m) + ∑ k ∈ univ.filter (fun k => k ≠ j ∧ k ≠ i ∧ k ≠ m), X k := by
      unfold L
      rw [← add_sum_erase _ _ (a := i) (by simp [hji.symm]), ← add_sum_erase _ _ (a := m) (by simp [hjm.symm, him.symm]), ← add_assoc]
      congr 2; ext k; simp; tauto
    rw [e]; exact gma (fun _ => gS) (gms _ fun k hk => let ⟨_, h1, h2⟩ := (mem_filter.1 hk).2; fun _ => gX h1 h2)
  have gbase : G i m (X m - X i) :=
    ⟨by rw [map_sub, rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring, fun μ hμ => by
      have h1 : Finsupp.single i 1 ≠ μ := fun e => by rw [← e] at hμ; simp [him] at hμ
      rw [coeff_sub, coeff_X, coeff_X, if_neg h1]; split_ifs <;> norm_num⟩
  have hgood : G i m ((X m - X i) * ((L i * L m) ^ x i * ∏ j ∈ univ.filter (fun j => j ≠ i ∧ j ≠ m), L j ^ x j)) :=
    gmm (gmp gmLM _) (prod_induction (fun j => L j ^ x j) (GM i m) (fun _ _ => gmm) gm1 fun j hj =>
      let ⟨h1, h2⟩ := (mem_filter.1 hj).2; gmp (gmLj h1 h2) _) _ gbase
  have hps : P x = (L i * L m) ^ x i * (∏ j ∈ univ.filter (fun j => j ≠ i ∧ j ≠ m), L j ^ x j) * L m ^ (x m - x i) := by
    unfold P
    have hu : (univ : Finset (Fin n)) = insert i (insert m (univ.filter fun j => j ≠ i ∧ j ≠ m)) := by ext j; simp; tauto
    conv_lhs => rw [hu, prod_insert (by simp [him]), prod_insert (by simp), show x m = x i + (x m - x i) by omega, pow_add]
    rw [mul_pow]; ring
  rw [hps, show (X m - X i) * ((L i * L m) ^ x i * (∏ j ∈ univ.filter (fun j => j ≠ i ∧ j ≠ m), L j ^ x j) * L m ^ (x m - x i)) =
    ((X m - X i) * ((L i * L m) ^ x i * ∏ j ∈ univ.filter (fun j => j ≠ i ∧ j ≠ m), L j ^ x j)) * L m ^ (x m - x i) by ring]
  have fma {a b} (ha : FM i m a) (hb : FM i m b) : FM i m (a + b) := fun Q h μ hμ => by
    rw [mul_add, coeff_add]; exact add_nonneg (ha Q h μ hμ) (hb Q h μ hμ)
  have fmL : FM i m (L m) := by
    rw [hLm him]; unfold Rh
    refine fma (fun Q hQ μ hμ => by
      rw [coeff_mul_X']; split_ifs
      · refine hQ _ ?_; simp [Ne.symm him]; omega
      · rfl) (sum_induction (fun k : Fin n => (X k : MvPolynomial (Fin n) ℤ)) (FM i m) (fun _ _ => fma) (fun _ _ _ _ => by simp) fun k hk Q hQ μ hμ => by
      have ⟨h1, h2⟩ := (mem_filter.1 hk).2
      rw [coeff_mul_X']; split_ifs
      · exact hQ _ (by simpa [Finsupp.single_apply, h1, h2] using hμ)
      · rfl)
  have fmp : ∀ e, FM i m (L m ^ e) := fun e => by
    induction e with
    | zero => intro Q h; simpa using h
    | succ _ ih => intro Q h; rw [pow_succ, ← mul_assoc]; exact fmL _ (ih Q h)
  exact fmp _ _ (fun μ hμ => (lt_or_eq_of_le hμ).elim (hgood.2 μ) fun e => by rw [gdiag hgood.1 μ e])

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_07219.main := by
  classical
  intro n x i ⟨m, hm⟩
  have him : i ≠ m := fun e => by subst e; exact lt_irrefl _ hm
  have hPu : P (Function.update x i (x i + 1)) = P x * L i := by
    unfold P
    have h (j) : L j ^ Function.update x i (x i + 1) j = L j ^ x j * if j = i then L i else 1 := by
      by_cases e : j = i <;> simp [e, pow_succ]
    simp_rw [h, prod_mul_distrib]; simp
  have hFu : (Finsupp.equivFunOnFinite.symm (Function.update x i (x i + 1)) : Fin n →₀ ℕ) =
      Finsupp.equivFunOnFinite.symm x + Finsupp.single i 1 := by
    ext k; by_cases e : k = i <;> simp [e]
  have nX (k : Fin n) : NN (X k) := fun μ => by rw [coeff_X]; split_ifs <;> norm_num
  have n1 : NN (1 : MvPolynomial (Fin n) ℤ) := fun μ => by rw [coeff_one]; split_ifs <;> norm_num
  have na {a b : MvPolynomial (Fin n) ℤ} (ha : NN a) (hb : NN b) : NN (a + b) := fun μ => by rw [coeff_add]; exact add_nonneg (ha μ) (hb μ)
  have nm {a b : MvPolynomial (Fin n) ℤ} (ha : NN a) (hb : NN b) : NN (a * b) := fun μ => by rw [coeff_mul]; exact sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)
  have ns (s : Finset (Fin n)) (h : ∀ k ∈ s, NN (X k)) : NN (∑ k ∈ s, X k) :=
    sum_induction _ NN (fun _ _ => na) (fun _ => by simp) h
  have np {a : MvPolynomial (Fin n) ℤ} (ha : NN a) (e : ℕ) : NN (a ^ e) := by induction e with | zero => exact n1 | succ _ ih => rw [pow_succ]; exact nm ih ha
  have nL (j : Fin n) : NN (L j) := by unfold L; exact ns _ fun k _ => nX k
  have nP : NN (P x) := by unfold P; exact prod_induction (fun j => L j ^ x j) NN (fun _ _ => nm) n1 fun j _ => np (nL j) _
  have nR : NN (Rh i m) := by unfold Rh; exact ns _ fun k _ => nX k
  have ha1 := hA x; have ha2 := hA (Function.update x i (x i + 1))
  rw [hPu, hFu, hLi him, mul_add, coeff_add] at ha2
  set μ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm x + Finsupp.single i 1
  have h2 : 0 ≤ coeff μ (P x * Rh i m) := nm nP nR μ
  have h3 : 0 ≤ coeff μ ((X m - X i) * P x) := hfine him x hm.le μ (by simp [μ, Ne.symm him]; omega)
  rw [sub_mul, coeff_sub, mul_comm (X m), mul_comm (X i)] at h3
  have h4 : coeff μ (P x * X i) = coeff (Finsupp.equivFunOnFinite.symm x) (P x) := coeff_mul_X _ _ _
  exact_mod_cast show (A x : ℤ) ≤ A (Function.update x i (x i + 1)) by linarith
