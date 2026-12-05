import OMAReductions.R_oeis_a046932_R2
import Mathlib

/-!
# Linearized-polynomial period equivalence for trinomials over GF(2) (OEIS A046932)

For `k ≥ 2`, `m ≥ 1`, `q = 2^m`, and `N = (q^k - 1) / (q - 1)`:
1. For any `n ≥ 2`, `X^n + X + 1` over `ZMod 2` is monic of degree `n` and coprime to `X`,
   so by pigeonhole on remainders modulo `X^n + X + 1`, its period `a n` is positive and
   satisfies `a n ∣ j ↔ (X^n + X + 1) ∣ (X^j + 1)` for all `j : ℕ`.
2. Setting `M = (q^s - 1) / (q - 1)`, substituting `X ↦ X^(q-1)` and multiplying by `X`
   shows `(X^N + X + 1) ∣ (X^M + 1) ↔ (X^(q^k) + X^q + X) ∣ (X^(q^s) + X)`.
3. Using the `q`-linearized polynomial map `lin q (∑ c_i X^i) = ∑ c_i X^(q^i)` over `ZMod 2`,
   which satisfies `lin q (f * g) = (lin q f).comp (lin q g)`, `X ∣ lin q f`, and degree
   control, we get `(X^(q^k) + X^q + X) ∣ (X^(q^s) + X) ↔ (X^k + X + 1) ∣ (X^s + 1)`.
Combining (1)-(3) yields `a N ∣ (q^s - 1) / (q - 1) ↔ a k ∣ s`.
-/

open Polynomial OMA.S_oeis_a046932

private lemma char2_sub_eq_add (f g : (ZMod 2)[X]) : f - g = f + g := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
  have hneg : -g = g := by
    have : g + g = 0 := by rw [← two_mul, h2, zero_mul]
    exact eq_neg_of_add_eq_zero_left this |>.symm
  rw [sub_eq_add_neg, hneg]

private lemma trinom_monic {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + X + 1 : (ZMod 2)[X]).Monic := by
  have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
      calc (X + 1 : (ZMod 2)[X]).natDegree
          ≤ max (X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
        _ = 1 := by simp
    omega
  rw [add_assoc]
  exact (monic_X_pow n).add_of_left (degree_lt_degree hlt)

private lemma trinom_natDegree {n : ℕ} (hn : 2 ≤ n) :
    (X ^ n + X + 1 : (ZMod 2)[X]).natDegree = n := by
  have hlt : (X + 1 : (ZMod 2)[X]).natDegree < (X ^ n : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 := by
      calc (X + 1 : (ZMod 2)[X]).natDegree
          ≤ max (X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
        _ = 1 := by simp
    omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

private lemma trinom_period_spec {n : ℕ} (hn : 2 ≤ n) :
    0 < a n ∧ ∀ j : ℕ, a n ∣ j ↔ (X ^ n + X + 1 : (ZMod 2)[X]) ∣ X ^ j + 1 := by
  let f : (ZMod 2)[X] := X ^ n + X + 1
  have hmon : f.Monic := trinom_monic hn
  have hdeg : f.natDegree = n := trinom_natDegree hn
  have hcopX : IsCoprime f X := by
    refine ⟨1, -(X ^ (n - 1) + 1), ?_⟩
    have hpow : X ^ (n - 1) * X = (X : (ZMod 2)[X]) ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    dsimp [f]
    linear_combination -hpow
  have hex : ∃ m : ℕ, 0 < m ∧ f ∣ X ^ m + 1 := by
    let phi : ℕ → (Fin n → ZMod 2) := fun j i => (X ^ j %ₘ f).coeff i.val
    obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite phi
    have hf_ne1 : f ≠ 1 := by
      intro h1; rw [h1, natDegree_one] at hdeg; omega
    have hrem : X ^ i %ₘ f = X ^ j %ₘ f := by
      ext d
      by_cases hd : d < n
      · exact congrFun heq ⟨d, hd⟩
      · have h1 : (X ^ i %ₘ f).coeff d = 0 := by
          have hlt : (X ^ i %ₘ f).natDegree < d := by
            have h := natDegree_modByMonic_lt (X ^ i : (ZMod 2)[X]) hmon hf_ne1
            omega
          exact coeff_eq_zero_of_natDegree_lt hlt
        have h2 : (X ^ j %ₘ f).coeff d = 0 := by
          have hlt : (X ^ j %ₘ f).natDegree < d := by
            have h := natDegree_modByMonic_lt (X ^ j : (ZMod 2)[X]) hmon hf_ne1
            omega
          exact coeff_eq_zero_of_natDegree_lt hlt
        rw [h1, h2]
    have hsub_dvd : ∀ u v : ℕ, u < v → X ^ u %ₘ f = X ^ v %ₘ f → f ∣ X ^ (v - u) + 1 := by
      intro u v huv hrem_uv
      have hdvd_diff : f ∣ X ^ v - X ^ u := by
        have hdiv_v := modByMonic_add_div (X ^ v : (ZMod 2)[X]) f
        have hdiv_u := modByMonic_add_div (X ^ u : (ZMod 2)[X]) f
        refine ⟨(X ^ v /ₘ f) - (X ^ u /ₘ f), ?_⟩
        linear_combination -hdiv_v + hdiv_u - hrem_uv
      have hfac : (X ^ v - X ^ u : (ZMod 2)[X]) = X ^ u * (X ^ (v - u) + 1) := by
        rw [char2_sub_eq_add, mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' huv.le]
      rw [hfac] at hdvd_diff
      have hcopU : IsCoprime f (X ^ u) := hcopX.pow_right
      exact hcopU.dvd_of_dvd_mul_left hdvd_diff
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j - i, by omega, hsub_dvd i j hlt hrem⟩
    · exact ⟨i - j, by omega, hsub_dvd j i hgt hrem.symm⟩
  have hmem : a n ∈ {m : ℕ | 0 < m ∧ f ∣ X ^ m + 1} := Nat.sInf_mem hex
  have hpos : 0 < a n := hmem.1
  have hdvd_a : f ∣ X ^ a n + 1 := hmem.2
  refine ⟨hpos, fun j => ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    have h1 : (X ^ a n - 1 : (ZMod 2)[X]) ∣ (X ^ a n) ^ t - 1 ^ t := sub_dvd_pow_sub_pow _ _ t
    rw [one_pow, ← pow_mul, char2_sub_eq_add, char2_sub_eq_add] at h1
    exact hdvd_a.trans h1
  · intro hj
    let r := j % a n
    let q := j / a n
    have hj_eq : j = a n * q + r := (Nat.div_add_mod j (a n)).symm
    have hq_dvd : f ∣ X ^ (a n * q) + 1 := by
      have h1 : (X ^ a n - 1 : (ZMod 2)[X]) ∣ (X ^ a n) ^ q - 1 ^ q := sub_dvd_pow_sub_pow _ _ q
      rw [one_pow, ← pow_mul, char2_sub_eq_add, char2_sub_eq_add] at h1
      exact hdvd_a.trans h1
    have hr_dvd : f ∣ X ^ r + 1 := by
      have hid : (X ^ r + 1 : (ZMod 2)[X]) = (X ^ j + 1) - X ^ r * (X ^ (a n * q) + 1) := by
        rw [char2_sub_eq_add, mul_add, mul_one, ← pow_add, add_comm r (a n * q), ← hj_eq]
        have h2 : (X ^ j + X ^ j : (ZMod 2)[X]) = 0 := by
          rw [← char2_sub_eq_add, sub_self]
        linear_combination -h2
      rw [hid]
      exact dvd_sub hj (dvd_mul_of_dvd_right hq_dvd _)
    have hr_lt : r < a n := Nat.mod_lt j hpos
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hle : a n ≤ r := Nat.sInf_le ⟨Nat.pos_of_ne_zero hr_ne, hr_dvd⟩
      omega
    exact Nat.dvd_of_mod_eq_zero hr0

private lemma add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (k : ℕ) (x y : R) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, add_pow_char]

private noncomputable def lin (q : ℕ) (p : (ZMod 2)[X]) : (ZMod 2)[X] :=
  p.sum fun i c => C c * X ^ (q ^ i)

private lemma lin_zero (q : ℕ) : lin q 0 = 0 := by
  simp [lin]

private lemma lin_add (q : ℕ) (p₁ p₂ : (ZMod 2)[X]) :
    lin q (p₁ + p₂) = lin q p₁ + lin q p₂ := by
  dsimp [lin, Polynomial.sum]
  have hsub1 : p₁.support ⊆ p₁.support ∪ p₂.support := Finset.subset_union_left
  have hsub2 : p₂.support ⊆ p₁.support ∪ p₂.support := Finset.subset_union_right
  have hsub12 : (p₁ + p₂).support ⊆ p₁.support ∪ p₂.support := support_add
  rw [Finset.sum_subset hsub12 (fun i _ hi => by simp [notMem_support_iff.mp hi]),
      Finset.sum_subset hsub1 (fun i _ hi => by simp [notMem_support_iff.mp hi]),
      Finset.sum_subset hsub2 (fun i _ hi => by simp [notMem_support_iff.mp hi]),
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_add, map_add, add_mul]

private lemma lin_monomial (q i : ℕ) (c : ZMod 2) :
    lin q (monomial i c) = C c * X ^ (q ^ i) := by
  by_cases hc : c = 0
  · subst hc; simp [lin]
  · simp [lin, Polynomial.sum, support_monomial, hc]

private lemma lin_X_pow (q i : ℕ) : lin q (X ^ i) = X ^ (q ^ i) := by
  rw [X_pow_eq_monomial, lin_monomial, map_one, one_mul]

private lemma lin_X_pow_mul (m i : ℕ) (p : (ZMod 2)[X]) :
    lin (2 ^ m) (X ^ i * p) = (lin (2 ^ m) p) ^ ((2 ^ m) ^ i) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [mul_add, lin_add, lin_add, ih₁, ih₂, ← pow_mul, add_pow_two_pow, pow_mul]
  | monomial j c =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, lin_monomial, lin_monomial, mul_pow,
      ← pow_mul (X : (ZMod 2)[X]), ← pow_add, add_comm j i]
    have hexp : (2 ^ m) ^ i ≠ 0 := by positivity
    by_cases hc : c = 0
    · subst hc; rw [map_zero, zero_mul, zero_pow hexp, zero_mul]
    · have hc1 : c = 1 := by
        fin_cases c
        · exact absurd rfl hc
        · rfl
      subst hc1; rw [map_one, one_mul, one_pow, one_mul]

private lemma lin_mul (m : ℕ) (p₁ p₂ : (ZMod 2)[X]) :
    lin (2 ^ m) (p₁ * p₂) = (lin (2 ^ m) p₁).comp (lin (2 ^ m) p₂) := by
  induction p₁ using Polynomial.induction_on' with
  | add a b iha ihb =>
    rw [add_mul, lin_add, lin_add, add_comp, iha, ihb]
  | monomial i c =>
    by_cases hc : c = 0
    · subst hc; rw [monomial_zero_right, zero_mul, lin_zero, zero_comp]
    · have hc1 : c = 1 := by
        fin_cases c
        · exact absurd rfl hc
        · rfl
      subst hc1
      rw [show (monomial i (1 : ZMod 2)) = X ^ i from (X_pow_eq_monomial i).symm,
        lin_X_pow, X_pow_comp, lin_X_pow_mul]

private lemma X_dvd_lin (q : ℕ) (hq : 1 ≤ q) (p : (ZMod 2)[X]) : X ∣ lin q p := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  induction p using Polynomial.induction_on' with
  | add a b iha ihb => rw [lin_add, eval_add, iha, ihb, add_zero]
  | monomial i c =>
    rw [lin_monomial, eval_mul, eval_pow, eval_X, zero_pow (pow_pos (by omega : 0 < q) i).ne',
      mul_zero]

private lemma dvd_comp_lin (q : ℕ) (hq : 1 ≤ q) (p g : (ZMod 2)[X]) :
    g ∣ (lin q p).comp g := by
  obtain ⟨h, hh⟩ := X_dvd_lin q hq p
  refine ⟨h.comp g, ?_⟩
  rw [hh, mul_comp, X_comp]

private lemma lin_coeff_pow (q : ℕ) (hq : 2 ≤ q) (p : (ZMod 2)[X]) (i : ℕ) :
    (lin q p).coeff (q ^ i) = p.coeff i := by
  dsimp [lin, Polynomial.sum]
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ p.support, (C (p.coeff j) * X ^ (q ^ j)).coeff (q ^ i) =
      if j = i then p.coeff i else 0 := by
    intro j _
    rw [coeff_C_mul_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · have hpow_ne : q ^ i ≠ q ^ j := by
        intro heq
        exact hji ((Nat.pow_right_injective (by omega : 2 ≤ q) heq).symm)
      simp [hji, hpow_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hi : i ∈ p.support
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    exact (notMem_support_iff.mp hi).symm

private lemma lin_eq_zero_iff (q : ℕ) (hq : 2 ≤ q) (p : (ZMod 2)[X]) :
    lin q p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext i
    rw [← lin_coeff_pow q hq p i, h, coeff_zero, coeff_zero]
  · rintro rfl
    exact lin_zero q

private lemma natDegree_lin_lt (q k : ℕ) (hq : 2 ≤ q) (p : (ZMod 2)[X])
    (hp : p = 0 ∨ p.natDegree < k) : (lin q p).natDegree < q ^ k := by
  rcases hp with rfl | hdeg
  · rw [lin_zero, natDegree_zero]
    exact pow_pos (by omega) k
  · dsimp [lin, Polynomial.sum]
    have hle : ∀ s : Finset ℕ, (∀ i ∈ s, i < k) →
        (∑ i ∈ s, C (p.coeff i) * X ^ (q ^ i)).natDegree < q ^ k := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp [pow_pos (by omega : 0 < q)]
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        refine (natDegree_add_le _ _).trans_lt
          (max_lt ?_ (ih fun i hi => hs i (Finset.mem_insert_of_mem hi)))
        have hak : a < k := hs a (Finset.mem_insert_self a s)
        calc (C (p.coeff a) * X ^ (q ^ a)).natDegree
            ≤ (C (p.coeff a)).natDegree + (X ^ (q ^ a)).natDegree := natDegree_mul_le
          _ = q ^ a := by simp
          _ < q ^ k := Nat.pow_lt_pow_right (by omega) hak
    exact hle p.support fun i hi => (le_natDegree_of_mem_supp i hi).trans_lt hdeg

private lemma coeff_comp_X_pow (p : (ZMod 2)[X]) {d : ℕ} (hd : 0 < d) (i : ℕ) :
    (p.comp (X ^ d)).coeff (i * d) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add a b iha ihb => rw [add_comp, coeff_add, coeff_add, iha, ihb]
  | monomial j c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_comm d j,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : i * d ≠ j * d := fun h => hji (Nat.eq_of_mul_eq_mul_right hd h).symm
      simp [hne, Ne.symm hji]

theorem OMA.solution : OMA.R_oeis_a046932_R2.H1 := by
  intro k m hk hm
  let q := 2 ^ m
  let N := (q ^ k - 1) / (q - 1)
  have hq2 : 2 ≤ q := by
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    simpa [q] using this
  have hN_eq : N * (q - 1) + 1 = q ^ k := by
    have hdvd : q - 1 ∣ q ^ k - 1 := Nat.sub_one_dvd_pow_sub_one q k
    have hpos : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
    dsimp [N]
    rw [Nat.div_mul_cancel hdvd]
    omega
  have hN2 : 2 ≤ N := by
    have hq2_le : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk
    have h1 : 2 * (q - 1) + 1 = 2 * q - 1 := by omega
    have h2 : 2 * q ≤ q ^ 2 := by nlinarith
    have h3 : 2 * (q - 1) < N * (q - 1) := by omega
    have h4 : 2 < N := Nat.lt_of_mul_lt_mul_right h3
    omega
  obtain ⟨hak_pos, hak_iff⟩ := trinom_period_spec hk
  obtain ⟨_, haN_iff⟩ := trinom_period_spec hN2
  refine ⟨hak_pos, fun s => ?_⟩
  let M := (q ^ s - 1) / (q - 1)
  rw [haN_iff M, hak_iff s]
  have hM_eq : M * (q - 1) + 1 = q ^ s := by
    have hdvd : q - 1 ∣ q ^ s - 1 := Nat.sub_one_dvd_pow_sub_one q s
    have hpos : 1 ≤ q ^ s := Nat.one_le_pow s q (by omega)
    dsimp [M]
    rw [Nat.div_mul_cancel hdvd]
    omega
  let fk : (ZMod 2)[X] := X ^ k + X + 1
  let fN : (ZMod 2)[X] := X ^ N + X + 1
  let gk : (ZMod 2)[X] := X ^ (q ^ k) + X ^ q + X
  let gs : (ZMod 2)[X] := X ^ (q ^ s) + X
  have hlin_fk : lin q fk = gk := by
    dsimp [fk, gk]
    rw [lin_add, lin_add, lin_X_pow, show (X : (ZMod 2)[X]) = X ^ 1 by simp, lin_X_pow,
      show (1 : (ZMod 2)[X]) = X ^ 0 by simp, lin_X_pow]
    simp
  have hlin_s : lin q (X ^ s + 1) = gs := by
    dsimp [gs]
    rw [lin_add, lin_X_pow, show (1 : (ZMod 2)[X]) = X ^ 0 by simp, lin_X_pow]
    simp
  have hcomp_N : X * fN.comp (X ^ (q - 1)) = gk := by
    dsimp [fN, gk]
    simp only [add_comp, pow_comp, X_comp, one_comp, mul_add, mul_one, ← pow_mul]
    rw [show (q - 1) * N = N * (q - 1) by ring, ← pow_succ', hN_eq,
      show (X : (ZMod 2)[X]) * X ^ (q - 1) = X ^ q by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]]
  have hcomp_M : X * (X ^ M + 1 : (ZMod 2)[X]).comp (X ^ (q - 1)) = gs := by
    dsimp [gs]
    simp only [add_comp, pow_comp, X_comp, one_comp, mul_add, mul_one, ← pow_mul]
    rw [show (q - 1) * M = M * (q - 1) by ring, ← pow_succ', hM_eq]
  have hgk_deg : gk.natDegree = q ^ k := by
    have hq_lt : q < q ^ k := by
      calc q = q ^ 1 := (pow_one q).symm
        _ < q ^ k := Nat.pow_lt_pow_right (by omega) hk
    have hlt : (X ^ q + X : (ZMod 2)[X]).natDegree < (X ^ (q ^ k) : (ZMod 2)[X]).natDegree := by
      rw [natDegree_X_pow]
      have h1 : (X ^ q + X : (ZMod 2)[X]).natDegree ≤ q := by
        calc (X ^ q + X : (ZMod 2)[X]).natDegree
            ≤ max (X ^ q : (ZMod 2)[X]).natDegree (X : (ZMod 2)[X]).natDegree := natDegree_add_le _ _
          _ = max q 1 := by simp
          _ = q := max_eq_left (by omega)
      omega
    dsimp [gk]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have h1 : fN ∣ X ^ M + 1 ↔ gk ∣ gs := by
    constructor
    · rintro ⟨Q, hQ⟩
      refine ⟨Q.comp (X ^ (q - 1)), ?_⟩
      rw [← hcomp_M, hQ, mul_comp, ← mul_assoc, hcomp_N]
    · intro hdvd
      have hmonN : fN.Monic := trinom_monic hN2
      have hdegN : fN.natDegree = N := trinom_natDegree hN2
      have hfN_ne1 : fN ≠ 1 := by intro h1; rw [h1, natDegree_one] at hdegN; omega
      let R := (X ^ M + 1 : (ZMod 2)[X]) %ₘ fN
      let Q := (X ^ M + 1 : (ZMod 2)[X]) /ₘ fN
      have hdiv := modByMonic_add_div (X ^ M + 1 : (ZMod 2)[X]) fN
      have hR_dvd : gk ∣ X * R.comp (X ^ (q - 1)) := by
        have hcomp_div : gs = X * R.comp (X ^ (q - 1)) + gk * Q.comp (X ^ (q - 1)) := by
          rw [← hcomp_M, ← hdiv, add_comp, mul_comp, mul_add, ← mul_assoc, hcomp_N]
        have : X * R.comp (X ^ (q - 1)) = gs - gk * Q.comp (X ^ (q - 1)) := by
          linear_combination -hcomp_div
        rw [this]
        exact dvd_sub hdvd (dvd_mul_right _ _)
      have hR_zero : R = 0 := by
        by_contra hR_ne
        have hR_deg : R.natDegree < N := by
          have := natDegree_modByMonic_lt (X ^ M + 1 : (ZMod 2)[X]) hmonN hfN_ne1
          rwa [hdegN] at this
        have hRc_ne : R.comp (X ^ (q - 1)) ≠ 0 := by
          intro hz
          apply hR_ne
          ext i
          rw [← coeff_comp_X_pow R (by omega : 0 < q - 1) i, hz, coeff_zero, coeff_zero]
        have hXR_ne : X * R.comp (X ^ (q - 1)) ≠ 0 := mul_ne_zero X_ne_zero hRc_ne
        have hdeg_lt : (X * R.comp (X ^ (q - 1))).natDegree < gk.natDegree := by
          rw [natDegree_mul X_ne_zero hRc_ne, natDegree_X, natDegree_comp, natDegree_X_pow, hgk_deg]
          have hmul_le : R.natDegree * (q - 1) ≤ (N - 1) * (q - 1) :=
            Nat.mul_le_mul_right (q - 1) (by omega)
          have hsub : (N - 1) * (q - 1) + (q - 1) = N * (q - 1) := by
            calc (N - 1) * (q - 1) + (q - 1)
                = (N - 1 + 1) * (q - 1) := by ring
              _ = N * (q - 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
          omega
        exact (not_le_of_gt hdeg_lt) (natDegree_le_of_dvd hR_dvd hXR_ne)
      rw [show (X ^ M + 1 : (ZMod 2)[X]) %ₘ fN = 0 from hR_zero, zero_add] at hdiv
      exact ⟨Q, hdiv.symm⟩
  have h2 : gk ∣ gs ↔ fk ∣ X ^ s + 1 := by
    constructor
    · intro hdvd
      have hmonk : fk.Monic := trinom_monic hk
      have hdegk : fk.natDegree = k := trinom_natDegree hk
      have hfk_ne1 : fk ≠ 1 := by intro h1; rw [h1, natDegree_one] at hdegk; omega
      let R := (X ^ s + 1 : (ZMod 2)[X]) %ₘ fk
      let Q := (X ^ s + 1 : (ZMod 2)[X]) /ₘ fk
      have hdiv := modByMonic_add_div (X ^ s + 1 : (ZMod 2)[X]) fk
      have hlin_div : gs = lin q R + (lin q Q).comp gk := by
        rw [← hlin_s, ← hdiv, lin_add, mul_comm fk Q, lin_mul m Q fk, hlin_fk]
      have hlinR_dvd : gk ∣ lin q R := by
        have : lin q R = gs - (lin q Q).comp gk := by linear_combination -hlin_div
        rw [this]
        exact dvd_sub hdvd (dvd_comp_lin q (by omega) Q gk)
      have hR_zero : R = 0 := by
        by_contra hR_ne
        have hlinR_ne : lin q R ≠ 0 := by
          intro hz
          exact hR_ne ((lin_eq_zero_iff q hq2 R).mp hz)
        have hR_deg : R.natDegree < k := by
          have := natDegree_modByMonic_lt (X ^ s + 1 : (ZMod 2)[X]) hmonk hfk_ne1
          rwa [hdegk] at this
        have hdeg_lt : (lin q R).natDegree < gk.natDegree := by
          rw [hgk_deg]
          exact natDegree_lin_lt q k hq2 R (Or.inr hR_deg)
        exact (not_le_of_gt hdeg_lt) (natDegree_le_of_dvd hlinR_dvd hlinR_ne)
      rw [show (X ^ s + 1 : (ZMod 2)[X]) %ₘ fk = 0 from hR_zero, zero_add] at hdiv
      exact ⟨Q, hdiv.symm⟩
    · rintro ⟨Q, hQ⟩
      rw [← hlin_s, hQ, mul_comm fk Q, lin_mul m Q fk, hlin_fk]
      exact dvd_comp_lin q (by omega) Q gk
  exact h1.trans h2
