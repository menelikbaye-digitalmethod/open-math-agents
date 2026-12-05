import OMAStatements.S_oeis_a072888

-- Reduction oeis-a072888.R1 of A072888: Sum of the coefficients of the Schur function expansion
-- of the square of the Vandermonde determinant in n variables.
-- Credit: @eoin-or

namespace OMA.R_oeis_a072888_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let cube := OMA.S_oeis_a072888.vandermonde n ^ 3
    ∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
        ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0) ∧
        ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1)),
      MvPolynomial.coeff e cube = 0

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
    let cube := OMA.S_oeis_a072888.vandermonde n ^ 3
    (∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
        ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1),
      MvPolynomial.coeff e cube) =
    -3 * (∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
        ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0),
      MvPolynomial.coeff e cube)

def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let cube := OMA.S_oeis_a072888.vandermonde n ^ 3
    let evenSum := ∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
        ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0),
      MvPolynomial.coeff e cube
    if n % 2 = 1 then
      (2 : ℤ) ^ (n / 2) * evenSum = (-1 : ℤ) ^ (n / 2) * ∏ j ∈ range n, (3 * (j : ℤ) + 1)
    else
      (2 : ℤ) ^ (n / 2 + 1) * evenSum =
        (-1 : ℤ) ^ (n / 2 - 1) * ∏ j ∈ range n, (3 * (j : ℤ) + 1)

lemma coeff_X_sum {n : ℕ} (i : Fin n) (e : Fin n →₀ ℕ)
    (h : MvPolynomial.coeff e (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ≠ 0) :
    (∑ k : Fin n, e k) = 1 := by
  rw [MvPolynomial.coeff_X] at h
  split_ifs at h with heq
  · subst heq
    simp
  · exact absurd rfl h

lemma coeff_X_sub_X_sum {n : ℕ} (i j : Fin n) (e : Fin n →₀ ℕ)
    (h : MvPolynomial.coeff e
      (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℤ) ≠ 0) :
    (∑ k : Fin n, e k) = 1 := by
  rw [MvPolynomial.coeff_sub] at h
  by_cases hi : MvPolynomial.coeff e (MvPolynomial.X i : MvPolynomial (Fin n) ℤ) ≠ 0
  · exact coeff_X_sum i e hi
  · rw [not_ne_iff.mp hi, zero_sub, neg_ne_zero] at h
    exact coeff_X_sum j e h

lemma coeff_mul_sum {n : ℕ} {p q : MvPolynomial (Fin n) ℤ} {dp dq : ℕ}
    (hp : ∀ e, MvPolynomial.coeff e p ≠ 0 → (∑ k : Fin n, e k) = dp)
    (hq : ∀ e, MvPolynomial.coeff e q ≠ 0 → (∑ k : Fin n, e k) = dq)
    (e : Fin n →₀ ℕ) (h : MvPolynomial.coeff e (p * q) ≠ 0) :
    (∑ k : Fin n, e k) = dp + dq := by
  rw [MvPolynomial.coeff_mul] at h
  obtain ⟨x, hx_mem, hx_nz⟩ := exists_ne_zero_of_sum_ne_zero h
  have hx_eq : x.1 + x.2 = e := mem_antidiagonal.mp hx_mem
  have h1 : MvPolynomial.coeff x.1 p ≠ 0 := fun h0 => by simp [h0] at hx_nz
  have h2 : MvPolynomial.coeff x.2 q ≠ 0 := fun h0 => by simp [h0] at hx_nz
  rw [← hx_eq]
  simp only [Finsupp.coe_add, Pi.add_apply, sum_add_distrib]
  rw [hp x.1 h1, hq x.2 h2]

lemma coeff_prod_sum {α : Type*} [DecidableEq α] {n : ℕ} (s : Finset α)
    (f : α → MvPolynomial (Fin n) ℤ) (d : α → ℕ)
    (hf : ∀ a ∈ s, ∀ e, MvPolynomial.coeff e (f a) ≠ 0 → (∑ k : Fin n, e k) = d a) :
    ∀ e, MvPolynomial.coeff e (∏ a ∈ s, f a) ≠ 0 → (∑ k : Fin n, e k) = ∑ a ∈ s, d a := by
  induction s using Finset.induction_on with
  | empty =>
    intro e h
    rw [prod_empty, MvPolynomial.coeff_one] at h
    split_ifs at h with he0
    · subst he0
      simp
    · exact absurd rfl h
  | @insert a s ha ih =>
    intro e h
    rw [prod_insert ha] at h
    rw [sum_insert ha]
    refine coeff_mul_sum (hf a (mem_insert_self a s)) ?_ e h
    exact ih (fun b hb => hf b (mem_insert_of_mem hb))

lemma card_filter_gt {n : ℕ} (i : Fin n) :
    (univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.val := by
  have hcard : (univ.filter (fun j : Fin n => i < j)).card = (Ioo i.val n).card := by
    refine card_bij (fun (j : Fin n) _ => j.val) ?_ ?_ ?_
    · intro j hj
      rw [mem_filter] at hj
      exact mem_Ioo.mpr ⟨hj.2, j.isLt⟩
    · intro j₁ _ j₂ _ hval
      exact Fin.ext hval
    · intro b hb
      rw [mem_Ioo] at hb
      refine ⟨⟨b, hb.2⟩, ?_, rfl⟩
      rw [mem_filter]
      exact ⟨mem_univ _, hb.1⟩
  rw [hcard, Nat.card_Ioo]
  have hi := i.isLt
  omega

lemma vandermonde_homog {n : ℕ} (e : Fin n →₀ ℕ)
    (h : MvPolynomial.coeff e (OMA.S_oeis_a072888.vandermonde n) ≠ 0) :
    (∑ k : Fin n, e k) = ∑ i : Fin n, (n - 1 - i.val) := by
  unfold OMA.S_oeis_a072888.vandermonde at h
  refine coeff_prod_sum univ _ (fun i : Fin n => n - 1 - i.val) ?_ e h
  intro i _ e' he'
  have hinner := coeff_prod_sum (univ.filter (fun j : Fin n => i < j))
    (fun j => (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin n) ℤ))
    (fun _ => 1)
    (fun j _ e'' he'' => coeff_X_sub_X_sum i j e'' he'') e' he'
  rw [hinner, sum_const, smul_eq_mul, mul_one, card_filter_gt]

lemma vandermonde_cube_homog {n : ℕ} (e : Fin n →₀ ℕ)
    (h : e ∈ (OMA.S_oeis_a072888.vandermonde n ^ 3).support) :
    (∑ k : Fin n, e k) = 3 * ∑ i : Fin n, (n - 1 - i.val) := by
  rw [MvPolynomial.mem_support_iff, pow_three] at h
  have h2 : ∀ e', MvPolynomial.coeff e'
      (OMA.S_oeis_a072888.vandermonde n * OMA.S_oeis_a072888.vandermonde n) ≠ 0 →
      (∑ k : Fin n, e' k) =
        (∑ i : Fin n, (n - 1 - i.val)) + (∑ i : Fin n, (n - 1 - i.val)) :=
    coeff_mul_sum vandermonde_homog vandermonde_homog
  have h3 := coeff_mul_sum vandermonde_homog h2 e h
  omega

lemma strictAnti_lower_aux {n : ℕ} {e : Fin n → ℕ} (he : StrictAnti e) :
    ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → d ≤ e i
  | 0, _, _ => Nat.zero_le _
  | d + 1, i, hd => by
    have hi : i.val + 1 < n := by
      have := i.isLt
      omega
    let j : Fin n := ⟨i.val + 1, hi⟩
    have hij : i < j := Nat.lt_succ_self i.val
    have hlt : e j < e i := he hij
    have hj : d ≤ e j := strictAnti_lower_aux he d j (by dsimp [j]; omega)
    omega

lemma strictAnti_lower {n : ℕ} {e : Fin n → ℕ} (he : StrictAnti e) (i : Fin n) :
    n - 1 - i.val ≤ e i :=
  strictAnti_lower_aux he (n - 1 - i.val) i rfl

lemma sum_mod_two {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, Nat.add_mod, ih]
    omega

lemma odd_sector_empty_of_odd (n : ℕ) (hodd : n % 2 = 1) :
    let cube := OMA.S_oeis_a072888.vandermonde n ^ 3
    ∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
        ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1),
      MvPolynomial.coeff e cube = 0 := by
  dsimp only
  refine sum_eq_zero ?_
  intro e he
  rw [mem_filter] at he
  rcases he with ⟨he_supp, he_anti, he_par⟩
  have hhom := vandermonde_cube_homog e he_supp
  have hadd : (∑ i : Fin n, (e i - (n - 1 - i.val))) + (∑ i : Fin n, (n - 1 - i.val)) =
      ∑ i : Fin n, e i := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hle := strictAnti_lower he_anti i
    omega
  have h2m : ∑ i : Fin n, (e i - (n - 1 - i.val)) = 2 * ∑ i : Fin n, (n - 1 - i.val) := by
    omega
  have hm0 : (∑ i : Fin n, (e i - (n - 1 - i.val))) % 2 = 0 := by
    rw [h2m]
    omega
  have hm1 : (∑ i : Fin n, (e i - (n - 1 - i.val))) % 2 = 1 := by
    rw [sum_mod_two]
    have hones : (∑ i : Fin n, (e i - (n - 1 - i.val)) % 2) = n := by
      trans ∑ _i : Fin n, 1
      · exact sum_congr rfl fun i _ => he_par i
      · simp
    rw [hones, hodd]
  omega

lemma three_sector_split (n : ℕ) (hn : 2 ≤ n) :
    let cube := OMA.S_oeis_a072888.vandermonde n ^ 3
    OMA.S_oeis_a072888.schurCoefficientSum n =
      (∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
          ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0),
        MvPolynomial.coeff e cube) +
      (∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
          ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1),
        MvPolynomial.coeff e cube) +
      (∑ e ∈ cube.support.filter (fun e => StrictAnti (fun i => e i) ∧
          ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0) ∧
          ¬ (∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1)),
        MvPolynomial.coeff e cube) := by
  classical
  unfold OMA.S_oeis_a072888.schurCoefficientSum
  dsimp only
  set S := (OMA.S_oeis_a072888.vandermonde n ^ 3).support.filter
    (fun e => StrictAnti (fun i => e i))
  set f := fun e => MvPolynomial.coeff e (OMA.S_oeis_a072888.vandermonde n ^ 3)
  let P : (Fin n →₀ ℕ) → Prop := fun e => ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0
  let Q : (Fin n →₀ ℕ) → Prop := fun e => ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 1
  have hdisj : ∀ e, P e → ¬ Q e := by
    intro e hp hq
    let i0 : Fin n := ⟨0, by omega⟩
    have h0 := hp i0
    have h1 := hq i0
    omega
  have hsplit1 : ∑ e ∈ S, f e = (∑ e ∈ S.filter P, f e) + (∑ e ∈ S.filter (fun e => ¬ P e), f e) :=
    (sum_filter_add_sum_filter_not S P f).symm
  have hsplit2 : ∑ e ∈ S.filter (fun e => ¬ P e), f e =
      (∑ e ∈ (S.filter (fun e => ¬ P e)).filter Q, f e) +
      (∑ e ∈ (S.filter (fun e => ¬ P e)).filter (fun e => ¬ Q e), f e) :=
    (sum_filter_add_sum_filter_not (S.filter (fun e => ¬ P e)) Q f).symm
  have hPQ : (S.filter (fun e => ¬ P e)).filter Q = S.filter Q := by
    ext e
    simp only [mem_filter]
    exact ⟨fun ⟨⟨hs, _⟩, hq⟩ => ⟨hs, hq⟩, fun ⟨hs, hq⟩ => ⟨⟨hs, fun hp => hdisj e hp hq⟩, hq⟩⟩
  rw [hsplit1, hsplit2, hPQ]
  simp only [S, P, Q, filter_filter, add_assoc]

lemma rising_prod_step (n : ℕ) (hn : 1 ≤ n)
    (ih : (-2 : ℤ) ^ (n / 2) *
        ((∏ k ∈ range (n / 2 + 1), (1 - (3 : ℤ) * k)) *
          (∏ k ∈ range ((n - 1) / 2 + 1), ((6 : ℤ) * k + 1))) =
        ∏ j ∈ range n, (3 * (j : ℤ) + 1)) :
    (-2 : ℤ) ^ ((n + 2) / 2) *
      ((∏ k ∈ range ((n + 2) / 2 + 1), (1 - (3 : ℤ) * k)) *
        (∏ k ∈ range ((n + 2 - 1) / 2 + 1), ((6 : ℤ) * k + 1))) =
      ∏ j ∈ range (n + 2), (3 * (j : ℤ) + 1) := by
  have hd1 : (n + 2) / 2 = n / 2 + 1 := by omega
  have hd2 : (n + 2 - 1) / 2 = (n - 1) / 2 + 1 := by omega
  rw [hd1, hd2, pow_succ, prod_range_succ (fun k => (1 - (3 : ℤ) * k)),
    prod_range_succ (fun k => ((6 : ℤ) * k + 1)),
    prod_range_succ (fun j => (3 * (j : ℤ) + 1)),
    prod_range_succ (fun j => (3 * (j : ℤ) + 1))]
  have hpair : (-2 : ℤ) * (1 - (3 : ℤ) * ↑(n / 2 + 1)) * ((6 : ℤ) * ↑((n - 1) / 2 + 1) + 1) =
      (3 * (n : ℤ) + 1) * (3 * ↑(n + 1) + 1) := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hm : 1 ≤ m := by omega
      have eq1 : (2 * m) / 2 = m := by omega
      have eq2 : (2 * m - 1) / 2 + 1 = m := by omega
      rw [eq1, eq2]
      push_cast
      ring
    · have eq1 : (2 * m + 1) / 2 = m := by omega
      have eq2 : (2 * m + 1 - 1) / 2 = m := by omega
      rw [eq1, eq2]
      push_cast
      ring
  calc
    (-2 : ℤ) ^ (n / 2) * (-2) *
        (((∏ k ∈ range (n / 2 + 1), (1 - (3 : ℤ) * k)) * (1 - (3 : ℤ) * ↑(n / 2 + 1))) *
          ((∏ k ∈ range ((n - 1) / 2 + 1), ((6 : ℤ) * k + 1)) *
            ((6 : ℤ) * ↑((n - 1) / 2 + 1) + 1)))
      = ((-2 : ℤ) ^ (n / 2) *
          ((∏ k ∈ range (n / 2 + 1), (1 - (3 : ℤ) * k)) *
            (∏ k ∈ range ((n - 1) / 2 + 1), ((6 : ℤ) * k + 1)))) *
          ((-2 : ℤ) * (1 - (3 : ℤ) * ↑(n / 2 + 1)) *
            ((6 : ℤ) * ↑((n - 1) / 2 + 1) + 1)) := by ring
    _ = (∏ j ∈ range n, (3 * (j : ℤ) + 1)) *
          ((3 * (n : ℤ) + 1) * (3 * ↑(n + 1) + 1)) := by rw [ih, hpair]
    _ = (∏ j ∈ range n, (3 * (j : ℤ) + 1)) * (3 * (n : ℤ) + 1) * (3 * ↑(n + 1) + 1) := by ring

lemma rising_prod_eq : ∀ n : ℕ, 1 ≤ n →
    (-2 : ℤ) ^ (n / 2) *
      ((∏ k ∈ range (n / 2 + 1), (1 - (3 : ℤ) * k)) *
        (∏ k ∈ range ((n - 1) / 2 + 1), ((6 : ℤ) * k + 1))) =
      ∏ j ∈ range n, (3 * (j : ℤ) + 1)
  | 0, hn => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => rising_prod_step (n + 1) (by omega) (rising_prod_eq (n + 1) (by omega))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a072888.main := by
  intro h1 h2 h3 n hn
  have hsplit := three_sector_split n hn
  have hmix := h1 n hn
  have h3n := h3 n hn
  have hrhs := rising_prod_eq n (by omega)
  dsimp only at hsplit hmix h3n
  have hpow_ne : (-2 : ℤ) ^ (n / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_left_cancel₀ hpow_ne ?_
  rw [hrhs, hsplit, hmix, add_zero]
  by_cases hodd : n % 2 = 1
  · rw [if_pos hodd] at h3n
    have hzero := odd_sector_empty_of_odd n hodd
    dsimp only at hzero
    rw [hzero, add_zero]
    have hsign : (-2 : ℤ) ^ (n / 2) = (-1 : ℤ) ^ (n / 2) * (2 : ℤ) ^ (n / 2) := by
      rw [← mul_pow]
      norm_num
    have hsign_sq : (-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2) = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-2 : ℤ) ^ (n / 2) *
          ∑ e ∈ (OMA.S_oeis_a072888.vandermonde n ^ 3).support.filter
              (fun e => StrictAnti (fun i => e i) ∧
                ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0),
            MvPolynomial.coeff e (OMA.S_oeis_a072888.vandermonde n ^ 3)
        = (-1 : ℤ) ^ (n / 2) * ((2 : ℤ) ^ (n / 2) *
            ∑ e ∈ (OMA.S_oeis_a072888.vandermonde n ^ 3).support.filter
                (fun e => StrictAnti (fun i => e i) ∧
                  ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0),
              MvPolynomial.coeff e (OMA.S_oeis_a072888.vandermonde n ^ 3)) := by
            rw [hsign, mul_assoc]
      _ = (-1 : ℤ) ^ (n / 2) * ((-1 : ℤ) ^ (n / 2) * ∏ j ∈ range n, (3 * (j : ℤ) + 1)) := by
            rw [h3n]
      _ = ((-1 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (n / 2)) * ∏ j ∈ range n, (3 * (j : ℤ) + 1) := by
            ring
      _ = ∏ j ∈ range n, (3 * (j : ℤ) + 1) := by rw [hsign_sq, one_mul]
  · rw [if_neg hodd] at h3n
    have heven : n % 2 = 0 := by omega
    have h2n := h2 n hn heven
    dsimp only at h2n
    rw [h2n]
    set evenSum := ∑ e ∈ (OMA.S_oeis_a072888.vandermonde n ^ 3).support.filter
        (fun e => StrictAnti (fun i => e i) ∧
          ∀ i : Fin n, (e i - (n - 1 - i.val)) % 2 = 0),
      MvPolynomial.coeff e (OMA.S_oeis_a072888.vandermonde n ^ 3)
    have hcomb : evenSum + -3 * evenSum = -2 * evenSum := by ring
    rw [hcomb]
    have hm1 : 1 ≤ n / 2 := by omega
    have hexp : n / 2 = (n / 2 - 1) + 1 := by omega
    have hsign : (-2 : ℤ) ^ (n / 2) * (-2 * evenSum) =
        (-1 : ℤ) ^ (n / 2 - 1) * ((2 : ℤ) ^ (n / 2 + 1) * evenSum) := by
      have hs1 : (-2 : ℤ) ^ (n / 2) = (-1 : ℤ) ^ (n / 2) * (2 : ℤ) ^ (n / 2) := by
        rw [← mul_pow]
        norm_num
      have hs_neg : (-1 : ℤ) ^ (n / 2) = (-1 : ℤ) ^ (n / 2 - 1) * (-1) := by
        conv_lhs => rw [hexp, pow_succ]
      have hs_two : (2 : ℤ) ^ (n / 2 + 1) = (2 : ℤ) ^ (n / 2) * 2 := pow_succ (2 : ℤ) (n / 2)
      rw [hs1, hs_neg, hs_two]
      ring
    have hsign_sq : (-1 : ℤ) ^ (n / 2 - 1) * (-1 : ℤ) ^ (n / 2 - 1) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [hsign, h3n]
    calc
      (-1 : ℤ) ^ (n / 2 - 1) * ((-1 : ℤ) ^ (n / 2 - 1) * ∏ j ∈ range n, (3 * (j : ℤ) + 1))
        = ((-1 : ℤ) ^ (n / 2 - 1) * (-1 : ℤ) ^ (n / 2 - 1)) *
            ∏ j ∈ range n, (3 * (j : ℤ) + 1) := by ring
      _ = ∏ j ∈ range n, (3 * (j : ℤ) + 1) := by rw [hsign_sq, one_mul]

end OMA.R_oeis_a072888_R1
