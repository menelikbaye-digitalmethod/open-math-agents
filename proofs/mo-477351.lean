import OMAStatements.S_mo_477351

-- Problem: a coefficient transform for a product generating function (MathOverflow 477351)
-- Upstream: statements/mo-477351.lean (declaration OMA.S_mo_477351.main)
-- Proof: before pass i the vector holds the coefficients of
-- sum_m a(m) x^m prod_{k=i}^{m+1} (1 - f(k) x^k), because the in-place loop of pass i divides
-- the part of that series from exponent i - 1 on by 1 - f(i) x^i. After the last pass the
-- remaining factors only change coefficients of x^e with e at least n.

namespace OMA.P477351

open Polynomial OMA.S_mo_477351

theorem foldl_range'_succ {β : Type*} (g : β → ℕ → β) (x : β) (s t : ℕ) :
    (List.range' s (t + 1)).foldl g x = g ((List.range' s t).foldl g x) (s + t) := by
  rw [List.range'_concat, List.foldl_append]
  simp

/-- The inner loop over `j ∈ [s, s + t)`. -/
def inner (f : ℕ → ℤ) (i s t : ℕ) (v : ℕ → ℤ) : ℕ → ℤ :=
  (List.range' s t).foldl (fun w j => Function.update w j (f i * w (j - i) + w j)) v

theorem inner_spec (f : ℕ → ℤ) (i s : ℕ) (hi : 1 ≤ i) (hs : i ≤ s) (v : ℕ → ℤ) : ∀ t : ℕ,
    (∀ j, (j < s ∨ s + t ≤ j) → inner f i s t v j = v j) ∧
    (∀ j, s ≤ j → j < s + t → inner f i s t v j = v j + f i * inner f i s t v (j - i)) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun j _ => rfl, fun j h1 h2 => by omega⟩
  | succ t ih =>
    have hW : inner f i s (t + 1) v = Function.update (inner f i s t v) (s + t)
        (f i * inner f i s t v (s + t - i) + inner f i s t v (s + t)) := by
      unfold inner
      rw [foldl_range'_succ]
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨fun j hj => ?_, fun j h1 h2 => ?_⟩
    · rw [hW, Function.update_of_ne (by omega)]
      exact ih1 j (by omega)
    · rw [hW, Function.update_of_ne (show j - i ≠ s + t by omega)]
      by_cases hjt : j = s + t
      · subst hjt
        rw [Function.update_self, ih1 (s + t) (by omega)]
        ring
      · rw [Function.update_of_ne hjt]
        exact ih2 j h1 (by omega)

/-- The `m`-th term of `∑ a(m) x^m ∏_{k=i}^{m+1} (1 - f(k) x^k)`. -/
noncomputable def term (f a : ℕ → ℤ) (i m : ℕ) : ℤ[X] :=
  C (a m) * X ^ m * ∏ k ∈ Finset.Icc i (m + 1), (1 - C (f k) * X ^ k)

/-- The partial sum over `m < n`. -/
noncomputable def S (f a : ℕ → ℤ) (n i : ℕ) : ℤ[X] :=
  ∑ m ∈ Finset.range n, term f a i m

/-- The part with `m ≥ i - 1`, with the factor `k = i` removed. -/
noncomputable def H (f a : ℕ → ℤ) (n i : ℕ) : ℤ[X] :=
  ∑ m ∈ Finset.range n, if i ≤ m + 1 then term f a (i + 1) m else 0

theorem coeff_term_lt (f a : ℕ → ℤ) (i m e : ℕ) (h : e < m) : (term f a i m).coeff e = 0 := by
  have : term f a i m = X ^ m * (C (a m) * ∏ k ∈ Finset.Icc i (m + 1), (1 - C (f k) * X ^ k)) := by
    unfold term; ring
  rw [this, coeff_X_pow_mul']
  simp [show ¬ m ≤ e by omega]

theorem term_small (f a : ℕ → ℤ) (i m : ℕ) (h : m + 1 < i) : term f a i m = C (a m) * X ^ m := by
  unfold term
  rw [Finset.Icc_eq_empty (by omega)]
  simp

theorem term_split (f a : ℕ → ℤ) (i m : ℕ) :
    term f a i m = term f a (i + 1) m -
      (if i ≤ m + 1 then C (f i) * X ^ i * term f a (i + 1) m else 0) := by
  split_ifs with h
  · unfold term
    rw [← Finset.insert_Icc_add_one_left_eq_Icc h, Finset.prod_insert (by simp)]
    ring
  · rw [term_small f a i m (by omega), term_small f a (i + 1) m (by omega)]
    simp

theorem S_split (f a : ℕ → ℤ) (n i : ℕ) :
    S f a n i = S f a n (i + 1) - C (f i) * X ^ i * H f a n i := by
  unfold S H
  simp only [term_split f a i]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> simp

theorem coeff_S (f a : ℕ → ℤ) (n i e : ℕ) :
    (S f a n i).coeff e = (S f a n (i + 1)).coeff e -
      f i * (if i ≤ e then (H f a n i).coeff (e - i) else 0) := by
  rw [S_split, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

theorem H_small (f a : ℕ → ℤ) (n i d : ℕ) (h : d + 1 < i) : (H f a n i).coeff d = 0 := by
  unfold H
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro m _
  split_ifs with hm
  · exact coeff_term_lt f a _ m d (by omega)
  · simp

theorem H_large (f a : ℕ → ℤ) (n i d : ℕ) (h : i ≤ d + 1) :
    (H f a n i).coeff d = (S f a n (i + 1)).coeff d := by
  unfold H S
  rw [finsetSum_coeff, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with hm
  · rfl
  · rw [term_small f a (i + 1) m (by omega), coeff_C_mul_X_pow]
    simp [show d ≠ m by omega]

theorem pass_spec (f a : ℕ → ℤ) (n i : ℕ) (hi : 1 ≤ i) (v : ℕ → ℤ)
    (hv : ∀ j, 1 ≤ j → j ≤ n → v j = (S f a n i).coeff (j - 1)) :
    ∀ j, 1 ≤ j → j ≤ n → pass f n i v j = (S f a n (i + 1)).coeff (j - 1) := by
  have hp : pass f n i v = inner f i (2 * i) (n + 1 - 2 * i) v := rfl
  obtain ⟨h1, h2⟩ := inner_spec f i (2 * i) hi (by omega) v (n + 1 - 2 * i)
  rw [hp]
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj1 hjn
    by_cases hj : j < 2 * i
    · rw [h1 j (Or.inl hj), hv j hj1 hjn, coeff_S]
      split_ifs with hij
      · rw [H_small f a n i _ (by omega)]
        ring
      · ring
    · rw [h2 j (by omega) (by omega), hv j hj1 hjn, coeff_S, if_pos (by omega),
        H_large f a n i _ (by omega), ih (j - i) (by omega) (by omega) (by omega),
        show j - i - 1 = j - 1 - i by omega]
      ring

theorem S_init (f a : ℕ → ℤ) (n e : ℕ) (he : e < n) :
    (∑ m ∈ Finset.range (e + 1), term f a 1 m).coeff e = (S f a n 1).coeff e := by
  unfold S
  have key : ∀ M, (∑ m ∈ Finset.range (e + 1 + M), term f a 1 m).coeff e =
      (∑ m ∈ Finset.range (e + 1), term f a 1 m).coeff e := by
    intro M
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [← add_assoc, Finset.sum_range_succ, coeff_add, coeff_term_lt f a 1 _ e (by omega),
        add_zero, ih]
  rw [← key (n - (e + 1)), show e + 1 + (n - (e + 1)) = n by omega]

theorem prod_dvd (f : ℕ → ℤ) (K s : ℕ) :
    X ^ K ∣ (∏ k ∈ Finset.Icc K s, (1 - C (f k) * X ^ k)) - 1 := by
  apply Finset.prod_induction _ (fun q : ℤ[X] => X ^ K ∣ q - 1)
  · intro p q hp hq
    have : p * q - 1 = p * (q - 1) + (p - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right hq p) hp
  · simp
  · intro k hk
    have hk' : K ≤ k := (Finset.mem_Icc.mp hk).1
    have : (1 - C (f k) * X ^ k) - 1 = -(C (f k) * X ^ k) := by ring
    rw [this, dvd_neg]
    exact dvd_mul_of_dvd_right (pow_dvd_pow X hk') _

theorem S_final (f a : ℕ → ℤ) (n e : ℕ) (he : e < n) :
    (S f a n (n / 2 + 1)).coeff e = a e := by
  unfold S
  rw [finsetSum_coeff]
  have key : ∀ m, (term f a (n / 2 + 1) m).coeff e = if e = m then a m else 0 := by
    intro m
    by_cases hm : m + 1 < n / 2 + 1
    · rw [term_small f a _ m hm, coeff_C_mul_X_pow]
    · obtain ⟨q, hq⟩ := prod_dvd f (n / 2 + 1) (m + 1)
      have : term f a (n / 2 + 1) m = C (a m) * X ^ m + X ^ (m + (n / 2 + 1)) * (C (a m) * q) := by
        unfold term
        rw [eq_add_of_sub_eq hq]
        ring
      rw [this, coeff_add, coeff_X_pow_mul', if_neg (show ¬ (m + (n / 2 + 1) ≤ e) by omega),
        add_zero, coeff_C_mul_X_pow]
  simp only [key]
  rw [Finset.sum_ite_eq]
  simp [he]

end OMA.P477351

open OMA.P477351 OMA.S_mo_477351 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_477351.main := by
  intro f c a h n
  have hV : ∀ t, ∀ j, 1 ≤ j → j ≤ n →
      (List.range' 1 t).foldl (fun v i => pass f n i v) (fun j => c (j - 1)) j =
        (S f a n (t + 1)).coeff (j - 1) := by
    intro t
    induction t with
    | zero =>
      intro j hj1 hjn
      simp only [List.range'_zero, List.foldl_nil]
      rw [h (j - 1)]
      exact S_init f a n (j - 1) (by omega)
    | succ t ih =>
      intro j hj1 hjn
      rw [foldl_range'_succ]
      have := pass_spec f a n (1 + t) (by omega)
        ((List.range' 1 t).foldl (fun v i => pass f n i v) (fun j => c (j - 1))) (by
        intro j' h1 h2; rw [ih j' h1 h2, add_comm t 1]) j hj1 hjn
      rw [this, show 1 + t + 1 = t + 1 + 1 by omega]
  intro i hi1 hin
  unfold transform
  rw [hV (n / 2) i hi1 hin, S_final f a n (i - 1) (by omega)]
