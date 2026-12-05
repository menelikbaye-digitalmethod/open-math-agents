import OMAStatements.S_mo_42387

namespace OMA.MO42387

open S_mo_42387

def uniformAutomaton (c : Fin 3) : DFA (Fin 3) Bool where
  step ok a := ok && decide (a = c)
  start := true
  accept := {true}

theorem uniform_eval (c : Fin 3) (w : List (Fin 3)) (ok : Bool) :
    (uniformAutomaton c).evalFrom ok w = true ↔ ok = true ∧ ∀ a ∈ w, a = c := by
  induction w generalizing ok with
  | nil => simp
  | cons a w ih =>
    rw [DFA.evalFrom_cons, ih]
    simp [uniformAutomaton, and_assoc]

def words : Language (Fin 3) :=
  (uniformAutomaton 0).accepts + (uniformAutomaton 1).accepts + (uniformAutomaton 2).accepts

theorem words_regular : words.IsRegular := by
  have h (c : Fin 3) : (uniformAutomaton c).accepts.IsRegular :=
    ⟨Bool, inferInstance, uniformAutomaton c, rfl⟩
  exact ((h 0).add (h 1)).add (h 2)

theorem mem_uniform (c : Fin 3) (w : List (Fin 3)) :
    w ∈ (uniformAutomaton c).accepts ↔ w = List.replicate w.length c := by
  rw [DFA.mem_accepts]
  change (uniformAutomaton c).evalFrom true w = true ↔ _
  rw [uniform_eval, List.eq_replicate_length]
  simp

theorem words_of_length (n : ℕ) :
    {w : List (Fin 3) | w ∈ words ∧ w.length = n} =
      {List.replicate n 0, List.replicate n 1, List.replicate n 2} := by
  ext w
  simp only [Set.mem_ofPred_eq, words, Language.mem_add, mem_uniform, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hn⟩
    rw [hn] at h
    tauto
  · rintro (hw | hw | hw) <;> subst w <;> simp

theorem sum_succ (n : ℕ) (f : List (Fin 3) → ℚ) :
    (∑ᶠ w ∈ {w : List (Fin 3) | w ∈ words ∧ w.length = n + 1}, f w) =
    f (List.replicate (n + 1) 0) + (f (List.replicate (n + 1) 1) + f (List.replicate (n + 1) 2)) := by
  rw [words_of_length, finsum_mem_insert, finsum_mem_pair]
  · simp [List.replicate_succ]
  · simp [List.replicate_succ]
  · exact (Set.finite_singleton _).insert _

theorem sum_zero (f : List (Fin 3) → ℚ) :
    (∑ᶠ w ∈ {w : List (Fin 3) | w ∈ words ∧ w.length = 0}, f w) = f [] := by
  rw [words_of_length]
  simp

abbrev IsSquareIndex (n : ℕ) : Prop := n = n.sqrt ^ 2

def exponent (w : List (Fin 3)) : ℕ :=
  if w.length = 0 then 0
  else if IsSquareIndex w.length then 1
  else if w.headD 0 = 0 then 2 else 0

theorem exponent_replicate (n : ℕ) (c : Fin 3) :
    exponent (List.replicate (n + 1) c) =
      if IsSquareIndex (n + 1) then 1 else if c = 0 then 2 else 0 := by
  have hhead : (List.replicate (n + 1) c).headD 0 = c := by
    rw [List.replicate_succ]
    rfl
  simp only [exponent, List.length_replicate, Nat.succ_ne_zero, if_false, hhead]

theorem pow_sum (n : ℕ) :
    (∑ᶠ w ∈ {w : List (Fin 3) | w ∈ words ∧ w.length = n}, (2 : ℚ) ^ exponent w) =
      if n = 0 then 1 else 6 := by
  cases n with
  | zero =>
    rw [sum_zero]
    norm_num [exponent]
  | succ n =>
    rw [sum_succ]
    simp only [exponent_replicate]
    by_cases hs : IsSquareIndex (n + 1)
    · simp only [if_pos hs, Nat.succ_ne_zero, if_false]
      norm_num
    · simp only [if_neg hs, Nat.succ_ne_zero, if_false]
      have htwo : (2 : Fin 3) ≠ 0 := by decide
      norm_num [htwo]

theorem exp_sum (n : ℕ) (hn : n ≠ 0) :
    (∑ᶠ w ∈ {w : List (Fin 3) | w ∈ words ∧ w.length = n}, (exponent w : ℚ)) =
      if IsSquareIndex n then 3 else 2 := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
    rw [sum_succ]
    simp only [exponent_replicate]
    by_cases hs : IsSquareIndex (n + 1)
    · simp only [if_pos hs]
      norm_num
    · simp only [if_neg hs]
      norm_num

theorem rational_power_sums (b : ℕ → ℚ)
    (hb : ∀ n, b n = if n = 0 then 1 else 6) :
    IsRationalSeries (PowerSeries.mk b) := by
  refine ⟨1 + Polynomial.monomial 1 5, 1 - Polynomial.X, by simp, ?_⟩
  ext n
  rw [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp only [hb, PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_one,
      Polynomial.coe_monomial, PowerSeries.coeff_monomial, Nat.zero_ne_one, if_false,
      if_pos trivial, add_zero]
  | succ n =>
    have hshift : PowerSeries.coeff (n + 1) (PowerSeries.X * PowerSeries.mk b) = b n := by
      simpa only [pow_one, PowerSeries.coeff_mk] using
        (PowerSeries.coeff_X_pow_mul (PowerSeries.mk b) 1 n)
    rw [hshift]
    cases n <;> norm_num [hb, PowerSeries.coeff_one, PowerSeries.coeff_monomial]

theorem not_square_between {t k : ℕ} (hlo : k ^ 2 < t) (hhi : t < (k + 1) ^ 2) :
    ¬ IsSquareIndex t := by
  intro hs
  by_cases h : t.sqrt ≤ k
  · exact (not_le_of_gt hlo) (hs.trans_le (Nat.pow_le_pow_left h 2))
  · have hj : k + 1 ≤ t.sqrt := by omega
    exact (not_le_of_gt hhi) ((Nat.pow_le_pow_left hj 2).trans_eq hs.symm)

theorem convolution_zero {b : ℕ → ℚ} {P Q : Polynomial ℚ}
    (h : (Q : PowerSeries ℚ) * PowerSeries.mk b = (P : PowerSeries ℚ))
    (n : ℕ) (hd : Q.natDegree ≤ n) (hp : P.natDegree < n) :
    ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * b (n - i) = 0 := by
  have hc := congrArg (PowerSeries.coeff n) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt hp] at hc
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at hc
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Q.coeff i * b j)] at hc
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd)) ?_).trans hc
  intro i _ hi
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi), zero_mul]

theorem irrational_exponent_sums (b : ℕ → ℚ)
    (hb : ∀ n, n ≠ 0 → b n = if IsSquareIndex n then 3 else 2) :
    ¬ IsRationalSeries (PowerSeries.mk b) := by
  classical
  rintro ⟨P, Q, hQ, hPQ⟩
  let M := P.natDegree + Q.natDegree
  let k := (M + 2) ^ 2
  have hk : (M + 1) ^ 2 + (M + 1) < k := by
    dsimp [k]
    nlinarith
  have hlarge : M + 1 < k := by omega
  have hP : P.natDegree ≤ M := by dsimp [M]; omega
  have hD : Q.natDegree ≤ M := by dsimp [M]; omega
  have hgap (i : ℕ) (hi : i ≤ M + 1) (hi0 : 0 < i) : b (k - i) = 2 := by
    have hlo : (M + 1) ^ 2 < k - i := by omega
    have hhi : k - i < (M + 1 + 1) ^ 2 := by change k - i < k; omega
    exact (hb _ (by omega)).trans (if_neg (not_square_between hlo hhi))
  have hkval : b k = 3 :=
    (hb _ (by omega)).trans (if_pos (by simp [IsSquareIndex, k, Nat.sqrt_eq']))
  have h1 := convolution_zero hPQ k (by omega) (by omega)
  have h2 := convolution_zero hPQ (k - 1) (by omega) (by omega)
  have hdiff :
      ∑ i ∈ Finset.range (Q.natDegree + 1),
        (Q.coeff i * b (k - i) - Q.coeff i * b (k - 1 - i)) = 0 := by
    rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
  rw [Finset.sum_eq_single 0] at hdiff
  · simp only [Nat.sub_zero] at hdiff
    rw [hkval, hgap 1 (by omega) (by omega)] at hdiff
    exact hQ (by linarith)
  · intro i hi hi0
    have hid := Finset.mem_range.mp hi
    rw [Nat.sub_sub, hgap i (by omega) (by omega), hgap (1 + i) (by omega) (by omega), sub_self]
  · simp

end OMA.MO42387

open OMA.MO42387 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42387.main) := by
  intro h
  exact irrational_exponent_sums _ exp_sum
    (h 2 (by decide) (Fin 3) words words_regular exponent (rational_power_sums _ pow_sum))
