import OMAStatements.S_oeis_a391714

-- Reduction oeis-a391714.R1 of A391714: Numerators of the convergents given by treating A072193 as continued fraction coefficients after the leading 0.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A391714 to the average length of the Euclidean algorithm

The partial quotients `c 1, c 2, ...` are the continued fraction expansions of all `k / m`,
`1 ≤ k < m`, written one after another (rows `m = 2, 3, ...`). Running the convergent recursion
over the block of `k / m` turns a pair `(x, y)` with `y ≤ x` into one whose first entry is
`(m * x + k * y) / gcd k m` (`fold_cf`), so each block multiplies the numerator by `m / gcd k m`,
up to a factor `2`. After all rows `m ≤ M` this gives
`log a (T M) = (M² / 2) log M + O(M²)`, where `T M` is the number of partial quotients used so
far (`rows`, `U_lower`, `U_upper`, and `G_bound`: the logarithms of the gcds add up to `O(M²)`).

The open input is the size of `T M`, the total number of partial quotients of the fractions
`k / m` with `1 ≤ k < m ≤ M`. The classical asymptotic for the number of division steps of the
Euclidean algorithm (Heilbronn 1969, Dixon 1970; see Knuth, TAOCP vol. 2, 4.5.3) says
`T M ~ (6 log 2 / π²) M² log M`. H1 is its lower half and H2 its upper half. Given both,
`log a n / n → (1 / 2) / (6 log 2 / π²) = π² / (12 log 2)`, which is the conjecture
(`final_limit`, `squeeze_n`).
-/

namespace OMA.R_oeis_a391714_R1

open OMA.S_oeis_a391714

/-- Lower half of the classical asymptotic for the average number of division steps of the
Euclidean algorithm (Heilbronn 1969, Dixon 1970; see Knuth, TAOCP vol. 2, 4.5.3): the total number
of partial quotients of all fractions `k / m` with `1 ≤ k < m ≤ M` is at least
`(6 log 2 / π² - ε) M² log M` for all large `M`. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    (6 * Real.log 2 / Real.pi ^ 2 - ε) * ((M : ℝ) ^ 2 * Real.log M) ≤
      ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Ico 1 m, ((cfList k m).length : ℝ)

/-- Upper half of the same asymptotic: the total number of partial quotients of all fractions
`k / m` with `1 ≤ k < m ≤ M` is at most `(6 log 2 / π² + ε) M² log M` for all large `M`. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Ico 1 m, ((cfList k m).length : ℝ) ≤
      (6 * Real.log 2 / Real.pi ^ 2 + ε) * ((M : ℝ) ^ 2 * Real.log M)



lemma cfList_zero (b : ℕ) : cfList 0 b = [] := by
  rw [cfList]; simp

lemma cfList_pos {a : ℕ} (b : ℕ) (ha : 0 < a) : cfList a b = (b / a) :: cfList (b % a) a := by
  rw [cfList, dif_neg (Nat.pos_iff_ne_zero.mp ha)]

/-- The Euclidean block formula: running the convergent recursion over the partial quotients of
`a / b` multiplies `(x, y)` by the matrix of the reduced fraction. -/
lemma fold_cf (a : ℕ) : ∀ (b x y : ℕ),
    (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList a b)).1 * Nat.gcd a b =
      b * x + a * y := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b x y
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [cfList_zero, Nat.mul_comm]
    · rw [cfList_pos b ha, List.foldl_cons]
      have h := ih (b % a) (Nat.mod_lt _ ha) a ((b / a) * x + y) x
      dsimp only
      rw [Nat.gcd_rec a b, h]
      have hb := Nat.div_add_mod b a
      calc a * (b / a * x + y) + b % a * x = (a * (b / a) + b % a) * x + a * y := by ring
        _ = b * x + a * y := by rw [hb]

lemma cfList_digits (a : ℕ) : ∀ b, a ≤ b → ∀ d ∈ cfList a b, 1 ≤ d := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b hab d hd
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [cfList_zero] at hd
    · rw [cfList_pos b ha] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.div_pos hab ha
      · exact ih (b % a) (Nat.mod_lt _ ha) a (Nat.mod_lt _ ha).le d hd

lemma cfList_length_pos {a : ℕ} (b : ℕ) (ha : 0 < a) : 1 ≤ (cfList a b).length := by
  rw [cfList_pos b ha]; simp

lemma fold_mono (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d) : ∀ x y : ℕ, y ≤ x →
    (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) l).2 ≤
      (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) l).1 ∧
    x ≤ (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) l).1 := by
  induction l with
  | nil => intro x y h; simpa using h
  | cons d l ih =>
    intro x y hxy
    have hd : 1 ≤ d := hl d (List.mem_cons_self ..)
    have hx : x ≤ d * x + y := by nlinarith
    obtain ⟨h1, h2⟩ := ih (fun e he => hl e (List.mem_cons_of_mem _ he)) (d * x + y) x hx
    exact ⟨h1, le_trans hx h2⟩

/-- One block multiplies the leading numerator by `m / gcd k m`, up to a factor `2`. -/
lemma block_step (k m x y : ℕ) (hk : 1 ≤ k) (hkm : k < m) (hx : 0 < x) (hxy : y ≤ x) :
    (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList k m)).2 ≤
        (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList k m)).1 ∧
      0 < (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList k m)).1 ∧
      Real.log x + (Real.log m - Real.log (Nat.gcd k m)) ≤
        Real.log (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList k m)).1 ∧
      Real.log (List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList k m)).1 ≤
        Real.log x + (Real.log m - Real.log (Nat.gcd k m)) + Real.log 2 := by
  set r := List.foldl (fun p d => (d * p.1 + p.2, p.1)) (x, y) (cfList k m) with hr
  obtain ⟨h1, h2⟩ := fold_mono _ (cfList_digits k m hkm.le) x y hxy
  rw [← hr] at h1 h2
  have hf : r.1 * Nat.gcd k m = m * x + k * y := fold_cf k m x y
  have hg : 0 < Nat.gcd k m := Nat.gcd_pos_of_pos_left _ (by omega)
  have hrpos : 0 < r.1 := lt_of_lt_of_le hx h2
  refine ⟨h1, hrpos, ?_, ?_⟩
  · have hfR : (r.1 : ℝ) * (Nat.gcd k m) = m * x + k * y := by exact_mod_cast hf
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hgR : (0 : ℝ) < Nat.gcd k m := by exact_mod_cast hg
    have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have key : (x : ℝ) * m / Nat.gcd k m ≤ r.1 := by
      rw [div_le_iff₀ hgR, hfR]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
    have := Real.log_le_log (by positivity) key
    rw [Real.log_div (by positivity) hgR.ne', Real.log_mul hxR.ne' hmR.ne'] at this
    linarith
  · have hfR : (r.1 : ℝ) * (Nat.gcd k m) = m * x + k * y := by exact_mod_cast hf
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hgR : (0 : ℝ) < Nat.gcd k m := by exact_mod_cast hg
    have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hkR : (k : ℝ) ≤ m := by exact_mod_cast hkm.le
    have hyR : (y : ℝ) ≤ x := by exact_mod_cast hxy
    have hrR : (0 : ℝ) < r.1 := by exact_mod_cast hrpos
    have key : (r.1 : ℝ) ≤ 2 * ((x : ℝ) * m / Nat.gcd k m) := by
      rw [mul_div_assoc', le_div_iff₀ hgR, hfR]
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg y : (0 : ℝ) ≤ y)]
    have := Real.log_le_log hrR key
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_div (by positivity) hgR.ne',
      Real.log_mul hxR.ne' hmR.ne'] at this
    linarith

lemma block_step' (k m : ℕ) (p : ℕ × ℕ) (hk : 1 ≤ k) (hkm : k < m) (hx : 0 < p.1)
    (hxy : p.2 ≤ p.1) :
    (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p (cfList k m)).2 ≤
        (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p (cfList k m)).1 ∧
      0 < (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p (cfList k m)).1 ∧
      Real.log p.1 + (Real.log m - Real.log (Nat.gcd k m)) ≤
        Real.log (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p (cfList k m)).1 ∧
      Real.log (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p (cfList k m)).1 ≤
        Real.log p.1 + (Real.log m - Real.log (Nat.gcd k m)) + Real.log 2 := by
  obtain ⟨x, y⟩ := p
  exact block_step k m x y hk hkm hx hxy

/-- One row (all `k / m` with `1 ≤ k ≤ j`) of blocks. -/
lemma row_step (m : ℕ) : ∀ j : ℕ, j + 1 ≤ m → ∀ p : ℕ × ℕ, 0 < p.1 → p.2 ≤ p.1 →
    (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p
        ((List.range' 1 j).flatMap (fun k => cfList k m))).2 ≤
      (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p
        ((List.range' 1 j).flatMap (fun k => cfList k m))).1 ∧
    0 < (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p
        ((List.range' 1 j).flatMap (fun k => cfList k m))).1 ∧
    Real.log p.1 + ∑ k ∈ Finset.Ico 1 (j + 1), (Real.log m - Real.log (Nat.gcd k m)) ≤
      Real.log (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p
        ((List.range' 1 j).flatMap (fun k => cfList k m))).1 ∧
    Real.log (List.foldl (fun p d => (d * p.1 + p.2, p.1)) p
        ((List.range' 1 j).flatMap (fun k => cfList k m))).1 ≤
      Real.log p.1 + ∑ k ∈ Finset.Ico 1 (j + 1), (Real.log m - Real.log (Nat.gcd k m)) +
        j * Real.log 2 := by
  intro j
  induction j with
  | zero =>
    intro _ p hx hxy
    simp [hxy, hx]
  | succ j ih =>
    intro hj p hx hxy
    obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) p hx hxy
    rw [List.range'_concat, List.flatMap_append, List.foldl_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have e : 1 + 1 * j = j + 1 := by ring
    rw [e]
    obtain ⟨g1, g2, g3, g4⟩ := block_step' (j + 1) m _ (by omega) (by omega) h2 h1
    refine ⟨g1, g2, ?_, ?_⟩
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
      linarith
    · rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
      push_cast
      linarith

lemma W_succ (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M : ℕ) :
    W (M + 1) = W M ++ (List.range' 1 M).flatMap (fun k => cfList k (M + 1)) := by
  rw [hW, hW, List.range_succ, List.flatMap_append]
  simp

lemma W_two (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) : W 2 = [2] := by
  rw [hW, show List.range (2 + 1) = [0, 1, 2] from rfl]
  simp [cfList_pos, cfList_zero]

/-- The leading numerator after all rows `m ≤ M`. -/
lemma rows (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) :
    ∀ M : ℕ, 2 ≤ M →
    (List.foldl (fun (p : ℕ × ℕ) (d : ℕ) => (d * p.1 + p.2, p.1)) (0, 1) (W M)).2 ≤
      (List.foldl (fun (p : ℕ × ℕ) (d : ℕ) => (d * p.1 + p.2, p.1)) (0, 1) (W M)).1 ∧
    0 < (List.foldl (fun (p : ℕ × ℕ) (d : ℕ) => (d * p.1 + p.2, p.1)) (0, 1) (W M)).1 ∧
    (∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m,
        (Real.log m - Real.log (Nat.gcd k m))) - Real.log 2 ≤
      Real.log (List.foldl (fun (p : ℕ × ℕ) (d : ℕ) => (d * p.1 + p.2, p.1)) (0, 1) (W M)).1 ∧
    Real.log (List.foldl (fun (p : ℕ × ℕ) (d : ℕ) => (d * p.1 + p.2, p.1)) (0, 1) (W M)).1 ≤
      (∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m,
        (Real.log m - Real.log (Nat.gcd k m))) + (M : ℝ) ^ 2 * Real.log 2 := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    rw [W_two W hW]
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    simp [Finset.sum_range_succ]
    nlinarith
  | succ M hM ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [W_succ W hW, List.foldl_append]
    obtain ⟨g1, g2, g3, g4⟩ := row_step (M + 1) M (le_refl _) _ h2 h1
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨g1, g2, ?_, ?_⟩
    · rw [Finset.sum_range_succ]; linarith
    · rw [Finset.sum_range_succ]
      have hc : ((M + 1 : ℕ) : ℝ) ^ 2 * Real.log 2 ≥ (M : ℝ) ^ 2 * Real.log 2 + M * Real.log 2 := by
        push_cast; nlinarith
      linarith

lemma row_len (m : ℕ) : ∀ j, ((List.range' 1 j).flatMap (fun k => cfList k m)).length =
    ∑ k ∈ Finset.Ico 1 (j + 1), (cfList k m).length := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range'_concat, List.flatMap_append, List.length_append, ih,
      Finset.sum_Ico_succ_top (by omega : 1 ≤ j + 1)]
    simp [Nat.add_comm]

lemma W_len (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M : ℕ) :
    (W M).length = ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, (cfList k m).length := by
  induction M with
  | zero => rw [hW]; simp
  | succ M ih =>
    rw [W_succ W hW, List.length_append, ih, row_len, Finset.sum_range_succ _ (M + 1)]

lemma W_prefix (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M : ℕ) :
    ∀ K, M ≤ K → ∃ R, W K = W M ++ R := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ K _ ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨R ++ (List.range' 1 K).flatMap (fun k => cfList k (K + 1)),
      by rw [W_succ W hW, hR, List.append_assoc]⟩

lemma W_len_ge (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M : ℕ) :
    M ≤ (W (M + 1)).length := by
  rw [W_succ W hW, List.length_append, row_len]
  have : M ≤ ∑ k ∈ Finset.Ico 1 (M + 1), (cfList k (M + 1)).length := by
    have h := Finset.card_nsmul_le_sum (Finset.Ico 1 (M + 1)) (fun k => (cfList k (M + 1)).length) 1
      (fun k hk => cfList_length_pos _ (by simp at hk; omega))
    simpa using h
  omega

lemma hp_eq (n : ℕ) : hp n = List.foldl (fun p d => (d * p.1 + p.2, p.1)) (0, 1)
    ((List.range n).map (fun i => c (i + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ← ih]
    rfl

lemma c_eq (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M i : ℕ)
    (hi : i < (W M).length) : c (i + 1) = (W M)[i] := by
  have hpre : prefixList (i + 1) = W (i + 2) := by
    rw [hW]; rfl
  have hlen : i < (W (i + 2)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (W_len_ge W hW (i + 1))
  obtain ⟨R1, hR1⟩ := W_prefix W hW (i + 2) (max (i + 2) M) (le_max_left _ _)
  obtain ⟨R2, hR2⟩ := W_prefix W hW M (max (i + 2) M) (le_max_right _ _)
  have e1 : (W (max (i + 2) M)).getD i 0 = (W (i + 2)).getD i 0 := by
    rw [hR1, List.getD_append _ _ _ _ hlen]
  have e2 : (W (max (i + 2) M)).getD i 0 = (W M).getD i 0 := by
    rw [hR2, List.getD_append _ _ _ _ hi]
  unfold c
  rw [show i + 1 - 1 = i from rfl, hpre, ← e1, e2, List.getD_eq_getElem _ _ hi]

lemma fold_W (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M : ℕ) :
    hp (W M).length = List.foldl (fun p d => (d * p.1 + p.2, p.1)) (0, 1) (W M) := by
  rw [hp_eq]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    exact c_eq W hW M i h2

lemma W_digits (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (M : ℕ) :
    ∀ d ∈ W M, 1 ≤ d := by
  intro d hd
  rw [hW] at hd
  simp only [List.mem_flatMap, List.mem_range, List.mem_range'_1] at hd
  obtain ⟨m, _, k, ⟨hk1, hk2⟩, hd⟩ := hd
  exact cfList_digits k m (by omega) _ hd

lemma c_pos (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (i : ℕ) :
    1 ≤ c (i + 1) := by
  have hlen : i < (W (i + 2)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (W_len_ge W hW (i + 1))
  rw [c_eq W hW (i + 2) i hlen]
  exact W_digits W hW (i + 2) _ (List.getElem_mem hlen)

lemma a_succ_ge (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) (n : ℕ) :
    a n ≤ a (n + 1) := by
  have h := c_pos W hW n
  show (hp n).1 ≤ c (n + 1) * (hp n).1 + (hp n).2
  nlinarith

lemma a_mono (W : ℕ → List ℕ) (hW : ∀ M, W M = (List.range (M + 1)).flatMap
    (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m))) : Monotone a :=
  monotone_nat_of_le_succ (a_succ_ge W hW)

lemma a_one : a 1 = 1 := by
  show c 1 * 0 + 1 = 1
  simp

lemma pair_count (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), ((Finset.Ico 1 m).card : ℝ) = (M : ℝ) * (M - 1) / 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Nat.card_Ico, Nat.add_sub_cancel]
    push_cast
    ring

lemma U_upper (M : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, Real.log m ≤
      (M : ℝ) * (M - 1) / 2 * Real.log M := by
  rw [← pair_count M, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hM)
  · exact Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hmM)

lemma U_lower (M : ℕ) :
    (M : ℝ) * (M - 1) / 2 * Real.log M - (M : ℝ) * (M + 1) ≤
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, Real.log m := by
  have h : ∀ m ∈ Finset.range (M + 1),
      ((Finset.Ico 1 m).card : ℝ) * Real.log M - M ≤ ∑ k ∈ Finset.Ico 1 m, Real.log m := by
    intro m hm
    have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m - 1 = 0 := by omega
      rw [this]; simp
    · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hMR : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have hmpos : (0 : ℝ) < m := by linarith
      have hlog : Real.log M - Real.log m ≤ M / m - 1 := by
        rw [← Real.log_div (ne_of_gt (by linarith)) hmpos.ne']
        exact Real.log_le_sub_one_of_pos (div_pos (by linarith) hmpos)
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have h2 : ((m : ℝ) - 1) * (M / m) ≤ M := by
        rw [mul_div_assoc', div_le_iff₀ hmpos]; nlinarith
      have : ((m : ℝ) - 1) * (Real.log M - Real.log m) ≤ M := by
        calc ((m : ℝ) - 1) * (Real.log M - Real.log m) ≤ ((m : ℝ) - 1) * (M / m - 1) :=
              mul_le_mul_of_nonneg_left hlog (by linarith)
          _ ≤ M := by nlinarith
      nlinarith
  calc (M : ℝ) * (M - 1) / 2 * Real.log M - (M : ℝ) * (M + 1)
      = ∑ m ∈ Finset.range (M + 1), (((Finset.Ico 1 m).card : ℝ) * Real.log M - M) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, pair_count, Finset.sum_const,
          Finset.card_range]
        simp only [nsmul_eq_mul]; push_cast; ring
    _ ≤ _ := Finset.sum_le_sum h

lemma log_div_sq_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, ∑ d ∈ Finset.Ioc 0 N, Real.log d / (d : ℝ) ^ 2 ≤ C := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  refine ⟨2 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹,
    mul_nonneg (by norm_num) (tsum_nonneg (fun n => by positivity)), ?_⟩
  intro N
  calc ∑ d ∈ Finset.Ioc 0 N, Real.log d / (d : ℝ) ^ 2
      ≤ ∑ d ∈ Finset.Ioc 0 N, 2 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        apply Finset.sum_le_sum
        intro d hd
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
        have h1 := Real.log_le_rpow_div hd0.le (by norm_num : (0 : ℝ) < 1 / 2)
        have h2 : (d : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) / (d : ℝ) ^ 2 = 2 * ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          have e : (d : ℝ) ^ (3 / 2 : ℝ) = (d : ℝ) ^ 2 / (d : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (3 / 2 : ℝ) = 2 - 1 / 2 by norm_num, Real.rpow_sub hd0, Real.rpow_two]
          have hp : (0 : ℝ) < (d : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hd0 _
          rw [e]; field_simp
        rw [← h2]
        exact div_le_div_of_nonneg_right h1 (by positivity)
    _ = 2 * ∑ d ∈ Finset.Ioc 0 N, ((d : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [Finset.mul_sum]
    _ ≤ 2 * ∑' n : ℕ, ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact hs.sum_le_tsum _ (fun n _ => by positivity)

lemma G_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
    ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, Real.log (Nat.gcd k m) ≤ C * (M : ℝ) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := log_div_sq_bound
  refine ⟨C, hC0, fun M => ?_⟩
  -- f i j d = [d ∣ i+1] [d ∣ j+1] log d
  have step1 : ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range i,
      Real.log (Nat.gcd (1 + j) (i + 1)) ≤ ∑ d ∈ Finset.Ioc 0 M,
        (if d ∣ i + 1 then (1 : ℝ) else 0) * (if d ∣ j + 1 then (1 : ℝ) else 0) * Real.log d := by
    intro i hi j hj
    have hiM : i < M := Finset.mem_range.mp hi
    have hji : j < i := Finset.mem_range.mp hj
    have hg : Nat.gcd (1 + j) (i + 1) ∈ Finset.Ioc 0 M := Finset.mem_Ioc.mpr
      ⟨Nat.gcd_pos_of_pos_left _ (by omega), le_trans (Nat.gcd_le_right _ (by omega)) (by omega)⟩
    have := Finset.single_le_sum (f := fun d => (if d ∣ i + 1 then (1 : ℝ) else 0) *
        (if d ∣ j + 1 then (1 : ℝ) else 0) * Real.log d)
      (fun d _ => by
        apply mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
          (Real.log_natCast_nonneg d)) hg
    have h1 : Nat.gcd (1 + j) (i + 1) ∣ i + 1 := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd (1 + j) (i + 1) ∣ j + 1 := by
      rw [show j + 1 = 1 + j from Nat.add_comm j 1]; exact Nat.gcd_dvd_left _ _
    simpa [h1, h2] using this
  calc ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, Real.log (Nat.gcd k m)
      = ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range i, Real.log (Nat.gcd (1 + j) (i + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Finset.Ico_eq_empty_of_le (zero_le_one)]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    _ ≤ ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ d ∈ Finset.Ioc 0 M,
          (if d ∣ i + 1 then (1 : ℝ) else 0) * (if d ∣ j + 1 then (1 : ℝ) else 0) * Real.log d := by
        apply Finset.sum_le_sum
        intro i hi
        calc ∑ j ∈ Finset.range i, Real.log (Nat.gcd (1 + j) (i + 1))
            ≤ ∑ j ∈ Finset.range i, ∑ d ∈ Finset.Ioc 0 M,
                (if d ∣ i + 1 then (1 : ℝ) else 0) * (if d ∣ j + 1 then (1 : ℝ) else 0) *
                  Real.log d := Finset.sum_le_sum (step1 i hi)
          _ ≤ _ := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_subset_range.mpr (Finset.mem_range.mp hi).le
            · intro j _ _
              apply Finset.sum_nonneg
              intro d _
              apply mul_nonneg (mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
                (Real.log_natCast_nonneg d)
    _ = ∑ d ∈ Finset.Ioc 0 M, ((M / d : ℕ) : ℝ) ^ 2 * Real.log d := by
        calc ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ∑ d ∈ Finset.Ioc 0 M,
              (if d ∣ i + 1 then (1 : ℝ) else 0) * (if d ∣ j + 1 then (1 : ℝ) else 0) * Real.log d
            = ∑ i ∈ Finset.range M, ∑ d ∈ Finset.Ioc 0 M, ∑ j ∈ Finset.range M,
              (if d ∣ i + 1 then (1 : ℝ) else 0) * (if d ∣ j + 1 then (1 : ℝ) else 0) * Real.log d :=
              Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
          _ = ∑ d ∈ Finset.Ioc 0 M, ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
              (if d ∣ i + 1 then (1 : ℝ) else 0) * (if d ∣ j + 1 then (1 : ℝ) else 0) * Real.log d :=
              Finset.sum_comm
          _ = ∑ d ∈ Finset.Ioc 0 M, (∑ i ∈ Finset.range M, (if d ∣ i + 1 then (1 : ℝ) else 0)) *
              (∑ j ∈ Finset.range M, (if d ∣ j + 1 then (1 : ℝ) else 0)) * Real.log d := by
              apply Finset.sum_congr rfl
              intro d _
              rw [Finset.sum_mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro i _
              rw [Finset.sum_mul]
          _ = ∑ d ∈ Finset.Ioc 0 M, ((M / d : ℕ) : ℝ) ^ 2 * Real.log d := by
              apply Finset.sum_congr rfl
              intro d _
              rw [Finset.sum_boole, Nat.card_multiples]
              ring
    _ ≤ ∑ d ∈ Finset.Ioc 0 M, ((M : ℝ) / d) ^ 2 * Real.log d := by
        apply Finset.sum_le_sum
        intro d hd
        apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg d)
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) Nat.cast_div_le 2
    _ = (M : ℝ) ^ 2 * ∑ d ∈ Finset.Ioc 0 M, Real.log d / (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        rw [div_pow]; ring
    _ ≤ C * (M : ℝ) ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hC M) (by positivity)

open Filter Topology in
lemma inv_log_tendsto : Tendsto (fun M : ℕ => (Real.log M)⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop

open Filter Topology in
lemma u_tendsto (A : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA_lo : ∀ M : ℕ, 2 ≤ M →
      (M : ℝ) * (M - 1) / 2 * Real.log M - M * (M + 1) - C * M ^ 2 - Real.log 2 ≤ A M)
    (hA_hi : ∀ M : ℕ, 2 ≤ M → A M ≤ (M : ℝ) * (M - 1) / 2 * Real.log M + M ^ 2 * Real.log 2) :
    Tendsto (fun M : ℕ => A M / ((M : ℝ) ^ 2 * Real.log M)) atTop (𝓝 (1 / 2)) := by
  have hl := inv_log_tendsto
  have hm : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hs1 : Tendsto (fun M : ℕ => 1 / 2 - 1 / (M : ℝ) / 2 - (3 + C) * (Real.log M)⁻¹) atTop
      (𝓝 (1 / 2)) := by
    have := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hm.div_const 2)).sub
      (hl.const_mul (3 + C))
    simpa using this
  have hs2 : Tendsto (fun M : ℕ => 1 / 2 + Real.log 2 * (Real.log M)⁻¹) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hl.const_mul (Real.log 2))
    simpa using this
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs1 hs2
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hD : 0 < (M : ℝ) ^ 2 * Real.log M := by positivity
    rw [le_div_iff₀ hD]
    have e : (1 / 2 - 1 / (M : ℝ) / 2 - (3 + C) * (Real.log M)⁻¹) * ((M : ℝ) ^ 2 * Real.log M) =
        (M : ℝ) ^ 2 / 2 * Real.log M - (M : ℝ) / 2 * Real.log M - (3 + C) * M ^ 2 := by
      field_simp
    rw [e]
    have := hA_lo M hM
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hD : 0 < (M : ℝ) ^ 2 * Real.log M := by positivity
    rw [div_le_iff₀ hD]
    have e : (1 / 2 + Real.log 2 * (Real.log M)⁻¹) * ((M : ℝ) ^ 2 * Real.log M) =
        (M : ℝ) ^ 2 / 2 * Real.log M + M ^ 2 * Real.log 2 := by
      field_simp
    rw [e]
    have := hA_hi M hM
    nlinarith

open Filter Topology in
lemma rho_tendsto : Tendsto (fun M : ℕ => (((M - 1 : ℕ) : ℝ) ^ 2 * Real.log ((M - 1 : ℕ) : ℝ)) /
    ((M : ℝ) ^ 2 * Real.log M)) atTop (𝓝 1) := by
  have hl := inv_log_tendsto
  have hm : Tendsto (fun M : ℕ => 1 / (M : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hs1 : Tendsto (fun M : ℕ => (1 - 1 / (M : ℝ)) ^ 2 * (1 - Real.log 2 * (Real.log M)⁻¹))
      atTop (𝓝 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub hm).pow 2).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl.const_mul (Real.log 2)))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs1 tendsto_const_nhds
  · filter_upwards [Filter.eventually_ge_atTop 3] with M hM
    have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hD : 0 < (M : ℝ) ^ 2 * Real.log M := by positivity
    rw [le_div_iff₀ hD]
    have e : (1 - 1 / (M : ℝ)) ^ 2 * (1 - Real.log 2 * (Real.log M)⁻¹) *
        ((M : ℝ) ^ 2 * Real.log M) = ((M : ℝ) - 1) ^ 2 * (Real.log M - Real.log 2) := by
      field_simp
    rw [e]
    have h1 : Real.log M - Real.log 2 ≤ Real.log ((M : ℝ) - 1) := by
      rw [← Real.log_div (ne_of_gt (by linarith)) (by norm_num)]
      exact Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by norm_num)]; linarith)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · filter_upwards [Filter.eventually_ge_atTop 3] with M hM
    have hMR : (3 : ℝ) ≤ M := by exact_mod_cast hM
    have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hD : 0 < (M : ℝ) ^ 2 * Real.log M := by positivity
    rw [div_le_one hD]
    have h1 : Real.log ((M : ℝ) - 1) ≤ Real.log M := Real.log_le_log (by linarith) (by linarith)
    have h2 : 0 ≤ Real.log ((M : ℝ) - 1) := Real.log_nonneg (by linarith)
    have h3 : ((M : ℝ) - 1) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul h3 h1 h2 (by positivity)

open Filter Topology in
lemma final_limit (A : ℕ → ℝ) (T : ℕ → ℕ) (c0 C : ℝ) (hc0 : 0 < c0) (hC : 0 ≤ C)
    (hA_lo : ∀ M : ℕ, 2 ≤ M →
      (M : ℝ) * (M - 1) / 2 * Real.log M - M * (M + 1) - C * M ^ 2 - Real.log 2 ≤ A M)
    (hA_hi : ∀ M : ℕ, 2 ≤ M → A M ≤ (M : ℝ) * (M - 1) / 2 * Real.log M + M ^ 2 * Real.log 2)
    (hTpos : ∀ M : ℕ, 2 ≤ M → 0 < T M)
    (hT : Tendsto (fun M : ℕ => (T M : ℝ) / ((M : ℝ) ^ 2 * Real.log M)) atTop (𝓝 c0)) :
    Tendsto (fun M : ℕ => A (M - 1) / T M) atTop (𝓝 (1 / (2 * c0))) ∧
    Tendsto (fun M : ℕ => A M / T (M - 1)) atTop (𝓝 (1 / (2 * c0))) := by
  have hu := u_tendsto A C hC hA_lo hA_hi
  have hu1 : Tendsto (fun M : ℕ => A (M - 1) /
      (((M - 1 : ℕ) : ℝ) ^ 2 * Real.log ((M - 1 : ℕ) : ℝ))) atTop (𝓝 (1 / 2)) :=
    hu.comp (Filter.tendsto_sub_atTop_nat 1)
  have hT1 : Tendsto (fun M : ℕ => (T (M - 1) : ℝ) /
      (((M - 1 : ℕ) : ℝ) ^ 2 * Real.log ((M - 1 : ℕ) : ℝ))) atTop (𝓝 c0) :=
    hT.comp (Filter.tendsto_sub_atTop_nat 1)
  have hρ := rho_tendsto
  have hDne : ∀ M : ℕ, 2 ≤ M → (M : ℝ) ^ 2 * Real.log M ≠ 0 := by
    intro M hM
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    positivity
  constructor
  · have := (hu1.mul hρ).div hT hc0.ne'
    rw [show (1 : ℝ) / (2 * c0) = 1 / 2 * 1 / c0 by field_simp]
    apply this.congr'
    filter_upwards [Filter.eventually_ge_atTop 3] with M hM
    have hD := hDne M (by omega)
    have hD1 := hDne (M - 1) (by omega)
    have hTM : (T M : ℝ) ≠ 0 := by exact_mod_cast (hTpos M (by omega)).ne'
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hM10 : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
      positivity
    have hlM : Real.log M ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < M))).ne'
    have hlM1 : Real.log ((M - 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < M - 1))).ne'
    simp only [Pi.div_apply]
    field_simp
  · have := hu.div (hT1.mul hρ) (by simpa using hc0.ne')
    rw [show (1 : ℝ) / (2 * c0) = 1 / 2 / (c0 * 1) by field_simp]
    apply this.congr'
    filter_upwards [Filter.eventually_ge_atTop 3] with M hM
    have hD := hDne M (by omega)
    have hD1 := hDne (M - 1) (by omega)
    have hTM : (T (M - 1) : ℝ) ≠ 0 := by exact_mod_cast (hTpos (M - 1) (by omega)).ne'
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    have hM10 : ((M - 1 : ℕ) : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M - 1)
      positivity
    have hlM : Real.log M ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < M))).ne'
    have hlM1 : Real.log ((M - 1 : ℕ) : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < M - 1))).ne'
    simp only [Pi.div_apply]
    field_simp

open Filter Topology in
lemma squeeze_n (f : ℕ → ℝ) (T : ℕ → ℕ) (A : ℕ → ℝ) (L : ℝ) (hTmono : Monotone T)
    (hTge : ∀ M, M ≤ T (M + 1))
    (hlo : Tendsto (fun M : ℕ => A (M - 1) / T M) atTop (𝓝 L))
    (hhi : Tendsto (fun M : ℕ => A M / T (M - 1)) atTop (𝓝 L))
    (hbound : ∀ M n : ℕ, 3 ≤ M → T (M - 1) < n → n ≤ T M →
      A (M - 1) / T M ≤ f n ∧ f n ≤ A M / T (M - 1)) :
    Tendsto f atTop (𝓝 L) := by
  classical
  have hex : ∀ n, ∃ M, n ≤ T M := fun n => ⟨n + 1, hTge n⟩
  have h1 : ∀ n, n ≤ T (Nat.find (hex n)) := fun n => Nat.find_spec (hex n)
  have h2 : ∀ n, 1 ≤ Nat.find (hex n) → T (Nat.find (hex n) - 1) < n := fun n h => by
    have := Nat.find_min (hex n) (show Nat.find (hex n) - 1 < Nat.find (hex n) by omega)
    omega
  have hMf : Tendsto (fun n => Nat.find (hex n)) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro K
    filter_upwards [Filter.eventually_gt_atTop (T K)] with n hn
    by_contra hlt
    rw [not_le] at hlt
    have := hTmono hlt.le
    have := h1 n
    omega
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.comp hMf) (hhi.comp hMf)
  · filter_upwards [hMf.eventually (Filter.eventually_ge_atTop 3)] with n hn
    exact (hbound _ n hn (h2 n (by omega)) (h1 n)).1
  · filter_upwards [hMf.eventually (Filter.eventually_ge_atTop 3)] with n hn
    exact (hbound _ n hn (h2 n (by omega)) (h1 n)).2

lemma sum_range_eq_Icc (M : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, g k m =
      ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Ico 1 m, g k m := by
  symm
  apply Finset.sum_subset
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_range]
    omega
  · intro x hx hx'
    simp only [Finset.mem_range] at hx
    simp only [Finset.mem_Icc, not_and_or, not_le] at hx'
    have : x ≤ 1 := by omega
    rw [Finset.Ico_eq_empty_of_le this, Finset.sum_empty]

open Filter Topology in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391714.main := by
  intro h1 h2
  obtain ⟨W, hW⟩ : ∃ W : ℕ → List ℕ, ∀ M, W M = (List.range (M + 1)).flatMap
      (fun m => (List.range' 1 (m - 1)).flatMap (fun k => cfList k m)) := ⟨_, fun M => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ M, T M = (W M).length := ⟨_, fun M => rfl⟩
  have hTmono : Monotone T := by
    apply monotone_nat_of_le_succ
    intro M
    rw [hT, hT, W_succ W hW, List.length_append]
    omega
  have hTge : ∀ M, M ≤ T (M + 1) := fun M => by rw [hT]; exact W_len_ge W hW M
  have hT2 : T 2 = 1 := by rw [hT, W_two W hW]; rfl
  have hTpos : ∀ M, 2 ≤ M → 0 < T M := fun M hM => by
    have := hTmono hM; omega
  set c0 : ℝ := 6 * Real.log 2 / Real.pi ^ 2 with hc0def
  have hc0 : 0 < c0 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hS : ∀ M, (T M : ℝ) = ∑ m ∈ Finset.Icc 2 M, ∑ k ∈ Finset.Ico 1 m,
      ((cfList k m).length : ℝ) := by
    intro M
    rw [hT, W_len W hW, ← sum_range_eq_Icc]
    push_cast
    rfl
  have hTlim : Tendsto (fun M : ℕ => (T M : ℝ) / ((M : ℝ) ^ 2 * Real.log M)) atTop (𝓝 c0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M1, hM1⟩ := h1 (ε / 2) (by linarith)
    obtain ⟨M2, hM2⟩ := h2 (ε / 2) (by linarith)
    refine ⟨max (max M1 M2) 2, fun M hM => ?_⟩
    have hM1' : M1 ≤ M := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM)
    have hM2' : M2 ≤ M := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM)
    have hM3 : 2 ≤ M := le_trans (le_max_right _ _) hM
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM3
    have hlogM : 0 < Real.log M := Real.log_pos (by linarith)
    have hD : 0 < (M : ℝ) ^ 2 * Real.log M := by positivity
    have l1 := hM1 M hM1'
    have l2 := hM2 M hM2'
    rw [← hS] at l1 l2
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : c0 - ε / 2 ≤ (T M : ℝ) / ((M : ℝ) ^ 2 * Real.log M) := by
        rw [le_div_iff₀ hD]; exact l1
      linarith
    · have : (T M : ℝ) / ((M : ℝ) ^ 2 * Real.log M) ≤ c0 + ε / 2 := by
        rw [div_le_iff₀ hD]; exact l2
      linarith
  obtain ⟨C, hC0, hC⟩ := G_bound
  have haT : ∀ M, a (T M) = (List.foldl (fun (p : ℕ × ℕ) (d : ℕ) => (d * p.1 + p.2, p.1)) (0, 1)
      (W M)).1 := by
    intro M
    show (hp (T M)).1 = _
    rw [hT, fold_W W hW M]
  have hsplit : ∀ M, ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m,
      (Real.log m - Real.log (Nat.gcd k m)) =
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, Real.log m -
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m, Real.log (Nat.gcd k m) := by
    intro M
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_sub_distrib]
  have hGnn : ∀ M, 0 ≤ ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Ico 1 m,
      Real.log (Nat.gcd k m) := fun M =>
    Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun k _ => Real.log_natCast_nonneg _))
  have hA_lo : ∀ M : ℕ, 2 ≤ M →
      (M : ℝ) * (M - 1) / 2 * Real.log M - M * (M + 1) - C * M ^ 2 - Real.log 2 ≤
        Real.log (a (T M)) := by
    intro M hM
    obtain ⟨_, _, h3, _⟩ := rows W hW M hM
    rw [haT, ← sub_nonneg]
    have := U_lower M
    have := hC M
    rw [hsplit] at h3
    linarith
  have hA_hi : ∀ M : ℕ, 2 ≤ M →
      Real.log (a (T M)) ≤ (M : ℝ) * (M - 1) / 2 * Real.log M + M ^ 2 * Real.log 2 := by
    intro M hM
    obtain ⟨_, _, _, h4⟩ := rows W hW M hM
    rw [haT]
    have := U_upper M (by omega)
    have := hGnn M
    rw [hsplit] at h4
    linarith
  obtain ⟨hlo, hhi⟩ := final_limit (fun M => Real.log (a (T M))) T c0 C hc0 hC0 hA_lo hA_hi
    hTpos hTlim
  have ha1 : ∀ n, 1 ≤ n → 1 ≤ a n := fun n hn => by
    have := a_mono W hW hn; rw [a_one] at this; exact this
  have hf : Tendsto (fun n : ℕ => Real.log (a n) / n) atTop (𝓝 (1 / (2 * c0))) := by
    refine squeeze_n (fun n : ℕ => Real.log (a n) / n) T (fun M => Real.log (a (T M))) _
      hTmono hTge hlo hhi ?_
    intro M n hM hlt hle
    have hT1 : 1 ≤ T (M - 1) := by have := hTmono (show 2 ≤ M - 1 by omega); omega
    have hn1 : 1 ≤ n := by omega
    have hmono1 : a (T (M - 1)) ≤ a n := a_mono W hW hlt.le
    have hmono2 : a n ≤ a (T M) := a_mono W hW hle
    have hp1 : (0 : ℝ) < a (T (M - 1)) := by exact_mod_cast (ha1 _ hT1)
    have hpn : (0 : ℝ) < a n := by exact_mod_cast (ha1 _ hn1)
    have hl1 : Real.log (a (T (M - 1))) ≤ Real.log (a n) :=
      Real.log_le_log hp1 (by exact_mod_cast hmono1)
    have hl2 : Real.log (a n) ≤ Real.log (a (T M)) :=
      Real.log_le_log hpn (by exact_mod_cast hmono2)
    have hl0 : 0 ≤ Real.log (a (T (M - 1))) := Real.log_nonneg (by exact_mod_cast (ha1 _ hT1))
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn1
    have hTMR : (n : ℝ) ≤ T M := by exact_mod_cast hle
    have hTM1R : (T (M - 1) : ℝ) ≤ n := by exact_mod_cast hlt.le
    have hT1R : (0 : ℝ) < T (M - 1) := by exact_mod_cast hT1
    constructor
    · calc Real.log (a (T (M - 1))) / T M ≤ Real.log (a (T (M - 1))) / n :=
            div_le_div_of_nonneg_left hl0 hnR hTMR
        _ ≤ Real.log (a n) / n := div_le_div_of_nonneg_right hl1 hnR.le
    · calc Real.log (a n) / n ≤ Real.log (a (T M)) / n := div_le_div_of_nonneg_right hl2 hnR.le
        _ ≤ Real.log (a (T M)) / T (M - 1) :=
            div_le_div_of_nonneg_left (le_trans hl0 (le_trans hl1 hl2)) hT1R hTM1R
  have hlevy : levy = Real.exp (1 / (2 * c0)) := by
    unfold levy
    congr 1
    rw [hc0def]
    have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [hlevy]
  have hexp := (Real.continuous_exp.tendsto _).comp hf
  apply hexp.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpn : (0 : ℝ) < a n := by exact_mod_cast (ha1 _ hn)
  simp only [Function.comp]
  rw [Real.rpow_def_of_pos hpn, mul_one_div]

end OMA.R_oeis_a391714_R1
