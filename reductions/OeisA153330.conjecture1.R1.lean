import FormalConjectures.OEIS.«153330»

-- Reduction OeisA153330.conjecture1.R1 of Collatz step differences — conjecture1
-- Credit: @Cameron-Lyons

/-!
# Symbolic 2-adic coalescence reduction for OEIS A153330 (Conjecture 1)

We establish the 2-adic symbolic coalescence mechanism underlying `a(n) = 0` (`collatzSteps (n + 1) = collatzSteps n`):
1. `two_adic_collatz_lift`: Whenever a residue `r` undergoes fewer than `K` even Collatz steps
   during its first `t` steps, every lift `2^K * m + r` follows the exact affine trajectory
   `3^(t - e) * 2^(K - e) * m + (collatzStep^[t]) r`, preserving step-by-step parities across all `m`
   and staying strictly above `1` (`≥ 2`) at all intermediate steps `j < t` for every `m ≥ 1`.
2. `a_eq_some_zero_of_coalesce`: Whenever `n` and `n + 1` coalesce at step `t` without hitting `1`
   at any step `j < t`, their stopping-time sets `{k | (collatzStep^[k]) _ = 1}` coincide, so
   termination of `n` forces `OeisA153330.a n = some 0`.
3. `thirty_two_class_witnesses`: Unconditionally certifies `8 / 32 = 25%` symbolic coalescence at `K = 5`.
4. `main`: Transfers any 2-adic level `K` with `> 2^(K - 1)` coalescing residues (`H1`; empirically
   `~0.524` at `K = 100` and `~0.724` at `K = 1000`) together with natural density zero of Collatz
   non-terminating integers (`H2`) to `1 / 2 < liminf_{n → ∞} #{i ≤ n | a(i) = some 0} / n`.
-/

namespace OMA.R_OeisA153330_conjecture1_R1

theorem evenSteps_mono {j t : ℕ} (hjt : j ≤ t) (r : ℕ) :
    ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card ≤
      ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hjt))

theorem evenSteps_le (t r : ℕ) :
    ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card ≤ t := by
  calc
    ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card
      ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

theorem evenSteps_succ (t r : ℕ) :
    ((Finset.range (t + 1)).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card =
      ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card +
        if (OeisA153330.collatzStep^[t]) r % 2 = 0 then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp [Finset.mem_filter, Finset.mem_range]
  · omega

theorem two_adic_collatz_lift {K r t : ℕ}
    (he : ∀ j < t,
      ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card < K)
    (m : ℕ) :
    (OeisA153330.collatzStep^[t]) (2 ^ K * m + r) =
      3 ^ (t - ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card) *
        2 ^ (K - ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card) * m +
      (OeisA153330.collatzStep^[t]) r := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    have ih_t := ih (fun j hj ↦ he j (Nat.lt_succ_of_lt hj))
    let e := ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card
    let x := (OeisA153330.collatzStep^[t]) r
    have het : e < K := he t (Nat.lt_succ_self t)
    have hle : e ≤ t := evenSteps_le t r
    have hkpow : 2 ^ (K - e) = 2 * 2 ^ (K - (e + 1)) := by
      rw [show K - e = (K - (e + 1)) + 1 by omega, pow_succ]
      ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih_t, evenSteps_succ]
    change OeisA153330.collatzStep (3 ^ (t - e) * 2 ^ (K - e) * m + x) =
      3 ^ (t + 1 - (e + if x % 2 = 0 then 1 else 0)) *
        2 ^ (K - (e + if x % 2 = 0 then 1 else 0)) * m +
      OeisA153330.collatzStep x
    by_cases hx : x % 2 = 0
    · have hmul : 3 ^ (t - e) * 2 ^ (K - e) * m = 2 * (3 ^ (t - e) * 2 ^ (K - (e + 1)) * m) := by
        rw [hkpow]
        ring
      have hpar : (3 ^ (t - e) * 2 ^ (K - e) * m + x) % 2 = 0 := by omega
      simp only [OeisA153330.collatzStep, hx, hpar, ↓reduceIte]
      rw [show t + 1 - (e + 1) = t - e by omega, hmul]
      omega
    · have hmul : 3 ^ (t - e) * 2 ^ (K - e) * m = 2 * (3 ^ (t - e) * 2 ^ (K - (e + 1)) * m) := by
        rw [hkpow]
        ring
      have hpar : ¬ (3 ^ (t - e) * 2 ^ (K - e) * m + x) % 2 = 0 := by omega
      simp only [OeisA153330.collatzStep, hx, hpar, ↓reduceIte, add_zero]
      rw [show t + 1 - e = (t - e) + 1 by omega, pow_succ]
      ring

theorem coalesce_of_residue_witness {K r t m : ℕ} (hm : 1 ≤ m)
    (he_lt : ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card < K)
    (he_eq : ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card =
      ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card)
    (hval : (OeisA153330.collatzStep^[t]) r = (OeisA153330.collatzStep^[t]) (r + 1)) :
    (∀ j < t,
      (OeisA153330.collatzStep^[j]) (2 ^ K * m + r) ≠ 1 ∧
      (OeisA153330.collatzStep^[j]) (2 ^ K * m + r + 1) ≠ 1) ∧
    (OeisA153330.collatzStep^[t]) (2 ^ K * m + r) =
      (OeisA153330.collatzStep^[t]) (2 ^ K * m + r + 1) := by
  have he1 : ∀ j < t,
      ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card < K :=
    fun j hj ↦ lt_of_le_of_lt (evenSteps_mono hj.le r) he_lt
  have he2 : ∀ j < t,
      ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card < K := by
    intro j hj
    calc
      ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card
        ≤ ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card :=
          evenSteps_mono hj.le (r + 1)
      _ = ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card :=
          he_eq.symm
      _ < K := he_lt
  have hshift : 2 ^ K * m + r + 1 = 2 ^ K * m + (r + 1) := by omega
  constructor
  · intro j hj
    have hj1 := two_adic_collatz_lift (fun i hi ↦ he1 i (lt_trans hi hj)) m
    have hj2 := two_adic_collatz_lift (fun i hi ↦ he2 i (lt_trans hi hj)) m
    let ej1 := ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card
    let ej2 := ((Finset.range j).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card
    have hlt1 : ej1 < K := he1 j hj
    have hlt2 : ej2 < K := he2 j hj
    have hp3_1 : 1 ≤ 3 ^ (j - ej1) := Nat.one_le_pow _ 3 (by decide)
    have hp3_2 : 1 ≤ 3 ^ (j - ej2) := Nat.one_le_pow _ 3 (by decide)
    have hp2_1 : 2 ≤ 2 ^ (K - ej1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ K - ej1 by omega)
    have hp2_2 : 2 ≤ 2 ^ (K - ej2) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ K - ej2 by omega)
    have hprod1 : 2 ≤ 3 ^ (j - ej1) * 2 ^ (K - ej1) * m :=
      Nat.mul_le_mul (Nat.mul_le_mul hp3_1 hp2_1) hm
    have hprod2 : 2 ≤ 3 ^ (j - ej2) * 2 ^ (K - ej2) * m :=
      Nat.mul_le_mul (Nat.mul_le_mul hp3_2 hp2_2) hm
    rw [hshift]
    change (OeisA153330.collatzStep^[j]) (2 ^ K * m + r) ≠ 1 ∧
      (OeisA153330.collatzStep^[j]) (2 ^ K * m + (r + 1)) ≠ 1
    rw [hj1, hj2]
    change 3 ^ (j - ej1) * 2 ^ (K - ej1) * m + (OeisA153330.collatzStep^[j]) r ≠ 1 ∧
      3 ^ (j - ej2) * 2 ^ (K - ej2) * m + (OeisA153330.collatzStep^[j]) (r + 1) ≠ 1
    omega
  · rw [hshift, two_adic_collatz_lift he1 m, two_adic_collatz_lift he2 m, he_eq, hval]

theorem a_eq_some_zero_of_coalesce {n t : ℕ} (hn : 1 ≤ n)
    (hbefore : ∀ j < t,
      (OeisA153330.collatzStep^[j]) n ≠ 1 ∧ (OeisA153330.collatzStep^[j]) (n + 1) ≠ 1)
    (hmerge : (OeisA153330.collatzStep^[t]) n = (OeisA153330.collatzStep^[t]) (n + 1))
    (hterm : ∃ k : ℕ, (OeisA153330.collatzStep^[k]) n = 1) :
    OeisA153330.a n = some 0 := by
  have hset :
      {k : ℕ | (OeisA153330.collatzStep^[k]) (n + 1) = 1} =
        {k : ℕ | (OeisA153330.collatzStep^[k]) n = 1} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    by_cases hkt : k < t
    · obtain ⟨hn1, hn2⟩ := hbefore k hkt
      exact iff_of_false hn2 hn1
    · rw [show k = (k - t) + t by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, hmerge]
  have hterm2 : ∃ k : ℕ, (OeisA153330.collatzStep^[k]) (n + 1) = 1 := by
    obtain ⟨k, hk⟩ := hterm
    exact ⟨k, (Set.ext_iff.mp hset k).mpr hk⟩
  have hs1 :
      OeisA153330.collatzSteps n =
        some (sInf {k : ℕ | (OeisA153330.collatzStep^[k]) n = 1}) := by
    rw [OeisA153330.collatzSteps, if_neg (by omega), if_pos hterm]
  have hs2 :
      OeisA153330.collatzSteps (n + 1) =
        some (sInf {k : ℕ | (OeisA153330.collatzStep^[k]) n = 1}) := by
    rw [OeisA153330.collatzSteps, if_neg (by omega), if_pos hterm2, hset]
  rw [OeisA153330.a, if_neg (by omega), hs2, hs1]
  simp

/-- Unconditional 2-adic coalescence certificate at `K = 5` (`8 / 32 = 25%` of all positive integers). -/
theorem thirty_two_class_witnesses :
    8 ≤ ((Finset.range 32).filter (fun r ↦
      0 < ((Finset.range 11).filter (fun t ↦
        ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card < 5 ∧
        ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card =
          ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card ∧
        (OeisA153330.collatzStep^[t]) r = (OeisA153330.collatzStep^[t]) (r + 1))).card)).card := by
  decide

/-- Existence of a 2-adic modulus `2^K` on which strictly more than half of the residue classes
`r < 2^K` symbolically coalesce with `r + 1` in equal steps and equal parity counts before
exhausting `K` divisions by `2` (empirically `~0.524` at `K = 100` and `~0.724` at `K = 1000`). -/
def H1 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧
    2 ^ (K - 1) < ((Finset.range (2 ^ K)).filter (fun r ↦
      0 < ((Finset.range (2 * K + 1)).filter (fun t ↦
        ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card < K ∧
        ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card =
          ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card ∧
        (OeisA153330.collatzStep^[t]) r = (OeisA153330.collatzStep^[t]) (r + 1))).card)).card

/-- Natural density zero of positive integers that fail to reach `1` under Collatz iteration. -/
def H2 : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦
      (Set.ncard {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1} : ℝ) /
        (n : ℝ))
    Filter.atTop (nhds 0)

theorem main : H1 → H2 → type_of% @OeisA153330.conjecture1 := by
  classical
  intro h1 h2
  obtain ⟨K, hK, hScard⟩ := h1
  let M : ℕ := 2 ^ K
  let S : Finset ℕ := (Finset.range M).filter (fun r ↦
    0 < ((Finset.range (2 * K + 1)).filter (fun t ↦
      ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card < K ∧
      ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) r % 2 = 0)).card =
        ((Finset.range t).filter (fun u ↦ (OeisA153330.collatzStep^[u]) (r + 1) % 2 = 0)).card ∧
      (OeisA153330.collatzStep^[t]) r = (OeisA153330.collatzStep^[t]) (r + 1))).card)
  have hS_gt : 2 ^ (K - 1) < S.card := hScard
  have hM2 : 2 ≤ M := by
    simpa [M] using Nat.pow_le_pow_right (by decide : 0 < 2) hK
  have hMsplit : M = 2 * 2 ^ (K - 1) := by
    dsimp only [M]
    conv_lhs => rw [show K = (K - 1) + 1 by omega, pow_succ]
    ring
  have h2S : M + 2 ≤ 2 * S.card := by omega
  have hSleM : S.card ≤ M := by
    calc
      S.card ≤ (Finset.range M).card := Finset.card_filter_le _ _
      _ = M := Finset.card_range M
  let u (n : ℕ) : ℝ :=
    (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0)).card : ℝ) / (n : ℝ)
  let bad (n : ℕ) : ℝ :=
    (((Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1)).card : ℝ) /
      (n : ℝ)
  have hbad_eq :
      bad = fun n : ℕ ↦
        (Set.ncard {i : ℕ | 1 ≤ i ∧ i ≤ n ∧ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1} : ℝ) /
          (n : ℝ) := by
    ext n
    dsimp only [bad]
    congr 2
    have hset_eq :
        ({i : ℕ | 1 ≤ i ∧ i ≤ n ∧ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1} : Set ℕ) =
          ↑((Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1)) := by
      ext i
      simp [Finset.mem_Icc, and_assoc]
    rw [hset_eq, Set.ncard_coe_finset]
  have h2' : Filter.Tendsto bad Filter.atTop (nhds 0) := by
    rw [hbad_eq]
    exact h2
  have hu_le_one : ∀ n : ℕ, u n ≤ 1 := by
    intro n
    dsimp only [u]
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hc : ((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0)).card ≤ n := by
        calc
          ((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0)).card
            ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
          _ = n := by rw [Nat.card_Icc]; omega
      exact div_le_one_of_le₀ (by exact_mod_cast hc) (Nat.cast_nonneg n)
  have hcount : ∀ n : ℕ, M ≤ n →
      (n / M - 1) * S.card ≤
        ((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0)).card +
          ((Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1)).card := by
    intro n hnM
    let Grid : Finset (ℕ × ℕ) := Finset.Ico 1 (n / M) ×ˢ S
    let f (p : ℕ × ℕ) : ℕ := M * p.1 + p.2
    have hinj : Set.InjOn f Grid := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_product.mp hp₁ with ⟨_, hr₁S⟩
      rcases Finset.mem_product.mp hp₂ with ⟨_, hr₂S⟩
      have hr₁ : p₁.2 < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁S).1
      have hr₂ : p₂.2 < M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂S).1
      have hdiv₁ : (p₁.2 + M * p₁.1) / M = p₁.1 := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hr₁, zero_add]
      have hdiv₂ : (p₂.2 + M * p₂.1) / M = p₂.1 := by
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hr₂, zero_add]
      have hmod₁ : (p₁.2 + M * p₁.1) % M = p₁.2 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁]
      have hmod₂ : (p₂.2 + M * p₂.1) % M = p₂.2 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₂]
      have hcomm : p₁.2 + M * p₁.1 = p₂.2 + M * p₂.1 := by
        dsimp only [f] at heq
        omega
      exact Prod.ext (by rw [← hdiv₁, hcomm, hdiv₂]) (by rw [← hmod₁, hcomm, hmod₂])
    have hsub :
        Grid.image f ⊆
          (Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0) ∪
            (Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨q, r⟩, hqr, rfl⟩
      rcases Finset.mem_product.mp hqr with ⟨hqIco, hrS⟩
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hqIco).1
      have hqlt : q < n / M := (Finset.mem_Ico.mp hqIco).2
      have hrlt : r < M := Finset.mem_range.mp (Finset.mem_filter.mp hrS).1
      have hlow : 1 ≤ M * q + r := by
        have : 1 * 1 ≤ M * q := Nat.mul_le_mul (by omega) hq1
        omega
      have hhigh : M * q + r ≤ n := by
        have hqle : M * (q + 1) ≤ M * (n / M) := Nat.mul_le_mul_left M (by omega)
        have hdivle : M * (n / M) ≤ n := Nat.mul_div_le n M
        have : M * (q + 1) = M * q + M := by ring
        omega
      have hIcc : M * q + r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hlow, hhigh⟩
      by_cases hterm : ∃ k : ℕ, (OeisA153330.collatzStep^[k]) (M * q + r) = 1
      · apply Finset.mem_union_left
        refine Finset.mem_filter.mpr ⟨hIcc, ?_⟩
        obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hrS).2
        obtain ⟨_, he_lt, he_eq, hval⟩ := Finset.mem_filter.mp ht_mem
        obtain ⟨hbefore, hmerge⟩ := coalesce_of_residue_witness hq1 he_lt he_eq hval
        exact a_eq_some_zero_of_coalesce hlow hbefore hmerge hterm
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hIcc, hterm⟩
    have hgrid_card : (Grid.image f).card = (n / M - 1) * S.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Nat.card_Ico]
    calc
      (n / M - 1) * S.card = (Grid.image f).card := hgrid_card.symm
      _ ≤ ((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0) ∪
            (Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1)).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0)).card +
            ((Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1)).card :=
          Finset.card_union_le _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hev_bad : ∀ᶠ n : ℕ in Filter.atTop, bad n < 1 / (8 * (M : ℝ)) :=
    h2'.eventually (gt_mem_nhds (by positivity))
  have hev_u : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / 2 + 1 / (8 * (M : ℝ)) ≤ u n := by
    filter_upwards [Filter.eventually_ge_atTop (16 * M * M), hev_bad] with n hn hbad
    have hnM : M ≤ n := by nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hq1 : 1 ≤ n / M :=
      (Nat.le_div_iff_mul_le (by omega : 0 < M)).mpr (by nlinarith)
    have hdiv_nat : M * (n / M) + n % M = n := Nat.div_add_mod n M
    have hmod_nat : n % M < M := Nat.mod_lt n (by omega)
    have hdiv_real : (M : ℝ) * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast hdiv_nat
    have hmod_real : ((n % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hmod_nat
    have hq_sub : (((n / M - 1 : ℕ) : ℝ)) = ((n / M : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hq1, Nat.cast_one]
    have h2S_real : (M : ℝ) + 1 ≤ 2 * (S.card : ℝ) := by
      have : M + 1 ≤ 2 * S.card := by omega
      exact_mod_cast this
    have hSleM_real : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hSleM
    have hS_nonneg : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg S.card
    have hn_real : 16 * (M : ℝ) * (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hM2_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have hcard_real :
        (((n / M - 1 : ℕ) : ℝ)) * (S.card : ℝ) ≤
          (((Finset.Icc 1 n).filter (fun i ↦ OeisA153330.a i = some 0)).card : ℝ) +
            (((Finset.Icc 1 n).filter (fun i ↦ ¬ ∃ k : ℕ, (OeisA153330.collatzStep^[k]) i = 1)).card : ℝ) := by
      exact_mod_cast hcount n hnM
    have hsum_ge : (1 : ℝ) / 2 + 1 / (4 * (M : ℝ)) ≤ u n + bad n := by
      dsimp only [u, bad]
      rw [← add_div, le_div_iff₀ hn_pos]
      have hstep1 :
          (n : ℝ) - 2 * (M : ℝ) ≤ (M : ℝ) * (((n / M - 1 : ℕ) : ℝ)) := by
        rw [hq_sub]
        linarith
      have hstep2 :
          ((n : ℝ) - 2 * (M : ℝ)) * ((M : ℝ) + 1) ≤
            2 * (M : ℝ) * ((((n / M - 1 : ℕ) : ℝ)) * (S.card : ℝ)) := by
        have hn2M : 0 ≤ (n : ℝ) - 2 * (M : ℝ) := by nlinarith
        nlinarith
      have hstep3 :
          ((1 : ℝ) / 2 + 1 / (4 * (M : ℝ))) * (n : ℝ) * (2 * (M : ℝ)) =
            (n : ℝ) * (M : ℝ) + (n : ℝ) / 2 := by
        field_simp
        ring
      nlinarith
    have hquarter : (1 : ℝ) / (4 * (M : ℝ)) = 2 * (1 / (8 * (M : ℝ))) := by ring
    linarith
  have hcobdd : Filter.atTop.IsCoboundedUnder (· ≥ ·) u :=
    Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := (1 : ℝ)) hu_le_one
  have hliminf : (1 : ℝ) / 2 + 1 / (8 * (M : ℝ)) ≤ Filter.atTop.liminf u :=
    Filter.le_liminf_of_le (hf := hcobdd) hev_u
  have hmargin : (0 : ℝ) < 1 / (8 * (M : ℝ)) := by positivity
  linarith

end OMA.R_OeisA153330_conjecture1_R1
