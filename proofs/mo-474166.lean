import OMAStatements.S_mo_474166

/-!
# Proof of MathOverflow 474166 (Binomial-Free Algorithm for OEIS A329369)

Problem: Mikhail Kurkov's conjectured binomial-free algorithm `a1(n)` for OEIS A329369
(MathOverflow 474166), characterized by `a(0) = 1` and
`a(2^m (2k + 1)) = ∑_{j=0}^m C(m + 1, j) a(2^j k)` (Ehrenborg and Steingrimsson, Prop. 2.5).
Credit: @bdolan02

Proof overview:
1. Stripping trailing `1`-bits leaves `a` invariant because the recurrence at `m = 0` gives
   `a (2 * k + 1) = a k`. Hence `a n = a A0` where `A0 = (n + 1) / 2 ^ v₂(n + 1) - 1` is even.
2. For any even `A > 0` and fuel `f ≥ A`, `vals f A` records the 2-adic valuations of the
   iterated step `A ↦ (A / 2 ^ (v₂(A) + 1)) * 2 ^ v₂(A)`. Its reversal `v1` is nonempty,
   all entries are `≥ 1` and non-increasing, and the forward reconstruction
   `xVal v1 0 = 0`, `xVal v1 (i + 1) = 2 * xVal v1 i + 2 ^ (v1.getD i 0)` recovers `xVal v1 L = A0`
   with `2 ^ (v1.getD i 0) ∣ xVal v1 i`.
3. For any base vector `v3 : ℕ → ℕ`, iterating `jStep v3` for `j = 2, ..., A + 1` maintains
   by Pascal's identity (`Nat.choose_succ_succ`) that after step `j`,
   `v2 k = ∑ r < k - 1, (k - 1).choose r * v3 (j - k + r + 1)` for `3 ≤ k ≤ j`, and
   `v4 (m + 1) = ∑ r ≤ m, (m + 1).choose r * v3 (r + 1)` for `0 ≤ m ≤ A`.
4. By induction along `List.range v1.length`, at step `i` with `k_i = xVal v1 i / 2 ^ B_i`,
   `v3 (r + 1) = a (2 ^ r * k_i)` for `0 ≤ r ≤ B_i`, so `v4 (m + 1) = a (2 ^ m * (2 * k_i + 1))`
   for `0 ≤ m ≤ B_i`, and the final sum in `a1 n` equals `v4 (B_{L-1} + 1) = a (xVal v1 L) = a A0 = a n`.
-/

namespace OMA.P_mo_474166

open OMA.S_mo_474166

-- Section 1: Invariance of `a` under stripping trailing 1-bits

private lemma a_odd {a : ℕ → ℕ}
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k))
    (k : ℕ) : a (2 * k + 1) = a k := by
  have h := hrec 0 k
  simpa using h

private lemma a_strip_ones {a : ℕ → ℕ}
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k)) :
    ∀ r u : ℕ, a (2 ^ r * (2 * u + 1) - 1) = a (2 * u) := by
  intro r
  induction r with
  | zero =>
    intro u
    simp
  | succ r ih =>
    intro u
    have hpos : 1 ≤ 2 ^ r * (2 * u + 1) := Nat.mul_pos (by positivity) (by omega)
    have hEq : 2 ^ (r + 1) * (2 * u + 1) - 1 = 2 * (2 ^ r * (2 * u + 1) - 1) + 1 := by
      rw [pow_succ', mul_assoc]
      omega
    rw [hEq, a_odd hrec, ih u]

private lemma a_eq_a_A0 {a : ℕ → ℕ}
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k))
    (n : ℕ) :
    let A0 := (n + 1) / 2 ^ padicValNat 2 (n + 1) - 1
    Even A0 ∧ a n = a A0 := by
  set r := padicValNat 2 (n + 1)
  have hdvd : 2 ^ r ∣ n + 1 := pow_padicValNat_dvd
  have hnotdvd : ¬ 2 ^ (r + 1) ∣ n + 1 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_succ_padicValNat_not_dvd (Nat.succ_ne_zero n)
  set q := (n + 1) / 2 ^ r
  have hmul : 2 ^ r * q = n + 1 := Nat.mul_div_cancel' hdvd
  have hq_odd : Odd q := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2q with ⟨t, ht⟩
    apply hnotdvd
    refine ⟨t, ?_⟩
    rw [← hmul, ht, pow_succ]
    ring
  rcases hq_odd with ⟨u, hu⟩
  have hA0 : q - 1 = 2 * u := by omega
  refine ⟨⟨u, by omega⟩, ?_⟩
  have hn : n = 2 ^ r * (2 * u + 1) - 1 := by
    rw [← hu, hmul]
    omega
  rw [hA0, hn, a_strip_ones hrec r u]

-- Section 2: Pascal sum lemma for the inner `jStep` loop

private lemma pascal_step_sum (v3 : ℕ → ℕ) (j : ℕ) :
    ∀ k : ℕ, 3 ≤ k → k ≤ j →
      v3 (j - 2) + (k - 1) * v3 (j - 1) +
        ∑ s ∈ Finset.Ico 3 k, ∑ r ∈ Finset.range (s - 1), (s - 1).choose r * v3 (j - s + r) =
      ∑ r ∈ Finset.range (k - 1), (k - 1).choose r * v3 (j - k + 1 + r) := by
  intro k hk3 hkj
  induction k, hk3 using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hsub1 : j - 3 + 1 = j - 2 := by omega
    have hsub2 : j - 2 + 1 = j - 1 := by omega
    rw [add_zero, hsub1, hsub2]
    simp only [Nat.choose_zero_right, one_mul, Nat.choose_one_right]
  | succ k hk3 ih =>
    have hkj' : k ≤ j := by omega
    have hIco : Finset.Ico 3 (k + 1) = insert k (Finset.Ico 3 k) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hk_not : k ∉ Finset.Ico 3 k := by simp
    rw [hIco, Finset.sum_insert hk_not]
    have hsplit :
        v3 (j - 2) + (k + 1 - 1) * v3 (j - 1) +
          ((∑ r ∈ Finset.range (k - 1), (k - 1).choose r * v3 (j - k + r)) +
            ∑ s ∈ Finset.Ico 3 k, ∑ r ∈ Finset.range (s - 1), (s - 1).choose r * v3 (j - s + r)) =
        (v3 (j - 2) + (k - 1) * v3 (j - 1) +
          ∑ s ∈ Finset.Ico 3 k, ∑ r ∈ Finset.range (s - 1), (s - 1).choose r * v3 (j - s + r)) +
        v3 (j - 1) + ∑ r ∈ Finset.range (k - 1), (k - 1).choose r * v3 (j - k + r) := by
      have hk1 : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hk1]
      ring
    rw [hsplit, ih hkj']
    -- Now combine the two binomial sums using Pascal's identity!
    set m := k - 1 with hm_def
    have hm1 : 1 ≤ m := by omega
    have hkm : k + 1 - 1 = m + 1 := by omega
    rw [hkm]
    -- LHS = (∑ r < m, C(m, r) v3(j - k + 1 + r)) + v3(j - 1) + (∑ r < m, C(m, r) v3(j - k + r))
    -- Note j - k + 1 + (m - 1) = j - 1, and j - (k + 1) + 1 = j - k!
    have hbase : j - (k + 1) + 1 = j - k := by omega
    have hidx_eq : ∀ r : ℕ, j - k + 1 + r = j - k + (r + 1) := by intro r; omega
    -- Rewrite the first sum + v3(j - 1) as ∑ r < m + 1, C(m, r) * v3(j - k + 1 + r)? No:
    -- RHS = ∑ r < m + 1, C(m + 1, r) * v3(j - k + r)
    --     = C(m + 1, 0) * v3(j - k) + ∑ r < m, C(m + 1, r + 1) * v3(j - k + (r + 1))
    --     = v3(j - k) + ∑ r < m, (C(m, r) + C(m, r + 1)) * v3(j - k + r + 1)
    --     = v3(j - k) + (∑ r < m, C(m, r) * v3(j - k + r + 1)) + (∑ r < m, C(m, r + 1) * v3(j - k + r + 1))
    -- And the third term + v3(j - k) is:
    --   v3(j - k) + ∑ r < m - 1, C(m, r + 1) * v3(j - k + r + 1) + C(m, m) * v3(j - k + m)
    --   = (∑ r < m, C(m, r) * v3(j - k + r)) + v3(j - 1)!!
    have hRHS :
        ∑ r ∈ Finset.range (m + 1), (m + 1).choose r * v3 (j - (k + 1) + 1 + r) =
        v3 (j - k) +
          (∑ r ∈ Finset.range m, m.choose r * v3 (j - k + 1 + r)) +
          ∑ r ∈ Finset.range m, m.choose (r + 1) * v3 (j - k + 1 + r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, one_mul, hbase, add_zero]
      have hbody : ∀ r ∈ Finset.range m,
          (m + 1).choose (r + 1) * v3 (j - k + (r + 1)) =
          m.choose r * v3 (j - k + 1 + r) + m.choose (r + 1) * v3 (j - k + 1 + r) := by
        intro r _
        rw [Nat.choose_succ_succ, add_mul, hidx_eq r]
      rw [Finset.sum_congr rfl hbody, Finset.sum_add_distrib]
      ring
    have hshift :
        v3 (j - k) + ∑ r ∈ Finset.range m, m.choose (r + 1) * v3 (j - k + 1 + r) =
        v3 (j - 1) + ∑ r ∈ Finset.range m, m.choose r * v3 (j - k + r) := by
      have hL :
          ∑ r ∈ Finset.range m, m.choose (r + 1) * v3 (j - k + 1 + r) =
          (∑ r ∈ Finset.range (m - 1), m.choose (r + 1) * v3 (j - k + (r + 1))) + v3 (j - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, Finset.sum_range_succ]
        have htop : m - 1 + 1 = m := by omega
        have htop_idx : j - k + 1 + (m - 1) = j - 1 := by omega
        rw [htop, Nat.choose_self, one_mul, htop_idx]
        congr 1
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hidx_eq r]
      have hR :
          ∑ r ∈ Finset.range m, m.choose r * v3 (j - k + r) =
          (∑ r ∈ Finset.range (m - 1), m.choose (r + 1) * v3 (j - k + (r + 1))) + v3 (j - k) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, one_mul, add_zero, ← hm_eq]
      rw [hL, hR]
      ring
    rw [hRHS]
    omega

private lemma jStep_fold_spec (v3 : ℕ → ℕ) (v5₀ : ℕ → ℕ) :
    ∀ A : ℕ, 1 ≤ A →
      let r := (List.range A).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, v5₀)
      r.2.2 = r.1 ∧
      r.1 1 = v3 A ∧
      r.1 2 = v3 (A + 1) ∧
      (∀ k : ℕ, 3 ≤ k → k ≤ A + 1 →
        r.1 k = ∑ u ∈ Finset.range (k - 1), (k - 1).choose u * v3 (A + 2 - k + u)) ∧
      (∀ m : ℕ, m ≤ A →
        r.2.1 (m + 1) = ∑ u ∈ Finset.range (m + 1), (m + 1).choose u * v3 (u + 1)) := by
  intro A hA
  induction A, hA using Nat.le_induction with
  | base =>
    simp only [List.range_one, List.foldl_cons, List.foldl_nil, zero_add]
    dsimp [jStep]
    refine ⟨rfl, by simp, by simp, ?_, ?_⟩
    · intro k hk3 hk2; omega
    · intro m hm
      have hm01 : m = 0 ∨ m = 1 := by omega
      rcases hm01 with rfl | rfl
      · simp
      · simp only [Function.update_self]
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
  | succ A hA ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range A).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, v5₀)
    obtain ⟨hst_eq, hst1, hst2, hst_k, hst_v4⟩ := ih
    -- Evaluate jStep v3 st (A + 2)
    have hv2_1 : (jStep v3 st (A + 2)).1 1 = v3 (A + 1) := by
      simp [jStep]
    have hv2_2 : (jStep v3 st (A + 2)).1 2 = v3 (A + 2) := by
      simp [jStep]
    have hv2_k : ∀ k : ℕ, 3 ≤ k → k ≤ A + 2 →
        (jStep v3 st (A + 2)).1 k =
        ∑ u ∈ Finset.range (k - 1), (k - 1).choose u * v3 (A + 3 - k + u) := by
      intro k hk3 hkA
      have hne1 : k ≠ 1 := by omega
      have hne2 : k ≠ 2 := by omega
      simp only [jStep, if_neg hne1, if_neg hne2, if_pos (And.intro hk3 hkA)]
      rw [hst_eq, hst1, hst2]
      have hsum_congr :
          ∑ s ∈ Finset.Ico 3 k, st.1 s =
          ∑ s ∈ Finset.Ico 3 k, ∑ u ∈ Finset.range (s - 1), (s - 1).choose u * v3 (A + 2 - s + u) := by
        refine Finset.sum_congr rfl (fun s hs => ?_)
        have hs3 : 3 ≤ s := (Finset.mem_Ico.mp hs).1
        have hsk : s ≤ A + 1 := by have := (Finset.mem_Ico.mp hs).2; omega
        exact hst_k s hs3 hsk
      rw [hsum_congr]
      have hp := pascal_step_sum v3 (A + 2) k hk3 (by omega)
      have h1 : A + 2 - 2 = A := by omega
      have h2 : A + 2 - 1 = A + 1 := by omega
      have h3 : A + 2 - k + 1 = A + 3 - k := by omega
      rw [h1, h2] at hp
      rw [hp]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [h3]
    refine ⟨rfl, hv2_1, hv2_2, hv2_k, ?_⟩
    intro m hm
    by_cases hmeq : m = A + 1
    · subst hmeq
      change Function.update st.2.1 (A + 2) _ (A + 2) = _
      rw [Function.update_self]
      have hv2_1' : (jStep v3 st (A + 2)).1 1 = v3 (A + 1) := hv2_1
      have hv2_2' : (jStep v3 st (A + 2)).1 2 = v3 (A + 2) := hv2_2
      -- The updated value uses the new v2' = (jStep v3 st (A + 2)).1
      change (jStep v3 st (A + 2)).1 1 + (A + 2) * (jStep v3 st (A + 2)).1 2 +
        ∑ s ∈ Finset.Icc 3 (A + 2), (jStep v3 st (A + 2)).1 s = _
      rw [hv2_1', hv2_2']
      have hIcc_eq : Finset.Icc 3 (A + 2) = Finset.Ico 3 (A + 3) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hIcc_eq]
      have hsum_congr :
          ∑ s ∈ Finset.Ico 3 (A + 3), (jStep v3 st (A + 2)).1 s =
          ∑ s ∈ Finset.Ico 3 (A + 3),
            ∑ u ∈ Finset.range (s - 1), (s - 1).choose u * v3 (A + 3 - s + u) := by
        refine Finset.sum_congr rfl (fun s hs => ?_)
        have hs3 : 3 ≤ s := (Finset.mem_Ico.mp hs).1
        have hsA : s ≤ A + 2 := by have := (Finset.mem_Ico.mp hs).2; omega
        exact hv2_k s hs3 hsA
      rw [hsum_congr]
      have hp := pascal_step_sum v3 (A + 3) (A + 3) (by omega) (by omega)
      have h1 : A + 3 - 2 = A + 1 := by omega
      have h2 : A + 3 - 1 = A + 2 := by omega
      have h3 : A + 3 - (A + 3) + 1 = 1 := by omega
      rw [h1, h2] at hp
      rw [hp]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [h3, add_comm 1 u]
    · have hmA : m ≤ A := by omega
      have hne : m + 1 ≠ A + 2 := by omega
      change Function.update st.2.1 (A + 2) _ (m + 1) = _
      rw [Function.update_of_ne hne]
      exact hst_v4 m hmA

private lemma final_sum_eq_v4 (v3 : ℕ → ℕ) (v5₀ : ℕ → ℕ) (A : ℕ) (hA : 1 ≤ A) :
    let r := (List.range A).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, v5₀)
    (∑ s ∈ Finset.Icc 1 (A + 1), r.1 s) + A * r.1 2 = r.2.1 (A + 1) := by
  have hA_eq : A = (A - 1) + 1 := by omega
  -- Unfold the last step of the foldl to see r.2.1 (A + 1) explicitly
  have hfold :
      (List.range A).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, v5₀) =
      jStep v3 ((List.range (A - 1)).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, v5₀)) (A + 1) := by
    conv_lhs => rw [hA_eq, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hidx : A - 1 + 2 = A + 1 := by omega
    rw [hidx]
  dsimp only
  rw [hfold]
  set prev := (List.range (A - 1)).foldl (fun s t => jStep v3 s (t + 2)) ((fun _ => 0), v3, v5₀)
  change (∑ s ∈ Finset.Icc 1 (A + 1), (jStep v3 prev (A + 1)).1 s) +
      A * (jStep v3 prev (A + 1)).1 2 =
    Function.update prev.2.1 (A + 1)
      ((jStep v3 prev (A + 1)).1 1 + (A + 1) * (jStep v3 prev (A + 1)).1 2 +
        ∑ s ∈ Finset.Icc 3 (A + 1), (jStep v3 prev (A + 1)).1 s) (A + 1)
  rw [Function.update_self]
  have hIcc_split : Finset.Icc 1 (A + 1) = insert 1 (insert 2 (Finset.Icc 3 (A + 1))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : 1 ∉ insert 2 (Finset.Icc 3 (A + 1)) := by simp
  have h2_not : 2 ∉ Finset.Icc 3 (A + 1) := by simp
  rw [hIcc_split, Finset.sum_insert h1_not, Finset.sum_insert h2_not]
  ring

-- Section 3: Exact structure of `vals` and the forward reconstruction `xVal`

private def xVal (v1 : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 * xVal v1 i + 2 ^ (v1.getD i 0)

private lemma vals_succ_pos {f A : ℕ} (hf : 1 ≤ f) (hA : A ≠ 0) :
    vals f A = padicValNat 2 A :: vals (f - 1) (A / 2 ^ (padicValNat 2 A + 1) * 2 ^ padicValNat 2 A) := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' hf
  simp [vals, hA]

private lemma vals_eq_of_le :
    ∀ A f : ℕ, A ≤ f → vals f A = vals A A := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro f hAf
    by_cases hA0 : A = 0
    · subst hA0
      cases f <;> simp [vals]
    · have hf_pos : 1 ≤ f := by omega
      have hA_pos : 1 ≤ A := by omega
      rw [vals_succ_pos hf_pos hA0, vals_succ_pos hA_pos hA0]
      set B := padicValNat 2 A
      set A' := A / 2 ^ (B + 1) * 2 ^ B
      have hA'_lt : A' < A := by
        have hdiv : A / 2 ^ (B + 1) * 2 ^ (B + 1) ≤ A := Nat.div_mul_le_self A _
        have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by rw [pow_succ']
        have hmul2 : 2 * A' ≤ A := by
          dsimp [A']
          calc 2 * (A / 2 ^ (B + 1) * 2 ^ B) = A / 2 ^ (B + 1) * (2 * 2 ^ B) := by ring
            _ = A / 2 ^ (B + 1) * 2 ^ (B + 1) := by rw [← hpow]
            _ ≤ A := hdiv
        omega
      congr 1
      have h1 : vals (f - 1) A' = vals A' A' := ih A' hA'_lt (f - 1) (by omega)
      have h2 : vals (A - 1) A' = vals A' A' := ih A' hA'_lt (A - 1) (by omega)
      exact h1.trans h2.symm

private lemma xVal_append_singleton (l : List ℕ) (b : ℕ) :
    ∀ i ≤ l.length, xVal (l ++ [b]) i = xVal l i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [xVal]
    have hilt : i < l.length := by omega
    have hget : (l ++ [b]).getD i 0 = l.getD i 0 := by
      simp only [List.getD, List.getElem?_append_left hilt]
    rw [ih (by omega), hget]

private lemma vals_reverse_spec :
    ∀ A : ℕ, 0 < A → Even A →
      let v1 := (vals A A).reverse
      0 < v1.length ∧
      (∀ i, i < v1.length → 1 ≤ v1.getD i 0) ∧
      (∀ i, i + 1 < v1.length → v1.getD (i + 1) 0 ≤ v1.getD i 0) ∧
      (∀ i, i < v1.length → 2 ^ v1.getD i 0 ∣ xVal v1 i) ∧
      xVal v1 v1.length = A := by
  intro A
  induction A using Nat.strong_induction_on with
  | h A ih =>
    intro hA_pos hA_even
    set B := padicValNat 2 A
    have hB_ge1 : 1 ≤ B := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h2A : 2 ∣ A := even_iff_two_dvd.mp hA_even
      exact one_le_padicValNat_of_dvd hA_pos.ne' h2A
    have hpowB_dvd : 2 ^ B ∣ A := pow_padicValNat_dvd
    have hpowB1_ndvd : ¬ 2 ^ (B + 1) ∣ A := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact pow_succ_padicValNat_not_dvd hA_pos.ne'
    set q := A / 2 ^ B
    have hAq : 2 ^ B * q = A := Nat.mul_div_cancel' hpowB_dvd
    have hq_odd : Odd q := by
      rw [Nat.odd_iff]
      by_contra hev
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      rcases h2q with ⟨t, ht⟩
      apply hpowB1_ndvd
      refine ⟨t, ?_⟩
      rw [← hAq, ht, pow_succ]
      ring
    rcases hq_odd with ⟨k, hk⟩
    have hAk : A = 2 ^ B * (2 * k + 1) := by rw [← hAq, hk]
    set A' := A / 2 ^ (B + 1) * 2 ^ B
    have hdiv_k : A / 2 ^ (B + 1) = k := by
      rw [hAk, pow_succ']
      have hpos : 0 < 2 * 2 ^ B := by positivity
      have h1 : 2 ^ B * (2 * k + 1) = (2 * 2 ^ B) * k + 2 ^ B := by ring
      rw [h1, Nat.mul_add_div hpos]
      have hlt : 2 ^ B < 2 * 2 ^ B := by
        have : 0 < 2 ^ B := by positivity
        omega
      rw [Nat.div_eq_of_lt hlt, add_zero]
    have hA'_eq : A' = 2 ^ B * k := by
      dsimp [A']; rw [hdiv_k, mul_comm]
    have hA_step : A = 2 * A' + 2 ^ B := by rw [hA'_eq, hAk]; ring
    have hA'_lt : A' < A := by
      have : 0 < 2 ^ B := by positivity
      omega
    have hvals_unfold : vals A A = B :: vals A' A' := by
      rw [vals_succ_pos hA_pos hA_pos.ne']
      congr 1
      exact vals_eq_of_le A' (A - 1) (by omega)
    by_cases hk0 : k = 0
    · have hA'0 : A' = 0 := by rw [hA'_eq, hk0, mul_zero]
      have hv1_eq : (vals A A).reverse = [B] := by
        rw [hvals_unfold, hA'0]
        simp [vals]
      dsimp only
      rw [hv1_eq]
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simpa using hB_ge1
      · intro i hi; simp at hi
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [xVal]
      · simp [xVal, hA_step, hA'0]
    · have hA'_pos : 0 < A' := by
        rw [hA'_eq]
        exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hk0)
      have hA'_even : Even A' := by
        rw [hA'_eq, even_iff_two_dvd]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) k
      obtain ⟨hl_pos, hl_ge1, hl_mono, hl_dvd, hl_end⟩ := ih A' hA'_lt hA'_pos hA'_even
      set l := (vals A' A').reverse
      have hv1_eq : (vals A A).reverse = l ++ [B] := by
        rw [hvals_unfold, List.reverse_cons]
      have hB_le_last : B ≤ l.getD (l.length - 1) 0 := by
        have hhead : ∃ tl, vals A' A' = padicValNat 2 A' :: tl :=
          ⟨vals (A' - 1) (A' / 2 ^ (padicValNat 2 A' + 1) * 2 ^ padicValNat 2 A'),
            vals_succ_pos hA'_pos hA'_pos.ne'⟩
        rcases hhead with ⟨tl, htl⟩
        have hl_last : l.getD (l.length - 1) 0 = padicValNat 2 A' := by
          have hl_eq : l = tl.reverse ++ [padicValNat 2 A'] := by
            dsimp [l]; rw [htl, List.reverse_cons]
          rw [hl_eq]
          simp [List.getD]
        rw [hl_last]
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have h2B_dvd_A' : 2 ^ B ∣ A' := by rw [hA'_eq]; exact dvd_mul_right _ _
        exact (padicValNat_dvd_iff_le hA'_pos.ne').mp h2B_dvd_A'
      dsimp only
      rw [hv1_eq]
      have hlen : (l ++ [B]).length = l.length + 1 := by simp
      refine ⟨by omega, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hlen] at hi
        by_cases hilt : i < l.length
        · have hget : (l ++ [B]).getD i 0 = l.getD i 0 := by
            simp only [List.getD, List.getElem?_append_left hilt]
          rw [hget]; exact hl_ge1 i hilt
        · have hieq : i = l.length := by omega
          subst hieq
          have hget : (l ++ [B]).getD l.length 0 = B := by simp [List.getD]
          rw [hget]; exact hB_ge1
      · intro i hi
        rw [hlen] at hi
        by_cases hilt : i + 1 < l.length
        · have hget1 : (l ++ [B]).getD i 0 = l.getD i 0 := by
            simp only [List.getD, List.getElem?_append_left (show i < l.length by omega)]
          have hget2 : (l ++ [B]).getD (i + 1) 0 = l.getD (i + 1) 0 := by
            simp only [List.getD, List.getElem?_append_left hilt]
          rw [hget1, hget2]; exact hl_mono i hilt
        · have hieq : i = l.length - 1 := by omega
          have hi1 : i + 1 = l.length := by omega
          have hget1 : (l ++ [B]).getD i 0 = l.getD (l.length - 1) 0 := by
            rw [hieq]
            simp only [List.getD, List.getElem?_append_left (show l.length - 1 < l.length by omega)]
          have hget2 : (l ++ [B]).getD (i + 1) 0 = B := by
            rw [hi1]; simp [List.getD]
          rw [hget1, hget2]; exact hB_le_last
      · intro i hi
        rw [hlen] at hi
        by_cases hilt : i < l.length
        · have hget : (l ++ [B]).getD i 0 = l.getD i 0 := by
            simp only [List.getD, List.getElem?_append_left hilt]
          rw [hget, xVal_append_singleton l B i (by omega)]
          exact hl_dvd i hilt
        · have hieq : i = l.length := by omega
          subst hieq
          have hget : (l ++ [B]).getD l.length 0 = B := by simp [List.getD]
          rw [hget, xVal_append_singleton l B l.length (le_refl _), hl_end, hA'_eq]
          exact dvd_mul_right _ _
      · rw [hlen]
        simp only [xVal]
        have hget : (l ++ [B]).getD l.length 0 = B := by simp [List.getD]
        rw [hget, xVal_append_singleton l B l.length (le_refl _), hl_end, ← hA_step]

-- Section 4: Outer `iStep` loop invariant and main theorem

private lemma iStep_fold_spec {a : ℕ → ℕ} (ha0 : a 0 = 1)
    (hrec : ∀ m k : ℕ, a (2 ^ m * (2 * k + 1)) =
      ∑ j ∈ Finset.range (m + 1), (m + 1).choose j * a (2 ^ j * k))
    (v1 : List ℕ)
    (hv_ge1 : ∀ i, i < v1.length → 1 ≤ v1.getD i 0)
    (hv_mono : ∀ i, i + 1 < v1.length → v1.getD (i + 1) 0 ≤ v1.getD i 0)
    (hv_dvd : ∀ i, i < v1.length → 2 ^ v1.getD i 0 ∣ xVal v1 i) :
    ∀ t : ℕ, t ≤ v1.length →
      let st := (List.range t).foldl (iStep v1) ((fun _ => 0), (fun _ => 0), (fun _ => 0))
      (t < v1.length →
        ∀ r ≤ v1.getD t 0,
          (if t = 0 then (1 : ℕ) else st.2.1 (r + 1)) = a (2 ^ r * (xVal v1 t / 2 ^ v1.getD t 0))) ∧
      (1 ≤ t →
        let B := v1.getD (t - 1) 0
        (∑ s ∈ Finset.Icc 1 (B + 1), st.1 s) + B * st.1 2 = a (xVal v1 t)) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro _ r _
      simp [xVal, ha0]
    · intro h1; omega
  | succ t ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set prev := (List.range t).foldl (iStep v1) ((fun _ => 0), (fun _ => 0), (fun _ => 0))
    have ht_lt : t < v1.length := by omega
    have hprev_v3 := (ih (by omega)).1 ht_lt
    set B := v1.getD t 0
    have hB_ge1 : 1 ≤ B := hv_ge1 t ht_lt
    set v3 : ℕ → ℕ := if t = 0 then fun _ => 1 else prev.2.1
    have hv3_eq : ∀ r ≤ B, v3 (r + 1) = a (2 ^ r * (xVal v1 t / 2 ^ B)) := by
      intro r hr
      dsimp [v3]
      have h := hprev_v3 r hr
      split_ifs at h ⊢ <;> exact h
    set r_inner := (List.range B).foldl (fun s u => jStep v3 s (u + 2)) ((fun _ => 0), v3, prev.2.2)
    have hinner := jStep_fold_spec v3 prev.2.2 B hB_ge1
    set kt := xVal v1 t / 2 ^ B
    have hkt_mul : 2 ^ B * kt = xVal v1 t := Nat.mul_div_cancel' (hv_dvd t ht_lt)
    have hv4_eq : ∀ m ≤ B, r_inner.2.1 (m + 1) = a (2 ^ m * (2 * kt + 1)) := by
      intro m hm
      rw [hinner.2.2.2.2 m hm, hrec m kt]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjB : j ≤ B := by have := Finset.mem_range.mp hj; omega
      rw [hv3_eq j hjB]
    have hx_succ : xVal v1 (t + 1) = 2 ^ B * (2 * kt + 1) := by
      simp only [xVal]
      rw [← hkt_mul]
      ring
    refine ⟨?_, ?_⟩
    · intro ht1_lt r hr
      have hne0 : t + 1 ≠ 0 := Nat.succ_ne_zero t
      rw [if_neg hne0]
      change (iStep v1 prev t).2.1 (r + 1) = _
      dsimp only [iStep]
      rw [if_pos ht1_lt]
      set B' := v1.getD (t + 1) 0
      have hB'_le : B' ≤ B := hv_mono t ht1_lt
      have hm_le : r + B - B' ≤ B := by omega
      have hidx : r + 1 + B - B' = (r + B - B') + 1 := by omega
      rw [hidx]
      change r_inner.2.1 ((r + B - B') + 1) = _
      rw [hv4_eq (r + B - B') hm_le]
      -- Show 2 ^ (r + B - B') * (2 * kt + 1) = 2 ^ r * (xVal v1 (t + 1) / 2 ^ B')
      have hdiv_eq : xVal v1 (t + 1) / 2 ^ B' = 2 ^ (B - B') * (2 * kt + 1) := by
        rw [hx_succ]
        have hpow : 2 ^ B = 2 ^ B' * 2 ^ (B - B') := by
          rw [← pow_add, Nat.add_sub_of_le hB'_le]
        rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      rw [hdiv_eq, ← mul_assoc, ← pow_add]
      have hexp : r + B - B' = r + (B - B') := by omega
      rw [hexp]
    · intro _
      dsimp only
      have hsub : t + 1 - 1 = t := by omega
      rw [hsub]
      change (∑ s ∈ Finset.Icc 1 (B + 1), r_inner.1 s) + B * r_inner.1 2 = a (xVal v1 (t + 1))
      rw [final_sum_eq_v4 v3 prev.2.2 B hB_ge1, hv4_eq B (le_refl B), hx_succ]

end OMA.P_mo_474166

theorem OMA.solution : type_of% @OMA.S_mo_474166.main := by
  intro a ha0 hrec n
  obtain ⟨hA0_even, ha_eq⟩ := OMA.P_mo_474166.a_eq_a_A0 hrec n
  rw [ha_eq]
  unfold OMA.S_mo_474166.a1
  set A0 := (n + 1) / 2 ^ padicValNat 2 (n + 1) - 1
  by_cases hA0 : A0 = 0
  · rw [if_pos hA0, hA0, ha0]
  · rw [if_neg hA0]
    have hA0_pos : 0 < A0 := Nat.pos_of_ne_zero hA0
    obtain ⟨hv_pos, hv_ge1, hv_mono, hv_dvd, hv_end⟩ :=
      OMA.P_mo_474166.vals_reverse_spec A0 hA0_pos hA0_even
    set v1 := (OMA.S_mo_474166.vals A0 A0).reverse
    have hspec := OMA.P_mo_474166.iStep_fold_spec ha0 hrec v1 hv_ge1 hv_mono hv_dvd v1.length (le_refl _)
    have hfin := hspec.2 hv_pos
    rw [hv_end] at hfin
    exact hfin.symm
