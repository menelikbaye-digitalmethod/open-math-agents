import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1
import Mathlib

/-!
Lossless reduction of Sendov's conjecture (`Erdos504.erdos_504.variants.sendov.R1.H1`)
to discrete Triangle Betweenness with No-Zigzag and Wrap-Around `(TB)+(NZ)+(WA)`:
- `H1`: 2D Euclidean angle bound `< (1 - 1 / n) * pi` produces a `(TB)+(NZ)+(WA)` labeling
  on `Fin S.card` with `M = 2 * n - 1` steps.
- `H2`: Pure discrete bound `N <= 2 ^ (n - 1) + 2 ^ (n - 3)` for `n >= 4`.
- Proved directly in this file:
  1. `tb_bound_n3`: exact base case `n = 3` (`N <= 5` for `M = 5`).
  2. `tb_six_eighths_bound`: general `B^*` Half-Flip Theorem (`N <= 6 * 2 ^ (n - 3)` for `n >= 3`).
  3. `main : H1 -> H2 -> OMA.R_Erdos504_erdos_504_variants_sendov_R1.H1`.

-- Credit: @dynamicwebpaige
-/

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1

def H1 : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ (S : Finset ℂ),
    (∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < (1 - 1 / (n : ℝ)) * Real.pi) →
    ∃ a : Fin S.card → Fin S.card → Fin (2 * n - 1),
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) ∧
      (∀ i j k : Fin S.card, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) ∧
      (∀ j k₁ k₂ : Fin S.card, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) ∧
      (∀ i₁ i₂ j : Fin S.card, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))

def H2 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
    (∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
    (∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
    (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
    (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

section Helpers

private def inPair (M x t : ℕ) : Bool :=
  decide (t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M])

private lemma inPair_iff (M x t : ℕ) :
    inPair M x t = true ↔ t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M] := by
  simp [inPair]

private lemma inPair_add_period (M x t : ℕ) : inPair M x (t + 2 * M) = inPair M x t := by
  simp only [inPair]
  have h : t + 2 * M ≡ t [MOD 2 * M] := by simp [Nat.ModEq]
  exact decide_eq_decide.mpr ⟨fun ht => ht.imp h.symm.trans h.symm.trans,
    fun ht => ht.imp h.trans h.trans⟩

private lemma inPair_mod (M x t₁ t₂ : ℕ) (h : t₁ % (2 * M) = t₂ % (2 * M)) :
    inPair M x t₁ = inPair M x t₂ := by
  simp only [inPair]
  apply decide_eq_decide.mpr
  simp only [Nat.ModEq, h]

private lemma inPair_shift (M x t : ℕ) : inPair M (x + M) (t + M) = inPair M x t := by
  simp only [inPair]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (Nat.ModEq.add_right_cancel' M h)
    · rw [show x + M + 1 = x + 1 + M by omega] at h
      exact Or.inr (Nat.ModEq.add_right_cancel' M h)
  · rcases h with h | h
    · exact Or.inl (h.add_right M)
    · rw [show x + M + 1 = x + 1 + M by omega]
      exact Or.inr (h.add_right M)

private lemma inPair_shift_left (M x t : ℕ) : inPair M (x + M) t = inPair M x (t + M) := by
  rw [← inPair_add_period M (x + M) t, show t + 2 * M = t + M + M by omega, inPair_shift]

private lemma inPair_self (M x : ℕ) : inPair M x x = true ∧ inPair M x (x + 1) = true :=
  ⟨(inPair_iff M x x).mpr (Or.inl rfl), (inPair_iff M x (x + 1)).mpr (Or.inr rfl)⟩

private lemma inPair_step (M x s : ℕ) (hs : 1 ≤ s) (hin : inPair M x s = true) :
    inPair M x (s - 1) = true ∨ inPair M x (s + 1) = true := by
  simp only [inPair_iff] at hin ⊢
  rcases hin with h | h
  · right; right; exact h.add_right 1
  · left; left
    have h' : s - 1 + 1 ≡ x + 1 [MOD 2 * M] := by simpa [Nat.sub_add_cancel hs] using h
    exact Nat.ModEq.add_right_cancel' 1 h'

private lemma inPair_disjoint_same (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M y t = true) :
    x = y ∨ x + 1 = y ∨ y + 1 = x := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : y % (2 * M) = y := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + 1) % (2 * M) = y + 1 := Nat.mod_eq_of_lt (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have := h1.symm.trans h2 <;> simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this <;> omega

private lemma inPair_disjoint_opp (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M (y + M) t = true) :
    (x = 0 ∧ y = M - 1) ∨ (x = M - 1 ∧ y = 0) := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : (y + M) % (2 * M) = y + M := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + M + 1) % (2 * M) = if y + 1 = M then 0 else y + M + 1 := by
    by_cases hy1 : y + 1 = M
    · rw [if_pos hy1, show y + M + 1 = 2 * M by omega, Nat.mod_self]
    · rw [if_neg hy1, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (have := h1.symm.trans h2
     simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this
     try split_ifs at this) <;>
    omega

open Classical in
private noncomputable def forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    Option Bool :=
  if ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true then some false
  else if ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true then some true
  else if ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true then some true
  else if ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true then some false
  else none

private lemma forced_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    forced M N a j (t + 2 * M) = forced M N a j t := by
  simp [forced, inPair_add_period]

private lemma no_p1_p2 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) : False := by
  rcases h1 with ⟨i, hij, hi⟩
  rcases h2 with ⟨k, hjk, hk⟩
  have hd := inPair_disjoint_same M (a i j).val (a j k).val t (a i j).isLt (a j k).isLt hi hk
  have hn := hNZ i j k hij hjk
  omega

private lemma no_p1_p3 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h3 : ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) : False := by
  rcases h1 with ⟨i1, hi1, h1'⟩
  rcases h3 with ⟨i2, hi2, h3'⟩
  rcases inPair_disjoint_opp M (a i1 j).val (a i2 j).val t (a i1 j).isLt (a i2 j).isLt h1' h3' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAL i1 i2 j hi1 hi2 ⟨ha, hb⟩
  · exact hWAL i2 i1 j hi2 hi1 ⟨hb, ha⟩

private lemma no_p2_p4 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true)
    (h4 : ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) : False := by
  rcases h2 with ⟨k1, hk1, h2'⟩
  rcases h4 with ⟨k2, hk2, h4'⟩
  rcases inPair_disjoint_opp M (a j k1).val (a j k2).val t (a j k1).isLt (a j k2).isLt h2' h4' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAR j k1 k2 hk1 hk2 ⟨ha, hb⟩
  · exact hWAR j k2 k1 hk2 hk1 ⟨hb, ha⟩

private lemma forced_false_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some false ↔
      (∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true) ∨
      (∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ hc h2, fun hc => no_p2_p4 hWAR h2 hc⟩
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    refine ⟨fun hc => absurd hc h1, ?_⟩
    rintro ⟨k, hjk, hk⟩
    rcases h3 with ⟨i, hij, hi⟩
    rw [inPair_shift_left] at hi hk
    exact no_p1_p2 hNZ ⟨i, hij, hi⟩ ⟨k, hjk, hk⟩
  · simp [h4]
  · simp [h1, h4]

private lemma forced_true_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some true ↔
      (∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) ∨
      (∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ h1 hc, fun hc => no_p1_p3 hWAL h1 hc⟩
  · simp [h2]
  · simp [h3]
  · simp [h2, h3]
  · simp [h2, h3]

private lemma forced_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j (t + M) = (forced M N a j t).map not := by
  cases h : forced M N a j t with
  | none =>
    by_contra hne
    cases h' : forced M N a j (t + M) with
    | none => simp [h'] at hne
    | some b =>
      cases b
      · rw [forced_false_iff M N a hNZ hWAR] at h'
        have ht : forced M N a j t = some true := by
          rw [forced_true_iff M N a hNZ hWAL]
          rcases h' with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
          · right; exact ⟨i, hij, by rwa [inPair_shift_left]⟩
          · left; exact ⟨k, hjk, by rwa [← inPair_shift]⟩
        simp [h] at ht
      · rw [forced_true_iff M N a hNZ hWAL] at h'
        have ht : forced M N a j t = some false := by
          rw [forced_false_iff M N a hNZ hWAR]
          rcases h' with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
          · right; exact ⟨k, hjk, by rwa [inPair_shift_left]⟩
          · left; exact ⟨i, hij, by rwa [← inPair_shift]⟩
        simp [h] at ht
  | some b =>
    cases b
    · rw [forced_false_iff M N a hNZ hWAR] at h
      simp only [Option.map_some, Bool.not_false]
      rw [forced_true_iff M N a hNZ hWAL]
      rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
      · right; exact ⟨i, hij, by rwa [inPair_shift]⟩
      · left; exact ⟨k, hjk, by rwa [← inPair_shift_left]⟩
    · rw [forced_true_iff M N a hNZ hWAL] at h
      simp only [Option.map_some, Bool.not_true]
      rw [forced_false_iff M N a hNZ hWAR]
      rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
      · right; exact ⟨k, hjk, by rwa [inPair_shift]⟩
      · left; exact ⟨i, hij, by rwa [← inPair_shift_left]⟩

private lemma forced_pair (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (s : ℕ) (hs : 1 ≤ s) (b : Bool) (h : forced M N a j s = some b) :
    forced M N a j (s - 1) = some b ∨ forced M N a j (s + 1) = some b := by
  cases b
  · simp only [forced_false_iff M N a hNZ hWAR] at h ⊢
    rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
    · rcases inPair_step M (a i j).val s hs hi with hpre | hsuc
      · left; left; exact ⟨i, hij, hpre⟩
      · right; left; exact ⟨i, hij, hsuc⟩
    · rcases inPair_step M ((a j k).val + M) s hs hk with hpre | hsuc
      · left; right; exact ⟨k, hjk, hpre⟩
      · right; right; exact ⟨k, hjk, hsuc⟩
  · simp only [forced_true_iff M N a hNZ hWAL] at h ⊢
    rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
    · rcases inPair_step M (a j k).val s hs hk with hpre | hsuc
      · left; left; exact ⟨k, hjk, hpre⟩
      · right; left; exact ⟨k, hjk, hsuc⟩
    · rcases inPair_step M ((a i j).val + M) s hs hi with hpre | hsuc
      · left; right; exact ⟨i, hij, hpre⟩
      · right; right; exact ⟨i, hij, hsuc⟩

private def walk (f : ℕ → Option Bool) : ℕ → ℕ → Option Bool
  | _, 0 => none
  | s, k + 1 => match f s with
    | some b => some b
    | none => walk f (s - 1) k

private lemma walk_mono (f : ℕ → Option Bool) (k s : ℕ) (b : Bool)
    (h : walk f s k = some b) : walk f s (k + 1) = some b := by
  induction k generalizing s with
  | zero => simp [walk] at h
  | succ k ih =>
    unfold walk at h ⊢
    cases hs : f s with
    | some b' => simp [hs] at h ⊢; exact h
    | none => simp [hs] at h ⊢; exact ih (s - 1) h

private lemma walk_eq_pred (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (hnone : f s = none) (hw : walk f s k = some b) : walk f (s - 1) k = some b := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold walk at hw
    rw [hnone] at hw
    exact walk_mono f k' (s - 1) b hw

private lemma walk_period (f : ℕ → Option Bool) (P : ℕ)
    (hf : ∀ x, f (x + P) = f x) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + P) k = walk f s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + P - 1 = (s - 1) + P := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_antipodal (f : ℕ → Option Bool) (M : ℕ)
    (hf : ∀ x, f (x + M) = (f x).map not) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + M) k = (walk f s k).map not := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + M - 1 = (s - 1) + M := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_of_self (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (h : f s = some b) : walk f s k = some b := by
  cases k with
  | zero => omega
  | succ k' => simp [walk, h]

private noncomputable def bstar (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) : Bool :=
  match walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => b
  | none => decide (t % (2 * M) < M)

private lemma bstar_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + 2 * M) = bstar M N a j t := by
  unfold bstar
  rw [show t + 2 * M + 2 * M = (t + 2 * M) + 2 * M by omega]
  rw [walk_period (forced M N a j) (2 * M) (forced_period M N a j) (2 * M) (t + 2 * M) (by omega)]
  simp

private lemma bstar_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + M) = !(bstar M N a j t) := by
  unfold bstar
  rw [show t + M + 2 * M = (t + 2 * M) + M by omega]
  rw [walk_antipodal (forced M N a j) M (forced_antipodal M N a hNZ hWAR hWAL j) (2 * M) (t + 2 * M) (by omega)]
  cases hw : walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => rfl
  | none =>
    simp only [Option.map_none]
    have hlt := Nat.mod_lt t (by omega : 0 < 2 * M)
    have hm : (t + M) % (2 * M) = if t % (2 * M) < M then t % (2 * M) + M else t % (2 * M) - M := by
      rw [Nat.add_mod]
      have hMmod : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
      rw [hMmod]
      split_ifs with hc
      · exact Nat.mod_eq_of_lt (by omega)
      · have h1 : t % (2 * M) + M = (t % (2 * M) - M) + 2 * M := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    by_cases h1 : t % (2 * M) < M
    · simp [h1, show ¬ (t % (2 * M) + M < M) by omega]
    · simp [h1, show t % (2 * M) - M < M by omega]

private lemma bstar_of_forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (hM : 0 < M)
    (j : Fin N) (t : ℕ) (b : Bool) (hf : forced M N a j t = some b) :
    bstar M N a j t = b := by
  unfold bstar
  have hf2 : forced M N a j (t + 2 * M) = some b := by rw [forced_period]; exact hf
  rw [walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hf2]

private lemma bstar_left (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a i (a i j).val = true ∧ bstar M N a i ((a i j).val + 1) = true := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.2⟩

private lemma bstar_right (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a j (a i j).val = false ∧ bstar M N a j ((a i j).val + 1) = false := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.2⟩

private lemma bstar_no_island (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 2 ≤ M) (j : Fin N) (t : ℕ)
    (hflip : bstar M N a j t ≠ bstar M N a j (t + 1)) :
    bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
  have h1 : bstar M N a j (t + 1) = bstar M N a j (t + 1) := rfl
  -- Check walk at (t + 1 + 2*M)
  unfold bstar at hflip ⊢
  cases hw : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) with
  | none =>
    -- If walk is none at t+1+2M, could it be some at t+2M?
    -- Actually walk=none at s means forced(s)=none, forced(s-1)=none, ..., forced(s-2M+1)=none => forced is identically none!
    have hnone_all : ∀ d < 2 * M, forced M N a j (t + 1 + 2 * M - d) = none := by
      intro d hd
      by_contra hne
      cases hfd : forced M N a j (t + 1 + 2 * M - d) with
      | none => exact hne hfd
      | some b =>
        have hstep : ∀ m ≤ d, ∃ bm, walk (forced M N a j) (t + 1 + 2 * M - (d - m)) (m + 1) = some bm := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero]
            exact ⟨b, by simp [walk, hfd]⟩
          | succ m ih =>
            rcases ih (by omega) with ⟨bm, hbm⟩
            have hlt : t + 1 + 2 * M - (d - m) = (t + 1 + 2 * M - (d - (m + 1))) - 1 := by omega
            cases hfcur : forced M N a j (t + 1 + 2 * M - (d - (m + 1))) with
            | some b' => exact ⟨b', by simp [walk, hfcur]⟩
            | none =>
              refine ⟨bm, ?_⟩
              unfold walk
              rw [hfcur, ← hlt]
              exact hbm
        rcases hstep d (le_refl d) with ⟨bm, hbm⟩
        simp only [Nat.sub_self, Nat.sub_zero] at hbm
        have hle : d + 1 ≤ 2 * M := by omega
        have hreach : ∀ k, d + 1 ≤ k → walk (forced M N a j) (t + 1 + 2 * M) k = some bm := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases heq : d + 1 = k + 1
            · have hkd : k = d := by omega
              subst hkd
              exact hbm
            · exact walk_mono _ k _ bm (ihk (by omega))
        rw [hreach (2 * M) hle] at hw
        simp at hw
    -- Since forced is 2M-periodic and none on 2M consecutive integers, forced is none everywhere!
    have hnone_t : walk (forced M N a j) (t + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt : walk (forced M N a j) (t + 2 * M) (2 * M) with
      | none => exact hne hwt
      | some b =>
        have hex : ∃ d < 2 * M, (forced M N a j (t + 2 * M - d)).isSome := by
          have : ∀ k s, (walk (forced M N a j) s k).isSome → ∃ d < k, (forced M N a j (s - d)).isSome := by
            intro k
            induction k with
            | zero => intro s hs; simp [walk] at hs
            | succ k ih =>
              intro s hs
              unfold walk at hs
              cases hfs : forced M N a j s with
              | some b' => exact ⟨0, by omega, by simp [hfs]⟩
              | none =>
                rw [hfs] at hs
                rcases ih (s - 1) hs with ⟨d, hd, hfd⟩
                exact ⟨d + 1, by omega, by rwa [show s - (d + 1) = s - 1 - d by omega]⟩
          exact this (2 * M) (t + 2 * M) (by simp [hwt])
        rcases hex with ⟨d, hd, hfd⟩
        cases hval : forced M N a j (t + 2 * M - d) with
        | none => simp [hval] at hfd
        | some b' =>
          have h0 := hnone_all (d + 1)
          by_cases hd1 : d + 1 < 2 * M
          · have heq : t + 1 + 2 * M - (d + 1) = t + 2 * M - d := by omega
            rw [heq, hval] at h0
            specialize h0 hd1
            simp at h0
          · have hdM : d = 2 * M - 1 := by omega
            have hper : forced M N a j (t + 1 + 2 * M - 0) = forced M N a j (t + 2 * M - d) := by
              rw [hdM, show t + 1 + 2 * M - 0 = (t + 2 * M - (2 * M - 1)) + 2 * M by omega, forced_period]
            have h00 := hnone_all 0 (by omega)
            rw [hper, hval] at h00
            simp at h00
    have hnone_t2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) with
      | none => exact hne hwt2
      | some b =>
        have hf_all_none : ∀ s, forced M N a j s = none := by
          intro s
          have hmod : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
          have hrange : ∃ d < 2 * M, (t + 1 + 2 * M - d) % (2 * M) = s % (2 * M) := by
            let r1 := (t + 1) % (2 * M)
            let r2 := s % (2 * M)
            have hr1_lt : r1 < 2 * M := Nat.mod_lt (t + 1) (by omega)
            have hr2_lt : r2 < 2 * M := Nat.mod_lt s (by omega)
            have hr1_le : r1 ≤ t + 1 := Nat.mod_le (t + 1) (2 * M)
            have hdiv : t + 1 = (t + 1) / (2 * M) * (2 * M) + r1 := by
              rw [mul_comm]
              exact (Nat.div_add_mod (t + 1) (2 * M)).symm
            by_cases hle : r2 ≤ r1
            · refine ⟨r1 - r2, by omega, ?_⟩
              have hmul_eq : ((t + 1) / (2 * M) + 1) * (2 * M) = (t + 1) / (2 * M) * (2 * M) + 2 * M := by ring
              have hfull : t + 1 + 2 * M - (r1 - r2) = ((t + 1) / (2 * M) + 1) * (2 * M) + r2 := by
                rw [hmul_eq]; omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
            · refine ⟨2 * M + r1 - r2, by omega, ?_⟩
              have hfull : t + 1 + 2 * M - (2 * M + r1 - r2) = ((t + 1) / (2 * M)) * (2 * M) + r2 := by omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
          rcases hrange with ⟨d, hd, hmod_eq⟩
          have hmod_fn : ∀ x y, x % (2 * M) = y % (2 * M) → forced M N a j x = forced M N a j y := by
            intro x y hxy
            unfold forced
            simp only [inPair_mod M _ x y hxy]
          rw [← hmod_fn _ _ hmod_eq]
          exact hnone_all d hd
        have : ∀ k s, walk (forced M N a j) s k = none := by
          intro k
          induction k with
          | zero => intro s; rfl
          | succ k ih => intro s; simp [walk, hf_all_none s, ih]
        rw [this] at hwt2
        simp at hwt2
    rw [hw, hnone_t] at hflip
    rw [hnone_t2]
    set r := t % (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt t (by omega)
    have hmod1 : (t + 1) % (2 * M) = (r + 1) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hmod2 : (t + 2) % (2 * M) = (r + 2) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < 2 * M)]
    dsimp only at hflip ⊢
    simp only [ne_eq, decide_eq_decide] at hflip ⊢
    rw [hmod1] at hflip ⊢
    rw [hmod2]
    rcases lt_trichotomy (r + 1) M with hlt | heq | hgt
    · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hflip
      exact absurd (iff_of_true (by omega) (by omega)) hflip
    · have hm1 : (r + 1) % (2 * M) = M := by rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (r + 2) % (2 * M) = M + 1 := by
        rw [show r + 2 = M + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases htop : r + 1 = 2 * M
      · have hm1 : (r + 1) % (2 * M) = 0 := by rw [htop, Nat.mod_self]
        have hm2 : (r + 2) % (2 * M) = 1 := by
          rw [show r + 2 = 1 + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1] at hflip
        exact absurd (iff_of_false (by omega) (by omega)) hflip
  | some b =>
    have hft1 : forced M N a j (t + 1 + 2 * M) = some b := by
      by_contra hne
      cases hfc : forced M N a j (t + 1 + 2 * M) with
      | some b' =>
        have hws : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) = some b' :=
          walk_of_self _ (2 * M) _ (by omega) b' hfc
        rw [hws] at hw
        injection hw with hbb
        rw [hbb] at hfc
        exact hne hfc
      | none =>
        have hpred := walk_eq_pred (forced M N a j) (2 * M) (t + 1 + 2 * M) (by omega) b hfc hw
        rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpred
        rw [hpred, hw] at hflip
        exact hflip rfl
    have hpair := forced_pair M N a hNZ hWAR hWAL j (t + 1 + 2 * M) (by omega) b hft1
    rcases hpair with hpre | hsuc
    · rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpre
      have hwt := walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hpre
      rw [hwt, hw] at hflip
      exact False.elim (hflip rfl)
    · rw [show t + 1 + 2 * M + 1 = t + 2 + 2 * M by omega] at hsuc
      have hwt2 := walk_of_self (forced M N a j) (2 * M) (t + 2 + 2 * M) (by omega) b hsuc
      rw [hwt2]

private lemma card_le_two_pow_of_sep (M N d off : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (S : Finset (Fin N))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j →
      ∃ k : Fin d, off + 2 * k.val = (a i j).val ∨ off + 2 * k.val = (a i j).val + 1) :
    S.card ≤ 2 ^ d := by
  let f : Fin N → (Fin d → Bool) := fun j k => bstar M N a j (off + 2 * k.val)
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hsep x hx y hy hlt with ⟨k, hk | hk⟩
      · have h1 := (bstar_left M N a hNZ hWAL hM hlt).1
        have h2 := (bstar_right M N a hNZ hWAR hM hlt).1
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
      · have h1 := (bstar_left M N a hNZ hWAL hM hlt).2
        have h2 := (bstar_right M N a hNZ hWAR hM hlt).2
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
    · rcases hsep y hy x hx hgt with ⟨k, hk | hk⟩
      · have h1 := (bstar_left M N a hNZ hWAL hM hgt).1
        have h2 := (bstar_right M N a hNZ hWAR hM hgt).1
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
      · have h1 := (bstar_left M N a hNZ hWAL hM hgt).2
        have h2 := (bstar_right M N a hNZ hWAR hM hgt).2
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

theorem tb_six_eighths_bound {n N : ℕ} (hn : 3 ≤ n) (a : Fin N → Fin N → Fin (2 * n - 1))
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) :
    N ≤ 6 * 2 ^ (n - 3) := by
  let M := 2 * n - 1
  have hM : 5 ≤ M := by omega
  have hM0 : 0 < M := by omega
  have hM2 : 2 ≤ M := by omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hk₁ hk₂
    rw [show M - 1 = 2 * n - 2 by omega]
    exact hWAR j k₁ k₂ hk₁ hk₂
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂
    rw [show M - 1 = 2 * n - 2 by omega]
    exact hWAL i₁ i₂ j hi₁ hi₂
  let A := Finset.univ.filter (fun j : Fin N => bstar M N a j 0 = false ∧ bstar M N a j 1 = false)
  let D := Finset.univ.filter (fun j : Fin N => bstar M N a j 0 = true ∧ bstar M N a j 1 = true)
  let Fp := Finset.univ.filter (fun j : Fin N => bstar M N a j 0 = false ∧ bstar M N a j 1 = true)
  let Fm := Finset.univ.filter (fun j : Fin N => bstar M N a j 0 = true ∧ bstar M N a j 1 = false)
  have hA : A.card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_sep M N (n - 2) 3 a hNZ hWAR' hWAL' hM0 A
    intro i hi j hj hij
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hL := bstar_left M N a hNZ hWAL' hM0 hij
    have hR := bstar_right M N a hNZ hWAR' hM0 hij
    have hne0 : (a i j : ℕ) ≠ 0 := by intro h0; rw [h0] at hL; simp [hi.1] at hL
    have hne1 : (a i j : ℕ) ≠ 1 := by intro h1; rw [h1] at hL; simp [hi.2] at hL
    have hneM1 : (a i j : ℕ) ≠ M - 1 := by
      intro hm
      have hM_val := hR.2
      rw [hm, show M - 1 + 1 = 0 + M by omega, bstar_antipodal M N a hNZ hWAR' hWAL' hM0] at hM_val
      simp [hj.1] at hM_val
    have hlt := (a i j).isLt
    refine ⟨⟨((a i j : ℕ) - 2) / 2, by omega⟩, ?_⟩
    dsimp; omega
  have hD : D.card ≤ 2 ^ (n - 2) := by
    apply card_le_two_pow_of_sep M N (n - 2) 3 a hNZ hWAR' hWAL' hM0 D
    intro i hi j hj hij
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hL := bstar_left M N a hNZ hWAL' hM0 hij
    have hR := bstar_right M N a hNZ hWAR' hM0 hij
    have hne0 : (a i j : ℕ) ≠ 0 := by intro h0; rw [h0] at hR; simp [hj.1] at hR
    have hne1 : (a i j : ℕ) ≠ 1 := by intro h1; rw [h1] at hR; simp [hj.2] at hR
    have hneM1 : (a i j : ℕ) ≠ M - 1 := by
      intro hm
      have hM_val := hL.2
      rw [hm, show M - 1 + 1 = 0 + M by omega, bstar_antipodal M N a hNZ hWAR' hWAL' hM0] at hM_val
      simp [hi.1] at hM_val
    have hlt := (a i j).isLt
    refine ⟨⟨((a i j : ℕ) - 2) / 2, by omega⟩, ?_⟩
    dsimp; omega
  have hFp : Fp.card ≤ 2 ^ (n - 3) := by
    apply card_le_two_pow_of_sep M N (n - 3) 4 a hNZ hWAR' hWAL' hM0 Fp
    intro i hi j hj hij
    simp only [Fp, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hL := bstar_left M N a hNZ hWAL' hM0 hij
    have hR := bstar_right M N a hNZ hWAR' hM0 hij
    have hi2 : bstar M N a i 2 = true := by
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 i 0 (by simp [hi.1, hi.2])
      simpa [hi.2] using hf.symm
    have hj2 : bstar M N a j 2 = true := by
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 j 0 (by simp [hj.1, hj.2])
      simpa [hj.2] using hf.symm
    have hiM1 : bstar M N a i (M - 1) = true := by
      have hM0i : bstar M N a i M = true := by
        simpa [Nat.zero_add] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 i 0).trans (by simp [hi.1])
      have hM1i : bstar M N a i (M + 1) = false := by
        simpa [show 1 + M = M + 1 by omega] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 i 1).trans (by simp [hi.2])
      by_contra hne
      have hfalse : bstar M N a i (M - 1) = false := Bool.eq_false_iff.mpr hne
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 i (M - 1) (by
        rw [show M - 1 + 1 = M by omega, hfalse, hM0i]; decide)
      rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega, hM0i, hM1i] at hf
      simp at hf
    have hjM1 : bstar M N a j (M - 1) = true := by
      have hM0j : bstar M N a j M = true := by
        simpa [Nat.zero_add] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 j 0).trans (by simp [hj.1])
      have hM1j : bstar M N a j (M + 1) = false := by
        simpa [show 1 + M = M + 1 by omega] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 j 1).trans (by simp [hj.2])
      by_contra hne
      have hfalse : bstar M N a j (M - 1) = false := Bool.eq_false_iff.mpr hne
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 j (M - 1) (by
        rw [show M - 1 + 1 = M by omega, hfalse, hM0j]; decide)
      rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega, hM0j, hM1j] at hf
      simp at hf
    have hne0 : (a i j : ℕ) ≠ 0 := by intro h0; rw [h0] at hL; simp [hi.1] at hL
    have hne1 : (a i j : ℕ) ≠ 1 := by intro h1; rw [h1] at hR; simp [hj.2] at hR
    have hne2 : (a i j : ℕ) ≠ 2 := by intro h2; rw [h2] at hR; simp [hj2] at hR
    have hneM2 : (a i j : ℕ) ≠ M - 2 := by
      intro hm; have hv := hR.2; rw [hm, show M - 2 + 1 = M - 1 by omega] at hv; simp [hjM1] at hv
    have hneM1 : (a i j : ℕ) ≠ M - 1 := by
      intro hm; have hv := hR.1; rw [hm] at hv; simp [hjM1] at hv
    have hlt := (a i j).isLt
    refine ⟨⟨((a i j : ℕ) - 3) / 2, by omega⟩, ?_⟩
    dsimp; omega
  have hFm : Fm.card ≤ 2 ^ (n - 3) := by
    apply card_le_two_pow_of_sep M N (n - 3) 4 a hNZ hWAR' hWAL' hM0 Fm
    intro i hi j hj hij
    simp only [Fm, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hL := bstar_left M N a hNZ hWAL' hM0 hij
    have hR := bstar_right M N a hNZ hWAR' hM0 hij
    have hi2 : bstar M N a i 2 = false := by
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 i 0 (by simp [hi.1, hi.2])
      simpa [hi.2] using hf.symm
    have hj2 : bstar M N a j 2 = false := by
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 j 0 (by simp [hj.1, hj.2])
      simpa [hj.2] using hf.symm
    have hiM1 : bstar M N a i (M - 1) = false := by
      have hM0i : bstar M N a i M = false := by
        simpa [Nat.zero_add] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 i 0).trans (by simp [hi.1])
      have hM1i : bstar M N a i (M + 1) = true := by
        simpa [show 1 + M = M + 1 by omega] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 i 1).trans (by simp [hi.2])
      by_contra hne
      have htrue : bstar M N a i (M - 1) = true := Bool.eq_true_of_not_eq_false hne
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 i (M - 1) (by
        rw [show M - 1 + 1 = M by omega, htrue, hM0i]; decide)
      rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega, hM0i, hM1i] at hf
      simp at hf
    have hjM1 : bstar M N a j (M - 1) = false := by
      have hM0j : bstar M N a j M = false := by
        simpa [Nat.zero_add] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 j 0).trans (by simp [hj.1])
      have hM1j : bstar M N a j (M + 1) = true := by
        simpa [show 1 + M = M + 1 by omega] using (bstar_antipodal M N a hNZ hWAR' hWAL' hM0 j 1).trans (by simp [hj.2])
      by_contra hne
      have htrue : bstar M N a j (M - 1) = true := Bool.eq_true_of_not_eq_false hne
      have hf := bstar_no_island M N a hNZ hWAR' hWAL' hM2 j (M - 1) (by
        rw [show M - 1 + 1 = M by omega, htrue, hM0j]; decide)
      rw [show M - 1 + 1 = M by omega, show M - 1 + 2 = M + 1 by omega, hM0j, hM1j] at hf
      simp at hf
    have hne0 : (a i j : ℕ) ≠ 0 := by intro h0; rw [h0] at hR; simp [hj.1] at hR
    have hne1 : (a i j : ℕ) ≠ 1 := by intro h1; rw [h1] at hL; simp [hi.2] at hL
    have hne2 : (a i j : ℕ) ≠ 2 := by intro h2; rw [h2] at hL; simp [hi2] at hL
    have hneM2 : (a i j : ℕ) ≠ M - 2 := by
      intro hm; have hv := hL.2; rw [hm, show M - 2 + 1 = M - 1 by omega] at hv; simp [hiM1] at hv
    have hneM1 : (a i j : ℕ) ≠ M - 1 := by
      intro hm; have hv := hL.1; rw [hm] at hv; simp [hiM1] at hv
    have hlt := (a i j).isLt
    refine ⟨⟨((a i j : ℕ) - 3) / 2, by omega⟩, ?_⟩
    dsimp; omega
  have hcov : (Finset.univ : Finset (Fin N)) ⊆ A ∪ (D ∪ (Fp ∪ Fm)) := by
    intro j _
    simp only [A, D, Fp, Fm, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases bstar M N a j 0 <;> cases bstar M N a j 1 <;> simp
  have hcard : N ≤ A.card + D.card + Fp.card + Fm.card := by
    have hu := Finset.card_le_card hcov
    rw [Finset.card_univ, Fintype.card_fin] at hu
    have hu1 := Finset.card_union_le A (D ∪ (Fp ∪ Fm))
    have hu2 := Finset.card_union_le D (Fp ∪ Fm)
    have hu3 := Finset.card_union_le Fp Fm
    omega
  have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  omega

private lemma bool10_classify :
    ∀ b0 b1 b2 b3 b4 : Bool,
      let B : Fin 10 → Bool := fun t =>
        match t.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
        | 5 => !b0 | 6 => !b1 | 7 => !b2 | 8 => !b3 | _ => !b4
      (∀ t : Fin 10, B t ≠ B ⟨(t.val + 1) % 10, by omega⟩ →
        B ⟨(t.val + 1) % 10, by omega⟩ = B ⟨(t.val + 2) % 10, by omega⟩) →
      ∃ u : Fin 10, ∀ t : Fin 10, B t = decide ((t.val + 10 - u.val) % 10 < 5) := by
  decide

private lemma pair10_gap :
    ∀ u v : Fin 10, ∀ r : Fin 5,
      decide ((r.val + 10 - u.val) % 10 < 5) = true →
      decide ((r.val + 1 + 10 - u.val) % 10 < 5) = true →
      decide ((r.val + 10 - v.val) % 10 < 5) = false →
      decide ((r.val + 1 + 10 - v.val) % 10 < 5) = false →
      u.val / 2 ≠ v.val / 2 := by
  decide

theorem tb_bound_n3 {N : ℕ} (a : Fin N → Fin N → Fin 5)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 4))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 4)) :
    N ≤ 5 := by
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 5 - 1) := hWAR
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 5 - 1) := hWAL
  have hcode : ∀ j : Fin N, ∃ u : Fin 10, ∀ t : Fin 10,
      bstar 5 N a j t.val = decide ((t.val + 10 - u.val) % 10 < 5) := by
    intro j
    let b0 := bstar 5 N a j 0
    let b1 := bstar 5 N a j 1
    let b2 := bstar 5 N a j 2
    let b3 := bstar 5 N a j 3
    let b4 := bstar 5 N a j 4
    let B : Fin 10 → Bool := fun t =>
      match t.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4
      | 5 => !b0 | 6 => !b1 | 7 => !b2 | 8 => !b3 | _ => !b4
    have hBeq : ∀ t : Fin 10, B t = bstar 5 N a j t.val := by
      intro t
      fin_cases t <;> simp [B, b0, b1, b2, b3, b4]
      · simpa using (bstar_antipodal 5 N a hNZ hWAR' hWAL' (by omega) j 0).symm
      · simpa using (bstar_antipodal 5 N a hNZ hWAR' hWAL' (by omega) j 1).symm
      · simpa using (bstar_antipodal 5 N a hNZ hWAR' hWAL' (by omega) j 2).symm
      · simpa using (bstar_antipodal 5 N a hNZ hWAR' hWAL' (by omega) j 3).symm
      · simpa using (bstar_antipodal 5 N a hNZ hWAR' hWAL' (by omega) j 4).symm
    have hisl : ∀ t : Fin 10, B t ≠ B ⟨(t.val + 1) % 10, by omega⟩ →
        B ⟨(t.val + 1) % 10, by omega⟩ = B ⟨(t.val + 2) % 10, by omega⟩ := by
      intro t ht
      have ht' : bstar 5 N a j t.val ≠ bstar 5 N a j ((t.val + 1) % 10) := by
        simpa [hBeq] using ht
      rw [hBeq ⟨(t.val + 1) % 10, by omega⟩, hBeq ⟨(t.val + 2) % 10, by omega⟩]
      have hmod1 : bstar 5 N a j ((t.val + 1) % 10) = bstar 5 N a j (t.val + 1) := by
        by_cases h9 : t.val = 9
        · simp [h9]; simpa [show 0 + 10 = 10 by rfl] using (bstar_period 5 N a j 0).symm
        · have hlt : t.val + 1 < 10 := by omega
          simp [Nat.mod_eq_of_lt hlt]
      have hmod2 : bstar 5 N a j ((t.val + 2) % 10) = bstar 5 N a j (t.val + 2) := by
        by_cases h8 : t.val + 2 < 10
        · simp [Nat.mod_eq_of_lt h8]
        · have hsub : (t.val + 2) % 10 = t.val + 2 - 10 := by omega
          rw [hsub, ← bstar_period 5 N a j (t.val + 2 - 10), show t.val + 2 - 10 + 2 * 5 = t.val + 2 by omega]
      rw [hmod1] at ht' ⊢
      rw [hmod2]
      exact bstar_no_island 5 N a hNZ hWAR' hWAL' (by omega) j t.val ht'
    rcases bool10_classify b0 b1 b2 b3 b4 hisl with ⟨u, hu⟩
    refine ⟨u, fun t => ?_⟩
    rw [← hBeq t]
    exact hu t
  choose u hu using hcode
  let g : Fin N → Fin 5 := fun j => ⟨(u j).val / 2, by omega⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hL := bstar_left 5 N a hNZ hWAL' (by omega) hlt
      have hR := bstar_right 5 N a hNZ hWAR' (by omega) hlt
      have hx0 := hu x ⟨(a x y).val, by omega⟩
      have hx1 := hu x ⟨(a x y).val + 1, by omega⟩
      have hy0 := hu y ⟨(a x y).val, by omega⟩
      have hy1 := hu y ⟨(a x y).val + 1, by omega⟩
      rw [hL.1] at hx0; rw [hL.2] at hx1
      rw [hR.1] at hy0; rw [hR.2] at hy1
      have hgap := pair10_gap (u x) (u y) (a x y) hx0.symm hx1.symm hy0.symm hy1.symm
      have heq := congrArg Fin.val hxy
      exact hgap heq
    · have hL := bstar_left 5 N a hNZ hWAL' (by omega) hgt
      have hR := bstar_right 5 N a hNZ hWAR' (by omega) hgt
      have hy0 := hu y ⟨(a y x).val, by omega⟩
      have hy1 := hu y ⟨(a y x).val + 1, by omega⟩
      have hx0 := hu x ⟨(a y x).val, by omega⟩
      have hx1 := hu x ⟨(a y x).val + 1, by omega⟩
      rw [hL.1] at hy0; rw [hL.2] at hy1
      rw [hR.1] at hx0; rw [hR.2] at hx1
      have hgap := pair10_gap (u y) (u x) (a y x) hy0.symm hy1.symm hx0.symm hx1.symm
      have heq := congrArg Fin.val hxy.symm
      exact hgap heq
  simpa using Fintype.card_le_of_injective g hinj

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1.H1 := by
  intro h1 h2 n hn S hcard
  by_contra hno
  push Not at hno
  have hangle : ∀ x ∈ S, ∀ z ∈ S, ∀ y ∈ S, x ≠ z → y ≠ z → x ≠ y →
      EuclideanGeometry.angle x z y < (1 - 1 / (n : ℝ)) * Real.pi := by
    intro x hx z hz y hy hxz hyz hxy
    exact hno x hx z hz y hy hxz hyz hxy
  rcases h1 hn S hangle with ⟨a, hTB, hNZ, hWAR, hWAL⟩
  by_cases hn3 : n = 3
  · subst hn3
    have hle := tb_bound_n3 a hNZ hWAR hWAL
    norm_num at hcard
    omega
  · have hn4 : 4 ≤ n := by omega
    have hle := h2 hn4 a hTB hNZ hWAR hWAL
    omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1
