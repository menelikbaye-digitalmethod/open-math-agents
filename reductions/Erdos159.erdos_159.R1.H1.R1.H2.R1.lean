import OMAReductions.R_Erdos159_erdos_159_R1_H1_R1

/-!
# Degree-regime split for the integer-moment bound in Erdős 159

We reduce `OMA.R_Erdos159_erdos_159_R1_H1_R1.H2` by discharging the trivial `n = 1`
and `S = ∅` cases as well as the low-degree regime (`deg_S(x) + 1 ≤ Nat.sqrt n`),
where `|S| ≤ 16 n √n` already yields `|S|^2 ≤ 16^2 n^3` and hence `|S|^k ≤ A^k n^(2k-1)`
for all `k ≥ 2` and `A ≥ 16`. We then split the remaining `2 ≤ n`, `√n < deg_S(x) + 1`
regime into the high-degree (`∃ x ∈ S, n ≤ 4 * deg_S(x)`) and intermediate-degree
(`∀ x ∈ S, 4 * deg_S(x) < n`) cases and combine their exponents via monotonicity.
-/

namespace OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

private lemma empty_of_one {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (h1 : ¬ (completeGraph (Fin 1)).IsContained Gᶜ) : S = ∅ := by
  by_contra hne
  obtain ⟨x, _⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  apply h1
  refine ⟨⟨⟨fun _ => x, ?_⟩, ?_⟩⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro i j _
    exact Subsingleton.elim i j

private lemma le_of_pow_le_pow_left_nat {a b k : ℕ} (hk : k ≠ 0) (h : a ^ k ≤ b ^ k) :
    a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_ge hlt
  have hpow : ∀ m : ℕ, b ^ (m + 1) < a ^ (m + 1) := by
    intro m
    induction m with
    | zero => simpa using hba
    | succ m ih =>
      by_cases hb : b = 0
      · subst hb
        rw [zero_pow (Nat.succ_ne_zero _)]
        exact Nat.pow_pos (by omega)
      · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
        rw [pow_succ, pow_succ]
        calc
          b ^ (m + 1) * b < a ^ (m + 1) * b := Nat.mul_lt_mul_of_pos_right ih hb_pos
          _ < a ^ (m + 1) * a := Nat.mul_lt_mul_of_pos_left hba (Nat.pow_pos (by omega))
  rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
  exact Nat.not_le_of_lt (hpow m) h

private lemma card_pow_mono {s k1 A1 k A n : ℕ}
    (hk1 : 1 ≤ k1) (hkk : k1 ≤ k) (hAA : A1 ≤ A) (hn : 1 ≤ n)
    (h : s ^ k1 ≤ A1 ^ k1 * n ^ (2 * k1 - 1)) :
    s ^ k ≤ A ^ k * n ^ (2 * k - 1) := by
  have hk_ne : k1 ≠ 0 := by omega
  apply le_of_pow_le_pow_left_nat hk_ne
  have hexp : (2 * k1 - 1) * k ≤ (2 * k - 1) * k1 := by
    have e1 : (2 * k1 - 1) * k + k = 2 * k1 * k := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have e2 : (2 * k - 1) * k1 + k1 = 2 * k * k1 := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hmul : 2 * k1 * k = 2 * k * k1 := by ring
    omega
  calc
    (s ^ k) ^ k1 = (s ^ k1) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (A1 ^ k1 * n ^ (2 * k1 - 1)) ^ k := Nat.pow_le_pow_left h k
    _ = A1 ^ (k1 * k) * n ^ ((2 * k1 - 1) * k) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ A ^ (k * k1) * n ^ ((2 * k - 1) * k1) := by
      refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hn hexp)
      rw [mul_comm k1 k]
      exact Nat.pow_le_pow_left hAA _
    _ = (A ^ k * n ^ (2 * k - 1)) ^ k1 := by rw [mul_pow, ← pow_mul, ← pow_mul]

private lemma low_deg_bound {s d k A n : ℕ}
    (hk : 2 ≤ k) (hA : 16 ≤ A) (hn : 1 ≤ n)
    (hd : d + 1 ≤ Nat.sqrt n) (hs : s ≤ 16 * n * (d + 1)) :
    s ^ k ≤ A ^ k * n ^ (2 * k - 1) := by
  have h1 : s ≤ 16 * n * Nat.sqrt n := hs.trans (Nat.mul_le_mul_left _ hd)
  have hsq : s ^ 2 ≤ 16 ^ 2 * n ^ (2 * 2 - 1) := by
    calc
      s ^ 2 ≤ (16 * n * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = 16 ^ 2 * n ^ 2 * (Nat.sqrt n) ^ 2 := by ring
      _ ≤ 16 ^ 2 * n ^ 2 * n := by
        apply Nat.mul_le_mul_left
        rw [sq]
        exact Nat.sqrt_le n
      _ = 16 ^ 2 * n ^ (2 * 2 - 1) := by ring
  exact card_pow_mono (by decide) hk hA hn hsq

/-- High-degree case: some vertex in `S` has degree at least `n / 4` inside `S`. -/
def H1 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 2 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16*n*((S.filter (G.Adj x)).card+1) ∧
        (S.filter (G.Adj x)).card ≤ 2*(n-1) ∧
        Nat.sqrt n < (S.filter (G.Adj x)).card + 1) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      (∃ x ∈ S, n ≤ 4 * (S.filter (G.Adj x)).card) →
      S.card ^ k ≤ A ^ k * n ^ (2*k-1)

/-- Intermediate-degree case: every vertex in `S` has degree strictly between `√n - 1` and `n / 4`. -/
def H2 : Prop :=
  ∃ k A : ℕ, 1 ≤ k ∧ 1 ≤ A ∧
    ∀ (n m : ℕ) (G : SimpleGraph (Fin m)) (S : Finset (Fin m)), 2 ≤ n →
      ¬ (cycleGraph 4).IsContained G → ¬ (completeGraph (Fin n)).IsContained Gᶜ →
      (∀ x ∈ S, S.card ≤ 16*n*((S.filter (G.Adj x)).card+1) ∧
        Nat.sqrt n < (S.filter (G.Adj x)).card + 1 ∧
        4 * (S.filter (G.Adj x)).card < n) →
      (∀ B ⊆ S, ¬ G.IsNClique 3 B) →
      S.card ^ k ≤ A ^ k * n ^ (2*k-1)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R1_H1_R1.H2 := by
  rintro ⟨k1, A1, hk1, hA1, h1⟩ ⟨k2, A2, hk2, hA2, h2⟩
  refine ⟨max 2 (max k1 k2), max 16 (max A1 A2), by omega, by omega, ?_⟩
  intro n m G S hn hc4 hkn hdeg htri
  have hk_ge2 : 2 ≤ max 2 (max k1 k2) := le_max_left _ _
  have hA_ge16 : 16 ≤ max 16 (max A1 A2) := le_max_left _ _
  by_cases hn2 : 2 ≤ n
  · by_cases hlow : ∃ x ∈ S, (S.filter (G.Adj x)).card + 1 ≤ Nat.sqrt n
    · obtain ⟨x, hx, hdx⟩ := hlow
      exact low_deg_bound hk_ge2 hA_ge16 hn hdx (hdeg x hx).1
    · push Not at hlow
      by_cases hhigh : ∃ x ∈ S, n ≤ 4 * (S.filter (G.Adj x)).card
      · have hk1_le : k1 ≤ max 2 (max k1 k2) := le_trans (le_max_left _ _) (le_max_right _ _)
        have hA1_le : A1 ≤ max 16 (max A1 A2) := le_trans (le_max_left _ _) (le_max_right _ _)
        refine card_pow_mono hk1 hk1_le hA1_le hn (h1 n m G S hn2 hc4 hkn ?_ htri hhigh)
        intro x hx
        exact ⟨(hdeg x hx).1, (hdeg x hx).2, hlow x hx⟩
      · push Not at hhigh
        have hk2_le : k2 ≤ max 2 (max k1 k2) := le_trans (le_max_right _ _) (le_max_right _ _)
        have hA2_le : A2 ≤ max 16 (max A1 A2) := le_trans (le_max_right _ _) (le_max_right _ _)
        refine card_pow_mono hk2 hk2_le hA2_le hn (h2 n m G S hn2 hc4 hkn ?_ htri)
        intro x hx
        exact ⟨(hdeg x hx).1, hlow x hx, hhigh x hx⟩
  · have hn1 : n = 1 := by omega
    subst hn1
    have hS : S = ∅ := empty_of_one G S hkn
    rw [hS, Finset.card_empty, zero_pow (by omega)]
    exact Nat.zero_le _

end OMA.R_Erdos159_erdos_159_R1_H1_R1_H2_R1
