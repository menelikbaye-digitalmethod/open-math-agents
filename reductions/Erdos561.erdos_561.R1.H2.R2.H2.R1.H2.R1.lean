import OMAReductions.R_Erdos561_erdos_561_R1_H2_R2_H2_R1

-- Reduction Erdos561.erdos_561.R1.H2.R2.H2.R1.H2.R1 of step Erdos561.erdos_561.R1.H2.R2.H2.R1.H2
-- Credit: @DavidZag

/-!
# Generalized Tutte-Berge separator and component-hubbing step

The parent reduction leaves the case `s >= 3`, `(a - 1) * s + 1 < t`, `not enoughPairs n m`,
and matching number strictly between `t` and `s + t - 1`. Since `s + t - 1` exceeds the
matching number, the parent reduction's Tutte-Berge partition theorem still supplies a
separator `S` and component partition `f : S^c -> C` with `|S| + sum_c floor(|V_c|/2) < s + t - 1`.

Here we split off all hosts admitting such a separator for which either:
1. `t - 1 <= |S|` (blue hubs in `S` already block `F(m)`, while `S \ H` plus components of
   size `>= 3` cannot fit `s` stars of `F(n)`), or
2. some arm lower bound `a >= 2` (`n i >= a`), active component subset `R`, and blue hub
   allocation `b : C -> N` satisfy `|S| + sum_{c in R} b_c + sum_{c not in R} floor(|V_c|/2) < t`
   and `sum_{c in R} floor((|V_c| - b_c) / (a + 1)) < s` (extending `partition_avoids` past the
   threshold `(a - 1) * s + 1 < t` and covering small/medium component budgets).

The second hypothesis is the remaining case where every Tutte-Berge separator below `s + t - 1`
violates both conditions.
The definitions of `edges`, `Matching`, `total`, `avoiding`, `enoughPairs`, and `fibre` are
those of `OMAReductions.R_Erdos561_erdos_561_R1_H2_R2`.
-/

open private edges Matching total avoiding enoughPairs fibre from OMAReductions.R_Erdos561_erdos_561_R1_H2_R2

namespace OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1

/-- Hosts admitting a Tutte-Berge separator below `s + t - 1` with either a large separator
(`t - 1 <= |S|`) or a valid component-hubbing allocation `(a, R, b)` are avoiding. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] {s t : ℕ}, 1 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ),
      (∀ i, 2 ≤ n i) → (∀ j, 1 ≤ m j) →
      ∀ G : SimpleGraph V,
        (∃ (S : Set V) (C : Type) (_ : Fintype C) (_ : DecidableEq C) (f : (Sᶜ : Set V) → C),
          (∀ u v : (Sᶜ : Set V), G.Adj u v → f u = f v) ∧
          S.ncard + (∑ c : C, (fibre f c).ncard / 2) < s + t - 1 ∧
          (t - 1 ≤ S.ncard ∨
            ∃ (a : ℕ) (R : Finset C) (b : C → ℕ),
              2 ≤ a ∧ (∀ i, a ≤ n i) ∧ (∀ c ∈ R, b c ≤ (fibre f c).ncard) ∧
              S.ncard + (∑ c ∈ R, b c) + (∑ c ∈ Finset.univ \ R, (fibre f c).ncard / 2) < t ∧
              ∑ c ∈ R, ((fibre f c).ncard - b c) / (a + 1) < s)) →
        avoiding G n m

/-- Remaining hosts in the parent step for which no Tutte-Berge separator below `s + t - 1`
admits a large separator or a valid component-hubbing allocation. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] {s t : ℕ}, 3 ≤ s → 1 ≤ t →
    ∀ (n : Fin s → ℕ) (m : Fin t → ℕ), Antitone n → Antitone m →
      (∀ i, 2 ≤ n i) → (∀ j, 1 ≤ m j) → (∃ j, m j = 1) → (∃ j, 2 ≤ m j) →
      (∀ a, 2 ≤ a → (∀ i, a ≤ n i) → (a - 1) * s + 1 < t) →
      ¬ enoughPairs n m →
      ∀ G : SimpleGraph V, edges G < total n m →
        (¬ ∃ M ≤ G, Matching M ∧ s + t - 1 ≤ edges M) →
        (∃ M ≤ G, Matching M ∧ t + 1 ≤ edges M) →
        (∀ (S : Set V) (C : Type) (_ : Fintype C) (_ : DecidableEq C) (f : (Sᶜ : Set V) → C),
          (∀ u v : (Sᶜ : Set V), G.Adj u v → f u = f v) →
          S.ncard + (∑ c : C, (fibre f c).ncard / 2) < s + t - 1 →
          ¬ (t - 1 ≤ S.ncard ∨
            ∃ (a : ℕ) (R : Finset C) (b : C → ℕ),
              2 ≤ a ∧ (∀ i, a ≤ n i) ∧ (∀ c ∈ R, b c ≤ (fibre f c).ncard) ∧
              S.ncard + (∑ c ∈ R, b c) + (∑ c ∈ Finset.univ \ R, (fibre f c).ncard / 2) < t ∧
              ∑ c ∈ R, ((fibre f c).ncard - b c) / (a + 1) < s)) →
        avoiding G n m

theorem main : H1 → H2 → OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1.H2 := by
  intro ha hb V _ s t hs ht n m hna hma hn hm hm1 hmBig hf hp G hG hno hmat
  by_cases hex : ∃ (S : Set V) (C : Type) (_ : Fintype C) (_ : DecidableEq C) (f : (Sᶜ : Set V) → C),
      (∀ u v : (Sᶜ : Set V), G.Adj u v → f u = f v) ∧
      S.ncard + (∑ c : C, (fibre f c).ncard / 2) < s + t - 1 ∧
      (t - 1 ≤ S.ncard ∨
        ∃ (a : ℕ) (R : Finset C) (b : C → ℕ),
          2 ≤ a ∧ (∀ i, a ≤ n i) ∧ (∀ c ∈ R, b c ≤ (fibre f c).ncard) ∧
          S.ncard + (∑ c ∈ R, b c) + (∑ c ∈ Finset.univ \ R, (fibre f c).ncard / 2) < t ∧
          ∑ c ∈ R, ((fibre f c).ncard - b c) / (a + 1) < s)
  · exact ha (by omega) ht n m hn hm G hex
  · exact hb hs ht n m hna hma hn hm hm1 hmBig hf hp G hG hno hmat (by
      intro S C iC dC f hfc hbud h
      exact hex ⟨S, C, iC, dC, f, hfc, hbud, h⟩)

end OMA.R_Erdos561_erdos_561_R1_H2_R2_H2_R1_H2_R1
