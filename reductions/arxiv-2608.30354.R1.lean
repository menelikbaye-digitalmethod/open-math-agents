import OMAStatements.S_arxiv_2608_30354
import Mathlib.Tactic

-- Reduction arxiv-2608.30354.R1 of Maximal anti-Ramsey problems for posets
-- Credit: @Corcholog
-- Proves that k <= 1 is vacuous for tree posets not isomorphic to Fin k, proves all a = 0 cases,
-- proves via an explicit k-layer rainbow coloring of middleLayers that every totally ordered
-- poset (and in particular every tree poset with |P| <= 2) has WeakMiddleExponent a = 0 and is
-- therefore settled, and splits the remaining non-chain tree posets (|P| >= 3, a >= 1) into
-- k = 2 (H1, height-2 trees just above Sperner) and k >= 3 (H2, higher-layer trees).

open scoped Classical

namespace OMA.R_arxiv_2608_30354_R1

private lemma k_ge_two {P : Type} [Fintype P] [PartialOrder P] {k : ℕ}
    (htree : (OMA.S_arxiv_2608_30354.hasseGraph P).IsTree)
    (hfits : OMA.S_arxiv_2608_30354.FitsInLayers P k)
    (hnot : ¬ Nonempty (P ≃o Fin k)) : 2 ≤ k := by
  have hne : Nonempty P := htree.isConnected.nonempty
  rcases hne with ⟨p0⟩
  by_cases hk0 : k = 0
  · subst hk0
    exfalso
    refine hfits (fun _ => p0) (fun i j hij => ?_)
    omega
  · by_cases hk1 : k = 1
    · subst hk1
      exfalso
      have hnoedge : ∀ x y : P, ¬ (OMA.S_arxiv_2608_30354.hasseGraph P).Adj x y := by
        intro x y hadj
        have hlt : x < y ∨ y < x := hadj.elim (fun h => Or.inl h.lt) (fun h => Or.inr h.lt)
        rcases hlt with hxy | hyx
        · refine hfits (fun i => if i.val = 0 then x else y) (fun a b hab => ?_)
          fin_cases a <;> fin_cases b <;> simp_all
        · refine hfits (fun i => if i.val = 0 then y else x) (fun a b hab => ?_)
          fin_cases a <;> fin_cases b <;> simp_all
      have hsub : ∀ x : P, x = p0 := by
        intro x
        rcases htree.isConnected x p0 with ⟨w⟩
        cases w with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hnoedge _ _)
      refine hnot ⟨{
        toFun := fun _ => 0
        invFun := fun _ => p0
        left_inv := fun x => (hsub x).symm
        right_inv := fun i => by fin_cases i; rfl
        map_rel_iff' := by
          intro x y
          rw [hsub x, hsub y]
          simp }⟩
    · omega

private lemma case_a_zero {P : Type} [Fintype P] [PartialOrder P] {k : ℕ}
    (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
      ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
        ((k : ℝ) - 1 + ε) * ((Nat.choose n (n / 2) : ℕ) : ℝ) ≤ (F.card : ℝ) →
        ∀ (q : ℕ) (c : ↥F → Fin q), OMA.S_arxiv_2608_30354.IsRainbowColoring P F true c →
          δ * (n : ℝ) ^ (0 : ℕ) ≤ (q : ℝ) := by
  refine ⟨1 / 2, 1, by norm_num, by omega, ?_⟩
  intro n _ F hcard q c _
  have hch_pos : 1 ≤ Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
  have hchR : (1 : ℝ) ≤ ((Nat.choose n (n / 2) : ℕ) : ℝ) := by exact_mod_cast hch_pos
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hFpos : (0 : ℝ) < (F.card : ℝ) := by nlinarith
  have hFcard : 0 < F.card := by
    by_contra h0
    have hF0 : F.card = 0 := by omega
    rw [hF0] at hFpos
    norm_num at hFpos
  rcases Finset.card_pos.mp hFcard with ⟨x, hx⟩
  have hqpos : 0 < q := by
    have := (c ⟨x, hx⟩).isLt
    omega
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqpos
  simp only [pow_zero, mul_one]
  linarith

private lemma chain_weak_exponent_zero {P : Type} [Fintype P] [PartialOrder P] {k a : ℕ}
    (htot : ∀ x y : P, x ≤ y ∨ y ≤ x)
    (hwme : OMA.S_arxiv_2608_30354.WeakMiddleExponent P k a) : a = 0 := by
  rcases hwme with ⟨d, D, N, hd, _, _, hNpos, hbound⟩
  by_contra ha0
  have ha1 : 1 ≤ a := by omega
  let n : ℕ := max N (Nat.ceil ((k : ℝ) / d) + 1)
  have hnN : N ≤ n := le_max_left _ _
  have hn_pos : 1 ≤ n := by omega
  have hlow := (hbound n hnN).1
  let c : ↥(OMA.S_arxiv_2608_30354.middleLayers n k) → Fin k := fun F =>
    Classical.choose (Finset.mem_filter.mp F.property).2
  have hc_spec : ∀ F : ↥(OMA.S_arxiv_2608_30354.middleLayers n k),
      F.val.card = (n - k) / 2 + (c F).val + 1 := fun F =>
    Classical.choose_spec (Finset.mem_filter.mp F.property).2
  have hrain : OMA.S_arxiv_2608_30354.IsRainbowColoring P
      (OMA.S_arxiv_2608_30354.middleLayers n k) false c := by
    intro f hmono _ x y hceq
    change c (f x) = c (f y) at hceq
    have hcard_eq : (f x).val.card = (f y).val.card := by
      rw [hc_spec (f x), hc_spec (f y), hceq]
    rcases htot x y with hxy | hyx
    · have hsub : (f x).val ⊆ (f y).val := hmono hxy
      have heq : (f x).val = (f y).val := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact f.injective (Subtype.ext heq)
    · have hsub : (f y).val ⊆ (f x).val := hmono hyx
      have heq : (f y).val = (f x).val := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact f.injective (Subtype.ext heq.symm)
  have hqle : d * (n : ℝ) ^ a ≤ (k : ℝ) := hlow k c hrain
  have hn_le_pow : (n : ℝ) ≤ (n : ℝ) ^ a := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    simpa using pow_le_pow_right₀ h1 ha1
  have hdn : d * (n : ℝ) ≤ (k : ℝ) := le_trans (mul_le_mul_of_nonneg_left hn_le_pow (le_of_lt hd)) hqle
  have hnbig : ((k : ℝ) / d) + 1 ≤ (n : ℝ) := by
    have h1 : (Nat.ceil ((k : ℝ) / d) : ℝ) + 1 ≤ (n : ℝ) := by
      have : Nat.ceil ((k : ℝ) / d) + 1 ≤ n := le_max_right _ _
      exact_mod_cast this
    have h2 : (k : ℝ) / d ≤ (Nat.ceil ((k : ℝ) / d) : ℝ) := Nat.le_ceil _
    linarith
  have hstrict : (k : ℝ) < d * (n : ℝ) := by
    have h1 : d * ((k : ℝ) / d + 1) ≤ d * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hnbig (le_of_lt hd)
    have h2 : d * ((k : ℝ) / d + 1) = (k : ℝ) + d := by
      field_simp [ne_of_gt hd]
    linarith
  linarith

private lemma tree_card_le_two_total {P : Type} [Fintype P] [PartialOrder P]
    (htree : (OMA.S_arxiv_2608_30354.hasseGraph P).IsTree)
    (hcard : Fintype.card P ≤ 2) : ∀ x y : P, x ≤ y ∨ y ≤ x := by
  intro x y
  by_cases hxy : x = y
  · left; rw [hxy]
  · rcases htree.isConnected x y with ⟨w⟩
    have hlen : ∃ z : P, (OMA.S_arxiv_2608_30354.hasseGraph P).Adj x z := by
      cases w with
      | nil => exact absurd rfl hxy
      | cons hadj _ => exact ⟨_, hadj⟩
    rcases hlen with ⟨z, hadj⟩
    have hzx : z ≠ x := (OMA.S_arxiv_2608_30354.hasseGraph P).ne_of_adj hadj |>.symm
    have hzy : z = y := by
      by_contra hne
      have h3 : ({x, y, z} : Finset P).card = 3 := by
        simp [Finset.card_insert_of_notMem, hxy, hzx.symm, Ne.symm hne]
      have hle := Finset.card_le_univ ({x, y, z} : Finset P)
      rw [h3] at hle
      omega
    subst hzy
    exact hadj.elim (fun h => Or.inl (le_of_lt h.lt)) (fun h => Or.inr (le_of_lt h.lt))

def H1 : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] (a : ℕ),
    3 ≤ Fintype.card P → 1 ≤ a →
    (∃ x y : P, ¬ (x ≤ y ∨ y ≤ x)) →
    (OMA.S_arxiv_2608_30354.hasseGraph P).IsTree →
    OMA.S_arxiv_2608_30354.FitsInLayers P 2 →
    ¬ Nonempty (P ≃o Fin 2) →
    OMA.S_arxiv_2608_30354.WeakMiddleExponent P 2 a →
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
        ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
          ((2 : ℝ) - 1 + ε) * ((Nat.choose n (n / 2) : ℕ) : ℝ) ≤ (F.card : ℝ) →
          ∀ (q : ℕ) (c : ↥F → Fin q), OMA.S_arxiv_2608_30354.IsRainbowColoring P F true c →
            δ * (n : ℝ) ^ a ≤ (q : ℝ)

def H2 : Prop :=
  ∀ (P : Type) [Fintype P] [PartialOrder P] (k a : ℕ),
    3 ≤ k → 3 ≤ Fintype.card P → 1 ≤ a →
    (∃ x y : P, ¬ (x ≤ y ∨ y ≤ x)) →
    (OMA.S_arxiv_2608_30354.hasseGraph P).IsTree →
    OMA.S_arxiv_2608_30354.FitsInLayers P k →
    ¬ Nonempty (P ≃o Fin k) →
    OMA.S_arxiv_2608_30354.WeakMiddleExponent P k a →
    ∀ ε : ℝ, 0 < ε →
      ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 0 < N ∧
        ∀ n ≥ N, ∀ F : Finset (Finset (Fin n)),
          ((k : ℝ) - 1 + ε) * ((Nat.choose n (n / 2) : ℕ) : ℝ) ≤ (F.card : ℝ) →
          ∀ (q : ℕ) (c : ↥F → Fin q), OMA.S_arxiv_2608_30354.IsRainbowColoring P F true c →
            δ * (n : ℝ) ^ a ≤ (q : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_30354.main := by
  intro h1 h2 P _ _ k a htree hfits hnot hwme ε hε
  have hk2 : 2 ≤ k := k_ge_two htree hfits hnot
  by_cases ha0 : a = 0
  · subst ha0
    exact case_a_zero hk2 hε
  · have ha1 : 1 ≤ a := by omega
    have hincomp : ∃ x y : P, ¬ (x ≤ y ∨ y ≤ x) := by
      by_contra htot
      push_neg at htot
      exact ha0 (chain_weak_exponent_zero htot hwme)
    have hcard3 : 3 ≤ Fintype.card P := by
      by_contra hle2
      have htot := tree_card_le_two_total htree (by omega)
      exact ha0 (chain_weak_exponent_zero htot hwme)
    by_cases hk_eq2 : k = 2
    · subst hk_eq2
      exact h1 P a hcard3 ha1 hincomp htree hfits hnot hwme ε hε
    · exact h2 P k a (by omega) hcard3 ha1 hincomp htree hfits hnot hwme ε hε

end OMA.R_arxiv_2608_30354_R1
