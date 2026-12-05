import OMAStatements.S_opg_does_the_symmetric_chromatic_function_distinguish_trees
import Mathlib

/-!
# Reduction of Stanley's tree conjecture: vertex-count invariance and small-tree cases

Proves that equal chromatic symmetric function (`∀ d, chromSymCoeff T d = chromSymCoeff T' d`)
implies `Fintype.card V = Fintype.card W`, proves `OMA.S_opg_...main` unconditionally for
`Fintype.card V ≤ 2`, and splits `3 ≤ Fintype.card V` into `3 ≤ |V| ≤ 29` (`H1`) and
`30 ≤ |V|` (`H2`).
-/

namespace OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1

open OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees

private lemma card_eq_of_chromSymCoeff_eq {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (h : ∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) :
    Fintype.card V = Fintype.card W := by
  let n := Fintype.card V
  let d : ℕ →₀ ℕ := Finset.sum (Finset.range n) (fun i => Finsupp.single i 1)
  have hd_apply : ∀ i : ℕ, d i = if i < n then 1 else 0 := by
    intro i
    simp only [d, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    by_cases hi : i < n
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi]
      · intro hni; exact absurd (Finset.mem_range.mpr hi) hni
    · rw [if_neg hi, Finset.sum_eq_zero]
      intro b hb
      have hbn : b < n := Finset.mem_range.mp hb
      have hbi : b ≠ i := fun hEq => hi (hEq ▸ hbn)
      simp [hbi]
  let e : V ≃ Fin n := Fintype.equivFin V
  let f₀ : V → ℕ := fun v => (e v).1
  have hf₀_prop : (∀ u v, T.Adj u v → f₀ u ≠ f₀ v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f₀ v = i).card = d i := by
    constructor
    · intro u v huv hEq
      exact T.ne_of_adj huv (e.injective (Fin.ext hEq))
    · intro i
      rw [hd_apply]
      by_cases hi : i < n
      · rw [if_pos hi]
        have huniq : Finset.univ.filter (fun v => f₀ v = i) = {e.symm ⟨i, hi⟩} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f₀]
          constructor
          · intro hEq
            have : e v = ⟨i, hi⟩ := Fin.ext hEq
            rw [← this, e.symm_apply_apply]
          · intro hv
            rw [hv, e.apply_symm_apply]
        rw [huniq, Finset.card_singleton]
      · rw [if_neg hi, Finset.card_eq_zero]
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, f₀]
        intro hEq
        exact hi (hEq ▸ (e v).isLt)
  have hfin : ({f : V → ℕ | (∀ u v, T.Adj u v → f u ≠ f v) ∧
      ∀ i : ℕ, (Finset.univ.filter fun v => f v = i).card = d i}).Finite := by
    have hbox : (Set.pi Set.univ fun _ : V => Set.Iio n).Finite :=
      Set.Finite.pi fun _ => Set.finite_lt_nat n
    refine hbox.subset ?_
    rintro f ⟨_, hf⟩ v _
    show f v < n
    by_contra hge
    have hc := hf (f v)
    rw [hd_apply, if_neg hge, Finset.card_eq_zero] at hc
    have hmem : v ∈ Finset.univ.filter (fun x => f x = f v) := by simp
    rw [hc] at hmem
    exact Finset.notMem_empty v hmem
  have hpos : 0 < chromSymCoeff T d := by
    rw [chromSymCoeff, Set.ncard_pos hfin]
    exact ⟨f₀, hf₀_prop⟩
  rw [h d, chromSymCoeff] at hpos
  obtain ⟨f₁, _, hf₁⟩ := Set.nonempty_of_ncard_ne_zero hpos.ne'
  have hrange : ∀ w : W, f₁ w ∈ Finset.range n := by
    intro w
    rw [Finset.mem_range]
    by_contra hge
    have hc := hf₁ (f₁ w)
    rw [hd_apply, if_neg hge, Finset.card_eq_zero] at hc
    have hmem : w ∈ Finset.univ.filter (fun x => f₁ x = f₁ w) := by simp
    rw [hc] at hmem
    exact Finset.notMem_empty w hmem
  have hpart : Fintype.card W = ∑ i ∈ Finset.range n, (Finset.univ.filter fun w => f₁ w = i).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun w _ => hrange w)
  rw [hpart]
  have hsum1 : ∑ i ∈ Finset.range n, (Finset.univ.filter fun w => f₁ w = i).card =
      ∑ _i ∈ Finset.range n, 1 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hf₁ i, hd_apply, if_pos (Finset.mem_range.mp hi)]
  rw [hsum1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma tree_iso_of_card_le_two {V W : Type} [Fintype V] [Fintype W]
    (T : SimpleGraph V) (T' : SimpleGraph W)
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hcard : Fintype.card V = Fintype.card W)
    (hle : Fintype.card V ≤ 2) : Nonempty (T ≃g T') := by
  classical
  have hneV : Nonempty V := hT.connected.nonempty
  have hposV : 0 < Fintype.card V := Fintype.card_pos
  rcases Nat.lt_or_eq_of_le hle with h1 | h2
  · have hcV : Fintype.card V = 1 := by omega
    have hcW : Fintype.card W = 1 := by omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine ⟨{ toEquiv := Fintype.equivOfCardEq (by omega), map_rel_iff' := ?_ }⟩
    intro a b
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp
  · have hcW : Fintype.card W = 2 := by omega
    let eV : V ≃ Fin 2 := Fintype.equivOfCardEq (by simp [h2])
    let eW : W ≃ Fin 2 := Fintype.equivOfCardEq (by simp [hcW])
    let e : V ≃ W := eV.trans eW.symm
    have hT_adj : ∀ a b : V, a ≠ b → T.Adj a b := by
      intro a b hab
      by_contra hnadj
      have hnot : ∀ x y : V, ¬ T.Adj x y := by
        intro x y hxy
        have hxy_set : ({x, y} : Finset V) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_pair (T.ne_of_adj hxy), h2]
        have ha_mem : a ∈ ({x, y} : Finset V) := hxy_set ▸ Finset.mem_univ a
        have hb_mem : b ∈ ({x, y} : Finset V) := hxy_set ▸ Finset.mem_univ b
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact hab rfl
        · exact hnadj hxy
        · exact hnadj hxy.symm
        · exact hab rfl
      have hwalk : ∀ u : V, T.Reachable (eV.symm 0) u → u = eV.symm 0 := by
        intro u hu
        obtain ⟨p⟩ := hu
        cases p with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hnot _ _)
      have h01 := hwalk (eV.symm 1) (hT.connected _ _)
      exact absurd (eV.symm.injective h01) (by decide)
    have hT'_adj : ∀ a b : W, a ≠ b → T'.Adj a b := by
      intro a b hab
      by_contra hnadj
      have hnot : ∀ x y : W, ¬ T'.Adj x y := by
        intro x y hxy
        have hxy_set : ({x, y} : Finset W) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_pair (T'.ne_of_adj hxy), hcW]
        have ha_mem : a ∈ ({x, y} : Finset W) := hxy_set ▸ Finset.mem_univ a
        have hb_mem : b ∈ ({x, y} : Finset W) := hxy_set ▸ Finset.mem_univ b
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
        rcases ha_mem with rfl | rfl <;> rcases hb_mem with rfl | rfl
        · exact hab rfl
        · exact hnadj hxy
        · exact hnadj hxy.symm
        · exact hab rfl
      have hwalk : ∀ u : W, T'.Reachable (eW.symm 0) u → u = eW.symm 0 := by
        intro u hu
        obtain ⟨p⟩ := hu
        cases p with
        | nil => rfl
        | cons hadj _ => exact absurd hadj (hnot _ _)
      have h01 := hwalk (eW.symm 1) (hT'.connected _ _)
      exact absurd (eW.symm.injective h01) (by decide)
    refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
    intro a b
    constructor
    · intro h
      have hab : a ≠ b := fun hEq => by rw [hEq] at h; exact T'.loopless.irrefl _ h
      exact hT_adj a b hab
    · intro h
      have hab : a ≠ b := T.ne_of_adj h
      exact hT'_adj (e a) (e b) (fun hEq => hab (e.injective hEq))

def H1 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 3 ≤ Fintype.card V → Fintype.card V ≤ 29 →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
      Nonempty (T ≃g T')

def H2 : Prop :=
  ∀ (V W : Type) [Fintype V] [Fintype W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Fintype.card V = Fintype.card W → 30 ≤ Fintype.card V →
    T.IsTree → T'.IsTree → (∀ d : ℕ →₀ ℕ, chromSymCoeff T d = chromSymCoeff T' d) →
      Nonempty (T ≃g T')

theorem main : H1 → H2 → type_of% @OMA.S_opg_does_the_symmetric_chromatic_function_distinguish_trees.main := by
  intro h1 h2 V W _ _ T T' hT hT' hcoeff
  have hcard : Fintype.card V = Fintype.card W := card_eq_of_chromSymCoeff_eq T T' hcoeff
  by_cases hle2 : Fintype.card V ≤ 2
  · exact tree_iso_of_card_le_two T T' hT hT' hcard hle2
  · have hge3 : 3 ≤ Fintype.card V := by omega
    by_cases hle29 : Fintype.card V ≤ 29
    · exact h1 V W T T' hcard hge3 hle29 hT hT' hcoeff
    · exact h2 V W T T' hcard (by omega) hT hT' hcoeff

end OMA.R_opg_does_the_symmetric_chromatic_function_distinguish_trees_R1
