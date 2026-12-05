import OMAReductions.R_mo_60011_R1

namespace OMA.R_mo_60011_R1_H2_R1

open OMA.S_mo_60011
open scoped Pointwise

private theorem lift_tree {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    (q : G →* Q) (hq : Function.Surjective q) (T : Finset Q)
    (htree : ContainsBinaryTree (T : Set Q)) :
    ∃ K : Finset G, ContainsBinaryTree (K : Set G) := by
  classical
  obtain ⟨φ, hinj, hstep⟩ := htree
  choose edge hedge hvalue using hstep
  choose lift hlift using hq
  let K : Finset G := T.image lift ∪ T.image (fun s => lift s⁻¹)
  let f : List Bool → G := fun l => List.rec (motive := fun _ => G)
    (lift (φ [])) (fun b l x => x * lift (edge b l)) l
  have hf : ∀ l : List Bool, q (f l) = φ l := by
    intro l
    induction l with
    | nil => exact hlift _
    | cons b l ih =>
      change q (f l * lift (edge b l)) = φ (b :: l)
      rw [map_mul, ih, hlift]
      exact (hvalue b l).symm
  refine ⟨K, f, ?_, ?_⟩
  · intro u v huv
    exact hinj ((hf u).symm.trans ((congrArg q huv).trans (hf v)))
  · intro b l
    refine ⟨lift (edge b l), Or.inl ?_, rfl⟩
    change lift (edge b l) ∈ T.image lift ∪ T.image (fun s => lift s⁻¹)
    rcases hedge b l with h | h
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨edge b l, h, rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(edge b l)⁻¹, h, by simp⟩))

/-- Maximal quotients preserving a fixed lower bound for growth and one infinite-order element.
The two negative assumptions pass to quotients. A chain of kernels preserves the power
condition and each ball cardinality at its union, because the marked balls are finite. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G) (c : ℝ) (t : G),
    Subgroup.closure (S : Set G) = ⊤ → 1 < c →
    (∀ n : ℕ, c ^ n ≤ ((ball (S : Set G) n).ncard : ℝ)) →
    (∀ n : ℕ, 0 < n → t ^ n ≠ 1) →
    (¬ ∃ K : Finset G, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset G,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ)) →
    (¬ ∃ a b : G, Function.Injective
      (fun l : List Bool => (l.map (fun bit => if bit then a else b)).prod)) →
    ∃ (Q : Type) (gQ : Group Q) (dQ : DecidableEq Q),
      letI : Group Q := gQ
      letI : DecidableEq Q := dQ
      ∃ q : G →* Q, Function.Surjective q ∧
        Subgroup.closure (S.image q : Set Q) = ⊤ ∧
        (∀ n : ℕ, c ^ n ≤ ((ball (S.image q : Set Q) n).ncard : ℝ)) ∧
        (∀ n : ℕ, 0 < n → q t ^ n ≠ 1) ∧
        (¬ ∃ K : Finset Q, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset Q,
          d * (F.card : ℝ) ≤ ((F * K).card : ℝ)) ∧
        (¬ ∃ a b : Q, Function.Injective
          (fun l : List Bool => (l.map (fun bit => if bit then a else b)).prod)) ∧
        (∀ (N : Subgroup Q) [N.Normal],
          (∀ n : ℕ, 0 < n → QuotientGroup.mk' N (q t) ^ n ≠ 1) →
          (∀ n : ℕ, c ^ n ≤ ((ball ((QuotientGroup.mk' N) '' (S.image q : Set Q)) n).ncard : ℝ)) →
          N = ⊥)

/-- The tree problem for groups where every proper quotient either kills a positive power
of the marked element or drops below the specified growth bound. -/
def H2 : Prop :=
  ∀ (Q : Type) [Group Q] [DecidableEq Q] (T : Finset Q) (c : ℝ) (t : Q),
    Subgroup.closure (T : Set Q) = ⊤ → 1 < c →
    (∀ n : ℕ, c ^ n ≤ ((ball (T : Set Q) n).ncard : ℝ)) →
    (∀ n : ℕ, 0 < n → t ^ n ≠ 1) →
    (¬ ∃ K : Finset Q, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset Q,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ)) →
    (¬ ∃ a b : Q, Function.Injective
      (fun l : List Bool => (l.map (fun bit => if bit then a else b)).prod)) →
    (∀ (N : Subgroup Q) [N.Normal],
      (∀ n : ℕ, 0 < n → QuotientGroup.mk' N t ^ n ≠ 1) →
      (∀ n : ℕ, c ^ n ≤ ((ball ((QuotientGroup.mk' N) '' (T : Set Q)) n).ncard : ℝ)) →
      N = ⊥) →
    ∃ K : Finset Q, ContainsBinaryTree (K : Set Q)

theorem main : H1 → H2 → OMA.R_mo_60011_R1.H2 := by
  intro h1 h2 G _ _ hfg hexp htorsion hAmen hFree
  classical
  have hinfinite : ∃ t : G, ∀ n : ℕ, 0 < n → t ^ n ≠ 1 := by
    by_contra! h
    apply htorsion
    exact fun g => isOfFinOrder_iff_pow_eq_one.mpr (h g)
  obtain ⟨t, ht⟩ := hinfinite
  obtain ⟨S, hS, c, hc, hball⟩ := hexp
  obtain ⟨Q, gQ, dQ, h⟩ := h1 G S c t hS hc hball ht hAmen hFree
  letI : Group Q := gQ
  letI : DecidableEq Q := dQ
  obtain ⟨q, hq, hT, hgrowth, horder, hAmenQ, hFreeQ, hminimal⟩ := h
  obtain ⟨K, hK⟩ := h2 Q (S.image q) c (q t) hT hc hgrowth horder hAmenQ hFreeQ hminimal
  obtain ⟨L, hL⟩ := lift_tree q hq K hK
  exact OMA.R_mo_60011_R1.of_finite_tree hfg L hL

end OMA.R_mo_60011_R1_H2_R1
