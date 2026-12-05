import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1
import Mathlib

-- Reduction Erdos644.erdos_644.parts.ii.R1.H1.R2 of step Erdos644.erdos_644.parts.ii.R1.H1
-- Credit: @palvimaki

/-!
The step asks for a limit of `f(k,r)/k` for each local sample size `r ≥ 3`, where `f(k,r)` is
`Hypergraph.subfamilyTransversalBound k r 2`. The case `r = 3` is proved here: `f(k,3) = 2k`.
The cases `r = 4`, `r = 5` and `r = 6` are the linear asymptotics of the exact formulas of
Erdős, Fon-Der-Flaass, Kostochka and Tuza (Small transversals in uniform hypergraphs, Siberian
Advances in Mathematics 2, 1992): `f(k,4) = ⌊3k/2⌋`, `f(k,5) = ⌊5k/4⌋` and `f(k,6) = k`.
The case `r ≥ 7` is open. The proof for `r = 3` repeats the proof of the merged step
`Erdos644.erdos_644.parts.ii.R1.H1.R1.H1` and the lemma `three_exact` of its reduction.
-/

namespace OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2

open Finset Filter Asymptotics

/-- Any at most three `k`-sets on `3*k-1` points have a transversal with two points. -/
private lemma three_small : ∀ k : ℕ, 0 < k → ∀ E : Finset (Finset (Fin (3*k-1))),
    (∀ e ∈ E, e.card = k) → E.card ≤ 3 → (E : Set (Finset (Fin (3*k-1)))).HasFiniteTransversal 2 := by
  classical
  intro k hk E hu hsmall
  have hne (e) (he : e ∈ E) : e.Nonempty := Finset.card_pos.mp (by rw [hu e he]; exact hk)
  interval_cases h : E.card
  · have hE := Finset.card_eq_zero.mp h
    subst E; exact ⟨∅, by simp, by simp⟩
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    obtain ⟨x,hx⟩ := hne a (by simp [ha]); subst E
    exact ⟨{x}, by simp, by simpa using hx⟩
  · obtain ⟨a,b,_,hab⟩ := Finset.card_eq_two.mp h
    obtain ⟨x,hx⟩ := hne a (by simp [hab]); obtain ⟨y,hy⟩ := hne b (by simp [hab]); subst E
    refine ⟨{x,y}, Finset.card_le_two, ?_⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]; grind
  · obtain ⟨a,b,c,_,_,_,habc⟩ := Finset.card_eq_three.mp h
    have ha := hu a (by simp [habc]); have hb := hu b (by simp [habc]); have hc := hu c (by simp [habc])
    obtain ⟨x,hx⟩ := hne a (by simp [habc]); obtain ⟨y,hy⟩ := hne b (by simp [habc])
    obtain ⟨z,hz⟩ := hne c (by simp [habc]); subst E
    by_cases d₁ : Disjoint a b
    · by_cases d₂ : Disjoint a c
      · by_cases d₃ : Disjoint b c
        · have hcard := Finset.card_le_univ ((a ∪ b) ∪ c)
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d₂,d₃⟩),
            Finset.card_union_of_disjoint d₁, ha,hb,hc,Fintype.card_fin] at hcard
          omega
        · obtain ⟨w,hw,hv⟩ := Finset.not_disjoint_iff.mp d₃
          refine ⟨{x,w},Finset.card_le_two, ?_⟩
          simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]; grind
      · obtain ⟨w,hw,hv⟩ := Finset.not_disjoint_iff.mp d₂
        refine ⟨{y,w},Finset.card_le_two, ?_⟩
        simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]; grind
    · obtain ⟨w,hw,hv⟩ := Finset.not_disjoint_iff.mp d₁
      refine ⟨{z,w},Finset.card_le_two, ?_⟩
      simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]; grind

/-- The known case `r = 3`: the complete family on `3*k-1` points attains the upper bound. -/
private lemma three_exact {k : ℕ} (hk : 0 < k) :
    Hypergraph.subfamilyTransversalBound k 3 2 = ((2*k : ℕ) : ℕ∞) := by
  classical
  apply le_antisymm (Erdos644.erdos_644.variants.elementary_upper_bound _ _ le_rfl)
  unfold Hypergraph.subfamilyTransversalBound
  apply le_iInf; intro b; apply le_iInf; intro hb
  let F : Set (Finset (Fin (3*k-1))) := {e | e.card = k}
  obtain ⟨S,hS,hcover⟩ := hb _ F (fun _ he => he)
    (fun E he hc => three_small k hk E (fun _ ht => he ht) hc)
  suffices 2*k ≤ b by exact_mod_cast this
  by_contra! hn
  have hsize : k ≤ Sᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨e,he,hek⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨v,hv,hve⟩ := hcover e (show e ∈ F from hek)
  exact (Finset.mem_compl.mp (he hve)) hv

private lemma three_lim :
    Tendsto (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k 3 2).toNat : ℝ) / (k : ℝ))
      atTop (nhds 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [three_exact hk]; simp [ne_of_gt hk]

/-- A linear asymptotic with a nonzero constant gives the limit of the quotient by `k`. -/
private lemma tendsto_div_of_equiv {g : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (h : g ~[atTop] (fun k : ℕ => c * (k : ℝ))) :
    Tendsto (fun k => g k / (k : ℝ)) atTop (nhds c) := by
  have hz : ∀ᶠ k : ℕ in atTop, c * (k : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact mul_ne_zero hc (Nat.cast_ne_zero.mpr hk.ne')
  have hdiv : Tendsto (fun k : ℕ => g k / (c * (k : ℝ))) atTop (nhds 1) :=
    (isEquivalent_iff_tendsto_one hz).mp h
  have key : Tendsto (fun k : ℕ => c * (g k / (c * (k : ℝ)))) atTop (nhds c) := by
    simpa [mul_one] using (tendsto_const_nhds (x := c)).mul hdiv
  have heq : ∀ k : ℕ, c * (g k / (c * (k : ℝ))) = g k / (k : ℝ) := by
    intro k
    by_cases hk : k = 0
    · simp [hk]
    · have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      field_simp
  exact key.congr' (Eventually.of_forall heq)

/-- The known case `r = 4` (Erdős, Fon-Der-Flaass, Kostochka, Tuza 1992): `f(k,4) ~ (3/2) k`. -/
def H1 : Prop :=
  (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 4 2).toNat : ℝ)) ~[atTop]
    (fun k ↦ (3 / 2 : ℝ) * (k : ℝ))

/-- The known case `r = 5` (Erdős, Fon-Der-Flaass, Kostochka, Tuza 1992): `f(k,5) ~ (5/4) k`. -/
def H2 : Prop :=
  (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 5 2).toNat : ℝ)) ~[atTop]
    (fun k ↦ (5 / 4 : ℝ) * (k : ℝ))

/-- The known case `r = 6` (Erdős, Fon-Der-Flaass, Kostochka, Tuza 1992): `f(k,6) ~ k`. -/
def H3 : Prop :=
  (fun k ↦ ((Hypergraph.subfamilyTransversalBound k 6 2).toNat : ℝ)) ~[atTop]
    (fun k ↦ (1 : ℝ) * (k : ℝ))

/-- The open core: for each `r ≥ 7` the quotient `f(k,r)/k` has a limit. -/
def H4 : Prop :=
  ∀ r : ℕ, 7 ≤ r → ∃ L : ℝ, Tendsto
    (fun k : ℕ => ((Hypergraph.subfamilyTransversalBound k r 2).toNat : ℝ) / (k : ℝ)) atTop (nhds L)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos644_erdos_644_parts_ii_R1.H1 := by
  intro h1 h2 h3 h4 r hr
  by_cases e3 : r = 3
  · subst e3; exact ⟨2, three_lim⟩
  by_cases e4 : r = 4
  · subst e4; exact ⟨3 / 2, tendsto_div_of_equiv (by norm_num) h1⟩
  by_cases e5 : r = 5
  · subst e5; exact ⟨5 / 4, tendsto_div_of_equiv (by norm_num) h2⟩
  by_cases e6 : r = 6
  · subst e6; exact ⟨1, tendsto_div_of_equiv (by norm_num) h3⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, r = 7 + s := ⟨r - 7, by omega⟩
  exact h4 (7 + s) (by omega)

end OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2
