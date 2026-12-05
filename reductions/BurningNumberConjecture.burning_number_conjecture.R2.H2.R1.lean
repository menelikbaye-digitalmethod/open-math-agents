import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2

-- Credit: @Katsurado

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1

open BurningNumberConjecture

/-- In a rooted tree, one radius-r ball contains all vertices no deeper than x
and within distance 2r of x. The intended center is r edges above x, or the root. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree →
    ∀ (o x : V) (r : ℕ), ∃ z : V, ∀ y : V,
      T.dist o y ≤ T.dist o x → T.dist x y ≤ 2*r → T.dist z y ≤ r

/-- A permutation of the burning times exhausts a nontraceable rooted tree by the
following deletion rule. At each stage choose a deepest remaining vertex and delete
all remaining vertices within twice the available radius of it. The stage of a vertex
records its first deletion. All distances are measured in the original tree. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree →
    (¬ ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → T.Adj (f i) (f j)) →
    ∀ o : V, let k := ⌈Real.sqrt (Fintype.card V)⌉₊
    ∃ (time : Fin k ≃ Fin k) (stage : V → Fin k) (pivot : Fin k → V),
      ∀ i : Fin k,
        (∀ y, i ≤ stage y → T.dist o y ≤ T.dist o (pivot i)) ∧
        ((∃ y, i ≤ stage y) → stage (pivot i) = i) ∧
        (∀ y, i ≤ stage y →
          (stage y = i ↔ T.dist (pivot i) y ≤ 2*(k-1-(time i : ℕ))))

theorem main : H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R2.H2 := by
  classical
  intro geom exhaust V _ G hc hNo
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  have hNoT : ¬ ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → T.Adj (f i) (f j) := by
    rintro ⟨f, hf⟩
    exact hNo ⟨f, fun i j h => hTG (hf i j h)⟩
  let o := Classical.choice hc.nonempty
  let k := ⌈Real.sqrt (Fintype.card V)⌉₊
  obtain ⟨time, stage, pivot, parts⟩ := exhaust T hT hNoT o
  choose center hcenter using
    fun i : Fin k => geom T hT o (pivot i) (k-1-(time i : ℕ))
  let ignite (t : Fin k) := center (time.symm t)
  apply Nat.sInf_le
  refine ⟨ignite, fun v => ?_⟩
  let i := stage v
  have hdepth := (parts i).1 v (show i ≤ stage v from le_rfl)
  have hnear := ((parts i).2.2 v (show i ≤ stage v from le_rfl)).mp rfl
  have ht := hcenter i v hdepth hnear
  have hg := (hT.connected.preconnected (center i) v).dist_anti hTG
  have htime := (time i).isLt
  refine ⟨time i, hc.preconnected _ _, ?_⟩
  change G.dist (center (time.symm (time i))) v + (time i : ℕ) < k
  rw [time.symm_apply_apply]
  omega

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1
