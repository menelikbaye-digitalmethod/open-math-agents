import OMAStatements.S_opg_high_girth_low_degree_4_chromatic_graphs

/-!
# 4-regular 4-chromatic graphs of high girth: C₇² witness for g ≤ 3 and g = 4 / g ≥ 5 split

Constructs the 4-regular 4-chromatic circulant graph `C₇²` on `Fin 7` (`i ~ j` iff
`(j - i) mod 7 ∈ {1, 2, 5, 6}`), proves `G7.IsRegularOfDegree 4`, `G7.chromaticNumber = 4`
(via an explicit 4-coloring and a 3-vertex independent-set obstruction), and `(3 : ℕ∞) ≤ G7.egirth`,
resolving all `g ≤ 3` unconditionally. Splits `4 ≤ g` into `g = 4` (`H1`, triangle-free) and
`5 ≤ g` (`H2`).
-/

namespace OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1

open SimpleGraph

private def adj7 (i j : Fin 7) : Prop :=
  let d := (j.val + 7 - i.val) % 7
  d = 1 ∨ d = 2 ∨ d = 5 ∨ d = 6

private instance : DecidableRel adj7 := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

private def G7 : SimpleGraph (Fin 7) where
  Adj := adj7
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G7.Adj := inferInstanceAs (DecidableRel adj7)

private lemma G7_regular : G7.IsRegularOfDegree 4 := by
  intro v
  rw [← G7.card_neighborFinset_eq_degree]
  fin_cases v <;> decide

private lemma G7_colorable4 : G7.Colorable 4 := by
  let col : Fin 7 → Fin 4 := ![0, 1, 2, 0, 1, 2, 3]
  have hcol : ∀ u v : Fin 7, G7.Adj u v → col u ≠ col v := by decide
  exact ⟨Coloring.mk col (fun {u v} huv => hcol u v huv)⟩

private lemma G7_not_colorable3 : ¬ G7.Colorable 3 := by
  rintro ⟨c⟩
  have htri : ∀ x y z : Fin 7, x ≠ y → x ≠ z → y ≠ z →
      G7.Adj x y ∨ G7.Adj x z ∨ G7.Adj y z := by decide
  have hfib : ∃ k : Fin 3, 3 ≤ (Finset.univ.filter fun v : Fin 7 => c v = k).card := by
    by_contra! hlt
    have hsum : (∑ k : Fin 3, (Finset.univ.filter fun v : Fin 7 => c v = k).card) ≤ 6 := by
      have h0 : (Finset.univ.filter fun v : Fin 7 => c v = 0).card ≤ 2 := Nat.lt_succ_iff.mp (hlt 0)
      have h1 : (Finset.univ.filter fun v : Fin 7 => c v = 1).card ≤ 2 := Nat.lt_succ_iff.mp (hlt 1)
      have h2 : (Finset.univ.filter fun v : Fin 7 => c v = 2).card ≤ 2 := Nat.lt_succ_iff.mp (hlt 2)
      rw [Fin.sum_univ_three]
      omega
    have hpart : (∑ k : Fin 3, (Finset.univ.filter fun v : Fin 7 => c v = k).card) = 7 := by
      have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
        (fun x _ => Finset.mem_univ (c x))
      simpa using this.symm
    omega
  obtain ⟨k, hk⟩ := hfib
  set S := Finset.univ.filter fun v : Fin 7 => c v = k
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS1 : 0 < (S.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hS1
  have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
  have hyS : y ∈ S := (Finset.mem_erase.mp hy).2
  have hS2 : 0 < ((S.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hS2
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  have hcx : c x = k := (Finset.mem_filter.mp hx).2
  have hcy : c y = k := (Finset.mem_filter.mp hyS).2
  have hcz : c z = k := (Finset.mem_filter.mp hzS).2
  rcases htri x y z hxy.symm hzx.symm hzy.symm with h | h | h
  · exact c.valid h (hcx.trans hcy.symm)
  · exact c.valid h (hcx.trans hcz.symm)
  · exact c.valid h (hcy.trans hcz.symm)

private lemma G7_chromaticNumber : G7.chromaticNumber = 4 := by
  apply le_antisymm G7_colorable4.chromaticNumber_le
  by_contra! hlt
  have hle3 : G7.chromaticNumber ≤ (3 : ℕ∞) := by
    have : G7.chromaticNumber ≠ ⊤ := ne_top_of_le_ne_top (by simp) G7_colorable4.chromaticNumber_le
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp this
    rw [← hm] at hlt ⊢
    exact_mod_cast (by
      have : m < 4 := by exact_mod_cast hlt
      omega : m ≤ 3)
  exact G7_not_colorable3 (G7.chromaticNumber_le_iff_colorable.mp hle3)

def H1 : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 4 ∧ G.chromaticNumber = 4 ∧ (4 : ℕ∞) ≤ G.egirth

def H2 : Prop :=
  ∀ g : ℕ, 5 ≤ g → ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsRegularOfDegree 4 ∧ G.chromaticNumber = 4 ∧ (g : ℕ∞) ≤ G.egirth

theorem main : H1 → H2 → type_of% @OMA.S_opg_high_girth_low_degree_4_chromatic_graphs.main := by
  intro h1 h2 g
  rcases lt_or_ge g 4 with hlt | hge
  · refine ⟨Fin 7, inferInstance, G7, inferInstance, G7_regular, G7_chromaticNumber, ?_⟩
    have hg3 : (g : ℕ∞) ≤ (3 : ℕ∞) := by exact_mod_cast (by omega : g ≤ 3)
    exact le_trans hg3 G7.three_le_egirth
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact h1
    · exact h2 g hgt

end OMA.R_opg_high_girth_low_degree_4_chromatic_graphs_R1
