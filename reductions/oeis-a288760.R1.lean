import OMAStatements.S_oeis_a288760

-- Credit: Markus Sigg (value), Sudharsan Rajendiran (statement), kenja-b and
-- perturbedmuffin (fifth-round computations), diptobiswas (two final counts).
-- uses note #605032
namespace OMA.R_oeis_a288760_R1
open OMA.S_oeis_a288760

/-- Completeness threshold for a proposed table of reachable fifth-round inputs. -/
def H1 : Prop := (S 5).card ≤ 37761

/-- A table of distinct reachable inputs certifies the bounded-component outputs,
including zero. This witness can be ordered and indexed independently of H3. -/
def H2 : Prop :=
  ∃ t : Finset ℚ, t ⊆ S 5 ∧ t.card = 37761 ∧
    (((t ×ˢ t).biUnion (fun xy => {xy.1+xy.2,xy.1-xy.2,xy.1*xy.2,xy.1/xy.2})).filter
      (fun q => 0 ≤ q ∧ q.num.natAbs ≤ 32768 ∧ q.den ≤ 32768)).card = 108805492

/-- A table of distinct reachable inputs certifies all remaining outputs. -/
def H3 : Prop :=
  ∃ t : Finset ℚ, t ⊆ S 5 ∧ t.card = 37761 ∧
    (((t ×ˢ t).biUnion (fun xy => {xy.1+xy.2,xy.1-xy.2,xy.1*xy.2,xy.1/xy.2})).filter
      (fun q => 0 ≤ q ∧ ¬ (q.num.natAbs ≤ 32768 ∧ q.den ≤ 32768))).card = 342766670

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a288760.main := by
  intro upper low high
  obtain ⟨s,hs,cs,low⟩ := low
  obtain ⟨t,ht,ct,high⟩ := high
  have es : s = S 5 := Finset.eq_of_subset_of_card_le hs (cs ▸ upper)
  have et : t = S 5 := Finset.eq_of_subset_of_card_le ht (ct ▸ upper)
  subst s
  subst t
  let bounded := fun q : ℚ => q.num.natAbs ≤ 32768 ∧ q.den ≤ 32768
  have hpart := (S 6).card_filter_add_card_filter_not bounded
  change (S 6).card = 451572162
  rw [← hpart]
  change (((S 6).filter bounded).card + ((S 6).filter fun q => ¬ bounded q).card) = 451572162
  have l : ((S 6).filter bounded).card = 108805492 := by
    simpa only [S, Finset.filter_filter, bounded, and_comm] using low
  have h : ((S 6).filter fun q => ¬ bounded q).card = 342766670 := by
    simpa only [S, Finset.filter_filter, bounded, and_comm] using high
  omega

end OMA.R_oeis_a288760_R1
