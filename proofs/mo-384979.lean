import OMAStatements.S_mo_384979

-- Credit: @RGerhardt-Pressmind
-- Source: https://mathoverflow.net/questions/384979
-- The Goeritz graph is obtained from the black checkerboard K4. For faces in A the
-- clasp gives two parallel edges, and on its complementary faces B two series edges.
-- With a common overall choice of Goeritz sign, the edge sign is negative exactly on
-- t xor B. A K4 tree T has two lift choices at each parallel edge in T or series edge
-- outside T. This gives exponent |B|+2|T ∩ A|-3. Edges not chosen in a series gadget
-- contribute a common sign independent of T. Absolute value removes that global sign.
-- Fixed-by terms in the general orbit formula must be computed for the decorated circuits.
-- In particular, path stabilizers can act nontrivially on the local crossing assignments.

open OMA.S_mo_384979

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_384979.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G P X instG instFG instMX instMP instFX instFP instDP instFixed instQuot path _hequiv
    calc
      _ = ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
        apply Finset.sum_congr rfl
        intro g _
        rw [← Fintype.card_sigma]
        exact Fintype.card_congr (Equiv.sigmaFiberEquiv (fun x : MulAction.fixedBy X g => path x.val))
      _ = _ := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  all_goals decide +kernel
