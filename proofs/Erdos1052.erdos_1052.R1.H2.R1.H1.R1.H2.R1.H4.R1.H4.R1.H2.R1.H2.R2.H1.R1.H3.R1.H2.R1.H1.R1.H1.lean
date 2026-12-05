import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1

/-! Modular witness closes the 2^16 valuation branch for prime 41. -/

open Erdos1052 Erdos1052.Local

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
/-- ZenithRains, FactorDB witness, PR #60350. -/
private theorem witness16 : (41 : ZMod 132287621890049) ^ (2 ^ 16 : ℕ) = -1 := by
  let bits : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have h := cast_pow_fold41 bits (cast_pow_zero41 132287621890049 41)
  have hk : bits.foldl (fun n v => 2*n+v) 0 = 65536 := by decide +kernel
  have hr : bits.foldl (fun x v => (x*x*41^v)%132287621890049) 1 = 132287621890048 := by decide +kernel
  have he := (congrArg (fun z : ℕ => ((41 : ℕ) : ZMod 132287621890049)^z) hk).symm.trans
    (h.trans (congrArg (fun z : ℕ => (z : ZMod 132287621890049)) hr))
  rw [show (2^16 : ℕ) = 65536 by decide, show (41 : ZMod 132287621890049)^65536 =
    (132287621890048 : ℕ) by exact he]
  exact cast_neg41 (r := 132287621890048) (by decide +kernel)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  refine ⟨0, fun a e P he _ _ _ _ _ _ hP hres E => ?_⟩
  exfalso
  have h16 : 2 ^ 16 * 1 = e := (mul_one (2 ^ 16)).trans he.symm
  have hd : 132287621890049 ∣ 1 + 41 ^ e :=
    h16 ▸ dvd_core_of_odd_multiple41 (by decide : Odd 1) witness16
  exact composite_mod3_obstruction41 (fun x hx => ⟨(hP x hx).1, (hP x hx).2.1⟩) E
    (fun x hx hx3 hx5 _ => hres x hx hx3 hx5) hd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
