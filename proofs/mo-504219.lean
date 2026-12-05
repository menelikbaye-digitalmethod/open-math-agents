import OMAStatements.S_mo_504219
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_504219.main := by
  intro S X T Y _ _ _ _ fL fR gL gR pL pR qL qR f g p q c OS OX OT OY sf sg sp sq h
  apply (g.homEquiv OS (pR.obj OY)).injective
  rw [g.homEquiv_naturality_right, Equiv.apply_symm_apply]
  rw [g.homEquiv_naturality_left, g.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have hn := c.inv.naturality ((q.homEquiv OX OY).symm sq)
  dsimp at hn
  rw [Category.assoc, ← hn]
  have ht : q.unit.app OX ≫ qR.map ((q.homEquiv OX OY).symm sq) = sq := by
    simpa using (q.homEquiv_unit OX OY ((q.homEquiv OX OY).symm sq)).symm
  rw [← Category.assoc (fR.map _), ← fR.map_comp, ht]
  rw [← Category.assoc, ← h]
  simp
