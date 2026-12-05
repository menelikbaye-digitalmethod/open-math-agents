import OMAStatements.S_mo_349655

open Cardinal OMA.S_mo_349655
open scoped Ordinal

universe u

namespace OMA.S_mo_349655

private abbrev AlephBlock (n : ℕ) : Type u :=
  (ℵ_ (n : Ordinal.{u})).out

private theorem alephNat_lt_alephOmega (n : ℕ) : ℵ_ (n : Ordinal.{u}) < ℵ_ ω :=
  aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

/-- The disjoint union of the finite-index alephs has cardinality aleph omega. -/
private theorem mk_alephBlocks : Cardinal.mk (Σ n, AlephBlock.{u} n) = ℵ_ ω := by
  rw [mk_sigma]
  simp only [AlephBlock, mk_out]
  apply le_antisymm
  · calc
      Cardinal.sum (fun n : ℕ => ℵ_ (n : Ordinal.{u})) ≤
          Cardinal.sum (fun _ : ℕ => ℵ_ (ω : Ordinal.{u})) :=
        sum_le_sum _ _ fun n => (alephNat_lt_alephOmega n).le
      _ = ℵ_ ω := by rw [sum_const, mk_nat, lift_aleph0, lift_id', aleph0_mul_aleph]
  · rw [aleph_limit Ordinal.isSuccLimit_omega0]
    refine ciSup_le' fun i => ?_
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp i.property
    rw [hn]
    exact le_sum (fun j : ℕ => ℵ_ (j : Ordinal.{u})) n

/-- Projection to the block index colors every edge of size aleph omega. -/
private theorem exists_countable_coloring
    (H : Hypergraph (ℵ_ (ω : Ordinal.{u})).out)
    (hSize : ∀ e ∈ H.edgeSet, Cardinal.mk e = ℵ_ ω) :
    ∃ c : H.vertexSet → (ℵ₀ : Cardinal.{u}).out, IsColoring H c := by
  classical
  let vertices : (ℵ_ (ω : Ordinal.{u})).out ≃ (Σ n, AlephBlock.{u} n) :=
    (Cardinal.eq.mp (by rw [mk_out, mk_alephBlocks])).some
  let palette : ULift.{u} ℕ ≃ (ℵ₀ : Cardinal.{u}).out :=
    (Cardinal.eq.mp (by rw [mk_uLift, mk_nat, lift_aleph0, mk_out])).some
  let c : H.vertexSet → (ℵ₀ : Cardinal.{u}).out :=
    fun x => palette ⟨(vertices x.val).1⟩
  refine ⟨c, fun e he _ => ?_⟩
  have hCard := hSize e he
  obtain ⟨x₀⟩ : Nonempty e := mk_ne_zero_iff.mp (hCard.trans_ne (aleph_pos ω).ne')
  let n := (vertices x₀.val).1
  by_contra h
  have hIndex (x : e) : (vertices x.val).1 = n := by
    let vx : H.vertexSet := ⟨x.val, H.mem_vertexSet_of_mem_edgeSet he x.property⟩
    let vx₀ : H.vertexSet := ⟨x₀.val, H.mem_vertexSet_of_mem_edgeSet he x₀.property⟩
    have hSame : c vx = c vx₀ :=
      Classical.byContradiction fun hNe => h ⟨vx, vx₀, x.property, x₀.property, hNe⟩
    exact congrArg ULift.down (palette.injective hSame)
  let intoBlock : e → AlephBlock.{u} n :=
    fun x => Equiv.sigmaSubtype n ⟨vertices x.val, hIndex x⟩
  have hInjective : Function.Injective intoBlock := by
    intro x y hxy
    have hp := (Equiv.sigmaSubtype (β := AlephBlock.{u}) n).injective hxy
    exact Subtype.ext (vertices.injective (congrArg Subtype.val hp))
  have hLe : Cardinal.mk e ≤ ℵ_ (n : Ordinal.{u}) := by
    simpa only [AlephBlock, mk_out] using mk_le_of_injective hInjective
  exact (alephNat_lt_alephOmega n).not_ge (hCard ▸ hLe)

end OMA.S_mo_349655

/-- Wojowu's counterexample uses edge size aleph omega and target chromatic number aleph one. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349655.main) := by
  intro h
  have hα : ℵ₁ ≤ ℵ_ ω := aleph_le_aleph.mpr Ordinal.one_lt_omega0.le
  obtain ⟨H, _, hSize, hLeast⟩ :=
    h (ℵ_ ω) ℵ₁ (ℵ_ ω) (aleph0_le_aleph _) (ofNat_lt_aleph0.trans aleph0_lt_aleph_one)
      (ofNat_lt_aleph0.trans_le (aleph0_le_aleph _)) hα le_rfl
  exact aleph0_lt_aleph_one.not_ge (hLeast.2 (exists_countable_coloring H hSize))
