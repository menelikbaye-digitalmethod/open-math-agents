import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1

-- Credit: @Oceanswave
/-!
# Total colouring for graphs with `|V| ≤ Δ + 1`

Proves `opg-behzads-conjecture.R2.H2.R1.H1`: choosing the odd modulus
`m ∈ {Δ + 1, Δ + 2}` and an injection `idx : V → Fin m`, coloring each vertex `v` by
`2 * idx v mod m` and each edge `{u, v}` by `(idx u + idx v) mod m` yields a valid total
coloring in `Δ + 2` colors.
-/

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1.H1 := by
  intro V _ G _ hΔ hV
  let m : ℕ := if (G.maxDegree + 1) % 2 = 1 then G.maxDegree + 1 else G.maxDegree + 2
  have ⟨hm_odd, hm_le, hm_pos, hV_le⟩ :
      m % 2 = 1 ∧ m ≤ G.maxDegree + 2 ∧ 0 < m ∧ Fintype.card V ≤ m := by
    dsimp only [m]
    split_ifs <;> omega
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let idx : V → ℕ := fun v ↦ (e v : ℕ)
  have hidx_lt (v : V) : idx v < m := lt_of_lt_of_le (e v).isLt hV_le
  have hidx_inj : Function.Injective idx := fun u v h ↦ e.injective (Fin.ext h)
  have same {u v : V} (h : Nat.ModEq m (idx u) (idx v)) : u=v :=
    hidx_inj (h.eq_of_lt_of_lt (hidx_lt _) (hidx_lt _))
  let cv : V → Fin (G.maxDegree + 2) :=
    fun v ↦ ⟨(2 * idx v) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩
  let f : { g : V → V → Fin (G.maxDegree + 2) // ∀ a b, g a b = g b a } :=
    ⟨fun u v ↦ ⟨(idx u + idx v) % m, lt_of_lt_of_le (Nat.mod_lt _ hm_pos) hm_le⟩,
      fun u v ↦ Fin.ext (congrArg (· % m) (Nat.add_comm (idx u) (idx v)))⟩
  let ce : G.edgeSet → Fin (G.maxDegree + 2) := fun edge ↦ Sym2.lift f edge.1
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj hcol
    have hval : (2 * idx u) % m = (2 * idx v) % m := congrArg Fin.val hcol
    exact hadj.ne (same (Nat.ModEq.cancel_left_of_coprime
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm_odd)) hval))
  · rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne ⟨v, hv₁, hv₂⟩ hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv₁
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv₂
    have hval : (idx v + idx u) % m = (idx v + idx w) % m := by
      simpa only [ce, f, Sym2.lift_mk] using congrArg Fin.val hcol
    have huw : u=w := same (Nat.ModEq.add_left_cancel' (idx v) hval)
    subst w
    exact hne rfl
  · rintro ⟨e₁, he₁⟩ v hv hcol
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv
    have hadj : G.Adj v u := G.mem_edgeSet.mp he₁
    have hval : (idx v + idx u) % m = (2 * idx v) % m := by
      simpa only [ce, cv, f, Sym2.lift_mk] using congrArg Fin.val hcol
    rw [two_mul] at hval
    exact hadj.ne (same (Nat.ModEq.add_left_cancel' (idx v) hval)).symm
