import OMAReductions.R_opg_hamiltonicity_of_cayley_graphs_R1

-- Credit: @Oceanswave
/-!
# Cayley graphs of prime-order groups are Hamiltonian

Proves `opg-hamiltonicity-of-cayley-graphs.R1.H1`: since `|G| = p ≥ 3` is prime and `S`
generates `G`, some `s ∈ S` satisfies `s ≠ 1`, whence `orderOf s = p`. The map `i ↦ s ^ i.val`
embeds `cycleGraph p` into `cayley S`, yielding a cycle of length `|G|`, i.e. a Hamiltonian cycle.
-/

open OMA.S_opg_hamiltonicity_of_cayley_graphs

theorem OMA.solution : OMA.R_opg_hamiltonicity_of_cayley_graphs_R1.H1 := by
  intro G _ _ _ h3 hp S hS
  have hs : ∃ s ∈ S, s ≠ (1 : G) := by
    by_contra hno
    push Not at hno
    have hle : Subgroup.closure S ≤ ⊥ := by
      rw [Subgroup.closure_le]
      exact fun x hx ↦ Subgroup.mem_bot.mpr (hno x hx)
    have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    exact hg (Subgroup.mem_bot.mp (hle (by rw [hS]; exact Subgroup.mem_top g)))
  obtain ⟨s, hsS, hs1⟩ := hs
  have hord : orderOf s = Fintype.card G :=
    (hp.eq_one_or_self_of_dvd (orderOf s) orderOf_dvd_card).resolve_left
      (orderOf_eq_one_iff.not.mpr hs1)
  let k : ℕ := Fintype.card G - 2
  have hk : k + 2 = Fintype.card G := by omega
  let f : Fin (k + 2) → G := fun i ↦ s ^ i.val
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have := i.isLt
    have := j.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf (show i.val < orderOf s by omega)
      (show j.val < orderOf s by omega) hij)
  have hstep : ∀ a b : Fin (k + 2), b - a = 1 → (cayley S).Adj (f a) (f b) := by
    intro a b hab
    have hba : b = a + 1 := sub_eq_iff_eq_add'.mp hab
    have hmul : (f a)⁻¹ * f b = s := by
      rw [hba]
      change (s ^ a.val)⁻¹ * s ^ (a + 1 : Fin (k + 2)).val = s
      have hord' : orderOf s = k + 2 := hord.trans hk.symm
      have ha1 : (a + 1 : Fin (k + 2)).val = (a.val + 1) % (k + 2) := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k + 2 by omega)]
      have hmod : (a.val + 1) % (k + 2) = (a.val + 1) % orderOf s :=
        congrArg ((a.val + 1) % ·) hord'.symm
      rw [ha1, hmod, pow_mod_orderOf, pow_succ, inv_mul_cancel_left]
    have hne : f a ≠ f b := fun h ↦ hs1 (by rw [← hmul, h, inv_mul_cancel])
    unfold cayley
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl (by rw [hmul]; exact hsS)⟩
  have hcopy : SimpleGraph.IsContained (SimpleGraph.cycleGraph (k + 2)) (cayley S) :=
    ⟨⟨⟨f, fun {a b} hab ↦ (SimpleGraph.cycleGraph_adj.mp hab).elim
      (fun h ↦ (hstep b a h).symm) (hstep a b)⟩, hf_inj⟩⟩
  obtain ⟨v, c, hc, hlen⟩ := (SimpleGraph.cycleGraph_isContained_iff (by omega)).mp hcopy
  exact fun _ ↦ ⟨v, c,
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hlen.trans hk⟩⟩
