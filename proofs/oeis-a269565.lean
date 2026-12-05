import OMAStatements.S_oeis_a269565

-- Credit: @oh-meh
open OMA.S_oeis_a269565

private abbrev Labels (n m : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)

private def relabel {n m : ℕ} (g : Labels n m) (p : HamPath n m) : HamPath n m := by
  let e := g.1.prodCongr g.2
  refine ⟨p.val.map e, ?_, List.Nodup.map e.injective p.property.2.1, ?_⟩
  · rw [List.isChain_map]
    exact p.property.1.imp fun v w h => by simpa [e, rook, SimpleGraph.boxProd_adj, SimpleGraph.top_adj] using h
  · exact fun v => e.apply_symm_apply v ▸ (List.mem_map_of_mem (f := e) (p.property.2.2 (e.symm v)))

private instance {n m : ℕ} : MulAction (Labels n m) (HamPath n m) where
  smul := relabel
  one_smul p := Subtype.ext <| by
    change p.val.map _ = p.val
    simp
  mul_smul g h p := Subtype.ext <| by
    change p.val.map _ = (p.val.map _).map _
    rw [List.map_map]
    rfl

private theorem free {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (p : HamPath n m) :
    MulAction.stabilizer (Labels n m) p = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
  have h := congrArg (fun t : HamPath n m => t.val) (hg : g • p = p)
  change p.val.map (g.1.prodCongr g.2) = p.val at h
  have h' v : (g.1.prodCongr g.2) v = v :=
    List.map_inj_left.mp (show p.val.map (g.1.prodCongr g.2) = p.val.map id by simpa using h) v (p.property.2.2 v)
  exact Prod.ext (Equiv.ext fun i => congrArg Prod.fst (h' (i, ⟨0, by omega⟩)))
    (Equiv.ext fun j => congrArg Prod.snd (h' (⟨0, by omega⟩, j)))

theorem OMA.solution : type_of% @OMA.S_oeis_a269565.main := fun n m hn hm => by
  let G := Labels n m
  let P := HamPath n m
  have e : P ≃ Quotient (MulAction.orbitRel G P) × G := (MulAction.selfEquivSigmaOrbitsQuotientStabilizer G P).trans
    (Equiv.sigmaEquivProdOfEquiv fun q => by
      rw [free hn hm q.out]
      exact QuotientGroup.quotientBot.toEquiv)
  change _ ∣ Nat.card P
  rw [Nat.card_congr e, Nat.card_prod, show Nat.card G = n.factorial * m.factorial by
    simp [G, Labels, Nat.card_eq_fintype_card, Fintype.card_perm]]
  apply dvd_mul_left
