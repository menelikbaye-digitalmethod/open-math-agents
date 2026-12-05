import OMAStatements.S_mse_4107563
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4107563.main) := by
  classical
  intro h
  let A := Σ n : ℕ, Fin (n + 1)
  let F : Set (Set A) := {X | ∀ ⦃x y : A⦄, y ∈ X → x.1 < y.1 → x ∈ X}
  let P (n : ℕ) : Set A := {x | x.1 < n}
  obtain ⟨a, ha⟩ := h A F (fun E hE x y hy hxy => Set.mem_sInter.2 fun X hX => hE hX (hy X hX) hxy) (by
    rintro ⟨n, C, hC, hU⟩
    let B (i : Fin (n + 1)) : Set A := P n ∪ {⟨n, i⟩}
    have hs (i j) (s : B i ⊆ B j) : i = j := by rcases s (Or.inr rfl) with h | h; exacts [absurd h n.lt_irrefl, eq_of_heq (Sigma.mk.inj h).2]
    have hc (i) : ∃ j, B i ∈ C j := Set.mem_iUnion.1 <| hU ▸ show B i ∈ F from fun x y hy hxy => Or.inl (by rcases hy with hy | rfl; exacts [hxy.trans hy, hxy])
    choose c hc using hc
    have := Fintype.card_le_of_injective c fun i j e => ((hC _).total (hc i) (e ▸ hc j)).elim (hs i j) fun s => (hs j i s).symm
    simp at this)
  refine not_lt_of_ge ha ((Cardinal.mk_lt_aleph0_iff.2 (((Set.finite_range fun x : Σ i : Fin (a.1 + 1), Fin (i.1 + 1) => (⟨x.1, x.2⟩ : A)).subset fun ⟨i, j⟩ hi => ⟨⟨⟨i, hi⟩, j⟩, rfl⟩).powerset.subset fun X hX x hx => Nat.lt_succ_of_le (not_lt.1 fun hb => hX.2 (hX.1 hx hb)))).trans_le (Cardinal.aleph0_le_mk_iff.2 (Set.infinite_coe_iff.2 (Set.infinite_of_injective_forall_mem (f := fun k => P (a.1 + k + 1)) (fun i j e => ?_) fun i => ⟨fun _ _ hy hxy => hxy.trans hy, by change a.1 < a.1 + i + 1; omega⟩))))
  have h1 := Set.ext_iff.1 e ⟨a.1 + i, 0⟩
  have h2 := Set.ext_iff.1 e ⟨a.1 + j, 0⟩
  simp [P] at h1 h2
  omega
