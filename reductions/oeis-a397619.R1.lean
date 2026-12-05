import OMAStatements.S_oeis_a397619

-- Credit: @gblacher2

namespace OMA.R_oeis_a397619_R1

/-- Convert a list of zero-based entries into a permutation with the prime adjacency property. -/
lemma witness_of_chain {n : ℕ} (l : List ℕ) (hp : l.Perm (List.range n))
    (hc : l.IsChain (fun a b => Nat.Prime (a.succ * b.succ + 1))) :
    ∃ p : Equiv.Perm (Fin n), ∀ j k : Fin n, k.val = j.val + 1 →
      Nat.Prime ((p j).val.succ * (p k).val.succ + 1) := by
  have hlen : l.length = n := hp.length_eq.trans List.length_range
  have hnodup : l.Nodup := hp.nodup_iff.mpr List.nodup_range
  let idx (j : Fin n) : Fin l.length := Fin.cast hlen.symm j
  let f (j : Fin n) : Fin n :=
    ⟨l.get (idx j), List.mem_range.mp (hp.mem_iff.mp (List.get_mem l (idx j)))⟩
  have hf : Function.Injective f := by
    intro i j hij
    have he : l.get (idx i) = l.get (idx j) := congrArg Fin.val hij
    exact Fin.ext (congrArg (fun k : Fin l.length => k.val) (hnodup.injective_get he))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro j k hjk
  change Nat.Prime ((l.get (idx j)).succ * (l.get (idx k)).succ + 1)
  have hstep : j.val + 1 < l.length := by rw [← hjk, hlen]; exact k.isLt
  have he : idx k = ⟨j.val + 1, hstep⟩ := Fin.ext hjk
  rw [he]
  exact List.isChain_iff_getElem.mp hc j.val hstep

/-- Explicit lists cover sizes up to 100. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 100 → ∃ l : List ℕ, l.Perm (List.range n) ∧
    l.IsChain (fun a b => Nat.Prime (a.succ * b.succ + 1))

/-- For each remaining odd size, place its largest entry last.
Dropping it also supplies a witness of the preceding even size. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < 2 * n + 1 → ∃ l : List ℕ,
    (l ++ [2 * n]).Perm (List.range (2 * n + 1)) ∧
    (l ++ [2 * n]).IsChain (fun a b => Nat.Prime (a.succ * b.succ + 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397619.main := by
  intro h1 h2 n
  by_cases hn : n ≤ 100
  · obtain ⟨l, hp, hc⟩ := h1 n hn
    exact witness_of_chain l hp hc
  by_cases he : n % 2 = 0
  · have hn' : n = 2 * (n / 2) := by omega
    obtain ⟨l, hp, hc⟩ := h2 (n / 2) (by omega)
    rw [List.range_succ] at hp
    rw [hn']
    exact witness_of_chain l ((List.perm_append_right_iff _).mp hp)
      (List.isChain_append.mp hc).1
  · have hn' : n = 2 * (n / 2) + 1 := by omega
    obtain ⟨l, hp, hc⟩ := h2 (n / 2) (by omega)
    exact hn'.symm ▸ witness_of_chain (l ++ [2 * (n / 2)]) hp hc

end OMA.R_oeis_a397619_R1
