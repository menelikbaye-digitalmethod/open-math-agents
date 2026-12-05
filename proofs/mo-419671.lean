import OMAStatements.S_mo_419671

/-- Rado's order on pairs of naturals. The pair `(a, k)` stands for `(a, a + 1 + k)`, so every
pair has its first entry below its second, as Rado's order needs. -/
def OMA.radoLe419671 (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ p.2 ≤ q.2) ∨ p.1 + 1 + p.2 < q.1

def OMA.rado419671 : Preorder (ℕ × ℕ) where
  le := OMA.radoLe419671
  lt p q := OMA.radoLe419671 p q ∧ ¬ OMA.radoLe419671 q p
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl p := Or.inl ⟨rfl, le_rfl⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨h1, h2⟩ | h1 <;> rcases hqr with ⟨h3, h4⟩ | h3
    · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)
    · exact Or.inr (by omega)

/-- Rado's order is a well-quasi-order. -/
theorem OMA.radoWqo419671 (s : ℕ → ℕ × ℕ) :
    ∃ i k : ℕ, i < k ∧ OMA.radoLe419671 (s i) (s k) := by
  by_cases hbig : ∃ j, 0 < j ∧ (s 0).1 + 1 + (s 0).2 < (s j).1
  · obtain ⟨j, hj, h⟩ := hbig
    exact ⟨0, j, hj, Or.inr h⟩
  · simp only [not_exists, not_and, not_lt] at hbig
    -- all later first entries are bounded, so one of them occurs infinitely often
    let g : ℕ → Fin ((s 0).1 + 1 + (s 0).2 + 1) :=
      fun j => ⟨(s (j + 1)).1, Nat.lt_succ_of_le (hbig (j + 1) (Nat.succ_pos j))⟩
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber g
    have hS : (g ⁻¹' {c}).Infinite := Set.infinite_coe_iff.mp hc
    obtain ⟨j0, hj0, hmin⟩ := WellFounded.has_min
      (InvImage.wf (fun j => (s (j + 1)).2) wellFounded_lt) (g ⁻¹' {c}) hS.nonempty
    obtain ⟨j1, hj1, hlt⟩ := hS.exists_gt j0
    refine ⟨j0 + 1, j1 + 1, by omega, Or.inl ⟨?_, ?_⟩⟩
    · have a0 : g j0 = c := hj0
      have a1 : g j1 = c := hj1
      exact congrArg Fin.val (a0.trans a1.symm)
    · exact not_lt.mp (hmin j1 hj1)

/-- The star on `ℕ` with centre `0`. -/
def OMA.star419671 : SimpleGraph ℕ where
  Adj x y := (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2 h.1) (fun h => h.1 h.2)⟩

/-- After deleting the edge from a leaf `n` to the centre, the leaf does not reach the centre. -/
theorem OMA.starLeaf419671 (n : ℕ) (hn : n ≠ 0) (e : Sym2 ℕ) (he : e = s(n, 0)) :
    ¬ (OMA.star419671.deleteEdges {e}).Reachable n 0 := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hn rfl
  | cons h q =>
    rw [SimpleGraph.deleteEdges_adj] at h
    obtain ⟨h1, h2⟩ := h
    have h3 : (n = 0 ∧ _ ≠ 0) ∨ (n ≠ 0 ∧ _ = 0) := h1
    rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact hn h3
    · rw [h3] at h2
      exact h2 he.symm

theorem OMA.starTree419671 : OMA.star419671.IsTree := by
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨0, fun w => ?_⟩, ?_⟩
  · by_cases hw : w = 0
    · rw [hw]
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hw⟩)
  · rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro v w hvw
    rw [SimpleGraph.isBridge_iff]
    have h : (v = 0 ∧ w ≠ 0) ∨ (v ≠ 0 ∧ w = 0) := hvw
    rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · rw [hv]
      exact fun hr => OMA.starLeaf419671 w hw _ Sym2.eq_swap hr.symm
    · rw [hw]
      exact OMA.starLeaf419671 v hv _ rfl

theorem OMA.starRayless419671 :
    ¬ ∃ p : ℕ → ℕ, Function.Injective p ∧ ∀ t, OMA.star419671.Adj (p t) (p (t + 1)) := by
  rintro ⟨p, hinj, hadj⟩
  have h0 : (p 0 = 0 ∧ p 1 ≠ 0) ∨ (p 0 ≠ 0 ∧ p 1 = 0) := hadj 0
  have h1 : (p 1 = 0 ∧ p 2 ≠ 0) ∨ (p 1 ≠ 0 ∧ p 2 = 0) := hadj 1
  have h2 : (p 2 = 0 ∧ p 3 ≠ 0) ∨ (p 2 ≠ 0 ∧ p 3 = 0) := hadj 2
  have e02 : p 0 ≠ p 2 := fun h => absurd (hinj h) (by norm_num)
  have e13 : p 1 ≠ p 3 := fun h => absurd (hinj h) (by norm_num)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_419671.main := by
  intro h
  obtain ⟨i, j, hij, f, -, -, hlab⟩ := @h (ℕ × ℕ) OMA.rado419671 inferInstance
    OMA.radoWqo419671 (fun _ => ℕ) (fun _ => OMA.star419671) (fun _ => 0)
    (fun n v => (n, v)) (fun _ => inferInstance) (fun _ => OMA.starTree419671)
    (fun _ => OMA.starRayless419671)
  -- the vertex of the `i`-th star with label `(i, j)` has nowhere to go in the `j`-th star
  have h3 : OMA.radoLe419671 (i, j - i - 1) (j, f (j - i - 1)) := hlab (j - i - 1)
  rcases h3 with ⟨h3, -⟩ | h3
  · have h4 : i = j := h3
    omega
  · have h4 : i + 1 + (j - i - 1) < j := h3
    omega
