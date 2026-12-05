import OMAStatements.S_oeis_a365383

open OMA.S_oeis_a365383

theorem OMA.solution : type_of% @OMA.S_oeis_a365383.main := by
  classical
  have Rm {n k} {p : Nat.Partition n} (h : Represents p k) (j : ℕ) : Represents p (k + n * j) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      obtain ⟨xs, h1, h2⟩ := ih
      exact ⟨xs + p.parts, fun x hx => (Multiset.mem_add.1 hx).elim (h1 x) id, by simp [h2, p.parts_sum, Nat.mul_succ, add_assoc]⟩
  refine ⟨fun n => ?_, fun n t hn ⟨K, hK⟩ => by_contra fun ht => ?_⟩
  · have ev (p : Nat.Partition n) : ∃ K, ∀ k ≥ K, (Represents p (k + n) ↔ Represents p k) := by
      rcases n.eq_zero_or_pos with rfl | hn
      · exact ⟨0, fun k _ => Iff.rfl⟩
      have J {a b} (ha : Represents p (a + n)) (hb : ¬ Represents p b) (hab : a < b) (e : a % n = b % n) : False := by
        obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' hab.le).1 e
        rcases c with _ | c
        · omega
        exact hb (by convert Rm ha c using 1; rw [Nat.mul_succ] at hc; omega)
      obtain ⟨M, hM⟩ := (Set.Finite.of_finite_image (f := (· % n)) (s := {k | ¬ Represents p k ∧ Represents p (k + n)})
        ((Set.finite_Iio n).subset (by rintro _ ⟨k, -, rfl⟩; exact Nat.mod_lt _ hn))
        fun a ha b hb e => by_contra fun hne => (lt_or_gt_of_ne hne).elim (J ha.2 hb.1 · e) (J hb.2 ha.1 · e.symm)).bddAbove
      refine ⟨M + 1, fun k hk => ⟨fun h => by_contra fun h' => ?_, fun h => by simpa using Rm h 1⟩⟩
      have := hM ⟨h', h⟩
      omega
    choose K hK using ev
    refine ⟨Finset.univ.sup K, fun k hk => ?_⟩
    simp only [row, hK _ k ((Finset.le_sup (Finset.mem_univ _)).trans hk)]
  have h1 : row n (n * K) = (Finset.univ : Finset (Nat.Partition n)).card := by
    simp only [row]
    congr 1
    exact Finset.filter_true_of_mem fun p _ => by simpa using Rm (k := 0) (p := p) ⟨0, by simp, by simp⟩ K
  have h2 : row n (n * K + t) < (Finset.univ : Finset (Nat.Partition n)).card := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨.indiscrete n, Finset.mem_univ _, fun ⟨xs, hx, e⟩ => ht ?_⟩)
  · have := hK (n * K) (Nat.le_mul_of_pos_left K hn)
    omega
  refine (Nat.dvd_add_right (dvd_mul_right n K)).1 (e ▸ Multiset.dvd_sum fun x h => ?_)
  have := hx x h
  rw [Nat.Partition.indiscrete_parts hn.ne', Multiset.mem_singleton] at this
  rw [this]
