import OMAStatements.S_mo_477844
import Mathlib

open OMA.S_mo_477844

theorem OMA.solution : type_of% @OMA.S_mo_477844.main := by
  let two : PrimeIndex := ⟨2, Nat.prime_two⟩
  have z1 (z : ZMod 2) (hz : z ≠ 0) : z = 1 := (by decide : ∀ w : ZMod 2, w ≠ 0 → w = 1) z hz
  have at2 {x : AllResidues} (hx : x ∈ allowed) : x two = 1 := by
    rcases hx with h | ⟨q, hq, heq⟩
    · exact z1 _ (h two)
    · exact (heq two).trans <| z1 _ fun hz => by
        have hm := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff q.1 2).1 hz)
        rw [q.2.eq_two_or_odd.resolve_left hq] at hm; contradiction
  have nzd (p : PrimeIndex) (z : ZMod p.1) (hz : p = two → z = 0) :
      ∃ u v : ZMod p.1, u ≠ 0 ∧ v ≠ 0 ∧ u - v = z := by
    by_cases hp : p.1 = 2
    · obtain ⟨q, hq⟩ := p; subst hp; exact ⟨1, 1, one_ne_zero, one_ne_zero, by simp [hz rfl]⟩
    · have _ : Fact (1 < p.1) := ⟨p.2.one_lt⟩
      by_cases h1 : z + 1 = 0
      · have h2 : (2 : ZMod p.1) ≠ 0 := fun h0 => hp (le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p.1).1 h0)) p.2.two_le)
        exact ⟨1, 2, one_ne_zero, h2, by rw [eq_neg_iff_add_eq_zero.2 h1]; ring⟩
      · exact ⟨z + 1, 1, h1, one_ne_zero, by ring⟩
  intro x
  have h20 (hx : x two = 0) : x ∈ Differences allowed ∧ ∀ n, restrict n x ∈ Differences (allowedAt n) := by
    choose u v hu hv huv using fun p => nzd p (x p) (fun hp => hp ▸ hx)
    exact ⟨⟨u, Or.inl hu, v, Or.inl hv, funext huv⟩,
      fun n => ⟨restrict n u, Or.inl fun p => hu p.1, restrict n v, Or.inl fun p => hv p.1, funext fun p => huv p.1⟩⟩
  refine ⟨fun ⟨u, hu, v, hv, he⟩ n => (h20 (by rw [← he]; change u two - v two = 0; rw [at2 hu, at2 hv, sub_self])).2 n, fun hall => (h20 ?_).1⟩
  obtain ⟨u, hu, v, hv, he⟩ := hall 0
  let t0 : Cut 0 := ⟨two, le_rfl⟩
  have c0 {w : Stage 0} (hw : w ∈ allowedAt 0) : w t0 = 1 :=
    hw.elim (fun h => z1 _ (h t0)) fun ⟨q, hq, _⟩ => (hq (le_antisymm q.2 q.1.2.two_le)).elim
  simpa [restrict, t0, c0 hu, c0 hv] using (congrFun he t0).symm
