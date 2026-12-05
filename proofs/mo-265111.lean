import OMAStatements.S_mo_265111
import Mathlib

open OMA.S_mo_265111

theorem OMA.solution : type_of% @OMA.S_mo_265111.main := by
  intro p q r _; classical
  refine ⟨fun ⟨u, hu, hp⟩ => ⟨fun s => (Finset.univ.filter (u · = s)).card,
    by simpa using (Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ) (t := Finset.univ) fun x _ => Finset.mem_univ (u x)).symm,
    fun i => Eq.trans ?_ (hu i), fun i j hij => let ⟨x, hi, hj⟩ := hp i j hij
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨u x, by simp [hi, hj], Finset.card_pos.2 ⟨x, by simp⟩⟩⟩,
    fun ⟨c, hs, hq, hp⟩ => ?_⟩
  · rw [Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ.filter fun x => i ∈ (u x).1)
      (t := Finset.univ.filter fun s : Pattern p q r => i ∈ s.1) fun x hx => by simpa using hx]
    refine Finset.sum_congr rfl fun s hs => congrArg Finset.card ?_
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨fun h => ⟨h ▸ hs, h⟩, And.right⟩
  · let e : Fin r ≃ Σ s : Pattern p q r, Fin (c s) := (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hs])).symm
    refine ⟨fun x => (e x).1, fun i => Eq.trans ?_ (hq i), fun i j hij => ?_⟩
    · rw [Finset.card_equiv e (s := Finset.univ.filter fun x : Fin r => i ∈ (e x).1.1)
        (t := Finset.univ.filter fun y : Σ s : Pattern p q r, Fin (c s) => i ∈ y.1.1) (fun _ => by simp),
        show (Finset.univ.filter fun y : Σ s : Pattern p q r, Fin (c s) => i ∈ y.1.1) =
          (Finset.univ.filter fun s : Pattern p q r => i ∈ s.1).sigma fun _ => Finset.univ by ext ⟨s, k⟩; simp,
        Finset.card_sigma]; simp
    · obtain ⟨s, hs', hcs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp i j hij).ne'
      exact ⟨e.symm ⟨s, ⟨0, Nat.pos_of_ne_zero hcs⟩⟩, by simpa using hs'⟩
