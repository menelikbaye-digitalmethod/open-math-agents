import OMAStatements.S_oeis_a228214

open OMA.S_oeis_a228214 Finset

theorem L' (n : ℕ) (x y : Fin (n + 2) → Fin 5) (h : secondDiff n x = secondDiff n y) :
    ∀ k (hk : k < n + 2), (y ⟨k, hk⟩ : ℤ) - x ⟨k, hk⟩ = y 0 - x 0 + k * (y 1 - x 1 - (y 0 - x 0))
  | 0, _ | 1, _ => by simp
  | m + 2, hk => by
    have := L' n x y h m (by omega)
    have := L' n x y h (m + 1) (by omega)
    have := congrFun h ⟨m, by omega⟩
    simp [secondDiff] at *
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a228214.main := by
  intro n hn
  unfold a
  rw [show univ.image (secondDiff n) = (Fintype.piFinset fun _ => {0}ᶜ)ᶜ.image (secondDiff n) from
    (image_subset_iff.2 fun x _ => ?_).antisymm (image_subset_image (subset_univ _)), card_image_of_injOn]
  · simp [card_compl, add_comm]
  · intro x hx y hy h
    have l := L' n x y h
    have := l 9 (by omega)
    simp [show (y 1 : ℤ) - x 1 - (y 0 - x 0) = 0 by omega] at l
    obtain ⟨⟨i, _⟩, hi⟩ := by simpa using hx
    obtain ⟨⟨j, _⟩, hj⟩ := by simpa using hy
    have := l i ‹_›
    have := l j ‹_›
    have := congrArg Fin.val hi
    have := congrArg Fin.val hj
    funext ⟨k, hk⟩
    have := l k hk
    omega
  obtain ⟨i, -, hm⟩ := exists_min_image univ (fun i => (x i).val) univ_nonempty
  refine mem_image.2 ⟨fun k => ⟨(x k).1 - (x i).1, by omega⟩, by simp; exact ⟨i, Nat.sub_self _⟩, funext fun k => ?_⟩
  simp only [secondDiff]
  grind
