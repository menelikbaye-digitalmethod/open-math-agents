import OMAStatements.S_arxiv_1810_00497

open OMA.S_arxiv_1810_00497

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00497.main := by
  intro X _ n T x m hm
  constructor
  · intro h U hU hx k
    obtain ⟨J, hJ, hind⟩ := h U hU hx (m * k + 1)
    have hmaps (t : ℕ) (_ : t ∈ J) : t % m ∈ Finset.range m :=
      Finset.mem_range.mpr (Nat.mod_lt _ hm)
    obtain ⟨r, _, hr⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      hmaps (by simpa using (Nat.lt_of_succ_le hJ))
    let F := J.filter fun t => t % m = r
    let q (t : ℕ) := t / m
    have hval {t : ℕ} (ht : t ∈ F) : m * q t + r = t := by
      have htr : t % m = r := (Finset.mem_filter.mp ht).2
      rw [← htr, add_comm, Nat.mod_add_div]
    have hcard : (F.image q).card = F.card := by
      apply Finset.card_image_of_injOn
      intro s hs t ht hst
      rw [← hval hs, ← hval ht, hst]
    refine ⟨F.image q, hcard.symm ▸ Nat.le_of_lt hr, ?_⟩
    intro f
    obtain ⟨y, hy⟩ := hind (fun t => f (q t))
    refine ⟨T^[r] y, ?_⟩
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, hval hs]
    exact hy s (Finset.mem_filter.mp hs).1
  · intro h U hU hx k
    obtain ⟨J, hJ, hind⟩ := h U hU hx k
    let mul (t : ℕ) := m * t
    have hcard : (J.image mul).card = J.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      exact Nat.eq_of_mul_eq_mul_left hm hab
    refine ⟨J.image mul, hcard.symm ▸ hJ, ?_⟩
    intro f
    obtain ⟨y, hy⟩ := hind (f ∘ mul)
    refine ⟨y, ?_⟩
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    change T^[m * s] y ∈ U (f (mul s))
    rw [Function.iterate_mul]
    exact hy s hs
