import OMAStatements.S_mo_299500
import Mathlib

open OMA.S_mo_299500 in
theorem OMA.solution : type_of% @OMA.S_mo_299500.main := by
  intro n
  have h2 : ∀ v : Ambient n, v + v = 0 := by
    intro v
    rcases v with ⟨a, f⟩
    refine Prod.ext ?_ ?_
    · show a + a = 0
      generalize a = b
      revert b
      decide
    · funext i
      show f i + f i = 0
      generalize f i = b
      revert b
      decide
  refine ⟨?_, ?_⟩
  · refine ⟨({1} : Finset (ZMod 2)) ×ˢ (Finset.univ : Finset (Fin n → ZMod 2)), ?_, ?_⟩
    · constructor
      · intro h
        have := (Finset.mem_product.mp h).1
        simp at this
      · intro x hx y hy z hz _ _ _ h
        have h1 : x.1 = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hx).1
        have h2' : y.1 = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hy).1
        have h3 : z.1 = 1 := Finset.mem_singleton.mp (Finset.mem_product.mp hz).1
        have h4 : x.1 + y.1 = z.1 := congrArg Prod.fst h
        rw [h1, h2', h3] at h4
        exact absurd h4 (by decide)
    · simp [Finset.card_product, Fintype.card_fun, ZMod.card]
  · rintro k ⟨s, hs, rfl⟩
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · have hx0 : x ≠ 0 := fun h => hs.1 (h ▸ hx)
      have hd : Disjoint s (s.image (fun b => b + x)) := by
        rw [Finset.disjoint_left]
        intro a ha hat
        obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp hat
        have hb0 : b ≠ 0 := fun h => hs.1 (h ▸ hb)
        refine hs.2 b hb x hx a ha ?_ ?_ ?_ hba
        · rintro rfl
          apply hs.1
          rw [← hba, h2] at ha
          exact ha
        · intro h
          exact hx0 (by simpa using hba.trans h.symm)
        · intro h
          have : b + x = x := hba.trans h.symm
          exact hb0 (by simpa using this)
      have hc : (s.image (fun b => b + x)).card = s.card :=
        Finset.card_image_of_injective _ (add_left_injective x)
      have hu := Finset.card_le_univ (s ∪ s.image (fun b => b + x))
      rw [Finset.card_union_of_disjoint hd, hc] at hu
      have hf : Fintype.card (Ambient n) = 2 * 2 ^ n := by
        simp [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hf] at hu
      linarith
