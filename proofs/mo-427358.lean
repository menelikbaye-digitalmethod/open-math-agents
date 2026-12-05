import OMAStatements.S_mo_427358

namespace OMA.P_mo_427358

open OMA.S_mo_427358

theorem lower (m n : ℕ) (hm : 0 < m) (P : Finset (Fin n → Fin m)) (hP : Avoiding m n P) :
    n + 1 ≤ P.card := by
  by_contra h
  rw [not_le] at h
  let e := P.equivFin
  let r : Fin n → Fin m := fun i =>
    if hi : i.val < P.card then (e.symm ⟨i.val, hi⟩).1 i else ⟨0, hm⟩
  obtain ⟨p, hp, hne⟩ := hP r
  have hj : (e ⟨p, hp⟩).val < n := by have := (e ⟨p, hp⟩).isLt; omega
  apply hne ⟨(e ⟨p, hp⟩).val, hj⟩
  simp only [r, dif_pos (e ⟨p, hp⟩).isLt, Fin.eta, Equiv.symm_apply_apply]

theorem upper (m n : ℕ) (hmn : n < m) :
    ∃ P : Finset (Fin n → Fin m), P.card = n + 1 ∧ Avoiding m n P := by
  let c : Fin (n + 1) → (Fin n → Fin m) := fun j _ => ⟨j.val, by omega⟩
  have hc : Function.Injective c := by
    intro j j' h
    by_contra hne
    have hne' : j.val ≠ j'.val := fun h' => hne (Fin.ext h')
    have hn : 0 < n := by have := j.isLt; have := j'.isLt; omega
    have := congrFun h ⟨0, hn⟩
    simp only [c, Fin.mk.injEq] at this
    exact hne' this
  refine ⟨Finset.univ.image c, by rw [Finset.card_image_of_injective _ hc]; simp, ?_⟩
  intro r
  have hcard : (Finset.univ.image (fun i => (r i).val)).card < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := fun i => (r i).val)
    simp at this
    omega
  obtain ⟨e, he, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at he
  refine ⟨c ⟨e, he⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  intro i hi
  apply hnot
  rw [Finset.mem_image]
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [hi]

theorem two (n : ℕ) (P : Finset (Fin n → Fin 2)) (hP : Avoiding 2 n P) : P = Finset.univ := by
  have h1 : ∀ a b : Fin 2, a ≠ b → b = a + 1 := by decide
  have h2 : ∀ a : Fin 2, a + 1 + 1 = a := by decide
  apply Finset.eq_univ_of_forall
  intro w
  obtain ⟨p, hp, hne⟩ := hP (fun i => w i + 1)
  have : p = w := by
    funext i
    rw [h1 _ _ (hne i), h2]
  rw [← this]; exact hp

theorem key : (∀ n : ℕ, u 2 n = 2 ^ n) ∧ (∀ m n : ℕ, n < m → u m n = n + 1) := by
  constructor
  · intro n
    have hmem : 2 ^ n ∈ {k | ∃ P : Finset (Fin n → Fin 2), P.card = k ∧ Avoiding 2 n P} := by
      refine ⟨Finset.univ, by simp, ?_⟩
      intro r
      refine ⟨fun i => r i + 1, Finset.mem_univ _, ?_⟩
      intro i
      have : ∀ a : Fin 2, a ≠ a + 1 := by decide
      exact this (r i)
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro k ⟨P, rfl, hP⟩
    rw [two n P hP]
    simp
  · intro m n hmn
    obtain ⟨P, hPc, hP⟩ := upper m n hmn
    have hmem : n + 1 ∈ {k | ∃ P : Finset (Fin n → Fin m), P.card = k ∧ Avoiding m n P} :=
      ⟨P, hPc, hP⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    rintro k ⟨Q, rfl, hQ⟩
    exact lower m n (by omega) Q hQ

end OMA.P_mo_427358

theorem OMA.solution : type_of% @OMA.S_mo_427358.main := OMA.P_mo_427358.key
