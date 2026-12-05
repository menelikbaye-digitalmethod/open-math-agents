import OMAStatements.S_mo_396913
import Mathlib

namespace OMA.P396913

open OMA.S_mo_396913

theorem spanning (m : ℕ) (hm : 2 ≤ m) :
    ∀ c ≤ m, ∀ v : Fin m ⊕ Fin m, ∃ w, w ≠ v ∧ col m v w = c := by
  intro c hc v
  rcases Nat.lt_or_ge c m with hlt | hge
  · rcases v with i | j
    · refine ⟨.inr ⟨(c + 2 * m - ((i : ℕ) + 2)) % m, Nat.mod_lt _ (by omega)⟩, by simp, ?_⟩
      show ((i : ℕ) + 1 + ((c + 2 * m - ((i : ℕ) + 2)) % m + 1)) % m = c
      have hi := i.isLt
      rw [show (i : ℕ) + 1 + ((c + 2 * m - ((i : ℕ) + 2)) % m + 1) =
          ((i : ℕ) + 2) + (c + 2 * m - ((i : ℕ) + 2)) % m by ring, Nat.add_mod_mod,
        show (i : ℕ) + 2 + (c + 2 * m - ((i : ℕ) + 2)) = c + m * 2 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · refine ⟨.inl ⟨(c + 2 * m - ((j : ℕ) + 2)) % m, Nat.mod_lt _ (by omega)⟩, by simp, ?_⟩
      show ((c + 2 * m - ((j : ℕ) + 2)) % m + 1 + ((j : ℕ) + 1)) % m = c
      have hj := j.isLt
      rw [show (c + 2 * m - ((j : ℕ) + 2)) % m + 1 + ((j : ℕ) + 1) =
          ((j : ℕ) + 2) + (c + 2 * m - ((j : ℕ) + 2)) % m by ring, Nat.add_mod_mod,
        show (j : ℕ) + 2 + (c + 2 * m - ((j : ℕ) + 2)) = c + m * 2 by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · have hcm : c = m := le_antisymm hc hge
    subst hcm
    rcases v with i | j
    · refine ⟨.inl ⟨if (i : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_, rfl⟩
      intro h
      have h2 := congrArg Fin.val (Sum.inl_injective h)
      simp only at h2
      split_ifs at h2 with h0 <;> omega
    · refine ⟨.inr ⟨if (j : ℕ) = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_, rfl⟩
      intro h
      have h2 := congrArg Fin.val (Sum.inr_injective h)
      simp only at h2
      split_ifs at h2 with h0 <;> omega

theorem no_rainbow (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    ¬ ∃ σ : Equiv.Perm (Fin m ⊕ Fin m), (∀ v, σ v ≠ v) ∧ (∀ v, σ (σ v) = v) ∧
        ∀ v w, col m v (σ v) = col m w (σ w) → w = v ∨ w = σ v := by
  rintro ⟨σ, _, hinv, hrb⟩
  have step1 : ∀ i, (σ (.inl i)).isRight := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨i0, hi0⟩ := hcon
    have hl : (σ (.inl i0)).isLeft := Sum.not_isRight.mp hi0
    obtain ⟨i1, hi1⟩ := Sum.isLeft_iff.mp hl
    have hPQ : (Finset.univ.filter (fun i : Fin m => (σ (.inl i)).isRight)).card =
        (Finset.univ.filter (fun j : Fin m => (σ (.inr j)).isLeft)).card := by
      apply Finset.card_nbij' (fun i => Sum.elim (fun _ => i) id (σ (.inl i)))
        (fun j => Sum.elim id (fun _ => j) (σ (.inr j)))
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
        obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ha
        have hb2 : σ (.inr b) = .inl a := by rw [← hb, hinv]
        simp [hb, hb2]
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
        obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ha
        have hb2 : σ (.inl b) = .inr a := by rw [← hb, hinv]
        simp [hb, hb2]
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
        obtain ⟨b, hb⟩ := Sum.isRight_iff.mp ha
        have hb2 : σ (.inr b) = .inl a := by rw [← hb, hinv]
        simp [hb, hb2]
      · intro a ha
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha
        obtain ⟨b, hb⟩ := Sum.isLeft_iff.mp ha
        have hb2 : σ (.inl b) = .inr a := by rw [← hb, hinv]
        simp [hb, hb2]
    have hQ : ∃ j0, ¬ (σ (.inr j0)).isLeft := by
      by_contra hc
      push_neg at hc
      have hQu : Finset.univ.filter (fun j : Fin m => (σ (.inr j)).isLeft) = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr (fun j => by simp [hc j])
      have hPc : (Finset.univ.filter (fun i : Fin m => (σ (.inl i)).isRight)).card =
          Fintype.card (Fin m) := by
        rw [hPQ, hQu, Finset.card_univ]
      have hPu := Finset.eq_univ_of_card _ hPc
      have hmem : i0 ∈ Finset.univ.filter (fun i : Fin m => (σ (.inl i)).isRight) := by
        rw [hPu]
        exact Finset.mem_univ i0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hi0 hmem
    obtain ⟨j0, hj0⟩ := hQ
    obtain ⟨j1, hj1⟩ := Sum.isRight_iff.mp (Sum.not_isLeft.mp hj0)
    have hc := hrb (.inl i0) (.inr j0) (by rw [hi1, hj1]; rfl)
    rw [hi1] at hc
    rcases hc with h | h <;> simp at h
  let τ : Fin m → Fin m := fun i => Sum.elim (fun _ => i) id (σ (.inl i))
  have hτ : ∀ i, σ (.inl i) = .inr (τ i) := by
    intro i
    obtain ⟨b, hb⟩ := Sum.isRight_iff.mp (step1 i)
    simp [τ, hb]
  have hτinj : Function.Injective τ := by
    intro a b hab
    have h1 : σ (.inl a) = σ (.inl b) := by rw [hτ, hτ, hab]
    exact Sum.inl_injective (σ.injective h1)
  let c : Fin m → Fin m := fun i => ⟨((i : ℕ) + 1 + ((τ i : ℕ) + 1)) % m, Nat.mod_lt _ (by omega)⟩
  have hcinj : Function.Injective c := by
    intro a b hab
    have hv : col m (.inl a) (σ (.inl a)) = col m (.inl b) (σ (.inl b)) := by
      rw [hτ, hτ]
      exact congrArg Fin.val hab
    rcases hrb _ _ hv with h | h
    · exact (Sum.inl_injective h).symm
    · rw [hτ] at h
      simp at h
  have hcb := Finite.injective_iff_bijective.mp hcinj
  have hτb := Finite.injective_iff_bijective.mp hτinj
  have hs : ∀ f : Fin m → Fin m, Function.Bijective f →
      ∑ i, ((f i : Fin m) : ℕ) = ∑ i : Fin m, (i : ℕ) := by
    intro f hf
    exact Function.Bijective.sum_comp hf (fun i : Fin m => (i : ℕ))
  have hsumc : ∑ i : Fin m, (((i : ℕ) + 1 + ((τ i : ℕ) + 1)) % m) = ∑ i : Fin m, (i : ℕ) :=
    hs c hcb
  have hexp : ∑ i : Fin m, ((i : ℕ) + 1 + ((τ i : ℕ) + 1)) =
      ∑ i : Fin m, (i : ℕ) + ∑ i : Fin m, (i : ℕ) + 2 * m := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rw [hs τ hτb]
    ring
  have hmod := Finset.sum_nat_mod Finset.univ m (fun i : Fin m => (i : ℕ) + 1 + ((τ i : ℕ) + 1))
  rw [hexp, hsumc] at hmod
  have hs2 : (∑ i : Fin m, (i : ℕ)) * 2 = m * (m - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) m]
    exact Finset.sum_range_id_mul_two m
  generalize (∑ i : Fin m, (i : ℕ)) = s at hmod hs2
  obtain ⟨t, rfl⟩ := he
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have hs' : s = (u + 1) * (2 * u + 1) := by
    have h3 : (u + 1 + (u + 1)) * (u + 1 + (u + 1) - 1) = ((u + 1) * (2 * u + 1)) * 2 := by
      rw [show u + 1 + (u + 1) - 1 = 2 * u + 1 by omega]
      ring
    exact Nat.eq_of_mul_eq_mul_right (by norm_num) (hs2.trans h3)
  subst hs'
  rw [show (u + 1) * (2 * u + 1) + (u + 1) * (2 * u + 1) + 2 * (u + 1 + (u + 1)) =
      (u + 1 + (u + 1)) * (2 * u + 3) by ring, Nat.mul_mod_right,
    show (u + 1) * (2 * u + 1) = (u + 1) + (u + 1 + (u + 1)) * u by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at hmod
  omega

end OMA.P396913

theorem OMA.solution : type_of% @OMA.S_mo_396913.main := by
  intro m hm he
  exact ⟨OMA.P396913.spanning m hm, OMA.P396913.no_rainbow m hm he⟩
