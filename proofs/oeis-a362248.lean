import OMAStatements.S_oeis_a362248

namespace OMA.S_oeis_a362248

private lemma reach_mono {b : ℕ → ℕ} {N₁ N₂ i j : ℕ} (hN : N₁ ≤ N₂) (h : Reach b N₁ i j) :
    Reach b N₂ i j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail ⟨hs.1, le_trans hs.2.1 hN, hs.2.2⟩

private lemma reach_from_le_n {a : ℕ → ℕ} {n x u v : ℕ}
    (h : Reach (Function.update a n x) n u v) (hu : u ≤ n) (hv : v < n) :
    (u < n ∧ Reach a (n - 1) u v) ∨
      ∃ w, 1 ≤ w ∧ w ≤ n - 1 ∧ w + x = n ∧ Reach a (n - 1) w v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact Or.inl ⟨hv, Relation.ReflTransGen.refl⟩
  | @head y z hyz _ ih =>
    rcases ih hyz.2.1 with ⟨hz_lt, hz_reach⟩ | ⟨w, hw⟩
    · by_cases hy : y = n
      · subst hy
        have hbn : Function.update a y x y = x := Function.update_self y x a
        rcases hyz with ⟨hz1, _, hstep⟩
        rw [hbn] at hstep
        have hzx : z + x = y := by omega
        exact Or.inr ⟨z, hz1, by omega, hzx, hz_reach⟩
      · have hy_lt : y < n := by omega
        have hby : Function.update a n x y = a y := Function.update_of_ne hy x a
        rcases hyz with ⟨hz1, _, hstep⟩
        rw [hby] at hstep
        exact Or.inl ⟨hy_lt, Relation.ReflTransGen.head ⟨hz1, by omega, hstep⟩ hz_reach⟩
    · exact Or.inr ⟨w, hw⟩

open Classical in
private lemma reach_all_and_interval {a : ℕ → ℕ} (ha : IsA362248 a) :
    ∀ n : ℕ, 1 ≤ n →
      (∀ j ∈ Finset.Icc 1 n, Reach a n n j) ∧
      (2 ≤ n →
        1 ≤ a n ∧ a n ≤ n - 1 ∧
        ((Finset.Icc 1 (n - 1)).filter fun i => Reach a (n - 1) i (n - 1)) =
          Finset.Icc (n - a n) (n - 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn1
    by_cases hn2 : 2 ≤ n
    · set R : Finset ℕ := (Finset.Icc 1 (n - 1)).filter fun i => Reach a (n - 1) i (n - 1)
      have hcard : a n = R.card := ha.2 n hn2
      have hmem_top : n - 1 ∈ R := by
        simp only [R, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, le_rfl⟩, Relation.ReflTransGen.refl⟩
      have hne : R.Nonempty := ⟨n - 1, hmem_top⟩
      have hup : ∀ i ∈ R, ∀ k, i ≤ k → k ≤ n - 1 → k ∈ R := by
        intro i hi k hik hkn
        simp only [R, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        refine ⟨⟨by omega, hkn⟩, ?_⟩
        have hk_all := (ih k (by omega) (by omega)).1 i (Finset.mem_Icc.mpr ⟨hi.1.1, hik⟩)
        exact (reach_mono hkn hk_all).trans hi.2
      set m := R.min' hne
      have hm_mem : m ∈ R := Finset.min'_mem R hne
      have hm_bounds : 1 ≤ m ∧ m ≤ n - 1 := by
        have := (Finset.mem_filter.mp hm_mem).1
        exact Finset.mem_Icc.mp this
      have hR_eq_Icc : R = Finset.Icc m (n - 1) := by
        ext k
        constructor
        · intro hk
          have hk_le : k ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
          exact Finset.mem_Icc.mpr ⟨Finset.min'_le R k hk, hk_le⟩
        · intro hk
          rcases Finset.mem_Icc.mp hk with ⟨hmk, hkn⟩
          exact hup m hm_mem k hmk hkn
      have hcard_Icc : R.card = n - m := by
        rw [hR_eq_Icc, Nat.card_Icc]
        omega
      have ha_eq : a n = n - m := hcard.trans hcard_Icc
      have hm_eq : m = n - a n := by omega
      have ha_lo : 1 ≤ a n := by omega
      have ha_hi : a n ≤ n - 1 := by omega
      have hR_final : R = Finset.Icc (n - a n) (n - 1) := by rw [hR_eq_Icc, hm_eq]
      refine ⟨?_, fun _ => ⟨ha_lo, ha_hi, hR_final⟩⟩
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
      by_cases hjeq : j = n
      · subst hjeq; exact Relation.ReflTransGen.refl
      · have hstep1 : Reach a n n (n - a n) :=
          Relation.ReflTransGen.single ⟨by omega, by omega, Or.inr (by omega)⟩
        have hmem_m : n - a n ∈ R := by
          rw [hR_final]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hstep2 : Reach a n (n - a n) (n - 1) :=
          reach_mono (by omega) (Finset.mem_filter.mp hmem_m).2
        have hstep3 : Reach a n (n - 1) j :=
          reach_mono (by omega)
            ((ih (n - 1) (by omega) (by omega)).1 j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩))
        exact hstep1.trans (hstep2.trans hstep3)
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      refine ⟨?_, fun h => by omega⟩
      intro j hj
      have hj1 : j = 1 := by
        rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩; omega
      subst hj1
      exact Relation.ReflTransGen.refl

end OMA.S_oeis_a362248

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a362248.main := by
  intro a ha n hn
  have hmain := OMA.S_oeis_a362248.reach_all_and_interval ha n (by omega)
  rcases hmain.2 hn with ⟨ha_lo, ha_hi, hR⟩
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Function.update_eq_self]
    have hj' : j ∈ Finset.Icc 1 n := by
      rcases Finset.mem_Icc.mp hj with ⟨h1, h2⟩
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    exact hmain.1 j hj'
  · intro x hx
    have hreach := hx (n - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rcases OMA.S_oeis_a362248.reach_from_le_n hreach le_rfl (by omega) with
      ⟨hlt, _⟩ | ⟨w, hw1, hw2, hwx, hw_reach⟩
    · omega
    · have hw_mem : w ∈ ((Finset.Icc 1 (n - 1)).filter fun i =>
          OMA.S_oeis_a362248.Reach a (n - 1) i (n - 1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw1, hw2⟩, hw_reach⟩
      rw [hR, Finset.mem_Icc] at hw_mem
      omega
