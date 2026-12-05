import OMAStatements.S_mo_203326

namespace OMA.P_mo_203326

open OMA.S_mo_203326

/-- The generators indexed by naturals, with the junk value `1` outside the range. -/
def g (n k : ℕ) : BraidGroup n :=
  if h : k < n - 1 then PresentedGroup.of (⟨k, h⟩ : Fin (n - 1)) else 1

/-- The running products `g 0 * g 1 * ... * g (k - 1)`. -/
def D (n : ℕ) : ℕ → BraidGroup n
  | 0 => 1
  | k + 1 => D n k * g n k

lemma g_of (n : ℕ) (j : Fin (n - 1)) : g n j = PresentedGroup.of j := by
  simp only [g, dif_pos j.2]

lemma g_comm (n k l : ℕ) (h : k + 1 < l ∨ l + 1 < k) : g n k * g n l = g n l * g n k := by
  by_cases hk : k < n - 1
  · by_cases hl : l < n - 1
    · have hmem : (FreeGroup.of (⟨k, hk⟩ : Fin (n - 1)) * FreeGroup.of (⟨l, hl⟩ : Fin (n - 1)) *
          (FreeGroup.of (⟨l, hl⟩ : Fin (n - 1)) * FreeGroup.of (⟨k, hk⟩ : Fin (n - 1)))⁻¹) ∈
          artinRelators n := by
        left
        refine ⟨⟨k, hk⟩, ⟨l, hl⟩, ?_, rfl⟩
        rw [lt_abs]
        dsimp only
        omega
      have h1 := PresentedGroup.one_of_mem hmem
      simp only [map_mul, map_inv, mul_inv_eq_one] at h1
      simp only [g, dif_pos hk, dif_pos hl]
      exact h1
    · simp [g, hl]
  · simp [g, hk]

lemma g_braid (n k : ℕ) (h : k + 1 < n - 1) :
    g n k * g n (k + 1) * g n k = g n (k + 1) * g n k * g n (k + 1) := by
  have hk : k < n - 1 := by omega
  have hmem : (FreeGroup.of (⟨k, hk⟩ : Fin (n - 1)) * FreeGroup.of (⟨k + 1, h⟩ : Fin (n - 1)) *
      FreeGroup.of (⟨k, hk⟩ : Fin (n - 1)) * (FreeGroup.of (⟨k + 1, h⟩ : Fin (n - 1)) *
        FreeGroup.of (⟨k, hk⟩ : Fin (n - 1)) * FreeGroup.of (⟨k + 1, h⟩ : Fin (n - 1)))⁻¹) ∈
      artinRelators n := Or.inr ⟨⟨k, hk⟩, ⟨k + 1, h⟩, rfl, rfl⟩
  have h1 := PresentedGroup.one_of_mem hmem
  simp only [map_mul, map_inv, mul_inv_eq_one] at h1
  simp only [g, dif_pos hk, dif_pos h]
  exact h1

lemma D_comm (n i : ℕ) : ∀ k, k ≤ i → D n k * g n (i + 1) = g n (i + 1) * D n k := by
  intro k
  induction k with
  | zero => intro _; simp [D]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := g_comm n k (i + 1) (Or.inl (by omega))
    show D n k * g n k * g n (i + 1) = g n (i + 1) * (D n k * g n k)
    rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]

lemma D_conj (n i : ℕ) (hi : i + 1 < n - 1) :
    ∀ k, i + 2 ≤ k → D n k * g n i = g n (i + 1) * D n k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    show D n i * g n i * g n (i + 1) * g n i = g n (i + 1) * (D n i * g n i * g n (i + 1))
    have hb := g_braid n i hi
    have hc := D_comm n i i le_rfl
    calc D n i * g n i * g n (i + 1) * g n i
        = D n i * (g n i * g n (i + 1) * g n i) := by simp only [mul_assoc]
      _ = D n i * (g n (i + 1) * g n i * g n (i + 1)) := by rw [hb]
      _ = (D n i * g n (i + 1)) * g n i * g n (i + 1) := by simp only [mul_assoc]
      _ = (g n (i + 1) * D n i) * g n i * g n (i + 1) := by rw [hc]
      _ = g n (i + 1) * (D n i * g n i * g n (i + 1)) := by simp only [mul_assoc]
  | succ k hk ih =>
    show D n k * g n k * g n i = g n (i + 1) * (D n k * g n k)
    have hc := g_comm n k i (Or.inr (by omega))
    rw [mul_assoc, hc, ← mul_assoc, ih, mul_assoc]

lemma g_mem (n : ℕ) : ∀ i, i < n - 1 →
    g n i ∈ Subgroup.closure ({g n 0, D n (n - 1)} : Set (BraidGroup n)) := by
  intro i
  induction i with
  | zero => intro _; exact Subgroup.subset_closure (by simp)
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 : D n (n - 1) ∈ Subgroup.closure ({g n 0, D n (n - 1)} : Set (BraidGroup n)) :=
      Subgroup.subset_closure (by simp)
    have h3 : g n (i + 1) = D n (n - 1) * g n i * (D n (n - 1))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, D_conj n i hi (n - 1) (by omega)]
    rw [h3]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ h2 h1) (Subgroup.inv_mem _ h2)

lemma closure_top (n : ℕ) :
    Subgroup.closure ({g n 0, D n (n - 1)} : Set (BraidGroup n)) = ⊤ := by
  have hr := PresentedGroup.closure_range_of (artinRelators n)
  rw [eq_top_iff, ← hr, Subgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  rw [← g_of n j]
  exact g_mem n j j.2

lemma exists_two_gen (n : ℕ) :
    ∃ S : Finset (BraidGroup n), S.card ≤ 2 ∧ Subgroup.closure (S : Set (BraidGroup n)) = ⊤ := by
  classical
  refine ⟨{g n 0, D n (n - 1)}, Finset.card_le_two, ?_⟩
  rw [Finset.coe_insert, Finset.coe_singleton]
  exact closure_top n

lemma swap_braid (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
  have h1 := Equiv.swap_mul_swap_mul_swap hab hac
  have h2 := Equiv.swap_mul_swap_mul_swap (x := c) (y := b) (z := a) hbc.symm hac.symm
  rw [h1, Equiv.swap_comm c a]
  rw [Equiv.swap_comm b a, Equiv.swap_comm c b] at h2
  exact h2

lemma exists_perm_hom (n : ℕ) : ∃ φ : BraidGroup n →* Equiv.Perm ℕ,
    ∀ i : Fin (n - 1), φ (PresentedGroup.of i) = Equiv.swap (i : ℕ) ((i : ℕ) + 1) := by
  refine ⟨PresentedGroup.toGroup
    (f := fun i : Fin (n - 1) => Equiv.swap (i : ℕ) ((i : ℕ) + 1)) ?_,
    fun i => PresentedGroup.toGroup.of _⟩
  rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    have h' : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by
      rcases lt_abs.mp hij with h | h <;> omega
    apply Commute.eq
    apply Equiv.Perm.Disjoint.commute
    apply Equiv.Perm.disjoint_swap_swap
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or, not_false_eq_true]
    omega
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    rw [hij]
    exact swap_braid _ _ _ (by omega) (by omega) (by omega)

lemma g_not_comm (n : ℕ) (hn : 3 ≤ n) : g n 0 * g n 1 ≠ g n 1 * g n 0 := by
  obtain ⟨φ, hφ⟩ := exists_perm_hom n
  intro h
  have h0 : 0 < n - 1 := by omega
  have h1 : 1 < n - 1 := by omega
  have e0' : g n 0 = PresentedGroup.of (⟨0, h0⟩ : Fin (n - 1)) := g_of n ⟨0, h0⟩
  have e1' : g n 1 = PresentedGroup.of (⟨1, h1⟩ : Fin (n - 1)) := g_of n ⟨1, h1⟩
  have e := congrArg φ h
  rw [e0', e1', map_mul, map_mul, hφ ⟨0, h0⟩, hφ ⟨1, h1⟩] at e
  have e2 := congrArg (fun p : Equiv.Perm ℕ => p 0) e
  simp [Equiv.swap_apply_def] at e2

lemma two_le_card (n : ℕ) (hn : 3 ≤ n) (S : Finset (BraidGroup n))
    (hS : Subgroup.closure (S : Set (BraidGroup n)) = ⊤) : 2 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ 1 := by omega
  have hcomm : ∀ x ∈ (S : Set (BraidGroup n)), ∀ y ∈ (S : Set (BraidGroup n)),
      x * y = y * x := by
    intro x hx y hy
    rw [Finset.card_le_one.mp hle x hx y hy]
  have hc : IsMulCommutative (Subgroup.closure (S : Set (BraidGroup n))) :=
    Subgroup.isMulCommutative_closure hcomm
  have h0 : g n 0 ∈ Subgroup.closure (S : Set (BraidGroup n)) := by rw [hS]; trivial
  have h1 : g n 1 ∈ Subgroup.closure (S : Set (BraidGroup n)) := by rw [hS]; trivial
  exact g_not_comm n hn (setLike_mul_comm (s := Subgroup.closure (S : Set (BraidGroup n))) h0 h1)

end OMA.P_mo_203326

theorem OMA.solution : type_of% @OMA.S_mo_203326.main := by
  intro n hn
  obtain ⟨S, hS2, hS⟩ := OMA.P_mo_203326.exists_two_gen n
  have hfg : Group.FG (OMA.S_mo_203326.BraidGroup n) := Group.fg_iff'.mpr ⟨S.card, S, rfl, hS⟩
  refine ⟨hfg, ?_⟩
  apply le_antisymm
  · exact (Group.rank_le hS).trans hS2
  · obtain ⟨T, hT1, hT2⟩ := Group.rank_spec (OMA.S_mo_203326.BraidGroup n)
    rw [← hT1]
    exact OMA.P_mo_203326.two_le_card n hn T hT2
