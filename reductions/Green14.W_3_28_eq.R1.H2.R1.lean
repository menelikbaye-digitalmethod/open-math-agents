import OMAReductions.R_Green14_W_3_28_eq_R1

/-! Conditional upper bound from two finite endpoint obstructions. -/

-- Reduction Green14.W_3_28_eq.R1.H2.R1
-- Credit: @John-A-McMahon

namespace OMA.R_Green14_W_3_28_eq_R1_H2_R1

open Set

-- Every good prefix forces a red progression if its next point is red.
def H1 : Prop :=
  ∀ c : Icc (1 : Nat) 826 → Fin 2,
    (¬ ∃ s : Finset (Icc (1 : Nat) 826),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) →
    (¬ ∃ s : Finset (Icc (1 : Nat) 826),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 28 ∧ ∀ x ∈ s, c x = 1) →
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 2 * d = 827 ∧
      ∀ i < 2, ∃ x : Icc (1 : Nat) 826, (x : ℕ) = a + i * d ∧ c x = 0

-- Every good prefix forces a blue progression if its next point is blue.
def H2 : Prop :=
  ∀ c : Icc (1 : Nat) 826 → Fin 2,
    (¬ ∃ s : Finset (Icc (1 : Nat) 826),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, c x = 0) →
    (¬ ∃ s : Finset (Icc (1 : Nat) 826),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 28 ∧ ∀ x ∈ s, c x = 1) →
    ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 27 * d = 827 ∧
      ∀ i < 27, ∃ x : Icc (1 : Nat) 826, (x : ℕ) = a + i * d ∧ c x = 1

lemma lift_monoAP {M N k : ℕ} (hMN : M ≤ N)
    (c : Icc 1 N → Fin 2) (q : Fin 2)
    (h : ∃ s : Finset (Icc 1 M),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
        ∀ x ∈ s, c ⟨x, x.2.1, x.2.2.trans hMN⟩ = q) :
    ∃ s : Finset (Icc 1 N),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, c x = q := by
  classical
  let e : Icc 1 M ↪ Icc 1 N :=
    ⟨fun x => ⟨x, x.2.1, x.2.2.trans hMN⟩, by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : Icc 1 N => (z : ℕ)) hxy⟩
  obtain ⟨s, hs, hc⟩ := h
  refine ⟨s.map e, ?_, ?_⟩
  · have heq : ({(x : ℕ) | x ∈ s.map e} : Set ℕ) = {(x : ℕ) | x ∈ s} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, rfl⟩
    rw [heq]
    exact hs
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hc y hy

lemma monoAP_of_terms {N k a d : ℕ} (hk : 0 < k) (ha : 1 ≤ a)
    (hd : 0 < d) (hend : a + (k - 1) * d ≤ N)
    (c : Icc 1 N → Fin 2) (q : Fin 2)
    (hc : ∀ i < k, ∃ x : Icc 1 N, (x : ℕ) = a + i * d ∧ c x = q) :
    ∃ s : Finset (Icc 1 N),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, c x = q := by
  classical
  let value : Fin k → ℕ := fun i => a + (i : ℕ) * d
  have hvalue : Function.Injective value := by
    intro i j hij
    apply Fin.ext
    dsimp only [value] at hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  let point : Fin k → Icc 1 N := fun i =>
    ⟨value i, by
      dsimp only [value]
      have hi : (i : ℕ) ≤ k - 1 := by omega
      have hm := Nat.mul_le_mul_right d hi
      constructor <;> omega⟩
  let s : Finset (Icc 1 N) := Finset.univ.image point
  have hs : ({(x : ℕ) | x ∈ s} : Set ℕ) = Set.range value := by
    ext z
    simp [s, point]
  refine ⟨s, ?_, ?_⟩
  · rw [hs]
    refine ⟨a, d, ?_, ?_⟩
    · rw [_root_.ENat.card_coe_set_eq]
      have hr : Set.range value = value '' Set.univ := by ext z; simp
      rw [hr, hvalue.encard_image]
      simp
    · ext z
      constructor
      · rintro ⟨i, rfl⟩
        refine ⟨(i : ℕ), ?_, ?_⟩
        · exact_mod_cast i.isLt
        · simp [value]
      · rintro ⟨i, hi, rfl⟩
        have hik : i < k := by exact_mod_cast hi
        exact ⟨⟨i, hik⟩, by simp [value]⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy, hcy⟩ := hc i i.isLt
    have hyx : y = point i := by
      apply Subtype.ext
      exact hy
    simpa [hyx] using hcy

lemma extend_monoAP {k : ℕ} (hk : 0 < k)
    (c : Icc (1 : Nat) 827 → Fin 2) (q : Fin 2)
    (hlast : c ⟨827, by decide⟩ = q)
    (h : ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d = 827 ∧
      ∀ i < k - 1, ∃ x : Icc (1 : Nat) 826, (x : ℕ) = a + i * d ∧
        c ⟨(x : ℕ), x.2.1, x.2.2.trans (by decide)⟩ = q) :
    ∃ s : Finset (Icc (1 : Nat) 827),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧ ∀ x ∈ s, c x = q := by
  obtain ⟨a, d, ha, hd, hend, hc⟩ := h
  apply monoAP_of_terms hk ha hd (le_of_eq hend) c q
  intro i hi
  by_cases hilt : i < k - 1
  · obtain ⟨x, hx, hcx⟩ := hc i hilt
    exact ⟨⟨(x : ℕ), x.2.1, x.2.2.trans (by decide)⟩, hx, hcx⟩
  · have hieq : i = k - 1 := by omega
    refine ⟨⟨827, by decide⟩, ?_, hlast⟩
    rw [hieq, hend]

theorem main : H1 → H2 → OMA.R_Green14_W_3_28_eq_R1.H2 := by
  intro h1 h2
  change sInf (Green14.mixedMonoAPGuaranteeSet 3 28) ≤ 827
  apply csInf_le (OrderBot.bddBelow _)
  intro c
  let restricted : Icc (1 : Nat) 826 → Fin 2 := fun x =>
    c ⟨(x : ℕ), x.2.1, x.2.2.trans (by decide)⟩
  by_contra hbad
  have hzero : ¬ ∃ s : Finset (Icc (1 : Nat) 826),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 3 ∧ ∀ x ∈ s, restricted x = 0 := by
    intro h
    exact hbad (Or.inl (lift_monoAP (by decide) c 0 h))
  have hone : ¬ ∃ s : Finset (Icc (1 : Nat) 826),
      ({(x : ℕ) | x ∈ s}).IsAPOfLength 28 ∧ ∀ x ∈ s, restricted x = 1 := by
    intro h
    exact hbad (Or.inr (lift_monoAP (by decide) c 1 h))
  have hred := h1 restricted hzero hone
  have hblue := h2 restricted hzero hone
  have hcolor : c ⟨827, by decide⟩ = 0 ∨ c ⟨827, by decide⟩ = 1 := by
    omega
  rcases hcolor with hlast | hlast
  · exact hbad (Or.inl (extend_monoAP (k := 3) (by decide) c 0 hlast hred))
  · exact hbad (Or.inr (extend_monoAP (k := 28) (by decide) c 1 hlast hblue))

end OMA.R_Green14_W_3_28_eq_R1_H2_R1
