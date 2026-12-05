import OMAStatements.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form
import Mathlib

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

/-- Every 3-SAT instance admits an assignment satisfying at least half of its clauses. -/
lemma exists_half_sat {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    ∃ a : Fin n → Bool, (m : ℚ) / 2 ≤ (numSat I a : ℚ) := by
  let a₀ : Fin n → Bool := fun _ => false
  let a₁ : Fin n → Bool := fun _ => true
  let S₀ := Finset.univ.filter (fun j : Fin m => ∃ k : Fin 3, a₀ (I j k).1 = (I j k).2)
  let S₁ := Finset.univ.filter (fun j : Fin m => ∃ k : Fin 3, a₁ (I j k).1 = (I j k).2)
  have huniv : S₀ ∪ S₁ = Finset.univ := by
    ext j
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    cases h : (I j 0).2
    · exact Or.inl ⟨0, by simp [a₀, h]⟩
    · exact Or.inr ⟨0, by simp [a₁, h]⟩
  have hsum : m ≤ S₀.card + S₁.card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ = (S₀ ∪ S₁).card := by rw [huniv]
      _ ≤ S₀.card + S₁.card := Finset.card_union_le S₀ S₁
  rcases le_or_gt S₀.card S₁.card with hle | hgt
  · refine ⟨a₁, ?_⟩
    have h2 : m ≤ 2 * S₁.card := by omega
    have hq : (m : ℚ) ≤ 2 * (numSat I a₁ : ℚ) := by exact_mod_cast h2
    linarith
  · refine ⟨a₀, ?_⟩
    have h2 : m ≤ 2 * S₀.card := by omega
    have hq : (m : ℚ) ≤ 2 * (numSat I a₀ : ℚ) := by exact_mod_cast h2
    linarith

private lemma no_refuter_of_always_sat {ε Δ : ℚ}
    (hall : ∀ (n : ℕ) (_hn : 1 ≤ n) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
      ∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) :
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ)) := by
  rintro ⟨f, _, hsound, hprob⟩
  rw [Filter.eventually_atTop] at hprob
  obtain ⟨N, hN⟩ := hprob
  let n := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hprob_n := hN n hnN
  have hzero : (Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
      f (encInst I) = true)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro I _
    have hf : f (encInst I) = false := hsound n I (hall n hn1 I)
    simp [hf]
  rw [hzero, Finset.card_empty] at hprob_n
  have : Nonempty (Fin n × Bool) := ⟨⟨⟨0, hn1⟩, false⟩⟩
  have hcard_pos : 0 < Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) :=
    Fintype.card_pos
  have hcard_q : (0 : ℚ) < Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) := by
    exact_mod_cast hcard_pos
  linarith

def H1 : Prop :=
  ∀ ε Δ : ℚ, 0 < ε → ε < 1 / 2 → 0 < Δ → Δ ≤ 7 / 8 →
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ))

def H2 : Prop :=
  ∀ ε Δ : ℚ, 0 < ε → ε < 1 / 2 → 7 / 8 < Δ →
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form.main := by
  intro h1 h2 ε Δ hε
  by_cases hΔ : Δ ≤ 0
  · apply no_refuter_of_always_sat
    intro n hn1 I
    have hm0 : ⌊Δ * n⌋.toNat = 0 := by
      rw [Int.toNat_eq_zero]
      exact Int.floor_nonpos (mul_nonpos_of_nonpos_of_nonneg hΔ (Nat.cast_nonneg n))
    refine ⟨fun _ => false, ?_⟩
    simp [hm0]
  · push Not at hΔ
    by_cases hε_half : 1 / 2 ≤ ε
    · apply no_refuter_of_always_sat
      intro n _ I
      obtain ⟨a, ha⟩ := exists_half_sat I
      refine ⟨a, le_trans ?_ ha⟩
      have hm_nonneg : (0 : ℚ) ≤ (⌊Δ * n⌋.toNat : ℚ) := Nat.cast_nonneg _
      nlinarith
    · push Not at hε_half
      by_cases hΔ_thresh : Δ ≤ 7 / 8
      · exact h1 ε Δ hε hε_half hΔ hΔ_thresh
      · push Not at hΔ_thresh
        exact h2 ε Δ hε hε_half hΔ_thresh

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1
