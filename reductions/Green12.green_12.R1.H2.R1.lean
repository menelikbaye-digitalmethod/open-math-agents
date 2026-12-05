import OMAReductions.R_Green12_green_12_R1
import Mathlib

/-!
Green's Open Problem 12 (`OMA.R_Green12_green_12_R1.H2`): `8`-variable Cayley-path energy bound `N * E^4 ≤ |B|^5 * |V|`.

-- Credit: @perturbedmuffin

Establishes the unconditional additive-energy lower bound `N * E^4 ≤ B.card ^ 5 * V.card` on the `5`-vertex
Cayley Möbius ladder via an `8`-variable injective parametrization and two Cauchy–Schwarz steps, resolving the
entire high-energy regime `B.card ^ 20 ≤ N ^ 6 * E ^ 4` with `C = 1`, and splits `N ^ 6 * E ^ 4 < B.card ^ 20`
into intermediate energy `B.card ^ 7 ≤ N * E ^ 2` (`H1`) and low energy `N * E ^ 2 < B.card ^ 7` (`H2`).
-/

namespace OMA.R_Green12_green_12_R1_H2_R1

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ i ∈ s, f i) ^ 2 ≤ s.card * ∑ i ∈ s, f i ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2) =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 - (∑ i ∈ s, (f i : ℤ)) ^ 2) := by
    have h1 : ∀ i ∈ s, (∑ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2) =
        (s.card : ℤ) * (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (∑ j ∈ s, (f j : ℤ)) +
        ∑ j ∈ s, (f j : ℤ) ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, ((f i : ℤ) - (f j : ℤ)) ^ 2 =
          (f i : ℤ) ^ 2 - 2 * (f i : ℤ) * (f j : ℤ) + (f j : ℤ) ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have hz : (∑ i ∈ s, (f i : ℤ)) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i : ℤ) ^ 2 := by linarith
  exact_mod_cast hz

private lemma energy_four_le_card_V {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (B : Finset K) :
    Fintype.card K * (∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card) ^ 2) ^ 4 ≤
      B.card ^ 5 * (Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
        ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)).card := by
  let D : K → Finset (K × K) := fun z => (B ×ˢ B).filter (fun t => t.1 - t.2 = z)
  let r : K → ℕ := fun z => (D z).card
  let E : ℕ := ∑ z : K, r z ^ 2
  let V : Finset ((Fin 5 → K) × (Fin 5 → K)) :=
    Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i + 1, i + 2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
  change Fintype.card K * E ^ 4 ≤ B.card ^ 5 * V.card
  let F : K → Finset (Σ _a : K, (K × K) × (K × K)) :=
    fun b₃ => B.sigma (fun a => D (a - b₃) ×ˢ D (a - b₃))
  let W : Finset (K × Σ _b₃ : K,
      (Σ _a₁ : K, (K × K) × (K × K)) × (Σ _a₃ : K, (K × K) × (K × K))) :=
    (Finset.univ : Finset K) ×ˢ B.sigma (fun b₃ => F b₃ ×ˢ F b₃)
  let φ : (K × Σ _b₃ : K,
      (Σ _a₁ : K, (K × K) × (K × K)) × (Σ _a₃ : K, (K × K) × (K × K))) →
      (Fin 5 → K) × (Fin 5 → K) :=
    fun w =>
      let u := w.1
      let b₃ := w.2.1
      let a₁ := w.2.2.1.1
      let p₁ := w.2.2.1.2.1
      let p₂ := w.2.2.1.2.2
      let a₃ := w.2.2.2.1
      let p₄ := w.2.2.2.2.1
      let p₀ := w.2.2.2.2.2
      (fun i =>
        if i.val = 1 then u + (a₁ - b₃)
        else if i.val = 3 then u + (a₃ - b₃)
        else u,
       fun j =>
        if j.val = 0 then p₀.2 - u
        else if j.val = 1 then p₁.2 - u
        else if j.val = 2 then p₂.2 - u
        else if j.val = 3 then b₃ - u
        else p₄.2 - u)
  have hid1 : ∀ u y : K, u + (y - u) = y := fun _ _ => by abel
  have hid2 : ∀ u a b : K, (u + (a - b)) + (b - u) = a := fun _ _ _ => by abel
  have hid3 : ∀ u x y : K, (u + (x - y)) + (y - u) = x := fun _ _ _ => by abel
  have hmaps : Set.MapsTo φ W V := by
    rintro ⟨u, ⟨b₃, ⟨a₁, p₁, p₂⟩, ⟨a₃, p₄, p₀⟩⟩⟩ hw
    rcases Finset.mem_product.mp hw with ⟨_, hb₃_sig⟩
    rcases Finset.mem_sigma.mp hb₃_sig with ⟨hb₃, hFF⟩
    rcases Finset.mem_product.mp hFF with ⟨hF₁, hF₂⟩
    rcases Finset.mem_sigma.mp hF₁ with ⟨ha₁, hp₁₂⟩
    rcases Finset.mem_product.mp hp₁₂ with ⟨hp₁D, hp₂D⟩
    rcases Finset.mem_sigma.mp hF₂ with ⟨ha₃, hp₄₀⟩
    rcases Finset.mem_product.mp hp₄₀ with ⟨hp₄D, hp₀D⟩
    have hp₁B : (p₁.1 ∈ B ∧ p₁.2 ∈ B) ∧ p₁.1 - p₁.2 = a₁ - b₃ := by
      simpa only [D, Finset.mem_filter, Finset.mem_product] using hp₁D
    have hp₂B : (p₂.1 ∈ B ∧ p₂.2 ∈ B) ∧ p₂.1 - p₂.2 = a₁ - b₃ := by
      simpa only [D, Finset.mem_filter, Finset.mem_product] using hp₂D
    have hp₄B : (p₄.1 ∈ B ∧ p₄.2 ∈ B) ∧ p₄.1 - p₄.2 = a₃ - b₃ := by
      simpa only [D, Finset.mem_filter, Finset.mem_product] using hp₄D
    have hp₀B : (p₀.1 ∈ B ∧ p₀.2 ∈ B) ∧ p₀.1 - p₀.2 = a₃ - b₃ := by
      simpa only [D, Finset.mem_filter, Finset.mem_product] using hp₀D
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i j hj
    have hi5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      rcases i with ⟨iv, hiv⟩
      have hcases : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Or.inl (Fin.ext rfl))
      · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext rfl))))
    have hj3 : j = i ∨ j = i + 1 ∨ j = i + 2 := by
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · exact Or.inl rfl
      · rcases Finset.mem_insert.mp hj1 with rfl | hj2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Finset.mem_singleton.mp hj2))
    rcases hi5 with rfl | rfl | rfl | rfl | rfl <;>
      rcases hj3 with rfl | rfl | rfl
    · change u + (p₀.2 - u) ∈ B; rw [hid1]; exact hp₀B.1.2
    · change u + (p₁.2 - u) ∈ B; rw [hid1]; exact hp₁B.1.2
    · change u + (p₂.2 - u) ∈ B; rw [hid1]; exact hp₂B.1.2
    · change (u + (a₁ - b₃)) + (p₁.2 - u) ∈ B; rw [← hp₁B.2, hid3]; exact hp₁B.1.1
    · change (u + (a₁ - b₃)) + (p₂.2 - u) ∈ B; rw [← hp₂B.2, hid3]; exact hp₂B.1.1
    · change (u + (a₁ - b₃)) + (b₃ - u) ∈ B; rw [hid2]; exact ha₁
    · change u + (p₂.2 - u) ∈ B; rw [hid1]; exact hp₂B.1.2
    · change u + (b₃ - u) ∈ B; rw [hid1]; exact hb₃
    · change u + (p₄.2 - u) ∈ B; rw [hid1]; exact hp₄B.1.2
    · change (u + (a₃ - b₃)) + (b₃ - u) ∈ B; rw [hid2]; exact ha₃
    · change (u + (a₃ - b₃)) + (p₄.2 - u) ∈ B; rw [← hp₄B.2, hid3]; exact hp₄B.1.1
    · change (u + (a₃ - b₃)) + (p₀.2 - u) ∈ B; rw [← hp₀B.2, hid3]; exact hp₀B.1.1
    · change u + (p₄.2 - u) ∈ B; rw [hid1]; exact hp₄B.1.2
    · change u + (p₀.2 - u) ∈ B; rw [hid1]; exact hp₀B.1.2
    · change u + (p₁.2 - u) ∈ B; rw [hid1]; exact hp₁B.1.2
  have hinj : Set.InjOn φ W := by
    rintro ⟨u, ⟨b₃, ⟨a₁, p₁, p₂⟩, ⟨a₃, p₄, p₀⟩⟩⟩ hw
      ⟨u', ⟨b₃', ⟨a₁', p₁', p₂'⟩, ⟨a₃', p₄', p₀'⟩⟩⟩ hw' heq
    have hu : u = u' := congrArg (fun t => t.1 0) heq
    subst hu
    have hb₃_eq : b₃ = b₃' := sub_left_inj.mp (congrArg (fun t => t.2 3) heq)
    subst hb₃_eq
    have ha₁_eq : a₁ = a₁' := sub_left_inj.mp (add_left_cancel (congrArg (fun t => t.1 1) heq))
    subst ha₁_eq
    have ha₃_eq : a₃ = a₃' := sub_left_inj.mp (add_left_cancel (congrArg (fun t => t.1 3) heq))
    subst ha₃_eq
    have hp₀_2 : p₀.2 = p₀'.2 := sub_left_inj.mp (congrArg (fun t => t.2 0) heq)
    have hp₁_2 : p₁.2 = p₁'.2 := sub_left_inj.mp (congrArg (fun t => t.2 1) heq)
    have hp₂_2 : p₂.2 = p₂'.2 := sub_left_inj.mp (congrArg (fun t => t.2 2) heq)
    have hp₄_2 : p₄.2 = p₄'.2 := sub_left_inj.mp (congrArg (fun t => t.2 4) heq)
    rcases Finset.mem_product.mp hw with ⟨_, hb₃_sig⟩
    rcases Finset.mem_sigma.mp hb₃_sig with ⟨_, hFF⟩
    rcases Finset.mem_product.mp hFF with ⟨hF₁, hF₂⟩
    rcases Finset.mem_sigma.mp hF₁ with ⟨_, hp₁₂⟩
    rcases Finset.mem_product.mp hp₁₂ with ⟨hp₁D, hp₂D⟩
    rcases Finset.mem_sigma.mp hF₂ with ⟨_, hp₄₀⟩
    rcases Finset.mem_product.mp hp₄₀ with ⟨hp₄D, hp₀D⟩
    rcases Finset.mem_product.mp hw' with ⟨_, hb₃_sig'⟩
    rcases Finset.mem_sigma.mp hb₃_sig' with ⟨_, hFF'⟩
    rcases Finset.mem_product.mp hFF' with ⟨hF₁', hF₂'⟩
    rcases Finset.mem_sigma.mp hF₁' with ⟨_, hp₁₂'⟩
    rcases Finset.mem_product.mp hp₁₂' with ⟨hp₁D', hp₂D'⟩
    rcases Finset.mem_sigma.mp hF₂' with ⟨_, hp₄₀'⟩
    rcases Finset.mem_product.mp hp₄₀' with ⟨hp₄D', hp₀D'⟩
    have hp₁_eq : p₁ = p₁' := by
      have hd : p₁.1 - p₁.2 = p₁'.1 - p₁'.2 :=
        (Finset.mem_filter.mp hp₁D).2.trans (Finset.mem_filter.mp hp₁D').2.symm
      rw [hp₁_2] at hd
      exact Prod.ext (sub_left_inj.mp hd) hp₁_2
    have hp₂_eq : p₂ = p₂' := by
      have hd : p₂.1 - p₂.2 = p₂'.1 - p₂'.2 :=
        (Finset.mem_filter.mp hp₂D).2.trans (Finset.mem_filter.mp hp₂D').2.symm
      rw [hp₂_2] at hd
      exact Prod.ext (sub_left_inj.mp hd) hp₂_2
    have hp₄_eq : p₄ = p₄' := by
      have hd : p₄.1 - p₄.2 = p₄'.1 - p₄'.2 :=
        (Finset.mem_filter.mp hp₄D).2.trans (Finset.mem_filter.mp hp₄D').2.symm
      rw [hp₄_2] at hd
      exact Prod.ext (sub_left_inj.mp hd) hp₄_2
    have hp₀_eq : p₀ = p₀' := by
      have hd : p₀.1 - p₀.2 = p₀'.1 - p₀'.2 :=
        (Finset.mem_filter.mp hp₀D).2.trans (Finset.mem_filter.mp hp₀D').2.symm
      rw [hp₀_2] at hd
      exact Prod.ext (sub_left_inj.mp hd) hp₀_2
    rw [hp₁_eq, hp₂_eq, hp₄_eq, hp₀_eq]
  have hW_le_V : W.card ≤ V.card := Finset.card_le_card_of_injOn φ hmaps hinj
  let Q : ℕ := ∑ b₃ ∈ B, (∑ a ∈ B, r (a - b₃) ^ 2) ^ 2
  have hF_card : ∀ b₃ : K, (F b₃).card = ∑ a ∈ B, r (a - b₃) ^ 2 := by
    intro b₃
    dsimp only [F]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_product]
    dsimp only [r]
    ring
  have hW_card : W.card = Fintype.card K * Q := by
    dsimp only [W, Q]
    rw [Finset.card_product, Finset.card_univ, Finset.card_sigma]
    congr 1
    refine Finset.sum_congr rfl fun b₃ _ => ?_
    rw [Finset.card_product, hF_card b₃]
    ring
  have hWQ : Fintype.card K * Q ≤ V.card := hW_card ▸ hW_le_V
  have hE_sum : E = ∑ p ∈ B ×ˢ B, r (p.1 - p.2) := by
    dsimp only [E]
    calc ∑ z : K, r z ^ 2
        = ∑ z : K, (D z).card * r z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [r]
          ring
      _ = ∑ z : K, ∑ p ∈ B ×ˢ B, (if p.1 - p.2 = z then r z else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only [D]
          rw [← smul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      _ = ∑ p ∈ B ×ˢ B, ∑ z : K, (if p.1 - p.2 = z then r z else 0) := Finset.sum_comm
      _ = ∑ p ∈ B ×ˢ B, r (p.1 - p.2) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (p.1 - p.2)
            (fun z _ hz => if_neg (Ne.symm hz))
            (fun habs => False.elim (habs (Finset.mem_univ _))), if_pos rfl]
  let T₃ : ℕ := ∑ p ∈ B ×ˢ B, r (p.1 - p.2) ^ 2
  have hCS1 : E ^ 2 ≤ B.card ^ 2 * T₃ := by
    have hcs := sq_sum_le_card_mul_sum_sq (B ×ˢ B) (fun p => r (p.1 - p.2))
    rw [← hE_sum, Finset.card_product, ← sq] at hcs
    exact hcs
  have hT₃_eq : T₃ = ∑ b₃ ∈ B, ∑ a ∈ B, r (a - b₃) ^ 2 := by
    dsimp only [T₃]
    calc ∑ p ∈ B ×ˢ B, r (p.1 - p.2) ^ 2
        = ∑ a ∈ B, ∑ b₃ ∈ B, r (a - b₃) ^ 2 :=
          Finset.sum_product B B (fun p => r (p.1 - p.2) ^ 2)
      _ = ∑ b₃ ∈ B, ∑ a ∈ B, r (a - b₃) ^ 2 := Finset.sum_comm
  have hCS2 : T₃ ^ 2 ≤ B.card * Q := by
    rw [hT₃_eq]
    exact sq_sum_le_card_mul_sum_sq B (fun b₃ => ∑ a ∈ B, r (a - b₃) ^ 2)
  calc Fintype.card K * E ^ 4
      = Fintype.card K * (E ^ 2) ^ 2 := by ring
    _ ≤ Fintype.card K * (B.card ^ 2 * T₃) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCS1 2)
    _ = B.card ^ 4 * Fintype.card K * T₃ ^ 2 := by ring
    _ ≤ B.card ^ 4 * Fintype.card K * (B.card * Q) :=
        Nat.mul_le_mul_left _ hCS2
    _ = B.card ^ 5 * (Fintype.card K * Q) := by ring
    _ ≤ B.card ^ 5 * V.card :=
        Nat.mul_le_mul_left _ hWQ

/-- Intermediate additive-energy regime `B.card ^ 7 ≤ N * E ^ 2` with `N ^ 6 * E ^ 4 < B.card ^ 20`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let E := ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    let V := Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    64 * B.card ≤ N → N^6 < B.card^10 → 16 * B.card^4 ≤ N*E →
      N^6 * E^4 < B.card^20 → B.card^7 ≤ N * E^2 →
      B.card^15 ≤ C * (N^5 * V.card)

/-- Low additive-energy regime `N * E ^ 2 < B.card ^ 7` with `N ^ 6 * E ^ 4 < B.card ^ 20`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ {K : Type} [AddCommGroup K] [Fintype K] [DecidableEq K] (B : Finset K),
    let N := Fintype.card K
    let E := ∑ z : K, (((B ×ˢ B).filter (fun t => t.1 - t.2 = z)).card)^2
    let V := Finset.univ.filter (fun t : (Fin 5 → K) × (Fin 5 → K) =>
      ∀ i : Fin 5, ∀ j ∈ ({i, i+1, i+2} : Finset (Fin 5)), t.1 i + t.2 j ∈ B)
    64 * B.card ≤ N → N^6 < B.card^10 → 16 * B.card^4 ≤ N*E →
      N^6 * E^4 < B.card^20 → N * E^2 < B.card^7 →
      B.card^15 ≤ C * (N^5 * V.card)

theorem main : H1 → H2 → OMA.R_Green12_green_12_R1.H2 := by
  rintro ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  let C : ℕ := max 1 (max C₁ C₂)
  refine ⟨C, ?_⟩
  intro K _ _ _ B N E V hdens hsize henergy
  by_cases hhigh : B.card ^ 20 ≤ N ^ 6 * E ^ 4
  · have hB_pos : 0 < B.card := by
      by_contra h0
      have hB0 : B.card = 0 := by omega
      have hpow0 : B.card ^ 10 = 0 := by rw [hB0]; decide
      exact absurd hsize (by omega)
    have hmul : B.card ^ 5 * B.card ^ 15 ≤ B.card ^ 5 * (N ^ 5 * V.card) := by
      calc B.card ^ 5 * B.card ^ 15
          = B.card ^ 20 := by ring
        _ ≤ N ^ 6 * E ^ 4 := hhigh
        _ = N ^ 5 * (N * E ^ 4) := by ring
        _ ≤ N ^ 5 * (B.card ^ 5 * V.card) :=
            Nat.mul_le_mul_left (N ^ 5) (energy_four_le_card_V B)
        _ = B.card ^ 5 * (N ^ 5 * V.card) := by ring
    have h1 : B.card ^ 15 ≤ N ^ 5 * V.card :=
      Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hB_pos)
    have hC1 : 1 ≤ C := le_max_left _ _
    calc B.card ^ 15
        = 1 * (B.card ^ 15) := (one_mul _).symm
      _ ≤ 1 * (N ^ 5 * V.card) := Nat.mul_le_mul_left 1 h1
      _ ≤ C * (N ^ 5 * V.card) := Nat.mul_le_mul_right _ hC1
  · have hlt20 : N ^ 6 * E ^ 4 < B.card ^ 20 := by omega
    by_cases hmid : B.card ^ 7 ≤ N * E ^ 2
    · have hb : B.card ^ 15 ≤ C₁ * (N ^ 5 * V.card) :=
        hC₁ B hdens hsize henergy hlt20 hmid
      have hC_ge : C₁ ≤ C := le_trans (le_max_left C₁ C₂) (le_max_right 1 _)
      exact hb.trans (Nat.mul_le_mul_right _ hC_ge)
    · have hlow : N * E ^ 2 < B.card ^ 7 := by omega
      have hb : B.card ^ 15 ≤ C₂ * (N ^ 5 * V.card) :=
        hC₂ B hdens hsize henergy hlt20 hlow
      have hC_ge : C₂ ≤ C := le_trans (le_max_right C₁ C₂) (le_max_right 1 _)
      exact hb.trans (Nat.mul_le_mul_right _ hC_ge)

end OMA.R_Green12_green_12_R1_H2_R1
