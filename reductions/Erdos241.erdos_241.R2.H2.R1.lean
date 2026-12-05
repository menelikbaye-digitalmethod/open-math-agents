import OMAReductions.R_Erdos241_erdos_241_R2

-- Reduction Erdos241.erdos_241.R2.H2.R1 of Erdos Problem 241 integer core H2
-- Credit: @dogaozden

/-!
Proves the `k = 0` integer cube bound `Erdos241.f N 3 ^ 3 ≤ 8 * N` unconditionally for all `4 ≤ N`
via the $B_3$ pair-minus-singleton injection `((a₁, a₂), c) ↦ a₁ + a₂ + N - c` into
`Icc 1 (3 * N)` (establishing `A.card ^ 2 * (A.card - 1) ≤ 6 * N` for every $B_3$ subset
`A ⊆ Icc 1 N`), and splits the remaining `1 ≤ k` two-sided asymptotic bounds into:
- `H1`: Bose-Chowla lower bound `k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3` (proved by Bose and Chowla 1962),
- `H2`: upper bound `(k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N`.
-/

namespace OMA.R_Erdos241_erdos_241_R2_H2_R1

open Filter Finset
open scoped Asymptotics

private lemma two_mul_ordered_pairs_card (B : Finset ℕ) :
    2 * ((B ×ˢ B).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).card = B.card * (B.card + 1) := by
  let U := (B ×ˢ B).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)
  let L := (B ×ˢ B).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
  have hUL_union : U ∪ L = B ×ˢ B := by
    ext ⟨a, b⟩
    simp only [U, L, mem_union, mem_filter, mem_product]
    constructor
    · rintro (⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
    · intro hab
      rcases le_total a b with h | h
      · exact Or.inl ⟨hab, h⟩
      · exact Or.inr ⟨hab, h⟩
  have hUL_inter : U ∩ L = B.image (fun x : ℕ => (x, x)) := by
    ext ⟨a, b⟩
    simp only [U, L, mem_inter, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, h1⟩, _, h2⟩
      exact ⟨a, ha, rfl, le_antisymm h1 h2⟩
    · rintro ⟨x, hx, rfl, rfl⟩
      exact ⟨⟨⟨hx, hx⟩, le_rfl⟩, ⟨hx, hx⟩, le_rfl⟩
  have hL_eq_swap : L = U.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [U, L, mem_filter, mem_product, mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hba⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hba⟩, rfl, rfl⟩
    · rintro ⟨x, y, ⟨⟨hx, hy⟩, hxy⟩, rfl, rfl⟩
      exact ⟨⟨hy, hx⟩, hxy⟩
  have hL_card : L.card = U.card := by
    rw [hL_eq_swap]
    exact card_image_of_injective U Prod.swap_injective
  have hinter_card : (U ∩ L).card = B.card := by
    rw [hUL_inter]
    exact card_image_of_injective B (fun x y h => (Prod.mk.inj h).1)
  have hunion_card : (U ∪ L).card = B.card * B.card := by
    rw [hUL_union, card_product]
  have hsum := card_union_add_card_inter U L
  rw [hunion_card, hinter_card, hL_card] at hsum
  calc
    2 * U.card = U.card + U.card := two_mul U.card
    _ = B.card * B.card + B.card := hsum.symm
    _ = B.card * (B.card + 1) := by ring

private lemma b3_set_sq_mul_pred_le {N : ℕ} {A : Finset ℕ} (hAN : A ⊆ Icc 1 N)
    (hB3 : ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂) :
    A.card ^ 2 * (A.card - 1) ≤ 6 * N := by
  let F : ℕ → Finset ((ℕ × ℕ) × ℕ) := fun c =>
    (((A.erase c ×ˢ A.erase c).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).image
      (fun p : ℕ × ℕ => (p, c)))
  let T : Finset ((ℕ × ℕ) × ℕ) := A.biUnion F
  have hdisj : Set.PairwiseDisjoint (A : Set ℕ) F := by
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun z hz₁ hz₂ => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hz₁
      obtain ⟨_, _, heq⟩ := mem_image.mp hz₂
      exact hne (Prod.mk.inj heq).2.symm
  have hF_card : ∀ c ∈ A, 2 * (F c).card = A.card * (A.card - 1) := by
    intro c hc
    have himg : (F c).card = ((A.erase c ×ˢ A.erase c).filter (fun p : ℕ × ℕ => p.1 ≤ p.2)).card :=
      card_image_of_injective _ (fun p₁ p₂ h => (Prod.mk.inj h).1)
    rw [himg, two_mul_ordered_pairs_card, card_erase_of_mem hc]
    have hpos : 1 ≤ A.card := card_pos.mpr ⟨c, hc⟩
    rw [Nat.sub_add_cancel hpos, mul_comm]
  have hT_card : 2 * T.card = A.card ^ 2 * (A.card - 1) := by
    rw [card_biUnion hdisj, Finset.mul_sum, Finset.sum_congr rfl hF_card, sum_const, smul_eq_mul]
    ring
  let φ : (ℕ × ℕ) × ℕ → ℕ := fun q => q.1.1 + q.1.2 + N - q.2
  have hmem_T : ∀ q ∈ T,
      q.1.1 ∈ A ∧ q.1.2 ∈ A ∧ q.2 ∈ A ∧ q.1.1 ≤ q.1.2 ∧ q.1.1 ≠ q.2 ∧ q.1.2 ≠ q.2 := by
    intro q hq
    obtain ⟨c, hcA, hqF⟩ := mem_biUnion.mp hq
    obtain ⟨⟨a₁, a₂⟩, hp, rfl⟩ := mem_image.mp hqF
    rw [mem_filter, mem_product, mem_erase, mem_erase] at hp
    exact ⟨hp.1.1.2, hp.1.2.2, hcA, hp.2, hp.1.1.1, hp.1.2.1⟩
  have hφ_sub : T.image φ ⊆ Icc 1 (3 * N) := by
    intro y hy
    obtain ⟨q, hqT, rfl⟩ := mem_image.mp hy
    obtain ⟨ha₁A, ha₂A, hcA, _, _, _⟩ := hmem_T q hqT
    obtain ⟨ha₁1, ha₁N⟩ := mem_Icc.mp (hAN ha₁A)
    obtain ⟨ha₂1, ha₂N⟩ := mem_Icc.mp (hAN ha₂A)
    obtain ⟨hc1, hcN⟩ := mem_Icc.mp (hAN hcA)
    exact mem_Icc.mpr ⟨by dsimp [φ]; omega, by dsimp [φ]; omega⟩
  have hφ_inj : Set.InjOn φ (T : Set ((ℕ × ℕ) × ℕ)) := by
    rintro ⟨⟨a₁, a₂⟩, c⟩ hq₁ ⟨⟨b₁, b₂⟩, d⟩ hq₂ heq
    obtain ⟨ha₁A, ha₂A, hcA, ha_le, ha₁c, ha₂c⟩ := hmem_T _ (mem_coe.mp hq₁)
    obtain ⟨hb₁A, hb₂A, hdA, hb_le, _, _⟩ := hmem_T _ (mem_coe.mp hq₂)
    dsimp only at ha₁A ha₂A hcA ha_le ha₁c ha₂c hb₁A hb₂A hdA hb_le
    have hcN : c ≤ N := (mem_Icc.mp (hAN hcA)).2
    have hdN : d ≤ N := (mem_Icc.mp (hAN hdA)).2
    dsimp only [φ] at heq
    have hsum : a₁ + a₂ + d = b₁ + b₂ + c := by omega
    have hm_eq : (a₁ ::ₘ a₂ ::ₘ ({d} : Multiset ℕ)) = (b₁ ::ₘ b₂ ::ₘ ({c} : Multiset ℕ)) := by
      apply hB3
      · simp
      · simp
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ha₁A
        · exact ha₂A
        · exact hdA
      · intro x hx
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hb₁A
        · exact hb₂A
        · exact hcA
      · simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega
    have hcd : c = d := by
      have hc_mem : c ∈ (b₁ ::ₘ b₂ ::ₘ ({c} : Multiset ℕ)) := by simp
      rw [← hm_eq] at hc_mem
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hc_mem
      rcases hc_mem with rfl | rfl | hcd
      · exact False.elim (ha₁c rfl)
      · exact False.elim (ha₂c rfl)
      · exact hcd
    subst hcd
    have hab_sum : a₁ + a₂ = b₁ + b₂ := by omega
    have ha₁_mem : a₁ ∈ (a₁ ::ₘ a₂ ::ₘ ({c} : Multiset ℕ)) := by simp
    rw [hm_eq] at ha₁_mem
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha₁_mem
    rcases ha₁_mem with rfl | ha₁b₂ | rfl
    · have ha₂_eq : a₂ = b₂ := by omega
      subst ha₂_eq
      rfl
    · have hb₁_eq : a₁ = b₁ := by omega
      have ha₂_eq : a₂ = b₂ := by omega
      exact Prod.ext (Prod.ext hb₁_eq ha₂_eq) rfl
    · exact False.elim (ha₁c rfl)
  have hcard_le : T.card ≤ 3 * N := by
    calc
      T.card = (T.image φ).card := (card_image_of_injOn hφ_inj).symm
      _ ≤ (Icc 1 (3 * N)).card := card_le_card hφ_sub
      _ = 3 * N := by simp [Nat.card_Icc]
  omega

private lemma b3_set_cube_le_eight_mul {N : ℕ} (hN : 4 ≤ N) {A : Finset ℕ} (hAN : A ⊆ Icc 1 N)
    (hB3 : ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂) :
    A.card ^ 3 ≤ 8 * N := by
  by_cases hs : A.card ≤ 3
  · have h27 : A.card ^ 3 ≤ 3 ^ 3 := Nat.pow_le_pow_left hs 3
    omega
  · push Not at hs
    have hsq := b3_set_sq_mul_pred_le hAN hB3
    obtain ⟨m, hm⟩ : ∃ m : ℕ, A.card = m + 4 := ⟨A.card - 4, by omega⟩
    have hpoly : 3 * A.card ^ 3 + m * (m + 4) ^ 2 = 4 * (A.card ^ 2 * (A.card - 1)) := by
      rw [hm]
      change 3 * (m + 4) ^ 3 + m * (m + 4) ^ 2 = 4 * ((m + 4) ^ 2 * (m + 3))
      ring
    omega

private lemma sup_card_cube_le (S : Finset (Finset ℕ)) (B : ℕ)
    (hS : ∀ A ∈ S, A.card ^ 3 ≤ B) : (S.sup card) ^ 3 ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert A T _ ih =>
    rw [Finset.sup_insert]
    rcases le_total A.card (T.sup card) with hle | hle
    · rw [sup_eq_right.mpr hle]
      exact ih fun C hC => hS C (Finset.mem_insert_of_mem hC)
    · rw [sup_eq_left.mpr hle]
      exact hS A (Finset.mem_insert_self A T)

private lemma b3_upper_zero {N : ℕ} (hN : 4 ≤ N) :
    Erdos241.f N 3 ^ 3 ≤ 8 * N := by
  classical
  unfold Erdos241.f
  apply sup_card_cube_le
  intro A hA
  rw [mem_filter, mem_powerset] at hA
  exact b3_set_cube_le_eight_mul hN hA.1 hA.2

/-- Bose-Chowla lower bound for `1 ≤ k` (proved by Bose and Chowla 1962):
eventually `k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3`. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    k ^ 3 * N ≤ (k + 1) ^ 3 * Erdos241.f N 3 ^ 3

/-- Asymptotic upper bound for `1 ≤ k`:
eventually `(k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ N : ℕ, M ≤ N →
    (k + 1) ^ 3 * Erdos241.f N 3 ^ 3 ≤ (k + 2) ^ 3 * N

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_R2.H2 := by
  intro h1 h2 k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨4, fun N hN => ⟨by simp, ?_⟩⟩
    simpa using b3_upper_zero hN
  · obtain ⟨M₁, hM₁⟩ := h1 k hk
    obtain ⟨M₂, hM₂⟩ := h2 k hk
    exact ⟨max M₁ M₂, fun N hN =>
      ⟨hM₁ N ((le_max_left M₁ M₂).trans hN), hM₂ N ((le_max_right M₁ M₂).trans hN)⟩⟩

end OMA.R_Erdos241_erdos_241_R2_H2_R1
