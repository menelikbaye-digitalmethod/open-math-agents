import OMAStatements.S_mo_165870

/-!
Disproof: in `G = ℤ` (written multiplicatively) with the two-element generating set
`S = {1, k}`, the ball of radius `1` has at most `5` elements, so `A ≤ 5`, while the ball of
radius `2k` contains `0, 1, …, k² - 1`, so `B ≥ k / 2`. Hence `A / B ≤ 10 / k → 0`,
although the group, the number of generators and the degree `d = 1` are fixed.
-/

namespace OMA.S_mo_165870.Disproof

open Pointwise

abbrev Z := Multiplicative ℤ

/-- The generating set `{1, k}`. -/
def gens (k : ℕ) : Finset Z := {Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (k : ℤ)}

abbrev T (k : ℕ) : Set Z := insert 1 (((gens k : Finset Z) : Set Z) ∪ ((gens k : Finset Z) : Set Z)⁻¹)

lemma ball_eq (k n : ℕ) : ball ((gens k : Finset Z) : Set Z) n = T k ^ n := rfl

lemma one_mem_T (k : ℕ) : (1 : Z) ∈ T k := Set.mem_insert _ _

lemma abs_le_of_mem_T (k : ℕ) (hk : 1 ≤ k) (b : Z) (hb : b ∈ T k) :
    |Multiplicative.toAdd b| ≤ (k : ℤ) := by
  simp only [T, gens, Set.mem_insert_iff, Set.mem_union, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_inv] at hb
  rcases hb with rfl | (rfl | rfl) | (h | h)
  · simp
  · simp; omega
  · simp
  · have : b = (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by rw [← h, inv_inv]
    subst this; simp; omega
  · have : b = (Multiplicative.ofAdd (k : ℤ))⁻¹ := by
      rw [Set.mem_singleton_iff] at h; rw [← h, inv_inv]
    subst this; simp

lemma abs_le_of_mem_ball (k : ℕ) (hk : 1 ≤ k) :
    ∀ n : ℕ, ∀ x ∈ T k ^ n, |Multiplicative.toAdd x| ≤ (n : ℤ) * k := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simp at hx
    subst hx; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ, Set.mem_mul] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have h1 := ih a ha
    have h2 := abs_le_of_mem_T k hk b hb
    rw [toAdd_mul]
    push_cast
    calc |Multiplicative.toAdd a + Multiplicative.toAdd b|
        ≤ |Multiplicative.toAdd a| + |Multiplicative.toAdd b| := abs_add_le _ _
      _ ≤ (n : ℤ) * k + k := add_le_add h1 h2
      _ = ((n : ℤ) + 1) * k := by ring

lemma ball_subset (k : ℕ) (hk : 1 ≤ k) (n : ℕ) :
    T k ^ n ⊆ (((Finset.range (2 * n * k + 1)).image
      (fun i : ℕ => Multiplicative.ofAdd ((i : ℤ) - n * k)) : Finset Z) : Set Z) := by
  intro x hx
  have h := abs_le_of_mem_ball k hk n x hx
  rw [abs_le] at h
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
  refine ⟨(Multiplicative.toAdd x + n * k).toNat, ?_, ?_⟩
  · have : (n : ℤ) * k = ((n * k : ℕ) : ℤ) := by push_cast; ring
    rw [this] at h ⊢
    have h2 : (2 * n * k : ℕ) = 2 * (n * k) := by ring
    rw [h2]
    omega
  · apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd]
    rw [Int.toNat_of_nonneg (by linarith)]
    ring

lemma ball_finite (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : (T k ^ n).Finite :=
  (Finset.finite_toSet _).subset (ball_subset k hk n)

lemma ncard_ball_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : (T k ^ n).ncard ≤ 2 * n * k + 1 := by
  calc (T k ^ n).ncard ≤ _ := Set.ncard_le_ncard (ball_subset k hk n) (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ (Finset.range (2 * n * k + 1)).card := Finset.card_image_le
    _ = _ := Finset.card_range _

lemma mem_ball (k : ℕ) (a b n : ℕ) (h : a + b ≤ n) :
    Multiplicative.ofAdd (((a * k + b : ℕ)) : ℤ) ∈ T k ^ n := by
  have hk : Multiplicative.ofAdd (k : ℤ) ∈ T k := by
    simp [T, gens]
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ T k := by
    simp [T, gens]
  have hmem : Multiplicative.ofAdd (k : ℤ) ^ a * Multiplicative.ofAdd (1 : ℤ) ^ b
      ∈ T k ^ (a + b) := by
    rw [pow_add]
    exact Set.mul_mem_mul (Set.pow_mem_pow hk) (Set.pow_mem_pow h1)
  have heq : Multiplicative.ofAdd (k : ℤ) ^ a * Multiplicative.ofAdd (1 : ℤ) ^ b =
      Multiplicative.ofAdd (((a * k + b : ℕ)) : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow]
    ring
  rw [← heq]
  exact Set.pow_subset_pow_right (one_mem_T k) h hmem

lemma le_ncard_ball (k : ℕ) (hk : 1 ≤ k) (m n : ℕ)
    (hsub : ∀ i < m, Multiplicative.ofAdd (i : ℤ) ∈ T k ^ n) : m ≤ (T k ^ n).ncard := by
  have hs : (((Finset.range m).image (fun i : ℕ => Multiplicative.ofAdd (i : ℤ)) : Finset Z)
      : Set Z) ⊆ T k ^ n := by
    intro x hx
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact hsub i hi
  have := Set.ncard_le_ncard hs (ball_finite k hk n)
  rw [Set.ncard_coe_finset, Finset.card_image_of_injective] at this
  · simpa using this
  · intro i j hij
    simpa using hij

lemma le_ncard_ball_n (k : ℕ) (hk : 1 ≤ k) (n : ℕ) : n + 1 ≤ (T k ^ n).ncard := by
  apply le_ncard_ball k hk
  intro i hi
  have := mem_ball k 0 i n (by omega)
  simpa using this

lemma le_ncard_ball_sq (k : ℕ) (hk : 1 ≤ k) : k * k ≤ (T k ^ (2 * k)).ncard := by
  apply le_ncard_ball k hk
  intro i hi
  have hkpos : 0 < k := hk
  have h1 : i / k < k := Nat.div_lt_of_lt_mul hi
  have h2 : i % k < k := Nat.mod_lt _ hkpos
  have := mem_ball k (i / k) (i % k) (2 * k) (by omega)
  have he : i / k * k + i % k = i := Nat.div_add_mod' i k
  rw [he] at this
  exact this

lemma ncard_T_le (k : ℕ) : (T k ^ 1).ncard ≤ 5 := by
  rw [pow_one]
  calc (T k).ncard ≤ (((gens k : Finset Z) : Set Z) ∪ ((gens k : Finset Z) : Set Z)⁻¹).ncard + 1 :=
        Set.ncard_insert_le _ _
    _ ≤ (((gens k : Finset Z) : Set Z).ncard + (((gens k : Finset Z) : Set Z)⁻¹).ncard) + 1 := by
        gcongr; exact Set.ncard_union_le _ _
    _ = 2 * (gens k).card + 1 := by rw [Set.ncard_inv, Set.ncard_coe_finset]; ring
    _ ≤ 2 * 2 + 1 := by gcongr; exact Finset.card_le_two
    _ = 5 := by norm_num

lemma closure_gens (k : ℕ) : Subgroup.closure ((gens k : Finset Z) : Set Z) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure ((gens k : Finset Z) : Set Z) :=
    Subgroup.subset_closure (by simp [gens])
  have : x = Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd x) := by
    apply Multiplicative.toAdd.injective
    simp
  rw [this]
  exact Subgroup.zpow_mem _ h1 _

lemma card_gens (k : ℕ) (hk : 2 ≤ k) : (gens k).card = 2 := by
  rw [gens, Finset.card_pair]
  intro h
  have := congrArg Multiplicative.toAdd h
  simp at this
  omega

end OMA.S_mo_165870.Disproof

open Pointwise OMA.S_mo_165870 OMA.S_mo_165870.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165870.main) := by
  intro hmain
  obtain ⟨c, hc, h⟩ := hmain Z
  set ε := c 2 1 with hε
  have hεpos : 0 < ε := hc 2 1
  obtain ⟨k, hk⟩ := exists_nat_gt (10 / ε)
  set K := k + 2 with hK
  have hK2 : 2 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := by positivity
  have hKgt : 10 / ε < (K : ℝ) := by
    have : (k : ℝ) ≤ K := by rw [hK]; push_cast; linarith
    linarith
  have hgrowth : GrowthBounds ((gens K : Finset Z) : Set Z) 1 1 (3 * K) := by
    intro n hn
    simp only [Real.rpow_one, one_mul]
    rw [ball_eq]
    have hl := le_ncard_ball_n K hK1 n
    have hu := ncard_ball_le K hK1 n
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    constructor
    · have : ((n + 1 : ℕ) : ℝ) ≤ (T K ^ n).ncard := by exact_mod_cast hl
      push_cast at this
      linarith
    · have : ((T K ^ n).ncard : ℝ) ≤ ((2 * n * K + 1 : ℕ) : ℝ) := by exact_mod_cast hu
      push_cast at this
      nlinarith
  obtain ⟨A, B, hA, hB, hbd, hle⟩ :=
    h (gens K) (closure_gens K) 1 ⟨1, 3 * K, one_pos, by positivity, hgrowth⟩
  rw [card_gens K hK2] at hle
  -- A ≤ 5
  have hA5 : A ≤ 5 := by
    have := (hbd 1 le_rfl).1
    simp only [Nat.cast_one, Real.rpow_one, mul_one] at this
    rw [ball_eq] at this
    have h5 : ((T K ^ 1).ncard : ℝ) ≤ 5 := by exact_mod_cast ncard_T_le K
    linarith
  -- K ≤ 2 B
  have hBK : (K : ℝ) ≤ 2 * B := by
    have hpos : 1 ≤ 2 * K := by omega
    have := (hbd (2 * K) hpos).2
    simp only [Real.rpow_one] at this
    rw [ball_eq] at this
    have hl : ((K * K : ℕ) : ℝ) ≤ (T K ^ (2 * K)).ncard := by
      exact_mod_cast le_ncard_ball_sq K hK1
    push_cast at hl this
    nlinarith
  -- contradiction: ε ≤ A / B ≤ 10 / K < ε
  have hAB : A / B ≤ 10 / K := by
    rw [div_le_div_iff₀ hB hKpos]
    nlinarith
  have : 10 / (K : ℝ) < ε := by
    rw [div_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hεpos] at hKgt
    linarith
  linarith
