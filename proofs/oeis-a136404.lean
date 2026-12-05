import OMAStatements.S_oeis_a136404

open OMA.S_oeis_a136404

theorem k1 {n x y : ℕ} (h : 0 < n) (a : 0 < x) (b : 0 < y) :
    (n : ℚ)⁻¹ = (x : ℚ)⁻¹ + (y : ℚ)⁻¹ ↔ x * y = n * (x + y) := by
  field_simp
  norm_cast
  constructor <;> intro h <;> linarith

theorem k2 {n : ℕ} (h : 0 < n) : 2 * A018892 n = (n ^ 2).divisors.card + 1 := by
  have : A018892 n = ((n ^ 2).divisors.filter (· ≤ n)).card := by
    rw [← Finset.card_image_of_injective _ (f := fun d => (n + d, n + n ^ 2 / d)) fun a b h => by
      simp at h; omega, ← Set.ncard_coe_finset, A018892]
    congr 1
    ext ⟨x, y⟩
    simp
    constructor
    · rintro ⟨a, b, q⟩
      have := (k1 h a (by omega)).1 q
      have : n < x := by nlinarith
      obtain ⟨d, rfl⟩ : ∃ d, x = n + d := ⟨x - n, by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e, y = n + e := ⟨y - n, by omega⟩
      have c : n ^ 2 = d * e := by nlinarith
      refine ⟨d, ⟨⟨⟨e, c⟩, h.ne'⟩, by nlinarith⟩, rfl, ?_⟩
      rw [c, Nat.mul_div_cancel_left e (by omega)]
    · rintro ⟨d, ⟨⟨⟨e, c⟩, -⟩, a⟩, rfl, rfl⟩
      rw [c, Nat.mul_div_cancel_left e (by nlinarith)]
      exact ⟨by omega, by nlinarith, (k1 h (by omega) (by nlinarith)).2 (by nlinarith)⟩
  have : ((n ^ 2).divisors.filter (· ≤ n)).card = ((n ^ 2).divisors.filter (n ≤ ·)).card :=
    Finset.card_nbij' (n ^ 2 / ·) (n ^ 2 / ·) ?_ ?_ ?_ ?_
  · have := Finset.card_union_add_card_inter ((n ^ 2).divisors.filter (· ≤ n))
      ((n ^ 2).divisors.filter (n ≤ ·))
    rw [← Finset.filter_or, ← Finset.filter_and] at this
    simp [le_total, ← le_antisymm_iff, Finset.filter_eq', h.ne'] at this
    omega
  all_goals intro d a; simp at a ⊢; obtain ⟨⟨⟨e, c⟩, -⟩, a⟩ := a; have : d * e ≠ 0 := c ▸ by positivity
  all_goals simp at this; simp [c, this, h.ne'] <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a136404.main := by
  intro m
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [IsTermA136404, IsTermA126098]
  have := k2 hm
  constructor
  · rintro ⟨-, -, h⟩
    exact ⟨hm, fun k hk _ => by linarith [h _ (by positivity) (by gcongr) ⟨k, sq k⟩, k2 hk]⟩
  · rintro ⟨-, h⟩
    refine ⟨by positivity, ⟨m, sq m⟩, ?_⟩
    rintro _ _ _ ⟨r, rfl⟩
    have hr : 0 < r := by nlinarith
    rw [← sq]
    linarith [h r hr (by nlinarith), k2 hr]
