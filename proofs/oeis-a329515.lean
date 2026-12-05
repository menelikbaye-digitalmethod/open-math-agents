import OMAStatements.S_oeis_a329515

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_a329515_proof

open OMA.S_oeis_a329515

private def hexA (r : ℕ) : ℤ := ((r + 1) / 2 : ℕ)
private def hexB (r : ℕ) : ℤ := (r / 2 : ℕ)

private def inHex (r : ℕ) (p : Point) : Prop :=
  -hexA r ≤ p.1 ∧ p.1 ≤ hexB r ∧
  -hexA r ≤ p.2 ∧ p.2 ≤ hexB r ∧
  -hexA r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hexB r

private lemma reached_iff_inHex (r : ℕ) (p : Point) :
    reached r p = true ↔ inHex r p := by
  induction r generalizing p with
  | zero =>
    simp [reached, inHex, hexA, hexB]
    constructor
    · rintro ⟨rfl, rfl⟩; omega
    · intro h; ext <;> omega
  | succ r ih =>
    simp only [reached]
    by_cases hr : r % 2 = 0
    · simp only [hr, ↓reduceIte, Bool.or_eq_true, ih]
      have ha : hexA (r + 1) = hexA r + 1 := by simp [hexA]; omega
      have hb : hexB (r + 1) = hexB r := by simp [hexB]; omega
      have hab : hexA r = hexB r := by simp [hexA, hexB]; omega
      constructor
      · rintro ((h | h) | h) <;>
        · simp only [inHex] at h ⊢
          omega
      · intro h
        simp only [inHex] at h ⊢
        by_cases hx : p.1 = -hexA (r + 1)
        · left; right; omega
        · by_cases hy : p.2 = -hexA (r + 1)
          · right; omega
          · by_cases hxy : p.1 + p.2 = -hexA (r + 1)
            · left; right; omega
            · left; left; omega
    · simp only [hr, ↓reduceIte, Bool.or_eq_true, ih]
      have ha : hexA (r + 1) = hexA r := by simp [hexA]; omega
      have hb : hexB (r + 1) = hexB r + 1 := by simp [hexB]; omega
      have hab : hexA r = hexB r + 1 := by simp [hexA, hexB]; omega
      have hb0 : 0 ≤ hexB r := by simp [hexB]; omega
      constructor
      · rintro ((h | h) | h) <;>
        · simp only [inHex] at h ⊢
          omega
      · intro h
        simp only [inHex] at h ⊢
        by_cases hx : p.1 = hexB (r + 1)
        · left; right; omega
        · by_cases hy : p.2 = hexB (r + 1)
          · right; omega
          · by_cases hxy : p.1 + p.2 = hexB (r + 1)
            · left; right; omega
            · left; left; omega

private lemma mem_endpoints_iff (r : ℕ) (p : Point) :
    p ∈ endpoints r ↔ inHex r p := by
  simp only [endpoints, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    reached_iff_inHex]
  constructor
  · exact And.right
  · intro h
    refine ⟨⟨?_, ?_⟩, h⟩
    · simp only [inHex, hexA, hexB] at h; omega
    · simp only [inHex, hexA, hexB] at h; omega

private lemma ball_subset_ball_of_le_two (u v r : ℕ) (hr : 2 ≤ r) :
    ball u v (r - 2) ⊆ ball u v r := by
  classical
  simp only [ball]
  apply Finset.image_subset_image
  intro p hp
  rw [mem_endpoints_iff] at hp ⊢
  simp only [inHex, hexA, hexB] at hp ⊢
  omega

private lemma sphere_eq_sub (u v r : ℕ) (hr : 2 ≤ r) :
    sphere u v r = (ball u v r).card - (ball u v (r - 2)).card := by
  classical
  have hlt : ¬ r < 2 := by omega
  simp only [sphere, hlt, ↓reduceIte]
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (ball_subset_ball_of_le_two u v r hr)]

private lemma sum_range_add_mul_two (a c : ℕ) :
    2 * ∑ j ∈ Finset.range a, (c + j) = a * (2 * c + a - 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases a with
    | zero => simp
    | succ a =>
      have : 2 * c + (a + 1) - 1 = 2 * c + a := by omega
      have : 2 * c + (a + 1 + 1) - 1 = 2 * c + a + 1 := by omega
      nlinarith

private lemma sum_range_sub_mul_two (b c : ℕ) (hbc : b ≤ c) :
    2 * ∑ j ∈ Finset.range (b + 1), (c - j) = (b + 1) * (2 * c - b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    have h1 : b + 1 ≤ c := hbc
    have h2 : b ≤ 2 * c := by omega
    have h3 : b + 1 ≤ 2 * c := by omega
    zify [h1, h2, h3]
    ring

private lemma card_endpoints (r : ℕ) :
    (endpoints r).card =
      if r % 2 = 0 then 3 * (r / 2) ^ 2 + 3 * (r / 2) + 1
      else 3 * (r / 2 + 1) ^ 2 := by
  set a : ℕ := (r + 1) / 2
  set b : ℕ := r / 2
  have heq : endpoints r =
      (Finset.Icc (-(a : ℤ)) (b : ℤ)).biUnion fun x =>
        (Finset.Icc (max (-(a : ℤ)) (-(a : ℤ) - x)) (min (b : ℤ) ((b : ℤ) - x))).image
          (fun y => (x, y)) := by
    ext ⟨x, y⟩
    simp only [mem_endpoints_iff, inHex, hexA, hexB, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_Icc, Prod.mk.injEq]
    constructor
    · intro h
      refine ⟨x, ⟨by omega, by omega⟩, y, ⟨by omega, by omega⟩, rfl, rfl⟩
    · rintro ⟨x', hx', y', hy', rfl, rfl⟩
      omega
  rw [heq, Finset.card_biUnion]
  · have hinner : ∀ x ∈ Finset.Icc (-(a : ℤ)) (b : ℤ),
        ((Finset.Icc (max (-(a : ℤ)) (-(a : ℤ) - x)) (min (b : ℤ) ((b : ℤ) - x))).image
          (fun y => (x, y))).card =
        (min (b : ℤ) ((b : ℤ) - x) + 1 - max (-(a : ℤ)) (-(a : ℤ) - x)).toNat := by
      intro x _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      simp [Int.card_Icc]
    rw [Finset.sum_congr rfl hinner]
    have hsplit : Finset.Icc (-(a : ℤ)) (b : ℤ) =
        Finset.Ico (-(a : ℤ)) 0 ∪ Finset.Icc 0 (b : ℤ) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Ico (-(a : ℤ)) 0) (Finset.Icc 0 (b : ℤ)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsum1 : ∑ x ∈ Finset.Ico (-(a : ℤ)) 0,
        (min (b : ℤ) ((b : ℤ) - x) + 1 - max (-(a : ℤ)) (-(a : ℤ) - x)).toNat =
        ∑ j ∈ Finset.range a, (b + 1 + j) := by
      refine Finset.sum_bij (fun x _ => (x + a).toNat) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Ico] at hx₁ hx₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ) - a, ?_, ?_⟩
        · simp only [Finset.mem_Ico]; omega
        · omega
      · intro x hx; simp only [Finset.mem_Ico] at hx; omega
    have hsum2 : ∑ x ∈ Finset.Icc 0 (b : ℤ),
        (min (b : ℤ) ((b : ℤ) - x) + 1 - max (-(a : ℤ)) (-(a : ℤ) - x)).toNat =
        ∑ j ∈ Finset.range (b + 1), (a + b + 1 - j) := by
      refine Finset.sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
      · intro x₁ hx₁ x₂ hx₂ h; simp only [Finset.mem_Icc] at hx₁ hx₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(j : ℤ), ?_, ?_⟩
        · simp only [Finset.mem_Icc]; omega
        · omega
      · intro x hx; simp only [Finset.mem_Icc] at hx; omega
    rw [hsum1, hsum2]
    have h1 := sum_range_add_mul_two a (b + 1)
    have h2 := sum_range_sub_mul_two b (a + b + 1) (by omega)
    split_ifs with hpar
    · have hab : a = b := by omega
      rw [hab] at h1 h2 ⊢
      have hmul : 2 * (∑ j ∈ Finset.range b, (b + 1 + j) +
          ∑ j ∈ Finset.range (b + 1), (b + b + 1 - j)) =
          2 * (3 * b ^ 2 + 3 * b + 1) := by
        rw [mul_add, h1, h2]
        have : 2 * (b + 1) + b - 1 = 3 * b + 1 := by omega
        have : 2 * (b + b + 1) - b = 3 * b + 2 := by omega
        nlinarith
      omega
    · have hab : a = b + 1 := by omega
      rw [hab] at h1 h2 ⊢
      have hmul : 2 * (∑ j ∈ Finset.range (b + 1), (b + 1 + j) +
          ∑ j ∈ Finset.range (b + 1), (b + 1 + b + 1 - j)) =
          2 * (3 * (b + 1) ^ 2) := by
        rw [mul_add, h1, h2]
        have : 2 * (b + 1) + (b + 1) - 1 = 3 * b + 2 := by omega
        have : 2 * (b + 1 + b + 1) - b = 3 * b + 4 := by omega
        nlinarith
      omega
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨y₁, _, rfl⟩
    rcases hp2 with ⟨y₂, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-! ### Part 1: Width 1 cylinder (`orbit 1 0`) -/

private lemma orbit_one_zero_iff (p q : Point) :
    (orbit 1 0).r p q ↔ p.2 = q.2 := by
  constructor
  · rintro ⟨k, _, h2⟩
    simp only [Nat.cast_zero, mul_zero, add_zero] at h2
    exact h2
  · intro h
    refine ⟨p.1 - q.1, ?_, ?_⟩
    · simp only [Nat.cast_one, mul_one]; linarith
    · simp only [Nat.cast_zero, mul_zero, add_zero]; exact h

private lemma card_ball_one_zero (r : ℕ) :
    (ball 1 0 r).card = r + 1 := by
  classical
  let f : Quotient (orbit 1 0) → ℤ :=
    Quotient.lift Prod.snd (fun p q h => (orbit_one_zero_iff p q).mp h)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun p q h => ?_) hxy
    apply Quotient.sound
    exact (orbit_one_zero_iff p q).mpr h
  have himg : (endpoints r).image Prod.snd = (ball 1 0 r).image f := by
    simp [ball, Finset.image_image, f]
  have hcard : (ball 1 0 r).card = ((endpoints r).image Prod.snd).card := by
    rw [himg, Finset.card_image_of_injective _ hf_inj]
  rw [hcard]
  have heq : (endpoints r).image Prod.snd = Finset.Icc (-hexA r) (hexB r) := by
    ext y
    simp only [Finset.mem_image, mem_endpoints_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp.2.2.1, hp.2.2.2.1⟩
    · intro hy
      refine ⟨(0, y), ?_, rfl⟩
      simp only [inHex, hexA, hexB] at hy ⊢
      omega
  rw [heq]
  simp only [Int.card_Icc, hexA, hexB]
  omega

private lemma sphere_one_zero (r : ℕ) :
    sphere 1 0 r = if r = 0 then 1 else 2 := by
  by_cases h0 : r = 0
  · subst h0
    simp only [sphere, Nat.ofNat_pos, ↓reduceIte, card_ball_one_zero]
  · by_cases h1 : r = 1
    · subst h1
      simp only [sphere, Nat.one_lt_ofNat, ↓reduceIte, Nat.one_ne_zero, card_ball_one_zero]
    · have hr2 : 2 ≤ r := by omega
      rw [sphere_eq_sub 1 0 r hr2, card_ball_one_zero r, card_ball_one_zero (r - 2), if_neg h0]
      omega

/-! ### Part 2: Odd width `2n + 1` cylinder (`orbit (n + 1) n`) -/

private lemma card_ball_succ_lt (n r : ℕ) (hr : r < 2 * n + 1) :
    (ball (n + 1) n r).card = (endpoints r).card := by
  classical
  simp only [ball]
  apply Finset.card_image_of_injOn
  intro p hp q hq heq
  simp only [Finset.mem_coe, mem_endpoints_iff] at hp hq
  have hrel : (orbit (n + 1) n).r p q := Quotient.exact heq
  rcases hrel with ⟨k, h1, h2⟩
  have hsum : p.1 + p.2 = q.1 + q.2 + k * (2 * (n : ℤ) + 1) := by
    push_cast at h1 h2; linarith
  have hbound1 : -hexA r ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ hexB r := ⟨hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hbound2 : -hexA r ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ hexB r := ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
  have hrab : hexA r + hexB r = (r : ℤ) := by simp [hexA, hexB]; omega
  have hkn : -(r : ℤ) ≤ k * (2 * (n : ℤ) + 1) ∧ k * (2 * (n : ℤ) + 1) ≤ (r : ℤ) := by
    constructor <;> linarith
  have hk0 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : k ≤ -1 := by omega
      have : k * (2 * (n : ℤ) + 1) ≤ -(2 * (n : ℤ) + 1) := by nlinarith
      omega
    · have : 1 ≤ k := by omega
      have : 2 * (n : ℤ) + 1 ≤ k * (2 * (n : ℤ) + 1) := by nlinarith
      omega
  subst hk0
  ext <;> simp [h1, h2]

private def linInv (n : ℕ) (p : Point) : ℤ :=
  (n : ℤ) * p.1 - ((n : ℤ) + 1) * p.2

private lemma orbit_succ_iff (n : ℕ) (p q : Point) :
    (orbit (n + 1) n).r p q ↔ linInv n p = linInv n q := by
  constructor
  · rintro ⟨k, h1, h2⟩
    simp only [linInv]
    push_cast at h1 h2
    nlinarith
  · intro h
    simp only [linInv] at h
    refine ⟨(p.1 - q.1) - (p.2 - q.2), ?_, ?_⟩
    · push_cast; linarith
    · linarith

private lemma card_ball_succ_eq_card_image (n r : ℕ) :
    (ball (n + 1) n r).card = ((endpoints r).image (linInv n)).card := by
  classical
  let f : Quotient (orbit (n + 1) n) → ℤ :=
    Quotient.lift (linInv n) (fun p q h => (orbit_succ_iff n p q).mp h)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun p q h => ?_) hxy
    apply Quotient.sound
    exact (orbit_succ_iff n p q).mpr h
  have himg : (endpoints r).image (linInv n) = (ball (n + 1) n r).image f := by
    simp [ball, Finset.image_image, f]
  rw [himg, Finset.card_image_of_injective _ hf_inj]

private lemma int_ediv_bounds (x d : ℤ) (hd : 0 < d) :
    x - (d - 1) ≤ d * (x / d) ∧ d * (x / d) ≤ x := by
  have h1 := Int.mul_ediv_add_emod x d
  have h2 := Int.emod_nonneg x (ne_of_gt hd)
  have h3 := Int.emod_lt_of_pos x hd
  constructor <;> linarith

private lemma exists_inHex_middle (n : ℕ) (a b z : ℤ)
    (hn : 0 < n) (ha : (n : ℤ) + 1 ≤ a) (hb : (n : ℤ) ≤ b)
    (hz_lo : -((n : ℤ) * a + ((n : ℤ) + 1) * b) + (n : ℤ) ^ 2 ≤ z)
    (hz_hi : z ≤ (n : ℤ) * b + ((n : ℤ) + 1) * a - (n : ℤ) ^ 2) :
    ∃ k : ℤ,
      -a ≤ -z + k * ((n : ℤ) + 1) ∧ -z + k * ((n : ℤ) + 1) ≤ b ∧
      -a ≤ -z + k * (n : ℤ) ∧ -z + k * (n : ℤ) ≤ b ∧
      -a ≤ (-z + k * ((n : ℤ) + 1)) + (-z + k * (n : ℤ)) ∧
      (-z + k * ((n : ℤ) + 1)) + (-z + k * (n : ℤ)) ≤ b := by
  set N : ℤ := (n : ℤ)
  have hN : 1 ≤ N := by omega
  set u1 : ℤ := (z + b) / (N + 1)
  set u2 : ℤ := (z + b) / N
  set u3 : ℤ := (2 * z + b) / (2 * N + 1)
  set k : ℤ := min u1 (min u2 u3)
  have hu1L : z + b - N ≤ (N + 1) * u1 := by
    have := (int_ediv_bounds (z + b) (N + 1) (by omega)).1; linarith
  have hu1U : (N + 1) * u1 ≤ z + b := (int_ediv_bounds (z + b) (N + 1) (by omega)).2
  have hu2L : z + b - (N - 1) ≤ N * u2 := (int_ediv_bounds (z + b) N (by omega)).1
  have hu2U : N * u2 ≤ z + b := (int_ediv_bounds (z + b) N (by omega)).2
  have hu3L : 2 * z + b - 2 * N ≤ (2 * N + 1) * u3 := by
    have := (int_ediv_bounds (2 * z + b) (2 * N + 1) (by omega)).1; linarith
  have hu3U : (2 * N + 1) * u3 ≤ 2 * z + b := (int_ediv_bounds (2 * z + b) (2 * N + 1) (by omega)).2
  have hk1 : k ≤ u1 := min_le_left _ _
  have hk2 : k ≤ u2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hk3 : k ≤ u3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hup1 : k * (N + 1) ≤ z + b := by nlinarith only [hN, hk1, hu1U]
  have hup2 : k * N ≤ z + b := by nlinarith only [hN, hk2, hu2U]
  have hup3 : k * (2 * N + 1) ≤ 2 * z + b := by nlinarith only [hN, hk3, hu3U]
  have hlow : z - a ≤ k * (N + 1) ∧ z - a ≤ k * N ∧ 2 * z - a ≤ k * (2 * N + 1) := by
    have hkcases : k = u1 ∨ k = u2 ∨ k = u3 := by
      rcases min_cases u1 (min u2 u3) with ⟨h, _⟩ | ⟨h, _⟩
      · left; exact h
      · rcases min_cases u2 u3 with ⟨h2, _⟩ | ⟨h3, _⟩
        · right; left; linarith
        · right; right; linarith
    rcases hkcases with h | h | h
    · rw [h]
      refine ⟨by linarith,
        by nlinarith only [hN, hu1L, hz_hi],
        by nlinarith only [hN, hb, hu1L, hz_hi]⟩
    · rw [h]
      refine ⟨by nlinarith only [hN, hu2L, hz_lo],
        by linarith,
        by nlinarith only [hN, hb, hu2L, hz_lo]⟩
    · rw [h]
      refine ⟨?_, by nlinarith only [hN, ha, hu3L, hz_hi], by linarith⟩
      have h1 : (N + 1) * (2 * z + b - 2 * N) ≤ (N + 1) * ((2 * N + 1) * u3) := by
        nlinarith only [hN, hu3L]
      have h2 : (2 * N + 1) * (z - a) ≤ (N + 1) * (2 * z + b - 2 * N) := by
        nlinarith only [hN, ha, hz_lo]
      nlinarith only [hN, h1, h2]
  exact ⟨k, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma gapPair_inj (n q₁ t₁ q₂ t₂ : ℕ) (ht1 : t₁ < n) (ht2 : t₂ < n)
    (hsum : (q₁ : ℤ) * (n : ℤ) + (t₁ : ℤ) = (q₂ : ℤ) * (n : ℤ) + (t₂ : ℤ)) :
    q₁ = q₂ ∧ t₁ = t₂ := by
  have h1 : (q₁ : ℤ) = (q₂ : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (q₁ : ℤ) + 1 ≤ (q₂ : ℤ) := by omega
      nlinarith
    · have : (q₂ : ℤ) + 1 ≤ (q₁ : ℤ) := by omega
      nlinarith
  have hq : q₁ = q₂ := Int.ofNat.inj h1
  subst hq
  exact ⟨rfl, by omega⟩

private def gapPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n ×ˢ Finset.range n).filter (fun qt => qt.1 < qt.2)

private lemma two_mul_card_gapPairs (n : ℕ) :
    2 * (gapPairs n).card = n * (n - 1) := by
  induction n with
  | zero =>
    simp [gapPairs]
  | succ n ih =>
    have heq : gapPairs (n + 1) =
        gapPairs n ∪ (Finset.range n).image (fun q => (q, n)) := by
      ext ⟨q, t⟩
      simp only [gapPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hq, ht⟩, hlt⟩
        by_cases htn : t = n
        · right; exact ⟨q, by omega, rfl, htn.symm⟩
        · left; exact ⟨⟨by omega, by omega⟩, hlt⟩
      · rintro (⟨⟨hq, ht⟩, hlt⟩ | ⟨q', hq', rfl, rfl⟩)
        · exact ⟨⟨by omega, by omega⟩, hlt⟩
        · exact ⟨⟨by omega, by omega⟩, hq'⟩
    have hdisj : Disjoint (gapPairs n) ((Finset.range n).image (fun q => (q, n))) := by
      rw [Finset.disjoint_left]
      intro ⟨q, t⟩ h1 h2
      simp only [gapPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1
      simp only [Finset.mem_image, Prod.mk.injEq] at h2
      rcases h2 with ⟨_, _, _, rfl⟩
      omega
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_range, mul_add, ih]
    cases n with
    | zero => simp
    | succ k =>
      have : k + 1 - 1 = k := by omega
      have : k + 1 + 1 - 1 = k + 1 := by omega
      rw [‹k + 1 - 1 = k›, ‹k + 1 + 1 - 1 = k + 1›]
      ring

private lemma no_gap_rep (n q t : ℕ) (hn : 0 < n) (hqt : q < t) (htn : t < n)
    (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (n : ℤ) * u + ((n : ℤ) + 1) * v ≠ (q : ℤ) * (n : ℤ) + (t : ℤ) := by
  intro heq
  have hmod : v % (n : ℤ) = (t : ℤ) := by
    have h1 : ((n : ℤ) * u + ((n : ℤ) + 1) * v) % (n : ℤ) = v % (n : ℤ) := by
      have : (n : ℤ) * u + ((n : ℤ) + 1) * v = v + (u + v) * (n : ℤ) := by ring
      rw [this, Int.add_mul_emod_self_right]
    have h2 : ((q : ℤ) * (n : ℤ) + (t : ℤ)) % (n : ℤ) = (t : ℤ) := by
      rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [← h1, heq, h2]
  have hvt : (t : ℤ) ≤ v := by
    have hdiv := Int.mul_ediv_add_emod v (n : ℤ)
    have hq0 : 0 ≤ v / (n : ℤ) := Int.ediv_nonneg hv (by omega)
    nlinarith
  nlinarith

private lemma card_ball_succ_ge (n r : ℕ) (hn : 0 < n) (hr : 2 * n + 1 ≤ r) :
    (ball (n + 1) n r).card = (2 * n + 1) * r + n + 1 - n ^ 2 := by
  rw [card_ball_succ_eq_card_image n r]
  set a : ℤ := hexA r
  set b : ℤ := hexB r
  have ha : (n : ℤ) + 1 ≤ a := by simp only [a, hexA]; omega
  have hb : (n : ℤ) ≤ b := by simp only [b, hexB]; omega
  have hab : a + b = (r : ℤ) := by simp only [a, b, hexA, hexB]; omega
  set L : ℤ := -((n : ℤ) * a + ((n : ℤ) + 1) * b)
  set H : ℤ := (n : ℤ) * b + ((n : ℤ) + 1) * a
  have hHL : H - L = (2 * (n : ℤ) + 1) * (r : ℤ) := by nlinarith
  let gapsTop : Finset ℤ := (gapPairs n).image (fun qt => H - ((qt.1 : ℤ) * (n : ℤ) + (qt.2 : ℤ)))
  let gapsBot : Finset ℤ := (gapPairs n).image (fun qt => L + ((qt.1 : ℤ) * (n : ℤ) + (qt.2 : ℤ)))
  have himg : (endpoints r).image (linInv n) = Finset.Icc L H \ (gapsTop ∪ gapsBot) := by
    ext z
    simp only [Finset.mem_image, mem_endpoints_iff, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_union, gapsTop, gapsBot, gapPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨x, y⟩, hhex, rfl⟩
      simp only [inHex] at hhex
      have hx1 : -a ≤ x := hhex.1
      have hx2 : x ≤ b := hhex.2.1
      have hy1 : -a ≤ y := hhex.2.2.1
      have hy2 : y ≤ b := hhex.2.2.2.1
      refine ⟨⟨by simp only [linInv]; nlinarith, by simp only [linInv]; nlinarith⟩, ?_⟩
      rintro (⟨⟨q, t⟩, ⟨⟨hqn, htn⟩, hqt⟩, htop⟩ | ⟨⟨q, t⟩, ⟨⟨hqn, htn⟩, hqt⟩, hbot⟩)
      · have heq : (n : ℤ) * (b - x) + ((n : ℤ) + 1) * (a + y) =
            (q : ℤ) * (n : ℤ) + (t : ℤ) := by
          simp only [linInv] at htop; linarith
        exact no_gap_rep n q t hn hqt htn (b - x) (a + y) (by omega) (by omega) heq
      · have heq : (n : ℤ) * (a + x) + ((n : ℤ) + 1) * (b - y) =
            (q : ℤ) * (n : ℤ) + (t : ℤ) := by
          simp only [linInv] at hbot; linarith
        exact no_gap_rep n q t hn hqt htn (a + x) (b - y) (by omega) (by omega) heq
    · rintro ⟨⟨hzL, hzH⟩, hnotgap⟩
      push Not at hnotgap
      rcases hnotgap with ⟨hnotTop, hnotBot⟩
      by_cases htop : H - (n : ℤ) ^ 2 < z
      · set m : ℕ := (H - z).toNat
        have hm : (m : ℤ) = H - z := by omega
        have hmn2 : m < n * n := by
          have : (m : ℤ) < (n : ℤ) ^ 2 := by linarith
          zify; linarith
        set q : ℕ := m / n
        set t : ℕ := m % n
        have hqn : q < n := Nat.div_lt_of_lt_mul hmn2
        have htn : t < n := Nat.mod_lt m hn
        have hdiv : q * n + t = m := by rw [mul_comm]; exact Nat.div_add_mod m n
        have hdivZ : (q : ℤ) * (n : ℤ) + (t : ℤ) = (m : ℤ) := by exact_mod_cast hdiv
        have hqt_le : t ≤ q := by
          by_contra hlt
          have hlt' : q < t := by omega
          have hne := hnotTop (q, t) ⟨⟨hqn, htn⟩, hlt'⟩
          apply hne
          linarith
        refine ⟨(b - ((q - t : ℕ) : ℤ), (t : ℤ) - a), ?_, ?_⟩
        · simp only [inHex]
          have hqsub : ((q - t : ℕ) : ℤ) = (q : ℤ) - (t : ℤ) := by omega
          have hq1 : (q : ℤ) ≤ (n : ℤ) - 1 := by omega
          have ht1 : (t : ℤ) ≤ (n : ℤ) - 1 := by omega
          refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
        · simp only [linInv]
          have hqsub : ((q - t : ℕ) : ℤ) = (q : ℤ) - (t : ℤ) := by omega
          rw [hqsub]
          nlinarith
      · by_cases hbot : z < L + (n : ℤ) ^ 2
        · set m : ℕ := (z - L).toNat
          have hm : (m : ℤ) = z - L := by omega
          have hmn2 : m < n * n := by
            have : (m : ℤ) < (n : ℤ) ^ 2 := by linarith
            zify; linarith
          set q : ℕ := m / n
          set t : ℕ := m % n
          have hqn : q < n := Nat.div_lt_of_lt_mul hmn2
          have htn : t < n := Nat.mod_lt m hn
          have hdiv : q * n + t = m := by rw [mul_comm]; exact Nat.div_add_mod m n
          have hdivZ : (q : ℤ) * (n : ℤ) + (t : ℤ) = (m : ℤ) := by exact_mod_cast hdiv
          have hqt_le : t ≤ q := by
            by_contra hlt
            have hlt' : q < t := by omega
            have hne := hnotBot (q, t) ⟨⟨hqn, htn⟩, hlt'⟩
            apply hne
            linarith
          refine ⟨(((q - t : ℕ) : ℤ) - a, b - (t : ℤ)), ?_, ?_⟩
          · simp only [inHex]
            have hqsub : ((q - t : ℕ) : ℤ) = (q : ℤ) - (t : ℤ) := by omega
            have hq1 : (q : ℤ) ≤ (n : ℤ) - 1 := by omega
            have ht1 : (t : ℤ) ≤ (n : ℤ) - 1 := by omega
            refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
          · simp only [linInv]
            have hqsub : ((q - t : ℕ) : ℤ) = (q : ℤ) - (t : ℤ) := by omega
            rw [hqsub]
            nlinarith
        · have hz_hi : z ≤ H - (n : ℤ) ^ 2 := by omega
          have hz_lo : L + (n : ℤ) ^ 2 ≤ z := by omega
          rcases exists_inHex_middle n a b z hn ha hb hz_lo hz_hi with ⟨k, hk⟩
          refine ⟨(-z + k * ((n : ℤ) + 1), -z + k * (n : ℤ)), ?_, ?_⟩
          · exact hk
          · simp only [linInv]; ring
  rw [himg]
  have h2n2 : 2 * (n : ℤ) ^ 2 < H - L := by
    have hrZ : 2 * (n : ℤ) + 1 ≤ (r : ℤ) := by exact_mod_cast hr
    have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    nlinarith only [hHL, hrZ, hnZ]
  have hsub : gapsTop ∪ gapsBot ⊆ Finset.Icc L H := by
    intro z hz
    simp only [Finset.mem_union, gapsTop, gapsBot, Finset.mem_image, gapPairs,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hz ⊢
    rcases hz with ⟨⟨q, t⟩, ⟨⟨hqn, htn⟩, _⟩, rfl⟩ | ⟨⟨q, t⟩, ⟨⟨hqn, htn⟩, _⟩, rfl⟩
    · have h1 : 0 ≤ (q : ℤ) * (n : ℤ) + (t : ℤ) := by positivity
      have hqnZ : (q : ℤ) + 1 ≤ (n : ℤ) := by omega
      have htnZ : (t : ℤ) < (n : ℤ) := by omega
      have hnZ : (0 : ℤ) < (n : ℤ) := by omega
      have h2 : (q : ℤ) * (n : ℤ) + (t : ℤ) < (n : ℤ) ^ 2 := by
        nlinarith only [hqnZ, htnZ, hnZ]
      constructor <;> linarith
    · have h1 : 0 ≤ (q : ℤ) * (n : ℤ) + (t : ℤ) := by positivity
      have hqnZ : (q : ℤ) + 1 ≤ (n : ℤ) := by omega
      have htnZ : (t : ℤ) < (n : ℤ) := by omega
      have hnZ : (0 : ℤ) < (n : ℤ) := by omega
      have h2 : (q : ℤ) * (n : ℤ) + (t : ℤ) < (n : ℤ) ^ 2 := by
        nlinarith only [hqnZ, htnZ, hnZ]
      constructor <;> linarith
  have hdisj : Disjoint gapsTop gapsBot := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [gapsTop, gapsBot, Finset.mem_image, gapPairs, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range] at hz1 hz2
    rcases hz1 with ⟨⟨q₁, t₁⟩, ⟨⟨hq1, ht1⟩, _⟩, rfl⟩
    rcases hz2 with ⟨⟨q₂, t₂⟩, ⟨⟨hq2, ht2⟩, _⟩, hEq⟩
    have hq1Z : (q₁ : ℤ) + 1 ≤ (n : ℤ) := by omega
    have ht1Z : (t₁ : ℤ) < (n : ℤ) := by omega
    have hq2Z : (q₂ : ℤ) + 1 ≤ (n : ℤ) := by omega
    have ht2Z : (t₂ : ℤ) < (n : ℤ) := by omega
    have hnZ : (0 : ℤ) < (n : ℤ) := by omega
    have h1 : (q₁ : ℤ) * (n : ℤ) + (t₁ : ℤ) < (n : ℤ) ^ 2 := by nlinarith only [hq1Z, ht1Z, hnZ]
    have h2 : (q₂ : ℤ) * (n : ℤ) + (t₂ : ℤ) < (n : ℤ) ^ 2 := by nlinarith only [hq2Z, ht2Z, hnZ]
    linarith
  have hinjTop : Set.InjOn (fun qt : ℕ × ℕ => H - ((qt.1 : ℤ) * (n : ℤ) + (qt.2 : ℤ)))
      (gapPairs n : Set (ℕ × ℕ)) := by
    intro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 hEq
    simp only [Finset.mem_coe, gapPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h1 h2
    have hsum : (q₁ : ℤ) * (n : ℤ) + (t₁ : ℤ) = (q₂ : ℤ) * (n : ℤ) + (t₂ : ℤ) := by linarith
    have ⟨hq, ht⟩ := gapPair_inj n q₁ t₁ q₂ t₂ h1.1.2 h2.1.2 hsum
    exact Prod.ext hq ht
  have hinjBot : Set.InjOn (fun qt : ℕ × ℕ => L + ((qt.1 : ℤ) * (n : ℤ) + (qt.2 : ℤ)))
      (gapPairs n : Set (ℕ × ℕ)) := by
    intro ⟨q₁, t₁⟩ h1 ⟨q₂, t₂⟩ h2 hEq
    simp only [Finset.mem_coe, gapPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at h1 h2
    have hsum : (q₁ : ℤ) * (n : ℤ) + (t₁ : ℤ) = (q₂ : ℤ) * (n : ℤ) + (t₂ : ℤ) := by linarith
    have ⟨hq, ht⟩ := gapPair_inj n q₁ t₁ q₂ t₂ h1.1.2 h2.1.2 hsum
    exact Prod.ext hq ht
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinjTop, Finset.card_image_of_injOn hinjBot]
  have hIcc : (Finset.Icc L H).card = (2 * n + 1) * r + 1 := by
    rw [Int.card_Icc]
    have : H + 1 - L = ((2 * n + 1) * r + 1 : ℕ) := by push_cast; linarith
    rw [this, Int.toNat_natCast]
  rw [hIcc]
  have hgap := two_mul_card_gapPairs n
  have hle1 : n ^ 2 ≤ (2 * n + 1) * r + n + 1 := by nlinarith only [hr]
  have hle2 : (gapPairs n).card + (gapPairs n).card ≤ (2 * n + 1) * r + 1 := by
    have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    nlinarith only [hgap, hr, this]
  have hn1 : 1 ≤ n := hn
  zify [hle1, hle2, hn1] at hgap ⊢
  linarith

private lemma sphere_succ_formula (n r : ℕ) (hn : 0 < n) :
    sphere (n + 1) n r =
      if r = 0 then 1
      else if r = 1 then 3
      else if r < 2 * n + 1 then 3 * r
      else if r = 2 * n + 1 then 5 * n + 2
      else 4 * n + 2 := by
  by_cases h0 : r = 0
  · subst h0
    simp only [sphere, Nat.ofNat_pos, ↓reduceIte]
    rw [card_ball_succ_lt n 0 (by omega), card_endpoints]
    simp
  · by_cases h1 : r = 1
    · subst h1
      simp only [sphere, Nat.one_lt_ofNat, ↓reduceIte, Nat.one_ne_zero]
      rw [card_ball_succ_lt n 1 (by omega), card_endpoints]
      simp
    · have hr2 : 2 ≤ r := by omega
      rw [sphere_eq_sub (n + 1) n r hr2]
      by_cases hlt : r < 2 * n + 1
      · simp only [h0, h1, hlt, ↓reduceIte]
        rw [card_ball_succ_lt n r hlt, card_ball_succ_lt n (r - 2) (by omega),
          card_endpoints r, card_endpoints (r - 2)]
        have hpar : (r - 2) % 2 = r % 2 := by omega
        have hdiv : (r - 2) / 2 + 1 = r / 2 := by omega
        rw [hpar]
        split_ifs with hp
        · have hk : r = 2 * (r / 2) := by omega
          zify [show 3 * ((r - 2) / 2) ^ 2 + 3 * ((r - 2) / 2) + 1 ≤
            3 * (r / 2) ^ 2 + 3 * (r / 2) + 1 by nlinarith]
          zify at hdiv hk
          nlinarith
        · have hk : r = 2 * (r / 2) + 1 := by omega
          zify [show 3 * ((r - 2) / 2 + 1) ^ 2 ≤ 3 * (r / 2 + 1) ^ 2 by nlinarith]
          zify at hdiv hk
          nlinarith
      · by_cases heq : r = 2 * n + 1
        · subst heq
          simp only [h0, h1, hlt, ↓reduceIte]
          rw [card_ball_succ_ge n (2 * n + 1) hn (le_refl _),
            card_ball_succ_lt n (2 * n + 1 - 2) (by omega), card_endpoints (2 * n + 1 - 2)]
          have hpar : (2 * n + 1 - 2) % 2 ≠ 0 := by omega
          have hdiv : (2 * n + 1 - 2) / 2 + 1 = n := by omega
          rw [if_neg hpar, hdiv]
          have hle1 : n ^ 2 ≤ (2 * n + 1) * (2 * n + 1) + n + 1 := by nlinarith
          have hle2 : 3 * n ^ 2 ≤ (2 * n + 1) * (2 * n + 1) + n + 1 - n ^ 2 := by
            zify [hle1]; nlinarith
          zify [hle2, hle1]
          nlinarith
        · by_cases heq2 : r = 2 * n + 2
          · subst heq2
            simp only [h0, h1, hlt, heq, ↓reduceIte]
            rw [card_ball_succ_ge n (2 * n + 2) hn (by omega),
              card_ball_succ_lt n (2 * n + 2 - 2) (by omega), card_endpoints (2 * n + 2 - 2)]
            have hpar : (2 * n + 2 - 2) % 2 = 0 := by omega
            have hdiv : (2 * n + 2 - 2) / 2 = n := by omega
            rw [if_pos hpar, hdiv]
            have hle1 : n ^ 2 ≤ (2 * n + 1) * (2 * n + 2) + n + 1 := by nlinarith
            have hle2 : 3 * n ^ 2 + 3 * n + 1 ≤
                (2 * n + 1) * (2 * n + 2) + n + 1 - n ^ 2 := by
              zify [hle1]; nlinarith
            zify [hle2, hle1]
            nlinarith
          · simp only [h0, h1, hlt, heq, ↓reduceIte]
            have hr2' : 2 * n + 1 ≤ r - 2 := by omega
            rw [card_ball_succ_ge n r hn (by omega), card_ball_succ_ge n (r - 2) hn hr2']
            have hle1 : n ^ 2 ≤ (2 * n + 1) * r + n + 1 := by nlinarith
            have hle2 : n ^ 2 ≤ (2 * n + 1) * (r - 2) + n + 1 := by nlinarith
            have hle3 : (2 * n + 1) * (r - 2) + n + 1 - n ^ 2 ≤
                (2 * n + 1) * r + n + 1 - n ^ 2 := by
              zify [hle1, hle2, hr2]; nlinarith
            zify [hle3, hle1, hle2, hr2]
            nlinarith

private lemma coeff_numerator (w r : ℕ) (hw : 2 ≤ w) :
    PowerSeries.coeff r (numerator w) =
      if r = 0 then 1
      else if r = 1 then 2
      else if r < w then 3
      else if r = w then 2 - ((w / 2 : ℕ) : ℤ)
      else if r = w + 1 then 1 - (((w + 1) / 2 : ℕ) : ℤ)
      else 0 := by
  simp only [numerator, map_add, PowerSeries.coeff_one, PowerSeries.coeff_monomial, map_sum,
    Finset.sum_ite_eq, Finset.mem_Ico]
  split_ifs <;> omega

private lemma coeff_X_mul_zero (f : PowerSeries ℤ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [PowerSeries.coeff_mul]
  simp [PowerSeries.coeff_X]

private lemma coeff_X_mul_succ (r : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff (r + 1) (PowerSeries.X * f) = PowerSeries.coeff r f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (1, r)]
  · simp [PowerSeries.coeff_X]
  · intro b hb hne
    simp at hb
    rw [PowerSeries.coeff_X]
    have h1 : b.1 ≠ 1 := by
      intro h
      apply hne
      ext
      · exact h
      · omega
    simp [h1]
  · intro h
    exfalso
    apply h
    simp
    omega

end OMA_a329515_proof

open OMA.S_oeis_a329515 OMA_a329515_proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a329515.main := by
  constructor
  · ext r
    rw [sub_mul, one_mul, map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X]
    cases r with
    | zero =>
      rw [coeff_X_mul_zero]
      simp [growth, sphere_one_zero 0]
    | succ r =>
      rw [coeff_X_mul_succ]
      simp only [growth, PowerSeries.coeff_mk]
      cases r with
      | zero =>
        simp [sphere_one_zero]
      | succ r =>
        simp [sphere_one_zero]
  · intro n hn
    ext r
    rw [sub_mul, one_mul, map_sub]
    rw [coeff_numerator (2 * n + 1) r (by omega)]
    cases r with
    | zero =>
      rw [coeff_X_mul_zero]
      simp [growth, sphere_succ_formula n 0 hn]
    | succ r =>
      rw [coeff_X_mul_succ]
      simp only [growth, PowerSeries.coeff_mk]
      rw [sphere_succ_formula n (r + 1) hn, sphere_succ_formula n r hn]
      have hdiv1 : (2 * n + 1) / 2 = n := by omega
      have hdiv2 : (2 * n + 1 + 1) / 2 = n + 1 := by omega
      rw [hdiv1, hdiv2]
      split_ifs <;> first | contradiction | omega
