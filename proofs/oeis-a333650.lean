import OMAStatements.S_oeis_a333650

/-!
# OEIS A333650: Domino towers of height 2 and near-diagonals n - 1, n - 2, n - 3

Compact proof adapted from Foundation-0/math0 (Apache-2.0):
Height 2 reduces to a Fibonacci binomial sum. Near-diagonals n - e (e = 1, 2, 3)
close under translation-normalised layers on 13 states with explicit cubic
polynomials verified by kernel reduction.
-/

namespace OMA.A333650
open OMA.S_oeis_a333650 Finset

private def base (b : ℕ) : Finset ℤ := (range b).image fun i : ℕ => (i : ℤ)

private def ways (L : Finset ℤ) : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | h + 1, m => ∑ j ∈ Icc 1 (m - h), ∑ L' ∈ (avail L).powersetCard j, ways L' h (m - j)

private def Tc (n k : ℕ) : ℕ := if k = 0 then 0 else ∑ b ∈ Icc 1 n, ways (base b) (k - 1) (n - b)

private theorem ways_eq_zero (L : Finset ℤ) (h m : ℕ) (hm : m < h) : ways L h m = 0 := by
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  rw [ways, show m - h = 0 by omega]; simp

private theorem card_towersFrom (r : ℕ) : ∀ (R : Finset ℤ) (m : ℕ),
    (towersFrom R m r).card = ways R r m := by
  induction r with
  | zero =>
    intro R m; unfold towersFrom ways; split_ifs <;> simp
  | succ r ih =>
    intro R m
    unfold towersFrom ways
    rw [card_biUnion]
    · have himg : ∀ S ∈ (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ m),
          ((towersFrom S (m - S.card) r).image (S :: ·)).card = ways S r (m - S.card) := by
        intro S _
        rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), ih]
      rw [sum_congr rfl himg]
      have hpart : (avail R).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ m) =
          (Icc 1 m).biUnion (fun j => (avail R).powersetCard j) := by
        ext S
        simp only [mem_filter, mem_powerset, mem_biUnion, mem_Icc, mem_powersetCard]
        constructor
        · rintro ⟨hS, h1, h2⟩; exact ⟨S.card, ⟨h1, h2⟩, hS, rfl⟩
        · rintro ⟨j, ⟨h1, h2⟩, hS, rfl⟩; exact ⟨hS, h1, h2⟩
      rw [hpart, sum_biUnion]
      · have hfix : ∑ x ∈ Icc 1 m, ∑ i ∈ powersetCard x (avail R), ways i r (m - i.card) =
            ∑ x ∈ Icc 1 m, ∑ i ∈ powersetCard x (avail R), ways i r (m - x) :=
          sum_congr rfl fun x _ => sum_congr rfl fun i hi => by rw [(mem_powersetCard.mp hi).2]
        rw [hfix]
        symm
        apply sum_subset (Icc_subset_Icc_right (Nat.sub_le m r))
        intro j hj hj'
        simp only [mem_Icc] at hj hj'
        refine sum_eq_zero fun S _ => ways_eq_zero S r (m - j) (by omega)
      · intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro S hSi hSj
        rw [mem_powersetCard] at hSi hSj
        exact hij (hSi.2.symm.trans hSj.2)
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl1 hl2
      rw [mem_image] at hl1 hl2
      obtain ⟨_, _, rfl⟩ := hl1
      obtain ⟨_, _, h⟩ := hl2
      exact hne (List.cons.inj h).1.symm

private theorem A333650_eq_Tc (n k : ℕ) : A333650 n k = Tc n k := by
  cases k with
  | zero => simp [A333650, dominoTowers, Tc]
  | succ k =>
    unfold A333650 dominoTowers Tc
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [card_biUnion]
    · refine sum_congr rfl fun b _ => ?_
      rw [card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2), card_towersFrom]
      rfl
    · intro b₁ _ b₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro l hl1 hl2
      rw [mem_image] at hl1 hl2
      obtain ⟨_, _, rfl⟩ := hl1
      obtain ⟨_, _, h⟩ := hl2
      have hcard := congrArg Finset.card (List.cons.inj h).1
      have hc : ∀ b, ((range b).image (fun i : ℕ => (i : ℤ))).card = b := fun b => by
        rw [card_image_of_injective _ (fun _ _ e => by exact_mod_cast e), card_range]
      rw [hc, hc] at hcard
      exact hne hcard.symm

private theorem avail_map (L : Finset ℤ) (c : ℤ) :
    avail (L.map (addRightEmbedding c)) = (avail L).map (addRightEmbedding c) := by
  ext x
  simp only [avail, mem_union, mem_image, mem_map, addRightEmbedding_apply]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨y, ⟨a, ha, rfl⟩, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a + 1, Or.inr ⟨a, ha, rfl⟩, by ring⟩
  · rintro ⟨y, hy | ⟨a, ha, rfl⟩, rfl⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨a + c, ⟨a, ha, rfl⟩, by ring⟩

private theorem ways_map (c : ℤ) (h : ℕ) : ∀ (L : Finset ℤ) (m : ℕ),
    ways (L.map (addRightEmbedding c)) h m = ways L h m := by
  induction h with
  | zero => intro L m; rfl
  | succ h ih =>
    intro L m; simp only [ways]
    refine sum_congr rfl fun j _ => ?_
    rw [avail_map, powersetCard_map, sum_map]
    exact sum_congr rfl fun L' _ => ih L' _

private def nrm (L : Finset ℤ) : Finset ℤ :=
  if hL : L.Nonempty then L.map (addRightEmbedding (-L.min' hL)) else L

private theorem ways_nrm (L : Finset ℤ) (h m : ℕ) : ways (nrm L) h m = ways L h m := by
  unfold nrm; split_ifs
  · exact ways_map _ _ _ _
  · rfl

private theorem ways_succ (L : Finset ℤ) (h e : ℕ) :
    ways L (h + 1) (h + 1 + e) = ∑ j ∈ range (e + 1),
      ∑ L' ∈ (avail L).powersetCard (j + 1), ways (nrm L') h (h + (e - j)) := by
  rw [ways, show h + 1 + e - h = e + 1 by omega]
  have hI : Icc 1 (e + 1) = (range (e + 1)).map (addRightEmbedding 1) := by
    ext x; simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
    constructor
    · intro hx; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hI, sum_map]
  refine sum_congr rfl fun j hj => sum_congr rfl fun L' _ => ?_
  rw [mem_range] at hj
  rw [ways_nrm, addRightEmbedding_apply, show h + 1 + e - (j + 1) = h + (e - j) by omega]

private def tab : List ((Finset ℤ × ℕ) × List ℤ) :=
  [(({0}, 0), [128, 0, 0, 0]),
   (({0}, 1), [-32, 96, 0, 0]),
   (({0, 1}, 0), [192, 0, 0, 0]),
   (({0}, 2), [-104, 28, 36, 0]),
   (({0, 1}, 1), [128, 144, 0, 0]),
   (({0, 1, 2}, 0), [256, 0, 0, 0]),
   (({0}, 3), [-228, 1, 30, 9]),
   (({0, 1}, 2), [80, 174, 54, 0]),
   (({0, 1, 2}, 1), [416, 192, 0, 0]),
   (({0, 1, 2, 3}, 0), [320, 0, 0, 0]),
   (({0, 2}, 0), [256, 0, 0, 0]),
   (({0, 2}, 1), [416, 192, 0, 0]),
   (({0, 3}, 0), [256, 0, 0, 0])]

/-- The states of `tab`. -/
private def states : List (Finset ℤ × ℕ) := tab.map Prod.fst

/-- The (scaled) coefficient of `h^d` in the polynomial of a state, `0` if absent. -/
private def coef (s : Finset ℤ × ℕ) (d : ℕ) : ℤ := ((tab.lookup s).getD []).getD d 0

/-- Evaluation of the cubic with coefficients `c 0, …, c 3`. -/
private def pe (c : ℕ → ℤ) (x : ℤ) : ℤ := c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * x ^ 3

/-- Coefficients of `2 · p(x + 1)` from those of `p`. -/
private def nx (c : ℕ → ℤ) : ℕ → ℤ
  | 0 => 2 * (c 0 + c 1 + c 2 + c 3)
  | 1 => 2 * (c 1 + 2 * c 2 + 3 * c 3)
  | 2 => 2 * (c 2 + 3 * c 3)
  | _ => 2 * c 3

/-- The recursion from a state only reaches states (kernel check). -/
private theorem closure_check : ∀ s ∈ states, ∀ j ∈ range (s.2 + 1),
    ∀ L' ∈ (avail s.1).powersetCard (j + 1), (nrm L', s.2 - j) ∈ states := by
  decide +kernel

/-- The recursion maps the polynomial of each state to `2 p(h + 1)` (kernel check). -/
private theorem coef_check : ∀ s ∈ states, ∀ d ∈ range 4,
    ∑ j ∈ range (s.2 + 1), ∑ L' ∈ (avail s.1).powersetCard (j + 1),
      coef (nrm L', s.2 - j) d = nx (coef s) d := by
  decide +kernel

/-- The closed forms at `h = 3` (kernel check). -/
private theorem base_check : ∀ s ∈ states,
    128 * (ways s.1 3 (3 + s.2) : ℤ) = 2 ^ 3 * pe (coef s) 3 := by
  decide +kernel

/-- `pe` is linear in the coefficients. -/
private theorem pe_sum {ι : Type*} (I : Finset ι) (c : ι → ℕ → ℤ) (x : ℤ) :
    ∑ i ∈ I, pe (c i) x = pe (fun d => ∑ i ∈ I, c i d) x := by
  simp only [pe, sum_add_distrib, sum_mul]

/-- `pe` only depends on the first four coefficients. -/
private theorem pe_congr {c c' : ℕ → ℤ} (x : ℤ) (h : ∀ d ∈ range 4, c d = c' d) :
    pe c x = pe c' x := by
  simp only [pe, h 0 (by simp), h 1 (by simp), h 2 (by simp), h 3 (by simp)]

/-- `nx` realises `p ↦ 2 p(x + 1)`. -/
private theorem pe_nx (c : ℕ → ℤ) (x : ℤ) : pe (nx c) x = 2 * pe c (x + 1) := by
  simp only [pe, nx]; ring

/-- Closed form of every state: `128 · ways S h (h + e) = 2^h · p_{S,e}(h)` for `h ≥ 3`. -/
private theorem main (h : ℕ) (hh : 3 ≤ h) : ∀ s ∈ states,
    128 * (ways s.1 h (h + s.2) : ℤ) = 2 ^ h * pe (coef s) h := by
  induction h, hh using Nat.le_induction with
  | base => exact base_check
  | succ h hh ih =>
    intro s hs
    rw [ways_succ]
    push_cast
    rw [mul_sum]
    have step : ∀ j ∈ range (s.2 + 1), 128 * ∑ L' ∈ (avail s.1).powersetCard (j + 1),
        (ways (nrm L') h (h + (s.2 - j)) : ℤ) =
        2 ^ h * ∑ L' ∈ (avail s.1).powersetCard (j + 1), pe (coef (nrm L', s.2 - j)) h := by
      intro j hj
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun L' hL' => ?_
      exact ih (nrm L', s.2 - j) (closure_check s hs j hj L' hL')
    rw [sum_congr rfl step, ← mul_sum]
    simp only [pe_sum]
    rw [pe_congr _ (coef_check s hs), pe_nx]
    ring

/-- `T(n, n - e)` as a sum over the base size `b + 1 ≤ e + 1`. -/
private theorem Tc_diag (n e : ℕ) (hn : e + 1 ≤ n) :
    Tc n (n - e) = ∑ b ∈ range (e + 1),
      ways (base (b + 1)) (n - e - 1) (n - e - 1 + (e - b)) := by
  rw [Tc, if_neg (by omega)]
  have hsub : (range (e + 1)).map (addRightEmbedding 1) ⊆ Icc 1 n := by
    intro x hx
    simp only [mem_map, mem_range, addRightEmbedding_apply] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    simp only [mem_Icc]; omega
  rw [← sum_subset hsub, sum_map]
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    simp only [addRightEmbedding_apply]
    congr 1; omega
  · intro b hb hb'
    apply ways_eq_zero
    simp only [mem_map, mem_range, addRightEmbedding_apply, not_exists, not_and] at hb'
    simp only [mem_Icc] at hb
    have : e + 2 ≤ b := by
      by_contra hc
      exact hb' (b - 1) (by omega) (by omega)
    omega

/-- Coefficients of the polynomial for the diagonal `T(n, n - e)`. -/
private def R (e d : ℕ) : ℤ := ∑ b ∈ range (e + 1), coef (base (b + 1), e - b) d

/-- The bases with their remaining excess are states (kernel check). -/
private theorem base_mem :
    ∀ e ∈ range 4, ∀ b ∈ range (e + 1), (base (b + 1), e - b) ∈ states := by
  decide +kernel

/-- `128 · T(n, n - e) = 2^h · P_e(h)` with `h = n - e - 1`, for `e ≤ 3` and `n ≥ e + 4`. -/
private theorem diag (n e : ℕ) (he : e < 4) (hn : e + 4 ≤ n) :
    128 * (A333650 n (n - e) : ℤ) = 2 ^ (n - e - 1) * pe (R e) (n - e - 1 : ℕ) := by
  rw [A333650_eq_Tc, Tc_diag n e (by omega)]
  push_cast
  rw [mul_sum]
  have key : ∀ b ∈ range (e + 1),
      128 * (ways (base (b + 1)) (n - e - 1) (n - e - 1 + (e - b)) : ℤ) =
      2 ^ (n - e - 1) * pe (coef (base (b + 1), e - b)) (n - e - 1 : ℕ) := by
    intro b hb
    exact main (n - e - 1) (by omega) _ (base_mem e (by simpa using he) b hb)
  rw [sum_congr rfl key, ← mul_sum, pe_sum]
  rfl

/-- The coefficients of `P_1`. -/
private theorem R1 : R 1 0 = 160 ∧ R 1 1 = 96 ∧ R 1 2 = 0 ∧ R 1 3 = 0 := by decide +kernel
/-- The coefficients of `P_2`. -/
private theorem R2 : R 2 0 = 280 ∧ R 2 1 = 172 ∧ R 2 2 = 36 ∧ R 2 3 = 0 := by decide +kernel
/-- The coefficients of `P_3`. -/
private theorem R3 : R 3 0 = 588 ∧ R 3 1 = 367 ∧ R 3 2 = 84 ∧ R 3 3 = 9 := by decide +kernel

/-- `128 · A339252(h) = 2^h (160 + 96 h)` for `h ≥ 1`. -/
private theorem A339252_closed (k : ℕ) :
    128 * A339252 (k + 1) = 2 ^ (k + 1) * (160 + 96 * ((k + 1 : ℕ) : ℤ)) ∧
    128 * A339252 (k + 2) = 2 ^ (k + 2) * (160 + 96 * ((k + 2 : ℕ) : ℤ)) := by
  induction k with
  | zero => norm_num [A339252]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    rw [show k + 1 + 2 = k + 3 from rfl, A339252]
    push_cast at h1 h2 ⊢
    linear_combination 4 * h2 - 4 * h1

/-- `128 · A339254(h) = 2^h (280 + 172 h + 36 h^2)` for `h ≥ 2`. -/
private theorem A339254_closed (k : ℕ) :
    128 * A339254 (k + 2) = 2 ^ (k + 2) * (280 + 172 * ((k + 2 : ℕ) : ℤ) +
      36 * ((k + 2 : ℕ) : ℤ) ^ 2) ∧
    128 * A339254 (k + 3) = 2 ^ (k + 3) * (280 + 172 * ((k + 3 : ℕ) : ℤ) +
      36 * ((k + 3 : ℕ) : ℤ) ^ 2) ∧
    128 * A339254 (k + 4) = 2 ^ (k + 4) * (280 + 172 * ((k + 4 : ℕ) : ℤ) +
      36 * ((k + 4 : ℕ) : ℤ) ^ 2) := by
  induction k with
  | zero => norm_num [A339254]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    rw [show k + 1 + 4 = k + 5 from rfl, A339254]
    push_cast at h1 h2 h3 ⊢
    linear_combination 6 * h3 - 12 * h2 + 8 * h1

/-- `128 · A339029(h) = 2^h (588 + 367 h + 84 h^2 + 9 h^3)` for `h ≥ 3`. -/
private theorem A339029_closed (k : ℕ) :
    128 * A339029 (k + 3) = 2 ^ (k + 3) * (588 + 367 * ((k + 3 : ℕ) : ℤ) +
      84 * ((k + 3 : ℕ) : ℤ) ^ 2 + 9 * ((k + 3 : ℕ) : ℤ) ^ 3) ∧
    128 * A339029 (k + 4) = 2 ^ (k + 4) * (588 + 367 * ((k + 4 : ℕ) : ℤ) +
      84 * ((k + 4 : ℕ) : ℤ) ^ 2 + 9 * ((k + 4 : ℕ) : ℤ) ^ 3) ∧
    128 * A339029 (k + 5) = 2 ^ (k + 5) * (588 + 367 * ((k + 5 : ℕ) : ℤ) +
      84 * ((k + 5 : ℕ) : ℤ) ^ 2 + 9 * ((k + 5 : ℕ) : ℤ) ^ 3) ∧
    128 * A339029 (k + 6) = 2 ^ (k + 6) * (588 + 367 * ((k + 6 : ℕ) : ℤ) +
      84 * ((k + 6 : ℕ) : ℤ) ^ 2 + 9 * ((k + 6 : ℕ) : ℤ) ^ 3) := by
  induction k with
  | zero => norm_num [A339029]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨h2, h3, h4, ?_⟩
    rw [show k + 1 + 6 = k + 7 from rfl, A339029]
    push_cast at h1 h2 h3 h4 ⊢
    linear_combination 8 * h4 - 24 * h3 + 32 * h2 - 16 * h1


private theorem ways_one (L : Finset ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ways L 1 m = (avail L).card.choose m := by
  simp only [ways, Nat.sub_zero]
  rw [sum_eq_single m]
  · simp [card_powersetCard]
  · intro j hj hjm; simp only [mem_Icc] at hj
    refine sum_eq_zero fun L' _ => ?_; rw [if_neg (by omega)]
  · intro hm'; simp only [mem_Icc] at hm'; omega

private theorem card_avail_base (b : ℕ) (hb : 1 ≤ b) :
    (avail (base b)).card = b + 1 := by
  have : avail (base b) = (range (b + 1)).image fun i : ℕ => (i : ℤ) := by
    ext x
    simp only [avail, base, mem_union, mem_image, mem_range]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨y, ⟨j, hj, rfl⟩, rfl⟩)
      · exact ⟨j, by omega, rfl⟩
      · exact ⟨j + 1, by omega, by push_cast; rfl⟩
    · rintro ⟨i, hi, rfl⟩
      by_cases hib : i < b
      · exact Or.inl ⟨i, hib, rfl⟩
      · exact Or.inr ⟨(i - 1 : ℕ), ⟨i - 1, by omega, rfl⟩, by omega⟩
  rw [this, card_image_of_injective _ (fun _ _ h => by exact_mod_cast h), card_range]

private theorem col2 : ∀ n : ℕ, 2 ≤ n → A333650 n 2 = A000071 (n + 2) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hT : A333650 (m + 2) 2 = ∑ b ∈ range (m + 1), (b + 2).choose (m + 1 - b) := by
    rw [A333650_eq_Tc, Tc, if_neg (by norm_num)]
    have hI : Icc 1 (m + 2) = (range (m + 2)).map (addRightEmbedding 1) := by
      ext x; simp only [mem_Icc, mem_map, mem_range, addRightEmbedding_apply]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hI, sum_map, sum_range_succ]
    simp only [addRightEmbedding_apply]
    rw [ways_eq_zero _ _ _ (by omega), add_zero]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    rw [show 2 - 1 = 1 from rfl, show m + 2 - (b + 1) = m + 1 - b by omega,
      ways_one _ _ (by omega), card_avail_base _ (by omega)]
  have hF : Nat.fib (m + 2 + 2) = (∑ b ∈ range (m + 1), (b + 2).choose (m + 1 - b)) + 1 := by
    rw [show m + 2 + 2 = (m + 3) + 1 by ring, Nat.fib_succ_eq_sum_choose,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => i.choose j),
      Nat.succ_eq_add_one, sum_range_succ', sum_range_succ', sum_range_succ]
    have h1 : (0 + 1).choose (m + 3 - (0 + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (m + 1 + 1 + 1).choose (m + 3 - (m + 1 + 1 + 1)) = 1 := by
      rw [show m + 3 - (m + 1 + 1 + 1) = 0 by omega, Nat.choose_zero_right]
    have h0 : Nat.choose 0 (m + 3 - 0) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2, h0]
    have h3 : ∀ k ∈ range (m + 1), (k + 1 + 1).choose (m + 3 - (k + 1 + 1)) =
        (k + 2).choose (m + 1 - k) := fun k _ => by
      rw [show m + 3 - (k + 1 + 1) = m + 1 - k by omega]
    rw [sum_congr rfl h3]
  rw [A000071, hT, hF, Nat.add_sub_cancel]

private theorem small_check :
    (∀ n ∈ Icc 2 6, (Tc n (n - 1) : ℤ) = A339252 (n - 2)) ∧
    (∀ n ∈ Icc 3 7, (Tc n (n - 2) : ℤ) = A339254 (n - 3)) ∧
    (∀ n ∈ Icc 4 8, (Tc n (n - 3) : ℤ) = A339029 (n - 4)) := by
  decide +kernel

private theorem diag1 : ∀ n : ℕ, 2 ≤ n → (A333650 n (n - 1) : ℤ) = A339252 (n - 2) := by
  intro n hn
  by_cases hsmall : n ≤ 6
  · rw [A333650_eq_Tc]; exact small_check.1 n (mem_Icc.mpr ⟨hn, hsmall⟩)
  have h1 := diag n 1 (by norm_num) (by omega)
  obtain ⟨r0, r1, r2, r3⟩ := R1
  have h2 := (A339252_closed (n - 3)).1
  rw [show n - 3 + 1 = n - 1 - 1 by omega] at h2
  rw [show n - 2 = n - 1 - 1 by omega]
  simp only [pe, r0, r1, r2, r3] at h1
  have : 128 * (A333650 n (n - 1) : ℤ) = 128 * A339252 (n - 1 - 1) := by linear_combination h1 - h2
  linarith

private theorem diag2 : ∀ n : ℕ, 3 ≤ n → (A333650 n (n - 2) : ℤ) = A339254 (n - 3) := by
  intro n hn
  by_cases hsmall : n ≤ 7
  · rw [A333650_eq_Tc]; exact small_check.2.1 n (mem_Icc.mpr ⟨hn, hsmall⟩)
  have h1 := diag n 2 (by norm_num) (by omega)
  obtain ⟨r0, r1, r2, r3⟩ := R2
  have h2 := (A339254_closed (n - 5)).1
  rw [show n - 5 + 2 = n - 2 - 1 by omega] at h2
  rw [show n - 3 = n - 2 - 1 by omega]
  simp only [pe, r0, r1, r2, r3] at h1
  have : 128 * (A333650 n (n - 2) : ℤ) = 128 * A339254 (n - 2 - 1) := by linear_combination h1 - h2
  linarith

private theorem diag3 : ∀ n : ℕ, 4 ≤ n → (A333650 n (n - 3) : ℤ) = A339029 (n - 4) := by
  intro n hn
  by_cases hsmall : n ≤ 8
  · rw [A333650_eq_Tc]; exact small_check.2.2 n (mem_Icc.mpr ⟨hn, hsmall⟩)
  have h1 := diag n 3 (by norm_num) (by omega)
  obtain ⟨r0, r1, r2, r3⟩ := R3
  have h2 := (A339029_closed (n - 7)).1
  rw [show n - 7 + 3 = n - 3 - 1 by omega] at h2
  rw [show n - 4 = n - 3 - 1 by omega]
  simp only [pe, r0, r1, r2, r3] at h1
  have : 128 * (A333650 n (n - 3) : ℤ) = 128 * A339029 (n - 3 - 1) := by linear_combination h1 - h2
  linarith

private theorem main_proof :
    (∀ n : ℕ, 2 ≤ n → A333650 n 2 = A000071 (n + 2)) ∧
    (∀ n : ℕ, 2 ≤ n → (A333650 n (n - 1) : ℤ) = A339252 (n - 2)) ∧
    (∀ n : ℕ, 3 ≤ n → (A333650 n (n - 2) : ℤ) = A339254 (n - 3)) ∧
    (∀ n : ℕ, 4 ≤ n → (A333650 n (n - 3) : ℤ) = A339029 (n - 4)) :=
  ⟨col2, diag1, diag2, diag3⟩

end OMA.A333650

theorem OMA.solution : type_of% @OMA.S_oeis_a333650.main := OMA.A333650.main_proof
