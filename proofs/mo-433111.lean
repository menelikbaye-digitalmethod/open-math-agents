import OMAStatements.S_mo_433111
import Mathlib

/-! The 216 divisors of 554400 have a cyclic ordering whose sum is below 108.
The search was seeded from the 288-divisor ordering in Solfanbtc's proof.
Rounding each summand upward to a multiple of 1/100000 gives a sum of 107.99625. -/

open scoped BigOperators

namespace ShapiroWitness

/-- A scaled natural-number certificate bounds a finite sum of positive fractions. -/
theorem sum_rat_lt_of_scaled_bounds (n scale K : ℕ) (hscale : 0 < scale)
    (num den upper : ℕ → ℕ)
    (bounds : ∀ i ∈ Finset.range n, 0 < den i ∧ num i * scale ≤ upper i * den i)
    (total : (∑ i ∈ Finset.range n, upper i) < K * scale) :
    (∑ i ∈ Finset.range n, (num i : ℚ) / den i) < K := by
  have hS : (0 : ℚ) < scale := by exact_mod_cast hscale
  calc
    _ ≤ ∑ i ∈ Finset.range n, (upper i : ℚ) / scale := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hd, h⟩ := bounds i hi
        exact (div_le_div_iff₀ (by exact_mod_cast hd) hS).mpr (by exact_mod_cast h)
    _ = ((∑ i ∈ Finset.range n, upper i : ℕ) : ℚ) / scale := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ < K := (div_lt_iff₀ hS).mpr (by exact_mod_cast total)

/-- A distinct divisor list of the right cardinality is the complete divisor set. -/
theorem list_toFinset_eq_divisors {N : ℕ} {ds : List ℕ} (hN : N ≠ 0)
    (hdiv : ∀ d ∈ ds, d ∣ N) (hlen : ds.length = N.divisors.card)
    (hnodup : ds.Nodup) : ds.toFinset = N.divisors := by
  apply Finset.eq_of_subset_of_card_le
  · intro d hd
    apply Nat.mem_divisors.mpr
    exact ⟨hdiv d (List.mem_toFinset.mp hd), hN⟩
  · rw [List.toFinset_card_of_nodup hnodup, hlen]

private lemma getD_mem_of_lt {α : Type*} (fallback : α) :
    ∀ (l : List α) (k : ℕ), k < l.length → l.getD k fallback ∈ l := by
  intro l
  induction l with
  | nil =>
    intro k hk
    exact absurd hk (Nat.not_lt_zero k)
  | cons a as ih =>
    intro k hk
    cases k with
    | zero => exact List.Mem.head _
    | succ k => exact List.Mem.tail _ (ih k (Nat.lt_of_succ_lt_succ hk))

private lemma exists_getD_eq_of_mem {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) :
    ∃ i, i < ds.length ∧ ds.getD i 0 = d := by
  induction ds with
  | nil => cases hd
  | cons a as ih =>
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, heq⟩ := ih hd
      exact ⟨i + 1, by simp [hi], by simpa using heq⟩

def listEntry (ds : List ℕ) (i : ℕ) : ℕ := ds.getD i 0

theorem listEntry_image_eq (ds : List ℕ) :
    (Finset.range ds.length).image (listEntry ds) = ds.toFinset := by
  ext d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨i, hi, rfl⟩
    exact List.mem_toFinset.mpr
      (getD_mem_of_lt 0 ds i (Finset.mem_range.mp hi))
  · intro hd
    obtain ⟨i, hi, heq⟩ := exists_getD_eq_of_mem (List.mem_toFinset.mp hd)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, heq⟩

theorem listEntry_bijOn_divisors {N : ℕ} {ds : List ℕ} (hN : N ≠ 0)
    (hdiv : ∀ d ∈ ds, d ∣ N) (hlen : ds.length = N.divisors.card)
    (hnodup : ds.Nodup) :
    Set.BijOn (listEntry ds) (Set.Iio ds.length) (↑N.divisors : Set ℕ) := by
  have hEq := list_toFinset_eq_divisors hN hdiv hlen hnodup
  have himg : (Finset.range ds.length).image (listEntry ds) = N.divisors := by
    rw [listEntry_image_eq, hEq]
  have hmaps : Set.MapsTo (listEntry ds) (Set.Iio ds.length)
      (↑N.divisors : Set ℕ) := by
    intro i hi
    have hi' : i < ds.length := hi
    have hm : listEntry ds i ∈
        (Finset.range ds.length).image (listEntry ds) := by
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi', rfl⟩
    rw [himg] at hm
    exact hm
  have hcard : ((Finset.range ds.length).image (listEntry ds)).card =
      (Finset.range ds.length).card := by
    rw [himg, ← hEq, List.toFinset_card_of_nodup hnodup,
      Finset.card_range]
  have hinj : Set.InjOn (listEntry ds) (Set.Iio ds.length) := by
    have hrange_eq : (Finset.range ds.length : Set ℕ) = Set.Iio ds.length := by
      ext i
      simp
    rw [← hrange_eq]
    exact Finset.card_image_iff.mp hcard
  have hsurj : Set.SurjOn (listEntry ds) (Set.Iio ds.length)
      (↑N.divisors : Set ℕ) := by
    intro d hd
    have hd' : d ∈ ds.toFinset := by
      rw [hEq]
      exact hd
    obtain ⟨i, hi, heq⟩ := exists_getD_eq_of_mem (List.mem_toFinset.mp hd')
    exact ⟨i, hi, heq⟩
  exact ⟨hmaps, hinj, hsurj⟩

private def witness554400 : List ℕ := [
  792, 42, 924, 20, 1100, 16, 1320, 28, 1540, 32, 1760, 35, 2016, 36, 2400, 44, 2772, 48,
  3168, 56, 3600, 72, 4200, 55, 4950, 77, 5600, 84, 6600, 525, 7200, 2464, 5775, 3150, 4400, 2640,
  3465, 2100, 2520, 1800, 1980, 1575, 1584, 1260, 1232, 1050, 1008, 840, 770, 660, 616, 560, 528, 504,
  462, 440, 396, 385, 336, 330, 288, 300, 240, 264, 210, 231, 176, 200, 140, 180, 120, 160,
  96, 150, 70, 144, 45, 154, 22, 168, 7, 198, 1, 224, 2, 252, 3, 280, 4, 315,
  5, 360, 6, 400, 8, 450, 9, 495, 10, 550, 14, 600, 12, 693, 11, 800, 15, 900,
  18, 1056, 21, 1200, 24, 1400, 25, 1650, 30, 1925, 33, 2310, 40, 2800, 50, 3360, 60, 3850,
  63, 4620, 66, 5544, 75, 6930, 90, 7920, 80, 9240, 88, 11088, 105, 12320, 126, 13860, 99, 16800,
  100, 19800, 112, 25200, 132, 30800, 175, 36960, 165, 46200, 275, 55440, 308, 69300, 220, 110880, 350, 277200,
  420, 554400, 138600, 184800, 92400, 79200, 61600, 50400, 39600, 34650, 27720, 26400, 23100, 22176, 18480, 17325, 15840, 15400,
  13200, 12600, 11550, 10080, 9900, 8800, 8400, 7700, 7392, 6300, 6160, 5280, 5040, 3960, 3696, 3300, 3080, 2475,
  2200, 1848, 1680, 1440, 1386, 1120, 1155, 880, 990, 630, 825, 480, 720, 352, 672, 225, 700, 110]

set_option maxRecDepth 100000 in
private theorem witness554400_nodup : witness554400.Nodup := by decide

set_option maxRecDepth 100000 in
private theorem witness554400_divisors : ∀ d ∈ witness554400, d ∣ 554400 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000000 in
private theorem divisors_card_554400 : (554400 : ℕ).divisors.card = 216 := by
  change (32 * (9 * (25 * (7 * 11))) : ℕ).divisors.card = 216
  rw [(by decide : Nat.Coprime 32 (9 * (25 * (7 * 11)))).card_divisors_mul,
      (by decide : Nat.Coprime 9 (25 * (7 * 11))).card_divisors_mul,
      (by decide : Nat.Coprime 25 (7 * 11)).card_divisors_mul,
      (by decide : Nat.Coprime 7 11).card_divisors_mul]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem witness554400_length : witness554400.length =
    (554400 : ℕ).divisors.card := by
  rw [divisors_card_554400]
  decide

set_option maxRecDepth 100000 in
private theorem witness554400_bij :
    Set.BijOn (listEntry witness554400) (Set.Iio 216)
      (↑(554400 : ℕ).divisors : Set ℕ) := by
  simpa [witness554400_length, divisors_card_554400] using
    listEntry_bijOn_divisors (N := 554400) (ds := witness554400)
      (by decide) witness554400_divisors witness554400_length
      witness554400_nodup

private def witnessVal (i : ℕ) : ℕ := listEntry witness554400 i

private def witnessDen (i : ℕ) : ℕ :=
  witnessVal ((i + 1) % 216) + witnessVal ((i + 2) % 216)

private def witnessUpper (i : ℕ) : ℕ :=
  (100000 * witnessVal i + witnessDen i - 1) / witnessDen i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 500000000 in
private theorem witness554400_sum_lt :
    (∑ i ∈ Finset.range 216,
      (listEntry witness554400 i : ℚ) /
        ((listEntry witness554400 ((i + 1) % 216) : ℚ) +
          (listEntry witness554400 ((i + 2) % 216) : ℚ))) < (216 : ℚ) / 2 := by
  have hscaled : (∑ i ∈ Finset.range 216,
      (witnessVal i : ℚ) / witnessDen i) < (108 : ℚ) := by
    apply sum_rat_lt_of_scaled_bounds 216 100000 108 (by decide)
      witnessVal witnessDen witnessUpper
    · decide +kernel
    · decide +kernel
  have hright : (216 : ℚ) / 2 = 108 := by norm_num
  rw [hright]
  simpa [witnessVal, witnessDen] using hscaled

end ShapiroWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433111.main) := by
  intro h
  have hle := h 554400 (by decide) (ShapiroWitness.listEntry ShapiroWitness.witness554400)
  dsimp only at hle
  rw [ShapiroWitness.divisors_card_554400] at hle
  have hle' := hle ShapiroWitness.witness554400_bij
  exact (not_lt_of_ge hle') ShapiroWitness.witness554400_sum_lt
