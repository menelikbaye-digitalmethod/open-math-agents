import OMAStatements.S_oeis_a300004

namespace OMA.A300004Proof

open Nat Finset
open scoped BigOperators

private theorem fib_double_step (n : ℕ) : 2 * fib n ≤ fib (n + 2) := by
  rw [fib_add_two]
  have := fib_le_fib_succ (n := n)
  omega

private def invFib (j : ℕ) : ℚ := 1 / (fib j : ℚ)

private theorem invFib_nonneg (j : ℕ) : 0 ≤ invFib j := by
  unfold invFib
  positivity

-- Fibonacci growth gives a telescoping bound for the reciprocal tail.
private theorem invFib_step {j : ℕ} (hj : 2 ≤ j) :
    invFib j ≤ 3 * (invFib j - invFib (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h₁ : 2 * fib (2 + k + 1) ≥ 3 * fib (2 + k) := by
    rw [show 2 + k = k + 2 by omega, show k + 2 + 1 = (k + 1) + 2 by omega]
    rw [fib_add_two (n := k + 1), fib_add_two (n := k)]
    have := fib_le_fib_succ (n := k)
    omega
  have h₂ : (0 : ℚ) < fib (2 + k) := by exact_mod_cast fib_pos.2 (by omega : 0 < 2 + k)
  have h₃ : (0 : ℚ) < fib (2 + k + 1) := by exact_mod_cast fib_pos.2 (by omega : 0 < 2 + k + 1)
  have h₄ : (2 : ℚ) * fib (2 + k + 1) ≥ 3 * fib (2 + k) := by exact_mod_cast h₁
  unfold invFib
  field_simp
  linarith

private theorem tail_add {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    (∑ i ∈ range n, invFib (a + i)) ≤ 3 * (invFib a - invFib (a + n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := invFib_step (show 2 ≤ a + n by omega)
    rw [← Nat.add_assoc]
    linarith

private theorem tail_le (s : Finset ℕ) {a : ℕ} (ha : 2 ≤ a)
    (hs : ∀ j ∈ s, a ≤ j) : (∑ j ∈ s, invFib j) ≤ 3 * invFib a := by
  let n := s.sup id + 1
  have hsub : s ⊆ (range n).image (a + ·) := by
    intro j hj
    apply mem_image.mpr
    refine ⟨j - a, mem_range.mpr ?_, Nat.add_sub_of_le (hs j hj)⟩
    have := le_sup (f := id) hj
    change j ≤ s.sup id at this
    dsimp [n]
    omega
  calc
    _ ≤ ∑ j ∈ (range n).image (a + ·), invFib j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => invFib_nonneg j)
    _ = ∑ i ∈ range n, invFib (a + i) := sum_image (fun x _ y _ h => by omega)
    _ ≤ _ := by
      have := tail_add ha n
      have := invFib_nonneg (a + n)
      linarith


-- Along a progression of step D, a forbidden residue occupies at most one class
-- modulo fib j / gcd (fib j) D.
private def weight (D j : ℕ) : ℚ := (↑(Nat.gcd (fib j) D) : ℚ) * invFib j

private theorem weight_nonneg (D j : ℕ) : 0 ≤ weight D j :=
  mul_nonneg (by positivity) (invFib_nonneg j)

private theorem weight_le (D j : ℕ) (hD : 0 < D) :
    weight D j ≤ D * invFib j := by
  apply mul_le_mul_of_nonneg_right _ (invFib_nonneg j)
  exact_mod_cast gcd_le_right _ (hD)


private theorem base_weight (s : Finset ℕ) (hs : ∀ j ∈ s, 7 ≤ j) :
    (∑ j ∈ s, weight 30 j) ≤ 47 / 100 := by
  let u := s.filter (· < 22)
  let v := s.filter (22 ≤ ·)
  have huv : (∑ j ∈ u, weight 30 j) + (∑ j ∈ v, weight 30 j) =
      ∑ j ∈ s, weight 30 j := by
    have := sum_filter_add_sum_filter_not s (· < 22) (weight 30)
    simpa only [u, v, not_lt] using this
  have hu : u ⊆ Ico 7 22 := by
    intro j hj
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨hs j h₁, h₂⟩
  have hu' := sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => weight_nonneg 30 j)
  have hv : (∑ j ∈ v, weight 30 j) ≤ 30 * (3 * invFib 22) := by
    calc
      _ ≤ ∑ j ∈ v, (30 : ℚ) * invFib j :=
        sum_le_sum fun j _ => weight_le 30 j (by decide)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (tail_le v (by decide) fun j hj => (mem_filter.mp hj).2) (by norm_num)
  have hn : (∑ j ∈ Ico 7 22, weight 30 j) + 30 * (3 * invFib 22) ≤ 47 / 100 := by
    norm_num [sum_Ico_eq_sum_range, sum_range_succ, weight, invFib, Nat.fib]
  linarith


private theorem fib_coprime_prime {p j : ℕ} (hp : p.Prime) (hj : ¬p ∣ j) :
    (fib p).Coprime (fib j) := by
  rw [Nat.Coprime, ← fib_gcd, (hp.coprime_iff_not_dvd.mpr hj).gcd_eq_one, fib_one]

private theorem weight_extension {D p j : ℕ} (hp : p.Prime) (hj : ¬p ∣ j) :
    weight (D * fib p) j = weight D j := by
  unfold weight
  rw [Nat.gcd_comm (fib j), Nat.mul_comm D, (fib_coprime_prime hp hj).gcd_mul_left_cancel, Nat.gcd_comm]

-- Adding the modulus fib p changes weights only at multiples of the prime p.
-- The index p itself is handled by the prescribed residue, so the sum starts at 2p.
private theorem extend_weight (s : Finset ℕ) {D p : ℕ} (hD : 0 < D)
    (hp : p.Prime) (hs : ∀ j ∈ s, 7 ≤ j ∧ j ≠ p) :
    (∑ j ∈ s, weight (D * fib p) j) ≤
      (∑ j ∈ s, weight D j) + 3 * D * invFib p := by
  let u := s.filter (fun j => ¬ p ∣ j)
  let v := s.filter (fun j => p ∣ j)
  have hsplit : (∑ j ∈ u, weight (D * fib p) j) +
      (∑ j ∈ v, weight (D * fib p) j) = ∑ j ∈ s, weight (D * fib p) j := by
    simpa [u, v] using sum_filter_add_sum_filter_not s (fun j => ¬ p ∣ j)
      (weight (D * fib p))
  have hu : (∑ j ∈ u, weight (D * fib p) j) ≤ ∑ j ∈ s, weight D j := by
    calc
      _ = ∑ j ∈ u, weight D j := sum_congr rfl fun j hj =>
        weight_extension hp (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        weight_nonneg D j
  have hv : ∀ j ∈ v, 2 * p ≤ j := by
    intro j hj
    obtain ⟨hjs, k, hk⟩ := mem_filter.mp hj
    have hh := hs j hjs
    have hk₂ : 2 ≤ k := by
      by_contra! hn
      interval_cases k <;> simp at hk <;> omega
    calc
      2 * p = p * 2 := Nat.mul_comm ..
      _ ≤ p * k := Nat.mul_le_mul_left p hk₂
      _ = j := hk.symm
  have hpp := hp.pos
  have hfp := fib_pos.mpr hpp
  have hv' : (∑ j ∈ v, weight (D * fib p) j) ≤ 3 * D * invFib p := by
    calc
      _ ≤ ∑ j ∈ v, (↑(D * fib p) : ℚ) * invFib j :=
        sum_le_sum fun j _ => weight_le _ _ (Nat.mul_pos hD hfp)
      _ ≤ (↑(D * fib p) : ℚ) * (3 * invFib (2 * p)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (tail_le v (by omega) hv) (by positivity)
      _ ≤ _ := by
        have hf₂ : fib p * fib p ≤ fib (2 * p) := by
          rw [fib_two_mul]
          exact Nat.mul_le_mul_left _ (by
            have := fib_le_fib_succ (n := p)
            omega)
        have hq₁ : (0 : ℚ) < fib p := by exact_mod_cast hfp
        have hq₂ : (0 : ℚ) < fib (2 * p) := by
          exact_mod_cast fib_pos.2 (by omega : 0 < 2 * p)
        have hq₃ : (fib p : ℚ) * fib p ≤ fib (2 * p) := by exact_mod_cast hf₂
        have hc : (fib p : ℚ) * invFib (2 * p) ≤ invFib p := by
          unfold invFib
          rw [mul_one_div, div_le_div_iff₀ hq₂ hq₁, one_mul]
          exact hq₃
        push_cast
        calc
          _ = 3 * (D : ℚ) * ((fib p : ℚ) * invFib (2 * p)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
  linarith


private def avoids (x j : ℕ) : Prop := ¬ x ≡ fib (j - 1) [MOD fib j]

private theorem base_residue {m : ℕ} (hm : Even m) :
    ∃ r, ∀ x, x ≡ r [MOD 30] → ∀ j, 3 ≤ j → j ≤ 6 →
      avoids x j ∧ avoids (x + m) j := by
  have hsmall : ∀ t : Fin 15, ∃ r : Fin 30,
      (∀ j : Fin 4, avoids r.val (3 + j.val) ∧ avoids (r.val + 2 * t.val) (3 + j.val)) := by
    unfold avoids
    decide
  obtain ⟨t, ht⟩ := hm
  obtain ⟨r, hr⟩ := hsmall ⟨t % 15, Nat.mod_lt _ (by decide)⟩
  refine ⟨r.val, ?_⟩
  intro x hx j hj hj'
  have h := hr ⟨j - 3, by omega⟩
  dsimp at h
  rw [Nat.add_sub_of_le hj] at h
  by_cases h6 : j = 6
  · subst j
    have hd : 2 ∣ fib 6 := by decide
    have hx' : x ≡ r.val [MOD 2] := hx.of_dvd (by decide)
    have hr' : r.val % 2 = 0 := by
      have h := (hr (0 : Fin 4)).1
      change ¬ r.val % 2 = 1 at h
      have := Nat.mod_lt r.val (by decide : 0 < 2)
      omega
    have hx'' : x % 2 = 0 := Eq.trans hx' hr'
    constructor <;> intro hh
    · have hh' := hh.of_dvd hd
      change x % 2 = 1 at hh'
      omega
    · have hh' := hh.of_dvd hd
      change (x + m) % 2 = 1 at hh'
      omega
  · have hd : fib j ∣ 30 := by interval_cases j <;> first | contradiction | decide
    have hx' := hx.of_dvd hd
    have ht' : m ≡ 2 * (t % 15) [MOD 30] := by
      rw [ht, ← two_mul]
      exact ((Nat.mod_modEq t 15).mul_left' 2).symm
    exact ⟨fun hh => h.1 (hx'.symm.trans hh),
      fun hh => h.2 ((hx'.add (ht'.of_dvd hd)).symm.trans hh)⟩

-- The prescribed progression covers the first l interior offsets and protects both
-- endpoints at the small indices and at every index in E.
private structure Progression (m l D r : ℕ) (E : Finset ℕ) : Prop where
  pos : 0 < D
  divisor : ∃ q, 0 < q ∧ D ∣ fib q
  safe : ∀ x, x ≡ r [MOD D] → ∀ j, 3 ≤ j → (j ≤ 6 ∨ j ∈ E) →
    avoids x j ∧ avoids (x + m) j
  covered : ∀ x, x ≡ r [MOD D] → ∀ i, 0 < i → i ≤ l →
    ∃ j, 3 ≤ j ∧ ¬ avoids (x + i) j
  mass : ∀ s : Finset ℕ, (∀ j ∈ s, 7 ≤ j ∧ j ∉ E) →
    (∑ j ∈ s, weight D j) ≤ 47 / 100 + (l : ℚ) / (50 * m)

private theorem progression {m : ℕ} (hm : Even m) (hm' : 0 < m) :
    ∀ l, l < m → ∃ D r E, Progression m l D r E := by
  intro l
  induction l with
  | zero =>
    intro _
    obtain ⟨r, hr⟩ := base_residue hm
    refine ⟨30, r, ∅, ⟨by decide, ⟨60, by decide, by decide⟩, ?_, ?_, ?_⟩⟩
    · simpa using hr
    · omega
    · intro s hs
      simpa using base_weight s fun j hj => (hs j hj).1
  | succ l ih =>
    intro hl
    obtain ⟨D, r, E, H⟩ := ih (by omega)
    obtain ⟨q, hq, hDq⟩ := H.divisor
    obtain ⟨p, hp₁, hp⟩ := exists_infinite_primes (q + m + 150 * D * m + 10)
    have hpp := hp.pos
    have hq' : ¬ p ∣ q := fun h => (not_le_of_gt (by omega : q < p)) (le_of_dvd hq h)
    have hcop : D.Coprime (fib p) := (fib_coprime_prime hp hq').symm.coprime_dvd_left hDq
    have hF : m < fib (p - 1) := by
      have := le_fib_add_one (p - 1)
      omega
    have hF' : fib (p - 1) < fib p := (fib_lt_fib (by omega)).mpr (by omega)
    let v := fib (p - 1) - (l + 1)
    let R := chineseRemainder hcop r v
    have hD₁ := H.pos
    have hpF := fib_pos.mpr hpp
    refine ⟨D * fib p, R.val, insert p E, ⟨Nat.mul_pos hD₁ hpF, ?_, ?_, ?_, ?_⟩⟩
    · refine ⟨q * p, Nat.mul_pos hq hpp, hcop.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
      · exact hDq.trans ((Nat.fib_dvd _ _ (dvd_mul_right _ _)))
      · exact (Nat.fib_dvd _ _ (dvd_mul_left _ _))
    · intro x hx j hj h
      have hxr := (hx.of_dvd (dvd_mul_right D _)).trans R.prop.1
      rcases h with h | h
      · exact H.safe x hxr j hj (Or.inl h)
      · rcases mem_insert.mp h with rfl | h
        · have hxv := (hx.of_dvd (dvd_mul_left (fib j) D)).trans R.prop.2
          have hv : v < fib (j - 1) := by dsimp [v]; omega
          have hv' : fib (j - 1) < v + m := by dsimp [v]; omega
          constructor <;> intro hh
          · have he := hxv.symm.trans hh
            change v % fib j = fib (j - 1) % fib j at he
            rw [Nat.mod_eq_of_lt (hv.trans hF'), Nat.mod_eq_of_lt hF'] at he
            omega
          · have he := (hxv.add_right m).symm.trans hh
            have he' : (v + m) % fib j = fib (j - 1) := by
              exact Eq.trans he (Nat.mod_eq_of_lt hF')
            have hh' := Nat.mod_add_div (v + m) (fib j)
            have hbound : v + m < 2 * fib j := by omega
            have hd : (v + m) / fib j < 2 := (Nat.div_lt_iff_lt_mul hpF).mpr hbound
            interval_cases hdiv : (v + m) / fib j <;> rw [he'] at hh' <;> omega
        · exact H.safe x hxr j hj (Or.inr h)
    · intro x hx i hi hil
      by_cases h : i ≤ l
      · exact H.covered x ((hx.of_dvd (dvd_mul_right D _)).trans R.prop.1) i hi h
      · have hi' : i = l + 1 := by omega
        subst i
        have hv : v + (l + 1) = fib (p - 1) := by dsimp [v]; omega
        exact ⟨p, by omega, not_not_intro (hv ▸
          ((hx.of_dvd (dvd_mul_left (fib p) D)).trans R.prop.2).add_right (l + 1))⟩
    · intro s hs
      have he := extend_weight s hD₁ hp fun j hj =>
        ⟨(hs j hj).1, fun h => (hs j hj).2 (mem_insert.mpr (Or.inl h))⟩
      have hb := H.mass s fun j hj =>
        ⟨(hs j hj).1, fun h => (hs j hj).2 (mem_insert.mpr (Or.inr h))⟩
      have hlarge : 150 * D * m ≤ fib p := by
        have := le_fib_add_one p
        omega
      have hlarge' : (150 : ℚ) * D * m ≤ fib p := by exact_mod_cast hlarge
      have hinc : 3 * (D : ℚ) * invFib p ≤ 1 / (50 * m) := by
        unfold invFib
        rw [mul_one_div, div_le_div_iff₀ (by exact_mod_cast hpF) (by positivity)]
        linarith
      push_cast
      rw [add_div]
      linarith


private theorem square_le_fib (n : ℕ) : n * n ≤ fib (n + 4) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 7
    · interval_cases n <;> decide
    · have h₁ := ih (n - 2) (by omega)
      have h₂ := fib_double_step (n - 2 + 4)
      rw [show n - 2 + 4 + 2 = n + 4 by omega] at h₂
      have h₃ : n * n ≤ 2 * ((n - 2) * (n - 2)) := by
        have he : n - 2 + 2 = n := by omega
        have hn : 5 ≤ n - 2 := by omega
        nlinarith [Nat.mul_le_mul_left (n - 2) hn]
      omega

private def bad (D r T j : ℕ) : Finset ℕ :=
  (range T).filter fun t => r + D * t ≡ fib (j - 1) [MOD fib j]

private theorem bad_card {D r T j : ℕ} (hj : 0 < j) :
    ((bad D r T j).card : ℚ) ≤ T * weight D j + 1 := by
  let f := fib j
  let g := Nat.gcd f D
  let q := f / g
  have hf : 0 < f := fib_pos.mpr hj
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hf
  have hqeq : q * g = f := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hq : 0 < q := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hqeq
    omega
  have hc : (bad D r T j).card ≤ T / q + 1 := by
    have hh := Finset.card_le_card_of_injOn (s := bad D r T j)
      (t := range (T / q + 1)) (fun t => t / q) ?_ ?_
    · simpa using hh
    · intro t ht
      have ht' := mem_range.mp (mem_filter.mp ht).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht'.le))
    · intro t ht u hu htu
      have h := (mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm
      have hh : t ≡ u [MOD q] := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl r) h).cancel_left_div_gcd hf
      have he₁ := Nat.mod_add_div t q
      have he₂ := Nat.mod_add_div u q
      change t % q = u % q at hh
      change t / q = u / q at htu
      rw [hh, htu] at he₁
      omega
  have hd : (↑(T / q) : ℚ) ≤ (T : ℚ) / q := by
    rw [le_div_iff₀ (by exact_mod_cast hq)]
    exact_mod_cast Nat.div_mul_le_self T q
  have hqeq' : (q : ℚ) * g = f := by exact_mod_cast hqeq
  have hfrac : (T : ℚ) / q = T * weight D j := by
    unfold weight invFib
    change (T : ℚ) / q = T * (g * (1 / (f : ℚ)))
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq
    have hf' : (0 : ℚ) < f := by exact_mod_cast hf
    field_simp
    nlinarith
  have hc' : ((bad D r T j).card : ℚ) ≤ (↑(T / q) : ℚ) + 1 := by exact_mod_cast hc
  linarith


open OMA.S_oeis_a300004

private theorem mem_of_avoids {x : ℕ} (h : ∀ j, 3 ≤ j → avoids x j) : x ∈ S := by
  intro k hk
  have h' := h (k + 1) (by omega)
  simpa [avoids] using h'

private theorem gap {m : ℕ} (hm' : 0 < m) (hm : Even m) (L : ℕ) :
    ∃ x, L < x ∧ x ∈ S ∧ x + m ∈ S ∧ ∀ i, 0 < i → i < m → x + i ∉ S := by
  obtain ⟨D, r, E, H⟩ := progression hm hm' (m - 1) (by omega)
  -- Shift the progression past L. Quadratic Fibonacci growth bounds the indices
  -- that can affect the first T points, and the weight estimate bounds their union.
  let R := r + (L + 1) * D
  let C := D + R + m + 1
  let N := 1000 * C
  let T := 200 * (N + 5)
  let s := (Ico 7 (N + 5)).filter (· ∉ E)
  let B := s.biUnion fun j => bad D R T j ∪ bad D (R + m) T j
  have hD := H.pos
  have hC : 0 < C := by dsimp [C]; omega
  have hT : (0 : ℚ) < T := by dsimp [T]; positivity
  have hmass : (∑ j ∈ s, weight D j) ≤ 49 / 100 := by
    have h₁ := H.mass s fun j hj => ⟨(mem_Ico.mp (mem_filter.mp hj).1).1,
      (mem_filter.mp hj).2⟩
    have h₂ : ((m - 1 : ℕ) : ℚ) / (50 * m) ≤ 1 / 50 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hh : ((m - 1 : ℕ) : ℚ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      linarith
    linarith
  have hs : s.card ≤ N + 5 := by
    have hh : s ⊆ range (N + 5) := by
      intro j hj
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hj).1).2
    simpa using card_le_card hh
  have hB : (B.card : ℚ) ≤ 2 * T * (49 / 100) + 2 * (N + 5) := by
    have h₁ : (B.card : ℚ) ≤
        ∑ j ∈ s, ((bad D R T j ∪ bad D (R + m) T j).card : ℚ) := by
      exact_mod_cast (Finset.card_biUnion_le : B.card ≤ _)
    have h₂ : (∑ j ∈ s, ((bad D R T j ∪ bad D (R + m) T j).card : ℚ)) ≤
        ∑ j ∈ s, (2 * (T : ℚ) * weight D j + 2) := by
      apply sum_le_sum
      intro j hj
      have hj' : 0 < j := by
        have := (mem_Ico.mp (mem_filter.mp hj).1).1
        omega
      have h₃ : ((bad D R T j ∪ bad D (R + m) T j).card : ℚ) ≤
          ((bad D R T j).card : ℚ) + ((bad D (R + m) T j).card : ℚ) := by
        exact_mod_cast card_union_le (bad D R T j) (bad D (R + m) T j)
      linarith [bad_card (D := D) (r := R) (T := T) hj',
        bad_card (D := D) (r := R + m) (T := T) hj']
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h₂
    have hs' : (s.card : ℚ) ≤ (N : ℚ) + 5 := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2 * (T : ℚ) by positivity)]
  have hB' : B.card < T := by
    have heq : (T : ℚ) = 200 * ((N : ℚ) + 5) := by exact_mod_cast (rfl : T = 200 * (N + 5))
    have hh : (B.card : ℚ) < (T : ℚ) := by linarith
    exact_mod_cast hh
  obtain ⟨t, ht, htB⟩ : ∃ t ∈ range T, t ∉ B := by
    by_contra! hn
    have hh : range T ⊆ B := hn
    have := card_le_card hh
    simp at this
    omega
  let x := R + D * t
  have ht' := mem_range.mp ht
  have hx : x ≡ r [MOD D] := by
    dsimp [x, R]
    rw [Nat.mul_comm D t, Nat.add_mul_modulus_modEq_iff, Nat.add_mul_modulus_modEq_iff]
  have hxL : L < x := by
    have := Nat.le_mul_of_pos_right (L + 1) hD
    dsimp [x, R]
    omega
  have hbound : x + m < N * N := by
    have h₁ : D * t ≤ C * T := Nat.mul_le_mul (by dsimp [C]; omega) ht'.le
    have h₂ : R + m ≤ C := by dsimp [C]; omega
    have h₃ : C ≤ C * C := by
      simpa using Nat.mul_le_mul_left C (show 1 ≤ C by omega)
    dsimp [x, N, T] at *
    nlinarith
  have hsafe : ∀ j, 3 ≤ j → avoids x j ∧ avoids (x + m) j := by
    intro j hj
    by_cases h : j ≤ 6 ∨ j ∈ E
    · exact H.safe x hx j hj h
    · have hj₇ : 7 ≤ j := by omega
      have hjE : j ∉ E := fun he => h (Or.inr he)
      by_cases hjN : j < N + 5
      · have hjs : j ∈ s := mem_filter.mpr ⟨mem_Ico.mpr ⟨hj₇, hjN⟩, hjE⟩
        constructor <;> intro hh <;> apply htB <;> apply mem_biUnion.mpr
        · exact ⟨j, hjs, mem_union_left _ (mem_filter.mpr ⟨ht, hh⟩)⟩
        · have hh' : R + m + D * t ≡ fib (j - 1) [MOD fib j] := by
            simpa only [x, Nat.add_right_comm] using hh
          exact ⟨j, hjs, mem_union_right _ (mem_filter.mpr ⟨ht, hh'⟩)⟩
      · have hlarge : x + m < fib (j - 1) :=
          hbound.trans_le ((square_le_fib N).trans (fib_mono (by omega)))
        have hf : fib (j - 1) < fib j := (fib_lt_fib (by omega)).mpr (by omega)
        constructor <;> intro hh
        · change x % fib j = fib (j - 1) % fib j at hh
          rw [Nat.mod_eq_of_lt (by omega : x < fib j), Nat.mod_eq_of_lt hf] at hh
          omega
        · change (x + m) % fib j = fib (j - 1) % fib j at hh
          rw [Nat.mod_eq_of_lt (hlarge.trans hf), Nat.mod_eq_of_lt hf] at hh
          omega
  refine ⟨x, hxL, mem_of_avoids fun j hj => (hsafe j hj).1,
    mem_of_avoids fun j hj => (hsafe j hj).2, ?_⟩
  intro i hi hi' hmem
  obtain ⟨j, hj, hj'⟩ := H.covered x hx i hi (by omega)
  apply hj'
  have hh := hmem (j - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hh

private theorem result : type_of% @OMA.S_oeis_a300004.main := by
  intro m hm' hm
  have hinf : S.Infinite := Set.infinite_of_forall_exists_gt fun L => by
    obtain ⟨x, hx, hs, _⟩ := gap hm' hm L
    exact ⟨x, hs, hx⟩
  obtain ⟨x, _, hx, hy, hgap⟩ := gap hm' hm 0
  have hr : Set.range b = S := Nat.range_nth_of_infinite (p := (· ∈ S)) hinf
  obtain ⟨n, hn⟩ : x ∈ Set.range b := by
    rwa [hr]
  obtain ⟨k, hk⟩ : x + m ∈ Set.range b := by
    rwa [hr]
  have hmono : StrictMono b := Nat.nth_strictMono hinf
  have hnk : n < k := hmono.lt_iff_lt.mp (by omega)
  have he : k = n + 1 := by
    by_contra h
    have h₁ := hmono (show n < n + 1 by omega)
    have h₂ := hmono (show n + 1 < k by omega)
    have hs : b (n + 1) ∈ S := Nat.nth_mem_of_infinite hinf _
    have hf : x + (b (n + 1) - x) = b (n + 1) := by omega
    exact hgap _ (by omega) (by omega) (hf.symm ▸ hs)
  refine ⟨n, ?_⟩
  rw [he] at hk
  rw [a, hn, hk]
  omega

end OMA.A300004Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a300004.main :=
  OMA.A300004Proof.result
