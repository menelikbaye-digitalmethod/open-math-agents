import OMAStatements.S_oeis_a359005
import Mathlib

/-!
Shift the slab labels by one. The omitted positions are closed under taking both binary and
ternary children. An interval argument using nearby powers of two and three then shows that
a single omission would force the walk to stay in a finite initial segment.
-/

namespace OMA.P_oeis_a359005

open OMA.S_oeis_a359005

private def position (n : ℕ) : ℕ := a n + 1
private def forwards (x : ℕ) : ℕ := x + (x + 1) / 2
private def visited (n x : ℕ) : Prop := ∃ i ≤ n, position i = x

private theorem position_pos (n : ℕ) : 0 < position n := by simp [position]
private theorem position_zero : position 0 = 1 := rfl

private theorem visited_mono {n m x : ℕ} (hn : n ≤ m) (hx : visited n x) : visited m x := by
  obtain ⟨i, hi, h⟩ := hx
  exact ⟨i, hi.trans hn, h⟩

private theorem mem_walk_iff (n x : ℕ) : x ∈ walk n ↔ visited n (x + 1) := by
  induction n with
  | zero => simp [walk, visited, position_zero, eq_comm]
  | succ n ih =>
    have hw : walk (n + 1) = a (n + 1) :: walk n := by simp [walk, a]
    rw [hw, List.mem_cons, ih]
    constructor
    · rintro (h | h)
      · exact ⟨n + 1, le_rfl, by simp [position, h]⟩
      · exact visited_mono (Nat.le_succ n) h
    · rintro ⟨i, hi, h⟩
      rcases eq_or_lt_of_le hi with rfl | hi
      · left
        simp only [position] at h
        omega
      · exact Or.inr ⟨i, by omega, h⟩

open Classical in
private theorem position_step (n : ℕ) :
    position (n + 1) = if 1 < position n ∧ ¬ visited n (position n / 2) then position n / 2
      else forwards (position n) := by
  change (if 1 ≤ a n ∧ bwd (a n) ∉ walk n then bwd (a n) else fwd (a n)) + 1 = _
  have hf : fwd (a n) + 1 = forwards (position n) := by simp [fwd, forwards, position]; omega
  by_cases hx : 1 ≤ a n
  · have hpos : 1 < position n := by simp [position]; omega
    have hb : bwd (a n) + 1 = position n / 2 := by simp [bwd, position]; omega
    have hm : bwd (a n) ∈ walk n ↔ visited n (position n / 2) := by rw [mem_walk_iff, hb]
    simp only [hx, hpos, true_and, hm]
    split_ifs <;> assumption
  · have hpos : ¬ 1 < position n := by simp [position]; omega
    simp [hx, hpos, hf]

private theorem half_visited {n x : ℕ} (h : visited n x) (hx : 1 < x) : visited (n + 1) (x / 2) := by
  classical
  obtain ⟨i, hi, hi'⟩ := h
  by_cases hv : visited i (x / 2)
  · exact visited_mono (by omega) hv
  · have hstep := position_step i
    rw [hi', if_pos ⟨hx, hv⟩] at hstep
    exact ⟨i + 1, by omega, hstep⟩

private theorem half_old {n x : ℕ} (h : visited n x) (hx : 1 < x) (hn : x ≠ position n) :
    visited n (x / 2) := by
  obtain ⟨i, hi, hi'⟩ := h
  have hil : i < n := by
    rcases eq_or_lt_of_le hi with rfl | hh
    · exact (hn hi'.symm).elim
    · exact hh
  exact visited_mono (by omega) (half_visited (n := i) ⟨i, le_rfl, hi'⟩ hx)

private theorem forwards_closed (n : ℕ) (y : ℕ) (hy : 0 < y) :
    visited n (forwards y) → visited n y := by
  classical
  induction n generalizing y with
  | zero =>
    rintro ⟨i, hi, h⟩
    have : i = 0 := by omega
    subst i
    rw [position_zero, forwards] at h
    omega
  | succ n ih =>
    intro h
    by_cases hOld : visited n (forwards y)
    · exact visited_mono (Nat.le_succ _) (ih y hy hOld)
    obtain ⟨i, hi, h⟩ := h
    have hNew : i = n + 1 := by
      by_contra neq
      exact hOld ⟨i, by omega, h⟩
    subst i
    rw [position_step] at h
    split_ifs at h
    · have hz : position n = forwards (2 * y) ∨ position n = forwards (2 * y + 1) ∨
          position n = 3 * y + 1 := by simp only [forwards] at *; omega
      rcases hz with hz | hz | hz
      · have hChild := ih _ (by omega) ⟨n, le_rfl, hz⟩
        have hHalf := half_old hChild (by omega) (by simp only [forwards] at hz; omega)
        exact visited_mono (Nat.le_succ _) (by simpa using hHalf)
      · have hChild := ih _ (by omega) ⟨n, le_rfl, hz⟩
        have hHalf := half_old hChild (by omega) (by simp only [forwards] at hz; omega)
        have he : (2 * y + 1) / 2 = y := by omega
        exact visited_mono (Nat.le_succ _) (he ▸ hHalf)
      · cases n with
        | zero => rw [position_zero] at hz; omega
        | succ k =>
          rw [position_step] at hz
          split_ifs at hz with hstep
          · have hw : position k = forwards (4 * y + 1) ∨ position k = forwards (4 * y + 2) := by
              simp only [forwards]; omega
            have hn : position (k + 1) = 3 * y + 1 := by rw [position_step, if_pos hstep]; exact hz
            have hChild (z : ℕ) (hz : z = 4 * y + 1 ∨ z = 4 * y + 2)
                (hv : position k = forwards z) : visited (k + 1) y := by
              have h₁ := ih _ (by omega) ⟨k, Nat.le_succ _, hv⟩
              have h₂ := half_old h₁ (by omega) (by omega)
              have h₃ := half_old h₂ (by omega) (by omega)
              have : z / 2 / 2 = y := by omega
              exact this ▸ h₃
            exact visited_mono (Nat.le_succ _) (hw.elim (hChild _ (Or.inl rfl)) (hChild _ (Or.inr rfl)))
          · simp only [forwards] at hz
            omega
    · have he : position n = y := by simp only [forwards] at h; omega
      exact ⟨n, Nat.le_succ _, he⟩

private theorem position_fresh (n : ℕ) : ¬ visited n (position (n + 1)) := by
  classical
  induction n with
  | zero => simp [visited, position_zero, position, a, walk, fwd]
  | succ n ih =>
    rw [position_step]
    split_ifs with hh
    · exact hh.2
    · rintro ⟨i, hi, hw⟩
      have hne : i ≠ n + 1 := by
        intro he
        subst i
        simp only [forwards] at hw
        have := position_pos (n + 1)
        omega
      exact ih (forwards_closed n _ (position_pos _) ⟨i, by omega, hw⟩)

private theorem position_injective : Function.Injective position := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have hj : 0 < j := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact position_fresh k ⟨i, by omega, h⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact position_fresh k ⟨j, by omega, h.symm⟩

def missing (x : ℕ) : Prop := x ∉ Set.range position

private theorem missing_forwards {y : ℕ} (hm : missing y) (hy : 0 < y) : missing (forwards y) := by
  rintro ⟨i, hi⟩
  obtain ⟨j, -, hj⟩ := forwards_closed i y hy ⟨i, le_rfl, hi⟩
  exact hm ⟨j, hj⟩

private theorem missing_children₂ {y z : ℕ} (hm : missing y) (hy : 0 < y)
    (h₁ : 2 * y ≤ z) (h₂ : z < 2 * (y + 1)) : missing z := by
  rintro ⟨i, hi⟩
  obtain ⟨j, -, hj⟩ := half_visited (n := i) ⟨i, le_rfl, hi⟩ (show 1 < z by omega)
  exact hm ⟨j, by omega⟩

private theorem missing_children₃ {y z : ℕ} (hm : missing y) (hy : 0 < y)
    (h₁ : 3 * y ≤ z) (h₂ : z < 3 * (y + 1)) : missing z := by
  have h : z = forwards (2 * y) ∨ z = forwards (2 * y + 1) ∨ z = 3 * y + 1 := by
    simp only [forwards]; omega
  rcases h with rfl | rfl | rfl
  · exact missing_forwards (missing_children₂ hm hy (by omega) (by omega)) (by omega)
  · exact missing_forwards (missing_children₂ hm hy (by omega) (by omega)) (by omega)
  · apply missing_children₂ (missing_forwards hm hy)
    all_goals unfold forwards; omega

private theorem log_primes_dense :
    Dense ((AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ)) : Set ℝ) := by
  let G := AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ)
  obtain h | ⟨c, hc⟩ := G.dense_or_cyclic
  · exact h
  have hm₂ : Real.log 2 ∈ AddSubgroup.closure ({c} : Set ℝ) :=
    hc ▸ (AddSubgroup.subset_closure (by simp) : Real.log 2 ∈ G)
  have hm₃ : Real.log 3 ∈ AddSubgroup.closure ({c} : Set ℝ) :=
    hc ▸ (AddSubgroup.subset_closure (by simp) : Real.log 3 ∈ G)
  obtain ⟨i, hi⟩ := AddSubgroup.mem_closure_singleton.mp hm₂
  obtain ⟨j, hj⟩ := AddSubgroup.mem_closure_singleton.mp hm₃
  simp only [zsmul_eq_mul] at hi hj
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hj0 : j.natAbs ≠ 0 := by
    intro hjz
    have : j = 0 := by omega
    simp [this] at hj
    linarith
  have habs : (j.natAbs : ℝ) * Real.log 2 = (i.natAbs : ℝ) * Real.log 3 := by
    have hmul : (j : ℝ) * Real.log 2 = (i : ℝ) * Real.log 3 := by rw [← hi, ← hj]; ring
    simpa [abs_mul, abs_of_pos h₂, abs_of_pos h₃, Nat.cast_natAbs, Int.cast_abs] using congrArg abs hmul
  have hpow : (2 : ℕ) ^ j.natAbs = (3 : ℕ) ^ i.natAbs := by
    have heq : (2 : ℝ) ^ j.natAbs = (3 : ℝ) ^ i.natAbs := by
      apply Real.log_injOn_pos
        (show 0 < (2 : ℝ) ^ j.natAbs by positivity)
        (show 0 < (3 : ℝ) ^ i.natAbs by positivity)
      simpa only [Real.log_pow] using habs
    exact_mod_cast heq
  have hd : 2 ∣ (3 : ℕ) ^ i.natAbs := hpow ▸ dvd_pow_self 2 hj0
  have : 2 ∣ (3 : ℕ) := Nat.prime_two.dvd_of_dvd_pow hd
  norm_num at this

private def smooth (A : ℕ) : Prop := ∃ i j : ℕ, A = 2 ^ i * 3 ^ j

private theorem smooth_close (m : ℕ) (hm : 0 < m) :
    ∃ A B : ℕ, smooth A ∧ smooth B ∧ 0 < A ∧ A < B ∧ m * B ≤ (m + 1) * A := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let r : ℝ := ((m : ℝ) + 1) / m
  have hr : 1 < r := by dsimp [r]; rw [lt_div_iff₀ hm']; linarith
  obtain ⟨t, ht, ht₀, ht₁⟩ := log_primes_dense.exists_between (Real.log_pos hr)
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.mp ht
  simp only [zsmul_eq_mul] at hij
  let A := 2 ^ (-i).toNat * 3 ^ (-j).toNat
  let B := 2 ^ i.toNat * 3 ^ j.toNat
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hcast (i : ℤ) : (i.toNat : ℝ) - ((-i).toNat : ℝ) = (i : ℝ) := by
    exact_mod_cast (show (i.toNat : ℤ) - ((-i).toNat : ℤ) = i by omega)
  have hlog : Real.log ((B : ℝ) / A) = t := by
    rw [Real.log_div hBr.ne' hAr.ne']
    dsimp [A, B]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    linear_combination hcast i * Real.log 2 + hcast j * Real.log 3 + hij
  have hratio : (1 : ℝ) < (B : ℝ) / A ∧ (B : ℝ) / A < r := by
    constructor
    · apply (Real.log_lt_log_iff (by norm_num) (div_pos hBr hAr)).mp
      simpa [hlog] using ht₀
    · apply (Real.log_lt_log_iff (div_pos hBr hAr) (by linarith)).mp
      rw [hlog]
      exact ht₁
  refine ⟨A, B, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, hA, ?_, ?_⟩
  · have h := (lt_div_iff₀ hAr).mp hratio.1
    exact_mod_cast (show (A : ℝ) < B by simpa using h)
  · have h := (div_lt_div_iff₀ hAr hm').mp hratio.2
    exact_mod_cast (show (m : ℝ) * B ≤ ((m : ℝ) + 1) * A by linarith)

private def expands (d : ℕ) : Prop := ∀ x, 0 < x → missing x → ∀ z,
  d * x ≤ z → z < d * (x + 1) → missing z

private theorem expand_div {d z : ℕ} (he : expands d) (hd : 0 < d)
    (hz : 0 < z / d) (hm : missing (z / d)) : missing z := by
  exact he _ hz hm _ (by simpa [Nat.mul_comm] using Nat.div_mul_le_self z d)
    (by rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul hd]; omega)

private theorem expand_product {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : expands a) (h₂ : expands b) : expands (a * b) := by
  intro x hx hm z hz₁ hz₂
  have hlo : a * x ≤ z / b := (Nat.le_div_iff_mul_le hb).2 (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hz₁)
  have hhi : z / b < a * (x + 1) := (Nat.div_lt_iff_lt_mul hb).2 (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hz₂)
  exact expand_div h₂ hb (lt_of_lt_of_le (Nat.mul_pos ha hx) hlo) (h₁ x hx hm _ hlo hhi)

private theorem expand_pow {a : ℕ} (ha : 0 < a) (he : expands a) (i : ℕ) : expands (a ^ i) := by
  induction i with
  | zero =>
    intro x hx hm z hz₁ hz₂
    simp only [pow_zero, one_mul] at hz₁ hz₂
    have : z = x := by omega
    exact this.symm ▸ hm
  | succ i ih => rw [pow_succ]; exact expand_product (pow_pos ha _) ha ih he

private theorem expand_smooth {A : ℕ} (hA : smooth A) : expands A := by
  obtain ⟨i, j, rfl⟩ := hA
  have h₂ : expands 2 := fun _ hx hm _ => missing_children₂ hm hx
  have h₃ : expands 3 := fun _ hx hm _ => missing_children₃ hm hx
  exact expand_product (by positivity) (by positivity) (expand_pow (by decide) h₂ i) (expand_pow (by decide) h₃ j)

private theorem missing_intervals {m A B : ℕ} (hm : 0 < m) (hm' : missing m)
    (hA : 0 < A) (hAB : A < B) (hclose : m * B ≤ (m + 1) * A)
    (hAs : expands A) (hBs : expands B) (i z : ℕ)
    (h₁ : m * A ^ i ≤ z) (h₂ : z < (m + 1) * B ^ i) : missing z := by
  induction i generalizing z with
  | zero =>
    simp only [pow_zero, mul_one] at h₁ h₂
    have : z = m := by omega
    exact this.symm ▸ hm'
  | succ i ih =>
    have hB : 0 < B := hA.trans hAB
    have hX : B * (m * A ^ i) ≤ A * ((m + 1) * B ^ i) := by
      calc
        _ = (m * B) * A ^ i := by ring
        _ ≤ ((m + 1) * A) * B ^ i := Nat.mul_le_mul hclose (Nat.pow_le_pow_left hAB.le i)
        _ = _ := by ring
    by_cases hz : z < A * ((m + 1) * B ^ i)
    · have hlo : m * A ^ i ≤ z / A := (Nat.le_div_iff_mul_le hA).2 (by simpa [pow_succ, Nat.mul_assoc] using h₁)
      have hhi : z / A < (m + 1) * B ^ i := (Nat.div_lt_iff_lt_mul hA).2 (by simpa [Nat.mul_comm] using hz)
      exact expand_div hAs hA (lt_of_lt_of_le (by positivity) hlo) (ih _ hlo hhi)
    · have hlo : m * A ^ i ≤ z / B := (Nat.le_div_iff_mul_le hB).2 (by simpa [Nat.mul_comm] using hX.trans (Nat.le_of_not_gt hz))
      have hhi : z / B < (m + 1) * B ^ i := (Nat.div_lt_iff_lt_mul hB).2 (by simpa [pow_succ, Nat.mul_assoc] using h₂)
      exact expand_div hBs hB (lt_of_lt_of_le (by positivity) hlo) (ih _ hlo hhi)

private theorem missing_tail {m : ℕ} (hm : 0 < m) (hm' : missing m) :
    ∃ t : ℕ, ∀ x ≥ t, missing x := by
  obtain ⟨A, B, hAs, hBs, hA, hAB, hclose⟩ := smooth_close m hm
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hr : (1 : ℝ) < (B : ℝ) / A := by
    rw [lt_div_iff₀ hAr, one_mul]
    exact_mod_cast hAB
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 : ℝ) hr
  rw [div_pow, lt_div_iff₀ (pow_pos hAr _)] at hk
  have hk' : 2 * A ^ k ≤ B ^ k := by exact_mod_cast hk.le
  let t := m * A ^ k
  have ht : 0 < t := Nat.mul_pos hm (pow_pos hA _)
  have hspan : 2 * t ≤ (m + 1) * B ^ k := by
    calc
      _ = m * (2 * A ^ k) := by dsimp [t]; ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _) hk'
  refine ⟨t, fun x => ?_⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hl : x < 2 * t
    · exact missing_intervals hm hm' hA hAB hclose (expand_smooth hAs) (expand_smooth hBs) k _ hx (hl.trans_le hspan)
    · have hx' : t ≤ x / 2 := by omega
      have hprev := ih (x / 2) (by omega) hx'
      exact missing_children₂ hprev (ht.trans_le hx') (by omega) (by omega)

private theorem covers (m : ℕ) : ∃ n : ℕ, a n = m := by
  by_contra h
  have hm : missing (m + 1) := by
    rintro ⟨n, hn⟩
    apply h
    exact ⟨n, by simp only [position] at hn; omega⟩
  obtain ⟨t, ht⟩ := missing_tail (by omega) hm
  obtain ⟨y, hy, hty⟩ := (Set.infinite_range_of_injective position_injective).exists_gt t
  exact ht y hty.le hy

end OMA.P_oeis_a359005

theorem OMA.solution : type_of% @OMA.S_oeis_a359005.main := by
  exact OMA.P_oeis_a359005.covers
