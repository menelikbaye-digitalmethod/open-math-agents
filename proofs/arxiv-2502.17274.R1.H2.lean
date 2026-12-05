import OMAReductions.R_arxiv_2502_17274_R1

-- Step arxiv-2502.17274.R1.H2: hypothesis H2 of reduction arxiv-2502.17274.R1
-- Credit: @apullin

open Polynomial

namespace H2Proof

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

-- Adding the index to the valuation gives the coefficient height after X ↦ 2X.
private def height (p : Polynomial ℚ) (i : ℕ) : ℤ :=
  padicValRat 2 (p.coeff i) + i

private def termWeight (s : ℚ) (i : ℕ) (a : ℚ) : ℚ :=
  ((padicValRat 2 a + (i : ℤ) : ℤ) : ℚ) - s * i

private def weight (s : ℚ) (p : Polynomial ℚ) (i : ℕ) : ℚ :=
  termWeight s i (p.coeff i)

private lemma weight_eq (s : ℚ) (p : Polynomial ℚ) (i : ℕ) :
    weight s p i = (height p i : ℚ) - s * i := rfl

private def MinAt (s : ℚ) (p : Polynomial ℚ) (i : ℕ) : Prop :=
  p.coeff i ≠ 0 ∧ ∀ k, p.coeff k ≠ 0 → weight s p i ≤ weight s p k

private def Endpoints (s : ℚ) (p : Polynomial ℚ) (i j : ℕ) : Prop :=
  MinAt s p i ∧ MinAt s p j ∧ ∀ k, MinAt s p k → i ≤ k ∧ k ≤ j

private lemma minAt_exists (s : ℚ) {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ i, MinAt s p i := by
  obtain ⟨i, hi, h⟩ := p.support.exists_min_image (weight s p)
    (support_nonempty.mpr hp)
  exact ⟨i, mem_support_iff.mp hi, fun k hk => h k (mem_support_iff.mpr hk)⟩

private lemma endpoints_exists (s : ℚ) {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ i j, Endpoints s p i j := by
  classical
  let S := p.support.filter (MinAt s p)
  have hm (k : ℕ) : k ∈ S ↔ MinAt s p k := by
    simp only [S, Finset.mem_filter, mem_support_iff]
    exact ⟨And.right, fun hk => ⟨hk.1, hk⟩⟩
  obtain ⟨i, hi⟩ := minAt_exists s hp
  have hs : S.Nonempty := ⟨i, (hm i).mpr hi⟩
  refine ⟨S.min' hs, S.max' hs, (hm _).mp (S.min'_mem hs), (hm _).mp (S.max'_mem hs), ?_⟩
  exact fun k hk => ⟨S.min'_le k ((hm k).mpr hk), S.le_max' k ((hm k).mpr hk)⟩

private lemma valuation_sum {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    {P : ℤ → Prop} (hmono : Monotone P)
    (h : ∀ i ∈ S, f i ≠ 0 → P (padicValRat 2 (f i)))
    (hs : ∑ i ∈ S, f i ≠ 0) : P (padicValRat 2 (∑ i ∈ S, f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hs
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha] at hs ⊢
    have hS (i : ι) (hi : i ∈ S) := h i (Finset.mem_insert_of_mem hi)
    by_cases h₁ : f a = 0
    · rw [h₁, zero_add] at hs ⊢
      exact ih hS hs
    have ha' := h a (Finset.mem_insert_self a S) h₁
    by_cases h₂ : (∑ i ∈ S, f i) = 0
    · simpa only [h₂, add_zero] using ha'
    have hS' := ih hS h₂
    apply hmono (padicValRat.min_le_padicValRat_add hs)
    rcases le_total (padicValRat 2 (f a)) (padicValRat 2 (∑ i ∈ S, f i)) with hle | hle
    · simpa only [min_eq_left hle] using ha'
    · simpa only [min_eq_right hle] using hS'

private lemma valuation_sum_unique {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℚ) {a : ι} (ha : a ∈ S) (hₐ : f a ≠ 0)
    (h : ∀ i ∈ S, i ≠ a → f i ≠ 0 → padicValRat 2 (f a) < padicValRat 2 (f i)) :
    (∑ i ∈ S, f i) ≠ 0 ∧ padicValRat 2 (∑ i ∈ S, f i) = padicValRat 2 (f a) := by
  rw [← Finset.add_sum_erase S f ha]
  let r := ∑ i ∈ S.erase a, f i
  change f a + r ≠ 0 ∧ padicValRat 2 (f a + r) = padicValRat 2 (f a)
  by_cases hr : r = 0
  · simpa [hr] using hₐ
  have hlt : padicValRat 2 (f a) < padicValRat 2 r :=
    valuation_sum (S.erase a) f (fun _ _ hle hlt => lt_of_lt_of_le hlt hle)
      (fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)) hr
  have hne : f a + r ≠ 0 := by
    intro he
    have he' : f a = -r := eq_neg_of_add_eq_zero_left he
    rw [he', padicValRat.neg] at hlt
    exact (lt_irrefl _ hlt)
  exact ⟨hne, padicValRat.add_eq_of_lt hne hₐ hr hlt⟩

private lemma termWeight_sum {ι : Type*} (S : Finset ι) (f : ι → ℚ)
    (s : ℚ) (k : ℕ) {P : ℚ → Prop} (hmono : Monotone P)
    (h : ∀ i ∈ S, f i ≠ 0 → P (termWeight s k (f i)))
    (hs : ∑ i ∈ S, f i ≠ 0) : P (termWeight s k (∑ i ∈ S, f i)) :=
  valuation_sum S f (P := fun v => P (((v + (k : ℤ) : ℤ) : ℚ) - s * k))
    (fun _ _ hle => hmono (by gcongr)) h hs

private lemma termWeight_lt_iff (s : ℚ) (k : ℕ) {a b : ℚ} :
    termWeight s k a < termWeight s k b ↔ padicValRat 2 a < padicValRat 2 b := by
  simp [termWeight]

private lemma termWeight_coeff_mul {s : ℚ} {p q : Polynomial ℚ} {a b : ℕ}
    (hp : p.coeff a ≠ 0) (hq : q.coeff b ≠ 0) :
    termWeight s (a + b) (p.coeff a * q.coeff b) = weight s p a + weight s q b := by
  simp only [termWeight, weight, padicValRat.mul hp hq]
  push_cast
  ring

-- The least and greatest indices minimizing the weight add under multiplication.
-- At each extremal sum there is a unique term of least valuation.
private lemma endpoints_mul {s : ℚ} {p q : Polynomial ℚ} {i j a b : ℕ}
    (hp : Endpoints s p i j) (hq : Endpoints s q a b) :
    Endpoints s (p * q) (i + a) (j + b) := by
  let F (x : ℕ × ℕ) := p.coeff x.1 * q.coeff x.2
  let L := weight s p i + weight s q a
  have term_ge (k : ℕ) (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal k) (hfx : F x ≠ 0) :
      L ≤ termWeight s k (F x) := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, termWeight_coeff_mul
      (left_ne_zero_of_mul hfx) (right_ne_zero_of_mul hfx)]
    exact add_le_add (hp.1.2 _ (left_ne_zero_of_mul hfx)) (hq.1.2 _ (right_ne_zero_of_mul hfx))
  have tied (k : ℕ) (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal k) (hfx : F x ≠ 0)
      (he : termWeight s k (F x) = L) : MinAt s p x.1 ∧ MinAt s q x.2 := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, termWeight_coeff_mul
      (left_ne_zero_of_mul hfx) (right_ne_zero_of_mul hfx)] at he
    have hp' := hp.1.2 _ (left_ne_zero_of_mul hfx)
    have hq' := hq.1.2 _ (right_ne_zero_of_mul hfx)
    have ep : weight s p x.1 = weight s p i := by dsimp [L] at he; linarith
    have eq : weight s q x.2 = weight s q a := by dsimp [L] at he; linarith
    exact ⟨⟨left_ne_zero_of_mul hfx, by rw [ep]; exact hp.1.2⟩,
      ⟨right_ne_zero_of_mul hfx, by rw [eq]; exact hq.1.2⟩⟩
  have exclusive (k : ℕ) (x : ℕ × ℕ) (hx : x ∈ Finset.HasAntidiagonal.antidiagonal k)
      (hfx : F x ≠ 0) (h : ¬ (MinAt s p x.1 ∧ MinAt s q x.2)) :
      L < termWeight s k (F x) :=
    lt_of_le_of_ne (term_ge k x hx hfx) fun he => h (tied k x hx hfx he.symm)
  have lower (k : ℕ) (hk : (p * q).coeff k ≠ 0) : L ≤ weight s (p * q) k := by
    rw [coeff_mul] at hk
    rw [weight, coeff_mul]
    exact termWeight_sum _ F s k (fun _ _ hab h => h.trans hab) (term_ge k) hk
  have extremal (c d : ℕ) (hc : MinAt s p c) (hd : MinAt s q d)
      (hu : ∀ x y, x + y = c + d → MinAt s p x → MinAt s q y → (x, y) = (c, d)) :
      weight s (p * q) (c + d) = L ∧ MinAt s (p * q) (c + d) := by
    have hc' : weight s p c = weight s p i := le_antisymm (hc.2 _ hp.1.1) (hp.1.2 _ hc.1)
    have hd' : weight s q d = weight s q a := le_antisymm (hd.2 _ hq.1.1) (hq.1.2 _ hd.1)
    have he : termWeight s (c + d) (F (c,d)) = L := by
      rw [termWeight_coeff_mul hc.1 hd.1, hc', hd']
    obtain ⟨h₁, h₂⟩ := valuation_sum_unique (Finset.HasAntidiagonal.antidiagonal (c + d)) F
      (a := (c,d)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) (mul_ne_zero hc.1 hd.1)
      (fun x hx hne hfx => (termWeight_lt_iff s (c + d)).mp (he ▸
        exclusive _ x hx hfx fun h => hne (hu _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hx) h.1 h.2)))
    have hw : weight s (p * q) (c + d) = L := by
      rw [← he, weight, coeff_mul]
      change termWeight s (c + d) (∑ x ∈ Finset.HasAntidiagonal.antidiagonal (c + d), F x) =
        termWeight s (c + d) (F (c,d))
      simp only [termWeight, h₂]
    exact ⟨hw, by rw [MinAt, hw]; exact ⟨by rwa [coeff_mul], lower⟩⟩
  have lo := extremal i a hp.1 hq.1 (by
    intro x y h hx hy
    have := (hp.2.2 x hx).1
    have := (hq.2.2 y hy).1
    exact Prod.ext (by omega) (by omega))
  have hi := extremal j b hp.2.1 hq.2.1 (by
    intro x y h hx hy
    have := (hp.2.2 x hx).2
    have := (hq.2.2 y hy).2
    exact Prod.ext (by omega) (by omega))
  refine ⟨lo.2, hi.2, fun k hk => ?_⟩
  by_contra hbad
  have strict : L < weight s (p * q) k := by
    have hk' := hk.1
    rw [coeff_mul] at hk'
    rw [weight, coeff_mul]
    refine termWeight_sum _ F s k (fun _ _ hab h => h.trans_le hab) (fun x hx hfx => ?_) hk'
    apply exclusive k x hx hfx
    intro h
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h₁ := hp.2.2 _ h.1
    have h₂ := hq.2.2 _ h.2
    exact hbad ⟨by omega, by omega⟩
  exact (not_lt_of_ge (lo.1 ▸ hk.2 _ lo.2.1)) strict

-- Use the least slope from the constant coefficient to another coefficient.
private lemma tie_exists {p : Polynomial ℚ} (h₀ : p.coeff 0 ≠ 0) (hdeg : 0 < p.natDegree) :
    ∃ s : ℚ, ∃ i j, Endpoints s p i j ∧ i < j := by
  let S := p.support.erase 0
  have hs : S.Nonempty :=
    ⟨p.natDegree, Finset.mem_erase.mpr ⟨ne_of_gt hdeg, natDegree_mem_support_of_nonzero
      (by rintro rfl; simp at h₀)⟩⟩
  let F (k : ℕ) : ℚ := ((height p k : ℚ) - (height p 0 : ℚ)) / k
  obtain ⟨j, hj, hmin⟩ := S.exists_min_image F hs
  have hjpos : 0 < j := Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
  have hjne : p.coeff j ≠ 0 := mem_support_iff.mp (Finset.mem_of_mem_erase hj)
  have hzero : MinAt (F j) p 0 := by
    refine ⟨h₀, fun k hk => ?_⟩
    rcases eq_or_ne k 0 with rfl | hk₀
    · exact le_rfl
    have hkpos : (0 : ℚ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk₀
    have h := hmin k (Finset.mem_erase.mpr ⟨hk₀, mem_support_iff.mpr hk⟩)
    change F j ≤ ((height p k : ℚ) - (height p 0 : ℚ)) / k at h
    rw [le_div_iff₀ hkpos] at h
    simp only [weight_eq, Nat.cast_zero, mul_zero, sub_zero]
    linarith
  have hsame : weight (F j) p j = weight (F j) p 0 := by
    have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hjpos)
    simp only [weight_eq, Nat.cast_zero, mul_zero, sub_zero, F]
    field_simp
    ring
  have hjmin : MinAt (F j) p j := ⟨hjne, by rw [hsame]; exact hzero.2⟩
  obtain ⟨lo, hi, hends⟩ := endpoints_exists (F j) (p := p) (by rintro rfl; simp at h₀)
  refine ⟨F j, lo, hi, hends, ?_⟩
  have := (hends.2.2 0 hzero).1
  have := (hends.2.2 j hjmin).2
  omega

private def bitSum (k : ℕ) : ℕ := (Nat.digits 2 k).sum

private lemma bitSum_even (k : ℕ) : bitSum (2 * k) = bitSum k := by
  by_cases hk : k = 0
  · simp [hk]
  rw [bitSum, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega)]
  simp [bitSum]

private lemma bitSum_odd (k : ℕ) : bitSum (2 * k + 1) = bitSum k + 1 := by
  rw [bitSum, Nat.digits_eq_cons_digits_div (by decide : 1 < 2) (by omega)]
  have h₁ : (2 * k + 1) % 2 = 1 := by omega
  have h₂ : (2 * k + 1) / 2 = k := by omega
  rw [h₁, h₂]
  simp [bitSum, Nat.add_comm]

private lemma bitSum_pos {k : ℕ} (hk : 0 < k) : 0 < bitSum k := by
  change 0 < (Nat.digits 2 k).sum
  have hnil : Nat.digits 2 k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  exact List.sum_pos_iff_exists_pos_nat.mpr
    ⟨_, List.getLast_mem hnil, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 (by omega))⟩

@[simp] private lemma bitSum_zero : bitSum 0 = 0 := by simp [bitSum]

@[simp] private lemma bitSum_one : bitSum 1 = 1 := by simpa using bitSum_odd 0

private lemma bitSum_succ_le (k : ℕ) : bitSum (k + 1) ≤ bitSum k + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    set m := k / 2 with hm
    by_cases h : k % 2 = 0
    · have he : k = 2 * m := by omega
      rw [he, bitSum_odd, bitSum_even]
    · have ho : k = 2 * m + 1 := by omega
      have hs : k + 1 = 2 * (m + 1) := by omega
      rw [hs, ho, bitSum_even, bitSum_odd]
      have := ih m (by omega)
      omega

private def baseHeight (k : ℕ) : ℕ := if k = 0 then 1 else bitSum k

@[simp] private lemma baseHeight_zero : baseHeight 0 = 1 := by simp [baseHeight]

@[simp] private lemma baseHeight_one : baseHeight 1 = 1 := by simp [baseHeight]

@[simp] private lemma baseHeight_even (k : ℕ) : baseHeight (2 * k) = baseHeight k := by
  by_cases hk : k = 0
  · simp [hk]
  simp [baseHeight, hk, bitSum_even]

private lemma baseHeight_odd (k : ℕ) (hk : 0 < k) :
    baseHeight (2 * k + 1) = baseHeight k + 1 := by
  simp [baseHeight, Nat.ne_of_gt hk, bitSum_odd]

@[simp] private lemma baseHeight_two : baseHeight 2 = 1 := by
  simpa only [mul_one, baseHeight_one] using baseHeight_even 1

private lemma baseHeight_pos (k : ℕ) : 0 < baseHeight k := by
  by_cases hk : k = 0
  · simp [hk]
  simpa [baseHeight, hk] using bitSum_pos (Nat.pos_of_ne_zero hk)

private lemma baseHeight_succ_le (k : ℕ) : baseHeight (k + 1) ≤ baseHeight k + 1 := by
  by_cases hk : k = 0
  · simp [hk]
  simpa [baseHeight, hk] using bitSum_succ_le k

private lemma baseHeight_two_step_le (k : ℕ) : baseHeight (k + 2) ≤ baseHeight k + 1 := by
  set m := k / 2 with hm
  by_cases h : k % 2 = 0
  · have he : k = 2 * m := by omega
    have hs : k + 2 = 2 * (m + 1) := by omega
    rw [hs, he, baseHeight_even, baseHeight_even]
    exact baseHeight_succ_le m
  · by_cases hk : k = 1
    · subst k
      have h3 : baseHeight 3 = 2 := by simpa using baseHeight_odd 1 (by decide)
      simp [h3]
    have hp : 0 < m := by omega
    have ho : k = 2 * m + 1 := by omega
    have hs : k + 2 = 2 * (m + 1) + 1 := by omega
    rw [hs, ho, baseHeight_odd _ (by omega), baseHeight_odd _ hp]
    have := baseHeight_succ_le m
    omega

private def profile (s : ℚ) (k : ℕ) : ℚ := (baseHeight k : ℚ) - s * k

private lemma profile_double (s : ℚ) (k : ℕ) :
    profile s (2 * k) = profile (2 * s) k := by
  simp only [profile, baseHeight_even, Nat.cast_mul, Nat.cast_ofNat]
  ring

private lemma profile_succ_lt {s : ℚ} (hs : 1 < s) (k : ℕ) :
    profile s (k + 1) < profile s k := by
  have h : (baseHeight (k + 1) : ℚ) ≤ (baseHeight k : ℚ) + 1 := by
    exact_mod_cast baseHeight_succ_le k
  simp only [profile, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  linarith

private def PrefixMin (m : ℕ) (s : ℚ) (i : ℕ) : Prop :=
  i ≤ m ∧ ∀ k ≤ m, profile s i ≤ profile s k

-- For a slope below 1 the minimizing indices are even, so halve the
-- indices and double the slope. For slopes at least 1, compare the next two indices.
private lemma prefixMin_pair (m : ℕ) {s : ℚ} (hs : 0 < s) {i j : ℕ} (hij : i < j)
    (hi : PrefixMin m s i) (hj : PrefixMin m s j) :
    s * ((j : ℚ) - i) = 1 := by
  induction m using Nat.strong_induction_on generalizing s i j with
  | h m ih =>
    have him := hi.1
    have hjm := hj.1
    by_cases hge : 1 ≤ s
    · have q₁ := hi.2 (i + 1) (by omega)
      have h₁ : (baseHeight (i + 1) : ℚ) ≤ (baseHeight i : ℚ) + 1 := by
        exact_mod_cast baseHeight_succ_le i
      simp only [profile, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at q₁
      have hs₁ : s = 1 := by linarith
      have he : j = i + 1 := by
        by_contra hn
        have q₂ := hi.2 (i + 2) (by omega)
        have h₂ : (baseHeight (i + 2) : ℚ) ≤ (baseHeight i : ℚ) + 1 := by
          exact_mod_cast baseHeight_two_step_le i
        simp only [profile, Nat.cast_add, Nat.cast_ofNat, mul_add] at q₂
        linarith
      rw [he, hs₁]
      push_cast
      ring
    have hlt : s < 1 := lt_of_not_ge hge
    have h0 {k : ℕ} (hk : PrefixMin m s k) : k ≠ 0 := by
      rintro rfl
      have h := hk.2 1 (by omega)
      simp [profile] at h
      linarith
    have hm : 2 ≤ m := by have := h0 hi; omega
    have even {k : ℕ} (hk : PrefixMin m s k) : ∃ l, k = 2 * l := by
      have hk0 := h0 hk
      have hk1 : k ≠ 1 := by
        rintro rfl
        have h := hk.2 2 hm
        simp [profile] at h
        linarith
      by_cases he : k % 2 = 0
      · exact ⟨k / 2, by omega⟩
      let l := k / 2
      have hl : 0 < l := by dsimp [l]; omega
      have hk' : k = 2 * l + 1 := by dsimp [l]; omega
      have hkm := hk.1
      have q := hk.2 (2 * l) (by omega)
      rw [hk'] at q
      simp only [profile, baseHeight_odd l hl, baseHeight_even,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one] at q
      linarith
    have half {k : ℕ} (hk : PrefixMin m s (2 * k)) : PrefixMin (m / 2) (2 * s) k := by
      have hkm := hk.1
      refine ⟨by omega, fun l hl => ?_⟩
      simpa only [profile_double] using hk.2 (2 * l) (by omega)
    obtain ⟨a, rfl⟩ := even hi
    obtain ⟨b, rfl⟩ := even hj
    have h := ih (m / 2) (by omega) (s := 2 * s) (by positivity) (i := a) (j := b)
      (by omega) (half hi) (half hj)
    push_cast
    linarith [show s * (2 * (b : ℚ) - 2 * (a : ℚ)) = (2 * s) * ((b : ℚ) - a) by ring]

open OMA.S_arxiv_2502_17274

-- Work with the same coefficients over the rationals.
private noncomputable def rationalPart (n : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (n + 1), monomial (n - j) (((j : ℚ) + 1) ^ (n - j) / ((n - j).factorial : ℚ))

private noncomputable def rationalPolynomial (n : ℕ) : Polynomial ℚ :=
  rationalPart n + rationalPart (n - 1) - monomial n ((-1 : ℚ) ^ n / (n.factorial : ℚ))

private lemma rationalPolynomial_map {n : ℕ} (hn : 1 ≤ n) :
    (rationalPolynomial n).map (Rat.castHom ℂ) = negativeUnitPolynomial n := by
  have h : n - 1 + 1 = n := by omega
  simp [rationalPolynomial, rationalPart, negativeUnitPolynomial, scaledPower,
    Polynomial.map_sum, map_div₀, C_mul_X_pow_eq_monomial, h]

private lemma coeff_part (n k : ℕ) : (rationalPart n).coeff k =
    if k ≤ n then (((n - k : ℕ) : ℚ) + 1) ^ k / (k.factorial : ℚ) else 0 := by
  simp only [rationalPart, finsetSum_coeff, coeff_monomial]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single_of_mem (n - k) (Finset.mem_range.mpr (by omega))]
    · simp [show n - (n - k) = k by omega]
    · intro b hb hne
      rw [if_neg (by have := Finset.mem_range.mp hb; omega)]
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg (by omega)]

private lemma coeff_inside {n k : ℕ} (hk : k < n) :
    (rationalPolynomial n).coeff k =
      ((((n - k + 1) ^ k + (n - k) ^ k : ℕ) : ℚ) / (k.factorial : ℚ)) := by
  rw [rationalPolynomial, coeff_sub, coeff_add, coeff_part, coeff_part, coeff_monomial,
    if_pos (by omega : k ≤ n), if_pos (by omega : k ≤ n - 1), if_neg (by omega : n ≠ k)]
  have h : ((n - 1 - k : ℕ) : ℚ) + 1 = ((n - k : ℕ) : ℚ) := by
    exact_mod_cast (show n - 1 - k + 1 = n - k by omega)
  rw [h, ← add_div, sub_zero]
  push_cast
  rfl

private lemma coeff_inside_ne_zero {n k : ℕ} (hk : k < n) :
    (rationalPolynomial n).coeff k ≠ 0 := by
  rw [coeff_inside hk]
  positivity

private lemma coeff_const {n : ℕ} (hn : 1 ≤ n) :
    (rationalPolynomial n).coeff 0 = 2 := by
  rw [coeff_inside (by omega)]
  norm_num

private lemma coeff_top {n : ℕ} (hn : 1 ≤ n) :
    (rationalPolynomial n).coeff n = (1 - (-1 : ℚ) ^ n) / (n.factorial : ℚ) := by
  simp [rationalPolynomial, coeff_part, show ¬n ≤ n - 1 by omega, sub_div]

private lemma coeff_top_odd {n : ℕ} (hn : 1 ≤ n) (h : Odd n) :
    (rationalPolynomial n).coeff n = (2 : ℚ) / (n.factorial : ℚ) := by
  rw [coeff_top hn, h.neg_one_pow]
  norm_num

private lemma coeff_above {n k : ℕ} (hk : n < k) :
    (rationalPolynomial n).coeff k = 0 := by
  simp [rationalPolynomial, coeff_part, coeff_monomial, show ¬k ≤ n by omega,
    show ¬k ≤ n - 1 by omega, show n ≠ k by omega]

private lemma coeff_nonzero_cases {n k : ℕ} (hn : 1 ≤ n) :
    (rationalPolynomial n).coeff k ≠ 0 ↔ k < n ∨ (k = n ∧ Odd n) := by
  rcases lt_trichotomy k n with ht | rfl | ht
  · simp [ht, coeff_inside_ne_zero ht]
  · by_cases he : Even k
    · have ho : ¬ Odd k := fun ho => (Nat.not_even_iff_odd.mpr ho) he
      simp [coeff_top hn, he.neg_one_pow, ho]
    · have ho := Nat.not_even_iff_odd.mp he
      have h := coeff_top_odd hn ho
      rw [h]
      refine iff_of_true (by positivity) (by simp [ho])
  · simp [coeff_above ht, Nat.not_lt_of_ge ht.le, Nat.ne_of_gt ht]

private lemma numerator_not_dvd (a k : ℕ) (hk : 0 < k) : ¬ 2 ∣ (a + 1) ^ k + a ^ k := by
  have power_mod (b : ℕ) : b ^ k % 2 = b % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one b with h | h
    · rw [h, zero_pow (by omega)]; rfl
    · rw [h, one_pow]; rfl
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, power_mod, power_mod]
  omega

private lemma factorial_height (k : ℕ) : (padicValNat 2 k.factorial : ℤ) + (bitSum k : ℤ) = k := by
  have h : padicValNat 2 k.factorial = k - bitSum k := by
    simpa [bitSum] using (sub_one_mul_padicValNat_factorial (p := 2) k)
  have hsum : bitSum k ≤ k := Nat.digit_sum_le 2 k
  omega

private lemma height_of_div {p : Polynomial ℚ} {k c : ℕ} (hc : c ≠ 0)
    (hp : p.coeff k = (c : ℚ) / (k.factorial : ℚ)) :
    height p k = (padicValNat 2 c : ℤ) + (bitSum k : ℤ) := by
  rw [height, hp, padicValRat.div (by exact_mod_cast hc) (by positivity),
    padicValRat.of_nat, padicValRat.of_nat]
  have h := factorial_height k
  omega

private lemma height_const {n : ℕ} (hn : 1 ≤ n) : height (rationalPolynomial n) 0 = 1 := by
  rw [height, coeff_const hn, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    padicValRat.of_nat, padicValNat_self]
  norm_num

private lemma height_inside {n k : ℕ} (hk : k < n) :
    height (rationalPolynomial n) k = (baseHeight k : ℤ) := by
  by_cases h : k = 0
  · subst k
    simp [height_const (by omega : 1 ≤ n)]
  rw [height_of_div (by positivity) (coeff_inside hk), baseHeight, if_neg h,
    padicValNat.eq_zero_of_not_dvd (numerator_not_dvd _ _ (by omega))]
  simp

private lemma height_top_odd {n : ℕ} (hn : 1 ≤ n) (h : Odd n) :
    height (rationalPolynomial n) n = (bitSum n : ℤ) + 1 := by
  have hc : (rationalPolynomial n).coeff n = ((2 : ℕ) : ℚ) / (n.factorial : ℚ) := by
    simpa using coeff_top_odd hn h
  rw [height_of_div (by decide) hc, padicValNat_self]
  omega

private lemma height_ge_base {n k : ℕ} (hn : 1 ≤ n) (hk : (rationalPolynomial n).coeff k ≠ 0) :
    (baseHeight k : ℤ) ≤ height (rationalPolynomial n) k := by
  rcases (coeff_nonzero_cases hn).mp hk with hi | ⟨he, ho⟩
  · rw [height_inside hi]
  · subst k
    rw [height_top_odd hn ho, baseHeight, if_neg (by omega : n ≠ 0)]
    omega

private lemma weight_inside {n k : ℕ} (hk : k < n) (s : ℚ) :
    weight s (rationalPolynomial n) k = profile s k := by
  simp [weight_eq, height_inside hk, profile]

private lemma minAt_prefix {n k : ℕ} {s : ℚ} (h : MinAt s (rationalPolynomial n) k) (hk : k < n) :
    PrefixMin (n - 1) s k := by
  refine ⟨by omega, fun j hj => ?_⟩
  have hlt : j < n := by omega
  rw [← weight_inside hk s, ← weight_inside hlt s]
  exact h.2 _ (coeff_inside_ne_zero hlt)

private lemma no_negative_pair {n i j : ℕ} {s : ℚ} (hn : 1 ≤ n) (hs : s < 0)
    (hij : i < j) (hj : MinAt s (rationalPolynomial n) j) : False := by
  have hjpos : (0 : ℚ) < j := by exact_mod_cast (show 0 < j by omega)
  have hv := height_ge_base hn hj.1
  have hb := baseHeight_pos j
  have h₁ : (1 : ℚ) ≤ (height (rationalPolynomial n) j : ℚ) := by
    exact_mod_cast (show (1 : ℤ) ≤ height (rationalPolynomial n) j by omega)
  have h := hj.2 0 (coeff_inside_ne_zero (by omega))
  simp only [weight_eq, height_const hn, Nat.cast_zero, mul_zero, sub_zero, Int.cast_one] at h
  linarith [mul_neg_of_neg_of_pos hs hjpos]

private lemma bitSum_odd_step {k : ℕ} (hk : Odd k) (h₂ : 2 ≤ k) :
    bitSum k = baseHeight (k - 1) + 1 := by
  obtain ⟨m, hm⟩ := hk
  have h₁ : k = 2 * m + 1 := by omega
  have h₀ : k - 1 = 2 * m := by omega
  calc
    bitSum k = bitSum m + 1 := by rw [h₁, bitSum_odd]
    _ = baseHeight (k - 1) + 1 := by
      rw [h₀, baseHeight_even]
      simp [baseHeight, show m ≠ 0 by omega]

private lemma positive_pair {n i j : ℕ} {s : ℚ} (hn : 2 ≤ n) (hs : 0 < s)
    (hi : MinAt s (rationalPolynomial n) i) (hj : MinAt s (rationalPolynomial n) j) (hij : i < j) :
    s * ((j : ℚ) - i) = 1 ∨ j = i + 1 := by
  rcases (coeff_nonzero_cases (by omega : 1 ≤ n)).mp hj.1 with hlt | ⟨he, ho⟩
  · exact Or.inl (prefixMin_pair (n - 1) hs hij (minAt_prefix hi (hij.trans hlt)) (minAt_prefix hj hlt))
  subst j
  have hm : n - 1 < n := by omega
  have h := hj.2 (n - 1) (coeff_inside_ne_zero hm)
  rw [weight_inside hm s, weight_eq, height_top_odd (by omega) ho, bitSum_odd_step ho hn] at h
  have hnq : (n : ℚ) = ((n - 1 : ℕ) : ℚ) + 1 := by
    exact_mod_cast (show n = n - 1 + 1 by omega)
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one, profile] at h
  conv at h => lhs; rw [hnq]
  have hs' : 1 < s := by linarith
  have hip := minAt_prefix hi hij
  refine Or.inr (by_contra fun he => ?_)
  have hc := hip.2 (i + 1) (by omega)
  exact (not_lt_of_ge hc) (profile_succ_lt hs' i)

private lemma height_derivative {p : Polynomial ℚ} {k : ℕ} (h : (derivative p).coeff k ≠ 0) :
    height (derivative p) k = height p (k + 1) + (padicValNat 2 (k + 1) : ℤ) - 1 := by
  rw [coeff_derivative] at h
  rw [height, coeff_derivative, show ((k : ℚ) + 1) = ((k + 1 : ℕ) : ℚ) by push_cast; rfl,
    padicValRat.mul (left_ne_zero_of_mul h) (by positivity), padicValRat.of_nat, height]
  push_cast
  ring

private lemma derivative_const_ne_zero {n : ℕ} (hn : 2 ≤ n) :
    (rationalPolynomial n).derivative.coeff 0 ≠ 0 := by
  simpa [coeff_derivative] using coeff_inside_ne_zero (show 1 < n by omega)

-- At slope zero only the constant term of the derivative minimizes the weight.
private lemma derivative_min_zero {n k : ℕ} (hn : 2 ≤ n)
    (hk : MinAt 0 (rationalPolynomial n).derivative k) : k = 0 := by
  have ha := derivative_const_ne_zero hn
  have h₀ : height (rationalPolynomial n).derivative 0 = 0 := by
    rw [height_derivative ha, height_inside (show 0 + 1 < n by omega)]
    simp
  by_contra hne
  have hc : (rationalPolynomial n).coeff (k + 1) ≠ 0 := by
    have h := hk.1
    rw [coeff_derivative] at h
    exact left_ne_zero_of_mul h
  have hb := height_ge_base (by omega) hc
  have hpos : (0 : ℤ) < height (rationalPolynomial n).derivative k := by
    rw [height_derivative hk.1]
    by_cases he : Even (k + 1)
    · have hv : 0 < padicValNat 2 (k + 1) := Nat.pos_of_ne_zero
        ((dvd_iff_padicValNat_ne_zero (by omega)).mp (even_iff_two_dvd.mp he))
      have hp := baseHeight_pos (k + 1)
      omega
    · have ho := Nat.not_even_iff_odd.mp he
      have hp := baseHeight_pos (k + 1 - 1)
      have hw := bitSum_odd_step ho (by omega : 2 ≤ k + 1)
      have hg : baseHeight (k + 1) = bitSum (k + 1) := by simp [baseHeight]
      rw [← hg] at hw
      omega
  have h := hk.2 0 ha
  simp [weight_eq, h₀] at h
  omega

private lemma rational_squarefree {n : ℕ} (hn : 2 ≤ n) : Squarefree (rationalPolynomial n) := by
  intro d hd
  obtain ⟨g, hg⟩ := hd
  have hp0 : (rationalPolynomial n).coeff 0 ≠ 0 := coeff_inside_ne_zero (by omega)
  have hd0 : d.coeff 0 ≠ 0 := by
    intro h
    apply hp0
    rw [hg, mul_coeff_zero, mul_coeff_zero, h, zero_mul, zero_mul]
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [hg, mul_zero] at hp0
    exact hp0 (coeff_zero 0)
  by_contra hunit
  have hddeg : 0 < d.natDegree := by
    by_contra! h
    have hzero : d.natDegree = 0 := by omega
    apply hunit
    rw [eq_C_of_natDegree_eq_zero hzero]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd0)
  obtain ⟨s, i, j, he, hlt⟩ := tie_exists hd0 hddeg
  obtain ⟨a, b, hge⟩ := endpoints_exists s hg0
  have hab := (hge.2.2 a hge.1).2
  have hpe := endpoints_mul (endpoints_mul he he) hge
  rw [← hg] at hpe
  have hgap : i + i + a < j + j + b := by omega
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · exact no_negative_pair (by omega) hs hgap hpe.2.1
  · have hdiv : d ∣ (rationalPolynomial n).derivative := by
      refine ⟨d.derivative * g + d.derivative * g + d * g.derivative, ?_⟩
      rw [hg]
      simp only [derivative_mul]
      ring
    obtain ⟨v, hv⟩ := hdiv
    have hv0 : v ≠ 0 := by
      intro hz
      have hcoeff := derivative_const_ne_zero hn
      rw [hv, hz, mul_zero] at hcoeff
      exact hcoeff (coeff_zero 0)
    obtain ⟨c, e, hve⟩ := endpoints_exists 0 hv0
    have hde := endpoints_mul he hve
    rw [← hv] at hde
    have hz := derivative_min_zero hn hde.2.1
    omega
  -- A positive slope tie in the factor has a positive integral height jump.
  -- Squaring it forces both the index gap and the height jump to be at least 2.
  · have hwe : weight s d j = weight s d i :=
      le_antisymm (he.2.1.2 _ he.1.1) (he.1.2 _ he.2.1.1)
    have heq : ((height d j - height d i : ℤ) : ℚ) = s * ((j : ℚ) - i) := by
      simp only [weight_eq] at hwe
      push_cast
      linarith [show s * ((j : ℚ) - i) = s * j - s * i by ring]
    have hpos : (0 : ℚ) < s * ((j : ℚ) - i) :=
      mul_pos hs (sub_pos.mpr (by exact_mod_cast hlt))
    have hp : 0 < height d j - height d i := by
      rw [← heq] at hpos
      exact_mod_cast hpos
    have hone : (1 : ℚ) ≤ s * ((j : ℚ) - i) := by
      rw [← heq]
      exact_mod_cast (show 1 ≤ height d j - height d i by omega)
    rcases positive_pair hn hs hpe.1 hpe.2.1 hgap with h | h
    · have hnonneg : 0 ≤ s * ((b : ℚ) - a) :=
        mul_nonneg hs.le (sub_nonneg.mpr (by exact_mod_cast hab))
      push_cast at h
      linarith [show s * (((j : ℚ) + j + b) - ((i : ℚ) + i + a)) =
        2 * (s * ((j : ℚ) - i)) + s * ((b : ℚ) - a) by ring]
    · omega

private lemma derivative_at_order_one : (negativeUnitPolynomial 1).derivative = 2 := by
  have h : negativeUnitPolynomial 1 = 2 + 2 * X := by
    simp [negativeUnitPolynomial, scaledPower, Finset.sum_range_succ]
    ring
  rw [h]
  norm_num [derivative_mul]

end H2Proof

theorem OMA.solution : OMA.R_arxiv_2502_17274_R1.H2 := by
  intro n hn z hz
  by_cases h : n = 1
  · subst n
    rw [H2Proof.derivative_at_order_one]
    norm_num
  have hq : (H2Proof.rationalPolynomial n).Separable :=
    PerfectField.separable_iff_squarefree.mpr (H2Proof.rational_squarefree (by omega))
  have hp : (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).Separable := by
    rw [← H2Proof.rationalPolynomial_map hn]
    exact hq.map
  have hroot : (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).eval₂ (RingHom.id ℂ) z = 0 := by
    simpa only [eval₂_id, IsRoot] using hz
  simpa only [eval₂_id] using hp.eval₂_derivative_ne_zero (RingHom.id ℂ) hroot
