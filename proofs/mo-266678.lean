import OMAStatements.S_mo_266678

/-!
Elementary proof that the dominant and finitistic indices coincide in ENat: the step
iteration decomposes into interleaved orbits of the monotone endpoint map f, whose
unique-preimage and interval-residue invariants allow evaluating both sides explicitly
in terms of the first hits of residue 0 and residue n - 1 from s + a.
-/

namespace MO266678Proof

open Function

abbrev f (n a s : ℕ) (x : ℤ) : ℤ := OMA.S_mo_266678.endpoint n a s x

abbrev st (n a s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := OMA.S_mo_266678.step n a s p

def pre (n a s : ℕ) (y : ℤ) : ℤ :=
  if (y - (a : ℤ)) % (n : ℤ) < (s : ℤ) then y - (a : ℤ) else y - (a : ℤ) - 1

section Section1

lemma neg_one_emod (n : ℕ) (hn : 2 ≤ n) : (-1 : ℤ) % (n : ℤ) = (n : ℤ) - 1 := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have h1 : (-1 : ℤ) = (n : ℤ) - 1 + (-1 : ℤ) * (n : ℤ) := by ring
  rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]

lemma sub_one_emod_eq {n : ℕ} (hn : 2 ≤ n) {x : ℤ} (hx : x % (n : ℤ) = 0) :
    (x - 1) % (n : ℤ) = (n : ℤ) - 1 := by
  rw [sub_eq_add_neg, Int.add_emod, hx, zero_add, neg_one_emod n hn,
    Int.emod_eq_of_lt (by omega) (by omega)]

lemma f_ge_add_a (n a s : ℕ) (x : ℤ) : x + (a : ℤ) ≤ f n a s x := by
  unfold f OMA.S_mo_266678.endpoint
  split_ifs <;> omega

lemma f_succ_le (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (x : ℤ) :
    f n a s x ≤ f n a s (x + 1) := by
  unfold f OMA.S_mo_266678.endpoint
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hmod_nonneg : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn0.ne'
  have hmod_lt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  have hadd : (x + 1) % (n : ℤ) = if x % (n : ℤ) + 1 = (n : ℤ) then 0 else x % (n : ℤ) + 1 := by
    rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))]
    split_ifs with h
    · rw [h, Int.emod_self]
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hadd]
  split_ifs <;> omega

lemma f_succ_lt (n a s : ℕ) (hn : 2 ≤ n) {x : ℤ} (hx : x % (n : ℤ) ≠ (n : ℤ) - 1) :
    f n a s x < f n a s (x + 1) := by
  unfold f OMA.S_mo_266678.endpoint
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hmod_nonneg : 0 ≤ x % (n : ℤ) := Int.emod_nonneg x hn0.ne'
  have hmod_lt : x % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos x hn0
  have hadd : (x + 1) % (n : ℤ) = x % (n : ℤ) + 1 := by
    rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hadd]
  split_ifs <;> omega

lemma f_mono (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s)
    {x y : ℤ} (hxy : x ≤ y) : f n a s x ≤ f n a s y := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have hy : y = x + (k : ℤ) := by omega
  subst hy
  clear hxy hk
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : f n a s (x + (k : ℤ)) ≤ f n a s (x + (k : ℤ) + 1) :=
      f_succ_le n a s hn hs1 (x + k)
    have h2 : x + ((k + 1 : ℕ) : ℤ) = x + (k : ℤ) + 1 := by push_cast; ring
    rw [h2]
    exact ih.trans h1

lemma f_iter_mono (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s)
    (k : ℕ) {x y : ℤ} (hxy : x ≤ y) :
    (f n a s)^[k] x ≤ (f n a s)^[k] y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact f_mono n a s hn hs1 ih

lemma f_eq_iff (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {x y : ℤ} (hxy : x < y) :
    f n a s x = f n a s y ↔ y = x + 1 ∧ y % (n : ℤ) = 0 := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  constructor
  · intro heq
    have hx1_le : x + 1 ≤ y := by omega
    have hle1 : f n a s x ≤ f n a s (x + 1) := f_succ_le n a s hn hs1 x
    have hle2 : f n a s (x + 1) ≤ f n a s y := f_mono n a s hn hs1 hx1_le
    have heq1 : f n a s x = f n a s (x + 1) := by omega
    have hxn1 : x % (n : ℤ) = (n : ℤ) - 1 := by
      by_contra hne
      exact (f_succ_lt n a s hn hne).ne heq1
    have hx1_mod : (x + 1) % (n : ℤ) = 0 := by
      rw [Int.add_emod, hxn1, Int.emod_eq_of_lt (by omega) (by omega : (1 : ℤ) < (n : ℤ))]
      have hsum : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
      rw [hsum, Int.emod_self]
    have hlt2 : ¬ x + 2 ≤ y := by
      intro h2
      have hne1 : (x + 1) % (n : ℤ) ≠ (n : ℤ) - 1 := by omega
      have hlt : f n a s (x + 1) < f n a s (x + 2) := by
        rw [show x + 2 = (x + 1) + 1 by ring]
        exact f_succ_lt n a s hn hne1
      have hle3 : f n a s (x + 2) ≤ f n a s y := f_mono n a s hn hs1 h2
      omega
    have hy : y = x + 1 := by omega
    exact ⟨hy, hy ▸ hx1_mod⟩
  · rintro ⟨rfl, hy0⟩
    have hxn1 : x % (n : ℤ) = (n : ℤ) - 1 := by
      have hm := Int.emod_nonneg x hn0.ne'
      have hlt := Int.emod_lt_of_pos x hn0
      have hadd : (x + 1) % (n : ℤ) = if x % (n : ℤ) + 1 = (n : ℤ) then 0 else x % (n : ℤ) + 1 := by
        rw [Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))]
        split_ifs with h
        · rw [h, Int.emod_self]
        · exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hy0] at hadd
      split_ifs at hadd with h <;> omega
    unfold f OMA.S_mo_266678.endpoint
    rw [hy0, hxn1]
    split_ifs <;> omega

lemma f_congr_mod {n a s : ℕ} {x y : ℤ} (h : x % (n : ℤ) = y % (n : ℤ)) :
    f n a s x % (n : ℤ) = f n a s y % (n : ℤ) := by
  unfold f OMA.S_mo_266678.endpoint
  rw [h]
  split_ifs
  · simp only [add_zero]
    rw [Int.add_emod x (a : ℤ), Int.add_emod y (a : ℤ), h]
  · rw [add_assoc, add_assoc, Int.add_emod x, Int.add_emod y, h]

lemma f_iter_congr_mod {n a s : ℕ} (k : ℕ) {x y : ℤ} (h : x % (n : ℤ) = y % (n : ℤ)) :
    ((f n a s)^[k] x) % (n : ℤ) = ((f n a s)^[k] y) % (n : ℤ) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [iterate_succ_apply']
    exact f_congr_mod ih

lemma f_mod_ne (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1) (x : ℤ) :
    f n a s x % (n : ℤ) ≠ ((s : ℤ) + (a : ℤ)) % (n : ℤ) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hm := Int.emod_nonneg x hn0.ne'
  have hlt := Int.emod_lt_of_pos x hn0
  unfold f OMA.S_mo_266678.endpoint
  intro heq
  split_ifs at heq with hs
  · rw [add_zero] at heq
    have hsub : (x + (a : ℤ) - ((s : ℤ) + (a : ℤ))) % (n : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    have hdiff : (x - (s : ℤ)) % (n : ℤ) = 0 := by
      simpa [show x + (a : ℤ) - ((s : ℤ) + (a : ℤ)) = x - (s : ℤ) by ring] using hsub
    have hxm : x % (n : ℤ) = (s : ℤ) % (n : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiff
    rw [Int.emod_eq_of_lt (by omega) (by omega : (s : ℤ) < (n : ℤ))] at hxm
    omega
  · have hsub : (x + (a : ℤ) + 1 - ((s : ℤ) + (a : ℤ))) % (n : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
    have hdiff : (x + 1 - (s : ℤ)) % (n : ℤ) = 0 := by
      simpa [show x + (a : ℤ) + 1 - ((s : ℤ) + (a : ℤ)) = x + 1 - (s : ℤ) by ring] using hsub
    have hxm : (x + 1) % (n : ℤ) = (s : ℤ) % (n : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiff
    rw [Int.emod_eq_of_lt (by omega) (by omega : (s : ℤ) < (n : ℤ)),
      Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))] at hxm
    have hadd : (x % (n : ℤ) + 1) % (n : ℤ) =
        if x % (n : ℤ) + 1 = (n : ℤ) then 0 else x % (n : ℤ) + 1 := by
      split_ifs with h
      · rw [h, Int.emod_self]
      · exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hadd] at hxm
    split_ifs at hxm <;> omega

lemma f_mod_eq_iff (n a s : ℕ) (hn : 2 ≤ n) (_hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {u v : ℤ} (hne : u % (n : ℤ) ≠ v % (n : ℤ))
    (heq : f n a s u % (n : ℤ) = f n a s v % (n : ℤ)) :
    (u % (n : ℤ) = 0 ∧ v % (n : ℤ) = (n : ℤ) - 1) ∨
      (u % (n : ℤ) = (n : ℤ) - 1 ∧ v % (n : ℤ) = 0) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hu0 := Int.emod_nonneg u hn0.ne'
  have hul := Int.emod_lt_of_pos u hn0
  have hv0 := Int.emod_nonneg v hn0.ne'
  have hvl := Int.emod_lt_of_pos v hn0
  unfold f OMA.S_mo_266678.endpoint at heq
  have hsub : (u + (a : ℤ) + (if u % (n : ℤ) < (s : ℤ) then 0 else 1) -
      (v + (a : ℤ) + (if v % (n : ℤ) < (s : ℤ) then 0 else 1))) % (n : ℤ) = 0 :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq
  have hdiff : ((u + (if u % (n : ℤ) < (s : ℤ) then 0 else 1)) -
      (v + (if v % (n : ℤ) < (s : ℤ) then 0 else 1))) % (n : ℤ) = 0 := by
    convert hsub using 2
    ring
  have hmod2 : (u + (if u % (n : ℤ) < (s : ℤ) then 0 else 1)) % (n : ℤ) =
      (v + (if v % (n : ℤ) < (s : ℤ) then 0 else 1)) % (n : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiff
  rw [Int.add_emod u, Int.add_emod v] at hmod2
  have hsimp : ∀ w : ℤ, 0 ≤ w % (n : ℤ) → w % (n : ℤ) < (n : ℤ) →
      (w % (n : ℤ) + (if w % (n : ℤ) < (s : ℤ) then 0 else 1) % (n : ℤ)) % (n : ℤ) =
        if w % (n : ℤ) = (n : ℤ) - 1 then 0
        else w % (n : ℤ) + (if w % (n : ℤ) < (s : ℤ) then 0 else 1) := by
    intro w hw0 hwl
    by_cases hw1 : w % (n : ℤ) = (n : ℤ) - 1 <;> by_cases hs' : w % (n : ℤ) < (s : ℤ)
    · omega
    · simp only [hw1, ↓reduceIte]
      rw [if_neg (by omega : ¬ (n : ℤ) - 1 < (s : ℤ)),
        Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ)),
        show (n : ℤ) - 1 + 1 = (n : ℤ) by ring, Int.emod_self]
    · simp only [hw1, hs', ↓reduceIte, Int.zero_emod, add_zero]
      exact Int.emod_eq_of_lt hw0 hwl
    · simp only [hw1, ↓reduceIte, if_neg hs']
      rw [Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [hsimp u hu0 hul, hsimp v hv0 hvl] at hmod2
  split_ifs at hmod2 <;> omega

lemma f_pre (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (_hsn : s ≤ n - 1)
    {y : ℤ} (hy : y % (n : ℤ) ≠ ((s : ℤ) + (a : ℤ)) % (n : ℤ)) :
    f n a s (pre n a s y) = y := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hr0 := Int.emod_nonneg (y - (a : ℤ)) hn0.ne'
  have hrl := Int.emod_lt_of_pos (y - (a : ℤ)) hn0
  have hne_s : (y - (a : ℤ)) % (n : ℤ) ≠ (s : ℤ) := by
    intro heq
    apply hy
    have hsub : (y - ((s : ℤ) + (a : ℤ))) % (n : ℤ) = 0 := by
      rw [show y - ((s : ℤ) + (a : ℤ)) = (y - (a : ℤ)) - (s : ℤ) by ring]
      rw [Int.sub_emod, heq, Int.emod_eq_of_lt (by omega) (by omega : (s : ℤ) < (n : ℤ)),
        sub_self, Int.zero_emod]
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
  unfold f OMA.S_mo_266678.endpoint pre
  by_cases hlt : (y - (a : ℤ)) % (n : ℤ) < (s : ℤ)
  · simp [hlt]
  · have hmod1 : (y - (a : ℤ) - 1) % (n : ℤ) = (y - (a : ℤ)) % (n : ℤ) - 1 := by
      rw [sub_eq_add_neg, Int.add_emod, neg_one_emod n hn]
      have hgt : (s : ℤ) < (y - (a : ℤ)) % (n : ℤ) := by omega
      rw [show (y - (a : ℤ)) % (n : ℤ) + ((n : ℤ) - 1) =
          ((y - (a : ℤ)) % (n : ℤ) - 1) + (n : ℤ) by ring,
        Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hnot : ¬ (y - (a : ℤ) - 1) % (n : ℤ) < (s : ℤ) := by omega
    simp [hlt, hnot]
    ring

end Section1

section Section2

lemma step_iter_even_odd (n a s : ℕ) (m : ℕ) (x z : ℤ) :
    (st n a s)^[2 * m] (x, z) = ((f n a s)^[m] x, (f n a s)^[m] z) ∧
    (st n a s)^[2 * m + 1] (x, z) = ((f n a s)^[m] z, (f n a s)^[m + 1] x) := by
  induction m with
  | zero => simp [st, f, OMA.S_mo_266678.step]
  | succ m ih =>
    rcases ih with ⟨ih0, ih1⟩
    have h2 : (st n a s)^[2 * (m + 1)] (x, z) =
        st n a s ((st n a s)^[2 * m + 1] (x, z)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, iterate_succ_apply']
    have h2' : (st n a s)^[2 * (m + 1)] (x, z) =
        ((f n a s)^[m + 1] x, (f n a s)^[m + 1] z) := by
      rw [h2, ih1]
      simp [st, f, OMA.S_mo_266678.step, iterate_succ_apply']
    have h3 : (st n a s)^[2 * (m + 1) + 1] (x, z) =
        st n a s ((st n a s)^[2 * (m + 1)] (x, z)) := by
      rw [iterate_succ_apply']
    have h3' : (st n a s)^[2 * (m + 1) + 1] (x, z) =
        ((f n a s)^[m + 1] z, (f n a s)^[m + 2] x) := by
      rw [h3, h2']
      simp [st, f, OMA.S_mo_266678.step, iterate_succ_apply']
    exact ⟨h2', h3'⟩

lemma step_iter_even (n a s : ℕ) (m : ℕ) (x z : ℤ) :
    (st n a s)^[2 * m] (x, z) = ((f n a s)^[m] x, (f n a s)^[m] z) :=
  (step_iter_even_odd n a s m x z).1

lemma step_iter_odd (n a s : ℕ) (m : ℕ) (x z : ℤ) :
    (st n a s)^[2 * m + 1] (x, z) = ((f n a s)^[m] z, (f n a s)^[m + 1] x) :=
  (step_iter_even_odd n a s m x z).2

lemma projectiveAt_even (n a s : ℕ) (m : ℕ) (x z : ℤ) :
    OMA.S_mo_266678.projectiveAt n a s (x, z) (2 * m) ↔
      (f n a s)^[m] z = (f n a s)^[m + 1] x := by
  unfold OMA.S_mo_266678.projectiveAt
  change ((st n a s)^[2 * m] (x, z)).2 = f n a s ((st n a s)^[2 * m] (x, z)).1 ↔ _
  rw [step_iter_even, ← iterate_succ_apply' (f n a s) m x]

lemma projectiveAt_odd (n a s : ℕ) (m : ℕ) (x z : ℤ) :
    OMA.S_mo_266678.projectiveAt n a s (x, z) (2 * m + 1) ↔
      (f n a s)^[m + 1] x = (f n a s)^[m + 1] z := by
  unfold OMA.S_mo_266678.projectiveAt
  change ((st n a s)^[2 * m + 1] (x, z)).2 = f n a s ((st n a s)^[2 * m + 1] (x, z)).1 ↔ _
  rw [step_iter_odd, ← iterate_succ_apply' (f n a s) m z]

lemma step_iter_le (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s)
    {x z : ℤ} (hxz : x ≤ z) (hzf : z ≤ f n a s x) (i : ℕ) :
    ((st n a s)^[i] (x, z)).1 ≤ ((st n a s)^[i] (x, z)).2 ∧
      ((st n a s)^[i] (x, z)).2 ≤ f n a s ((st n a s)^[i] (x, z)).1 := by
  induction i with
  | zero => exact ⟨hxz, hzf⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    rcases ih with ⟨h1, h2⟩
    change ((st n a s)^[i] (x, z)).2 ≤ f n a s ((st n a s)^[i] (x, z)).1 ∧
      f n a s ((st n a s)^[i] (x, z)).1 ≤ f n a s ((st n a s)^[i] (x, z)).2
    exact ⟨h2, f_mono n a s hn hs1 h1⟩

lemma step_iter_ordered (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s)
    {x z : ℤ} (hxz : x < z) (hzf : z ≤ f n a s x)
    (i : ℕ) (hmin : ∀ j < i, ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) j) :
    ((st n a s)^[i] (x, z)).1 < ((st n a s)^[i] (x, z)).2 := by
  cases i with
  | zero => exact hxz
  | succ i =>
    rw [iterate_succ_apply']
    have hle := (step_iter_le n a s hn hs1 hxz.le hzf i).2
    have hne : ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) i := hmin i (Nat.lt_succ_self i)
    change ((st n a s)^[i] (x, z)).2 ≠ f n a s ((st n a s)^[i] (x, z)).1 at hne
    change ((st n a s)^[i] (x, z)).2 < f n a s ((st n a s)^[i] (x, z)).1
    exact lt_of_le_of_ne hle hne

lemma first_projective_mod (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {x z : ℤ} (hxz : x < z) (hzf : z ≤ f n a s x) {i : ℕ} (hi : 1 ≤ i)
    (hproj : OMA.S_mo_266678.projectiveAt n a s (x, z) i)
    (hmin : ∀ j < i, ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) j) :
    ((st n a s)^[i - 1] (x, z)).1 % (n : ℤ) = (n : ℤ) - 1 ∧
      ((st n a s)^[i] (x, z)).1 % (n : ℤ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
  have hlt : ((st n a s)^[k] (x, z)).1 < ((st n a s)^[k] (x, z)).2 :=
    step_iter_ordered n a s hn hs1 hxz hzf k (fun j hj => hmin j (Nat.lt_succ_of_lt hj))
  have hstep : (st n a s)^[k + 1] (x, z) =
      (((st n a s)^[k] (x, z)).2, f n a s ((st n a s)^[k] (x, z)).1) := by
    rw [iterate_succ_apply']
    rfl
  have hfeq : f n a s ((st n a s)^[k] (x, z)).1 = f n a s ((st n a s)^[k] (x, z)).2 := by
    unfold OMA.S_mo_266678.projectiveAt at hproj
    rw [hstep] at hproj
    simpa [f] using hproj
  rcases (f_eq_iff n a s hn hs1 hsn hlt).mp hfeq with ⟨hp2, hp2_mod⟩
  rw [hstep]
  refine ⟨?_, hp2_mod⟩
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hm := Int.emod_nonneg ((st n a s)^[k] (x, z)).1 hn0.ne'
  have hml := Int.emod_lt_of_pos ((st n a s)^[k] (x, z)).1 hn0
  rw [hp2, Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))] at hp2_mod
  by_contra hne
  have heq : (((st n a s)^[k] (x, z)).1 % (n : ℤ) + 1) % (n : ℤ) =
      ((st n a s)^[k] (x, z)).1 % (n : ℤ) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
  rw [heq] at hp2_mod
  omega

end Section2

section Section3

def A (n a s : ℕ) (k : ℕ) : ℤ := (f n a s)^[k] ((s : ℤ) + (a : ℤ))

def B (n a s : ℕ) (k : ℕ) : ℤ := (f n a s)^[k] ((s : ℤ) + (a : ℤ) + 1)

lemma f_s_eq (n a s : ℕ) (hn : 2 ≤ n) (hsn : s ≤ n - 1) :
    f n a s (s : ℤ) = (s : ℤ) + (a : ℤ) + 1 := by
  unfold f OMA.S_mo_266678.endpoint
  rw [Int.emod_eq_of_lt (by omega) (by omega : (s : ℤ) < (n : ℤ))]
  simp

lemma step_p0_odd (n a s : ℕ) (m : ℕ) :
    ((st n a s)^[2 * m + 1] ((s : ℤ), (s : ℤ) + (a : ℤ))).1 = A n a s m := by
  rw [step_iter_odd]
  rfl

lemma step_p0_even (n a s : ℕ) (hn : 2 ≤ n) (hsn : s ≤ n - 1) (m : ℕ) :
    ((st n a s)^[2 * m + 2] ((s : ℤ), (s : ℤ) + (a : ℤ))).1 = B n a s m := by
  rw [show 2 * m + 2 = 2 * (m + 1) by ring, step_iter_even]
  dsimp [B]
  rw [f_s_eq n a s hn hsn]

lemma exists_hits (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1) :
    (∃ k : ℕ, A n a s k % (n : ℤ) = 0) ∧ (∃ k : ℕ, A n a s k % (n : ℤ) = (n : ℤ) - 1) := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  let g : Fin (n + 1) → Fin n := fun k =>
    ⟨(A n a s k % (n : ℤ)).toNat, by
      have hm := Int.emod_nonneg (A n a s k) hn0.ne'
      have hl := Int.emod_lt_of_pos (A n a s k) hn0
      omega⟩
  obtain ⟨k₁, k₂, hne, hgk⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hmod_eq : A n a s k₁ % (n : ℤ) = A n a s k₂ % (n : ℤ) := by
    have hval := congrArg Fin.val hgk
    dsimp [g] at hval
    have hm1 := Int.emod_nonneg (A n a s k₁) hn0.ne'
    have hm2 := Int.emod_nonneg (A n a s k₂) hn0.ne'
    omega
  have hex : ∃ j : ℕ, ∃ i < j, A n a s i % (n : ℤ) = A n a s j % (n : ℤ) := by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨k₂, k₁, hlt, hmod_eq⟩
    · exact ⟨k₁, k₂, hgt, hmod_eq.symm⟩
  classical
  let j₀ := Nat.find hex
  have hj₀ : ∃ i < j₀, A n a s i % (n : ℤ) = A n a s j₀ % (n : ℤ) := Nat.find_spec hex
  rcases hj₀ with ⟨i₀, hij₀, heq₀⟩
  have hi₀_ne : i₀ ≠ 0 := by
    intro hi0
    subst hi0
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₀ ≠ 0)
    rw [hj'] at heq₀
    have hA0 : A n a s 0 = (s : ℤ) + (a : ℤ) := rfl
    have hAj : A n a s (j' + 1) = f n a s (A n a s j') := iterate_succ_apply' _ _ _
    rw [hA0, hAj] at heq₀
    exact f_mod_ne n a s hn hs1 hsn (A n a s j') heq₀.symm
  obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi₀_ne
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j₀ ≠ 0)
  have hlt' : i' < j' := by omega
  have hne' : A n a s i' % (n : ℤ) ≠ A n a s j' % (n : ℤ) := by
    intro heq'
    have hmin : ¬ ∃ i < j', A n a s i % (n : ℤ) = A n a s j' % (n : ℤ) :=
      Nat.find_min hex (by omega : j' < j₀)
    exact hmin ⟨i', hlt', heq'⟩
  have hfeq' : f n a s (A n a s i') % (n : ℤ) = f n a s (A n a s j') % (n : ℤ) := by
    simpa [A, iterate_succ_apply', hi', hj'] using heq₀
  rcases f_mod_eq_iff n a s hn hs1 hsn hne' hfeq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨i', h1⟩, ⟨j', h2⟩⟩
  · exact ⟨⟨j', h2⟩, ⟨i', h1⟩⟩

lemma iter_le_of_mod_eq (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {k₀ k₁ : ℕ} (hk₀ : ∀ j < k₀, A n a s j % (n : ℤ) ≠ 0)
    (hk₁ : ∀ j < k₁, A n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (t : ℕ) (ht : t ≤ min k₀ k₁) (m : ℕ) (u : ℤ)
    (hmod : ((f n a s)^[m] u) % (n : ℤ) = A n a s t % (n : ℤ)) :
    m ≤ t := by
  induction t generalizing m u with
  | zero =>
    cases m with
    | zero => exact le_rfl
    | succ m' =>
      exfalso
      rw [iterate_succ_apply'] at hmod
      exact f_mod_ne n a s hn hs1 hsn ((f n a s)^[m'] u) hmod
  | succ t ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have ht_le : t ≤ min k₀ k₁ := by omega
      have htk0 : t < k₀ := by omega
      have htk1 : t < k₁ := by omega
      rw [iterate_succ_apply'] at hmod
      have hA_succ : A n a s (t + 1) = f n a s (A n a s t) := iterate_succ_apply' _ _ _
      rw [hA_succ] at hmod
      have heq_prev : ((f n a s)^[m'] u) % (n : ℤ) = A n a s t % (n : ℤ) := by
        by_contra hne
        rcases f_mod_eq_iff n a s hn hs1 hsn hne hmod with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hk₁ t htk1 h2
        · exact hk₀ t htk0 h2
      have hm' := ih ht_le m' u heq_prev
      omega

lemma master_inv (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    (k : ℕ) (x : ℤ) (hAx : A n a s k ≤ x) (hxB : x < B n a s k) :
    ∃ j ≤ k, x % (n : ℤ) = A n a s j % (n : ℤ) := by
  induction k generalizing x with
  | zero =>
    have hx : x = A n a s 0 := by
      dsimp [A, B] at hAx hxB ⊢
      omega
    exact ⟨0, le_rfl, by rw [hx]⟩
  | succ k ih =>
    have hA_succ : A n a s (k + 1) = f n a s (A n a s k) := iterate_succ_apply' _ _ _
    have hB_succ : B n a s (k + 1) = f n a s (B n a s k) := iterate_succ_apply' _ _ _
    rw [hA_succ] at hAx
    rw [hB_succ] at hxB
    by_cases hmod0 : x % (n : ℤ) = ((s : ℤ) + (a : ℤ)) % (n : ℤ)
    · exact ⟨0, Nat.zero_le _, hmod0⟩
    · let y := pre n a s x
      have hfy : f n a s y = x := f_pre n a s hn hs1 hsn hmod0
      have hyB : y < B n a s k := by
        by_contra hge
        push Not at hge
        have hle := f_mono n a s hn hs1 hge
        rw [hfy] at hle
        omega
      by_cases hyA : y < A n a s k
      · have hle : f n a s y ≤ f n a s (A n a s k) := f_mono n a s hn hs1 hyA.le
        rw [hfy] at hle
        have hxA : x = f n a s (A n a s k) := by omega
        refine ⟨k + 1, le_rfl, ?_⟩
        rw [hxA, hA_succ]
      · push Not at hyA
        obtain ⟨j, hjk, hj⟩ := ih y hyA hyB
        refine ⟨j + 1, Nat.succ_le_succ hjk, ?_⟩
        rw [← hfy]
        have hAj : A n a s (j + 1) = f n a s (A n a s j) := iterate_succ_apply' _ _ _
        rw [hAj]
        exact f_congr_mod hj

lemma A_lt_B_of_le (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {k₁ : ℕ} (hk₁ : ∀ j < k₁, A n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (k : ℕ) (hk : k ≤ k₁) : A n a s k < B n a s k := by
  induction k with
  | zero => dsimp [A, B]; omega
  | succ k ih =>
    have hlt := ih (by omega)
    have hA_succ : A n a s (k + 1) = f n a s (A n a s k) := iterate_succ_apply' _ _ _
    have hB_succ : B n a s (k + 1) = f n a s (B n a s k) := iterate_succ_apply' _ _ _
    rw [hA_succ, hB_succ]
    have hle := f_mono n a s hn hs1 hlt.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    rcases (f_eq_iff n a s hn hs1 hsn hlt).mp heq with ⟨hB, hB0⟩
    have hn0 : (0 : ℤ) < (n : ℤ) := by omega
    have hm := Int.emod_nonneg (A n a s k) hn0.ne'
    have hml := Int.emod_lt_of_pos (A n a s k) hn0
    rw [hB, Int.add_emod, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))] at hB0
    have hAn1 : A n a s k % (n : ℤ) = (n : ℤ) - 1 := by
      by_contra hne
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at hB0
      omega
    exact hk₁ k (by omega) hAn1

lemma B_mod_zero_imp (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {k₁ : ℕ} (hk₁ : ∀ j < k₁, A n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (k : ℕ) (hB0 : B n a s k % (n : ℤ) = 0) : k₁ ≤ k := by
  by_contra hlt
  push Not at hlt
  have hAB := A_lt_B_of_le n a s hn hs1 hsn hk₁ k hlt.le
  let x := B n a s k - 1
  have hAx : A n a s k ≤ x := by omega
  have hxB : x < B n a s k := by omega
  obtain ⟨j, hjk, hj⟩ := master_inv n a s hn hs1 hsn k x hAx hxB
  have hx_mod : x % (n : ℤ) = (n : ℤ) - 1 := sub_one_emod_eq hn hB0
  rw [hx_mod] at hj
  exact hk₁ j (by omega) hj.symm

lemma B_k1_eq (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {k₀ k₁ : ℕ} (hk₀ : ∀ j < k₀, A n a s j % (n : ℤ) ≠ 0)
    (hk₁ : ∀ j < k₁, A n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (hk₁_hit : A n a s k₁ % (n : ℤ) = (n : ℤ) - 1)
    (h10 : k₁ < k₀) : B n a s k₁ = A n a s k₁ + 1 := by
  have hAB := A_lt_B_of_le n a s hn hs1 hsn hk₁ k₁ le_rfl
  by_contra hne
  have hlt : A n a s k₁ + 1 < B n a s k₁ := by omega
  obtain ⟨j, hjk, hj⟩ := master_inv n a s hn hs1 hsn k₁ (A n a s k₁ + 1) (by omega) hlt
  have hmod0 : (A n a s k₁ + 1) % (n : ℤ) = 0 := by
    rw [Int.add_emod, hk₁_hit, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ))]
    rw [show (n : ℤ) - 1 + 1 = (n : ℤ) by ring, Int.emod_self]
  rw [hmod0] at hj
  exact hk₀ j (by omega) hj.symm

end Section3

section Section4

lemma pre_iter_cancel (n a s : ℕ) (hn : 2 ≤ n) (hs1 : 1 ≤ s) (hsn : s ≤ n - 1)
    {k₀ k₁ : ℕ} (hk₀_hit : A n a s k₀ % (n : ℤ) = 0)
    (hk₁ : ∀ j < k₁, A n a s j % (n : ℤ) ≠ (n : ℤ) - 1)
    (h01 : k₀ < k₁) (d : ℕ) (hd : d ≤ k₀) :
    (f n a s)^[d] ((pre n a s)^[d] (A n a s k₀ - 1)) = A n a s k₀ - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hih := ih (by omega)
    let w := (pre n a s)^[d] (A n a s k₀ - 1)
    have hw_mod : w % (n : ℤ) ≠ ((s : ℤ) + (a : ℤ)) % (n : ℤ) := by
      intro hweq
      have hfd := f_iter_congr_mod d (n := n) (a := a) (s := s) hweq
      change ((f n a s)^[d] w) % (n : ℤ) = (A n a s d) % (n : ℤ) at hfd
      rw [hih] at hfd
      have hm1 : (A n a s k₀ - 1) % (n : ℤ) = (n : ℤ) - 1 := sub_one_emod_eq hn hk₀_hit
      rw [hm1] at hfd
      exact hk₁ d (by omega) hfd.symm
    have hpre : f n a s (pre n a s w) = w := f_pre n a s hn hs1 hsn hw_mod
    rw [iterate_succ_apply' (pre n a s), iterate_succ_apply (f n a s), hpre]
    exact hih

end Section4

end MO266678Proof

theorem OMA.solution : type_of% @OMA.S_mo_266678.main := by
  intro n a s hn ha hs1 hsn
  classical
  have hex := MO266678Proof.exists_hits n a s hn hs1 hsn
  let k₀ := Nat.find hex.1
  let k₁ := Nat.find hex.2
  have hk₀_hit : MO266678Proof.A n a s k₀ % (n : ℤ) = 0 := Nat.find_spec hex.1
  have hk₁_hit : MO266678Proof.A n a s k₁ % (n : ℤ) = (n : ℤ) - 1 := Nat.find_spec hex.2
  have hk₀ : ∀ j < k₀, MO266678Proof.A n a s j % (n : ℤ) ≠ 0 :=
    fun j hj => Nat.find_min hex.1 hj
  have hk₁ : ∀ j < k₁, MO266678Proof.A n a s j % (n : ℤ) ≠ (n : ℤ) - 1 :=
    fun j hj => Nat.find_min hex.2 hj
  have hk01_ne : k₀ ≠ k₁ := by
    intro heq
    rw [heq] at hk₀_hit
    omega
  let D : ℕ := if k₀ < k₁ then 2 * k₀ + 1 else 2 * k₁ + 2
  have hD_pos : 1 ≤ D := by dsimp [D]; split_ifs <;> omega
  have hD_hit : ((MO266678Proof.st n a s)^[D] ((s : ℤ), (s : ℤ) + (a : ℤ))).1 % (n : ℤ) = 0 := by
    dsimp [D]
    split_ifs with h01
    · rw [MO266678Proof.step_p0_odd]
      exact hk₀_hit
    · have h10 : k₁ < k₀ := by omega
      rw [MO266678Proof.step_p0_even n a s hn hsn,
        MO266678Proof.B_k1_eq n a s hn hs1 hsn hk₀ hk₁ hk₁_hit h10]
      rw [Int.add_emod, hk₁_hit,
        Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ)),
        show (n : ℤ) - 1 + 1 = (n : ℤ) by ring, Int.emod_self]
  have hD_min : ∀ i : ℕ, 1 ≤ i →
      ((MO266678Proof.st n a s)^[i] ((s : ℤ), (s : ℤ) + (a : ℤ))).1 % (n : ℤ) = 0 →
      D ≤ i := by
    intro i hi hhit
    rcases Nat.even_or_odd i with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm0 : m ≠ 0 := by omega
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hi_eq : i = 2 * m' + 2 := by omega
      rw [hi_eq, MO266678Proof.step_p0_even n a s hn hsn] at hhit
      have hm1 : k₁ ≤ m' := MO266678Proof.B_mod_zero_imp n a s hn hs1 hsn hk₁ m' hhit
      dsimp [D]
      split_ifs <;> omega
    · have hi_eq : i = 2 * m + 1 := by omega
      rw [hi_eq, MO266678Proof.step_p0_odd] at hhit
      have hm0 : k₀ ≤ m := by
        by_contra hlt
        exact hk₀ m (by omega) hhit
      dsimp [D]
      split_ifs <;> omega
  have hdom : OMA.S_mo_266678.dominant n a s = (D : ENat) := by
    unfold OMA.S_mo_266678.dominant
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨D, rfl, hD_pos, hD_hit⟩
    · refine le_sInf ?_
      rintro d ⟨i, rfl, hi, hhit⟩
      exact_mod_cast hD_min i hi hhit
  have hfin_le : OMA.S_mo_266678.finitistic n a s ≤ (D : ENat) := by
    unfold OMA.S_mo_266678.finitistic
    refine sSup_le ?_
    rintro d ⟨i, x, z, rfl, hxz, hzf, hproj, hmin⟩
    norm_cast
    cases i with
    | zero => exact Nat.zero_le D
    | succ i' =>
      have hi : 1 ≤ i' + 1 := by omega
      obtain ⟨hm_prev, hm_cur⟩ := MO266678Proof.first_projective_mod n a s hn hs1 hsn
        hxz hzf hi hproj hmin
      simp only [Nat.add_sub_cancel] at hm_prev
      by_cases h01 : k₀ < k₁
      · have hD : D = 2 * k₀ + 1 := if_pos h01
        rw [hD]
        rcases Nat.even_or_odd (i' + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hi_eq : i' + 1 = 2 * m := by omega
          rw [hi_eq, MO266678Proof.step_iter_even] at hm_cur
          have hm_le := MO266678Proof.iter_le_of_mod_eq n a s hn hs1 hsn hk₀ hk₁ k₀
            (by omega) m x (hm_cur.trans hk₀_hit.symm)
          omega
        · have hi_eq : i' + 1 = 2 * m + 1 := by omega
          rw [hi_eq, MO266678Proof.step_iter_odd] at hm_cur
          have hm_le := MO266678Proof.iter_le_of_mod_eq n a s hn hs1 hsn hk₀ hk₁ k₀
            (by omega) m z (hm_cur.trans hk₀_hit.symm)
          omega
      · have h10 : k₁ < k₀ := by omega
        have hD : D = 2 * k₁ + 2 := if_neg h01
        rw [hD]
        rcases Nat.even_or_odd i' with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hi_eq : i' = 2 * m := by omega
          rw [hi_eq, MO266678Proof.step_iter_even] at hm_prev
          have hm_le := MO266678Proof.iter_le_of_mod_eq n a s hn hs1 hsn hk₀ hk₁ k₁
            (by omega) m x (hm_prev.trans hk₁_hit.symm)
          omega
        · have hi_eq : i' = 2 * m + 1 := by omega
          rw [hi_eq, MO266678Proof.step_iter_odd] at hm_prev
          have hm_le := MO266678Proof.iter_le_of_mod_eq n a s hn hs1 hsn hk₀ hk₁ k₁
            (by omega) m z (hm_prev.trans hk₁_hit.symm)
          omega
  have hle_fin : (D : ENat) ≤ OMA.S_mo_266678.finitistic n a s := by
    unfold OMA.S_mo_266678.finitistic
    refine le_sSup ?_
    by_cases h01 : k₀ < k₁
    · have hD : D = 2 * k₀ + 1 := if_pos h01
      let x := (MO266678Proof.pre n a s)^[k₀] (MO266678Proof.A n a s k₀ - 1)
      let z := MO266678Proof.A n a s 0
      have hfk₀ : (MO266678Proof.f n a s)^[k₀] x = MO266678Proof.A n a s k₀ - 1 :=
        MO266678Proof.pre_iter_cancel n a s hn hs1 hsn hk₀_hit hk₁ h01 k₀ le_rfl
      have hxz : x < z := by
        by_contra hge
        push Not at hge
        have hle := MO266678Proof.f_iter_mono n a s hn hs1 k₀ hge
        rw [hfk₀] at hle
        change MO266678Proof.A n a s k₀ ≤ MO266678Proof.A n a s k₀ - 1 at hle
        omega
      have hzf_lt : z < MO266678Proof.f n a s x := by
        cases hk0 : k₀ with
        | zero =>
          have hx_eq : x = z - 1 := by simp [x, z, hk0]
          have hge := MO266678Proof.f_ge_add_a n a s x
          omega
        | succ k' =>
          by_contra hle
          push Not at hle
          have hiter := MO266678Proof.f_iter_mono n a s hn hs1 k' hle
          have hfk_eq : (MO266678Proof.f n a s)^[k'] (MO266678Proof.f n a s x) =
              (MO266678Proof.f n a s)^[k' + 1] x := (Function.iterate_succ_apply _ _ _).symm
          rw [hfk_eq, ← hk0, hfk₀] at hiter
          have hAk' : (MO266678Proof.f n a s)^[k'] z = MO266678Proof.A n a s k' := rfl
          have hAk_step : MO266678Proof.A n a s (k' + 1) =
              MO266678Proof.f n a s (MO266678Proof.A n a s k') :=
            Function.iterate_succ_apply' _ _ _
          have hge := MO266678Proof.f_ge_add_a n a s (MO266678Proof.A n a s k')
          rw [← hAk_step, ← hk0] at hge
          rw [hAk'] at hiter
          omega
      have hproj : OMA.S_mo_266678.projectiveAt n a s (x, z) D := by
        rw [hD, MO266678Proof.projectiveAt_odd]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hfk₀]
        have hAz : (MO266678Proof.f n a s)^[k₀] z = MO266678Proof.A n a s k₀ := rfl
        rw [hAz]
        exact (MO266678Proof.f_eq_iff n a s hn hs1 hsn (by omega : MO266678Proof.A n a s k₀ - 1 <
          MO266678Proof.A n a s k₀)).mpr ⟨by ring, hk₀_hit⟩
      have hmin : ∀ j < D, ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) j := by
        intro j hjD hpj
        have hexj : ∃ j < D, OMA.S_mo_266678.projectiveAt n a s (x, z) j := ⟨j, hjD, hpj⟩
        let j₀ := Nat.find hexj
        have hj₀_spec := Nat.find_spec hexj
        have hj₀_lt : j₀ < D := hj₀_spec.1
        have hj₀_proj : OMA.S_mo_266678.projectiveAt n a s (x, z) j₀ := hj₀_spec.2
        have hj₀_min : ∀ l < j₀, ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) l :=
          fun l hl => fun hpl => Nat.find_min hexj (by omega : l < j₀) ⟨by omega, hpl⟩
        have hj₀_pos : 1 ≤ j₀ := by
          by_contra h0
          have hj0 : j₀ = 0 := by omega
          rw [hj0] at hj₀_proj
          change z = MO266678Proof.f n a s x at hj₀_proj
          omega
        obtain ⟨hm_prev, hm_cur⟩ := MO266678Proof.first_projective_mod n a s hn hs1 hsn
          hxz hzf_lt.le hj₀_pos hj₀_proj hj₀_min
        rcases Nat.even_or_odd j₀ with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_pos : 1 ≤ m := by omega
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
          have hj_prev : j₀ - 1 = 2 * m' + 1 := by omega
          rw [hj_prev, MO266678Proof.step_iter_odd] at hm_prev
          exact hk₁ m' (by omega) hm_prev
        · have hj_cur : j₀ = 2 * m + 1 := by omega
          rw [hj_cur, MO266678Proof.step_iter_odd] at hm_cur
          exact hk₀ m (by omega) hm_cur
      exact ⟨D, x, z, rfl, hxz, hzf_lt.le, hproj, hmin⟩
    · have h10 : k₁ < k₀ := by omega
      have hD : D = 2 * k₁ + 2 := if_neg h01
      let x : ℤ := (s : ℤ)
      let z : ℤ := (s : ℤ) + (a : ℤ)
      have hxz : x < z := by dsimp [x, z]; omega
      have hzf_lt : z < MO266678Proof.f n a s x := by
        dsimp [x, z]
        rw [MO266678Proof.f_s_eq n a s hn hsn]
        omega
      have hproj : OMA.S_mo_266678.projectiveAt n a s (x, z) D := by
        rw [hD, show 2 * k₁ + 2 = 2 * (k₁ + 1) by ring, MO266678Proof.projectiveAt_even]
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (MO266678Proof.f n a s) (k₁ + 1) x]
        have hAz : (MO266678Proof.f n a s)^[k₁] z = MO266678Proof.A n a s k₁ := rfl
        have hBx : (MO266678Proof.f n a s)^[k₁ + 1] x = MO266678Proof.B n a s k₁ := by
          dsimp [MO266678Proof.B]
          rw [MO266678Proof.f_s_eq n a s hn hsn]
        rw [hAz, hBx]
        have hBk1 := MO266678Proof.B_k1_eq n a s hn hs1 hsn hk₀ hk₁ hk₁_hit h10
        have hBk1_mod : MO266678Proof.B n a s k₁ % (n : ℤ) = 0 := by
          rw [hBk1, Int.add_emod, hk₁_hit,
            Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega : (1 : ℤ) < (n : ℤ)),
            show (n : ℤ) - 1 + 1 = (n : ℤ) by ring, Int.emod_self]
        exact (MO266678Proof.f_eq_iff n a s hn hs1 hsn (by omega : MO266678Proof.A n a s k₁ <
          MO266678Proof.B n a s k₁)).mpr ⟨hBk1, hBk1_mod⟩
      have hmin : ∀ j < D, ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) j := by
        intro j hjD hpj
        have hexj : ∃ j < D, OMA.S_mo_266678.projectiveAt n a s (x, z) j := ⟨j, hjD, hpj⟩
        let j₀ := Nat.find hexj
        have hj₀_spec := Nat.find_spec hexj
        have hj₀_lt : j₀ < D := hj₀_spec.1
        have hj₀_proj : OMA.S_mo_266678.projectiveAt n a s (x, z) j₀ := hj₀_spec.2
        have hj₀_min : ∀ l < j₀, ¬ OMA.S_mo_266678.projectiveAt n a s (x, z) l :=
          fun l hl => fun hpl => Nat.find_min hexj (by omega : l < j₀) ⟨by omega, hpl⟩
        have hj₀_pos : 1 ≤ j₀ := by
          by_contra h0
          have hj0 : j₀ = 0 := by omega
          rw [hj0] at hj₀_proj
          change z = MO266678Proof.f n a s x at hj₀_proj
          omega
        obtain ⟨_, hm_cur⟩ := MO266678Proof.first_projective_mod n a s hn hs1 hsn
          hxz hzf_lt.le hj₀_pos hj₀_proj hj₀_min
        have hDj : D ≤ j₀ := hD_min j₀ hj₀_pos hm_cur
        omega
      exact ⟨D, x, z, rfl, hxz, hzf_lt.le, hproj, hmin⟩
  rw [hdom]
  exact le_antisymm hle_fin hfin_le
