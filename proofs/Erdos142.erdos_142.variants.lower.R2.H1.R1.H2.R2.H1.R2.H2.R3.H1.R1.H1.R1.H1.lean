import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H1.R1
-- Credit: @cristian-frunze
--
-- The anchor branch, by the route named in the reduction file.
-- (1) Size. A point y of A outside the minimiser S must lie on a progression with two points of S,
--     since otherwise adding y would lower (card + triples) / card ^ 3. So A is covered by S, the
--     midpoints of S + S and the points u + u - v, all inside S + S - S after a shift, and the
--     Pluennecke-Ruzsa inequality applied to the anchor X gives card (S + S - S) ^ 3 <= N card S ^ 2.
--     Hence card A ^ 3 <= 27 N card S ^ 2.
-- (2) Linear triple bound and free subset. Sample S by a dilation modulo a prime p > N, 2 m cells
--     and a cyclic 3-AP-free set D of ZMod m (m = 3 ^ 10, D the ternary digit set with 2 ^ 10
--     elements). A point is kept in (p - 1) card D of the 2 m (p - 1) outcomes; a progression is kept
--     only when two of its points share a cell, in at most (p - 1) card D / m outcomes. Minimality in
--     every outcome and the power mean inequality give 3 * triples <= m * card S, and averaging gives
--     an outcome where deleting the first point of each kept progression leaves a 3-AP-free U with
--     card S * card D <= 3 m card U.
-- The sampling idea for minimisers (a structured sample in which triples survive less often than
-- the cube of the point rate) was posted on pull request 51046 by archodev and Lean-checked there
-- by cbastean with a different sampler; no code was copied, all Lean below was written for this step.

namespace E142Anchor

open Finset

/-- Three-term progressions of `U` with step in `[1, N]`, as pairs (start, step). -/
abbrev Pn (N : ℕ) (U : Finset ℕ) : Finset (ℕ × ℕ) :=
  (U ×ˢ Finset.Icc 1 N).filter (fun w => w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U)



/-- Membership in the doubled digit set: every element is `3 * y + e` with `y` old and `e ≤ 1`. -/
lemma digit_mem_step (E : Finset ℕ) (x : ℕ)
    (hx : x ∈ E.image (fun y => 3 * y) ∪ E.image (fun y => 3 * y + 1)) :
    ∃ y ∈ E, ∃ e : ℕ, e ≤ 1 ∧ x = 3 * y + e := by
  simp only [mem_union, mem_image] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨y, hy, 0, by omega, by omega⟩
  · exact ⟨y, hy, 1, by omega, by omega⟩

/-- Natural-number digit sets: digits 0 and 1 in base 3, `k` digits. -/
lemma digit_nat (k : ℕ) : ∃ E : Finset ℕ, E.card = 2 ^ k ∧ (∀ x ∈ E, 2 * x < 3 ^ k) ∧
    ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, a + c = b + b → a = b := by
  induction k with
  | zero => exact ⟨{0}, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨E, hcard, hbound, hfree⟩ := ih
    refine ⟨E.image (fun x => 3 * x) ∪ E.image (fun x => 3 * x + 1), ?_, ?_, ?_⟩
    · rw [card_union_of_disjoint, card_image_of_injective, card_image_of_injective, hcard,
        pow_succ]
      · ring
      · intro x y h
        simp only at h
        omega
      · intro x y h
        simp only at h
        omega
      · rw [disjoint_left]
        intro a ha hb
        simp only [mem_image] at ha hb
        obtain ⟨x, -, rfl⟩ := ha
        obtain ⟨y, -, hy⟩ := hb
        omega
    · intro x hx
      obtain ⟨y, hy, e, he, rfl⟩ := digit_mem_step E x hx
      have h1 := hbound y hy
      rw [pow_succ]
      omega
    · intro a ha b hb c hc habc
      obtain ⟨a', ha', ea, hea, rfl⟩ := digit_mem_step E a ha
      obtain ⟨b', hb', eb, heb, rfl⟩ := digit_mem_step E b hb
      obtain ⟨c', hc', ec, hec, rfl⟩ := digit_mem_step E c hc
      have h1 : a' + c' = b' + b' := by omega
      have h2 := hfree a' ha' b' hb' c' hc' h1
      omega

/-- Piece Digit: the ternary digit set (digits 0 and 1, ten digits) is 3-AP-free in ZMod (3^10)
and has 1024 elements, so its square exceeds 16 * 3^10. -/
theorem digit_set : ∃ D : Finset (ZMod (3 ^ 10)),
    ThreeAPFree (D : Set (ZMod (3 ^ 10))) ∧ 16 * 3 ^ 10 ≤ D.card ^ 2 := by
  obtain ⟨E, hcard, hbound, hfree⟩ := digit_nat 10
  have h310 : (3 : ℕ) ^ 10 = 59049 := by norm_num
  rw [h310] at hbound
  have hinj : ∀ x ∈ E, ∀ y ∈ E, ((x : ℕ) : ZMod (3 ^ 10)) = (y : ZMod (3 ^ 10)) → x = y := by
    intro x hx y hy h
    rw [ZMod.natCast_eq_natCast_iff', h310] at h
    have hx' := hbound x hx
    have hy' := hbound y hy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  refine ⟨E.image (Nat.cast : ℕ → ZMod (3 ^ 10)), ?_, ?_⟩
  · intro a ha b hb c hc habc
    simp only [coe_image, Set.mem_image, mem_coe] at ha hb hc
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    obtain ⟨z, hz, rfl⟩ := hc
    rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', h310] at habc
    have hx' := hbound x hx
    have hy' := hbound y hy
    have hz' := hbound z hz
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at habc
    rw [hfree x hx y hy z hz habc]
  · rw [card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h), hcard]
    norm_num






/-- From `4 m b ≥ n c` and `n m^2 ≤ N c^2` to `n^3 ≤ 16 N b^2`. -/
lemma final_arith {n N m c b : ℕ} (hm : 0 < m) (h1 : n * m ^ 2 ≤ N * c ^ 2)
    (hb : n * c ≤ 4 * m * b) : n ^ 3 ≤ 16 * N * b ^ 2 := by
  have hm2 : 0 < m ^ 2 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hm2
  calc n ^ 3 * m ^ 2 = n ^ 2 * (n * m ^ 2) := by ring
    _ ≤ n ^ 2 * (N * c ^ 2) := Nat.mul_le_mul_left _ h1
    _ = N * (n * c) ^ 2 := by ring
    _ ≤ N * (4 * m * b) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 2)
    _ = 16 * N * b ^ 2 * m ^ 2 := by ring

/-- Two points in one cell of width `p / (2 m)` are closer than that width. -/
lemma cell_close {p m y1 y2 : ℕ} (hp : 0 < p)
    (h : (2 * m * y1) / p = (2 * m * y2) / p) (hle : y1 ≤ y2) :
    2 * m * (y2 - y1) < p := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * m * y1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * m * y2 := ⟨_, rfl⟩
  rw [← ha, ← hb] at h
  have e1 := Nat.div_add_mod a p
  have e2 := Nat.div_add_mod b p
  have l1 := Nat.mod_lt a hp
  have l2 := Nat.mod_lt b hp
  rw [h] at e1
  rw [Nat.mul_sub, ← ha, ← hb]
  omega

lemma dilate_ne_zero {p d lam : ℕ} (hp : p.Prime) (hd0 : 0 < d) (hdp : d < p)
    (h1 : 1 ≤ lam) (h2 : lam ≤ p - 1) : (lam * d) % p ≠ 0 := by
  intro h
  have h2' := hp.two_le
  have hdvd : p ∣ lam * d := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h' | h'
  · have := Nat.le_of_dvd (by omega) h'
    omega
  · have := Nat.le_of_dvd hd0 h'
    omega

lemma dilate_inj {p d : ℕ} (hp : p.Prime) (hd0 : 0 < d) (hdp : d < p) :
    Set.InjOn (fun lam : ℕ => (lam * d) % p) ((Icc 1 (p - 1) : Finset ℕ) : Set ℕ) := by
  intro a ha b hb h
  have ha' := Finset.mem_Icc.mp (Finset.mem_coe.mp ha)
  have hb' := Finset.mem_Icc.mp (Finset.mem_coe.mp hb)
  have h2' := hp.two_le
  have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun hdvd => by
    have := Nat.le_of_dvd hd0 hdvd
    omega)
  have hmod : a * d ≡ b * d [MOD p] := h
  have hab : a ≡ b [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop hmod
  exact Nat.ModEq.eq_of_lt_of_lt hab (by omega) (by omega)

/-- For a fixed nonzero difference `d`, at most `(p - 1) / m` dilations bring `d` within
`p / (2 m)` of zero modulo `p`. -/
lemma collision_count {p m d : ℕ} (hp : p.Prime) (hm : 0 < m) (hd0 : 0 < d) (hdp : d < p) :
    m * ((Icc 1 (p - 1)).filter (fun lam =>
      2 * m * ((lam * d) % p) < p ∨ 2 * m * (p - (lam * d) % p) < p)).card ≤ p - 1 := by
  obtain ⟨q, hq⟩ : ∃ q, q = (p - 1) / (2 * m) := ⟨_, rfl⟩
  have hqm : 2 * m * q ≤ p - 1 := by
    rw [hq]
    exact Nat.mul_div_le _ _
  have h2 := hp.two_le
  obtain ⟨F, hF⟩ : ∃ F, F = (Icc 1 (p - 1)).filter (fun lam =>
      2 * m * ((lam * d) % p) < p ∨ 2 * m * (p - (lam * d) % p) < p) := ⟨_, rfl⟩
  rw [← hF]
  have hsub : F.image (fun lam => (lam * d) % p) ⊆
      Icc 1 q ∪ (Icc 1 q).image (fun r => p - r) := by
    intro r0 hr0
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_image.mp hr0
    rw [hF] at hlam
    obtain ⟨hlamI, hcond⟩ := Finset.mem_filter.mp hlam
    obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hlamI
    have hne := dilate_ne_zero hp hd0 hdp hl1 hl2
    have hlt : (lam * d) % p < p := Nat.mod_lt _ (by omega)
    obtain ⟨r, hr'⟩ : ∃ r, r = (lam * d) % p := ⟨_, rfl⟩
    simp only [← hr'] at hcond hne hlt ⊢
    rcases hcond with hc | hc
    · apply Finset.mem_union_left
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      rw [hq, Nat.le_div_iff_mul_le (by omega)]
      have e : 2 * m * r = r * (2 * m) := by ring
      omega
    · apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨p - r, ?_, by omega⟩
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      rw [hq, Nat.le_div_iff_mul_le (by omega)]
      have e : 2 * m * (p - r) = (p - r) * (2 * m) := by ring
      omega
  have hinj : Set.InjOn (fun lam : ℕ => (lam * d) % p) (F : Set ℕ) := by
    refine (dilate_inj hp hd0 hdp).mono ?_
    intro x hx
    rw [hF] at hx
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hU := Finset.card_union_le (Icc 1 q) ((Icc 1 q).image (fun r => p - r))
  have hI : ((Icc 1 q).image (fun r => p - r)).card ≤ (Icc 1 q).card := Finset.card_image_le
  have hIcc : (Icc 1 q).card = q := by simp
  calc m * F.card ≤ m * (2 * q) := Nat.mul_le_mul_left m (by omega)
    _ = 2 * m * q := by ring
    _ ≤ p - 1 := hqm

lemma mod_two_cases (a p : ℕ) (hp : 0 < p) (h : a < 2 * p) :
    (a % p = a ∧ a < p) ∨ (a % p + p = a ∧ p ≤ a) := by
  by_cases hlt : a < p
  · left
    exact ⟨Nat.mod_eq_of_lt hlt, hlt⟩
  · right
    have hle : p ≤ a := by omega
    refine ⟨?_, hle⟩
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A progression modulo `p` whose three points lie in cells of the same parity gives a
progression of the cell indices modulo `m`. -/
lemma ap_cells {p m y1 y2 y3 h : ℕ} (hp : 0 < p)
    (hy1 : y1 < p) (hy2 : y2 < p) (hy3 : y3 < p)
    (hmod : (y1 + y3) % p = (y2 + y2) % p)
    (h1 : ((2 * m * y1) / p) % 2 = h) (h2 : ((2 * m * y2) / p) % 2 = h)
    (h3 : ((2 * m * y3) / p) % 2 = h) :
    (((2 * m * y1) / p / 2 : ℕ) : ZMod m) + (((2 * m * y3) / p / 2 : ℕ) : ZMod m) =
      (((2 * m * y2) / p / 2 : ℕ) : ZMod m) + (((2 * m * y2) / p / 2 : ℕ) : ZMod m) := by
  obtain ⟨J1, hJ1⟩ : ∃ J1, J1 = (2 * m * y1) / p := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J2, J2 = (2 * m * y2) / p := ⟨_, rfl⟩
  obtain ⟨J3, hJ3⟩ : ∃ J3, J3 = (2 * m * y3) / p := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1, g1 = (2 * m * y1) % p := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ g2, g2 = (2 * m * y2) % p := ⟨_, rfl⟩
  obtain ⟨g3, hg3⟩ : ∃ g3, g3 = (2 * m * y3) % p := ⟨_, rfl⟩
  have d1 := Nat.div_add_mod (2 * m * y1) p
  have d2 := Nat.div_add_mod (2 * m * y2) p
  have d3 := Nat.div_add_mod (2 * m * y3) p
  have l1 : g1 < p := hg1 ▸ Nat.mod_lt _ hp
  have l2 : g2 < p := hg2 ▸ Nat.mod_lt _ hp
  have l3 : g3 < p := hg3 ▸ Nat.mod_lt _ hp
  rw [← hJ1, ← hg1] at d1
  rw [← hJ2, ← hg2] at d2
  rw [← hJ3, ← hg3] at d3
  rw [← hJ1] at h1
  rw [← hJ2] at h2
  rw [← hJ3] at h3
  rw [← hJ1, ← hJ2, ← hJ3]
  have k1 := Nat.div_add_mod J1 2
  have k2 := Nat.div_add_mod J2 2
  have k3 := Nat.div_add_mod J3 2
  rw [h1] at k1
  rw [h2] at k2
  rw [h3] at k3
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = J1 / 2 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = J2 / 2 := ⟨_, rfl⟩
  obtain ⟨a3, ha3⟩ : ∃ a3, a3 = J3 / 2 := ⟨_, rfl⟩
  rw [← ha1] at k1 ⊢
  rw [← ha2] at k2 ⊢
  rw [← ha3] at k3 ⊢
  -- integer forms
  have D1 : (2 * (m : ℤ) * y1) = p * (2 * (a1 : ℤ) + h) + g1 := by
    have e : 2 * m * y1 = p * (2 * a1 + h) + g1 := by rw [k1]; exact d1.symm
    exact_mod_cast e
  have D2 : (2 * (m : ℤ) * y2) = p * (2 * (a2 : ℤ) + h) + g2 := by
    have e : 2 * m * y2 = p * (2 * a2 + h) + g2 := by rw [k2]; exact d2.symm
    exact_mod_cast e
  have D3 : (2 * (m : ℤ) * y3) = p * (2 * (a3 : ℤ) + h) + g3 := by
    have e : 2 * m * y3 = p * (2 * a3 + h) + g3 := by rw [k3]; exact d3.symm
    exact_mod_cast e
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hE : ∃ e : ℤ, (y1 : ℤ) + y3 = 2 * y2 + p * e := by
    rcases mod_two_cases (y1 + y3) p hp (by omega) with ⟨c1, -⟩ | ⟨c1, -⟩ <;>
    rcases mod_two_cases (y2 + y2) p hp (by omega) with ⟨c2, -⟩ | ⟨c2, -⟩
    · exact ⟨0, by omega⟩
    · exact ⟨-1, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  obtain ⟨e, hE⟩ := hE
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = (a1 : ℤ) + a3 - 2 * a2 - m * e := ⟨_, rfl⟩
  have key : 2 * (p : ℤ) * Z = -((g1 : ℤ) + g3 - 2 * g2) := by
    rw [hZ]
    linear_combination (2 * (m : ℤ)) * hE - D1 - D3 + 2 * D2
  have l1' : (g1 : ℤ) < p := by exact_mod_cast l1
  have l2' : (g2 : ℤ) < p := by exact_mod_cast l2
  have l3' : (g3 : ℤ) < p := by exact_mod_cast l3
  have n1 : (0 : ℤ) ≤ g1 := by positivity
  have n2 : (0 : ℤ) ≤ g2 := by positivity
  have n3 : (0 : ℤ) ≤ g3 := by positivity
  have hZ0 : Z = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hle : Z ≤ -1 := by omega
      have := mul_le_mul_of_nonneg_left hle (show (0 : ℤ) ≤ 2 * p by positivity)
      linarith
    · have hle : 1 ≤ Z := by omega
      have := mul_le_mul_of_nonneg_left hle (show (0 : ℤ) ≤ 2 * p by positivity)
      linarith
  have hint : (a1 : ℤ) + a3 = a2 + a2 + m * e := by
    rw [hZ0] at hZ
    linarith
  have hcast := congrArg (Int.cast : ℤ → ZMod m) hint
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast

lemma cell_eq_of_cast_eq {m J1 J2 h : ℕ} (hm : 0 < m) (hJ1 : J1 < 2 * m) (hJ2 : J2 < 2 * m)
    (h1 : J1 % 2 = h) (h2 : J2 % 2 = h)
    (hc : ((J1 / 2 : ℕ) : ZMod m) = ((J2 / 2 : ℕ) : ZMod m)) : J1 = J2 := by
  have k1 : J1 / 2 < m := by omega
  have k2 : J2 / 2 < m := by omega
  haveI : NeZero m := ⟨by omega⟩
  have e := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt k1, ZMod.val_natCast_of_lt k2] at e
  omega

/-- Increasing pairs of `U` are at most half of all ordered pairs. -/
lemma two_lt_pairs (U : Finset ℕ) :
    2 * ((U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2)).card ≤ U.card ^ 2 := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (U ×ˢ U).filter (fun p : ℕ × ℕ => p.1 < p.2) := ⟨_, rfl⟩
  rw [← hQ]
  have hQm : ∀ p, p ∈ Q ↔ (p.1 ∈ U ∧ p.2 ∈ U) ∧ p.1 < p.2 := by
    intro p
    rw [hQ, Finset.mem_filter, Finset.mem_product]
  have hd : Disjoint Q (Q.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := ((hQm _).mp hx1).2
    have h2 := ((hQm _).mp hp).2
    simp only [Prod.fst_swap, Prod.snd_swap] at h1
    omega
  have hsub : Q ∪ Q.image Prod.swap ⊆ U ×ˢ U := by
    intro x hx
    rw [Finset.mem_product]
    rcases Finset.mem_union.mp hx with h | h
    · exact ((hQm _).mp h).1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
      have h1 := ((hQm _).mp hp).1
      exact ⟨h1.2, h1.1⟩
  calc 2 * Q.card = Q.card + (Q.image Prod.swap).card := by
        rw [Finset.card_image_of_injective _ Prod.swap_injective]; ring
    _ = (Q ∪ Q.image Prod.swap).card := (Finset.card_union_of_disjoint hd).symm
    _ ≤ (U ×ˢ U).card := Finset.card_le_card hsub
    _ = U.card ^ 2 := by rw [Finset.card_product, sq]

/-- For every cell index and residue there are exactly `card D` rotations and parities that
select it. -/
lemma count_omega {m : ℕ} [NeZero m] (D : Finset (ZMod m)) (kz : ZMod m) (c : ℕ) :
    (((Finset.univ : Finset (ZMod m)) ×ˢ range 2).filter
      (fun ω : ZMod m × ℕ => c % 2 = ω.2 ∧ kz + ω.1 ∈ D)).card = D.card := by
  symm
  apply Finset.card_bij (fun a _ => (a - kz, c % 2))
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩, rfl, ?_⟩
    have e : kz + (a - kz) = a := by ring
    rw [e]
    exact ha
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact sub_left_injective hab.1
  · intro ω hω
    obtain ⟨-, hω2, hω3⟩ := Finset.mem_filter.mp hω
    refine ⟨kz + ω.1, hω3, ?_⟩
    have e : kz + ω.1 - kz = ω.1 := by ring
    exact Prod.ext e hω2

/-- Double counting for a relation between two finite sets. -/
lemma sum_card_filter_comm {α β : Type} (S : Finset α) (T : Finset β) (R : α → β → Prop)
    [∀ a b, Decidable (R a b)] :
    ∑ b ∈ T, (S.filter (fun a => R a b)).card = ∑ a ∈ S, (T.filter (fun b => R a b)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

lemma mem_Pn {N : ℕ} {U : Finset ℕ} {w : ℕ × ℕ} :
    w ∈ Pn N U ↔ (w.1 ∈ U ∧ 1 ≤ w.2 ∧ w.2 ≤ N) ∧ w.1 + w.2 ∈ U ∧ w.1 + 2 * w.2 ∈ U := by
  simp only [Pn, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]

lemma card_filter_prod {α β : Type} (s : Finset α) (t : Finset β) (q : α × β → Prop)
    [DecidablePred q] :
    ((s ×ˢ t).filter q).card = ∑ a ∈ s, (t.filter (fun b => q (a, b))).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_product]

/-- The cancellation behind the linear triple bound. -/
lemma sampler_arith {s t m q dd V3 VT : ℕ} (hs : 0 < s) (hm : 0 < m) (hq : 0 < q) (hdd : 0 < dd)
    (ha : (s * (q * dd)) ^ 3 ≤ (q * (2 * m)) ^ 2 * V3)
    (hb : (s + t) * V3 ≤ s ^ 3 * (s * (q * dd) + VT))
    (hc : m * VT ≤ t * (q * dd)) (hbig : 16 * m ≤ dd ^ 2) : 3 * t ≤ m * s := by
  have h1 : (s ^ 3 * q ^ 3 * dd * m) * ((s + t) * dd ^ 2) ≤
      (s ^ 3 * q ^ 3 * dd * m) * (4 * m * (m * s + t)) := by
    calc (s ^ 3 * q ^ 3 * dd * m) * ((s + t) * dd ^ 2)
        = m * (s + t) * (s * (q * dd)) ^ 3 := by ring
      _ ≤ m * (s + t) * ((q * (2 * m)) ^ 2 * V3) := Nat.mul_le_mul_left _ ha
      _ = (q * (2 * m)) ^ 2 * m * ((s + t) * V3) := by ring
      _ ≤ (q * (2 * m)) ^ 2 * m * (s ^ 3 * (s * (q * dd) + VT)) := Nat.mul_le_mul_left _ hb
      _ = (q * (2 * m)) ^ 2 * s ^ 3 * (m * s * (q * dd) + m * VT) := by ring
      _ ≤ (q * (2 * m)) ^ 2 * s ^ 3 * (m * s * (q * dd) + t * (q * dd)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hc _)
      _ = (s ^ 3 * q ^ 3 * dd * m) * (4 * m * (m * s + t)) := by ring
  have hpos : 0 < s ^ 3 * q ^ 3 * dd * m := by positivity
  have h2 : (s + t) * dd ^ 2 ≤ 4 * m * (m * s + t) := Nat.le_of_mul_le_mul_left h1 hpos
  have h3 : 4 * m * (4 * (s + t)) ≤ 4 * m * (m * s + t) := by
    calc 4 * m * (4 * (s + t)) = (s + t) * (16 * m) := by ring
      _ ≤ (s + t) * dd ^ 2 := Nat.mul_le_mul_left _ hbig
      _ ≤ 4 * m * (m * s + t) := h2
  have h4 : 4 * (s + t) ≤ m * s + t := Nat.le_of_mul_le_mul_left h3 (by positivity)
  omega

/-- A minimiser of (card + triples) / card ^ 3 contains a 3-AP-free subset of proportional size:
sample by a random dilation modulo a prime and cells indexed by a cyclic 3-AP-free set. A triple
survives only if two of its points share a cell, so it survives much less often than the cube of
the point rate; minimality and the power mean inequality then bound the number of triples
linearly, and deleting one point per surviving triple finishes. -/
theorem free_fraction (N m : ℕ) (hm : 0 < m) (D : Finset (ZMod m))
    (hD : ThreeAPFree (D : Set (ZMod m))) (hbig : 16 * m ≤ D.card ^ 2)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 N) (hne : S.Nonempty)
    (hmin : ∀ T ⊆ S, T.Nonempty →
      (S.card + (Pn N S).card) * T.card ^ 3 ≤ (T.card + (Pn N T).card) * S.card ^ 3) :
    ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧ S.card * D.card ≤ 3 * m * U.card := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hs0 : 0 < S.card := Finset.card_pos.mpr hne
  have hD0 : 0 < D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · rw [h0] at hbig
      have h1 : (0 : ℕ) ^ 2 = 0 := by norm_num
      omega
    · exact h0
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  have hp0 : 0 < p := hp.pos
  have hp2 := hp.two_le
  obtain ⟨cell, hcell⟩ : ∃ cell : ℕ → ℕ → ℕ,
      ∀ lam x, cell lam x = (2 * m * ((lam * x) % p)) / p := ⟨_, fun _ _ => rfl⟩
  have hcell_lt : ∀ lam x, cell lam x < 2 * m := by
    intro lam x
    rw [hcell, Nat.div_lt_iff_lt_mul hp0]
    exact (Nat.mul_lt_mul_left (by omega)).mpr (Nat.mod_lt _ hp0)
  obtain ⟨W, hW⟩ : ∃ W : Finset (ZMod m × ℕ),
      W = (Finset.univ : Finset (ZMod m)) ×ˢ range 2 := ⟨_, rfl⟩
  obtain ⟨sel, hsel⟩ : ∃ sel : ℕ × (ZMod m × ℕ) → ℕ → Prop, ∀ o x, sel o x ↔
      (cell o.1 x % 2 = o.2.2 ∧ ((cell o.1 x / 2 : ℕ) : ZMod m) + o.2.1 ∈ D) :=
    ⟨fun o x => cell o.1 x % 2 = o.2.2 ∧ ((cell o.1 x / 2 : ℕ) : ZMod m) + o.2.1 ∈ D,
      fun _ _ => Iff.rfl⟩
  have hS0 : ∀ lam x, (W.filter (fun ω => sel (lam, ω) x)).card = D.card := by
    intro lam x
    have e : W.filter (fun ω => sel (lam, ω) x) =
        ((Finset.univ : Finset (ZMod m)) ×ˢ range 2).filter (fun ω : ZMod m × ℕ =>
          cell lam x % 2 = ω.2 ∧ ((cell lam x / 2 : ℕ) : ZMod m) + ω.1 ∈ D) := by
      rw [hW]
      apply Finset.filter_congr
      intro ω _
      exact hsel (lam, ω) x
    rw [e]
    convert count_omega D ((cell lam x / 2 : ℕ) : ZMod m) (cell lam x)
  obtain ⟨Lam, hLam⟩ : ∃ Lam, Lam = Icc 1 (p - 1) := ⟨_, rfl⟩
  have hLamc : Lam.card = p - 1 := by
    rw [hLam, Nat.card_Icc]
    omega
  have hWc : W.card = 2 * m := by
    rw [hW, Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_range]
    ring
  obtain ⟨Om, hOm⟩ : ∃ Om, Om = Lam ×ˢ W := ⟨_, rfl⟩
  have hOmc : Om.card = (p - 1) * (2 * m) := by
    rw [hOm, Finset.card_product, hLamc, hWc]
  -- each point is kept in exactly (p - 1) * card D outcomes
  have hV : ∀ x, (Om.filter (fun o => sel o x)).card = (p - 1) * D.card := by
    intro x
    rw [hOm, card_filter_prod]
    refine (Finset.sum_congr rfl (fun lam _ => hS0 lam x)).trans ?_
    rw [Finset.sum_const, smul_eq_mul, hLamc]
  -- two points at distance d < p share a cell for at most (p - 1) / m multipliers
  have hcol : ∀ x d : ℕ, 0 < d → d < p →
      m * (Lam.filter (fun lam => cell lam x = cell lam (x + d))).card ≤ p - 1 := by
    intro x d hd0 hdp
    refine le_trans (Nat.mul_le_mul_left m (Finset.card_le_card ?_))
      (collision_count hp hm hd0 hdp)
    intro lam hlam
    obtain ⟨hlamL, hceq⟩ := Finset.mem_filter.mp hlam
    rw [hLam] at hlamL
    refine Finset.mem_filter.mpr ⟨hlamL, ?_⟩
    rw [hcell, hcell] at hceq
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 = (lam * x) % p := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y2, y2 = (lam * (x + d)) % p := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (lam * d) % p := ⟨_, rfl⟩
    rw [← hy1, ← hy2] at hceq
    rw [← hr]
    have hy1lt : y1 < p := hy1 ▸ Nat.mod_lt _ hp0
    have hrlt : r < p := hr ▸ Nat.mod_lt _ hp0
    have hy2eq : y2 = (y1 + r) % p := by
      rw [hy2, hy1, hr, ← Nat.add_mod, ← Nat.mul_add]
    rcases mod_two_cases (y1 + r) p hp0 (by omega) with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · left
      have h5 := cell_close hp0 hceq (by omega)
      have h6 : y2 - y1 = r := by omega
      rw [h6] at h5
      exact h5
    · right
      have h5 := cell_close hp0 hceq.symm (by omega)
      have h6 : y1 - y2 = p - r := by omega
      rw [h6] at h5
      exact h5
  -- a kept progression has its first two points in one cell
  have hsurv : ∀ o x d, 0 < d → sel o x → sel o (x + d) → sel o (x + 2 * d) →
      cell o.1 x = cell o.1 (x + d) := by
    intro o x d _ h1 h2 h3
    have s1 := (hsel o x).mp h1
    have s2 := (hsel o (x + d)).mp h2
    have s3 := (hsel o (x + 2 * d)).mp h3
    have c1 := hcell_lt o.1 x
    have c2 := hcell_lt o.1 (x + d)
    rw [hcell] at s1 s2 s3 c1 c2
    have hmod : ((o.1 * x) % p + (o.1 * (x + 2 * d)) % p) % p =
        ((o.1 * (x + d)) % p + (o.1 * (x + d)) % p) % p := by
      rw [← Nat.add_mod, ← Nat.add_mod]
      congr 1
      ring
    have hk := ap_cells hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hmod
      s1.1 s2.1 s3.1
    have heq := hD (Finset.mem_coe.mpr s1.2) (Finset.mem_coe.mpr s2.2) (Finset.mem_coe.mpr s3.2)
      (by linear_combination hk)
    have hkeq := add_right_cancel heq
    rw [hcell, hcell]
    exact cell_eq_of_cast_eq hm c1 c2 s1.1 s2.1 hkeq
  -- each progression of step d in [1, N] is kept in at most (p - 1) * card D / m outcomes
  have hTr : ∀ x d : ℕ, 0 < d → d < p →
      m * (Om.filter (fun o => sel o x ∧ sel o (x + d) ∧ sel o (x + 2 * d))).card ≤
        (p - 1) * D.card := by
    intro x d hd0 hdp
    have h1 : (Om.filter (fun o => sel o x ∧ sel o (x + d) ∧ sel o (x + 2 * d))).card ≤
        (Om.filter (fun o => cell o.1 x = cell o.1 (x + d) ∧ sel o x)).card := by
      apply Finset.card_le_card
      intro o ho
      obtain ⟨hoO, a1, a2, a3⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_filter.mpr ⟨hoO, hsurv o x d hd0 a1 a2 a3, a1⟩
    have h2 : (Om.filter (fun o => cell o.1 x = cell o.1 (x + d) ∧ sel o x)).card ≤
        (Lam.filter (fun lam => cell lam x = cell lam (x + d))).card * D.card := by
      rw [hOm, card_filter_prod]
      have h3 : ∀ lam ∈ Lam, (W.filter (fun ω => cell (lam, ω).1 x = cell (lam, ω).1 (x + d) ∧
          sel (lam, ω) x)).card ≤ if cell lam x = cell lam (x + d) then D.card else 0 := by
        intro lam _
        by_cases hc : cell lam x = cell lam (x + d)
        · rw [if_pos hc, ← hS0 lam x]
          apply Finset.card_le_card
          intro ω hω
          obtain ⟨hωW, -, hω2⟩ := Finset.mem_filter.mp hω
          exact Finset.mem_filter.mpr ⟨hωW, hω2⟩
        · rw [if_neg hc, Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ω _ hcon
          exact hc hcon.1
      refine le_trans (Finset.sum_le_sum h3) (le_of_eq ?_)
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    calc m * (Om.filter (fun o => sel o x ∧ sel o (x + d) ∧ sel o (x + 2 * d))).card
        ≤ m * ((Lam.filter (fun lam => cell lam x = cell lam (x + d))).card * D.card) :=
          Nat.mul_le_mul_left m (le_trans h1 h2)
      _ = m * (Lam.filter (fun lam => cell lam x = cell lam (x + d))).card * D.card := by ring
      _ ≤ (p - 1) * D.card := Nat.mul_le_mul_right _ (hcol x d hd0 hdp)
  -- the sampled sets
  obtain ⟨B, hB⟩ : ∃ B : ℕ × (ZMod m × ℕ) → Finset ℕ, ∀ o, B o = S.filter (fun x => sel o x) :=
    ⟨_, fun _ => rfl⟩
  have hBS : ∀ o, B o ⊆ S := fun o => by
    rw [hB]
    exact Finset.filter_subset _ _
  have hBmem : ∀ o x, x ∈ B o ↔ x ∈ S ∧ sel o x := fun o x => by
    rw [hB, Finset.mem_filter]
  have hVsum : ∑ o ∈ Om, (B o).card = S.card * ((p - 1) * D.card) := by
    have e : ∀ o ∈ Om, (B o).card = (S.filter (fun x => sel o x)).card := fun o _ => by rw [hB]
    rw [Finset.sum_congr rfl e]
    refine (sum_card_filter_comm S Om (fun x o => sel o x)).trans ?_
    refine (Finset.sum_congr rfl (fun x _ => hV x)).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hTsum : m * ∑ o ∈ Om, (Pn N (B o)).card ≤ (Pn N S).card * ((p - 1) * D.card) := by
    have h1 : ∀ o ∈ Om, (Pn N (B o)).card ≤ ((Pn N S).filter
        (fun w => sel o w.1 ∧ sel o (w.1 + w.2) ∧ sel o (w.1 + 2 * w.2))).card := by
      intro o _
      apply Finset.card_le_card
      intro w hw
      obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := mem_Pn.mp hw
      rw [hBmem] at a1 a4 a5
      exact Finset.mem_filter.mpr ⟨mem_Pn.mpr ⟨⟨a1.1, a2, a3⟩, a4.1, a5.1⟩, a1.2, a4.2, a5.2⟩
    have h2 : ∑ o ∈ Om, ((Pn N S).filter
        (fun w => sel o w.1 ∧ sel o (w.1 + w.2) ∧ sel o (w.1 + 2 * w.2))).card =
        ∑ w ∈ Pn N S, (Om.filter
          (fun o => sel o w.1 ∧ sel o (w.1 + w.2) ∧ sel o (w.1 + 2 * w.2))).card :=
      sum_card_filter_comm (Pn N S) Om
        (fun w o => sel o w.1 ∧ sel o (w.1 + w.2) ∧ sel o (w.1 + 2 * w.2))
    calc m * ∑ o ∈ Om, (Pn N (B o)).card
        ≤ m * ∑ w ∈ Pn N S, (Om.filter
          (fun o => sel o w.1 ∧ sel o (w.1 + w.2) ∧ sel o (w.1 + 2 * w.2))).card := by
          apply Nat.mul_le_mul_left
          rw [← h2]
          exact Finset.sum_le_sum h1
      _ = ∑ w ∈ Pn N S, m * (Om.filter
          (fun o => sel o w.1 ∧ sel o (w.1 + w.2) ∧ sel o (w.1 + 2 * w.2))).card :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _w ∈ Pn N S, (p - 1) * D.card := by
          apply Finset.sum_le_sum
          intro w hw
          obtain ⟨⟨-, a2, a3⟩, -, -⟩ := mem_Pn.mp hw
          exact hTr w.1 w.2 (by omega) (by omega)
      _ = (Pn N S).card * ((p - 1) * D.card) := by rw [Finset.sum_const, smul_eq_mul]
  -- minimality in every outcome, summed
  have hminsum : (S.card + (Pn N S).card) * ∑ o ∈ Om, (B o).card ^ 3 ≤
      S.card ^ 3 * (S.card * ((p - 1) * D.card) + ∑ o ∈ Om, (Pn N (B o)).card) := by
    rw [← hVsum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro o _
    rcases Finset.eq_empty_or_nonempty (B o) with he | hne'
    · rw [he]
      simp
    · have h := hmin (B o) (hBS o) hne'
      calc (S.card + (Pn N S).card) * (B o).card ^ 3
          ≤ ((B o).card + (Pn N (B o)).card) * S.card ^ 3 := h
        _ = S.card ^ 3 * ((B o).card + (Pn N (B o)).card) := by ring
  have hpm : (S.card * ((p - 1) * D.card)) ^ 3 ≤
      ((p - 1) * (2 * m)) ^ 2 * ∑ o ∈ Om, (B o).card ^ 3 := by
    rw [← hVsum, ← hOmc]
    exact pow_sum_le_card_mul_sum_pow (fun _ _ => Nat.zero_le _) 2
  have hlin : 3 * (Pn N S).card ≤ m * S.card :=
    sampler_arith hs0 hm (by omega) hD0 hpm hminsum hTsum hbig
  -- choose an outcome
  have havg : ∑ o ∈ Om, (3 * m * (Pn N (B o)).card + S.card * D.card) ≤
      ∑ o ∈ Om, 3 * m * (B o).card := by
    have eL : ∑ o ∈ Om, (3 * m * (Pn N (B o)).card + S.card * D.card) =
        3 * m * ∑ o ∈ Om, (Pn N (B o)).card + (p - 1) * (2 * m) * (S.card * D.card) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hOmc]
    have eR : ∑ o ∈ Om, 3 * m * (B o).card = 3 * m * (S.card * ((p - 1) * D.card)) := by
      rw [← Finset.mul_sum, hVsum]
    rw [eL, eR]
    have h1 : 3 * (m * ∑ o ∈ Om, (Pn N (B o)).card) ≤
        3 * ((Pn N S).card * ((p - 1) * D.card)) := Nat.mul_le_mul_left 3 hTsum
    have h2 : 3 * (Pn N S).card * ((p - 1) * D.card) ≤ m * S.card * ((p - 1) * D.card) :=
      Nat.mul_le_mul_right _ hlin
    calc 3 * m * ∑ o ∈ Om, (Pn N (B o)).card + (p - 1) * (2 * m) * (S.card * D.card)
        = 3 * (m * ∑ o ∈ Om, (Pn N (B o)).card) + (p - 1) * (2 * m) * (S.card * D.card) := by
          ring
      _ ≤ 3 * ((Pn N S).card * ((p - 1) * D.card)) + (p - 1) * (2 * m) * (S.card * D.card) :=
          Nat.add_le_add_right h1 _
      _ = 3 * (Pn N S).card * ((p - 1) * D.card) + (p - 1) * (2 * m) * (S.card * D.card) := by
          ring
      _ ≤ m * S.card * ((p - 1) * D.card) + (p - 1) * (2 * m) * (S.card * D.card) :=
          Nat.add_le_add_right h2 _
      _ = 3 * m * (S.card * ((p - 1) * D.card)) := by ring
  have hOmne : Om.Nonempty := by
    rw [← Finset.card_pos, hOmc]
    exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨o, -, ho⟩ := Finset.exists_le_of_sum_le hOmne havg
  obtain ⟨U, hU⟩ : ∃ U, U = B o \ (Pn N (B o)).image Prod.fst := ⟨_, rfl⟩
  have hUB : ∀ x, x ∈ U → x ∈ B o := fun x hx => by
    rw [hU] at hx
    exact (Finset.mem_sdiff.mp hx).1
  have hUcard : (B o).card ≤ U.card + (Pn N (B o)).card := by
    have h1 := Finset.le_card_sdiff ((Pn N (B o)).image Prod.fst) (B o)
    have h2 : ((Pn N (B o)).image Prod.fst).card ≤ (Pn N (B o)).card := Finset.card_image_le
    rw [← hU] at h1
    omega
  have hfinal : S.card * D.card ≤ 3 * m * U.card := by
    have h1 := Nat.mul_le_mul_left (3 * m) hUcard
    rw [Nat.mul_add] at h1
    omega
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0' : U.card = 0 := by omega
    rw [h0', Nat.mul_zero] at hfinal
    have hpos : 0 < S.card * D.card := Nat.mul_pos hs0 hD0
    omega
  have hnoap : ∀ a t : ℕ, 0 < t → a ∈ U → a + t ∈ U → a + 2 * t ∈ U → False := by
    intro a t ht ha hat ha2t
    have hmem : (a, t) ∈ Pn N (B o) := by
      refine mem_Pn.mpr ⟨⟨hUB a ha, ht, ?_⟩, hUB _ hat, hUB _ ha2t⟩
      have b1 := Finset.mem_Icc.mp (hS (hBS o (hUB _ ha2t)))
      have b2 := Finset.mem_Icc.mp (hS (hBS o (hUB a ha)))
      show t ≤ N
      omega
    rw [hU] at ha
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_image.mpr ⟨(a, t), hmem, rfl⟩)
  refine ⟨U, fun x hx => hBS o (hUB x hx), hUne, ?_, hfinal⟩
  intro a ha b hb c hc habc
  have ha' : a ∈ U := Finset.mem_coe.mp ha
  have hb' : b ∈ U := Finset.mem_coe.mp hb
  have hc' : c ∈ U := Finset.mem_coe.mp hc
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
  · have e1 : a + (b - a) = b := by omega
    have e2 : a + 2 * (b - a) = c := by omega
    have hb2 : a + (b - a) ∈ U := by
      rw [e1]
      exact hb'
    have hc2 : a + 2 * (b - a) ∈ U := by
      rw [e2]
      exact hc'
    exact hnoap a (b - a) (by omega) ha' hb2 hc2
  · have e1 : c + (b - c) = b := by omega
    have e2 : c + 2 * (b - c) = a := by omega
    have hb2 : c + (b - c) ∈ U := by
      rw [e1]
      exact hb'
    have ha2 : c + 2 * (b - c) ∈ U := by
      rw [e2]
      exact ha'
    exact hnoap c (b - c) (by omega) hc' hb2 ha2


section SizeBound

open scoped Pointwise



/-- `Pn` is monotone in the set. -/
lemma size_Pn_mono (N : ℕ) {U V : Finset ℕ} (h : U ⊆ V) : Pn N U ⊆ Pn N V := by
  intro w hw
  simp only [Pn, mem_filter, mem_product] at hw ⊢
  exact ⟨⟨h hw.1.1, hw.1.2⟩, h hw.2.1, h hw.2.2⟩

/-- The arithmetic contradiction behind Step 1. -/
lemma size_arith (s t : ℕ) (hs : 1 ≤ s) :
    ¬ (s + t) * (s + 1) ^ 3 ≤ (s + 1 + t) * s ^ 3 := by
  intro h
  have e : (s + t) * (s + 1) ^ 3 =
      (s + 1 + t) * s ^ 3 + (2 * s ^ 3 + 3 * s ^ 2 + s + 3 * t * s ^ 2 + 3 * t * s + t) := by
    ring
  rw [e] at h
  omega

/-- Step 1: every point of `A` outside `S` is a midpoint or an endpoint of a progression
with the other two terms in `S`. -/
lemma size_witness (N : ℕ) (A S : Finset ℕ) (hSA : S ⊆ A) (hne : S.Nonempty)
    (hmin : ∀ T ⊆ A, T.Nonempty →
      (S.card + (Pn N S).card) * T.card ^ 3 ≤ (T.card + (Pn N T).card) * S.card ^ 3)
    (y : ℕ) (hyA : y ∈ A) (hyS : y ∉ S) :
    (∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v) ∨ (∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u) := by
  have hmono : Pn N S ⊆ Pn N (insert y S) := size_Pn_mono N (subset_insert y S)
  have hcard : (insert y S).card = S.card + 1 := card_insert_of_notMem hyS
  have hlt : (Pn N S).card < (Pn N (insert y S)).card := by
    rcases (card_le_card hmono).lt_or_eq with h | h
    · exact h
    · exfalso
      have := hmin (insert y S) (insert_subset hyA hSA) (insert_nonempty _ _)
      rw [hcard, ← h] at this
      exact size_arith S.card (Pn N S).card hne.card_pos this
  obtain ⟨⟨a, d⟩, hw, hwS⟩ := exists_mem_notMem_of_card_lt_card hlt
  simp only [Pn, mem_filter, mem_product, mem_Icc, mem_insert] at hw hwS
  obtain ⟨⟨h1, hd1, hdN⟩, h2, h3⟩ := hw
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · omega
  · omega
  · omega
  · exact Or.inr ⟨a + d, h2, a + 2 * d, h3, by omega⟩
  · omega
  · exact Or.inl ⟨a, h1, a + 2 * d, h3, by omega⟩
  · exact Or.inr ⟨a + d, h2, a, h1, by omega⟩
  · exact absurd ⟨⟨h1, hd1, hdN⟩, h2, h3⟩ hwS

/-- Step 2: counting `A` against `S + S - S` in `ℤ`. -/
lemma size_count (A S : Finset ℕ) (hne : S.Nonempty)
    (hcov : ∀ y ∈ A, y ∉ S →
      (∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v) ∨ (∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u)) :
    A.card ≤ 3 * (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
      S.image (Nat.cast : ℕ → ℤ)).card := by
  obtain ⟨s0, hs0⟩ := hne
  have memB : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ((u : ℤ) + v - w) ∈
      (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) - S.image (Nat.cast : ℕ → ℤ)) :=
    fun u hu v hv w hw =>
      sub_mem_sub (add_mem_add (mem_image_of_mem _ hu) (mem_image_of_mem _ hv))
        (mem_image_of_mem _ hw)
  have hsub : A ⊆ S ∪ A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v) ∪
      A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u) := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact mem_union_left _ (mem_union_left _ hyS)
    · rcases hcov y hy hyS with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hy, h⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hy, h⟩)
  have c0 : S.card ≤ (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
      S.image (Nat.cast : ℕ → ℤ)).card := by
    refine card_le_card_of_injOn (fun x : ℕ => (x : ℤ)) ?_ ?_
    · intro x hx
      have := memB x hx s0 hs0 s0 hs0
      rw [add_sub_cancel_right] at this
      exact mem_coe.2 this
    · intro x _ y _ h
      simp only at h
      exact_mod_cast h
  have c1 : (A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v)).card ≤
      (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
        S.image (Nat.cast : ℕ → ℤ)).card := by
    refine card_le_card_of_injOn (fun x : ℕ => 2 * (x : ℤ) - s0) ?_ ?_
    · intro x hx
      obtain ⟨_, u, hu, v, hv, h⟩ := mem_filter.1 (mem_coe.1 hx)
      have h' : (2 * (x : ℤ)) = u + v := by exact_mod_cast h
      have := memB u hu v hv s0 hs0
      rw [← h'] at this
      exact mem_coe.2 this
    · intro x _ y _ h
      simp only at h
      omega
  have c2 : (A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u)).card ≤
      (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
        S.image (Nat.cast : ℕ → ℤ)).card := by
    refine card_le_card_of_injOn (fun x : ℕ => (x : ℤ)) ?_ ?_
    · intro x hx
      obtain ⟨_, u, hu, v, hv, h⟩ := mem_filter.1 (mem_coe.1 hx)
      have h' : (u : ℤ) + u - v = x := by omega
      have := memB u hu u hu v hv
      rw [h'] at this
      exact mem_coe.2 this
    · intro x _ y _ h
      simp only at h
      exact_mod_cast h
  calc A.card ≤ (S ∪ A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v) ∪
        A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u)).card := card_le_card hsub
    _ ≤ (S ∪ A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v)).card +
        (A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u)).card := card_union_le _ _
    _ ≤ S.card + (A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, 2 * y = u + v)).card +
        (A.filter (fun y => ∃ u ∈ S, ∃ v ∈ S, y + v = 2 * u)).card := by
      gcongr
      exact card_union_le _ _
    _ ≤ _ := by omega

/-- Step 3: Pluennecke-Ruzsa bound for `S + S - S` from the sumset `X + S`. -/
lemma size_pr (X S : Finset ℕ) (hX : X.Nonempty) :
    (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
      S.image (Nat.cast : ℕ → ℤ)).card * X.card ^ 2
      ≤ ((X ×ˢ S).image (fun w => w.1 + w.2)).card ^ 3 := by
  have hXz : (X.image (Nat.cast : ℕ → ℤ)).Nonempty := hX.image _
  have hXc : (X.image (Nat.cast : ℕ → ℤ)).card = X.card :=
    card_image_of_injective _ Nat.cast_injective
  have hsum : (X.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ)).card ≤
      ((X ×ˢ S).image (fun w => w.1 + w.2)).card := by
    refine (card_le_card ?_).trans (card_image_le (f := (Nat.cast : ℕ → ℤ)))
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hb
    exact mem_image.2 ⟨x + s, mem_image.2 ⟨(x, s), mem_product.2 ⟨hx, hs⟩, rfl⟩, by push_cast; rfl⟩
  have hpr := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hXz (S.image (Nat.cast : ℕ → ℤ)) 2 1
  rw [two_nsmul, one_nsmul, hXc] at hpr
  have hx0 : (X.card : ℚ≥0) ≠ 0 := by exact_mod_cast hX.card_pos.ne'
  have key : ((S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
      S.image (Nat.cast : ℕ → ℤ)).card : ℚ≥0) * (X.card : ℚ≥0) ^ 2 ≤
      (((X ×ˢ S).image (fun w => w.1 + w.2)).card : ℚ≥0) ^ 3 := by
    calc ((S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
          S.image (Nat.cast : ℕ → ℤ)).card : ℚ≥0) * (X.card : ℚ≥0) ^ 2
        ≤ (((X.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ)).card : ℚ≥0) /
            X.card) ^ (2 + 1) * X.card * X.card ^ 2 := by gcongr
      _ = ((X.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ)).card : ℚ≥0) ^ 3 := by
        rw [show (2 + 1 : ℕ) = 3 from rfl, div_pow]
        field_simp
      _ ≤ (((X ×ˢ S).image (fun w => w.1 + w.2)).card : ℚ≥0) ^ 3 := by
        gcongr
  exact_mod_cast key

theorem size_bound (N : ℕ) (A S : Finset ℕ) (hSA : S ⊆ A) (hne : S.Nonempty)
    (hmin : ∀ T ⊆ A, T.Nonempty →
      (S.card + (Pn N S).card) * T.card ^ 3 ≤ (T.card + (Pn N T).card) * S.card ^ 3)
    (hanchor : ∃ X ⊆ S, X.Nonempty ∧
      ((X ×ˢ S).image (fun w => w.1 + w.2)).card ^ 9 ≤ N * S.card ^ 2 * X.card ^ 6) :
    A.card ^ 3 ≤ 27 * N * S.card ^ 2 := by
  obtain ⟨X, -, hXne, hc⟩ := hanchor
  have hcount := size_count A S hne
    (fun y hy hyS => size_witness N A S hSA hne hmin y hy hyS)
  have hpr := size_pr X S hXne
  generalize (S.image (Nat.cast : ℕ → ℤ) + S.image (Nat.cast : ℕ → ℤ) -
    S.image (Nat.cast : ℕ → ℤ)).card = Y at hcount hpr
  generalize ((X ×ˢ S).image (fun w => w.1 + w.2)).card = c at hpr hc
  have hx : 0 < X.card ^ 6 := pow_pos hXne.card_pos 6
  have h1 : Y ^ 3 * X.card ^ 6 ≤ N * S.card ^ 2 * X.card ^ 6 := by
    calc Y ^ 3 * X.card ^ 6 = (Y * X.card ^ 2) ^ 3 := by ring
      _ ≤ (c ^ 3) ^ 3 := Nat.pow_le_pow_left hpr 3
      _ = c ^ 9 := by ring
      _ ≤ _ := hc
  have h2 : Y ^ 3 ≤ N * S.card ^ 2 := Nat.le_of_mul_le_mul_right h1 hx
  calc A.card ^ 3 ≤ (3 * Y) ^ 3 := Nat.pow_le_pow_left hcount 3
    _ = 27 * Y ^ 3 := by ring
    _ ≤ 27 * (N * S.card ^ 2) := Nat.mul_le_mul_left 27 h2
    _ = 27 * N * S.card ^ 2 := by ring


end SizeBound

/-- The anchor branch: the minimiser is large (`size_bound`) and contains a 3-AP-free subset of
proportional size (`free_fraction` with the ternary digit set). -/
theorem anchor_final (N : ℕ) (A S : Finset ℕ) (hA : A ⊆ Icc 1 N) (hSA : S ⊆ A)
    (hne : S.Nonempty)
    (hmin : ∀ T ⊆ A, T.Nonempty →
      (S.card + (Pn N S).card) * T.card ^ 3 ≤ (T.card + (Pn N T).card) * S.card ^ 3)
    (hanchor : ∃ X ⊆ S, X.Nonempty ∧
      ((X ×ˢ S).image (fun w => w.1 + w.2)).card ^ 9 ≤ N * S.card ^ 2 * X.card ^ 6) :
    ∃ U ⊆ S, U.Nonempty ∧ ThreeAPFree (U : Set ℕ) ∧
      A.card ^ 3 ≤ 27 * (3 * 3 ^ 10) ^ 2 * N * U.card ^ 2 := by
  obtain ⟨D, hD, hbig⟩ := digit_set
  have hsize := size_bound N A S hSA hne hmin hanchor
  obtain ⟨U, hUS, hUne, hUfree, hU⟩ := free_fraction N (3 ^ 10) (by positivity) D hD hbig S
    (hSA.trans hA) hne (fun T hT hTne => hmin T (hT.trans hSA) hTne)
  refine ⟨U, hUS, hUne, hUfree, ?_⟩
  have hD0 : 1 ≤ D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · rw [h0] at hbig
      norm_num at hbig
    · exact h0
  have h1 : S.card ≤ 3 * 3 ^ 10 * U.card := le_trans (Nat.le_mul_of_pos_right _ hD0) hU
  calc A.card ^ 3 ≤ 27 * N * S.card ^ 2 := hsize
    _ ≤ 27 * N * (3 * 3 ^ 10 * U.card) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 2)
    _ = 27 * (3 * 3 ^ 10) ^ 2 * N * U.card ^ 2 := by ring

end E142Anchor

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H1_R1.H1 := by
  refine ⟨27 * (3 * 3 ^ 10) ^ 2, ?_⟩
  intro N A hN hA hfree hflat hsize ht hsum hdens hroth hbehr P S hSA hne hmin hdeg hdbl hanchor
  exact E142Anchor.anchor_final N A S hA hSA hne hmin hanchor
