import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1
-- Credit: @cristian-frunze
--
-- Extraction through a cyclic 3-AP-free set D of ZMod m, in the style of Komlos, Sulyok and
-- Szemeredi. Pick a prime p > N and a multiplier lam in [1, p - 1]. Put x in A into the cell
-- floor (2 m (lam x mod p) / p), one of 2 m cells of width p / (2 m). Keep the x whose cell has a
-- fixed parity h and whose half cell index, shifted by theta, lies in D, then keep only the least
-- kept point of each cell: the result B is 3-AP-free, because a progression in B gives a
-- progression of half cell indices modulo m (same parity excludes a carry), so two of its points
-- share a cell. Averaging over lam, theta, h: each x is kept for card D of the 2 m pairs
-- (theta, h), and a pair x < x' shares a cell for at most (p - 1) / m multipliers, so some choice
-- has card A * card D <= 4 m card B. With card A * m ^ 2 <= N * card D ^ 2 this is the claim.

namespace E142Dilate

open Finset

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

/-- Extraction of a 3-AP-free subset through a cyclic 3-AP-free set: dilate by a random unit
modulo a prime `p > N`, cut `ZMod p` into `2 m` cells, keep the points whose cell has a fixed
parity and whose cell index lies in a rotation of `D`, and keep one point per cell. -/
theorem extract (N m : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hne : A.Nonempty) (hm : 0 < m)
    (D : Finset (ZMod m)) (hD : ThreeAPFree (D : Set (ZMod m)))
    (h1 : A.card * m ^ 2 ≤ N * D.card ^ 2) (h2 : N * A.card ≤ m ^ 2) :
    ∃ B ⊆ A, B.Nonempty ∧ (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∉ B) ∧
      A.card ^ 3 ≤ 16 * N * B.card ^ 2 := by
  classical
  haveI : NeZero m := ⟨by omega⟩
  have hn0 : 0 < A.card := Finset.card_pos.mpr hne
  have hnN : A.card ≤ N := by
    have hc := Finset.card_le_card hA
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hnm : A.card ≤ m := by
    by_contra hlt
    have hlt' : m < A.card := Nat.lt_of_not_le hlt
    have h3 : m ^ 2 < A.card ^ 2 := Nat.pow_lt_pow_left hlt' (by norm_num)
    have h4 : A.card ^ 2 ≤ N * A.card := by
      rw [sq]
      exact Nat.mul_le_mul_right _ hnN
    omega
  have hD0 : 0 < D.card := by
    rcases Nat.eq_zero_or_pos D.card with h0 | h0
    · have h0' : N * D.card ^ 2 = 0 := by
        rw [h0]
        ring
      have hpos : 0 < A.card * m ^ 2 := Nat.mul_pos hn0 (by positivity)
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
  obtain ⟨sel, hsel⟩ : ∃ sel : ℕ → ZMod m × ℕ → ℕ → Prop, ∀ lam ω x, sel lam ω x ↔
      (cell lam x % 2 = ω.2 ∧ ((cell lam x / 2 : ℕ) : ZMod m) + ω.1 ∈ D) :=
    ⟨fun lam ω x => cell lam x % 2 = ω.2 ∧ ((cell lam x / 2 : ℕ) : ZMod m) + ω.1 ∈ D,
      fun _ _ _ => Iff.rfl⟩
  have hS0 : ∀ lam x, (W.filter (fun ω => sel lam ω x)).card = D.card := by
    intro lam x
    have e : W.filter (fun ω => sel lam ω x) =
        ((Finset.univ : Finset (ZMod m)) ×ˢ range 2).filter (fun ω : ZMod m × ℕ =>
          cell lam x % 2 = ω.2 ∧ ((cell lam x / 2 : ℕ) : ZMod m) + ω.1 ∈ D) := by
      rw [hW]
      apply Finset.filter_congr
      intro ω _
      exact hsel lam ω x
    rw [e]
    convert count_omega D ((cell lam x / 2 : ℕ) : ZMod m) (cell lam x)
  obtain ⟨Sel, hSel⟩ : ∃ Sel : ℕ → ZMod m × ℕ → Finset ℕ,
      ∀ lam ω, Sel lam ω = A.filter (fun x => sel lam ω x) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0, P0 = (A ×ˢ A).filter (fun q : ℕ × ℕ => q.1 < q.2) := ⟨_, rfl⟩
  obtain ⟨Pair, hPair⟩ : ∃ Pair : ℕ → Finset (ℕ × ℕ),
      ∀ lam, Pair lam = P0.filter (fun q => cell lam q.1 = cell lam q.2) := ⟨_, fun _ => rfl⟩
  obtain ⟨Cl, hCl⟩ : ∃ Cl : ℕ → ZMod m × ℕ → Finset (ℕ × ℕ), ∀ lam ω,
      Cl lam ω = (Pair lam).filter (fun q => sel lam ω q.1 ∧ sel lam ω q.2) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨Lam, hLam⟩ : ∃ Lam, Lam = Icc 1 (p - 1) := ⟨_, rfl⟩
  have hS1 : ∀ lam, ∑ ω ∈ W, (Sel lam ω).card = A.card * D.card := by
    intro lam
    have e : ∀ ω ∈ W, (Sel lam ω).card = (A.filter (fun x => sel lam ω x)).card :=
      fun ω _ => by rw [hSel]
    rw [Finset.sum_congr rfl e]
    refine (sum_card_filter_comm A W (fun x ω => sel lam ω x)).trans ?_
    refine (Finset.sum_congr rfl (fun x _ => hS0 lam x)).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hS2 : ∀ lam, ∑ ω ∈ W, (Cl lam ω).card ≤ (Pair lam).card * D.card := by
    intro lam
    have e : ∀ ω ∈ W, (Cl lam ω).card ≤ ((Pair lam).filter (fun q => sel lam ω q.1)).card := by
      intro ω _
      rw [hCl]
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hq1, hq2.1⟩
    refine le_trans (Finset.sum_le_sum e) (le_of_eq ?_)
    refine (sum_card_filter_comm (Pair lam) W (fun q ω => sel lam ω q.1)).trans ?_
    refine (Finset.sum_congr rfl (fun q _ => hS0 lam q.1)).trans ?_
    rw [Finset.sum_const, smul_eq_mul]
  have hS3 : ∑ lam ∈ Lam, (Pair lam).card =
      ∑ q ∈ P0, (Lam.filter (fun lam => cell lam q.1 = cell lam q.2)).card := by
    have e : ∀ lam ∈ Lam, (Pair lam).card =
        (P0.filter (fun q => cell lam q.1 = cell lam q.2)).card := fun lam _ => by rw [hPair]
    rw [Finset.sum_congr rfl e]
    exact sum_card_filter_comm P0 Lam (fun q lam => cell lam q.1 = cell lam q.2)
  have hS4 : ∀ q ∈ P0,
      m * (Lam.filter (fun lam => cell lam q.1 = cell lam q.2)).card ≤ p - 1 := by
    intro q hq
    rw [hP0] at hq
    obtain ⟨hqA, hlt⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqA
    have b1 := Finset.mem_Icc.mp (hA hq1)
    have b2 := Finset.mem_Icc.mp (hA hq2)
    obtain ⟨d, hd⟩ : ∃ d, d = q.2 - q.1 := ⟨_, rfl⟩
    have hd0 : 0 < d := by omega
    have hdp : d < p := by omega
    have e : q.2 = q.1 + d := by omega
    refine le_trans (Nat.mul_le_mul_left m (Finset.card_le_card ?_))
      (collision_count hp hm hd0 hdp)
    intro lam hlam
    obtain ⟨hlamL, hceq⟩ := Finset.mem_filter.mp hlam
    rw [hLam] at hlamL
    refine Finset.mem_filter.mpr ⟨hlamL, ?_⟩
    rw [hcell, hcell] at hceq
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 = (lam * q.1) % p := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y2, y2 = (lam * q.2) % p := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, r = (lam * d) % p := ⟨_, rfl⟩
    rw [← hy1, ← hy2] at hceq
    rw [← hr]
    have hy1lt : y1 < p := hy1 ▸ Nat.mod_lt _ hp0
    have hrlt : r < p := hr ▸ Nat.mod_lt _ hp0
    have hy2eq : y2 = (y1 + r) % p := by
      rw [hy2, hy1, hr, ← Nat.add_mod, ← Nat.mul_add, ← e]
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
  have hLamc : Lam.card = p - 1 := by
    rw [hLam, Nat.card_Icc]
    omega
  have hWc : W.card = 2 * m := by
    rw [hW, Finset.card_product, Finset.card_univ, ZMod.card, Finset.card_range]
    ring
  obtain ⟨Tcl, hTcldef⟩ : ∃ Tcl, Tcl = ∑ lam ∈ Lam, ∑ ω ∈ W, (Cl lam ω).card := ⟨_, rfl⟩
  have hTcl : m * Tcl ≤ D.card * P0.card * (p - 1) := by
    rw [hTcldef]
    calc m * ∑ lam ∈ Lam, ∑ ω ∈ W, (Cl lam ω).card
        ≤ m * ∑ lam ∈ Lam, (Pair lam).card * D.card :=
          Nat.mul_le_mul_left m (Finset.sum_le_sum (fun lam _ => hS2 lam))
      _ = D.card * (m * ∑ lam ∈ Lam, (Pair lam).card) := by
          rw [← Finset.sum_mul]
          ring
      _ = D.card * ∑ q ∈ P0, m * (Lam.filter (fun lam => cell lam q.1 = cell lam q.2)).card := by
          rw [hS3, Finset.mul_sum]
      _ ≤ D.card * ∑ _q ∈ P0, (p - 1) := Nat.mul_le_mul_left _ (Finset.sum_le_sum hS4)
      _ = D.card * P0.card * (p - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
          ring
  have hP0c : 2 * P0.card ≤ A.card ^ 2 := by
    rw [hP0]
    exact two_lt_pairs A
  have h2T : 2 * Tcl ≤ (p - 1) * (A.card * D.card) := by
    apply Nat.le_of_mul_le_mul_left _ hm
    calc m * (2 * Tcl) = 2 * (m * Tcl) := by ring
      _ ≤ 2 * (D.card * P0.card * (p - 1)) := Nat.mul_le_mul_left 2 hTcl
      _ = D.card * (2 * P0.card) * (p - 1) := by ring
      _ ≤ D.card * (A.card ^ 2) * (p - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP0c)
      _ = D.card * (A.card * A.card) * (p - 1) := by rw [sq]
      _ ≤ D.card * (A.card * m) * (p - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hnm))
      _ = m * ((p - 1) * (A.card * D.card)) := by ring
  have havg : ∑ lam ∈ Lam, ∑ ω ∈ W, (A.card * D.card + 4 * m * (Cl lam ω).card) ≤
      ∑ lam ∈ Lam, ∑ ω ∈ W, 4 * m * (Sel lam ω).card := by
    have eL : ∑ lam ∈ Lam, ∑ ω ∈ W, (A.card * D.card + 4 * m * (Cl lam ω).card) =
        (p - 1) * (2 * m) * (A.card * D.card) + 4 * m * Tcl := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
        hLamc, hWc, ← hTcldef]
      ring
    have eR : ∑ lam ∈ Lam, ∑ ω ∈ W, 4 * m * (Sel lam ω).card =
        4 * m * ((p - 1) * (A.card * D.card)) := by
      simp only [← Finset.mul_sum, hS1, Finset.sum_const, smul_eq_mul, hLamc]
      ring
    rw [eL, eR]
    have h5 := Nat.mul_le_mul_left (2 * m) h2T
    calc (p - 1) * (2 * m) * (A.card * D.card) + 4 * m * Tcl
        = 2 * m * ((p - 1) * (A.card * D.card)) + 2 * m * (2 * Tcl) := by ring
      _ ≤ 2 * m * ((p - 1) * (A.card * D.card)) + 2 * m * ((p - 1) * (A.card * D.card)) :=
          Nat.add_le_add_left h5 _
      _ = 4 * m * ((p - 1) * (A.card * D.card)) := by ring
  have hLne : Lam.Nonempty := by
    rw [hLam]
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩⟩
  have hWne : W.Nonempty := by
    rw [hW]
    exact ⟨(0, 0), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_range.mpr (by norm_num)⟩⟩
  obtain ⟨lam, -, hlam⟩ := Finset.exists_le_of_sum_le hLne havg
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le hWne hlam
  obtain ⟨B, hB⟩ : ∃ B, B = (Sel lam ω).filter
      (fun x => ∀ x' ∈ Sel lam ω, x' < x → cell lam x' ≠ cell lam x) := ⟨_, rfl⟩
  have hSelmem : ∀ x, x ∈ Sel lam ω ↔ x ∈ A ∧ sel lam ω x := by
    intro x
    rw [hSel, Finset.mem_filter]
  have hBS : ∀ x, x ∈ B → x ∈ Sel lam ω := fun x hx => by
    rw [hB] at hx
    exact (Finset.mem_filter.mp hx).1
  have hcard : (Sel lam ω).card ≤ B.card + (Cl lam ω).card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Sel lam ω)
      (fun x => ∀ x' ∈ Sel lam ω, x' < x → cell lam x' ≠ cell lam x)
    have hnon : ((Sel lam ω).filter
        (fun x => ¬ ∀ x' ∈ Sel lam ω, x' < x → cell lam x' ≠ cell lam x)).card ≤
        (Cl lam ω).card := by
      refine le_trans (Finset.card_le_card ?_)
        (Finset.card_image_le (s := Cl lam ω) (f := Prod.snd))
      intro x hx
      obtain ⟨hxS, hxn⟩ := Finset.mem_filter.mp hx
      have hex : ∃ x' ∈ Sel lam ω, x' < x ∧ cell lam x' = cell lam x := by
        by_contra hcon
        apply hxn
        intro x' hx' hlt heq
        exact hcon ⟨x', hx', hlt, heq⟩
      obtain ⟨x', hx'S, hlt, heq⟩ := hex
      rw [Finset.mem_image]
      refine ⟨(x', x), ?_, rfl⟩
      rw [hCl, Finset.mem_filter, hPair, Finset.mem_filter, hP0, Finset.mem_filter,
        Finset.mem_product]
      exact ⟨⟨⟨⟨((hSelmem x').mp hx'S).1, ((hSelmem x).mp hxS).1⟩, hlt⟩, heq⟩,
        ((hSelmem x').mp hx'S).2, ((hSelmem x).mp hxS).2⟩
    rw [← hB] at hsplit
    omega
  have hfree : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∉ B := by
    intro a t ht ha hat ha2t
    have s1 := (hsel lam ω a).mp ((hSelmem a).mp (hBS a ha)).2
    have s2 := (hsel lam ω (a + t)).mp ((hSelmem _).mp (hBS _ hat)).2
    have s3 := (hsel lam ω (a + 2 * t)).mp ((hSelmem _).mp (hBS _ ha2t)).2
    have c1 := hcell_lt lam a
    have c2 := hcell_lt lam (a + t)
    rw [hcell] at s1 s2 s3 c1 c2
    have hmod : ((lam * a) % p + (lam * (a + 2 * t)) % p) % p =
        ((lam * (a + t)) % p + (lam * (a + t)) % p) % p := by
      rw [← Nat.add_mod, ← Nat.add_mod]
      congr 1
      ring
    have hk := ap_cells hp0 (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hmod
      s1.1 s2.1 s3.1
    have heq := hD (Finset.mem_coe.mpr s1.2) (Finset.mem_coe.mpr s2.2) (Finset.mem_coe.mpr s3.2)
      (by linear_combination hk)
    have hkeq := add_right_cancel heq
    have hcelleq : cell lam a = cell lam (a + t) := by
      rw [hcell, hcell]
      exact cell_eq_of_cast_eq hm c1 c2 s1.1 s2.1 hkeq
    have hmin : ∀ x' ∈ Sel lam ω, x' < a + t → cell lam x' ≠ cell lam (a + t) := by
      rw [hB] at hat
      exact (Finset.mem_filter.mp hat).2
    exact hmin a (hBS a ha) (by omega) hcelleq
  have hfinal : A.card * D.card ≤ 4 * m * B.card := by
    have h5 := Nat.mul_le_mul_left (4 * m) hcard
    rw [Nat.mul_add] at h5
    omega
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have h0' : B.card = 0 := by omega
    rw [h0', Nat.mul_zero] at hfinal
    have hpos : 0 < A.card * D.card := Nat.mul_pos hn0 hD0
    omega
  refine ⟨B, ?_, hBne, hfree, final_arith hm h1 hfinal⟩
  intro x hx
  exact ((hSelmem x).mp (hBS x hx)).1

end E142Dilate

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1.H1 := by
  intro N m A hA hne hm D hD h1 h2
  exact E142Dilate.extract N m A hA hne hm D hD h1 h2
