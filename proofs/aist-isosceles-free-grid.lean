import OMAStatements.S_aist_isosceles_free_grid

-- Problem: Largest isosceles-free subsets of the n×n grid
-- Upstream: formal-conjectures statements/aist-isosceles-free-grid.lean:0 (declaration OMA.S_aist_isosceles_free_grid.main)
-- Credit: @tomduenas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_aist_isosceles_free_grid

open OMA.S_aist_isosceles_free_grid

/-- The `0`-indexed `n × n` grid `{0, …, n - 1} × {0, …, n - 1}`. -/
noncomputable def I0 (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n

/-- Coordinatewise dilation by `p` followed by translation by `v`. -/
def scaleShift (p : ℤ) (v : ℤ × ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  (p * a.1 + v.1, p * a.2 + v.2)

/-- `scaleShift` as an embedding when `p ≠ 0`. -/
def scaleShiftEmb (p : ℤ) (hp : p ≠ 0) (v : ℤ × ℤ) : (ℤ × ℤ) ↪ (ℤ × ℤ) where
  toFun := scaleShift p v
  inj' a b h := by
    simp only [scaleShift, Prod.mk.injEq] at h
    ext
    · exact mul_left_cancel₀ hp (add_right_cancel h.1)
    · exact mul_left_cancel₀ hp (add_right_cancel h.2)

@[simp]
lemma scaleShiftEmb_apply (p : ℤ) (hp : p ≠ 0) (v a : ℤ × ℤ) :
    scaleShiftEmb p hp v a = scaleShift p v a := rfl

lemma sqDist_scaleShift (p : ℤ) (v a b : ℤ × ℤ) :
    sqDist (scaleShift p v a) (scaleShift p v b) = p ^ 2 * sqDist a b := by
  simp only [sqDist, scaleShift]
  ring

lemma isoscelesFree_map_scaleShift {A : Finset (ℤ × ℤ)} {p : ℤ} (hp : p ≠ 0) (v : ℤ × ℤ)
    (hA : IsoscelesFree A) : IsoscelesFree (A.map (scaleShiftEmb p hp v)) := by
  intro x hx y hy z hz hxy hxz hyz
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  rcases Finset.mem_map.mp hz with ⟨c, hc, rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg _ h)
  have hac : a ≠ c := fun h => hxz (congrArg _ h)
  have hbc : b ≠ c := fun h => hyz (congrArg _ h)
  simp only [scaleShiftEmb_apply, sqDist_scaleShift]
  intro hEq
  exact hA a ha b hb c hc hab hac hbc (mul_left_cancel₀ (pow_ne_zero 2 hp) hEq)

lemma card_le_C {n : ℕ} {S : Finset (ℤ × ℤ)} (hS : S ⊆ grid n) (hf : IsoscelesFree S) :
    S.card ≤ C n := by
  refine le_csSup ?_ ⟨S, hS, hf, rfl⟩
  refine ⟨(grid n).card, ?_⟩
  rintro k ⟨T, hT, -, rfl⟩
  exact Finset.card_le_card hT

lemma one_le_C {n : ℕ} (hn : 1 ≤ n) : 1 ≤ C n := by
  refine card_le_C (S := {(1, 1)}) ?_ ?_
  · simp only [Finset.singleton_subset_iff, grid, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨le_rfl, Int.ofNat_le.mpr hn⟩, ⟨le_rfl, Int.ofNat_le.mpr hn⟩⟩
  · intro p hp q hq r hr hpq hpr hqr
    simp only [Finset.mem_singleton] at hp hq hr
    exact absurd (hp.trans hq.symm) hpq

lemma card_I0_le_C {n : ℕ} {A : Finset (ℤ × ℤ)} (hA : A ⊆ I0 n) (hf : IsoscelesFree A) :
    A.card ≤ C n := by
  let f := scaleShiftEmb 1 one_ne_zero (1, 1)
  have hmap : A.map f ⊆ grid n := by
    intro z hz
    rcases Finset.mem_map.mp hz with ⟨a, ha, rfl⟩
    have haI := hA ha
    simp only [I0, Finset.mem_product, Finset.mem_Ico] at haI
    simp only [f, scaleShiftEmb_apply, scaleShift, one_mul, grid, Finset.mem_product, Finset.mem_Icc]
    constructor <;> omega
  calc
    A.card = (A.map f).card := (Finset.card_map f).symm
    _ ≤ C n := card_le_C hmap (isoscelesFree_map_scaleShift one_ne_zero (1, 1) hf)

/-! ### Lemma 2.1: Non-midpoint equal-distance triples collapse modulo `p` -/

lemma vec_dot_identity (a b c : ℤ × ℤ) :
    (b.1 - c.1) * (b.1 + c.1 - 2 * a.1) + (b.2 - c.2) * (b.2 + c.2 - 2 * a.2) =
      sqDist a b - sqDist a c := by
  simp only [sqDist]
  ring

lemma not_dvd_of_ne_zero_abs_lt {p : ℕ} {z : ℤ} (hz0 : z ≠ 0) (hzlt : |z| < p) :
    ¬ ((p : ℤ) ∣ z) := by
  rintro ⟨k, rfl⟩
  have hk0 : k ≠ 0 := fun hk => hz0 (by simp [hk])
  have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  rw [abs_mul, abs_of_nonneg hp0] at hzlt
  nlinarith

lemma dvd_other_of_dvd_fst {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hp_bound : 4 * (m + 1) ^ 2 < p)
    {x y : ℤ × ℤ} (hx_ne : x ≠ 0) (hdot : x.1 * y.1 + x.2 * y.2 = 0)
    (hx1 : |x.1| < 2 * (p : ℤ) * m) (hx2 : |x.2| < 2 * (p : ℤ) * m)
    (hx_line : (p : ℤ) ∣ (x.2 - (2 * (m : ℤ) + 1) * x.1))
    (hy_line : (p : ℤ) ∣ (y.2 - (2 * (m : ℤ) + 1) * y.1))
    (hpx1 : (p : ℤ) ∣ x.1) :
    (p : ℤ) ∣ y.1 ∧ (p : ℤ) ∣ y.2 := by
  have hpx2 : (p : ℤ) ∣ x.2 := by
    have hsum := dvd_add hx_line (dvd_mul_of_dvd_right hpx1 (2 * (m : ℤ) + 1))
    simpa only [sub_add_cancel] using hsum
  rcases hpx1 with ⟨w1, hw1⟩
  rcases hpx2 with ⟨w2, hw2⟩
  have hp_pos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hp_ne : (p : ℤ) ≠ 0 := hp_pos.ne'
  have hw_ne : w1 ≠ 0 ∨ w2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hx_ne
    ext <;> simp [hw1, hw2, h.1, h.2]
  have hw1_lt : |w1| < 2 * (m : ℤ) := by
    rw [hw1, abs_mul, abs_of_pos hp_pos] at hx1
    nlinarith
  have hw2_lt : |w2| < 2 * (m : ℤ) := by
    rw [hw2, abs_mul, abs_of_pos hp_pos] at hx2
    nlinarith
  have hwy : w1 * y.1 + w2 * y.2 = 0 := by
    apply mul_left_cancel₀ hp_ne
    calc
      (p : ℤ) * (w1 * y.1 + w2 * y.2) = ((p : ℤ) * w1) * y.1 + ((p : ℤ) * w2) * y.2 := by ring
      _ = x.1 * y.1 + x.2 * y.2 := by rw [← hw1, ← hw2]
      _ = 0 := hdot
  rcases hy_line with ⟨ky, hky⟩
  have hy2_eq : y.2 = (2 * (m : ℤ) + 1) * y.1 + (p : ℤ) * ky := by linarith
  let k : ℤ := w1 + (2 * (m : ℤ) + 1) * w2
  have hk_dvd : (p : ℤ) ∣ k * y.1 := by
    refine ⟨-(w2 * ky), ?_⟩
    have hcalc : k * y.1 + (p : ℤ) * (w2 * ky) = w1 * y.1 + w2 * ((2 * (m : ℤ) + 1) * y.1 + (p : ℤ) * ky) := by
      simp only [k]; ring
    rw [← hy2_eq, hwy] at hcalc
    linarith
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hw1_eq : w1 = -((2 * (m : ℤ) + 1) * w2) := by simp only [k] at hk0; linarith
    rcases eq_or_ne w2 0 with hw2_zero | hw2_nz
    · exact hw_ne.elim (fun h1 => h1 (by simp [hw1_eq, hw2_zero])) (fun h2 => h2 hw2_zero)
    · have hw2_ge : 1 ≤ |w2| := Int.one_le_abs hw2_nz
      have habs : |w1| = (2 * (m : ℤ) + 1) * |w2| := by
        rw [hw1_eq, abs_neg, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * m + 1)]
      nlinarith
  have hk_abs : |k| < (p : ℤ) := by
    have htri : |k| ≤ |w1| + |((2 * (m : ℤ) + 1) * w2)| := abs_add_le w1 _
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * m + 1)] at htri
    have hm_int : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm
    have hp_int : 4 * ((m : ℤ) + 1) ^ 2 < p := by exact_mod_cast hp_bound
    nlinarith
  have hnot_p_k : ¬ ((p : ℤ) ∣ k) := not_dvd_of_ne_zero_abs_lt hk_ne hk_abs
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpy1 : (p : ℤ) ∣ y.1 := (hp_int_prime.dvd_or_dvd hk_dvd).resolve_left hnot_p_k
  have hpy2 : (p : ℤ) ∣ y.2 := by
    rw [hy2_eq]
    exact dvd_add (dvd_mul_of_dvd_right hpy1 _) ⟨ky, rfl⟩
  exact ⟨hpy1, hpy2⟩

lemma lemma2_1 {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hp_bound : 4 * (m + 1) ^ 2 < p)
    (t : ℤ) {a b c : ℤ × ℤ} (ha : a ∈ I0 (p * m)) (hb : b ∈ I0 (p * m)) (hc : c ∈ I0 (p * m))
    (ha_line : (p : ℤ) ∣ (a.2 - (2 * (m : ℤ) + 1) * a.1 - t))
    (hb_line : (p : ℤ) ∣ (b.2 - (2 * (m : ℤ) + 1) * b.1 - t))
    (hc_line : (p : ℤ) ∣ (c.2 - (2 * (m : ℤ) + 1) * c.1 - t))
    (hbc : b ≠ c) (hmid : (b.1 + c.1, b.2 + c.2) ≠ (2 * a.1, 2 * a.2))
    (hsq : sqDist a b = sqDist a c) :
    (p : ℤ) ∣ (a.1 - b.1) ∧ (p : ℤ) ∣ (a.1 - c.1) := by
  let u : ℤ × ℤ := (b.1 - c.1, b.2 - c.2)
  let v : ℤ × ℤ := (b.1 + c.1 - 2 * a.1, b.2 + c.2 - 2 * a.2)
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hbc
    have h1 := congrArg Prod.fst hu0
    have h2 := congrArg Prod.snd hu0
    simp only [u, Prod.fst_zero, Prod.snd_zero] at h1 h2
    ext <;> omega
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hmid
    have h1 := congrArg Prod.fst hv0
    have h2 := congrArg Prod.snd hv0
    simp only [v, Prod.fst_zero, Prod.snd_zero] at h1 h2
    ext <;> omega
  have hdot : u.1 * v.1 + u.2 * v.2 = 0 := by
    simp only [u, v]
    rw [vec_dot_identity, hsq, sub_self]
  simp only [I0, Finset.mem_product, Finset.mem_Ico, Nat.cast_mul] at ha hb hc
  let pm : ℤ := (p : ℤ) * m
  have hu1_lt : |u.1| < 2 * (p : ℤ) * m := by
    rw [mul_assoc]; change |b.1 - c.1| < 2 * pm; simp only [abs_lt]; constructor <;> omega
  have hu2_lt : |u.2| < 2 * (p : ℤ) * m := by
    rw [mul_assoc]; change |b.2 - c.2| < 2 * pm; simp only [abs_lt]; constructor <;> omega
  have hv1_lt : |v.1| < 2 * (p : ℤ) * m := by
    rw [mul_assoc]; change |b.1 + c.1 - 2 * a.1| < 2 * pm; simp only [abs_lt]; constructor <;> omega
  have hv2_lt : |v.2| < 2 * (p : ℤ) * m := by
    rw [mul_assoc]; change |b.2 + c.2 - 2 * a.2| < 2 * pm; simp only [abs_lt]; constructor <;> omega
  let s : ℤ := 2 * (m : ℤ) + 1
  have hu_line : (p : ℤ) ∣ (u.2 - s * u.1) := by
    have h := dvd_sub hb_line hc_line
    have heq : (b.2 - s * b.1 - t) - (c.2 - s * c.1 - t) = u.2 - s * u.1 := by
      simp only [u, s]; ring
    rwa [heq] at h
  have hv_line : (p : ℤ) ∣ (v.2 - s * v.1) := by
    have h := dvd_sub (dvd_add hb_line hc_line) (dvd_mul_of_dvd_right ha_line 2)
    have heq : (b.2 - s * b.1 - t) + (c.2 - s * c.1 - t) - 2 * (a.2 - s * a.1 - t) = v.2 - s * v.1 := by
      simp only [v, s]; ring
    rwa [heq] at h
  have hprod_dvd : (p : ℤ) ∣ (1 + s ^ 2) * (u.1 * v.1) := by
    rcases hu_line with ⟨ku, hku⟩
    rcases hv_line with ⟨kv, hkv⟩
    refine ⟨-(s * u.1 * kv + s * v.1 * ku + (p : ℤ) * ku * kv), ?_⟩
    have hu2_eq : u.2 = s * u.1 + (p : ℤ) * ku := by linarith
    have hv2_eq : v.2 = s * v.1 + (p : ℤ) * kv := by linarith
    have hcalc : u.1 * v.1 + (s * u.1 + (p : ℤ) * ku) * (s * v.1 + (p : ℤ) * kv) = 0 := by
      rw [← hu2_eq, ← hv2_eq, hdot]
    calc
      (1 + s ^ 2) * (u.1 * v.1)
        = (u.1 * v.1 + (s * u.1 + (p : ℤ) * ku) * (s * v.1 + (p : ℤ) * kv)) -
            (p : ℤ) * (s * u.1 * kv + s * v.1 * ku + (p : ℤ) * ku * kv) := by ring
      _ = (p : ℤ) * -(s * u.1 * kv + s * v.1 * ku + (p : ℤ) * ku * kv) := by
          rw [hcalc, zero_sub, mul_neg]
  have hs_pos : (0 : ℤ) < 1 + s ^ 2 := by positivity
  have hs_lt : |1 + s ^ 2| < (p : ℤ) := by
    rw [abs_of_pos hs_pos]
    have hp_int : 4 * ((m : ℤ) + 1) ^ 2 < p := by exact_mod_cast hp_bound
    have hm_int : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm
    simp only [s]
    nlinarith
  have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have huv1_dvd : (p : ℤ) ∣ u.1 * v.1 :=
    (hp_int_prime.dvd_or_dvd hprod_dvd).resolve_left (not_dvd_of_ne_zero_abs_lt hs_pos.ne' hs_lt)
  have huv_both : (p : ℤ) ∣ u.1 ∧ (p : ℤ) ∣ v.1 := by
    rcases hp_int_prime.dvd_or_dvd huv1_dvd with hpu1 | hpv1
    · exact ⟨hpu1, (dvd_other_of_dvd_fst hm hp hp_bound hu_ne hdot hu1_lt hu2_lt hu_line hv_line hpu1).1⟩
    · have hdot' : v.1 * u.1 + v.2 * u.2 = 0 := by linarith
      exact ⟨(dvd_other_of_dvd_fst hm hp hp_bound hv_ne hdot' hv1_lt hv2_lt hv_line hu_line hpv1).1, hpv1⟩
  have h2ab : (p : ℤ) ∣ 2 * (a.1 - b.1) := by
    have h := dvd_add huv_both.1 huv_both.2
    have heq : u.1 + v.1 = -(2 * (a.1 - b.1)) := by simp only [u, v]; ring
    rw [heq, dvd_neg] at h
    exact h
  have h2_abs : |(2 : ℤ)| < p := by
    have hp_int : 4 * ((m : ℤ) + 1) ^ 2 < p := by exact_mod_cast hp_bound
    have hm_int : (1 : ℤ) ≤ m := Int.ofNat_le.mpr hm
    norm_num
    nlinarith
  have hpab : (p : ℤ) ∣ (a.1 - b.1) :=
    (hp_int_prime.dvd_or_dvd h2ab).resolve_left (not_dvd_of_ne_zero_abs_lt (by decide) h2_abs)
  have hpac : (p : ℤ) ∣ (a.1 - c.1) := by
    have heq : a.1 - c.1 = (a.1 - b.1) + u.1 := by simp only [u]; ring
    rw [heq]
    exact dvd_add hpab huv_both.1
  exact ⟨hpab, hpac⟩

/-! ### Lemma 2.2: Base-`B` digit coloring and base-4 labelling -/

/-- Value of a sequence of `N` digits in base `b`. -/
def baseVal (b N : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range N, d i * b ^ i

lemma baseVal_succ_shift (b N : ℕ) (d : ℕ → ℕ) :
    baseVal b (N + 1) d = d 0 + b * baseVal b N (fun i => d (i + 1)) := by
  simp only [baseVal, Finset.sum_range_succ', pow_zero, mul_one, pow_succ']
  rw [Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

lemma baseVal_lt {b N : ℕ} {d : ℕ → ℕ} (_hb : 1 ≤ b) (hd : ∀ i < N, d i < b) :
    baseVal b N d < b ^ N := by
  induction N with
  | zero => simp [baseVal]
  | succ N ih =>
    have hrec : baseVal b (N + 1) d = baseVal b N d + d N * b ^ N :=
      Finset.sum_range_succ (fun i => d i * b ^ i) N
    have hprev := ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have hlast : d N + 1 ≤ b := hd N (Nat.lt_succ_self N)
    rw [hrec, pow_succ']
    calc
      baseVal b N d + d N * b ^ N < b ^ N + d N * b ^ N := Nat.add_lt_add_right hprev _
      _ = (d N + 1) * b ^ N := by ring
      _ ≤ b * b ^ N := Nat.mul_le_mul_right _ hlast

lemma baseVal_digit {b N : ℕ} (hb : 2 ≤ b) {d : ℕ → ℕ} (hd : ∀ i < N, d i < b) :
    ∀ j < N, (baseVal b N d / b ^ j) % b = d j := by
  induction N generalizing d with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hj
    rw [baseVal_succ_shift]
    have hb0 : 0 < b := by omega
    have hd0 : d 0 < b := hd 0 (Nat.zero_lt_succ N)
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [add_comm (d 0), Nat.mul_add_mod, Nat.mod_eq_of_lt hd0]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      have hdiv : (d 0 + b * baseVal b N fun i => d (i + 1)) / b =
          baseVal b N fun i => d (i + 1) := by
        rw [add_comm, Nat.mul_add_div hb0, Nat.div_eq_of_lt hd0, add_zero]
      rw [hdiv]
      exact ih (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi)) j (Nat.lt_of_succ_lt_succ hj)

lemma baseVal_extract {b N : ℕ} (hb : 2 ≤ b) :
    ∀ r, r < b ^ N → baseVal b N (fun i => (r / b ^ i) % b) = r := by
  induction N with
  | zero =>
    intro r hr
    simp only [pow_zero] at hr
    have hr0 : r = 0 := by omega
    simp [baseVal, hr0]
  | succ N ih =>
    intro r hr
    rw [baseVal_succ_shift]
    simp only [pow_zero, Nat.div_one]
    have hb0 : 0 < b := by omega
    have hdiv_lt : r / b < b ^ N := by
      rw [pow_succ'] at hr
      exact Nat.div_lt_of_lt_mul hr
    have hshift : baseVal b N (fun i => (r / b ^ (i + 1)) % b) =
        baseVal b N (fun i => ((r / b) / b ^ i) % b) := by
      simp only [baseVal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hshift, ih (r / b) hdiv_lt, Nat.mod_add_div]

lemma three_mul_baseVal_lt {L : ℕ} {d : ℕ → ℕ} (hd : ∀ i < L, d i ≤ 1) :
    3 * baseVal 4 L d < 4 ^ L := by
  induction L with
  | zero => simp [baseVal]
  | succ L ih =>
    have hrec : baseVal 4 (L + 1) d = baseVal 4 L d + d L * 4 ^ L :=
      Finset.sum_range_succ (fun i => d i * 4 ^ i) L
    have hprev := ih fun i hi => hd i (Nat.lt_succ_of_lt hi)
    have hlast := hd L (Nat.lt_succ_self L)
    rw [hrec, pow_succ']
    nlinarith

lemma exists_pow_four_bounds (q : ℕ) (hq : 1 ≤ q) :
    ∃ L, 4 ^ L ≤ q ∧ q < 4 ^ (L + 1) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h4 : q < 4
    · exact ⟨0, by simpa using hq, by simpa using h4⟩
    · have hq4 : 4 ≤ q := Nat.le_of_not_lt h4
      have hdiv_pos : 1 ≤ q / 4 := by omega
      have hdiv_lt : q / 4 < q := Nat.div_lt_self (by omega) (by norm_num)
      rcases ih (q / 4) hdiv_lt hdiv_pos with ⟨L, hlo, hhi⟩
      refine ⟨L + 1, ?_, ?_⟩
      · rw [pow_succ']
        omega
      · rw [pow_succ']
        omega

/-- Digit `i` of `r` in base `B`. -/
def digitB (B r i : ℕ) : ℕ := (r / B ^ i) % B

/-- Sum of squared base-`B` digits (`32` digits). -/
def sqSum32 (B r : ℕ) : ℕ := ∑ i ∈ Finset.range 32, (digitB B r i) ^ 2

/-- Parity bitmask of the `32` base-`B` digits. -/
def parNum32 (B r : ℕ) : ℕ := baseVal 2 32 (fun i => digitB B r i % 2)

/-- Combined color code for `r < B^32`. -/
def colorCode32 (B r : ℕ) : ℕ := sqSum32 B r * 2 ^ 32 + parNum32 B r

lemma parNum32_lt (B r : ℕ) : parNum32 B r < 2 ^ 32 :=
  baseVal_lt (by norm_num) fun i _ => Nat.mod_lt _ (by norm_num)

lemma colorCode32_div (B r : ℕ) : colorCode32 B r / 2 ^ 32 = sqSum32 B r := by
  rw [colorCode32, add_comm, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt (parNum32_lt B r), zero_add]

lemma colorCode32_mod (B r : ℕ) : colorCode32 B r % 2 ^ 32 = parNum32 B r := by
  rw [colorCode32, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (parNum32_lt B r)]

lemma colorCode32_lt {B r : ℕ} (hB : 2 ≤ B) :
    colorCode32 B r < 2 ^ 32 * (32 * (B - 1) ^ 2 + 1) := by
  have hd_le : ∀ i, digitB B r i ≤ B - 1 := fun i =>
    Nat.le_pred_of_lt (Nat.mod_lt _ (by omega))
  have hsq : sqSum32 B r ≤ 32 * (B - 1) ^ 2 := by
    calc
      sqSum32 B r ≤ ∑ _i ∈ Finset.range 32, (B - 1) ^ 2 :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hd_le i) 2
      _ = 32 * (B - 1) ^ 2 := by simp
  have hpar : parNum32 B r < 2 ^ 32 := parNum32_lt B r
  simp only [colorCode32]
  nlinarith

lemma base4_midpoint_digits {L : ℕ} {a b c : ℕ → ℕ}
    (ha : ∀ i < L, a i ≤ 1) (hb : ∀ i < L, b i ≤ 1) (hc : ∀ i < L, c i ≤ 1)
    (heq : baseVal 4 L a + baseVal 4 L c = 2 * baseVal 4 L b) :
    ∀ i < L, a i = b i ∧ c i = b i := by
  have hsum_val : baseVal 4 L a + baseVal 4 L c = baseVal 4 L (fun i => a i + c i) := by
    simp only [baseVal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hmul_val : 2 * baseVal 4 L b = baseVal 4 L (fun i => 2 * b i) := by
    simp only [baseVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_val, hmul_val] at heq
  intro i hi
  have hlhs := baseVal_digit (b := 4) (N := L) (d := fun j => a j + c j) (by norm_num)
    (fun j hj => by have := ha j hj; have := hc j hj; omega) i hi
  have hrhs := baseVal_digit (b := 4) (N := L) (d := fun j => 2 * b j) (by norm_num)
    (fun j hj => by have := hb j hj; omega) i hi
  rw [heq] at hlhs
  rw [hrhs] at hlhs
  have ha_i := ha i hi
  have hb_i := hb i hi
  have hc_i := hc i hi
  omega

lemma lemma2_2 {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p)
    (hB : 2 ≤ B) (hpB : p ≤ B ^ 32)
    (hq_bound : 4 * (2 ^ 32 * (32 * (B - 1) ^ 2 + 1)) ^ 2 ≤ q) :
    ∃ f : ZMod p → ZMod q,
      ∀ r1 r2 r3 : ZMod p,
        r1 + r3 = 2 * r2 → f r1 + f r3 = 2 * f r2 → r1 = r2 ∧ r3 = r2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  rcases exists_pow_four_bounds q hq.pos with ⟨L, h4L_le, hq_lt⟩
  let Ccnt := 2 ^ 32 * (32 * (B - 1) ^ 2 + 1)
  have hC_lt_pow2 : Ccnt < 2 ^ L := by
    have h4L_sq : (2 ^ L) ^ 2 = 4 ^ L := by
      rw [← Nat.pow_mul, mul_comm L 2, Nat.pow_mul]
    have hsq_lt : Ccnt ^ 2 < (2 ^ L) ^ 2 := by
      have h1 : 4 * Ccnt ^ 2 < 4 ^ (L + 1) := lt_of_le_of_lt hq_bound hq_lt
      rw [pow_succ' 4 L, ← h4L_sq] at h1
      omega
    by_contra hle
    have hpow : (2 ^ L) ^ 2 ≤ Ccnt ^ 2 := Nat.pow_le_pow_left (Nat.le_of_not_lt hle) 2
    omega
  let f : ZMod p → ZMod q := fun r =>
    ((baseVal 4 L (fun i => (colorCode32 B r.val / 2 ^ i) % 2) : ℕ) : ZMod q)
  refine ⟨f, fun z1 z2 z3 hz_ap hf_ap => ?_⟩
  let r1 := z1.val
  let r2 := z2.val
  let r3 := z3.val
  have hr1_lt : r1 < p := ZMod.val_lt z1
  have hr2_lt : r2 < p := ZMod.val_lt z2
  have hr3_lt : r3 < p := ZMod.val_lt z3
  let c1 := colorCode32 B r1
  let c2 := colorCode32 B r2
  let c3 := colorCode32 B r3
  have hc1_lt : c1 < 2 ^ L := lt_trans (colorCode32_lt hB) hC_lt_pow2
  have hc2_lt : c2 < 2 ^ L := lt_trans (colorCode32_lt hB) hC_lt_pow2
  have hc3_lt : c3 < 2 ^ L := lt_trans (colorCode32_lt hB) hC_lt_pow2
  let l1 := baseVal 4 L (fun i => (c1 / 2 ^ i) % 2)
  let l2 := baseVal 4 L (fun i => (c2 / 2 ^ i) % 2)
  let l3 := baseVal 4 L (fun i => (c3 / 2 ^ i) % 2)
  have hl1_lt : 3 * l1 < q := lt_of_lt_of_le
    (three_mul_baseVal_lt fun i _ => by omega) h4L_le
  have hl2_lt : 3 * l2 < q := lt_of_lt_of_le
    (three_mul_baseVal_lt fun i _ => by omega) h4L_le
  have hl3_lt : 3 * l3 < q := lt_of_lt_of_le
    (three_mul_baseVal_lt fun i _ => by omega) h4L_le
  have hmod_l : ((l1 + l3 : ℕ) : ZMod q) = ((2 * l2 : ℕ) : ZMod q) := by
    push_cast
    simpa [f, l1, l2, l3, c1, c2, c3, r1, r2, r3] using hf_ap
  have hnat_l : l1 + l3 = 2 * l2 := by
    have hq1 : l1 + l3 < q := by omega
    have hq2 : 2 * l2 < q := by omega
    rw [ZMod.natCast_eq_natCast_iff] at hmod_l
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] using hmod_l
  have hdigs := base4_midpoint_digits
    (fun i _ => by omega) (fun i _ => by omega) (fun i _ => by omega) hnat_l
  have hc1_eq : c1 = c2 := by
    rw [← baseVal_extract (b := 2) (N := L) le_rfl c1 hc1_lt,
        ← baseVal_extract (b := 2) (N := L) le_rfl c2 hc2_lt]
    exact Finset.sum_congr rfl fun i hi => by
      have hiL := Finset.mem_range.mp hi
      dsimp only
      rw [(hdigs i hiL).1]
  have hc3_eq : c3 = c2 := by
    rw [← baseVal_extract (b := 2) (N := L) le_rfl c3 hc3_lt,
        ← baseVal_extract (b := 2) (N := L) le_rfl c2 hc2_lt]
    exact Finset.sum_congr rfl fun i hi => by
      have hiL := Finset.mem_range.mp hi
      dsimp only
      rw [(hdigs i hiL).2]
  have hc13 : c1 = c3 := hc1_eq.trans hc3_eq.symm
  have hsq13 : sqSum32 B r1 = sqSum32 B r3 := by
    have h := congrArg (· / 2 ^ 32) hc13
    change colorCode32 B r1 / 2 ^ 32 = colorCode32 B r3 / 2 ^ 32 at h
    rwa [colorCode32_div, colorCode32_div] at h
  have hpar13 : parNum32 B r1 = parNum32 B r3 := by
    have h := congrArg (· % 2 ^ 32) hc13
    change colorCode32 B r1 % 2 ^ 32 = colorCode32 B r3 % 2 ^ 32 at h
    rwa [colorCode32_mod, colorCode32_mod] at h
  have hpar_i : ∀ i < 32, digitB B r1 i % 2 = digitB B r3 i % 2 := by
    intro i hi
    have hdig1 := baseVal_digit (b := 2) (N := 32) (d := fun j => digitB B r1 j % 2) le_rfl
      (fun j _ => Nat.mod_lt _ (by norm_num)) i hi
    have hdig3 := baseVal_digit (b := 2) (N := 32) (d := fun j => digitB B r3 j % 2) le_rfl
      (fun j _ => Nat.mod_lt _ (by norm_num)) i hi
    change (parNum32 B r1 / 2 ^ i) % 2 = digitB B r1 i % 2 at hdig1
    change (parNum32 B r3 / 2 ^ i) % 2 = digitB B r3 i % 2 at hdig3
    rw [← hdig1, ← hdig3, hpar13]
  let avgD : ℕ → ℕ := fun i => (digitB B r1 i + digitB B r3 i) / 2
  have havg_lt_B : ∀ i < 32, avgD i < B := by
    intro i _
    have h1 : digitB B r1 i < B := Nat.mod_lt _ (by omega)
    have h3 : digitB B r3 i < B := Nat.mod_lt _ (by omega)
    simp only [avgD]
    omega
  let avg : ℕ := baseVal B 32 avgD
  have h2avg : 2 * avg = r1 + r3 := by
    have hr1_eq : baseVal B 32 (digitB B r1) = r1 :=
      baseVal_extract hB r1 (lt_of_lt_of_le hr1_lt hpB)
    have hr3_eq : baseVal B 32 (digitB B r3) = r3 :=
      baseVal_extract hB r3 (lt_of_lt_of_le hr3_lt hpB)
    calc
      2 * avg = ∑ i ∈ Finset.range 32, (2 * avgD i) * B ^ i := by
        simp only [avg, baseVal, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.range 32, (digitB B r1 i + digitB B r3 i) * B ^ i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpe := hpar_i i (Finset.mem_range.mp hi)
        have heq2 : 2 * avgD i = digitB B r1 i + digitB B r3 i := by simp only [avgD]; omega
        rw [heq2]
      _ = baseVal B 32 (digitB B r1) + baseVal B 32 (digitB B r3) := by
        simp only [baseVal, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = r1 + r3 := by rw [hr1_eq, hr3_eq]
  have havg_lt_p : avg < p := by omega
  have havg_mod_r2 : (avg : ZMod p) = (r2 : ZMod p) := by
    have h2mod : ((2 : ℕ) : ZMod p) * (avg : ZMod p) = ((2 : ℕ) : ZMod p) * (r2 : ZMod p) := by
      have hcast : ((2 * avg : ℕ) : ZMod p) = ((r1 + r3 : ℕ) : ZMod p) := by rw [h2avg]
      push_cast at hcast
      have hz1 : (r1 : ZMod p) = z1 := ZMod.natCast_zmod_val z1
      have hz2 : (r2 : ZMod p) = z2 := ZMod.natCast_zmod_val z2
      have hz3 : (r3 : ZMod p) = z3 := ZMod.natCast_zmod_val z3
      rw [hz1, hz3, hz_ap, ← hz2] at hcast
      simpa only [Nat.cast_ofNat] using hcast
    have h2ne : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      exact absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
    exact mul_left_cancel₀ h2ne h2mod
  have havg_eq_r2 : avg = r2 := by
    rw [ZMod.natCast_eq_natCast_iff] at havg_mod_r2
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt havg_lt_p, Nat.mod_eq_of_lt hr2_lt] using havg_mod_r2
  have hd2_eq : ∀ i < 32, digitB B r2 i = avgD i := by
    intro i hi
    rw [← havg_eq_r2]
    exact baseVal_digit hB havg_lt_B i hi
  have hdiff_sum_zero :
      ∑ i ∈ Finset.range 32, ((digitB B r1 i : ℤ) - (digitB B r3 i : ℤ)) ^ 2 = 0 := by
    have hmid_terms : ∑ i ∈ Finset.range 32, ((digitB B r1 i : ℤ) + (digitB B r3 i : ℤ)) ^ 2 =
        4 * (sqSum32 B r2 : ℤ) := by
      have hsub : ∀ i ∈ Finset.range 32,
          ((digitB B r1 i : ℤ) + (digitB B r3 i : ℤ)) ^ 2 = 4 * (digitB B r2 i : ℤ) ^ 2 := by
        intro i hi
        have hi32 := Finset.mem_range.mp hi
        have hpe := hpar_i i hi32
        have hdi := hd2_eq i hi32
        have h2i : (2 : ℤ) * (digitB B r2 i : ℤ) = (digitB B r1 i : ℤ) + (digitB B r3 i : ℤ) := by
          simp only [hdi, avgD]; omega
        calc
          ((digitB B r1 i : ℤ) + (digitB B r3 i : ℤ)) ^ 2 =
              ((2 : ℤ) * (digitB B r2 i : ℤ)) ^ 2 := by rw [h2i]
          _ = 4 * (digitB B r2 i : ℤ) ^ 2 := by ring
      rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
      simp only [sqSum32, Nat.cast_sum, Nat.cast_pow]
    have hsq_sum_id :
        ∑ i ∈ Finset.range 32, ((digitB B r1 i : ℤ) - (digitB B r3 i : ℤ)) ^ 2 +
          ∑ i ∈ Finset.range 32, ((digitB B r1 i : ℤ) + (digitB B r3 i : ℤ)) ^ 2 =
          2 * (sqSum32 B r1 : ℤ) + 2 * (sqSum32 B r3 : ℤ) := by
      simp only [sqSum32, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsq2 : sqSum32 B r2 = sqSum32 B r1 := by
      have h := congrArg (· / 2 ^ 32) hc1_eq.symm
      change colorCode32 B r2 / 2 ^ 32 = colorCode32 B r1 / 2 ^ 32 at h
      rwa [colorCode32_div, colorCode32_div] at h
    have h1 : (sqSum32 B r1 : ℤ) = (sqSum32 B r3 : ℤ) := by exact_mod_cast hsq13
    have h2 : (sqSum32 B r2 : ℤ) = (sqSum32 B r1 : ℤ) := by exact_mod_cast hsq2
    linarith [hmid_terms, hsq_sum_id, h1, h2]
  have hd13_eq : ∀ i < 32, digitB B r1 i = digitB B r3 i := by
    intro i hi
    have hterm : ((digitB B r1 i : ℤ) - (digitB B r3 i : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hdiff_sum_zero i
        (Finset.mem_range.mpr hi)
    have hdiff0 : (digitB B r1 i : ℤ) - (digitB B r3 i : ℤ) = 0 := sq_eq_zero_iff.mp hterm
    omega
  have hr13 : r1 = r3 := by
    rw [← baseVal_extract hB r1 (lt_of_lt_of_le hr1_lt hpB),
        ← baseVal_extract hB r3 (lt_of_lt_of_le hr3_lt hpB)]
    exact Finset.sum_congr rfl fun i hi => by
      dsimp only
      change digitB B r1 i * B ^ i = digitB B r3 i * B ^ i
      rw [hd13_eq i (Finset.mem_range.mp hi)]
  have hr12 : r1 = r2 := by omega
  have hz1_eq : z1 = (r1 : ZMod p) := (ZMod.natCast_zmod_val z1).symm
  have hz2_eq : z2 = (r2 : ZMod p) := (ZMod.natCast_zmod_val z2).symm
  have hz3_eq : z3 = (r3 : ZMod p) := (ZMod.natCast_zmod_val z3).symm
  constructor
  · rw [hz1_eq, hz2_eq, hr12]
  · rw [hz3_eq, hz2_eq, ← hr13, hr12]

/-! ### Prime choice and polynomial bounds for `n ≥ 2^1024` -/

lemma lt_of_pow_lt {a b k : ℕ} (_hk : k ≠ 0) (h : a ^ k < b ^ k) : a < b := by
  by_contra hle
  exact absurd (Nat.pow_le_pow_left (Nat.le_of_not_lt hle) k) h.not_ge

lemma three_le_of_pow1024 {n : ℕ} (hn0 : 2 ^ 1024 ≤ n) : 3 ≤ n :=
  le_trans (show 3 ≤ 2 ^ 2 by decide)
    (le_trans (Nat.pow_le_pow_right (Nat.le_succ 1) (by decide : 2 ≤ 1024)) hn0)

/-- Integer floor of `n^(3/4)`. -/
def uBound (n : ℕ) : ℕ := Nat.sqrt (Nat.sqrt (n ^ 3))

lemma uBound_pow_four_le (n : ℕ) : uBound n ^ 4 ≤ n ^ 3 := by
  let s := Nat.sqrt (n ^ 3)
  have h1 : s ^ 2 ≤ n ^ 3 := by simpa [sq] using Nat.sqrt_le (n ^ 3)
  have h2 : (Nat.sqrt s) ^ 2 ≤ s := by simpa [sq] using Nat.sqrt_le s
  calc
    uBound n ^ 4 = ((Nat.sqrt s) ^ 2) ^ 2 := by simp only [uBound, s]; ring
    _ ≤ s ^ 2 := Nat.pow_le_pow_left h2 2
    _ ≤ n ^ 3 := h1

lemma lt_uBound_succ_pow_four (n : ℕ) : n ^ 3 < (uBound n + 1) ^ 4 := by
  let s := Nat.sqrt (n ^ 3)
  have h1 : n ^ 3 < (s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt (n ^ 3)
  have h2 : s + 1 ≤ (Nat.sqrt s + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt s
  calc
    n ^ 3 < (s + 1) ^ 2 := h1
    _ ≤ ((Nat.sqrt s + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
    _ = (uBound n + 1) ^ 4 := by simp only [uBound, s]; ring

lemma two_le_uBound {n : ℕ} (hn : 3 ≤ n) : 2 ≤ uBound n := by
  by_contra h
  have hu : uBound n + 1 ≤ 2 := by omega
  have h1 : n ^ 3 < 2 ^ 4 := lt_of_lt_of_le (lt_uBound_succ_pow_four n) (Nat.pow_le_pow_left hu 4)
  have h2 : 3 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
  omega

lemma uBound_lt {n : ℕ} (hn : 2 ≤ n) : uBound n < n := by
  have h1 : uBound n ^ 4 ≤ n ^ 3 := uBound_pow_four_le n
  have h2 : n ^ 3 < n ^ 4 := by
    have hn3 : 0 < n ^ 3 := by positivity
    calc
      n ^ 3 = n ^ 3 * 1 := (mul_one _).symm
      _ < n ^ 3 * n := Nat.mul_lt_mul_of_pos_left hn hn3
      _ = n ^ 4 := by ring
  exact lt_of_pow_lt (by norm_num) (lt_of_le_of_lt h1 h2)

/-- Canonical prime `p` with `uBound n / 2 < p ≤ uBound n` for `n ≥ 3`. -/
noncomputable def pOf (n : ℕ) (hn : 3 ≤ n) : ℕ :=
  Classical.choose (Nat.bertrand (uBound n / 2) (by have := two_le_uBound hn; omega))

lemma pOf_spec {n : ℕ} (hn : 3 ≤ n) :
    (pOf n hn).Prime ∧ uBound n / 2 < pOf n hn ∧ pOf n hn ≤ 2 * (uBound n / 2) :=
  Classical.choose_spec (Nat.bertrand (uBound n / 2) (by have := two_le_uBound hn; omega))

lemma pOf_prime {n : ℕ} (hn : 3 ≤ n) : (pOf n hn).Prime := (pOf_spec hn).1

lemma pOf_le_uBound {n : ℕ} (hn : 3 ≤ n) : pOf n hn ≤ uBound n :=
  le_trans (pOf_spec hn).2.2 (by omega)

lemma pOf_lt {n : ℕ} (hn : 3 ≤ n) : pOf n hn < n :=
  lt_of_le_of_lt (pOf_le_uBound hn) (uBound_lt (by omega))

lemma two_le_pOf {n : ℕ} (hn : 3 ≤ n) : 2 ≤ pOf n hn := (pOf_prime hn).two_le

lemma pOf_pow_four_le {n : ℕ} (hn : 3 ≤ n) : (pOf n hn) ^ 4 ≤ n ^ 3 :=
  le_trans (Nat.pow_le_pow_left (pOf_le_uBound hn) 4) (uBound_pow_four_le n)

lemma sixteen_pOf_pow_four_gt {n : ℕ} (hn : 3 ≤ n) : n ^ 3 < 16 * (pOf n hn) ^ 4 := by
  have h1 : uBound n + 1 ≤ 2 * pOf n hn := by have := (pOf_spec hn).2.1; omega
  have h2 : (uBound n + 1) ^ 4 ≤ (2 * pOf n hn) ^ 4 := Nat.pow_le_pow_left h1 4
  have h3 : (2 * pOf n hn) ^ 4 = 16 * (pOf n hn) ^ 4 := by ring
  exact lt_of_lt_of_le (lt_uBound_succ_pow_four n) (h3 ▸ h2)

lemma m_succ_pow_four_gt {n : ℕ} (hn : 3 ≤ n) : n < (n / pOf n hn + 1) ^ 4 := by
  have hp_pos : 0 < pOf n hn := (pOf_prime hn).pos
  have hn_lt : n < pOf n hn * (n / pOf n hn + 1) := by
    have := Nat.div_add_mod n (pOf n hn)
    have := Nat.mod_lt n hp_pos
    nlinarith
  have hn_pow : n ^ 4 < (pOf n hn * (n / pOf n hn + 1)) ^ 4 := Nat.pow_lt_pow_left hn_lt (by norm_num)
  have hmul : (pOf n hn * (n / pOf n hn + 1)) ^ 4 = pOf n hn ^ 4 * (n / pOf n hn + 1) ^ 4 := by ring
  rw [hmul] at hn_pow
  have hle : pOf n hn ^ 4 * (n / pOf n hn + 1) ^ 4 ≤ n ^ 3 * (n / pOf n hn + 1) ^ 4 :=
    Nat.mul_le_mul_right _ (pOf_pow_four_le hn)
  have h4 : n ^ 3 * n < n ^ 3 * (n / pOf n hn + 1) ^ 4 := by
    have heq : n ^ 4 = n ^ 3 * n := by ring
    rw [← heq]
    exact lt_of_lt_of_le hn_pow hle
  exact Nat.lt_of_mul_lt_mul_left h4

lemma three_le_m {n : ℕ} (hn0 : 2 ^ 1024 ≤ n) :
    3 ≤ n / pOf n (three_le_of_pow1024 hn0) := by
  have hn3 := three_le_of_pow1024 hn0
  by_contra hm
  have hm1 : n / pOf n hn3 + 1 ≤ 3 := by omega
  have h1 : n < 3 ^ 4 := lt_of_lt_of_le (m_succ_pow_four_gt hn3) (Nat.pow_le_pow_left hm1 4)
  have h7 : 3 ^ 4 ≤ 2 ^ 1024 :=
    le_trans (show 3 ^ 4 ≤ 2 ^ 7 by decide)
      (Nat.pow_le_pow_right (Nat.le_succ 1) (by decide : 7 ≤ 1024))
  exact absurd (lt_of_le_of_lt hn0 h1) h7.not_gt

lemma sixteen_m_pow_four_gt {n : ℕ} (hn0 : 2 ^ 1024 ≤ n) :
    n < 16 * (n / pOf n (three_le_of_pow1024 hn0)) ^ 4 := by
  have hm3 := three_le_m hn0
  have h1 : n / pOf n (three_le_of_pow1024 hn0) + 1 ≤ 2 * (n / pOf n (three_le_of_pow1024 hn0)) := by
    omega
  have h2 : (n / pOf n (three_le_of_pow1024 hn0) + 1) ^ 4 ≤
      16 * (n / pOf n (three_le_of_pow1024 hn0)) ^ 4 := by
    calc
      (n / pOf n (three_le_of_pow1024 hn0) + 1) ^ 4 ≤
          (2 * (n / pOf n (three_le_of_pow1024 hn0))) ^ 4 := Nat.pow_le_pow_left h1 4
      _ = 16 * (n / pOf n (three_le_of_pow1024 hn0)) ^ 4 := by ring
  exact lt_of_lt_of_le (m_succ_pow_four_gt (three_le_of_pow1024 hn0)) h2

lemma m_pow_four_lt_sixteen_n {n : ℕ} (hn0 : 2 ^ 1024 ≤ n) :
    (n / pOf n (three_le_of_pow1024 hn0)) ^ 4 < 16 * n := by
  let hn3 := three_le_of_pow1024 hn0
  have hpm : pOf n hn3 * (n / pOf n hn3) ≤ n := Nat.mul_div_le n (pOf n hn3)
  have h4 : (pOf n hn3) ^ 4 * (n / pOf n hn3) ^ 4 ≤ n ^ 4 := by
    calc
      (pOf n hn3) ^ 4 * (n / pOf n hn3) ^ 4 = (pOf n hn3 * (n / pOf n hn3)) ^ 4 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hpm 4
  have hm_pos : 0 < (n / pOf n hn3) ^ 4 := by
    have := three_le_m hn0
    positivity
  have hmul : n ^ 3 * (n / pOf n hn3) ^ 4 < 16 * (pOf n hn3) ^ 4 * (n / pOf n hn3) ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (sixteen_pOf_pow_four_gt hn3) hm_pos
  have hmul2 : 16 * (pOf n hn3) ^ 4 * (n / pOf n hn3) ^ 4 ≤ n ^ 3 * (16 * n) := by
    calc
      16 * (pOf n hn3) ^ 4 * (n / pOf n hn3) ^ 4
        = 16 * ((pOf n hn3) ^ 4 * (n / pOf n hn3) ^ 4) := by ring
      _ ≤ 16 * n ^ 4 := Nat.mul_le_mul_left 16 h4
      _ = n ^ 3 * (16 * n) := by ring
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hmul hmul2)

lemma large_step_inequalities {n : ℕ} (hn0 : 2 ^ 1024 ≤ n) :
    let hn3 := three_le_of_pow1024 hn0
    let p := pOf n hn3
    let m := n / p
    let hm3 : 3 ≤ m := three_le_m hn0
    let q := pOf m hm3
    4 * (m + 1) ^ 2 < p ∧
      2 < p ∧
      q < p ∧
      ∃ B : ℕ, 2 ≤ B ∧ p ≤ B ^ 32 ∧ 4 * (2 ^ 32 * (32 * (B - 1) ^ 2 + 1)) ^ 2 ≤ q := by
  intro hn3 p m hm3 q
  have hm_lt16 : m ^ 4 < 16 * n := m_pow_four_lt_sixteen_n hn0
  have hp16 : n ^ 3 < 16 * p ^ 4 := sixteen_pOf_pow_four_gt hn3
  have hp4_le : p ^ 4 ≤ n ^ 3 := pOf_pow_four_le hn3
  have hm16 : n < 16 * m ^ 4 := sixteen_m_pow_four_gt hn0
  have hq4_le : q ^ 4 ≤ m ^ 3 := pOf_pow_four_le hm3
  have hq16 : m ^ 3 < 16 * q ^ 4 := sixteen_pOf_pow_four_gt hm3
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hn0
  have hn_ge28 : 2 ^ 28 ≤ n :=
    le_trans (Nat.pow_le_pow_right (Nat.le_succ 1) (by decide : 28 ≤ 1024)) hn0
  have h_4m1 : 4 * (m + 1) ^ 2 < p := by
    have hm2m_1 : m + 1 ≤ 2 * m := by omega
    have hm2m_sq : (m + 1) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hm2m_1 2
    have hm2m : 4 * (m + 1) ^ 2 ≤ 16 * m ^ 2 := by linarith [hm2m_sq]
    have hpow4 : (4 * (m + 1) ^ 2) ^ 4 < 2 ^ 24 * n ^ 2 := by
      calc
        (4 * (m + 1) ^ 2) ^ 4 ≤ (16 * m ^ 2) ^ 4 := Nat.pow_le_pow_left hm2m 4
        _ = 2 ^ 16 * (m ^ 4) ^ 2 := by ring
        _ < 2 ^ 16 * (16 * n) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt16 (by norm_num)) (by positivity)
        _ = 2 ^ 24 * n ^ 2 := by ring
    have hpow4_16 : 16 * (4 * (m + 1) ^ 2) ^ 4 < 16 * p ^ 4 := by
      calc
        16 * (4 * (m + 1) ^ 2) ^ 4 < 16 * (2 ^ 24 * n ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hpow4 (by norm_num)
        _ = 2 ^ 28 * n ^ 2 := by ring
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_right (n ^ 2) hn_ge28
        _ = n ^ 3 := by ring
        _ < 16 * p ^ 4 := hp16
    exact lt_of_pow_lt (by norm_num) (Nat.lt_of_mul_lt_mul_left hpow4_16)
  have hp2 : 2 < p := by
    have hsq1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
    linarith [hsq1, h_4m1]
  have hqp : q < p := by
    have hq_16 : 2 ^ 16 * q ^ 16 < 2 ^ 28 * n ^ 3 := by
      calc
        2 ^ 16 * q ^ 16 = 2 ^ 16 * (q ^ 4) ^ 4 := by ring
        _ ≤ 2 ^ 16 * (m ^ 3) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq4_le 4)
        _ = 2 ^ 16 * (m ^ 4) ^ 3 := by ring
        _ < 2 ^ 16 * (16 * n) ^ 3 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt16 (by norm_num)) (by positivity)
        _ = 2 ^ 28 * n ^ 3 := by ring
    have hp_16 : n ^ 12 < 2 ^ 16 * p ^ 16 := by
      calc
        n ^ 12 = (n ^ 3) ^ 4 := by ring
        _ < (16 * p ^ 4) ^ 4 := Nat.pow_lt_pow_left hp16 (by norm_num)
        _ = 2 ^ 16 * p ^ 16 := by ring
    have hn_9 : 2 ^ 28 * n ^ 3 ≤ n ^ 12 := by
      calc
        2 ^ 28 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hn_ge28
        _ = n ^ 4 := by ring
        _ ≤ n ^ 12 := Nat.pow_le_pow_right hn_pos (by norm_num)
    exact lt_of_pow_lt (by norm_num)
      (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hq_16 (le_trans hn_9 hp_16.le)))
  have hBex : ∃ B : ℕ, p ≤ B ^ 32 := ⟨p, Nat.le_self_pow (by norm_num) p⟩
  classical
  let B := Nat.find hBex
  have hpB : p ≤ B ^ 32 := Nat.find_spec hBex
  have hB2 : 2 ≤ B := by
    by_contra h
    have hB1 : B ≤ 1 := by omega
    have : p ≤ 1 ^ 32 := le_trans hpB (Nat.pow_le_pow_left hB1 32)
    omega
  have hBm1 : (B - 1) ^ 32 < p := by
    have hlt : B - 1 < B := by omega
    exact Nat.lt_of_not_ge (Nat.find_min hBex hlt)
  let Ccnt := 2 ^ 32 * (32 * (B - 1) ^ 2 + 1)
  have hC_ub : 4 * Ccnt ^ 2 ≤ 2 ^ 78 * (B - 1) ^ 4 := by
    have hB1_pos : 1 ≤ B - 1 := by omega
    have h33 : 32 * (B - 1) ^ 2 + 1 ≤ 64 * (B - 1) ^ 2 := by
      have : 1 ≤ 32 * (B - 1) ^ 2 := by nlinarith
      omega
    have hC1 : Ccnt ≤ 2 ^ 38 * (B - 1) ^ 2 := by
      calc
        Ccnt = 2 ^ 32 * (32 * (B - 1) ^ 2 + 1) := rfl
        _ ≤ 2 ^ 32 * (64 * (B - 1) ^ 2) := Nat.mul_le_mul_left _ h33
        _ = 2 ^ 38 * (B - 1) ^ 2 := by ring
    calc
      4 * Ccnt ^ 2 ≤ 4 * (2 ^ 38 * (B - 1) ^ 2) ^ 2 :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hC1 2)
      _ = 2 ^ 78 * (B - 1) ^ 4 := by ring
  have hBm1_128 : (B - 1) ^ 128 < n ^ 3 := by
    calc
      (B - 1) ^ 128 = ((B - 1) ^ 32) ^ 4 := by ring
      _ < p ^ 4 := Nat.pow_lt_pow_left hBm1 (by norm_num)
      _ ≤ n ^ 3 := hp4_le
  have hC_32 : 2 ^ 56 * (4 * Ccnt ^ 2) ^ 32 < 2 ^ 2552 * n ^ 3 := by
    have h1 : 2 ^ 56 * (4 * Ccnt ^ 2) ^ 32 ≤ 2 ^ 56 * (2 ^ 78 * (B - 1) ^ 4) ^ 32 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC_ub 32)
    have he1 : 78 * 32 = 2496 := by decide
    have he2 : 56 + 2496 = 2552 := by decide
    have he3 : 4 * 32 = 128 := by decide
    have h2 : 2 ^ 56 * (2 ^ 78 * (B - 1) ^ 4) ^ 32 = 2 ^ 2552 * (B - 1) ^ 128 := by
      rw [mul_pow, ← pow_mul 2 78 32, ← pow_mul (B - 1) 4 32, he1, he3, ← mul_assoc, ← pow_add, he2]
    have h3 : 2 ^ 2552 * (B - 1) ^ 128 < 2 ^ 2552 * n ^ 3 :=
      Nat.mul_lt_mul_of_pos_left hBm1_128 (Nat.pow_pos (by decide : 0 < 2))
    rw [h2] at h1
    exact lt_of_le_of_lt h1 h3
  have hq_32 : n ^ 6 < 2 ^ 56 * q ^ 32 := by
    have hq_16' : n ^ 3 < 2 ^ 28 * q ^ 16 := by
      calc
        n ^ 3 < (16 * m ^ 4) ^ 3 := Nat.pow_lt_pow_left hm16 (by norm_num)
        _ = 2 ^ 12 * (m ^ 3) ^ 4 := by ring
        _ < 2 ^ 12 * (16 * q ^ 4) ^ 4 :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hq16 (by norm_num)) (by positivity)
        _ = 2 ^ 28 * q ^ 16 := by ring
    calc
      n ^ 6 = (n ^ 3) ^ 2 := by ring
      _ < (2 ^ 28 * q ^ 16) ^ 2 := Nat.pow_lt_pow_left hq_16' (by norm_num)
      _ = 2 ^ 56 * q ^ 32 := by ring
  have hn3_ge : 2 ^ 2552 ≤ n ^ 3 := by
    have h1 : 2 ^ 2552 ≤ 2 ^ 3072 :=
      Nat.pow_le_pow_right (Nat.le_succ 1) (by decide : 2552 ≤ 3072)
    have he4 : 1024 * 3 = 3072 := by decide
    have h2 : (2 ^ 1024) ^ 3 = 2 ^ 3072 := by rw [← pow_mul, he4]
    have h3 : (2 ^ 1024) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn0 3
    rw [h2] at h3
    exact le_trans h1 h3
  have hn6_ge : 2 ^ 2552 * n ^ 3 ≤ n ^ 6 := by
    calc
      2 ^ 2552 * n ^ 3 ≤ n ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ hn3_ge
      _ = n ^ 6 := by ring
  have hCq_lt : 4 * Ccnt ^ 2 < q :=
    lt_of_pow_lt (by norm_num)
      (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (lt_of_lt_of_le hC_32 hn6_ge) hq_32.le))
  exact ⟨h_4m1, hp2, hqp, B, hB2, hpB, hCq_lt.le⟩

/-! ### Strong induction and final linear lower bound -/

lemma scaleShift_mem_I0 {p m : ℕ} {v a : ℤ × ℤ} (ha : a ∈ I0 m)
    (hv1 : 0 ≤ v.1) (hv1' : v.1 < p) (hv2 : 0 ≤ v.2) (hv2' : v.2 < p) :
    scaleShift (p : ℤ) v a ∈ I0 (p * m) := by
  simp only [I0, Finset.mem_product, Finset.mem_Ico] at ha
  have ha1 : a.1 + 1 ≤ (m : ℤ) := by omega
  have ha2 : a.2 + 1 ≤ (m : ℤ) := by omega
  have hp0 : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  simp only [scaleShift, I0, Finset.mem_product, Finset.mem_Ico, Nat.cast_mul]
  constructor <;> constructor <;> nlinarith

lemma I0_mono {a b : ℕ} (hab : a ≤ b) : I0 a ⊆ I0 b := by
  intro x hx
  simp only [I0, Finset.mem_product, Finset.mem_Ico] at hx ⊢
  have habz : (a : ℤ) ≤ b := Int.ofNat_le.mpr hab
  omega

lemma induction_claim_gen (N0 : ℕ) (hN0 : N0 = 2 ^ 1024) :
    ∀ (n : ℕ) (hn : 3 ≤ n) (t : ZMod (pOf n hn)),
      ∃ A : Finset (ℤ × ℤ),
        A ⊆ I0 n ∧
        IsoscelesFree A ∧
        (∀ a ∈ A, ((a.2 - (2 * ((n / pOf n hn : ℕ) : ℤ) + 1) * a.1 : ℤ) : ZMod (pOf n hn)) = t) ∧
        ((n + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
  have hN0_three : 3 ≤ N0 := by
    rw [hN0]
    exact three_le_of_pow1024 le_rfl
  have hN0_pos : (0 : ℝ) < ((N0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N0)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn t
    let p := pOf n hn
    have hp_prime : p.Prime := pOf_prime hn
    have hp_pos : 0 < p := hp_prime.pos
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hp_lt : p < n := pOf_lt hn
    have hp2 : 2 ≤ p := two_le_pOf hn
    let m := n / p
    by_cases hn_small : n < N0
    · have hr_lt : t.val < n := lt_trans (ZMod.val_lt t) hp_lt
      refine ⟨{((0 : ℤ), (t.val : ℤ))}, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.singleton_subset_iff, I0, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨le_rfl, by omega⟩, ⟨Int.natCast_nonneg _, by exact_mod_cast hr_lt⟩⟩
      · intro a ha b hb c hc hab _hac _hbc
        simp only [Finset.mem_singleton] at ha hb
        exact absurd (ha.trans hb.symm) hab
      · intro a ha
        simp only [Finset.mem_singleton] at ha
        subst ha
        simp only [mul_zero, sub_zero, Int.cast_natCast, ZMod.natCast_zmod_val]
      · simp only [Finset.card_singleton, Nat.cast_one]
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) :=
          Nat.cast_le.mpr (Nat.succ_le_succ hn_small.le)
        exact (div_le_one hN0_pos).mpr hle
    · have hn0_N0 : N0 ≤ n := Nat.le_of_not_lt hn_small
      have hn0 : 2 ^ 1024 ≤ n := hN0 ▸ hn0_N0
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp2
      have hm3 : 3 ≤ m := three_le_m hn0
      have hm1 : 1 ≤ m := by omega
      let q := pOf m hm3
      have hq_prime : q.Prime := pOf_prime hm3
      have hq_pos : 0 < q := hq_prime.pos
      have : NeZero q := ⟨hq_prime.ne_zero⟩
      have : Fact p.Prime := ⟨hp_prime⟩
      have : Fact q.Prime := ⟨hq_prime⟩
      obtain ⟨h_4m1, hp_gt2, hqp, B, hB2, hpB, hq_bound⟩ := large_step_inequalities hn0
      change 4 * (m + 1) ^ 2 < p at h_4m1
      change 2 < p at hp_gt2
      change q < p at hqp
      change 4 * (2 ^ 32 * (32 * (B - 1) ^ 2 + 1)) ^ 2 ≤ q at hq_bound
      obtain ⟨f, hf⟩ := lemma2_2 hp_prime hq_prime hp_gt2 hB2 hpB hq_bound
      let vy : ℕ → ℤ := fun r => ((2 * (m : ℤ) + 1) * (r : ℤ) + (t.val : ℤ)) % (p : ℤ)
      let v : ℕ → ℤ × ℤ := fun r => ((r : ℤ), vy r)
      have hv_line : ∀ r, (p : ℤ) ∣ (vy r - (2 * (m : ℤ) + 1) * (r : ℤ) - (t.val : ℤ)) := by
        intro r
        let M : ℤ := (2 * (m : ℤ) + 1) * (r : ℤ) + (t.val : ℤ)
        refine ⟨-(M / (p : ℤ)), ?_⟩
        have hdiv := Int.mul_ediv_add_emod M (p : ℤ)
        have hvy_eq : M % (p : ℤ) = vy r := rfl
        rw [hvy_eq] at hdiv
        linarith
      have hvy_bounds : ∀ r, 0 ≤ vy r ∧ vy r < (p : ℤ) := by
        intro r
        have hpz : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
        exact ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩
      have hp_mod_q_ne : (p : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
        rcases hp_prime.eq_one_or_self_of_dvd q hdvd with hq1 | hqp_eq
        · exact hq_prime.ne_one hq1
        · omega
      let mq : ℤ := ((m / q : ℕ) : ℤ)
      let tr : ℕ → ZMod q := fun r =>
        (p : ZMod q)⁻¹ *
          (f (r : ZMod p) - ((vy r - (2 * mq + 1) * (r : ℤ) : ℤ) : ZMod q))
      have hsub_ih : ∀ r, ∃ A_r : Finset (ℤ × ℤ),
          A_r ⊆ I0 m ∧
          IsoscelesFree A_r ∧
          (∀ a ∈ A_r, ((a.2 - (2 * mq + 1) * a.1 : ℤ) : ZMod q) = tr r) ∧
          ((m + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ) ≤ (A_r.card : ℝ) :=
        fun r => ih m hm_lt hm3 (tr r)
      choose A_r hA_sub hA_free hA_line hA_card using hsub_ih
      have hpz_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp_pos.ne'
      let copy : ℕ → Finset (ℤ × ℤ) := fun r =>
        (A_r r).map (scaleShiftEmb (p : ℤ) hpz_ne (v r))
      let A : Finset (ℤ × ℤ) := (Finset.range p).biUnion copy
      have hA_pm : A ⊆ I0 (p * m) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨r, hr, hx_copy⟩
        have hrp := Finset.mem_range.mp hr
        rcases Finset.mem_map.mp hx_copy with ⟨a, ha, rfl⟩
        have hvy := hvy_bounds r
        simp only [scaleShiftEmb_apply]
        exact scaleShift_mem_I0 (hA_sub r ha) (Int.natCast_nonneg r)
          (show (v r).1 < (p : ℤ) from Int.ofNat_lt.mpr hrp) hvy.1 hvy.2
      refine ⟨A, ?_, ?_, ?_, ?_⟩
      · exact hA_pm.trans (I0_mono (Nat.mul_div_le n p))
      · have hA_line_p : ∀ x ∈ A, (p : ℤ) ∣ (x.2 - (2 * (m : ℤ) + 1) * x.1 - (t.val : ℤ)) := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨r, _, hx_copy⟩
          rcases Finset.mem_map.mp hx_copy with ⟨a, _, rfl⟩
          simp only [scaleShiftEmb_apply]
          have heq : (scaleShift (p : ℤ) (v r) a).2 -
              (2 * (m : ℤ) + 1) * (scaleShift (p : ℤ) (v r) a).1 - (t.val : ℤ) =
              (p : ℤ) * (a.2 - (2 * (m : ℤ) + 1) * a.1) +
                (vy r - (2 * (m : ℤ) + 1) * (r : ℤ) - (t.val : ℤ)) := by
            simp only [scaleShift, v]; ring
          rw [heq]
          exact dvd_add (dvd_mul_right _ _) (hv_line r)
        have hcopy_q : ∀ r (x : ℤ × ℤ), x ∈ copy r →
            ((x.2 - (2 * mq + 1) * x.1 : ℤ) : ZMod q) = f (r : ZMod p) := by
          intro r x hx
          rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
          have hlin : (scaleShift (p : ℤ) (v r) a).2 -
              (2 * mq + 1) * (scaleShift (p : ℤ) (v r) a).1 =
              (p : ℤ) * (a.2 - (2 * mq + 1) * a.1) +
                (vy r - (2 * mq + 1) * (r : ℤ)) := by
            simp only [scaleShift, v]; ring
          rw [scaleShiftEmb_apply, hlin, Int.cast_add, Int.cast_mul, Int.cast_natCast, hA_line r a ha]
          simp only [tr]
          rw [← mul_assoc, mul_inv_cancel₀ hp_mod_q_ne, one_mul, sub_add_cancel]
        intro x hx y hy z hz hxy hxz hyz hsq
        rcases Finset.mem_biUnion.mp hx with ⟨rx, hrx, hxc⟩
        rcases Finset.mem_biUnion.mp hy with ⟨ry, hry, hyc⟩
        rcases Finset.mem_biUnion.mp hz with ⟨rz, hrz, hzc⟩
        have hrxp := Finset.mem_range.mp hrx
        have hryp := Finset.mem_range.mp hry
        have hrzp := Finset.mem_range.mp hrz
        have hsame : ry = rx ∧ rz = rx := by
          by_cases hmid : (y.1 + z.1, y.2 + z.2) = (2 * x.1, 2 * x.2)
          · have h1 := congrArg Prod.fst hmid
            have h2 := congrArg Prod.snd hmid
            dsimp only at h1 h2
            have hrx_mod : ((x.1 : ℤ) : ZMod p) = (rx : ZMod p) := by
              rcases Finset.mem_map.mp hxc with ⟨ax, _, rfl⟩
              simp [scaleShiftEmb_apply, scaleShift, v]
            have hry_mod : ((y.1 : ℤ) : ZMod p) = (ry : ZMod p) := by
              rcases Finset.mem_map.mp hyc with ⟨ay, _, rfl⟩
              simp [scaleShiftEmb_apply, scaleShift, v]
            have hrz_mod : ((z.1 : ℤ) : ZMod p) = (rz : ZMod p) := by
              rcases Finset.mem_map.mp hzc with ⟨az, _, rfl⟩
              simp [scaleShiftEmb_apply, scaleShift, v]
            have hap_p : (ry : ZMod p) + (rz : ZMod p) = 2 * (rx : ZMod p) := by
              have hcast : ((y.1 + z.1 : ℤ) : ZMod p) = ((2 * x.1 : ℤ) : ZMod p) := by rw [h1]
              push_cast at hcast
              rwa [hrx_mod, hry_mod, hrz_mod] at hcast
            have hap_q : f (ry : ZMod p) + f (rz : ZMod p) = 2 * f (rx : ZMod p) := by
              have hq_id : (y.2 - (2 * mq + 1) * y.1) + (z.2 - (2 * mq + 1) * z.1) =
                  2 * (x.2 - (2 * mq + 1) * x.1) := by
                linear_combination h2 - (2 * mq + 1) * h1
              have hcast := congrArg (Int.cast : ℤ → ZMod q) hq_id
              rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat,
                hcopy_q ry y hyc, hcopy_q rz z hzc, hcopy_q rx x hxc] at hcast
              exact hcast
            obtain ⟨hyx, hzx⟩ := hf (ry : ZMod p) (rx : ZMod p) (rz : ZMod p) hap_p hap_q
            rw [ZMod.natCast_eq_natCast_iff] at hyx hzx
            exact ⟨by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hryp, Nat.mod_eq_of_lt hrxp] using hyx,
                   by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hrzp, Nat.mod_eq_of_lt hrxp] using hzx⟩
          · obtain ⟨hdvd_xy, hdvd_xz⟩ := lemma2_1 hm1 hp_prime h_4m1 (t.val : ℤ)
              (hA_pm hx) (hA_pm hy) (hA_pm hz)
              (hA_line_p x hx) (hA_line_p y hy) (hA_line_p z hz) hyz hmid hsq
            have hrx_mod : ((x.1 : ℤ) : ZMod p) = (rx : ZMod p) := by
              rcases Finset.mem_map.mp hxc with ⟨ax, _, rfl⟩
              simp [scaleShiftEmb_apply, scaleShift, v]
            have hry_mod : ((y.1 : ℤ) : ZMod p) = (ry : ZMod p) := by
              rcases Finset.mem_map.mp hyc with ⟨ay, _, rfl⟩
              simp [scaleShiftEmb_apply, scaleShift, v]
            have hrz_mod : ((z.1 : ℤ) : ZMod p) = (rz : ZMod p) := by
              rcases Finset.mem_map.mp hzc with ⟨az, _, rfl⟩
              simp [scaleShiftEmb_apply, scaleShift, v]
            have hxy_zmod : (rx : ZMod p) = (ry : ZMod p) := by
              rw [← hrx_mod, ← hry_mod, ← sub_eq_zero]
              exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 - y.1) p).mpr hdvd_xy
            have hxz_zmod : (rx : ZMod p) = (rz : ZMod p) := by
              rw [← hrx_mod, ← hrz_mod, ← sub_eq_zero]
              exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 - z.1) p).mpr hdvd_xz
            rw [ZMod.natCast_eq_natCast_iff] at hxy_zmod hxz_zmod
            have hxy_nat : rx = ry := by
              simpa only [Nat.ModEq, Nat.mod_eq_of_lt hrxp, Nat.mod_eq_of_lt hryp] using hxy_zmod
            have hxz_nat : rx = rz := by
              simpa only [Nat.ModEq, Nat.mod_eq_of_lt hrxp, Nat.mod_eq_of_lt hrzp] using hxz_zmod
            exact ⟨hxy_nat.symm, hxz_nat.symm⟩
        have hfree_rx := isoscelesFree_map_scaleShift hpz_ne (v rx) (hA_free rx)
        exact hfree_rx x hxc y (hsame.1 ▸ hyc) z (hsame.2 ▸ hzc) hxy hxz hyz hsq
      · intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨r, _, hx_copy⟩
        rcases Finset.mem_map.mp hx_copy with ⟨a, _, rfl⟩
        change (((scaleShiftEmb (p : ℤ) hpz_ne (v r) a).2 -
            (2 * (m : ℤ) + 1) * (scaleShiftEmb (p : ℤ) hpz_ne (v r) a).1 : ℤ) : ZMod p) = t
        have heq : (scaleShift (p : ℤ) (v r) a).2 -
            (2 * (m : ℤ) + 1) * (scaleShift (p : ℤ) (v r) a).1 =
            (p : ℤ) * (a.2 - (2 * (m : ℤ) + 1) * a.1) +
              ((vy r - (2 * (m : ℤ) + 1) * (r : ℤ) - (t.val : ℤ)) + (t.val : ℤ)) := by
          simp only [scaleShift, v]; ring
        rw [scaleShiftEmb_apply, heq]
        rcases hv_line r with ⟨k, hk⟩
        rw [hk]
        push_cast
        simp [ZMod.natCast_zmod_val t]
      · have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) copy := by
          intro r1 hr1 r2 hr2 hne
          change Disjoint (copy r1) (copy r2)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hr1p := Finset.mem_range.mp hr1
          have hr2p := Finset.mem_range.mp hr2
          rcases Finset.mem_map.mp hx1 with ⟨a1, _, h1⟩
          rcases Finset.mem_map.mp hx2 with ⟨a2, _, h2⟩
          have hf1 := congrArg (fun z : ℤ × ℤ => ((z.1 : ℤ) : ZMod p)) (h1.trans h2.symm)
          simp only [scaleShiftEmb_apply, scaleShift, v] at hf1
          push_cast at hf1
          have hmod : (r1 : ZMod p) = (r2 : ZMod p) := by simpa using hf1
          rw [ZMod.natCast_eq_natCast_iff] at hmod
          exact hne (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hr1p, Nat.mod_eq_of_lt hr2p] using hmod)
        have hcard_eq : A.card = ∑ r ∈ Finset.range p, (A_r r).card := by
          rw [Finset.card_biUnion hdisj]
          exact Finset.sum_congr rfl fun r _ => Finset.card_map _
        have hn_lt_pm : n + 1 ≤ p * (m + 1) := by
          have hdiv := Nat.div_add_mod n p
          have hmod : n % p + 1 ≤ p := Nat.mod_lt n hp_pos
          calc
            n + 1 = p * m + n % p + 1 := by conv_lhs => rw [← hdiv]
            _ = p * m + (n % p + 1) := by ring
            _ ≤ p * m + p := Nat.add_le_add_left hmod _
            _ = p * (m + 1) := by ring
        have hsum_ge :
            (p : ℝ) * (((m + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ)) ≤ (A.card : ℝ) := by
          rw [hcard_eq, Nat.cast_sum]
          calc
            (p : ℝ) * (((m + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ))
              = ∑ _r ∈ Finset.range p, ((m + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ) := by simp
            _ ≤ ∑ r ∈ Finset.range p, ((A_r r).card : ℝ) :=
              Finset.sum_le_sum fun r _ => hA_card r
        calc
          ((n + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ)
            ≤ ((p * (m + 1) : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr hn_lt_pm) hN0_pos.le
          _ = (p : ℝ) * (((m + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ)) := by
              push_cast; ring
          _ ≤ (A.card : ℝ) := hsum_ge

end OMA.P_aist_isosceles_free_grid

theorem OMA.solution : type_of% @OMA.S_aist_isosceles_free_grid.main := by
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℕ, N0 = 2 ^ 1024 := ⟨2 ^ 1024, rfl⟩
  have hN0_pos : (0 : ℝ) < ((N0 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N0)
  have hN0_three : 3 ≤ N0 := by
    rw [hN0]
    exact OMA.P_aist_isosceles_free_grid.three_le_of_pow1024 le_rfl
  refine ⟨(1 : ℝ) / ((N0 + 1 : ℕ) : ℝ), div_pos one_pos hN0_pos, ?_⟩
  intro n hn
  by_cases hn3 : 3 ≤ n
  · obtain ⟨A, hA_sub, hA_free, _, hA_card⟩ :=
      OMA.P_aist_isosceles_free_grid.induction_claim_gen N0 hN0 n hn3 0
    have hC : (A.card : ℝ) ≤ (OMA.S_aist_isosceles_free_grid.C n : ℝ) := by
      exact_mod_cast OMA.P_aist_isosceles_free_grid.card_I0_le_C hA_sub hA_free
    have hle : (1 : ℝ) / ((N0 + 1 : ℕ) : ℝ) * (n : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) / ((N0 + 1 : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hN0_pos.le
    exact le_trans hle (le_trans hA_card hC)
  · have hC1 : (1 : ℝ) ≤ (OMA.S_aist_isosceles_free_grid.C n : ℝ) := by
      exact_mod_cast OMA.P_aist_isosceles_free_grid.one_le_C hn
    have hn_le_nat : n ≤ N0 + 1 :=
      le_trans (by omega : n ≤ 3) (le_trans hN0_three (Nat.le_succ N0))
    have hn_le : (n : ℝ) ≤ ((N0 + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn_le_nat
    calc
      (1 : ℝ) / ((N0 + 1 : ℕ) : ℝ) * (n : ℝ)
        = (n : ℝ) / ((N0 + 1 : ℕ) : ℝ) := one_div_mul_eq_div _ _
      _ ≤ 1 := (div_le_one hN0_pos).mpr hn_le
      _ ≤ (OMA.S_aist_isosceles_free_grid.C n : ℝ) := hC1
